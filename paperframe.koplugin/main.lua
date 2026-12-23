-- dashboard.koplugin —— 纸间画报 KOReader 插件（通用版）
-- 职责：从纸间服务端拉取最新画报，检测更新后重绘屏保（保持壁纸常驻，不露 KOReader 界面）
-- 配置在插件菜单里设置：服务端地址、端口、出报节奏、静默时段
-- 服务端接口：/paper.md5（版本探测）、/paper.png（灰度画报）、/schedule（双端调度同步），均无需密码
-- 配套服务端（纸间 / paperframe）：需自行部署，见 README。本插件只负责拉取与显示。

local WidgetContainer = require("ui/widget/container/widgetcontainer")
local Device = require("device")
local UIManager = require("ui/uimanager")
local NetworkMgr = require("ui/network/manager")
local Screensaver = require("ui/screensaver")
local lfs = require("libs/libkoreader-lfs")
local DataStorage = require("datastorage")
local logger = require("logger")
local _ = require("gettext")
local http = require("socket.http")
local ltn12 = require("ltn12")
local ok_json, json = pcall(require, "json")
if not ok_json then json = nil end
-- NAS 不可达时不要让请求挂死阻塞 UI。注意这是全局设置，值不宜过大。
http.TIMEOUT = 12
local InputDialog = require("ui/widget/inputdialog")
local InfoMessage = require("ui/widget/infomessage")
local TextViewer = require("ui/widget/textviewer")
local ImageWidget = require("ui/widget/imagewidget")
local InputContainer = require("ui/widget/container/inputcontainer")
local Geom = require("ui/geometry")
local Screen = Device.screen

local DATA_DIR = DataStorage:getDataDir() .. "/paperframe"
local IMAGE = DATA_DIR .. "/paper.png"
local MD5FILE = DATA_DIR .. "/paper.md5"
local POLL_SEC = 10
local MIN_WAKE_LEAD = 180
local FETCH_DELAY = 4           -- 唤醒后尽快开始联网/拉图（连上即拉，不再干等）
local FETCH_LAG = 300           -- 拉图时刻 = 生图点 + 5 分钟（给 NAS 生图留足时间，避免扑空）
local WIFI_RETRY_SEC = 2        -- 等待 WiFi 恢复的轮询间隔
local WIFI_SILENT_LIMIT = 75    -- 屏保态直连最多等 75 秒：实测 PW3 要 32 秒，原来只等 30 秒
                                -- 就降级进 active，白白把 KOReader 首页和状态栏画出来；
                                -- 多等这一会儿换来「全程不进前台」，比任何遮罩都可靠
local WIFI_ACTIVE_LIMIT = 55    -- 降级 active 态最多等 55 秒
local DEFAULT_PORT = "18188"

-- 配置项存进 G_reader_settings，跨重启保留
local K_HOST = "paperframe_host"
local K_PORT = "paperframe_port"
local K_TOKEN = "paperframe_token"               -- 设备配对码：填了就走 /d/<token>/ 独立内容，不填走默认画报
-- 调度字段与 NAS 端保持同名同义，供双端同步（谁的版本新用谁的）
local K_MODE = "paperframe_mode"                 -- "interval" | "daily"
local K_INTERVAL = "paperframe_interval_minutes"
local K_DAILY_TIMES = "paperframe_daily_times"   -- 逗号分隔的 HH:MM
local K_QUIET_START = "paperframe_quiet_start"   -- 北京时间分钟数
local K_QUIET_END = "paperframe_quiet_end"
local K_VERSION = "paperframe_schedule_version"  -- 毫秒时间戳
local K_REMOTE_VERSION = "paperframe_remote_schedule_version" -- 最近一次见到的 NAS 版本，保证本地改动始终较新
local K_LEGACY_WAKE = "paperframe_wake_minutes"  -- 旧字段，仅用于一次性迁移
local K_ENABLED = "paperframe_enabled"           -- 到点自动更新开关，与 NAS 的 enabled 同步
local HEARTBEAT_SEC = 6 * 3600                   -- 暂停期心跳：只问一次状态，不拉图
local PLUGIN_VERSION = "0.2.2"                   -- 必须与 _meta.lua 的 version 一致（门禁会校验）

local Dashboard = WidgetContainer:extend{
    name = "paperframe",
    is_doc_only = false,
    last_mtime = 0,
    fetching = false,
}

-- ---------- 配置读写 ----------

function Dashboard:_get(key, default)
    local v = G_reader_settings:readSetting(key)
    if v == nil or v == "" then return default end
    return v
end

function Dashboard:_host() return tostring(self:_get(K_HOST, "")) end
function Dashboard:_port() return tostring(self:_get(K_PORT, DEFAULT_PORT)) end
function Dashboard:_token() return (tostring(self:_get(K_TOKEN, "")):gsub("%s+", "")):upper() end
function Dashboard:_quietStart() return tonumber(self:_get(K_QUIET_START, 30)) or 30 end
function Dashboard:_quietEnd() return tonumber(self:_get(K_QUIET_END, 420)) or 420 end

-- 调度字段：与 NAS /schedule 完全同名同义
function Dashboard:_mode()
    local m = tostring(self:_get(K_MODE, "interval"))
    return m == "daily" and "daily" or "interval"
end
function Dashboard:_intervalMinutes()
    local v = tonumber(self:_get(K_INTERVAL, 360)) or 360
    return math.max(5, math.min(1440, math.floor(v)))
end
function Dashboard:_dailyTimes()
    local raw = tostring(self:_get(K_DAILY_TIMES, ""))
    local list = {}
    for item in raw:gmatch("[^,]+") do
        local t = item:match("^%s*(%d%d:%d%d)%s*$")
        if t then list[#list + 1] = t end
    end
    return list
end
function Dashboard:_version() return tonumber(self:_get(K_VERSION, 0)) or 0 end
-- 到点自动更新是否开启：默认开；NAS 明确下发 false 时才进入「暂停 + 低频心跳」。
function Dashboard:_enabled() return G_reader_settings:readSetting(K_ENABLED) ~= false end

-- 一次性迁移：旧版只有唤醒间隔（分钟），把它并进新的 interval 模式
function Dashboard:_migrateLegacy()
    if self:_get(K_MODE, nil) ~= nil then return end
    local old = tonumber(G_reader_settings:readSetting(K_LEGACY_WAKE))
    if old and old > 0 then
        G_reader_settings:saveSetting(K_MODE, "interval")
        G_reader_settings:saveSetting(K_INTERVAL, math.max(5, math.min(1440, math.floor(old))))
    else
        G_reader_settings:saveSetting(K_MODE, "interval")
        G_reader_settings:saveSetting(K_INTERVAL, self:_intervalMinutes())
    end
    G_reader_settings:flush()
    logger.info("Dashboard: migrated legacy wake minutes")
end

function Dashboard:_baseUrl()
    local host = self:_host()
    if host == "" then return nil end
    if not host:match("^https?://") then host = "http://" .. host end
    -- 用户若把端口也写进 IP，就不重复拼端口
    local base
    if host:match(":%d+$") then base = host else base = host .. ":" .. self:_port() end
    -- 填了配对码就走设备专属路径，服务端据此返回这台设备的独立画报与内容
    local token = self:_token()
    if token ~= "" then base = base .. "/d/" .. token end
    return base
end

function Dashboard:_toast(text)
    UIManager:show(InfoMessage:new{ text = text, timeout = 3 })
end

-- ---------- 北京时间（用 UTC + 8，避免依赖设备时区设置）----------

function Dashboard:_beijingMinute(epoch)
    local t = os.date("!*t", epoch or os.time())
    return (t.hour * 60 + t.min + 8 * 60) % 1440
end

function Dashboard:_inQuiet(epoch)
    local mins = self:_beijingMinute(epoch)
    local s, e = self:_quietStart(), self:_quietEnd()
    if s <= e then
        return mins >= s and mins < e
    else
        -- 跨午夜，例如 22:00-06:00
        return mins >= s or mins < e
    end
end

-- ---------- 双端调度同步 ----------

-- 把 NAS 返回的一套调度字段落到本地（字段与 NAS 完全同名）
function Dashboard:_applySchedule(s)
    if not s or type(s) ~= "table" then return end
    local mode = s.schedule_mode == "daily" and "daily" or "interval"
    G_reader_settings:saveSetting(K_MODE, mode)
    local interval = tonumber(s.interval_minutes)
    if interval then G_reader_settings:saveSetting(K_INTERVAL, math.max(5, math.min(1440, math.floor(interval)))) end
    local times = s.daily_times
    if type(times) == "table" then
        G_reader_settings:saveSetting(K_DAILY_TIMES, table.concat(times, ","))
    elseif type(times) == "string" then
        G_reader_settings:saveSetting(K_DAILY_TIMES, times)
    end
    local qs, qe = tonumber(s.quiet_start), tonumber(s.quiet_end)
    if qs then G_reader_settings:saveSetting(K_QUIET_START, math.max(0, math.min(1439, math.floor(qs)))) end
    if qe then G_reader_settings:saveSetting(K_QUIET_END, math.max(0, math.min(1439, math.floor(qe)))) end
    local ver = tonumber(s.schedule_version)
    if ver then
        ver = math.floor(ver)
        G_reader_settings:saveSetting(K_VERSION, ver)
        G_reader_settings:saveSetting(K_REMOTE_VERSION, ver)
    end
    if type(s.enabled) == "boolean" then
        G_reader_settings:saveSetting(K_ENABLED, s.enabled)
    else
        -- 老服务端（0.8.25 及更早）的 /schedule 不带 enabled：暂停语义无从确认。
        -- 此时一律按「开启」处理，免得本地残留的 false 把设备锁进 6 小时心跳、再也拉不到新图。
        G_reader_settings:saveSetting(K_ENABLED, true)
    end
    G_reader_settings:flush()
end

-- 调度内容指纹：版本相同但内容不同时也能发现两端不一致
function Dashboard:_scheduleSignature(s)
    if type(s) ~= "table" then return "" end
    local times = s.daily_times
    if type(times) == "table" then times = table.concat(times, ",") end
    return tostring(s.schedule_mode or "")
        .. "|" .. tostring(math.floor(tonumber(s.interval_minutes) or 0))
        .. "|" .. tostring(times or "")
        .. "|" .. tostring(math.floor(tonumber(s.quiet_start) or 0))
        .. "|" .. tostring(math.floor(tonumber(s.quiet_end) or 0))
        .. "|" .. tostring(s.enabled ~= false)
end

-- 采纳新节奏后清掉旧 RTC 闹钟并立即重排
function Dashboard:_rescheduleWake()
    self.wake_target = nil
    if self.wakeup then self:_scheduleWake() end
end

-- 本地调度打包成 JSON（供推送给 NAS）
function Dashboard:_localSchedulePayload()
    return {
        schedule_mode = self:_mode(),
        interval_minutes = self:_intervalMinutes(),
        daily_times = self:_dailyTimes(),
        quiet_start = self:_quietStart(),
        quiet_end = self:_quietEnd(),
        schedule_version = self:_version(),
        enabled = self:_enabled(),
    }
end

-- 把本地较新的调度推给 NAS（POST /schedule）；若被拒则立即对齐 NAS 回传的最终节奏
function Dashboard:_pushSchedule()
    local base = self:_baseUrl()
    if not base or not json then return nil end
    local payload = json.encode(self:_localSchedulePayload())
    local body
    local ok = pcall(function()
        local chunks = {}
        local _, code = http.request{
            url = base .. "/schedule", method = "POST",
            source = ltn12.source.string(payload),
            headers = { ["Content-Type"] = "application/json", ["Content-Length"] = tostring(#payload) },
            sink = ltn12.sink.table(chunks),
        }
        if code ~= 200 then
            logger.warn("Dashboard: push schedule failed", code)
            return
        end
        body = table.concat(chunks)
    end)
    if not ok then logger.warn("Dashboard: push schedule error"); return nil end
    local pok, resp = pcall(function() return json.decode(body or "") end)
    if not pok or type(resp) ~= "table" then return nil end
    if resp.applied == false and type(resp.schedule) == "table" then
        self:_applySchedule(resp.schedule)
        self:_rescheduleWake()
        logger.info("Dashboard: push rejected, adopted NAS schedule", tostring(resp.schedule.schedule_version))
    else
        local ver = tonumber(resp.schedule and resp.schedule.schedule_version)
        if ver then
            G_reader_settings:saveSetting(K_REMOTE_VERSION, math.floor(ver))
            G_reader_settings:flush()
        end
    end
    return resp
end

-- 每次拉取画报前调用：比对版本与内容，谁的新用谁的；同版本内容不同以 NAS 为准
function Dashboard:_syncSchedule()
    local base = self:_baseUrl()
    if not base or not json then return end
    local body = self:_fetchText(base .. "/schedule")
    if not body then
        logger.warn("Dashboard: sync schedule failed")
        return
    end
    local ok, remote = pcall(function() return json.decode(body) end)
    if not ok or type(remote) ~= "table" then
        logger.warn("Dashboard: bad schedule payload")
        return
    end
    local rv = tonumber(remote.schedule_version) or 0
    local lv = self:_version()
    if rv > lv then
        -- NAS 较新：覆盖本地，立即重排闹钟
        self:_applySchedule(remote)
        self:_rescheduleWake()
        logger.info("Dashboard: schedule pulled from NAS", rv)
    elseif rv < lv then
        -- 本地较新：推给 NAS，让其与本地一致
        self:_pushSchedule()
        logger.info("Dashboard: schedule pushed to NAS", lv)
    elseif self:_scheduleSignature(remote) ~= self:_scheduleSignature(self:_localSchedulePayload()) then
        -- 版本相同但内容不同：以 NAS 管理页为准，立即统一
        self:_applySchedule(remote)
        self:_rescheduleWake()
        logger.info("Dashboard: schedule content aligned to NAS", rv)
    end
end

-- ---------- 拉取画报 ----------

function Dashboard:_fetchText(url)
    local chunks = {}
    -- http.request{ sink=... } 返回 res, code, headers, status；成功时 res=1, code=200
    local ok, res, code = pcall(function()
        return http.request{ url = url, sink = ltn12.sink.table(chunks) }
    end)
    if not ok or res ~= 1 or code ~= 200 then return nil end
    return table.concat(chunks)
end

-- ---------- 画面层 ----------
-- 插件自己持有一块「全屏画面」widget 作为唯一显示面，不再借用 KOReader 屏保：
--   * Screensaver 模块的 show 在墨水屏上每次都先 Screen:refreshFull 闪白、再
--     UIManager:show(widget, "full") 全刷，一次唤醒能闪两下；
--   * 先关掉旧屏保 widget 再 show 新的，关掉那一步会把桌面重绘出来。
-- 这里只做「把新画报刷上屏」这一件事，一次 UIManager:show(frame, "full") 即一次全刷，
-- 画面层是 modal + covers_fullscreen，压住屏保、状态栏与桌面，_repaint 也会跳过其下方。
-- 构造一块「整屏画面」widget（只构造，不显示）
function Dashboard:_buildFrame()
    if not lfs.attributes(IMAGE) then return nil end
    local ok, image = pcall(function()
        return ImageWidget:new{
            file = IMAGE,
            width = Screen:getWidth(),
            height = Screen:getHeight(),
            file_do_cache = false,
        }
    end)
    if not ok or not image then
        logger.warn("Dashboard: frame image failed", tostring(image))
        return nil
    end
    local frame = InputContainer:new{
        dimen = Geom:new{ x = 0, y = 0, w = Screen:getWidth(), h = Screen:getHeight() },
        [1] = image,
    }
    frame.modal = true
    frame.covers_fullscreen = true
    -- 用户主动点屏幕时把画面层收掉，露出正常界面（RTC 唤醒不会有触摸，不受影响）
    frame:registerTouchZones{
        {
            id = "paperframe_dismiss",
            ges = "tap",
            screen_zone = { ratio_x = 0, ratio_y = 0, ratio_w = 1, ratio_h = 1 },
            handler = function()
                self:_dismissFrame()
                return true
            end,
        },
    }
    return frame
end

-- 零刷新铺层：只把画面层压到栈顶，一个像素都不重绘。
-- UIManager:show 不传 refreshtype 时走 _refresh(nil)，而 _refresh 对 nil 直接 return，
-- 所以这一步用户完全看不见；但栈顶从此是一块 covers_fullscreen 的 modal，
-- _repaint 只会画它，底下的首页、状态栏都不会被画出来。
function Dashboard:_pinFrame()
    if not lfs.attributes(IMAGE) then return false end
    local frame = self.frame_widget
    if frame then
        -- 已有画面层：只把它顶到栈顶，不新建、不刷新，避免重复压栈造成泄漏
        local stack = UIManager._window_stack
        if stack then
            for i = #stack, 1, -1 do
                if stack[i] and stack[i].widget == frame then
                    if i ~= #stack then
                        table.remove(stack, i)
                        table.insert(stack, { x = 0, y = 0, widget = frame })
                    end
                    return true
                end
            end
        end
        return true
    end
    local new = self:_buildFrame()
    if not new then return false end
    UIManager:show(new) -- 不传 refreshtype = 不刷屏
    self.frame_widget = new
    return true
end

function Dashboard:_showFrame(refreshtype)
    local frame = self:_buildFrame()
    if not frame then return false end
    -- 先 show 新的再关旧的：新画面已覆盖全屏，关旧的那次重绘仍从新画面开始，不会露桌面
    local old = self.frame_widget
    UIManager:show(frame, refreshtype or "full")
    self.frame_widget = frame
    if old then UIManager:close(old) end
    return true
end

function Dashboard:_dismissFrame()
    if not self.frame_widget then return end
    UIManager:close(self.frame_widget)
    self.frame_widget = nil
    -- 顺手把 KOReader 自己的屏保也收掉，让用户能回到正常界面
    pcall(function() Screensaver:close_widget() end)
    Device.screen_saver_mode = false
end

-- Kindle 原生状态栏（pillow 的 default_status_bar）不归 KOReader 的 widget 栈管：
-- 它是系统 UI 层，在唤醒、联网、进出屏保时由系统自己画到最上面，koreader.sh 只在
-- 启动时 hide 一次，运行中被系统重新 show 出来后就压不住了，于是画报右上角会露出
-- 一条 WiFi/电池图标（用户看到的「半个状态栏」）。这里每次唤醒都重新 hide。
-- liblipclua 不可用时静默跳过：非 Kindle 设备没有这个服务。
function Dashboard:_hideNativeStatusBar()
    local ok, lipc = pcall(require, "liblipclua")
    if not ok or not lipc then
        if not self.statusbar_reported then
            self.statusbar_reported = true
            logger.info("Dashboard: lipc unavailable, skip native status bar hide")
        end
        return false
    end
    local handle = lipc.init("com.github.koreader.paperframe")
    if not handle then return false end
    local ok_call, ret = pcall(function()
        return handle:set_string_property("com.lab126.pillow", "interrogatePillow",
            '{"pillowId": "default_status_bar", "function": "nativeBridge.hideMe();"}')
    end)
    pcall(function() handle:close() end)
    -- KOReader 运行期间 pillow 通常已被停掉，这里多半返回 8(lipcErrNoSuchProperty)，
    -- 属于预期情况；记下真实返回值，避免再用 pcall 的 true 误判成「已压下去」。
    if not self.statusbar_reported then
        self.statusbar_reported = true
        logger.info("Dashboard: native status bar hide ret", tostring(ok_call and ret or "pcall-failed"))
    end
    return ok_call and ret == 0
end

-- 拉图结束后的画面/网络收尾：先把新画报刷上屏（唯一一次全刷），再回屏保。
-- 回屏保时不碰 screen_saver_mode、也不关屏保 widget，Kindle:intoScreenSaver 见
-- screen_saver_mode 为真就会跳过 Screensaver:setup/show，因此不会再有多余闪烁。
function Dashboard:_finishPaperFetch(updated)
    local powerd = Device:getPowerDevice()
    local state = powerd and powerd:getPowerdState()
    -- 唤醒过渡（wifi_stage/wifi_wake_deadline 非空）时设备可能正处于我们临时拉起的
    -- active 态，这时屏幕仍是画报、不是用户在阅读，必须刷；阅读态手动刷新才不弹画报。
    local wake_transition = self.wifi_stage ~= nil or self.wifi_wake_deadline ~= nil
    local was_screen = state == "screenSaver" or state == "suspended" or wake_transition
    local silent_wifi = self.wifi_stage == "screenSaver"
    if updated and was_screen then self:_showFrame("full") end
    if self.wifi_wake_deadline or self.wifi_stage then self:_finishWifiWake() end
    -- 回屏保/休眠时系统会把原生状态栏重新 show 出来，画报右上角又会露出那条
    self:_hideNativeStatusBar()
    if silent_wifi then pcall(function() NetworkMgr:disableWifi() end) end
end

-- silent=true 表示后台自动拉取，不弹提示
function Dashboard:_fetchPaper(silent)
    if self.fetching then return end
    local base = self:_baseUrl()
    if not base then
        if not silent then self:_toast(_("请先设置 NAS 地址（见「使用说明」）")) end
        self:_finishPaperFetch(false)
        return
    end
    self.fetching = true

    -- 每次拉取都比对双端调度，谁新用谁（在拉图前完成，覆盖后闹钟会在下次 tick 重排）
    self:_syncSchedule()

    local md5 = self:_fetchText(base .. "/paper.md5")
    if not md5 then
        logger.warn("Dashboard: md5 fetch failed", base)
        if not silent then self:_toast(_("连接失败，请检查 IP 与端口")) end
        self.fetching = false
        self:_finishPaperFetch(false)
        return
    end
    md5 = md5:gsub("%s+", "")

    local old = ""
    local f = io.open(MD5FILE, "r")
    if f then old = (f:read("*l") or ""):gsub("%s+", ""); f:close() end
    if md5 ~= "" and md5 == old then
        logger.info("Dashboard: no new paper", md5)
        self.fetching = false
        self:_finishPaperFetch(false)
        return false
    end

    local tmp = IMAGE .. ".new"
    local ok, downloaded = pcall(function()
        -- 用 table sink 收进内存再写文件：ltn12.sink.file 会自行关闭句柄且返回值顺序不一致，
        -- 在设备固件自带的 luasocket 上容易踩坑。
        local chunks = {}
        local res, code = http.request{ url = base .. "/paper.png", sink = ltn12.sink.table(chunks) }
        if res ~= 1 or code ~= 200 then return false end
        local out = assert(io.open(tmp, "wb"))
        out:write(table.concat(chunks))
        out:close()
        return true
    end)
    if ok and downloaded then
        os.rename(tmp, IMAGE)
        -- 立刻同步 mtime，避免 10 秒后的轮询把同一张图再刷一遍（白闪一次）
        self.last_mtime = self:_imageMtime()
        local mf = assert(io.open(MD5FILE, "w"))
        mf:write(md5 .. "\n")
        mf:close()
        logger.info("Dashboard: paper updated", md5)
        if not silent then self:_toast(_("画报已更新")) end
        self.fetching = false
        self:_finishPaperFetch(true)
        return true
    else
        os.remove(tmp)
        logger.warn("Dashboard: image download failed", base)
        if not silent then self:_toast(_("下载画报失败")) end
    end
    self.fetching = false
    self:_finishPaperFetch(false)
    return true
end

-- ---------- 诊断：记录每一次刷屏的来源 ----------
-- 墨水屏上「闪一下」= 一次 Screen:refresh* 调用。把调用者栈打出来，
-- 就能确定多出来的闪烁是屏保、KOReader 自身重绘，还是本插件。
-- 只在 DEBUG_TRACE 为真时安装，定位完就关掉。
local DEBUG_TRACE = true

-- 只在唤醒过渡窗口内记录，避免平时翻菜单也刷屏日志
local trace_on = false
local function traceWindow(seconds)
    trace_on = true
    UIManager:scheduleIn(seconds or 90, function() trace_on = false end)
end

local function installScreenTrace()
    if not DEBUG_TRACE or Screen._pf_trace then return end
    Screen._pf_trace = true
    local function where()
        local ok, tb = pcall(debug.traceback, "", 3)
        if not ok or not tb then return "?" end
        tb = tb:gsub("\n", " | "):gsub("%s+", " ")
        return tb:sub(1, 300)
    end
    for _, name in ipairs({ "refreshFull", "refreshPartial", "refreshFast", "refreshUI", "clear", "refreshRegion" }) do
        local orig = Screen[name]
        if type(orig) == "function" then
            Screen[name] = function(...)
                if trace_on then logger.info("[TRACE] Screen:" .. name, where()) end
                return orig(...)
            end
        end
    end
    local orig_refresh = UIManager._refresh
    UIManager._refresh = function(self, mode, region, dither)
        if trace_on then
            logger.info("[TRACE] _refresh mode=" .. tostring(mode) .. " region=" .. tostring(region ~= nil), where())
        end
        return orig_refresh(self, mode, region, dither)
    end
    for _, name in ipairs({ "show", "setup", "close" }) do
        local orig = Screensaver[name]
        if type(orig) == "function" then
            Screensaver[name] = function(...)
                if trace_on then logger.info("[TRACE] Screensaver:" .. name, where()) end
                return orig(...)
            end
        end
    end
    local powerd = Device:getPowerDevice()
    if powerd and powerd.toggleSuspend then
        local orig_toggle = powerd.toggleSuspend
        powerd.toggleSuspend = function(self, ...)
            if trace_on then
                logger.info("[TRACE] powerd:toggleSuspend from " .. tostring(self:getPowerdState()), where())
            end
            return orig_toggle(self, ...)
        end
    end
    logger.info("[TRACE] installed")
end

-- ---------- 初始化 ----------

function Dashboard:init()
    installScreenTrace()
    -- 旧版唤醒间隔迁移为统一调度字段
    self:_migrateLegacy()
    -- 确保画报目录存在（跨设备：KOReader 数据目录一定可写）
    pcall(function() lfs.mkdir(DATA_DIR) end)
    -- 接管屏保：把画报目录设为随机图源，且不依赖用户在系统设置里手动配置
    if G_reader_settings:readSetting("screensaver_dir") ~= DATA_DIR then
        G_reader_settings:saveSetting("screensaver_dir", DATA_DIR)
        G_reader_settings:saveSetting("screensaver_type", "random_image")
        G_reader_settings:saveSetting("screensaver_show_message", false)
        G_reader_settings:flush()
        logger.info("Dashboard: screensaver_dir ->", DATA_DIR)
    end
    -- 让屏保保持常驻（tap 模式）：唤醒后壁纸不退出，KOReader 界面不会出现
    if G_reader_settings:readSetting("screensaver_delay") ~= "tap" then
        G_reader_settings:saveSetting("screensaver_delay", "tap")
        G_reader_settings:flush()
        logger.info("Dashboard: screensaver_delay set to tap")
    end

    -- RTC 唤醒调度（支持 RTC 唤醒的设备用 early-wake / suspend 处理，否则仅靠启动与手动拉取）
    self.wakeup = Device.wakeup_mgr
    if self.wakeup then
        self.wake_callback = function()
            logger.info("Dashboard: RTC wakeup", os.time())
            traceWindow(90)
            -- 唤醒时不刷屏：屏幕本来就停在上一次的画报上（e-ink 不掉电不重绘），
            -- 整轮唤醒只在新画报到达时刷一次。
            self.wake_target = nil
            -- 唤醒第一件事：用旧画报零刷新铺满屏。之后 WiFi 恢复可能要临时切 active，
            -- 那时 KOReader 会 resume 重绘，但有这块 covers_fullscreen 的画面层在栈顶，
            -- 首页与状态栏都不会被画出来，用户看到的始终是那张画报。
            self:_pinFrame()
            self:_hideNativeStatusBar()
            UIManager:nextTick(function() self:_scheduleWake() end)
            if not self:_enabled() then
                -- 暂停期心跳：只问一次调度，不拉图、不刷屏。若 NAS 已恢复启用，
                -- 这里立刻接回正常拉图流程，不必再等下一个心跳。
                self:_restoreWakeWifi(function()
                    self:_syncSchedule()
                    if self:_enabled() then
                        UIManager:scheduleIn(FETCH_DELAY, function() self:_fetchPaper(true) end)
                    else
                        self:_finishWifiWake()
                    end
                end)
                return
            end
            self:_restoreWakeWifi(function()
                UIManager:scheduleIn(FETCH_DELAY, function() self:_fetchPaper(true) end)
            end)
        end
        local powerd = Device:getPowerDevice()
        local original_check = powerd.checkUnexpectedWakeup
        powerd.checkUnexpectedWakeup = function(device_powerd)
            local state = device_powerd:getPowerdState()
            local queue = self.wakeup._task_queue
            local task = queue and queue[1]
            local now = os.time()
            if (state == "screenSaver" or state == "suspended")
                and task and task.callback == self.wake_callback
                and task.epoch > now and task.epoch - now <= 90 then
                logger.info("Dashboard: handling early RTC wake", task.epoch - now)
                self.wake_callback()
                self.wakeup:removeTasks(nil, self.wake_callback)
                return
            end
            return original_check(device_powerd)
        end
        local original_ready = powerd.readyToSuspend
        powerd.readyToSuspend = function(device_powerd, delay)
            if self.wake_target and self.wake_target <= os.time() then
                self:_scheduleWake(true)
            end
            return original_ready(device_powerd, delay)
        end
        self:_scheduleWake()
    else
        logger.warn("Dashboard: WakeupMgr unavailable (no RTC wake on this device)")
    end

    self.ui.menu:registerToMainMenu(self)
    self.last_mtime = self:_imageMtime()
    self:_schedule()
    -- 启动即对齐一次：刚装好或重启后不必等下一个唤醒点；此时 WiFi 通常已由 KOReader 恢复。
    -- 暂停状态下只同步节奏、不拉图，免得白跑一趟。
    if self:_baseUrl() then
        UIManager:scheduleIn(FETCH_DELAY, function()
            -- 先对齐节奏再决定要不要拉图：本地残留的 enabled 可能已经过时
            self:_syncSchedule()
            if self:_enabled() then
                self:_fetchPaper(true)
            else
                self:_scheduleWake()
            end
        end)
    end
    -- KOReader 启动脚本已经 hide 过一次原生状态栏，这里补一次：
    -- 热重启插件时系统可能刚把它 show 回来，画报上就会多出右上角那条
    self:_hideNativeStatusBar()
    logger.info("Dashboard: plugin started")
end

-- 北京时间某天的某个分钟数 -> epoch 秒（当天偏移 day: 0 今天 / 1 明天）
function Dashboard:_beijingSlotEpoch(day, minute)
    local now = os.time()
    local p = os.date("!*t", now)
    local nowMin = (p.hour * 60 + p.min + 8 * 60) % 1440
    local todayStart = now - (nowMin * 60 + p.sec)
    return todayStart + day * 86400 + minute * 60
end

-- 下一个「出报时刻」：daily 模式按钟点列表，interval 模式按固定间隔。
-- 返回生图点 epoch 秒；跳过静默时段。设备实际拉图发生在生图点 + FETCH_LAG 秒。
function Dashboard:_nextPaperSlot(now)
    local lead = MIN_WAKE_LEAD - FETCH_LAG + FETCH_DELAY
    if self:_mode() == "daily" then
        local times = self:_dailyTimes()
        local best = nil
        for _, item in ipairs(times) do
            local h, m = item:match("(%d+):(%d+)")
            if h and m then
                local minute = tonumber(h) * 60 + tonumber(m)
                for _, day in ipairs({0, 1}) do
                    local epoch = self:_beijingSlotEpoch(day, minute)
                    if epoch > now + lead and (not best or epoch < best) and not self:_inQuiet(epoch) then
                        best = epoch
                    end
                end
            end
        end
        return best
    end
    local step = self:_intervalMinutes() * 60
    local slot = math.floor((now + lead) / step) * step + step
    local guard = 0
    while self:_inQuiet(slot) and guard < 200 do
        slot = slot + step
        guard = guard + 1
    end
    return slot
end

-- 按统一调度对齐下一个唤醒点，并跳过静默时段
function Dashboard:_scheduleWake(before_suspend)
    local now = os.time()
    local threshold = before_suspend and now + MIN_WAKE_LEAD or now - 90
    if self.wake_target and self.wake_target >= threshold then return end
    self.wakeup:removeTasks(nil, self.wake_callback)

    if not self:_enabled() then
        -- 自动更新已暂停：不再按 interval 白唤醒拉图，只留一条低频心跳去问 NAS「恢复了没有」。
        -- 心跳不受静默时段限制，否则夜里暂停、早上恢复也会一直同步不到。
        self.wake_target = now + HEARTBEAT_SEC
        self.wakeup:addTask(HEARTBEAT_SEC, self.wake_callback)
        logger.info("Dashboard: paused, heartbeat in", HEARTBEAT_SEC)
        return
    end

    local slot = self:_nextPaperSlot(now)
    if not slot then
        -- 没有可用的出报时刻（例如 daily 但时间全落在静默段），稍后重试
        UIManager:scheduleIn(300, function() self.wake_target = nil; self:_scheduleWake() end)
        return
    end
    -- 拉图时刻 = 生图点 + FETCH_LAG 秒；唤醒比拉图早 FETCH_DELAY 秒（留给 WiFi 恢复）
    self.wake_target = slot + FETCH_LAG - FETCH_DELAY
    self.wakeup:addTask(self.wake_target - now, self.wake_callback)
    logger.info("Dashboard: RTC target", self.wake_target, "mode", self:_mode(), "fetch lag", FETCH_LAG)
end

-- 等待 WiFi / 拉图期间禁止自动休眠：屏保态最长要等 75 秒，中途被自动休眠
-- 打断的话轮询回调再也不会触发，这一轮就永远卡住、也不再排下一次唤醒。
function Dashboard:_holdAwake()
    pcall(function()
        local p = Device:getPowerDevice()
        if p then
            if p.setAutoSuspend then p:setAutoSuspend(false) end
            if p.disableAutoSuspend then p:disableAutoSuspend() end
        end
    end)
end

function Dashboard:_releaseAwake()
    pcall(function()
        local p = Device:getPowerDevice()
        if p then
            if p.setAutoSuspend then p:setAutoSuspend(true) end
            if p.enableAutoSuspend then p:enableAutoSuspend() end
        end
    end)
end

-- 唤醒后优先在屏保态直接恢复 WiFi：kindleEnableWifi 走 lipc，无需把设备切到 active。
-- 只有当屏保态直连确实失败时，才短暂进 active 恢复 WiFi，且整个期间由旧画报遮罩覆盖。
function Dashboard:_restoreWakeWifi(on_ready)
    if NetworkMgr:isConnected() then
        if on_ready then on_ready() end
        return
    end
    self:_holdAwake()
    NetworkMgr:restoreWifiAsync()
    pcall(function() NetworkMgr:scheduleConnectivityCheck() end)
    self.wifi_wait_start = os.time()
    self.wifi_stage = "screenSaver"
    self:_pollWifiReady(on_ready)
end

function Dashboard:_pollWifiReady(on_ready)
    if not self.wifi_wait_start then return end
    local elapsed = os.time() - self.wifi_wait_start
    if NetworkMgr:isConnected() then
        local stage = self.wifi_stage
        self.wifi_wait_start = nil
        -- 保留 wifi_stage / wifi_wake_deadline，交由 _finishPaperFetch 拉完图后统一回屏保并关 WiFi
        logger.info("Dashboard: wifi ready in", elapsed, "stage", stage)
        -- 联网是系统重新 show 原生状态栏最常见的时机，连上就立刻压回去
        self:_hideNativeStatusBar()
        if on_ready then on_ready() end
        return
    end
    local powerd = Device:getPowerDevice()
    if self.wifi_stage == "screenSaver" and elapsed >= WIFI_SILENT_LIMIT then
        -- 屏保态直连失败：短暂切 active 恢复 WiFi。此刻屏幕上仍是当前画报
        -- （KOReader 屏保或插件画面层），resume 不会重绘，所以不需要任何遮罩刷新。
        self.wifi_stage = "active"
        self.wifi_wake_deadline = os.time() + WIFI_ACTIVE_LIMIT
        -- 切 active 会让 KOReader resume 并重绘 ReaderUI：先把画面层顶到栈顶（零刷新），
        -- 这样首页、标题栏、状态栏都被挡住，屏幕上一直是旧画报，直到新图到达才全刷一次。
        self:_pinFrame()
        logger.info("Dashboard: fallback to active for Wi-Fi")
        powerd:toggleSuspend()
    elseif self.wifi_stage == "active" and elapsed >= WIFI_SILENT_LIMIT + WIFI_ACTIVE_LIMIT then
        -- 彻底超时：回屏保并兜底拉一次，画面仍是当前画报
        logger.warn("Dashboard: wifi restore timed out")
        self.wifi_wait_start = nil
        self.wifi_stage = nil
        self.wifi_wake_deadline = nil
        self:_finishWifiWake()
        if on_ready then on_ready() end
        return
    end
    UIManager:scheduleIn(WIFI_RETRY_SEC, function() self:_pollWifiReady(on_ready) end)
end

function Dashboard:_finishWifiWake()
    self.wifi_wake_deadline = nil
    self.wifi_wait_start = nil
    self.wifi_stage = nil
    self:_releaseAwake()
    local powerd = Device:getPowerDevice()
    if powerd:getPowerdState() == "active" then
        -- 回屏保前先收掉 KOReader 自己的屏保 widget，并把 screen_saver_mode 置真。
        -- 否则 Kindle:intoScreenSaver 会走 Screensaver:setup/show：在墨水屏上
        -- 它必然先 Screen:clear() 闪白、再从画报目录随机挑一张画上来，
        -- 把刚刷好的新画报盖回成旧图 —— 用户看到的就是
        -- 「闪几下旧图 → 闪一下桌面 → 闪几下新图」。
        local ss = Screensaver.screensaver_widget
        if ss then pcall(function() UIManager:close(ss) end) end
        Device.screen_saver_mode = true
        logger.info("Dashboard: leaving active -> back to screensaver")
        powerd:toggleSuspend()
    end
end

function Dashboard:onSuspend()
    self:_hideNativeStatusBar()
    if self.wakeup then self:_scheduleWake(true) end
end

-- 唤醒过渡期间（正在恢复 WiFi / 刚从 active 回来）KOReader 会 resume 并重绘界面。
-- 这里把画面层重新顶到栈顶，保证任何时候都不会把首页和状态栏画出来。
function Dashboard:onResume()
    if self.wifi_stage or self.wifi_wake_deadline then
        self:_pinFrame()
    end
end

function Dashboard:_imageMtime()
    local ok, attr = pcall(lfs.attributes, IMAGE, "modification")
    if ok and attr then return attr end
    return 0
end

function Dashboard:_schedule()
    UIManager:scheduleIn(POLL_SEC, function() self:_tick() end)
end

function Dashboard:_tick()
    if self.wakeup then self:_scheduleWake() end
    local mt = self:_imageMtime()
    if mt > 0 and mt ~= self.last_mtime then
        self.last_mtime = mt
        -- 只在屏保/休眠状态重绘：正在阅读（active）时只记录新图，不弹画报打断用户。
        -- 自己拉图写盘时已在 _finishPaperFetch 里刷过屏，并同步了 last_mtime，
        -- 所以这里只处理「外部改动了图片文件」的情况，不会重复刷同一张。
        local powerd = Device:getPowerDevice()
        local state = powerd and powerd:getPowerdState()
        if state == "screenSaver" or state == "suspended" or self.wifi_wake_deadline then
            self:_showFrame("full")
        else
            logger.info("Dashboard: image updated while active, skip redraw")
        end
        if self.wifi_wake_deadline then self:_finishWifiWake() end
    elseif self.wifi_wake_deadline and os.time() >= self.wifi_wake_deadline then
        self:_finishWifiWake()
    end
    self:_schedule()
end

-- 菜单「刷新看板」：把当前画报重新刷上屏（阅读态下由用户主动触发，可接受一次全刷）
function Dashboard:_refreshScreensaver()
    self.last_mtime = self:_imageMtime()
    self:_showFrame("full")
end

-- ---------- 设置菜单 ----------

function Dashboard:_setHost()
    local dialog
    dialog = InputDialog:new{
        title = _("NAS IP 地址"),
        input = self:_host(),
        input_hint = "192.168.1.215",
        description = _("纸间 NAS 的局域网 IP 地址（不含端口）"),
        buttons = {
            {{
                text = _("取消"),
                callback = function() UIManager:close(dialog) end,
            }, {
                text = _("确定"),
                is_enter_default = true,
                callback = function()
                    local v = (dialog:getInputText() or ""):gsub("^%s+", ""):gsub("%s+$", "")
                    G_reader_settings:saveSetting(K_HOST, v)
                    G_reader_settings:flush()
                    UIManager:close(dialog)
                    self:_toast(_("NAS 地址已保存"))
                end,
            }},
        },
    }
    UIManager:show(dialog)
    dialog:onShowKeyboard()
end

function Dashboard:_setPort()
    local dialog
    dialog = InputDialog:new{
        title = _("NAS 端口"),
        input = self:_port(),
        input_hint = DEFAULT_PORT,
        description = _("纸间服务的端口，默认 18188"),
        buttons = {
            {{
                text = _("取消"),
                callback = function() UIManager:close(dialog) end,
            }, {
                text = _("确定"),
                is_enter_default = true,
                callback = function()
                    local v = (dialog:getInputText() or ""):gsub("%s+", "")
                    if v ~= "" and tonumber(v) then
                        G_reader_settings:saveSetting(K_PORT, v)
                        G_reader_settings:flush()
                        self:_toast(_("端口已保存"))
                    else
                        self:_toast(_("端口无效"))
                    end
                    UIManager:close(dialog)
                end,
            }},
        },
    }
    UIManager:show(dialog)
    dialog:onShowKeyboard()
end

function Dashboard:_setToken()
    local dialog
    dialog = InputDialog:new{
        title = _("设备配对码"),
        input = self:_token(),
        input_hint = "ABCD2345",
        description = _("在 NAS 管理页「设备管理」里复制这台设备的配对码；留空则显示默认画报。"),
        buttons = {
            {{
                text = _("取消"),
                callback = function() UIManager:close(dialog) end,
            }, {
                text = _("确定"),
                is_enter_default = true,
                callback = function()
                    local v = (dialog:getInputText() or ""):gsub("%s+", ""):upper()
                    G_reader_settings:saveSetting(K_TOKEN, v)
                    G_reader_settings:flush()
                    UIManager:close(dialog)
                    self:_toast(v ~= "" and _("配对码已保存") or _("已清空配对码，改用默认画报"))
                end,
            }},
        },
    }
    UIManager:show(dialog)
    dialog:onShowKeyboard()
end

function Dashboard:_setQuiet()
    local hh = function(m) return string.format("%02d", math.floor(m / 60)) end
    local mm = function(m) return string.format("%02d", m % 60) end
    local dialog
    dialog = InputDialog:new{
        title = _("静默时段（北京时间）"),
        input = string.format("%s:%s-%s:%s", hh(self:_quietStart()), mm(self:_quietStart()),
                              hh(self:_quietEnd()), mm(self:_quietEnd())),
        input_hint = "00:30-07:00",
        description = _("格式 HH:MM-HH:MM，时段内不唤醒更新"),
        buttons = {
            {{
                text = _("取消"),
                callback = function() UIManager:close(dialog) end,
            }, {
                text = _("确定"),
                is_enter_default = true,
                callback = function()
                    local v = dialog:getInputText() or ""
                    local sh, sm, eh, em = v:match("(%d%d):(%d%d)%s*-%s*(%d%d):(%d%d)")
                    if sh and sm and eh and em then
                        local s = tonumber(sh) * 60 + tonumber(sm)
                        local e = tonumber(eh) * 60 + tonumber(em)
                        G_reader_settings:saveSetting(K_QUIET_START, s)
                        G_reader_settings:saveSetting(K_QUIET_END, e)
                        self:_bumpVersion()
                        self.wake_target = nil
                        self:_toast(_("静默时段已保存，正在同步到 NAS"))
                    else
                        self:_toast(_("格式不正确"))
                    end
                    UIManager:close(dialog)
                end,
            }},
        },
    }
    UIManager:show(dialog)
    dialog:onShowKeyboard()
end

-- 本地改动调度后刷新版本并推给 NAS（谁新用谁）
function Dashboard:_bumpVersion()
    -- 设备时钟可能慢于 NAS，至少比最近见过的 NAS 版本更新，保证本地改动能被采纳
    local remote = tonumber(self:_get(K_REMOTE_VERSION, 0)) or 0
    local ver = math.max(os.time() * 1000, self:_version() + 1, remote + 1)
    G_reader_settings:saveSetting(K_VERSION, ver)
    G_reader_settings:saveSetting(K_REMOTE_VERSION, ver)
    G_reader_settings:flush()
    self:_pushSchedule()
end

function Dashboard:_setMode(mode)
    G_reader_settings:saveSetting(K_MODE, mode)
    self:_bumpVersion()
    self.wake_target = nil
    self:_toast(mode == "daily" and _("已切换为每日定时，正在同步到 NAS") or _("已切换为固定间隔，正在同步到 NAS"))
end

function Dashboard:_setInterval()
    local dialog
    dialog = InputDialog:new{
        title = _("固定间隔（分钟）"),
        input = tostring(self:_intervalMinutes()),
        input_hint = "360",
        description = _("每隔多少分钟唤醒拉取一次，5–1440"),
        buttons = {
            {{
                text = _("取消"),
                callback = function() UIManager:close(dialog) end,
            }, {
                text = _("确定"),
                is_enter_default = true,
                callback = function()
                    local v = tonumber((dialog:getInputText() or ""):gsub("%s+", ""))
                    if v and v >= 5 and v <= 1440 then
                        G_reader_settings:saveSetting(K_INTERVAL, math.floor(v))
                        self:_bumpVersion()
                        self.wake_target = nil
                        self:_toast(_("间隔已保存，正在同步到 NAS"))
                    else
                        self:_toast(_("请输入 5–1440 之间的数字"))
                    end
                    UIManager:close(dialog)
                end,
            }},
        },
    }
    UIManager:show(dialog)
    dialog:onShowKeyboard()
end

function Dashboard:_setDailyTimes()
    local dialog
    dialog = InputDialog:new{
        title = _("每日出报时间（北京时间）"),
        input = table.concat(self:_dailyTimes(), ", "),
        input_hint = "07:30, 21:00",
        description = _("逗号分隔，最多 12 个时间点"),
        buttons = {
            {{
                text = _("取消"),
                callback = function() UIManager:close(dialog) end,
            }, {
                text = _("确定"),
                is_enter_default = true,
                callback = function()
                    local raw = dialog:getInputText() or ""
                    local list = {}
                    for item in raw:gmatch("[^,]+") do
                        local t = item:match("^%s*(%d%d):(%d%d)%s*$")
                        if t then
                            local h, m = item:match("(%d+):(%d+)")
                            local hn, mn = tonumber(h), tonumber(m)
                            if hn and mn and hn < 24 and mn < 60 then list[#list + 1] = t end
                        end
                    end
                    if #list > 0 then
                        G_reader_settings:saveSetting(K_DAILY_TIMES, table.concat(list, ","))
                        self:_bumpVersion()
                        self.wake_target = nil
                        self:_toast(_("出报时间已保存，正在同步到 NAS"))
                    else
                        self:_toast(_("时间格式不正确"))
                    end
                    UIManager:close(dialog)
                end,
            }},
        },
    }
    UIManager:show(dialog)
    dialog:onShowKeyboard()
end

function Dashboard:_scheduleSubmenu()
    local function modeItem(mode, label)
        return {
            text = label,
            checked_func = function() return self:_mode() == mode end,
            callback = function() self:_setMode(mode) end,
        }
    end
    return {
        modeItem("interval", _("固定间隔")),
        modeItem("daily", _("每日定时")),
        {
            text_func = function() return string.format(_("间隔：%d 分钟"), self:_intervalMinutes()) end,
            enabled_func = function() return self:_mode() == "interval" end,
            callback = function() self:_setInterval() end,
        },
        {
            text_func = function()
                local times = self:_dailyTimes()
                return _("每日时间：") .. (#times > 0 and table.concat(times, ", ") or _("未设置"))
            end,
            enabled_func = function() return self:_mode() == "daily" end,
            callback = function() self:_setDailyTimes() end,
        },
    }
end

function Dashboard:_showGuide()
    local text = _([[
纸间画报 · 使用说明

这个插件只负责「去服务端拿画报、显示在屏幕上」，本身不带内容。它必须配一台已经装好纸间服务端的机器（NAS）才能工作——单独装了不会有任何画面。

第一步 · 准备服务端
在部署了纸间服务端的机器上，用浏览器打开它的管理页。服务端的部署方法见插件仓库 README：
  github.com/SmartAly/paperframe-dashboard.koplugin

第二步 · 找到地址
管理页底部有「在画报设备上自动收图 · 接入指南」，展开后有一个二维码和一行地址，例如：
  http://192.168.1.10
手机扫码可直接打开管理页；地址就是这台服务端的局域网地址。

第三步 · 回到这里配置
在本菜单「纸间设置」里：
  · NAS 地址 —— 填上面那行地址（含 http:// 也可以）
  · 端口 —— 默认 18188
  · 设备配对码 —— 想让这台设备显示独立内容，就在管理页「设备管理」添加设备、复制配对码填这里；留空则显示默认画报
  · 出报节奏 / 静默时段 —— 在管理页改会自动同步到这里，这里改也会同步回去
填好后点「测试连接」，通了就会按出报节奏自动收图。

常见问题
· 提示连接失败：确认服务端已开机、两端在同一局域网、IP 和端口没写错。
· 一直没新图：画报是在服务端生成的，先去管理页点「立即出报」。设备只显示已生成的画报。
· 设备与服务端时间差太远会影响节奏同步，建议两端都开网络自动对时。
]])
    UIManager:show(TextViewer:new{
        title = _("纸间画报 · 使用说明"),
        text = text,
    })
end

function Dashboard:_testConnection()
    local base = self:_baseUrl()
    if not base then self:_toast(_("请先设置 NAS 地址（见「使用说明」）")); return end
    local md5 = self:_fetchText(base .. "/paper.md5")
    if md5 then
        self:_toast(_("连接成功"))
    else
        self:_toast(_("连接失败，请检查 IP 与端口"))
    end
end

function Dashboard:addToMainMenu(menu_items)
    local hh = function(m) return string.format("%02d", math.floor(m / 60)) end
    local mm = function(m) return string.format("%02d", m % 60) end
    menu_items.paperframe = {
        -- 菜单标题带上版本：KOReader 的「更多工具」里看不到插件列表，
        -- 不带版本就没法判断设备上跑的到底是哪一版。
        text = _("纸间设置") .. "  v" .. PLUGIN_VERSION,
        sorting_hint = "tools",
        sub_item_table = {
            {
                text_func = function()
                    local h = self:_host()
                    return _("NAS 地址：") .. (h ~= "" and h or _("未设置"))
                end,
                callback = function() self:_setHost() end,
            },
            {
                text_func = function() return _("端口：") .. self:_port() end,
                callback = function() self:_setPort() end,
            },
            {
                text_func = function()
                    local t = self:_token()
                    return _("设备配对码：") .. (t ~= "" and t or _("未设置（默认画报）"))
                end,
                callback = function() self:_setToken() end,
            },
            {
                text_func = function()
                    if self:_mode() == "daily" then
                        return _("出报节奏：每日定时")
                    end
                    return string.format(_("出报节奏：每 %d 分钟"), self:_intervalMinutes())
                end,
                sub_item_table = self:_scheduleSubmenu(),
            },
            {
                text_func = function()
                    return string.format(_("静默时段：%s:%s-%s:%s"),
                        hh(self:_quietStart()), mm(self:_quietStart()),
                        hh(self:_quietEnd()), mm(self:_quietEnd()))
                end,
                callback = function() self:_setQuiet() end,
            },
            { text = _("测试连接"), callback = function() self:_testConnection() end },
            { text = _("立即刷新画报"), callback = function() self:_fetchPaper() end },
            { text = _("刷新看板"), callback = function() self:_refreshScreensaver() end },
            { text = _("使用说明"), callback = function() self:_showGuide() end },
            -- 版本行放最后，点一下不会有任何动作，只是让版本号随手可查
            { text = _("插件版本：v") .. PLUGIN_VERSION, keep_menu_open = true, callback = function() end },
        },
    }
end

return Dashboard
