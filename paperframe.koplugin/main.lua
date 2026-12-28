-- dashboard.koplugin —— 纸间画报 KOReader 插件（通用版）
-- 职责：从纸间服务端拉取最新画报，检测更新后重绘屏保（保持壁纸常驻，不露 KOReader 界面）
-- 配置在插件菜单里设置：服务端地址、端口、出报节奏、静默时段
-- 服务端接口：/paper.md5（版本探测）、/paper.png（灰度画报）、/schedule（NAS 单向下发节奏），均无需密码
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
local WIFI_SILENT_LIMIT = 8     -- 屏保态直连只试 8 秒。实测（10:05/10:10/10:15/10:41 四轮）
                                -- 屏保态直连从来没连上过，每次都是切 active 后 2~4 秒才连上；
                                -- 之前等 30~75 秒纯属空耗，把换图时间往后拖，还容易被系统
                                -- 半路休眠打断。画面层已经压住屏幕，切 active 不会露出界面。
local WIFI_ACTIVE_LIMIT = 55    -- 降级 active 态最多等 55 秒
local SYNC_RETRY_SEC = 5        -- 节奏同步失败后的重试间隔（覆盖 WiFi 恢复 8~9 秒的时序）
local SYNC_RETRY_MAX = 4        -- 最多重试 4 次，约 20 秒
local DEFAULT_PORT = "18188"

-- 配置项存进 G_reader_settings，跨重启保留
local K_HOST = "paperframe_host"
local K_PORT = "paperframe_port"
local K_TOKEN = "paperframe_token"               -- 设备配对码：填了就走 /d/<token>/ 独立内容，不填走默认画报
-- 调度字段与 NAS /schedule 同名同义；NAS 是唯一事实源，本地只作缓存，不参与版本号仲裁
local K_MODE = "paperframe_mode"                 -- "interval" | "daily"
local K_INTERVAL = "paperframe_interval_minutes"
local K_DAILY_TIMES = "paperframe_daily_times"   -- 逗号分隔的 HH:MM
local K_QUIET_START = "paperframe_quiet_start"   -- 北京时间分钟数
local K_QUIET_END = "paperframe_quiet_end"
local K_VERSION = "paperframe_schedule_version"  -- 最近一次从 NAS 采纳的版本号（仅诊断用）
local K_REMOTE_VERSION = "paperframe_remote_schedule_version" -- 同上，旧字段保留兼容
local K_LEGACY_WAKE = "paperframe_wake_minutes"  -- 旧字段，仅用于一次性迁移
local K_ENABLED = "paperframe_enabled"           -- 到点自动更新开关，与 NAS 的 enabled 同步
local HEARTBEAT_SEC = 6 * 3600                   -- 暂停期心跳：只问一次状态，不拉图
local PLUGIN_VERSION = "0.2.9"                   -- 必须与 _meta.lua 的 version 一致（门禁会校验）

-- 插件自更新：设备只问 NAS「你这儿是哪一版」，拿到新版就逐文件覆盖下面这两个文件。
-- 不直连 GitHub——Kindle 没有 VPN，国内到 GitHub 基本不可用，只会把唤醒拖成超时。
local PLUGIN_DIR = (function()
    local info = debug.getinfo(1, "S") or {}
    return ((info.source or ""):match("^@(.+)/[^/]+$")) or ""
end)()
local K_PLUGIN_LATEST = "paperframe_plugin_latest"   -- NAS 上插件的最新版本号（随 /schedule 下发）
local K_UPDATE_DIR = "paperframe_plugin_update_dir"  -- 仅自测/特殊部署用：覆盖插件目录

-- 版本号按数字段比，不按字符串比：0.2.10 必须大于 0.2.9
local function compareVersion(a, b)
    local function parts(v)
        local out = {}
        for n in tostring(v):gmatch("%d+") do out[#out + 1] = tonumber(n) end
        return out
    end
    local x, y = parts(a), parts(b)
    for i = 1, 3 do
        local xi, yi = x[i] or 0, y[i] or 0
        if xi ~= yi then return xi < yi and -1 or 1 end
    end
    return 0
end

local Dashboard = WidgetContainer:extend{
    name = "paperframe",
    is_doc_only = false,
    last_mtime = 0,
    fetching = false,
    -- 用户已接管设备（手动唤醒后点掉画报 / 比闹钟早醒）。置真后这轮收尾只清状态，
    -- 绝不 toggleSuspend，也不再把画报顶回栈顶盖住阅读界面。
    user_took_over = false,
    -- 上一次成功问过 NAS（md5 拿到了）的时刻：阅读中静默预取按它判断「够一个间隔了没有」。
    last_fetch_at = 0,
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
function Dashboard:_latestPluginVersion() return tostring(self:_get(K_PLUGIN_LATEST, "")) end
function Dashboard:_pluginDir()
    local dir = tostring(self:_get(K_UPDATE_DIR, ""))
    if dir ~= "" then return dir end
    return PLUGIN_DIR
end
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

-- 原生状态栏被隐藏后画报自己印电量：拉图时把 0–100 一起带回 NAS，
-- 下次出图页脚就能显示「电量 87%」。取不到就返回空，不影响拉图。
function Dashboard:_batteryQuery()
    local ok, level = pcall(function()
        local powerd = Device:getPowerDevice()
        if not powerd then return nil end
        if powerd.getCapacity then return powerd:getCapacity() end
        if powerd.getBatteryLevel then return powerd:getBatteryLevel() end
        return nil
    end)
    if ok and type(level) == "number" and level >= 0 and level <= 100 then
        return "?battery=" .. tostring(math.floor(level + 0.5))
    end
    return ""
end

-- ---------- 跨平台电源状态 ----------
-- Kindle 的 KindlePowerD 独有 getPowerdState / toggleSuspend / checkUnexpectedWakeup /
-- readyToSuspend；Kobo、Android、PocketBook 等平台没有这些方法。直接调用的话，非 Kindle
-- 设备一拉图就抛 "attempt to call a nil value"，连 10 秒轮询都会停摆。
-- 这里统一做能力探测：Kindle 走原方法，其余平台退回 KOReader 通用的 Device.screen_saver_mode
-- （frontend/ui/screensaver.lua 进屏保时置真、退出时置假，各平台一致）。
local function has_method(obj, name)
    return obj ~= nil and type(obj[name]) == "function"
end

-- 归一化电源状态，返回值与 Kindle 的 getPowerdState 同义：
-- "screenSaver"（屏保/休眠，可以整屏刷新）或 "active"（用户正在使用，不许打扰）
function Dashboard:_powerState()
    local powerd = Device:getPowerDevice()
    if has_method(powerd, "getPowerdState") then
        local ok, state = pcall(powerd.getPowerdState, powerd)
        if ok and state then return state end
    end
    if Device.screen_saver_mode then return "screenSaver" end
    return "active"
end

-- 只有 Kindle 能在屏保态与 active 之间切换；其他平台返回 false，
-- 由 KOReader 自己的自动休眠逻辑负责进出屏保。
function Dashboard:_canToggleSuspend()
    return has_method(Device:getPowerDevice(), "toggleSuspend")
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
    -- NAS 上插件是哪一版：/schedule 顺带下发，菜单据此显示「有新版本」
    local pv = tostring(s.plugin_version or "")
    if pv:match("^%d+%.%d+%.%d+$") then G_reader_settings:saveSetting(K_PLUGIN_LATEST, pv) end
    if type(s.enabled) == "boolean" then
        G_reader_settings:saveSetting(K_ENABLED, s.enabled)
    else
        -- 老服务端（0.8.25 及更早）的 /schedule 不带 enabled：暂停语义无从确认。
        -- 此时一律按「开启」处理，免得本地残留的 false 把设备锁进 6 小时心跳、再也拉不到新图。
        G_reader_settings:saveSetting(K_ENABLED, true)
    end
    G_reader_settings:flush()
end

-- 采纳 NAS 下发的节奏后清掉旧 RTC 闹钟并立即重排
function Dashboard:_rescheduleWake()
    self.wake_target = nil
    if self.wakeup then self:_scheduleWake() end
end

-- NAS 是节奏的唯一事实源：设备只把 /schedule 当缓存，绝不拿本地时钟造版本号反推 NAS。
-- 每次联网（启动、网络恢复、测试连接、拉图前、暂停心跳）都无条件采纳 NAS 下发值；
-- 失败时短间隔重试，覆盖「开机同步早于 WiFi 恢复」的时序（实测恢复需 8~9 秒，启动只等 4 秒）。
function Dashboard:_syncSchedule(retry_left)
    local base = self:_baseUrl()
    if not base or not json then return end
    local body = self:_fetchText(base .. "/schedule")
    if not body then
        logger.warn("Dashboard: sync schedule failed")
        local left = (retry_left or SYNC_RETRY_MAX) - 1
        if left > 0 and not self.sync_retry_scheduled then
            self.sync_retry_scheduled = true
            UIManager:scheduleIn(SYNC_RETRY_SEC, function()
                self.sync_retry_scheduled = false
                self:_syncSchedule(left)
            end)
        end
        return
    end
    local ok, remote = pcall(function() return json.decode(body) end)
    if not ok or type(remote) ~= "table" then
        logger.warn("Dashboard: bad schedule payload")
        return
    end
    self:_applySchedule(remote)
    self:_rescheduleWake()
    logger.info("Dashboard: schedule pulled from NAS", tostring(remote.schedule_version))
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
    -- 用户已经接管（点掉画报开始看书）：不许再把画报顶回栈顶盖住阅读界面
    if self.user_took_over then return false end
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
        -- 画面层已经不在栈里了（KOReader 收 modal 时会把它关掉，而 frame_widget
        -- 还留着旧引用）。这时候再「什么都不做」等于屏幕裸奔：重绘守卫查不到它、
        -- 状态栏和首页就会画出来。必须重建一块压回栈顶，仍然零刷新。
        logger.info("Dashboard: frame layer lost, re-pin")
        self.frame_widget = nil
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
    -- 先记下新画面层再 show：重绘守卫会拿 frame_widget 判断「这块是不是自己的」，
    -- 若先 show 再赋值，过渡期里的 show 钩子会把旧画面层又顶回栈顶。
    local old = self.frame_widget
    self.frame_widget = frame
    UIManager:show(frame, refreshtype or "full")
    if old then UIManager:close(old) end
    return true
end

function Dashboard:_dismissFrame()
    if not self.frame_widget then return end
    -- 用户自己点了屏幕 = 设备归用户了。这轮拉图收尾不许再把设备关回屏保，
    -- 否则用户唤醒后最多 55 秒（WIFI_ACTIVE_LIMIT）就会被踢回锁屏。
    self.user_took_over = true
    -- 先把 frame_widget 置空，重绘守卫才肯放行关层后的重绘（否则界面会停在画报上）
    local frame = self.frame_widget
    self.frame_widget = nil
    UIManager:close(frame)
    -- 顺手把 KOReader 自己的屏保也收掉，让用户能回到正常界面
    pcall(function() Screensaver:close_widget() end)
    Device.screen_saver_mode = false
    UIManager:setDirty("all", "full")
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

-- 唤醒过渡窗口：从 RTC 唤醒到回屏保这一小段时间里，屏幕上只允许有画报。
-- 这段时间 KOReader 会自己 resume、重画首页、重挂状态栏，PW2 上状态栏甚至会被
-- 重新 show 到画面层**上面**（比 PW3 多两次全刷，实测 11:20:17 那一轮）。
function Dashboard:_inTransition()
    return self.pf_transition_until ~= nil and os.time() <= self.pf_transition_until
end

-- 重绘守卫：画面层在栈顶时，把「画不到用户眼前」的重绘全部吞掉。
-- 画面层的 modal + covers_fullscreen 只对 setDirty("all") 有效；KOReader 单独重绘
-- 某个 widget 时（右上角状态栏更新 WiFi 图标就是这么做的），_repaint 从那个 widget
-- 开始画，直接绕过全屏遮罩，于是画报右上角露出半条状态栏。
-- 另一类多余闪烁是 setDirty("all", "full")：整屏全刷一次，屏幕上还是同一张画报，
-- 用户看到的只是白闪。画报层盖着的时候这两种重绘都没有意义。
function Dashboard:_installPaintGuard()
    if UIManager._pf_paint_guard then return end
    UIManager._pf_paint_guard = true
    local orig = UIManager.setDirty
    local orig_show = UIManager.show
    local owner = self
    local function stack_index(stack, widget)
        if not stack then return nil end
        for i = 1, #stack do
            if stack[i] and stack[i].widget == widget then return i end
        end
        return nil
    end
    UIManager.setDirty = function(ui, widget, refreshtype, refreshregion, refreshdither)
        local frame = owner.frame_widget
        if frame then
            local fidx = stack_index(ui._window_stack, frame)
            if fidx then
                -- setDirty(nil, ...) 与 setDirty("all", ...) 等价，都是整屏重绘
                if widget == "all" or widget == nil then
                    if refreshtype == "full" then
                        logger.info("[GUARD] drop full repaint of all")
                        return
                    end
                elseif type(widget) == "table" and widget ~= frame then
                    local widx = stack_index(ui._window_stack, widget)
                    -- 只在画报层下方时才吞：上方的对话框、菜单必须正常画
                    if widx and widx < fidx then
                        logger.info("[GUARD] drop repaint below frame", tostring(refreshtype))
                        return
                    end
                end
            end
        end
        return orig(ui, widget, refreshtype, refreshregion, refreshdither)
    end
    -- 唤醒过渡期内，KOReader 把状态栏之类的东西 show 到画面层上面时，
    -- 立刻把画面层重新顶回栈顶（零刷新）。过渡期没有用户交互，压住是安全的。
    UIManager.show = function(ui, widget, ...)
        local result = orig_show(ui, widget, ...)
        local frame = owner.frame_widget
        if frame and widget ~= frame and owner:_inTransition() then
            owner:_pinFrame()
        end
        return result
    end
end

-- 拉图结束后的画面/网络收尾：先把新画报刷上屏（唯一一次全刷），再回屏保。
-- 回屏保时不碰 screen_saver_mode、也不关屏保 widget，Kindle:intoScreenSaver 见
-- screen_saver_mode 为真就会跳过 Screensaver:setup/show，因此不会再有多余闪烁。
function Dashboard:_finishPaperFetch(updated)
    local state = self:_powerState()
    -- 唤醒过渡（wifi_stage/wifi_wake_deadline 非空）时设备可能正处于我们临时拉起的
    -- active 态，这时屏幕仍是画报、不是用户在阅读，必须刷；阅读态手动刷新才不弹画报。
    local wake_transition = self.wifi_stage ~= nil or self.wifi_wake_deadline ~= nil
    local was_screen = state == "screenSaver" or state == "suspended" or wake_transition
    local silent_wifi = self.wifi_stage == "screenSaver"
    -- 用户已接管时不许再刷画报：那一下会盖在正在看的书上
    if updated and was_screen and not self.user_took_over then self:_showFrame("full") end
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

    -- 拉图前先对齐 NAS 下发的节奏（覆盖后闹钟会在下次 tick 重排）
    self:_syncSchedule()

    local battery = self:_batteryQuery()
    local md5 = self:_fetchText(base .. "/paper.md5" .. battery)
    if not md5 then
        logger.warn("Dashboard: md5 fetch failed", base)
        if not silent then self:_toast(_("连接失败，请检查 IP 与端口")) end
        self.fetching = false
        self:_finishPaperFetch(false)
        return
    end
    md5 = md5:gsub("%s+", "")
    -- 问到 NAS 了就算一次拉图（哪怕哈希没变）：阅读中预取的间隔从这里起算
    self.last_fetch_at = os.time()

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
        local res, code = http.request{ url = base .. "/paper.png" .. battery, sink = ltn12.sink.table(chunks) }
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
                local state = has_method(self, "getPowerdState") and self:getPowerdState() or tostring(Device.screen_saver_mode)
                logger.info("[TRACE] powerd:toggleSuspend from " .. tostring(state), where())
            end
            return orig_toggle(self, ...)
        end
    end
    logger.info("[TRACE] installed")
end

-- ---------- 初始化 ----------

function Dashboard:init()
    installScreenTrace()
    -- 画面层在栈顶时吞掉下方重绘：状态栏与整屏白闪都靠它压住
    self:_installPaintGuard()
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
            -- 每一轮自动唤醒都从「用户没接管」开始（上一轮的手动唤醒不能带到这一轮）
            self.user_took_over = false
            traceWindow(90)
            -- 过渡期窗口：这 40 秒里屏幕上只允许有画报，期间被 show 出来的
            -- 状态栏/首页都会被立刻压回画面层下面
            self.pf_transition_until = os.time() + 40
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
        -- 这两个钩子只有 Kindle 的 KindlePowerD 有。Kobo 等平台虽然也有 wakeup_mgr，
        -- 但 powerd 上没有这两个方法：硬改写会把原方法变成 nil，闹钟回调里一调就崩。
        -- 没有钩子时 WakeupMgr 自己会在到点时调用 wake_callback（Kobo:checkUnexpectedWakeup
        -- → wakeupAction），定时唤醒照常可用，只是少了「提前 90 秒醒」的补救。
        if has_method(powerd, "checkUnexpectedWakeup") and has_method(powerd, "readyToSuspend") then
            local original_check = powerd.checkUnexpectedWakeup
            powerd.checkUnexpectedWakeup = function(device_powerd)
                local state = self:_powerState()
                local queue = self.wakeup._task_queue
                local task = queue and queue[1]
                local now = os.time()
                if (state == "screenSaver" or state == "suspended")
                    and task and task.callback == self.wake_callback
                    and task.epoch > now and task.epoch - now <= 90 then
                    logger.info("Dashboard: handling early RTC wake", task.epoch - now)
                    self.wake_callback()
                    -- 比闹钟早醒只可能是用户自己按了电源键/翻盖：这轮拉完图不许把设备关回去，
                    -- 否则用户刚唤醒就被插件踢回锁屏（checkUnexpectedWakeup 之后才会进 active）
                    self.user_took_over = true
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
        else
            logger.info("Dashboard: powerd hooks unavailable, rely on WakeupMgr wakeupAction")
        end
        self:_scheduleWake()
    else
        logger.warn("Dashboard: WakeupMgr unavailable (no RTC wake on this device)")
    end

    self.ui.menu:registerToMainMenu(self)
    self.last_mtime = self:_imageMtime()
    self:_schedule()
    -- 启动即对齐一次：刚装好或重启后不必等下一个唤醒点；若此时 WiFi 尚未恢复，
    -- _syncSchedule 会自动短间隔重试，不必依赖启动瞬间的网络时序。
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
        if self:_canToggleSuspend() then
            -- 切 active 会让 KOReader resume 并重绘 ReaderUI：先把画面层顶到栈顶（零刷新），
            -- 这样首页、标题栏、状态栏都被挡住，屏幕上一直是旧画报，直到新图到达才全刷一次。
            self:_pinFrame()
            logger.info("Dashboard: fallback to active for Wi-Fi")
            powerd:toggleSuspend()
        else
            -- 非 Kindle 平台没有屏保/active 切换能力（也不需要：WiFi 恢复与屏保在同一进程里）。
            -- 保持在屏保态继续重试，到总超时再兜底。
            logger.info("Dashboard: no toggleSuspend, keep retrying Wi-Fi in screensaver")
        end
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
    local took_over = self.user_took_over
    self.wifi_wake_deadline = nil
    self.wifi_wait_start = nil
    self.wifi_stage = nil
    self.user_took_over = false
    self:_releaseAwake()
    if took_over then
        -- 用户手动唤醒并点掉了画报：设备现在归用户。只清掉这轮状态、恢复自动休眠，
        -- 不碰 screen_saver_mode、不 toggleSuspend —— 到点自动锁屏该由用户的
        -- 自动休眠设置决定，不是插件把正在看书的人关回去。
        logger.info("Dashboard: user took over, skip returning to screensaver")
        return
    end
    local powerd = Device:getPowerDevice()
    if self:_canToggleSuspend() and self:_powerState() == "active" then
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
    elseif not self:_canToggleSuspend() then
        -- 非 Kindle 平台：进出屏保交给 KOReader 自己的自动休眠，插件不强行切换
        logger.info("Dashboard: no toggleSuspend, leave screensaver state to KOReader")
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

-- KOReader 自己恢复 WiFi 时会广播 NetworkConnected；手动唤醒设备走的不是插件的唤醒流程，
-- 这里即时补一次同步，让 NAS 管理页改的节奏立刻生效。
function Dashboard:onNetworkConnected()
    if self:_baseUrl() then self:_syncSchedule() end
end

function Dashboard:_tick()
    -- 兜底：不依赖 KOReader 是否广播网络事件，检测到 WiFi 从断变连就对齐一次
    local connected = NetworkMgr:isConnected()
    if connected and not self.wifi_was_connected and self:_baseUrl() then
        self:_syncSchedule()
    end
    self.wifi_was_connected = connected
    if self.wakeup then self:_scheduleWake() end
    local mt = self:_imageMtime()
    if mt > 0 and mt ~= self.last_mtime then
        self.last_mtime = mt
        -- 只在屏保/休眠状态重绘：正在阅读（active）时只记录新图，不弹画报打断用户。
        -- 自己拉图写盘时已在 _finishPaperFetch 里刷过屏，并同步了 last_mtime，
        -- 所以这里只处理「外部改动了图片文件」的情况，不会重复刷同一张。
        local state = self:_powerState()
        -- 过渡期的 active 是我们自己拉起来的，所以要刷；但用户已接管时它不再是我们的状态
        if state == "screenSaver" or state == "suspended"
            or (self.wifi_wake_deadline and not self.user_took_over) then
            self:_showFrame("full")
        else
            logger.info("Dashboard: image updated while active, skip redraw")
        end
        if self.wifi_wake_deadline then self:_finishWifiWake() end
    elseif self.wifi_wake_deadline and os.time() >= self.wifi_wake_deadline then
        self:_finishWifiWake()
    end
    -- 阅读中静默预取：用户接管后设备归用户，等他把屏锁上时屏保该显示最新一期。
    -- 只在「这一轮是手动唤醒 + 正在阅读（active）+ WiFi 已连 + 距上次拉图够一个间隔 + 不在静默时段」时拉：
    -- 不刷屏（_finishPaperFetch 在 active 态只写文件不画），也不碰 WiFi——断着就交给下次 RTC 唤醒。
    if self.user_took_over and not self.fetching and self:_enabled()
        and not self.wifi_stage and not self.wifi_wake_deadline
        and self:_powerState() == "active" and connected and not self:_inQuiet(os.time()) then
        local step = self:_intervalMinutes() * 60
        if self.last_fetch_at > 0 and os.time() - self.last_fetch_at >= step then
            logger.info("Dashboard: prefetch while reading", os.time() - self.last_fetch_at)
            self:_fetchPaper(true)
        end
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

-- 节奏与静默时段统一由 NAS 管理页设置，设备只展示从 /schedule 同步来的当前值。
-- 不再提供本地编辑：设备时钟与 NAS 不一致时，本地生成版本号反推会打回管理页的改动。
function Dashboard:_scheduleSubmenu()
    local hh = function(m) return string.format("%02d", math.floor(m / 60)) end
    local mm = function(m) return string.format("%02d", m % 60) end
    return {
        {
            text_func = function()
                if self:_mode() == "daily" then
                    local times = self:_dailyTimes()
                    return _("当前：每日定时 ") .. (#times > 0 and table.concat(times, ", ") or _("未设置"))
                end
                return string.format(_("当前：每 %d 分钟"), self:_intervalMinutes())
            end,
            keep_menu_open = true,
            callback = function() end,
        },
        {
            text_func = function()
                return string.format(_("静默时段：%s:%s-%s:%s"),
                    hh(self:_quietStart()), mm(self:_quietStart()),
                    hh(self:_quietEnd()), mm(self:_quietEnd()))
            end,
            keep_menu_open = true,
            callback = function() end,
        },
        {
            text = _("节奏由 NAS 管理页统一设置，联网后自动同步到这里"),
            keep_menu_open = true,
            callback = function() end,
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
  · 出报节奏 / 静默时段 —— 统一在 NAS 管理页设置，联网后自动同步到这里；设备端只读
填好后点「测试连接」，通了就会按出报节奏自动收图。

常见问题
· 提示连接失败：确认服务端已开机、两端在同一局域网、IP 和端口没写错。
· 一直没新图：画报是在服务端生成的，先去管理页点「立即出报」。设备只显示已生成的画报。
· 管理页改了节奏但设备还没变：点一下「测试连接」或「立即刷新画报」即可立刻对齐。
· 想更新插件：NAS 上换了新版插件包后，菜单里会直接写「插件更新：vX 可用」，点一下就从 NAS 拉下来，重启 KOReader 生效——不用再连电脑拷文件。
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
        self:_syncSchedule()
        self:_toast(_("连接成功"))
    else
        self:_toast(_("连接失败，请检查 IP 与端口"))
    end
end

-- ---------- 插件自更新 ----------

-- 有没有可更新的版本：有就返回 NAS 上的版本号，没有返回 nil
function Dashboard:_updateAvailable()
    local latest = self:_latestPluginVersion()
    if not latest:match("^%d+%.%d+%.%d+$") then return nil end
    if compareVersion(latest, PLUGIN_VERSION) <= 0 then return nil end
    return latest
end

-- 从 NAS 取更新包内容并逐项核对：文件长度要对、版本号要真的写进文件里。
-- 任何一项对不上就整包作废——宁可这次不更新，也不能拿半截文件覆盖正在跑的插件。
function Dashboard:_fetchUpdate(version)
    local base = self:_baseUrl()
    if not base then return nil, _("请先设置 NAS 地址（见「使用说明」）") end
    if not json then return nil, _("当前环境不支持更新") end
    local body = self:_fetchText(base .. "/plugin/latest")
    if not body then return nil, _("连不上 NAS") end
    local ok, release = pcall(function() return json.decode(body) end)
    if not ok or type(release) ~= "table" or tostring(release.version) ~= version then
        return nil, _("NAS 上的版本已变化，请重试")
    end
    local meta = release.files or {}
    local files = {}
    for idx, name in ipairs({ "main.lua", "_meta.lua" }) do
        local info = meta[name]
        if type(info) ~= "table" then return nil, _("更新包缺少文件") end
        local text = self:_fetchText(base .. "/plugin/file?name=" .. name)
        if not text then return nil, _("下载更新失败") end
        if tonumber(info.size) ~= #text then return nil, _("下载到的文件不完整") end
        files[name] = text
    end
    -- 长度对但内容是上一版（NAS 上那份包本身是旧的）时也不能装
    if not files["main.lua"]:find('PLUGIN_VERSION = "' .. version .. '"', 1, true) then
        return nil, _("下载到的不是目标版本")
    end
    if not files["_meta.lua"]:find('version = "' .. version .. '"', 1, true) then
        return nil, _("下载到的不是目标版本")
    end
    return files
end

function Dashboard:_installUpdate(version)
    local files, err = self:_fetchUpdate(version)
    if not files then
        self:_toast(err or _("更新失败"))
        return
    end
    local dir = self:_pluginDir()
    if dir == "" then self:_toast(_("找不到插件目录")); return end
    -- 先留一份原文，写坏了能滚回去：装了一半的插件会让设备再也拉不到图
    local backup = {}
    for idx, name in ipairs({ "main.lua", "_meta.lua" }) do
        local f = io.open(dir .. "/" .. name, "rb")
        if f then backup[name] = f:read("*a"); f:close() end
    end
    local ok = true
    for idx, name in ipairs({ "main.lua", "_meta.lua" }) do
        local f = io.open(dir .. "/" .. name, "wb")
        if not f then ok = false; break end
        local written = f:write(files[name])
        f:close()
        if not written then ok = false; break end
    end
    if not ok then
        for idx, name in ipairs({ "main.lua", "_meta.lua" }) do
            if backup[name] then
                local f = io.open(dir .. "/" .. name, "wb")
                if f then f:write(backup[name]); f:close() end
            end
        end
        self:_toast(_("写入失败，已回滚到 v") .. PLUGIN_VERSION)
        return
    end
    -- 重启后新版自己会从 /schedule 重新取版本号，这里先清掉，免得旧菜单继续提示
    G_reader_settings:saveSetting(K_PLUGIN_LATEST, "")
    G_reader_settings:flush()
    logger.info("Dashboard: plugin updated to", version)
    local ok_box, ConfirmBox = pcall(require, "ui/widget/confirmbox")
    if ok_box and ConfirmBox then
        UIManager:show(ConfirmBox:new{
            text = string.format(_("已更新到 v%s，重启 KOReader 后生效。现在重启？"), version),
            ok_text = _("重启"),
            ok_callback = function()
                if not pcall(function() UIManager:restartKOReader() end) then
                    UIManager:show(InfoMessage:new{ text = _("请手动重启 KOReader") })
                end
            end,
        })
    else
        self:_toast(string.format(_("已更新到 v%s，请重启 KOReader"), version))
    end
end

function Dashboard:_checkPluginUpdate()
    local latest = self:_updateAvailable()
    if not latest then
        self:_toast(_("已是最新版本 v") .. PLUGIN_VERSION)
        return
    end
    local ok_box, ConfirmBox = pcall(require, "ui/widget/confirmbox")
    if ok_box and ConfirmBox then
        UIManager:show(ConfirmBox:new{
            text = string.format(_("从 NAS 更新到 v%s？（当前 v%s）\n更新后需重启 KOReader 才生效。"), latest, PLUGIN_VERSION),
            ok_text = _("更新"),
            ok_callback = function() self:_installUpdate(latest) end,
        })
    else
        self:_installUpdate(latest)
    end
end

function Dashboard:addToMainMenu(menu_items)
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
                    local hh = function(m) return string.format("%02d", math.floor(m / 60)) end
                    local mm = function(m) return string.format("%02d", m % 60) end
                    return string.format(_("静默时段：%s:%s-%s:%s"),
                        hh(self:_quietStart()), mm(self:_quietStart()),
                        hh(self:_quietEnd()), mm(self:_quietEnd()))
                end,
                keep_menu_open = true,
                callback = function() self:_toast(_("节奏与静默时段请在 NAS 管理页修改")) end,
            },
            { text = _("测试连接"), callback = function() self:_testConnection() end },
            { text = _("立即刷新画报"), callback = function() self:_fetchPaper() end },
            { text = _("刷新看板"), callback = function() self:_refreshScreensaver() end },
            { text = _("使用说明"), callback = function() self:_showGuide() end },
            {
                text_func = function()
                    local latest = self:_updateAvailable()
                    if latest then return string.format(_("插件更新：v%s 可用，点此更新"), latest) end
                    return _("插件更新：已是最新 v") .. PLUGIN_VERSION
                end,
                keep_menu_open = true,
                callback = function() self:_checkPluginUpdate() end,
            },
            -- 版本行放最后，点一下不会有任何动作，只是让版本号随手可查
            { text = _("插件版本：v") .. PLUGIN_VERSION, keep_menu_open = true, callback = function() end },
        },
    }
end

return Dashboard
