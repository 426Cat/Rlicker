use std::{
    error::Error,
    fmt::Write as _,
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    os::{
        fd::{AsFd, AsRawFd, FromRawFd, OwnedFd, RawFd},
        unix::fs::OpenOptionsExt,
    },
    sync::{
        atomic::{AtomicBool, AtomicI32, AtomicU16, AtomicU32, Ordering as O},
        Arc, OnceLock,
    },
    thread,
    time::{Duration, Instant},
};

use wayland_client::{
    backend::WaylandError,
    delegate_noop,
    globals::{registry_queue_init, GlobalListContents},
    protocol::{
        wl_buffer, wl_compositor, wl_keyboard, wl_pointer, wl_registry, wl_seat, wl_shm,
        wl_shm_pool, wl_surface,
    },
    Connection, Dispatch, QueueHandle, WEnum,
};
use wayland_protocols::xdg::decoration::zv1::client::{
    zxdg_decoration_manager_v1::ZxdgDecorationManagerV1,
    zxdg_toplevel_decoration_v1::{Mode, ZxdgToplevelDecorationV1},
};
use wayland_protocols::xdg::shell::client::{
    xdg_surface as xs, xdg_toplevel as xt, xdg_wm_base as wm,
};

// Linux input constants (linux/input-event-codes.h)
const EV_SYN: u16 = 0;
const EV_KEY: u16 = 1;
const SYN_REPORT: u16 = 0;
const SYN_DROPPED: u16 = 3;
const KEY_ESC: u16 = 1;
const KEY_ENTER: u16 = 28;
const BTN_LEFT: u16 = 272;
const BTN_RIGHT: u16 = 273;
const KEY_BYTES: usize = 0x300 / 8;

const THREAD_STACK: usize = 16 * 1024;
const MAX_HITS: usize = 12;
const MAX_DEV_SLOTS: usize = 32;
const MAX_EPOLL_EVENTS: usize = 16;

/// Tail of every delay that is busy-waited instead of slept. Higher = more
/// accurate under load, lower = less CPU.
const SPIN: Duration = Duration::from_micros(60);

// main thread (Wayland + epoll event loop for every keyboard) + one timing thread

const S: i32 = 2;
const CW: i32 = 6 * S; // 5 px glyph + 1 px gap
const PAD_X: i32 = 14;
const W: i32 = 280;
const H: i32 = 340;
const FRAME_PX: usize = (W * H) as usize;
const RADIUS: i32 = 8; // clamped to half the height of each shape

const FIELDS: usize = 5;
const MS_FIELD: usize = 2;
/// Maximum integer digits per field. The MS field also accepts ".d".
const MAXW: [usize; FIELDS] = [3, 3, 4, 4, 4];
const BOX_CHARS: i32 = 6;

const fn rgb(r: u8, g: u8, b: u8) -> u32 {
    0xFF00_0000 | (r as u32) << 16 | (g as u32) << 8 | b as u32
}

const BG: u32 = rgb(0, 0, 0);
const WHITE: u32 = rgb(240, 240, 245);
const MUT: u32 = rgb(125, 125, 138);
const CYAN: u32 = rgb(85, 255, 255);
const YEL: u32 = rgb(255, 255, 85);
const SURF: u32 = rgb(38, 38, 46);
const ACCENT: u32 = rgb(30, 105, 125);
const BTN_GREEN: u32 = rgb(25, 140, 55);
const BTN_RED: u32 = rgb(180, 40, 45);
const BTN_GRAY: u32 = rgb(62, 62, 74);

// Minecraft-style 5x7 font, only the characters the UI and key names can show.
// One byte per row, bit 4 = leftmost pixel.
const CHARS: &[u8] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ.:=_";

#[rustfmt::skip]
const GLYPH: [[u8; 7]; 40] = [
    [0x0E,0x11,0x13,0x15,0x19,0x11,0x0E], // 0
[0x04,0x0C,0x04,0x04,0x04,0x04,0x1F], // 1
[0x0E,0x11,0x01,0x06,0x08,0x11,0x1F], // 2
[0x0E,0x11,0x01,0x06,0x01,0x11,0x0E], // 3
[0x03,0x05,0x09,0x11,0x1F,0x01,0x01], // 4
[0x1F,0x10,0x1E,0x01,0x01,0x11,0x0E], // 5
[0x06,0x08,0x10,0x1E,0x11,0x11,0x0E], // 6
[0x1F,0x11,0x01,0x02,0x04,0x04,0x04], // 7
[0x0E,0x11,0x11,0x0E,0x11,0x11,0x0E], // 8
[0x0E,0x11,0x11,0x0F,0x01,0x02,0x0C], // 9
[0x0E,0x11,0x1F,0x11,0x11,0x11,0x11], // A
[0x1E,0x11,0x1E,0x11,0x11,0x11,0x1E], // B
[0x0E,0x11,0x10,0x10,0x10,0x11,0x0E], // C
[0x1E,0x11,0x11,0x11,0x11,0x11,0x1E], // D
[0x1F,0x10,0x1C,0x10,0x10,0x10,0x1F], // E
[0x1F,0x10,0x1C,0x10,0x10,0x10,0x10], // F
[0x0F,0x10,0x13,0x11,0x11,0x11,0x0E], // G
[0x11,0x11,0x1F,0x11,0x11,0x11,0x11], // H
[0x0E,0x04,0x04,0x04,0x04,0x04,0x0E], // I
[0x01,0x01,0x01,0x01,0x01,0x11,0x0E], // J
[0x11,0x12,0x1C,0x12,0x11,0x11,0x11], // K
[0x10,0x10,0x10,0x10,0x10,0x10,0x1F], // L
[0x11,0x1B,0x15,0x11,0x11,0x11,0x11], // M
[0x11,0x19,0x15,0x13,0x11,0x11,0x11], // N
[0x0E,0x11,0x11,0x11,0x11,0x11,0x0E], // O
[0x1E,0x11,0x1E,0x10,0x10,0x10,0x10], // P
[0x0E,0x11,0x11,0x11,0x11,0x12,0x0D], // Q
[0x1E,0x11,0x1E,0x11,0x11,0x11,0x11], // R
[0x0F,0x10,0x0E,0x01,0x01,0x11,0x0E], // S
[0x1F,0x04,0x04,0x04,0x04,0x04,0x04], // T
[0x11,0x11,0x11,0x11,0x11,0x11,0x0E], // U
[0x11,0x11,0x11,0x11,0x0A,0x0A,0x04], // V
[0x11,0x11,0x11,0x11,0x15,0x1B,0x11], // W
[0x11,0x0A,0x04,0x0A,0x11,0x11,0x11], // X
[0x11,0x0A,0x04,0x04,0x04,0x04,0x04], // Y
[0x1F,0x01,0x02,0x04,0x08,0x10,0x1F], // Z
[0x00,0x00,0x00,0x00,0x00,0x04,0x04], // .
[0x00,0x04,0x04,0x00,0x00,0x04,0x04], // :
[0x00,0x00,0x1F,0x00,0x00,0x1F,0x00], // =
[0x00,0x00,0x00,0x00,0x00,0x00,0x1F], // _
];

// Keycodes are hardcoded because we arent using evdev but raw libc
// Names of key codes 1..=248, '-' = unnamed.
const KEY_NAMES: &str = "ESC 1 2 3 4 5 6 7 8 9 0 MINUS EQUAL BACKSPACE TAB Q W E R T Y U I O P LEFTBRACE RIGHTBRACE ENTER LEFTCTRL A S D F G H J K L SEMICOLON APOSTROPHE GRAVE LEFTSHIFT BACKSLASH Z X C V B N M COMMA DOT SLASH RIGHTSHIFT KPASTERISK LEFTALT SPACE CAPSLOCK F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 NUMLOCK SCROLLLOCK KP7 KP8 KP9 KPMINUS KP4 KP5 KP6 KPPLUS KP1 KP2 KP3 KP0 KPDOT - ZENKAKUHANKAKU 102ND F11 F12 RO KATAKANA HIRAGANA HENKAN KATAKANAHIRAGANA MUHENKAN KPJPCOMMA KPENTER RIGHTCTRL KPSLASH SYSRQ RIGHTALT LINEFEED HOME UP PAGEUP LEFT RIGHT END DOWN PAGEDOWN INSERT DELETE MACRO MUTE VOLUMEDOWN VOLUMEUP POWER KPEQUAL KPPLUSMINUS PAUSE SCALE KPCOMMA HANGEUL HANJA YEN LEFTMETA RIGHTMETA COMPOSE STOP AGAIN PROPS UNDO FRONT COPY OPEN PASTE FIND CUT HELP MENU CALC SETUP SLEEP WAKEUP FILE SENDFILE DELETEFILE XFER PROG1 PROG2 WWW MSDOS COFFEE DIRECTION CYCLEWINDOWS MAIL BOOKMARKS COMPUTER BACK FORWARD CLOSECD EJECTCD EJECTCLOSECD NEXTSONG PLAYPAUSE PREVIOUSSONG STOPCD RECORD REWIND PHONE ISO CONFIG HOMEPAGE REFRESH EXIT MOVE EDIT SCROLLUP SCROLLDOWN KPLEFTPAREN KPRIGHTPAREN NEW REDO F13 F14 F15 F16 F17 F18 F19 F20 F21 F22 F23 F24 - - - - - PLAYCD PAUSECD PROG3 PROG4 DASHBOARD SUSPEND CLOSE PLAY FASTFORWARD BASSBOOST PRINT HP CAMERA SOUND QUESTION EMAIL CHAT SEARCH CONNECT FINANCE SPORT SHOP ALTERASE CANCEL BRIGHTNESSDOWN BRIGHTNESSUP MEDIA SWITCHVIDEOMODE KBDILLUMTOGGLE KBDILLUMDOWN KBDILLUMUP SEND REPLY FORWARDMAIL SAVE DOCUMENTS BATTERY BLUETOOTH WLAN UWB UNKNOWN VIDEO_NEXT VIDEO_PREV BRIGHTNESS_CYCLE BRIGHTNESS_AUTO DISPLAY_OFF WWAN RFKILL MICMUTE";
const MOUSE_NAMES: [&str; 8] = [
    "BTN_LEFT", "BTN_RIGHT", "BTN_MIDDLE", "BTN_SIDE", "BTN_EXTRA", "BTN_FORWARD", "BTN_BACK",
"BTN_TASK",
];

//  fixed-capacity buffers

#[derive(Clone, Copy)]
struct NumField {
    buf: [u8; 6],
    len: usize,
}

impl NumField {
    const fn from_digit(d: u8) -> Self {
        let mut buf = [0u8; 6];
        buf[0] = d;
        Self { buf, len: 1 }
    }

    fn as_str(&self) -> &str {
        std::str::from_utf8(&self.buf[..self.len]).unwrap_or("0")
    }

    /// Integer value, or tenths when `tenths` is set ("1.5" -> 15, "2" -> 20).
    fn value(&self, tenths: bool) -> u32 {
        let (mut int, mut frac, mut dot) = (0u32, 0u32, false);
        for &b in &self.buf[..self.len] {
            match b {
                b'.' => dot = true,
                _ if dot => frac = (b - b'0') as u32,
                _ => int = int * 10 + (b - b'0') as u32,
            }
        }
        if tenths {
            int * 10 + frac
        } else {
            int
        }
    }

    fn pop(&mut self) -> bool {
        let had = self.len > 0;
        self.len = self.len.saturating_sub(1);
        had
    }

    fn append(&mut self, ch: u8) -> bool {
        if self.len < self.buf.len() {
            self.buf[self.len] = ch;
            self.len += 1;
            true
        } else {
            false
        }
    }

    /// Accepts a digit, or '.' (one decimal place) when `decimal` is set.
    fn push(&mut self, ch: u8, max_int: usize, decimal: bool) -> bool {
        let dot = self.as_str().find('.');
        if ch == b'.' {
            if !decimal || dot.is_some() {
                return false;
            }
            if self.len == 0 {
                self.append(b'0');
            }
            return self.append(b'.');
        }
        match dot {
            Some(d) => self.len == d + 1 && self.append(ch),
            None => {
                if self.as_str() == "0" {
                    self.len = 0;
                }
                self.len < max_int && self.append(ch)
            }
        }
    }
}

#[derive(Clone, Copy)]
struct DevName {
    buf: [u8; 24],
    len: u8,
}

impl DevName {
    fn from_bytes(b: &[u8]) -> Self {
        let mut buf = [0u8; 24];
        let n = b.len().min(24);
        buf[..n].copy_from_slice(&b[..n]);
        Self { buf, len: n as u8 }
    }

    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len as usize]
    }

    fn as_str(&self) -> &str {
        std::str::from_utf8(self.as_bytes()).unwrap_or("event")
    }
}

/// A keyboard that is polled by the main thread's epoll loop (no thread of its own).
struct Reader {
    name: DevName,
    file: File,
    /// The kernel dropped events; discard until the next SYN_REPORT, then resync.
    dropped: bool,
}

struct DevRegistry {
    readers: Vec<Reader>,
    skip: [Option<DevName>; MAX_DEV_SLOTS],
}

impl DevRegistry {
    const fn new() -> Self {
        Self {
            readers: Vec::new(),
            skip: [None; MAX_DEV_SLOTS],
        }
    }

    fn contains_seen(&self, name: &[u8]) -> bool {
        self.readers.iter().any(|r| r.name.as_bytes() == name)
    }

    fn contains_skip(&self, name: &[u8]) -> bool {
        self.skip.iter().flatten().any(|d| d.as_bytes() == name)
    }

    fn insert_skip(&mut self, name: &[u8]) {
        if !self.contains_skip(name) {
            if let Some(slot) = self.skip.iter_mut().find(|s| s.is_none()) {
                *slot = Some(DevName::from_bytes(name));
            }
        }
    }

    fn forget_skip(&mut self, name: &[u8]) {
        for slot in &mut self.skip {
            if slot.is_some_and(|d| d.as_bytes() == name) {
                *slot = None;
            }
        }
    }

    fn retain_skip(&mut self) {
        for slot in &mut self.skip {
            if let Some(d) = slot {
                if fs::metadata(format!("/dev/input/{}", d.as_str())).is_err() {
                    *slot = None;
                }
            }
        }
    }
}

// shared state

struct AppState {
    running: AtomicBool,
    hold_mode: AtomicBool,
    hotkey_held: AtomicBool,
    grabbing: AtomicBool,
    shutdown: AtomicBool,
    pointer_inside: AtomicBool,
    uinput_ok: AtomicBool,
    button_code: AtomicU16,
    hotkey_code: AtomicU16,
    /// min, sec, ms (in tenths), hold ms, repeat
    vals: [AtomicU32; FIELDS],
    clicks: AtomicU32,
    parker: OnceLock<thread::Thread>,
    wake_fd: AtomicI32,
}

impl AppState {
    fn new() -> Self {
        Self {
            running: AtomicBool::new(false),
            hold_mode: AtomicBool::new(false),
            hotkey_held: AtomicBool::new(false),
            grabbing: AtomicBool::new(false),
            shutdown: AtomicBool::new(false),
            pointer_inside: AtomicBool::new(false),
            uinput_ok: AtomicBool::new(false),
            button_code: AtomicU16::new(BTN_LEFT),
            hotkey_code: AtomicU16::new(0),
            vals: [0, 1, 0, 0, 0].map(AtomicU32::new),
            clicks: AtomicU32::new(0),
            parker: OnceLock::new(),
            wake_fd: AtomicI32::new(-1),
        }
    }

    /// Press-to-press time. All zero keeps the old 1 ms floor; the smallest
    /// non-zero value that can be typed is 0.1 ms.
    fn interval(&self) -> Duration {
        let v = |i: usize| self.vals[i].load(O::Relaxed) as u64;
        let us = v(0) * 60_000_000 + v(1) * 1_000_000 + v(MS_FIELD) * 100;
        Duration::from_micros(if us == 0 { 1_000 } else { us })
    }
}

fn wake(state: &AppState) {
    if let Some(t) = state.parker.get() {
        t.unpark();
    }
}

fn notify(state: &AppState) {
    let fd = state.wake_fd.load(O::Relaxed);
    if fd >= 0 {
        let v = 1u64;
        unsafe {
            libc::write(fd, (&raw const v).cast(), 8);
        }
    }
}

/// One eventfd,  a single fd, no kernel pipe buffer/page, and repeated notifies coalesce into one counter that single read clears
fn new_wake_fd() -> io::Result<RawFd> {
    let fd = unsafe { libc::eventfd(0, libc::EFD_CLOEXEC | libc::EFD_NONBLOCK) };
    if fd < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(fd)
    }
}

fn drain_wake_fd(fd: RawFd) {
    let mut v: u64 = 0;
    unsafe {
        libc::read(fd, (&raw mut v).cast(), 8);
    }
}

fn set_running(state: &AppState, v: bool) {
    if v == state.running.load(O::SeqCst) {
        return;
    }
    if v {
        if !state.uinput_ok.load(O::Relaxed) {
            return;
        }
        state.clicks.store(0, O::Relaxed);
    }
    state.running.store(v, O::SeqCst);
    wake(state);
    notify(state);
}

fn toggle(state: &AppState) {
    set_running(state, !state.running.load(O::SeqCst));
}

// helpers

fn write_key_name(code: u16, out: &mut String) -> &str {
    let name = match code {
        0 => Some("NONE"),
        1..=248 => KEY_NAMES.split(' ').nth(code as usize - 1).filter(|n| *n != "-"),
        272..=279 => Some(MOUSE_NAMES[code as usize - 272]),
        464 => Some("FN"),
        _ => None,
    };
    out.clear();
    match name {
        Some(n) => out.push_str(n),
        None => {
            let _ = write!(out, "KEY {code}");
        }
    }
    out
}

/// Sleep, then spin the last stretch. Returns false if clicking was stopped.
fn wait_until(state: &AppState, deadline: Instant) -> bool {
    loop {
        if !state.running.load(O::Relaxed) || state.shutdown.load(O::Relaxed) {
            return false;
        }
        let rem = deadline.saturating_duration_since(Instant::now());
        if rem.is_zero() {
            return true;
        }
        if rem > SPIN {
            thread::park_timeout(rem - SPIN);
        } else {
            std::hint::spin_loop();
        }
    }
}

// drawing

/// Blend `src` over `dst`, `a` in 0..=256.
fn mix(dst: u32, src: u32, a: u32) -> u32 {
    let rb = ((src & 0xFF00FF) * a + (dst & 0xFF00FF) * (256 - a)) >> 8;
    let g = ((src & 0x00FF00) * a + (dst & 0x00FF00) * (256 - a)) >> 8;
    0xFF00_0000 | (rb & 0xFF00FF) | (g & 0x00FF00)
}

struct Canvas<'a> {
    w: i32,
    h: i32,
    px: &'a mut [u32],
}

impl Canvas<'_> {
    fn rect(&mut self, x: i32, y: i32, w: i32, h: i32, c: u32) {
        let (x0, x1) = (x.max(0), (x + w).min(self.w));
        if x0 >= x1 {
            return;
        }
        for j in y.max(0)..(y + h).min(self.h) {
            let o = (j * self.w) as usize;
            self.px[o + x0 as usize..o + x1 as usize].fill(c);
        }
    }

    fn blend(&mut self, x: i32, y: i32, c: u32, a: u32) {
        if x >= 0 && y >= 0 && x < self.w && y < self.h {
            let p = &mut self.px[(y * self.w + x) as usize];
            *p = mix(*p, c, a);
        }
    }

    /// Anti-aliased rounded rectangle. No allocation, no lookup tables.
    fn round_rect(&mut self, r: Rect, radius: i32, c: u32) {
        let Rect { x, y, w, h } = r;
        let k = radius.min(w / 2).min(h / 2);
        self.rect(x, y + k, w, h - 2 * k, c);
        for j in 0..k {
            let (top, bot) = (y + j, y + h - 1 - j);
            self.rect(x + k, top, w - 2 * k, 1, c);
            self.rect(x + k, bot, w - 2 * k, 1, c);
            for i in 0..k {
                let (dx, dy) = ((k - i) as f32 - 0.5, (k - j) as f32 - 0.5);
                let cover = (k as f32 + 0.5 - (dx * dx + dy * dy).sqrt()).clamp(0.0, 1.0);
                let a = (cover * 256.0) as u32;
                if a == 0 {
                    continue;
                }
                for (px, py) in [(x + i, top), (x + w - 1 - i, top), (x + i, bot), (x + w - 1 - i, bot)] {
                    self.blend(px, py, c, a);
                }
            }
        }
    }

    fn text(&mut self, x: i32, y: i32, s: &str, c: u32) {
        self.text_k(x, y, s, c, S);
    }

    fn text_k(&mut self, mut x: i32, y: i32, s: &str, c: u32, k: i32) {
        for ch in s.bytes().map(|b| b.to_ascii_uppercase()) {
            if let Some(i) = CHARS.iter().position(|&g| g == ch) {
                for (row, &bits) in GLYPH[i].iter().enumerate() {
                    for bit in 0..5 {
                        if bits & (0x10 >> bit) != 0 {
                            self.rect(x + bit * k, y + row as i32 * k, k, k, c);
                        }
                    }
                }
            }
            x += 6 * k;
        }
    }

    fn text_center(&mut self, r: Rect, s: &str, c: u32, k: i32) {
        let tw = s.len() as i32 * 6 * k - k;
        self.text_k(r.x + (r.w - tw) / 2, r.y + (r.h - 7 * k) / 2, s, c, k);
    }
}

#[derive(Clone, Copy)]
struct Rect {
    x: i32,
    y: i32,
    w: i32,
    h: i32,
}

impl Rect {
    const fn new(x: i32, y: i32, w: i32, h: i32) -> Self {
        Self { x, y, w, h }
    }

    fn hit(&self, x: i32, y: i32) -> bool {
        x >= self.x && x < self.x + self.w && y >= self.y && y < self.y + self.h
    }
}

#[derive(Clone, Copy)]
enum Hit {
    Radio(usize),
    Field(usize),
    Start,
    SetHk,
    ClearHk,
    ToggleHold,
}

type Hits = [Option<(Rect, Hit)>; MAX_HITS];

fn button(c: &mut Canvas, hits: &mut Hits, r: Rect, label: &str, hit: Hit, bg: u32) {
    c.round_rect(r, RADIUS, bg);
    c.text_center(r, label, WHITE, S);
    if let Some(slot) = hits.iter_mut().find(|s| s.is_none()) {
        *slot = Some((r, hit));
    }
}

fn field(c: &mut Canvas, hits: &mut Hits, y: i32, label: &str, id: usize, val: &str, focus: usize) {
    let r = Rect::new(PAD_X + 8 * CW, y, BOX_CHARS * CW + 16, 24);
    c.text(PAD_X, y + 5, label, WHITE);

    let vc = if focus == id {
        c.round_rect(r, 8, CYAN);
        c.round_rect(Rect::new(r.x + 2, r.y + 2, r.w - 4, r.h - 4), 6, SURF);
        CYAN
    } else {
        c.round_rect(r, 8, SURF);
        WHITE
    };

    // right-aligned
    let tw = val.len() as i32 * CW - S;
    c.text(r.x + r.w - 8 - tw, y + 5, val, vc);

    if let Some(slot) = hits.iter_mut().find(|s| s.is_none()) {
        *slot = Some((r, Hit::Field(id)));
    }
}

fn render(
    c: &mut Canvas,
    hits: &mut Hits,
    st: &AppState,
    fields: &[NumField; FIELDS],
    focus: usize,
) {
    let o = O::Relaxed;
    c.px.fill(BG);

    let running = st.running.load(o);
    let hold_mode = st.hold_mode.load(o);
    let right = st.button_code.load(o) == BTN_RIGHT;
    let hk = st.hotkey_code.load(o);
    let full = W - PAD_X * 2;
    let half = (full - 8) / 2;
    let on = |b: bool| if b { ACCENT } else { SURF };

    c.text(PAD_X, 10, "BUTTON", CYAN);
    button(c, hits, Rect::new(PAD_X, 30, half, 26), "LEFT", Hit::Radio(0), on(!right));
    button(c, hits, Rect::new(PAD_X + half + 8, 30, half, 26), "RIGHT", Hit::Radio(1), on(right));

    c.text(PAD_X, 66, "INTERVAL", CYAN);
    for (id, (y, label)) in [(86, "MIN"), (112, "SEC"), (138, "MS"), (168, "HOLD MS"), (194, "REPEAT")]
        .into_iter()
        .enumerate()
        {
            field(c, hits, y, label, id, fields[id].as_str(), focus);
        }
        c.text(W - PAD_X - 5 * CW + S, 199, "0=INF", MUT);

    c.text(PAD_X, 229, "HOTKEY", CYAN);
    button(
        c,
        hits,
        Rect::new(W - PAD_X - 116, 224, 116, 24),
           if hold_mode { "HOLD:ON" } else { "HOLD:OFF" },
               Hit::ToggleHold,
           if hold_mode { BTN_GREEN } else { BTN_GRAY },
    );

    let mut key_buf = String::new();
    let (txt, col) = if st.grabbing.load(o) {
        ("...", YEL)
    } else {
        let col = if hk == 0 { MUT } else { CYAN };
        (write_key_name(hk, &mut key_buf), col)
    };
    // long key names drop to 1x so they never run under the buttons
    let k = if txt.len() > 9 { 1 } else { S };
    c.text_k(PAD_X, 254 + (24 - 7 * k) / 2, txt, col, k);

    let clear_x = W - PAD_X - 76;
    button(c, hits, Rect::new(clear_x - 58, 254, 52, 24), "SET", Hit::SetHk, BTN_GRAY);
    button(c, hits, Rect::new(clear_x, 254, 76, 24), "CLEAR", Hit::ClearHk, BTN_GRAY);

    let (bg, label) = if running {
        (BTN_RED, "STOP")
    } else {
        (BTN_GREEN, "START")
    };
    let r = Rect::new(PAD_X, 288, full, 40);
    button(c, hits, r, "", Hit::Start, bg);
    c.text_center(r, label, WHITE, 3);
}

// app

struct App {
    state: Arc<AppState>,
    surface: wl_surface::WlSurface,
    buffer: wl_buffer::WlBuffer,
    pixels: *mut u32,
    map_size: usize,
    pointer: Option<wl_pointer::WlPointer>,
    keyboard: Option<wl_keyboard::WlKeyboard>,
    configured: bool,
    fields: [NumField; FIELDS],
    focus: usize,
    ppx: i32,
    ppy: i32,
    hits: Hits,
    quit: bool,
}

impl App {
    fn draw(&mut self) {
        if !self.configured {
            return;
        }

        let px = unsafe { std::slice::from_raw_parts_mut(self.pixels, FRAME_PX) };
        let mut c = Canvas { w: W, h: H, px };

        self.hits = [None; MAX_HITS];
        render(&mut c, &mut self.hits, &self.state, &self.fields, self.focus);

        self.surface.attach(Some(&self.buffer), 0, 0);
        self.surface.damage(0, 0, W, H);
        self.surface.commit();
    }

    fn click(&mut self, x: i32, y: i32) {
        let hit = self
        .hits
        .iter()
        .flatten()
        .find(|(r, _)| r.hit(x, y))
        .map(|h| h.1);

        let st = self.state.clone();

        match hit {
            Some(Hit::Radio(0)) => st.button_code.store(BTN_LEFT, O::Relaxed),
            Some(Hit::Radio(_)) => st.button_code.store(BTN_RIGHT, O::Relaxed),
            Some(Hit::Field(i)) => self.focus = i,

            Some(Hit::Start) => {
                if st.uinput_ok.load(O::Relaxed) {
                    toggle(&st);
                } else {
                    eprintln!("[rlicker] UINPUT UNAVAILABLE: NEED WRITE ACCESS TO /DEV/UINPUT.");
                }
            }

            Some(Hit::SetHk) => {
                st.hotkey_held.store(false, O::SeqCst);
                st.grabbing.store(true, O::SeqCst);
            }

            Some(Hit::ClearHk) => {
                st.hotkey_held.store(false, O::SeqCst);
                st.hotkey_code.store(0, O::SeqCst);

                if st.hold_mode.load(O::Relaxed) {
                    set_running(&st, false);
                }
            }

            Some(Hit::ToggleHold) => {
                let next = !st.hold_mode.load(O::SeqCst);
                st.hold_mode.store(next, O::SeqCst);

                if next {
                    let held = st.hotkey_held.load(O::SeqCst)
                    && st.hotkey_code.load(O::SeqCst) != 0;
                    set_running(&st, held);
                } else {
                    st.hotkey_held.store(false, O::SeqCst);
                }
            }

            None => {}
        }
    }

    fn store_field(&self, id: usize) {
        let v = self.fields[id].value(id == MS_FIELD);
        self.state.vals[id].store(v, O::Relaxed);
    }

    fn on_key(&mut self, key: u32) {
        if self.state.grabbing.load(O::Relaxed) {
            return;
        }

        let id = self.focus % FIELDS;

        let ch: u8 = match key {
            14 => {
                if self.fields[id].pop() {
                    self.store_field(id);
                }
                return;
            }

            15 => {
                self.focus = (id + 1) % FIELDS;
                return;
            }

            2..=10 => b'0' + (key - 1) as u8,
            11 | 82 => b'0',
            71..=73 => b'0' + (key - 64) as u8,
            75..=77 => b'0' + (key - 71) as u8,
            79..=81 => b'0' + (key - 78) as u8,
            51 | 52 | 83 => b'.', // comma, period, keypad decimal
            _ => return,
        };

        if self.fields[id].push(ch, MAXW[id], id == MS_FIELD) {
            self.store_field(id);
        }
    }
}

impl Drop for App {
    fn drop(&mut self) {
        if let Some(p) = self.pointer.take() {
            p.release();
        }
        if let Some(k) = self.keyboard.take() {
            k.release();
        }

        self.buffer.destroy();
        self.surface.destroy();

        if !self.pixels.is_null() && self.map_size > 0 {
            unsafe {
                libc::munmap(self.pixels.cast(), self.map_size);
            }
        }
    }
}

// wayland dispatch

impl Dispatch<wl_registry::WlRegistry, GlobalListContents> for App {
    fn event(
        _: &mut Self,
        _: &wl_registry::WlRegistry,
        _: wl_registry::Event,
        _: &GlobalListContents,
        _: &Connection,
        _: &QueueHandle<Self>,
    ) {
    }
}

delegate_noop!(App: ignore wl_buffer::WlBuffer);

impl Dispatch<wm::XdgWmBase, ()> for App {
    fn event(
        _: &mut Self,
        p: &wm::XdgWmBase,
        e: wm::Event,
        _: &(),
             _: &Connection,
             _: &QueueHandle<Self>,
    ) {
        if let wm::Event::Ping { serial } = e {
            p.pong(serial);
        }
    }
}

impl Dispatch<xs::XdgSurface, ()> for App {
    fn event(
        app: &mut Self,
        p: &xs::XdgSurface,
        e: xs::Event,
        _: &(),
             _: &Connection,
             _: &QueueHandle<Self>,
    ) {
        if let xs::Event::Configure { serial } = e {
            p.ack_configure(serial);
            app.configured = true;
            app.draw();
        }
    }
}

impl Dispatch<xt::XdgToplevel, ()> for App {
    fn event(
        app: &mut Self,
        _: &xt::XdgToplevel,
        e: xt::Event,
        _: &(),
             _: &Connection,
             _: &QueueHandle<Self>,
    ) {
        if let xt::Event::Close = e {
            app.quit = true;
        }
    }
}

impl Dispatch<wl_seat::WlSeat, ()> for App {
    fn event(
        app: &mut Self,
        seat: &wl_seat::WlSeat,
        e: wl_seat::Event,
        _: &(),
             _: &Connection,
             qh: &QueueHandle<Self>,
    ) {
        if let wl_seat::Event::Capabilities {
            capabilities: WEnum::Value(caps),
        } = e
        {
            if caps.contains(wl_seat::Capability::Pointer) && app.pointer.is_none() {
                app.pointer = Some(seat.get_pointer(qh, ()));
            }

            if caps.contains(wl_seat::Capability::Keyboard) && app.keyboard.is_none() {
                app.keyboard = Some(seat.get_keyboard(qh, ()));
            }
        }
    }
}

impl Dispatch<wl_pointer::WlPointer, ()> for App {
    fn event(
        app: &mut Self,
        _: &wl_pointer::WlPointer,
        e: wl_pointer::Event,
        _: &(),
             _: &Connection,
             _: &QueueHandle<Self>,
    ) {
        match e {
            wl_pointer::Event::Enter {
                surface_x,
                surface_y,
                ..
            } => {
                (app.ppx, app.ppy) = (surface_x as i32, surface_y as i32);
                app.state.pointer_inside.store(true, O::Relaxed);
                wake(&app.state);
            }

            wl_pointer::Event::Leave { .. } => {
                app.state.pointer_inside.store(false, O::Relaxed);
                wake(&app.state);
            }

            wl_pointer::Event::Motion {
                surface_x,
                surface_y,
                ..
            } => {
                (app.ppx, app.ppy) = (surface_x as i32, surface_y as i32);
            }

            wl_pointer::Event::Button { button, state, .. } => {
                if button == BTN_LEFT as u32
                    && state == WEnum::Value(wl_pointer::ButtonState::Pressed)
                    {
                        app.click(app.ppx, app.ppy);
                        app.draw();
                    }
            }

            _ => {}
        }
    }
}

impl Dispatch<wl_keyboard::WlKeyboard, ()> for App {
    fn event(
        app: &mut Self,
        _: &wl_keyboard::WlKeyboard,
        e: wl_keyboard::Event,
        _: &(),
             _: &Connection,
             _: &QueueHandle<Self>,
    ) {
        if let wl_keyboard::Event::Key { key, state, .. } = e {
            if state == WEnum::Value(wl_keyboard::KeyState::Pressed) {
                app.on_key(key);
                app.draw();
            }
        }
    }
}

delegate_noop!(App: ignore wl_compositor::WlCompositor);
delegate_noop!(App: ignore wl_surface::WlSurface);
delegate_noop!(App: ignore wl_shm::WlShm);
delegate_noop!(App: ignore wl_shm_pool::WlShmPool);
delegate_noop!(App: ignore ZxdgDecorationManagerV1);
delegate_noop!(App: ignore ZxdgToplevelDecorationV1);

// uinput (replaces the evdev crate)

fn ioctl_int(fd: RawFd, req: libc::Ioctl, v: libc::c_int) -> bool {
    unsafe { libc::ioctl(fd, req, v) >= 0 }
}

fn create_uinput() -> io::Result<File> {
    let file = OpenOptions::new().write(true).open("/dev/uinput")?;
    let fd = file.as_raw_fd();
    let kind = b'U' as u32;
    let set_ev = libc::_IOW::<libc::c_int>(kind, 100);
    let set_key = libc::_IOW::<libc::c_int>(kind, 101);

    let mut setup: libc::uinput_setup = unsafe { std::mem::zeroed() };
    setup.id = libc::input_id {
        bustype: 0x03, // USB
        vendor: 0x1234,
        product: 0x5678,
        version: 0x111,
    };
    for (d, &s) in setup.name.iter_mut().zip(b"rlicker-uinput") {
        *d = s as libc::c_char;
    }

    let ok = ioctl_int(fd, set_ev, EV_KEY as _)
    && ioctl_int(fd, set_key, BTN_LEFT as _)
    && ioctl_int(fd, set_key, BTN_RIGHT as _)
    && unsafe {
        libc::ioctl(fd, libc::_IOW::<libc::uinput_setup>(kind, 3), &raw const setup) >= 0
        && libc::ioctl(fd, libc::_IO(kind, 1)) >= 0 // UI_DEV_CREATE
    };

    // closing the file destroys the virtual device and releases held buttons
    if ok {
        Ok(file)
    } else {
        Err(io::Error::last_os_error())
    }
}

fn input_event(type_: u16, code: u16, value: i32) -> libc::input_event {
    let mut ev: libc::input_event = unsafe { std::mem::zeroed() };
    (ev.type_, ev.code, ev.value) = (type_, code, value);
    ev
}

/// Writes all events with a single syscall.
fn emit(mut dev: &File, events: &[libc::input_event]) {
    let bytes = unsafe {
        std::slice::from_raw_parts(events.as_ptr().cast::<u8>(), size_of_val(events))
    };
    let _ = dev.write_all(bytes);
}

// worker thread

fn clicker_loop(state: Arc<AppState>) {
    let _ = state.parker.set(thread::current());

    // default timer slack is 50 us, which is half of a 0.1 ms interval
    unsafe {
        libc::prctl(libc::PR_SET_TIMERSLACK, 1 as libc::c_ulong);
    }

    let device = match create_uinput() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("[rlicker] UINPUT UNAVAILABLE: NEED WRITE ACCESS TO /DEV/UINPUT. ({e})");
            return;
        }
    };

    state.uinput_ok.store(true, O::Relaxed);
    notify(&state);

    let v = |i: usize| state.vals[i].load(O::Relaxed);
    let syn = input_event(EV_SYN, SYN_REPORT, 0);
    // scheduled time of the next press; None = press immediately
    let mut next: Option<Instant> = None;

    while !state.shutdown.load(O::Relaxed) {
        if !state.running.load(O::Relaxed) || state.pointer_inside.load(O::Relaxed) {
            next = None;
            thread::park(); // no idle wakeups; every state change unparks
            continue;
        }

        let btn = state.button_code.load(O::Relaxed);
        let at = next.unwrap_or_else(Instant::now);
        let press = input_event(EV_KEY, btn, 1);
        let release = input_event(EV_KEY, btn, 0);

        let hold = v(3) as u64;
        if hold > 0 {
            emit(&device, &[press, syn]);
            wait_until(&state, Instant::now() + Duration::from_millis(hold));
            emit(&device, &[release, syn]);
        } else {
            emit(&device, &[press, syn, release, syn]);
        }

        if !state.running.load(O::Relaxed) {
            continue;
        }

        let n = state.clicks.fetch_add(1, O::Relaxed).wrapping_add(1);
        let limit = v(4);

        if limit > 0 && n >= limit {
            set_running(&state, false);
            continue;
        }

        // absolute deadlines: wake-up latency never accumulates into drift
        let interval = state.interval();
        let deadline = at + interval;

        next = (wait_until(&state, deadline)
        // if we fell a whole interval behind, resync instead of bursting
        && Instant::now() < deadline + interval)
        .then_some(deadline);
    }
}

// keyboards

fn handle_ev(state: &AppState, type_: u16, code: u16, value: i32) {
    if type_ != EV_KEY {
        return;
    }

    if state.grabbing.load(O::SeqCst) {
        if value == 1 {
            if code != KEY_ESC {
                state.hotkey_code.store(code, O::SeqCst);
            }

            state.hotkey_held.store(false, O::SeqCst);
            state.grabbing.store(false, O::SeqCst);
            notify(state);
        }
        return;
    }

    let target = state.hotkey_code.load(O::SeqCst);
    if target == 0 || code != target {
        return;
    }

    if state.hold_mode.load(O::SeqCst) {
        match value {
            1 => {
                state.hotkey_held.store(true, O::SeqCst);
                set_running(state, true);
            }

            0 => {
                state.hotkey_held.store(false, O::SeqCst);
                set_running(state, false);
            }

            _ => {}
        }
    } else if value == 1 {
        toggle(state);
    }
}

/// Reads a key bitmap ioctl and tests one bit.
fn key_bit(fd: RawFd, req: libc::Ioctl, code: u16) -> Option<bool> {
    let mut bits = [0u8; KEY_BYTES];
    if unsafe { libc::ioctl(fd, req, bits.as_mut_ptr()) } < 0 {
        return None;
    }
    let byte = bits.get(code as usize / 8)?;
    Some(byte & (1 << (code % 8)) != 0)
}

/// After dropped events, make sure a hold-mode release was not lost.
fn resync(state: &AppState, fd: RawFd) {
    let hk = state.hotkey_code.load(O::SeqCst);
    let get_key = libc::_IOR::<[u8; KEY_BYTES]>(b'E' as u32, 0x18); // EVIOCGKEY
    if hk != 0
        && key_bit(fd, get_key, hk) == Some(false)
        && state.hotkey_held.swap(false, O::SeqCst)
        && state.hold_mode.load(O::SeqCst)
        {
            set_running(state, false);
        }
}

fn epoll_add(ep: RawFd, fd: RawFd) -> bool {
    let mut ev = libc::epoll_event {
        events: libc::EPOLLIN as u32,
        u64: fd as u64,
    };
    unsafe { libc::epoll_ctl(ep, libc::EPOLL_CTL_ADD, fd, &mut ev) == 0 }
}

/// Nonblocking drain of 1 readable keyboard return false when device gone
fn pump_reader(state: &AppState, r: &mut Reader) -> bool {
    const SIZE: usize = size_of::<libc::input_event>();
    let mut events = [input_event(0, 0, 0); 32];
    let bytes = unsafe {
        std::slice::from_raw_parts_mut(events.as_mut_ptr().cast::<u8>(), 32 * SIZE)
    };

    match r.file.read(bytes) {
        Ok(n) if n > 0 => {
            for ev in &events[..n / SIZE] {
                if ev.type_ == EV_SYN && ev.code == SYN_DROPPED {
                    r.dropped = true;
                } else if !r.dropped {
                    handle_ev(state, ev.type_, ev.code, ev.value);
                } else if ev.type_ == EV_SYN && ev.code == SYN_REPORT {
                    r.dropped = false;
                    resync(state, r.file.as_raw_fd());
                }
            }
            true
        }
        Err(e) if e.kind() == io::ErrorKind::WouldBlock => true,
        res => {
            eprintln!("[rlicker] Keyboard reader stopped: {}: {res:?}", r.name.as_str());
            false
        }
    }
}

fn drop_reader(state: &AppState, reg: &mut DevRegistry, ep: RawFd, fd: RawFd) {
    let Some(pos) = reg.readers.iter().position(|r| r.file.as_raw_fd() == fd) else {
        return;
    };

    unsafe {
        libc::epoll_ctl(ep, libc::EPOLL_CTL_DEL, fd, std::ptr::null_mut());
    }
    drop(reg.readers.swap_remove(pos)); // closes the fd

    if reg.readers.is_empty() {
        state.hotkey_held.store(false, O::SeqCst);

        if state.hold_mode.load(O::Relaxed) {
            set_running(state, false);
        }
    }

    notify(state);
}

fn scan_devices(state: &AppState, reg: &mut DevRegistry, ep: RawFd) {
    reg.retain_skip();

    let Ok(rd) = fs::read_dir("/dev/input") else {
        return;
    };

    // EVIOCGBIT(EV_KEY)
    let key_caps = libc::_IOR::<[u8; KEY_BYTES]>(b'E' as u32, 0x20 + EV_KEY as u32);

    for e in rd.flatten() {
        if state.shutdown.load(O::Relaxed) {
            return;
        }

        let os_name = e.file_name();
        let nb = os_name.as_encoded_bytes();

        if !nb.starts_with(b"event") || nb.len() > 24 {
            continue;
        }

        if reg.contains_skip(nb) || reg.contains_seen(nb) || reg.readers.len() >= MAX_DEV_SLOTS {
            continue;
        }

        let Ok(file) = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NONBLOCK)
        .open(e.path())
        else {
            continue;
        };

        if key_bit(file.as_raw_fd(), key_caps, KEY_ENTER) != Some(true) {
            reg.insert_skip(nb);
            continue;
        }

        let name = DevName::from_bytes(nb);
        eprintln!("[rlicker] Keyboard detected: {}", name.as_str());

        if !epoll_add(ep, file.as_raw_fd()) {
            eprintln!("[rlicker] Failed to start keyboard reader: {}", name.as_str());
            continue;
        }

        eprintln!("[rlicker] Keyboard reader started: {}", name.as_str());
        reg.readers.push(Reader {
            name,
            file,
            dropped: false,
        });
    }
}

/// inotify on /dev/input, so hotplug needs no periodic wakeups.
fn watch_input() -> Option<File> {
    let fd = unsafe { libc::inotify_init1(libc::IN_NONBLOCK | libc::IN_CLOEXEC) };
    if fd < 0 {
        return None;
    }
    let file = unsafe { File::from_raw_fd(fd) };
    let mask = libc::IN_CREATE | libc::IN_ATTRIB | libc::IN_DELETE;
    let wd = unsafe { libc::inotify_add_watch(fd, c"/dev/input".as_ptr(), mask) };
    (wd >= 0).then_some(file)
}

/// Drains inotify and un-skips any node that was created or removed.
fn drain_inotify(mut file: &File, reg: &mut DevRegistry) {
    let mut buf = [0u8; 512];
    while let Ok(n @ 16..) = file.read(&mut buf) {
        let mut at = 0;
        // struct inotify_event { wd, mask, cookie, len: u32, name[len] }
        while at + 16 <= n {
            let word = |o: usize| u32::from_ne_bytes([buf[o], buf[o + 1], buf[o + 2], buf[o + 3]]);
            let (mask, len) = (word(at + 4), word(at + 12) as usize);
            let end = (at + 16 + len).min(n);
            let name = buf[at + 16..end].split(|&b| b == 0).next().unwrap_or(&[]);
            if mask & (libc::IN_CREATE | libc::IN_DELETE) != 0 {
                reg.forget_skip(name);
            }
            at = end;
        }
    }
}

// main

fn cleanup_fds(state: &AppState, wake_fd: RawFd) {
    state.shutdown.store(true, O::SeqCst);
    state.running.store(false, O::SeqCst);
    state.wake_fd.store(-1, O::SeqCst); // never write to a closed fd
    wake(state);

    unsafe {
        libc::close(wake_fd);
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    // Only two threads exist and the second barely allocates one arena avoids
    // glibc creating a second 64 MiB-reserved heap (+ headers)
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        libc::mallopt(libc::M_ARENA_MAX, 1);
    }

    let conn = Connection::connect_to_env()?;
    let (globals, mut queue) = registry_queue_init::<App>(&conn)?;
    let qh = queue.handle();

    let compositor: wl_compositor::WlCompositor = globals.bind(&qh, 1..=5, ())?;
    let shm: wl_shm::WlShm = globals.bind(&qh, 1..=1, ())?;
    let base: wm::XdgWmBase = globals.bind(&qh, 1..=2, ())?;
    let _seat: wl_seat::WlSeat = globals.bind(&qh, 1..=5, ())?;

    let surface = compositor.create_surface(&qh, ());
    let top = base.get_xdg_surface(&surface, &qh, ()).get_toplevel(&qh, ());

    top.set_app_id("rlicker".into());
    top.set_title("Rlicker".into());
    top.set_min_size(W, H);
    top.set_max_size(W, H);

    match globals.bind::<ZxdgDecorationManagerV1, _, _>(&qh, 1..=1, ()) {
        Ok(mgr) => {
            mgr.get_toplevel_decoration(&top, &qh, ())
            .set_mode(Mode::ServerSide);
        }

        Err(_) => {
            eprintln!("[rlicker] compositor has no xdg-decoration: no titlebar available");
        }
    }

    let size = FRAME_PX * 4;

    let (pixels, owned) = unsafe {
        let fd = libc::memfd_create(c"rlicker".as_ptr(), libc::MFD_CLOEXEC);

        if fd < 0 || libc::ftruncate(fd, size as libc::off_t) != 0 {
            return Err("memfd_create/ftruncate failed".into());
        }

        let owned = OwnedFd::from_raw_fd(fd);

        let p = libc::mmap(
            std::ptr::null_mut(),
                           size,
                           libc::PROT_READ | libc::PROT_WRITE,
                           libc::MAP_SHARED,
                           fd,
                           0,
        );

        if p == libc::MAP_FAILED {
            return Err("mmap failed".into());
        }

        (p.cast::<u32>(), owned)
    };

    let pool = shm.create_pool(owned.as_fd(), size as i32, &qh, ());
    let buffer = pool.create_buffer(0, W, H, W * 4, wl_shm::Format::Argb8888, &qh, ());
    pool.destroy();
    drop(owned);

    let state = Arc::new(AppState::new());

    let wake_fd = new_wake_fd().map_err(|e| format!("eventfd failed: {e}"))?;
    state.wake_fd.store(wake_fd, O::Relaxed);

    let clicker = thread::Builder::new().stack_size(THREAD_STACK).spawn({
        let s = state.clone();
        move || clicker_loop(s)
    })?;

    let ep = unsafe { libc::epoll_create1(libc::EPOLL_CLOEXEC) };
    if ep < 0 {
        return Err("epoll_create1 failed".into());
    }
    let ep = unsafe { OwnedFd::from_raw_fd(ep) };
    let epfd = ep.as_raw_fd();

    let wl_fd = conn.backend().poll_fd().as_raw_fd();
    if !epoll_add(epfd, wl_fd) || !epoll_add(epfd, wake_fd) {
        return Err("epoll_ctl failed".into());
    }

    // watch before the first scan so nothing can slip in between
    let inotify = watch_input().filter(|f| epoll_add(epfd, f.as_raw_fd()));
    let ino_fd = inotify.as_ref().map_or(-1, |f| f.as_raw_fd());

    let mut reg = DevRegistry::new();
    scan_devices(&state, &mut reg, epfd);

    let mut app = App {
        state: state.clone(),
        surface,
        buffer,
        pixels,
        map_size: size,
        pointer: None,
        keyboard: None,
        configured: false,
        fields: [b'0', b'1', b'0', b'0', b'0'].map(NumField::from_digit),
        focus: 0,
        ppx: 0,
        ppy: 0,
        hits: [None; MAX_HITS],
        quit: false,
    };

    app.surface.commit();

    // only used if inotify is unavailable
    let mut next_scan = Instant::now() + Duration::from_secs(3);

    while !app.quit {
        queue.dispatch_pending(&mut app)?;
        conn.flush()?;

        if app.quit {
            break;
        }

        let Some(guard) = queue.prepare_read() else {
            continue;
        };

        let timeout = if inotify.is_some() {
            -1
        } else {
            let rem = next_scan.saturating_duration_since(Instant::now());
            rem.as_nanos().div_ceil(1_000_000) as i32
        };

        let mut evs = [libc::epoll_event { events: 0, u64: 0 }; MAX_EPOLL_EVENTS];
        let n = unsafe {
            libc::epoll_wait(epfd, evs.as_mut_ptr(), MAX_EPOLL_EVENTS as i32, timeout)
        };

        if n < 0 {
            drop(guard);

            let err = io::Error::last_os_error();

            if err.kind() == io::ErrorKind::Interrupted {
                continue;
            }

            cleanup_fds(&state, wake_fd);
            return Err(format!("epoll_wait failed: {err}").into());
        }

        let ready = &evs[..n as usize];
        let has = |fd: RawFd| ready.iter().any(|e| e.u64 == fd as u64);

        if has(wl_fd) {
            match guard.read() {
                Ok(_) => {}

                Err(WaylandError::Io(e)) if e.kind() == io::ErrorKind::WouldBlock => {}

                Err(e) => {
                    cleanup_fds(&state, wake_fd);
                    return Err(e.into());
                }
            }
        } else {
            drop(guard);
        }

        let mut dirty = false;

        if has(wake_fd) {
            drain_wake_fd(wake_fd);
            dirty = true;
        }

        // keyboards handled inline on this thread no per-device threads
        for e in ready {
            let fd = e.u64 as RawFd;
            if fd == wl_fd || fd == wake_fd || fd == ino_fd {
                continue;
            }

            let alive = reg
            .readers
            .iter_mut()
            .find(|r| r.file.as_raw_fd() == fd)
            .is_none_or(|r| pump_reader(&state, r));

            if !alive {
                drop_reader(&state, &mut reg, epfd, fd);
            }
        }

        // after the keyboards, so a new device cannot reuse a ready fd number
        match &inotify {
            Some(f) if has(ino_fd) => {
                drain_inotify(f, &mut reg);
                scan_devices(&state, &mut reg, epfd);
            }
            None if Instant::now() >= next_scan => {
                scan_devices(&state, &mut reg, epfd);
                next_scan = Instant::now() + Duration::from_secs(3);
            }
            _ => {}
        }

        if dirty {
            app.draw();
        }
    }

    cleanup_fds(&state, wake_fd);
    // let the clicker release a held button before the process exits
    clicker.thread().unpark();
    let _ = clicker.join();
    drop(app);

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn readable(fd: RawFd) -> bool {
        let mut p = libc::pollfd { fd, events: libc::POLLIN, revents: 0 };
        unsafe { libc::poll(&mut p, 1, 0) == 1 && p.revents & libc::POLLIN != 0 }
    }

    #[test]
    fn wake_eventfd_notify_coalesces_and_drains() {
        let fd = new_wake_fd().unwrap();
        let st = AppState::new();
        st.wake_fd.store(fd, O::SeqCst);
        assert!(!readable(fd));
        for _ in 0..1000 {
            notify(&st); // must never block or fill up
        }
        assert!(readable(fd));
        drain_wake_fd(fd); // one read clears every pending notify
        assert!(!readable(fd));
        st.wake_fd.store(-1, O::SeqCst);
        notify(&st); // fd disabled no-op, no write to a closed/other fd
        assert!(!readable(fd));
        unsafe { libc::close(fd) };
    }

    #[test]
    fn key_names() {
        let mut b = String::new();
        for (code, name) in [
            (0, "NONE"),
            (14, "BACKSPACE"),
            (30, "A"),
            (93, "KATAKANAHIRAGANA"),
            (248, "MICMUTE"),
            (275, "BTN_SIDE"),
            (600, "KEY 600"),
        ] {
            assert_eq!(write_key_name(code, &mut b), name);
        }
    }

    fn typed(s: &str) -> NumField {
        let mut f = NumField::from_digit(b'0');
        for ch in s.bytes() {
            f.push(ch, MAXW[MS_FIELD], true);
        }
        f
    }

    #[test]
    fn decimal_ms_entry() {
        assert_eq!(typed(".1").as_str(), "0.1");
        assert_eq!(typed("0.1").value(true), 1);
        assert_eq!(typed("0.19").value(true), 1); // one decimal only
        assert_eq!(typed("1..5").value(true), 15);
        assert_eq!(typed("123456.7").as_str(), "1234.7");
        assert!(!NumField::from_digit(b'0').push(b'.', 3, false));
    }

    #[test]
    fn interval_floor() {
        let st = AppState::new();
        st.vals[1].store(0, O::Relaxed);
        assert_eq!(st.interval(), Duration::from_millis(1));
        st.vals[MS_FIELD].store(1, O::Relaxed);
        assert_eq!(st.interval(), Duration::from_micros(100));
    }

    #[test]
    fn every_key_name_has_glyphs() {
        for ch in KEY_NAMES.bytes().filter(|&c| c != b' ' && c != b'-') {
            assert!(CHARS.contains(&ch), "{}", ch as char);
        }
    }

    #[test]
    fn clipping_never_panics() {
        let mut px = vec![0; FRAME_PX];
        let mut c = Canvas { w: W, h: H, px: &mut px };
        for (x, y) in [(-9, -9), (W - 5, H - 5), (-100, 3), (W, H)] {
            c.text(x, y, "AB", WHITE);
            c.round_rect(Rect::new(x, y, 40, 24), RADIUS, WHITE);
        }
    }
}
