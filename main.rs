use std::{
    error::Error,
    fmt::{self, Write},
    fs,
    os::fd::{AsFd, AsRawFd, FromRawFd, OwnedFd},
    path::Path,
    sync::{
        atomic::{AtomicBool, AtomicI32, AtomicU16, AtomicU32, Ordering as O},
        Arc, Mutex, OnceLock,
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

use evdev::{uinput::VirtualDevice, AttributeSet, Device, EventType, InputEvent, KeyCode};

const BTN_LEFT: u16 = 272;
const BTN_RIGHT: u16 = 273;
const KEY_ESC: u16 = 1;
const THREAD_STACK: usize = 16 * 1024;
const MAX_HITS: usize = 16;
const MAX_DEV_SLOTS: usize = 32;

const S: i32 = 2;
const CW: i32 = 8 * S;
const PAD_X: i32 = 12;
const COL_2: i32 = PAD_X + 144;
const COL_3: i32 = PAD_X + 224;
const W: i32 = 340;
const H: i32 = 340;
const FRAME_PX: usize = (W * H) as usize;

const FIELDS: usize = 5;
const MAXW: [usize; FIELDS] = [3, 3, 4, 4, 4];

const fn rgb(r: u8, g: u8, b: u8) -> u32 {
    0xFF00_0000 | (r as u32) << 16 | (g as u32) << 8 | b as u32
}

const BLACK: u32 = rgb(0, 0, 0);
const WHITE: u32 = rgb(255, 255, 255);
const MUT: u32 = rgb(120, 120, 120);
const CYAN: u32 = rgb(85, 255, 255);
const YEL: u32 = rgb(255, 255, 85);
const SURF: u32 = rgb(30, 30, 30);
const BTN_GREEN: u32 = rgb(20, 140, 30);
const BTN_RED: u32 = rgb(160, 25, 25);
const BTN_GRAY: u32 = rgb(70, 70, 80);

// Bitmap 8x6 font, code points 0x20..0x5F. Bit 7 = leftmost pixel.
#[rustfmt::skip]
const GLYPH: [[u8; 6]; 64] = [
    [0x00,0x00,0x00,0x00,0x00,0x00],[0x18,0x18,0x18,0x00,0x18,0x00],[0x36,0x36,0x00,0x00,0x00,0x00],[0x36,0x7F,0x36,0x7F,0x36,0x00],
[0x18,0x3E,0x60,0x06,0x7C,0x18],[0x66,0x0C,0x18,0x30,0x66,0x00],[0x38,0x60,0x3B,0x66,0x3B,0x00],[0x18,0x18,0x00,0x00,0x00,0x00],
[0x0C,0x18,0x18,0x18,0x18,0x0C],[0x18,0x0C,0x0C,0x0C,0x0C,0x18],[0x00,0x1C,0x7F,0x36,0x00,0x00],[0x00,0x18,0x7E,0x18,0x00,0x00],
[0x00,0x00,0x00,0x18,0x10,0x00],[0x00,0x00,0x7F,0x00,0x00,0x00],[0x00,0x00,0x00,0x00,0x18,0x00],[0x03,0x06,0x0C,0x18,0x30,0x60],
[0x3E,0x63,0x63,0x63,0x3E,0x00],[0x38,0x18,0x18,0x18,0x7E,0x00],[0x3E,0x63,0x0C,0x30,0x7F,0x00],[0x7E,0x03,0x1E,0x03,0x7E,0x00],
[0x0E,0x1E,0x36,0x7F,0x06,0x00],[0x7E,0x60,0x7E,0x03,0x7E,0x00],[0x3C,0x60,0x7E,0x63,0x3E,0x00],[0x7F,0x06,0x0C,0x18,0x30,0x00],
[0x3E,0x63,0x3E,0x63,0x3E,0x00],[0x3E,0x63,0x3F,0x03,0x1E,0x00],[0x00,0x18,0x00,0x00,0x18,0x00],[0x00,0x18,0x00,0x00,0x18,0x10],
[0x07,0x1C,0x70,0x1C,0x07,0x00],[0x00,0x3E,0x00,0x3E,0x00,0x00],[0x70,0x1C,0x07,0x1C,0x70,0x00],[0x3C,0x06,0x1C,0x00,0x18,0x00],
[0x1E,0x41,0x5D,0x5F,0x40,0x1C],[0x1C,0x36,0x63,0x7F,0x63,0x00],[0x7E,0x33,0x3E,0x33,0x7E,0x00],[0x3F,0x63,0x60,0x63,0x3E,0x00],
[0x7E,0x33,0x33,0x33,0x7E,0x00],[0x7F,0x30,0x3C,0x30,0x7F,0x00],[0x7F,0x30,0x3C,0x30,0x78,0x00],[0x3F,0x60,0x6F,0x63,0x3F,0x00],
[0x63,0x63,0x7F,0x63,0x63,0x00],[0x7E,0x18,0x18,0x18,0x7E,0x00],[0x1F,0x06,0x06,0x66,0x3C,0x00],[0x73,0x36,0x3C,0x36,0x73,0x00],
[0x78,0x30,0x30,0x30,0x7F,0x00],[0x41,0x63,0x77,0x6B,0x63,0x00],[0x63,0x73,0x6B,0x67,0x63,0x00],[0x3E,0x63,0x63,0x63,0x3E,0x00],
[0x7E,0x33,0x3E,0x30,0x78,0x00],[0x3E,0x63,0x63,0x63,0x3E,0x1B],[0x7E,0x33,0x3E,0x36,0x7B,0x00],[0x3E,0x60,0x3E,0x03,0x3E,0x00],
[0x7E,0x5A,0x18,0x18,0x3C,0x00],[0x63,0x63,0x63,0x63,0x3E,0x00],[0x63,0x63,0x36,0x1C,0x08,0x00],[0x63,0x63,0x6B,0x3E,0x14,0x00],
[0x63,0x36,0x1C,0x36,0x63,0x00],[0x63,0x36,0x1C,0x08,0x1C,0x00],[0x7F,0x06,0x1C,0x30,0x7F,0x00],[0x1E,0x18,0x18,0x18,0x18,0x1E],
[0x60,0x30,0x18,0x0C,0x06,0x03],[0x3C,0x0C,0x0C,0x0C,0x0C,0x3C],[0x18,0x3C,0x66,0x00,0x00,0x00],[0x00,0x00,0x00,0x00,0x00,0xFF],
];

//  fixed-capacity buffers

struct SliceWriter<'a> {
    buf: &'a mut [u8],
    pos: usize,
}

impl Write for SliceWriter<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let b = s.as_bytes();
        let n = b.len().min(self.buf.len() - self.pos);
        self.buf[self.pos..self.pos + n].copy_from_slice(&b[..n]);
        self.pos += n;
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct NumField {
    buf: [u8; 4],
    len: usize,
}

impl NumField {
    const fn from_digit(d: u8) -> Self {
        let mut buf = [0u8; 4];
        buf[0] = d;
        Self { buf, len: 1 }
    }

    fn as_str(&self) -> &str {
        std::str::from_utf8(&self.buf[..self.len]).unwrap_or("0")
    }

    fn parse_u32(&self) -> u32 {
        self.buf[..self.len]
        .iter()
        .fold(0u32, |v, &b| {
            v.saturating_mul(10).saturating_add((b - b'0') as u32)
        })
    }

    fn pop(&mut self) -> bool {
        (self.len > 0).then(|| self.len -= 1).is_some()
    }

    fn push_digit(&mut self, digit: u8, max_len: usize) -> bool {
        if max_len == 0 {
            return false;
        }
        if self.as_str() == "0" {
            self.len = 0;
        }
        let cap = max_len.min(self.buf.len());
        if self.len < cap {
            self.buf[self.len] = b'0' + digit;
            self.len += 1;
            true
        } else {
            false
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

struct DevRegistry {
    seen: [Option<DevName>; MAX_DEV_SLOTS],
    skip: [Option<DevName>; MAX_DEV_SLOTS],
}

impl DevRegistry {
    const fn new() -> Self {
        Self {
            seen: [None; MAX_DEV_SLOTS],
            skip: [None; MAX_DEV_SLOTS],
        }
    }

    fn contains(list: &[Option<DevName>; MAX_DEV_SLOTS], name: &[u8]) -> bool {
        list.iter().flatten().any(|d| d.as_bytes() == name)
    }

    fn contains_seen(&self, name: &[u8]) -> bool {
        Self::contains(&self.seen, name)
    }

    fn contains_skip(&self, name: &[u8]) -> bool {
        Self::contains(&self.skip, name)
    }

    fn insert_seen(&mut self, name: &[u8]) -> bool {
        if self.contains_seen(name) {
            return true;
        }
        if let Some(slot) = self.seen.iter_mut().find(|s| s.is_none()) {
            *slot = Some(DevName::from_bytes(name));
            true
        } else {
            false
        }
    }

    fn remove_seen(&mut self, name: &[u8]) {
        if let Some(slot) = self
            .seen
            .iter_mut()
            .find(|s| s.is_some_and(|d| d.as_bytes() == name))
            {
                *slot = None;
            }
    }

    fn insert_skip(&mut self, name: &[u8]) {
        if !self.contains_skip(name) {
            if let Some(slot) = self.skip.iter_mut().find(|s| s.is_none()) {
                *slot = Some(DevName::from_bytes(name));
            }
        }
    }

    fn retain_skip<F: FnMut(&str) -> bool>(&mut self, mut keep: F) {
        for slot in &mut self.skip {
            if let Some(d) = *slot {
                if !keep(d.as_str()) {
                    *slot = None;
                }
            }
        }
    }

    fn any_seen(&self) -> bool {
        self.seen.iter().any(|s| s.is_some())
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
    vals: [AtomicU32; FIELDS],
    clicks: AtomicU32,
    parker: OnceLock<thread::Thread>,
    wake_fd: AtomicI32,
}

fn wake(state: &AppState) {
    if let Some(t) = state.parker.get() {
        t.unpark();
    }
}

fn notify(state: &AppState) {
    let fd = state.wake_fd.load(O::Relaxed);
    if fd >= 0 {
        let b = [1u8];
        unsafe {
            libc::write(fd, b.as_ptr().cast(), 1);
        }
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

fn write_key_name(code: u16, out: &mut [u8; 20]) -> &str {
    if code == 0 {
        return "NONE";
    }
    let mut tmp = [0u8; 24];
    let mut w = SliceWriter {
        buf: &mut tmp,
        pos: 0,
    };
    let _ = write!(w, "{:?}", KeyCode::new(code));
    let pos = w.pos;
    drop(w);
    let raw = &tmp[..pos];
    let trimmed = raw.strip_prefix(b"KEY_").unwrap_or(raw);
    let n = trimmed.len().min(out.len());
    out[..n].copy_from_slice(&trimmed[..n]);
    std::str::from_utf8(&out[..n]).unwrap_or("KEY")
}

fn spawn_small(f: impl FnOnce() + Send + 'static) -> std::io::Result<()> {
    thread::Builder::new()
    .stack_size(THREAD_STACK)
    .spawn(f)
    .map(|_| ())
}

fn wait(state: &AppState, dur: Duration) -> bool {
    let deadline = Instant::now() + dur;
    loop {
        if !state.running.load(O::Relaxed) || state.shutdown.load(O::Relaxed) {
            return false;
        }
        let now = Instant::now();
        if now >= deadline {
            return true;
        }
        let rem = deadline - now;
        if rem > Duration::from_millis(2) {
            thread::park_timeout(rem - Duration::from_millis(2));
        } else {
            std::hint::spin_loop();
        }
    }
}

// drawing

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

    fn text(&mut self, x: i32, y: i32, s: &str, c: u32) {
        self.text_k(x, y, s, c, S);
    }

    fn text_k(&mut self, mut x: i32, y: i32, s: &str, c: u32, k: i32) {
        for ch in s.bytes().map(|b| b.to_ascii_uppercase()) {
            if (0x20..0x60).contains(&ch) {
                let g = GLYPH[(ch - 0x20) as usize];
                for (r, row) in g.iter().enumerate() {
                    for bit in 0..8i32 {
                        if (row >> (7 - bit)) & 1 == 1 {
                            self.rect(x + bit * k, y + r as i32 * k, k, k, c);
                        }
                    }
                }
            }
            x += 8 * k;
        }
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

fn push_hit(hits: &mut Hits, r: Rect, h: Hit) {
    if let Some(slot) = hits.iter_mut().find(|s| s.is_none()) {
        *slot = Some((r, h));
    }
}

fn radio(c: &mut Canvas, hits: &mut Hits, x: i32, y: i32, label: &str, idx: usize, on: bool) {
    c.text(x, y, if on { "(X)" } else { "( )" }, if on { CYAN } else { MUT });
    c.text(x + 4 * CW, y, label, WHITE);
    let w = (4 + label.len() as i32) * CW;
    push_hit(
        hits,
        Rect {
            x: x - 4,
            y: y - 4,
            w: w + 8,
            h: 20,
        },
        Hit::Radio(idx),
    );
}

fn button(c: &mut Canvas, hits: &mut Hits, x: i32, y: i32, label: &str, hit: Hit, bg: u32) {
    let w = label.len() as i32 * CW + 12;
    c.rect(x - 6, y - 4, w, 20, bg);
    c.text(x, y, label, WHITE);
    push_hit(
        hits,
        Rect {
            x: x - 6,
            y: y - 4,
            w,
            h: 20,
        },
        hit,
    );
}

fn field(
    c: &mut Canvas,
    hits: &mut Hits,
    x: i32,
    y: i32,
    label: &str,
    id: usize,
    val: &str,
    focus: usize,
) {
    let n = MAXW[id];
    let ni = n as i32;
    let bx = x + label.len() as i32 * CW;
    let (bc, vc) = if focus == id { (CYAN, CYAN) } else { (MUT, WHITE) };

    c.text(x, y, label, WHITE);
    c.rect(bx - 2, y - 4, (ni + 2) * CW + 4, 20, SURF);
    c.text(bx, y, "[", bc);

    let pad_buf = [b' '; 4];
    let pad = n.saturating_sub(val.len()).min(4);
    if pad > 0 {
        c.text(
            bx + CW,
            y,
            std::str::from_utf8(&pad_buf[..pad]).unwrap_or(""),
               vc,
        );
    }
    c.text(bx + (1 + pad as i32) * CW, y, val, vc);
    c.text(bx + (ni + 1) * CW, y, "]", bc);

    push_hit(
        hits,
        Rect {
            x: bx - 2,
            y: y - 4,
            w: (ni + 2) * CW + 4,
             h: 20,
        },
        Hit::Field(id),
    );
}

fn render(
    c: &mut Canvas,
    hits: &mut Hits,
    st: &AppState,
    fields: &[NumField; FIELDS],
    focus: usize,
) {
    let o = O::Relaxed;
    c.px.fill(BLACK);

    let running = st.running.load(o);
    let hold_mode = st.hold_mode.load(o);
    let grabbing = st.grabbing.load(o);
    let right = st.button_code.load(o) == BTN_RIGHT;
    let hk = st.hotkey_code.load(o);

    c.text(PAD_X, 12, "BUTTON", CYAN);
    radio(c, hits, PAD_X, 34, "LEFT", 0, !right);
    radio(c, hits, COL_2, 34, "RIGHT", 1, right);

    c.text(PAD_X, 64, "INTERVAL", CYAN);
    field(c, hits, PAD_X, 86, "MIN ", 0, fields[0].as_str(), focus);
    field(c, hits, PAD_X, 110, "SEC ", 1, fields[1].as_str(), focus);
    field(c, hits, PAD_X, 134, "MS  ", 2, fields[2].as_str(), focus);

    field(c, hits, PAD_X, 164, "HOLD MS ", 3, fields[3].as_str(), focus);
    field(c, hits, PAD_X, 190, "REPEAT  ", 4, fields[4].as_str(), focus);
    c.text(COL_2 + 96, 190, "0=INF", MUT);

    c.text(PAD_X, 220, "HOTKEY", CYAN);
    button(
        c,
        hits,
        COL_2,
        220,
        if hold_mode { "HOLD:ON" } else { "HOLD:OFF" },
            Hit::ToggleHold,
           if hold_mode { BTN_GREEN } else { BTN_GRAY },
    );

    let mut key_buf = [0u8; 20];
    let (txt, col) = if grabbing {
        ("...", YEL)
    } else if hk == 0 {
        ("NONE", MUT)
    } else {
        (write_key_name(hk, &mut key_buf), CYAN)
    };

    c.text(PAD_X, 246, txt, col);
    button(c, hits, COL_2, 246, "SET", Hit::SetHk, BTN_GRAY);
    button(c, hits, COL_3, 246, "CLEAR", Hit::ClearHk, BTN_GRAY);

    let (bg, label) = if running {
        (BTN_RED, "STOP")
    } else {
        (BTN_GREEN, "START")
    };

    let bw = W - PAD_X * 2;
    let bh = 38;
    let by = 292;

    c.rect(PAD_X, by, bw, bh, bg);

    let action_scale = 3;
    let tw = 8 * action_scale * label.len() as i32;
    let th = 6 * action_scale;

    c.text_k(
        PAD_X + (bw - tw) / 2,
             by + (bh - th) / 2,
             label,
             WHITE,
             action_scale,
    );

    push_hit(
        hits,
        Rect {
            x: PAD_X,
            y: by,
            w: bw,
            h: bh,
        },
        Hit::Start,
    );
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
                    eprintln!(
                        "[rlicker] UINPUT UNAVAILABLE: NEED WRITE ACCESS TO /DEV/UINPUT."
                    );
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

        notify(&st);
    }

    fn store_field(&self, id: usize) {
        self.state.vals[id].store(self.fields[id].parse_u32(), O::Relaxed);
    }

    fn on_key(&mut self, key: u32) {
        if self.state.grabbing.load(O::Relaxed) || FIELDS == 0 {
            return;
        }

        let id = self.focus % FIELDS;

        let digit: u8 = match key {
            14 | 22 => {
                if self.fields[id].pop() {
                    self.store_field(id);
                }
                return;
            }

            15 | 23 => {
                self.focus = (id + 1) % FIELDS;
                return;
            }

            2..=10 => (key - 1) as u8,
            11 | 82 => 0,
            71..=73 => (key - 64) as u8,
            75..=77 => (key - 71) as u8,
            79..=81 => (key - 78) as u8,
            _ => return,
        };

        if self.fields[id].push_digit(digit, MAXW.get(id).copied().unwrap_or(0)) {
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
            self.pixels = std::ptr::null_mut();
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

            wl_pointer::Event::Button {
                button,
                state,
                ..
            } => {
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

// worker threads

fn clicker_loop(state: Arc<AppState>) {
    let _ = state.parker.set(thread::current());

    let built = (|| -> Result<VirtualDevice, &'static str> {
        let mut keys = AttributeSet::<KeyCode>::new();
        keys.insert(KeyCode::BTN_LEFT);
        keys.insert(KeyCode::BTN_RIGHT);

        VirtualDevice::builder()
        .map_err(|_| "UINPUT BUILDER FAILED")?
        .name("rlicker-uinput")
        .with_keys(&keys)
        .map_err(|_| "UINPUT WITH_KEYS FAILED")?
        .build()
        .map_err(|_| "UINPUT UNAVAILABLE: NEED WRITE ACCESS TO /DEV/UINPUT.")
    })();

    let mut device = match built {
        Ok(d) => d,
        Err(e) => {
            eprintln!("[rlicker] {e}");
            return;
        }
    };

    state.uinput_ok.store(true, O::Relaxed);
    notify(&state);

    let v = |i: usize| state.vals[i].load(O::Relaxed) as u64;

    loop {
        if state.shutdown.load(O::Relaxed) {
            return;
        }

        if !state.running.load(O::Relaxed) {
            thread::park_timeout(Duration::from_secs(1));
            continue;
        }

        if state.pointer_inside.load(O::Relaxed) {
            thread::park_timeout(Duration::from_millis(100));
            continue;
        }

        let btn = state.button_code.load(O::Relaxed);
        let t0 = Instant::now();

        let _ = device.emit(&[InputEvent::new(EventType::KEY.0, btn, 1)]);

        let hold = v(3);
        if hold > 0 {
            wait(&state, Duration::from_millis(hold));
        }

        let _ = device.emit(&[InputEvent::new(EventType::KEY.0, btn, 0)]);

        if !state.running.load(O::Relaxed) {
            continue;
        }

        let n = state.clicks.fetch_add(1, O::Relaxed) + 1;
        let limit = v(4) as u32;

        if limit > 0 && n >= limit {
            set_running(&state, false);
            continue;
        }

        let interval = (v(0) * 60_000 + v(1) * 1_000 + v(2)).max(1);
        let target = Duration::from_millis(interval);
        let spent = t0.elapsed();

        if target > spent {
            wait(&state, target - spent);
        }
    }
}

fn handle_ev(state: &AppState, ev: InputEvent) {
    if ev.event_type() != EventType::KEY {
        return;
    }

    let (code, value) = (ev.code(), ev.value());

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

fn device_reader(
    mut dev: Device,
    state: Arc<AppState>,
    reg: Arc<Mutex<DevRegistry>>,
    name: DevName,
) {
    eprintln!("[rlicker] Keyboard reader started: {}", name.as_str());

    loop {
        if state.shutdown.load(O::Relaxed) {
            break;
        }

        match dev.fetch_events() {
            Ok(events) => {
                for event in events {
                    handle_ev(&state, event);
                }
            }

            Err(err) => {
                eprintln!(
                    "[rlicker] Keyboard reader stopped: {}: {err}",
                    name.as_str()
                );
                break;
            }
        }
    }

    let kb = {
        let mut r = reg.lock().unwrap_or_else(|e| e.into_inner());
        r.remove_seen(name.as_bytes());
        r.any_seen()
    };

    if !kb {
        state.hotkey_held.store(false, O::SeqCst);

        if state.hold_mode.load(O::Relaxed) {
            set_running(&state, false);
        }
    }

    notify(&state);
}

fn scan_devices(state: &Arc<AppState>, reg: &Arc<Mutex<DevRegistry>>) {
    let mut path_buf = [0u8; 40];
    let prefix = b"/dev/input/";

    {
        let mut r = reg.lock().unwrap_or_else(|e| e.into_inner());

        r.retain_skip(|n| {
            let nb = n.as_bytes();
            let total = prefix.len() + nb.len();

            if total > path_buf.len() {
                return false;
            }

            path_buf[..prefix.len()].copy_from_slice(prefix);
            path_buf[prefix.len()..total].copy_from_slice(nb);

            let s = std::str::from_utf8(&path_buf[..total]).unwrap_or("");
            Path::new(s).exists()
        });
    }

    let Ok(rd) = fs::read_dir("/dev/input") else {
        return;
    };

    for e in rd.flatten() {
        if state.shutdown.load(O::Relaxed) {
            return;
        }

        let os_name = e.file_name();
        let nb = os_name.as_encoded_bytes();

        if !nb.starts_with(b"event") || nb.len() > 24 {
            continue;
        }

        {
            let r = reg.lock().unwrap_or_else(|e| e.into_inner());

            if r.contains_skip(nb) || r.contains_seen(nb) {
                continue;
            }
        }

        let Ok(dev) = Device::open(e.path()) else {
            continue;
        };

        if !dev
            .supported_keys()
            .is_some_and(|k| k.contains(KeyCode::KEY_ENTER))
            {
                reg.lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert_skip(nb);
                continue;
            }

            let dev_name = DevName::from_bytes(nb);

        eprintln!("[rlicker] Keyboard detected: {}", dev_name.as_str());

        if !reg
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert_seen(nb)
            {
                continue;
            }

            let (st, rg) = (state.clone(), reg.clone());

        if spawn_small(move || device_reader(dev, st, rg, dev_name)).is_err() {
            reg.lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove_seen(nb);

            eprintln!(
                "[rlicker] Failed to start keyboard reader: {}",
                dev_name.as_str()
            );
        }
    }
}

// main

fn cleanup_fds(state: &AppState, wake_rd: i32, wake_wr: i32) {
    state.shutdown.store(true, O::SeqCst);
    state.running.store(false, O::SeqCst);
    wake(state);

    unsafe {
        libc::close(wake_rd);
        libc::close(wake_wr);
    }
}

fn main() -> Result<(), Box<dyn Error>> {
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

    let state = Arc::new(AppState {
        running: AtomicBool::new(false),
                         hold_mode: AtomicBool::new(false),
                         hotkey_held: AtomicBool::new(false),
                         grabbing: AtomicBool::new(false),
                         shutdown: AtomicBool::new(false),
                         pointer_inside: AtomicBool::new(false),
                         uinput_ok: AtomicBool::new(false),
                         button_code: AtomicU16::new(BTN_LEFT),
                         hotkey_code: AtomicU16::new(0),
                         vals: [
                             AtomicU32::new(0),
                         AtomicU32::new(1),
                         AtomicU32::new(0),
                         AtomicU32::new(0),
                         AtomicU32::new(0),
                         ],
                         clicks: AtomicU32::new(0),
                         parker: OnceLock::new(),
                         wake_fd: AtomicI32::new(-1),
    });

    let mut pfd = [0 as libc::c_int; 2];

    if unsafe {
        libc::pipe2(
            pfd.as_mut_ptr(),
                    libc::O_CLOEXEC | libc::O_NONBLOCK,
        )
    } != 0
    {
        return Err("pipe2 failed".into());
    }

    let (wake_rd, wake_wr) = (pfd[0], pfd[1]);
    state.wake_fd.store(wake_wr, O::Relaxed);

    spawn_small({
        let s = state.clone();
        move || clicker_loop(s)
    })?;

    let reg = Arc::new(Mutex::new(DevRegistry::new()));
    scan_devices(&state, &reg);

    let mut app = App {
        state: state.clone(),
        surface,
        buffer,
        pixels,
        map_size: size,
        pointer: None,
        keyboard: None,
        configured: false,
        fields: [
            NumField::from_digit(b'0'),
            NumField::from_digit(b'1'),
            NumField::from_digit(b'0'),
            NumField::from_digit(b'0'),
            NumField::from_digit(b'0'),
        ],
        focus: 0,
        ppx: 0,
        ppy: 0,
        hits: [None; MAX_HITS],
        quit: false,
    };

    app.surface.commit();

    let wl_fd = conn.backend().poll_fd().as_raw_fd();
    let mut junk = [0u8; 16];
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

        let now = Instant::now();
        let timeout = next_scan
        .saturating_duration_since(now)
        .as_millis()
        .min(i32::MAX as u128) as i32;

        let mut fds = [
            libc::pollfd {
                fd: wl_fd,
                events: libc::POLLIN,
                revents: 0,
            },
            libc::pollfd {
                fd: wake_rd,
                events: libc::POLLIN,
                revents: 0,
            },
        ];

        let n = unsafe { libc::poll(fds.as_mut_ptr(), 2, timeout) };

        if n < 0 {
            drop(guard);

            let err = std::io::Error::last_os_error();

            if err.kind() == std::io::ErrorKind::Interrupted {
                continue;
            }

            cleanup_fds(&state, wake_rd, wake_wr);
            return Err(format!("poll failed: {err}").into());
        }

        if fds[0].revents & libc::POLLIN != 0 {
            match guard.read() {
                Ok(_) => {}

                Err(WaylandError::Io(e))
                if e.kind() == std::io::ErrorKind::WouldBlock => {}

                Err(e) => {
                    cleanup_fds(&state, wake_rd, wake_wr);
                    return Err(e.into());
                }
            }
        } else {
            drop(guard);
        }

        let mut dirty = false;

        if fds[1].revents & libc::POLLIN != 0 {
            while unsafe {
                libc::read(wake_rd, junk.as_mut_ptr().cast(), junk.len())
            } > 0
            {}

            dirty = true;
        }

        if Instant::now() >= next_scan {
            scan_devices(&state, &reg);
            next_scan = Instant::now() + Duration::from_secs(3);
        }

        if dirty {
            app.draw();
        }
    }

    cleanup_fds(&state, wake_rd, wake_wr);
    drop(app);

    Ok(())
}
