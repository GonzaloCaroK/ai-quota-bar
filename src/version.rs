// Comprobación automática y manual de versiones contra GitHub, avisos y descarga verificada.
use std::fs;
use std::io;
use std::os::windows::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard};
use std::thread;

use serde::{Deserialize, Serialize};
use serde_json::Value;
use windows_sys::Win32::Foundation::HWND;
use windows_sys::Win32::Security::Cryptography::{BCryptHash, BCRYPT_SHA256_ALG_HANDLE};
use windows_sys::Win32::Storage::FileSystem::{
    GetFileAttributesW, FILE_ATTRIBUTE_DIRECTORY, FILE_ATTRIBUTE_REPARSE_POINT,
    INVALID_FILE_ATTRIBUTES,
};
use windows_sys::Win32::System::Threading::CREATE_NO_WINDOW;
use windows_sys::Win32::UI::WindowsAndMessaging::{AllowSetForegroundWindow, PostMessageW};

use crate::config::Paths;
use crate::plan::{self, HttpErr};
use crate::setup;
use crate::util::{now_ms, wide_str, write_atomic};
use crate::widget::WM_APP_VERSION;

pub const RELEASES_URL: &str = "https://github.com/JordyJ0estar/ai-quota-bar/releases/latest";
const API_HOST: &str = "api.github.com";
const API_PATH: &str = "/repos/JordyJ0estar/ai-quota-bar/releases/latest";
const DOWNLOAD_HOST: &str = "github.com";
const DOWNLOAD_PREFIX: &str = "/JordyJ0estar/ai-quota-bar/releases/download/";
const EVERY_MS: i64 = 6 * 3_600_000;
const RETRY_MS: i64 = 3_600_000;
const OPEN_STALE_MS: i64 = 3_600_000;
const MANUAL_COOLDOWN_MS: i64 = 60_000;
const MANUAL_NET_COOLDOWN_MS: i64 = 5_000;
const MAX_LATEST_BYTES: usize = 1024 * 1024;
const MAX_SHA256_BYTES: usize = 1024;
const MAX_ZIP_BYTES: usize = 20 * 1024 * 1024;
const UPDATE_DIR_PREFIX: &str = "AIQuotaBar-actualizar-";
const CURRENT: &str = env!("CARGO_PKG_VERSION");

static ENABLED: AtomicBool = AtomicBool::new(false);
static STATE: Mutex<VersionState> = Mutex::new(VersionState::new());
static SAVE_LOCK: Mutex<()> = Mutex::new(());

/// Estado visible en el pie de la barra lateral de Ajustes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Footer {
    Idle,
    Checking,
    UpToDate,
    Offline,
    Failed,
    Available(String),
    Downloading(String, u8),
    Installing(String),
}

/// Tipo de fallo al descargar o abrir el instalador de una actualización.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UpdateError {
    Download,
    Damaged,
    Installer,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ManualOutcome {
    Available,
    UpToDate,
    Offline,
    Failed,
}

#[derive(Default, Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct VersionCache {
    #[serde(default)]
    at: i64,
    #[serde(default)]
    latest: String,
    #[serde(default)]
    notified: String,
}

#[derive(Debug)]
struct VersionState {
    at: i64,
    retry_at: i64,
    latest: String,
    notified: String,
    loaded: bool,
    busy: bool,
    manual_found: bool,
    last_manual_at: i64,
    last_manual_outcome: Option<ManualOutcome>,
    status: Footer,
    failure: Option<UpdateError>,
}

#[derive(Debug, PartialEq, Eq)]
enum AutoPlan {
    Skip(bool),
    Fetch { prev_avail: Option<String> },
}

#[derive(Debug, PartialEq, Eq)]
enum ManualPlan {
    Ignore,
    Reuse { post: bool },
    WaitExisting,
    Fetch,
}

impl VersionState {
    const fn new() -> Self {
        Self {
            at: 0,
            retry_at: 0,
            latest: String::new(),
            notified: String::new(),
            loaded: false,
            busy: false,
            manual_found: false,
            last_manual_at: 0,
            last_manual_outcome: None,
            status: Footer::Idle,
            failure: None,
        }
    }

    fn apply_cache(&mut self, cache: VersionCache) {
        self.at = cache.at;
        self.latest = cache.latest;
        self.notified = cache.notified;
    }

    fn cache_snapshot(&self) -> VersionCache {
        VersionCache {
            at: self.at,
            latest: self.latest.clone(),
            notified: self.notified.clone(),
        }
    }

    fn available(&self, enabled: bool) -> Option<String> {
        if enabled && is_newer(&self.latest, CURRENT) {
            Some(strip_v(&self.latest).to_string())
        } else {
            None
        }
    }

    fn visible_version(&self, enabled: bool) -> Option<String> {
        if (enabled || self.manual_found) && is_newer(&self.latest, CURRENT) {
            Some(strip_v(&self.latest).to_string())
        } else {
            None
        }
    }

    fn pending_notice(&self, enabled: bool) -> Option<String> {
        let ver = self.available(enabled)?;
        if strip_v(&self.notified) != ver {
            Some(ver)
        } else {
            None
        }
    }

    fn mark_notified(&mut self) {
        self.notified = self.latest.clone();
    }

    fn footer(&self, enabled: bool) -> Footer {
        match &self.status {
            Footer::Checking | Footer::Downloading(..) | Footer::Installing(..) => {
                self.status.clone()
            }
            _ => {
                if let Some(v) = self.visible_version(enabled) {
                    Footer::Available(v)
                } else if matches!(self.status, Footer::Available(_)) {
                    Footer::Idle
                } else {
                    self.status.clone()
                }
            }
        }
    }

    fn reset_stale_on_open(&mut self) {
        if matches!(self.status, Footer::UpToDate | Footer::Offline | Footer::Failed) {
            self.status = Footer::Idle;
        }
    }

    fn should_check_on_open(&self, enabled: bool, now: i64) -> bool {
        enabled
            && !self.busy
            && !matches!(
                self.status,
                Footer::Checking | Footer::Downloading(..) | Footer::Installing(..)
            )
            && (!self.loaded || is_due_after(now, self.at, self.retry_at, OPEN_STALE_MS))
    }

    fn begin_auto(
        &mut self,
        enabled: bool,
        now: i64,
        every_ms: i64,
        prev_avail: Option<String>,
    ) -> AutoPlan {
        if !enabled {
            return AutoPlan::Skip(false);
        }
        let changed_or_notice =
            self.available(enabled) != prev_avail || self.pending_notice(enabled).is_some();
        if self.busy
            || matches!(
                self.status,
                Footer::Checking | Footer::Downloading(..) | Footer::Installing(..)
            )
            || !is_due_after(now, self.at, self.retry_at, every_ms)
        {
            return AutoPlan::Skip(changed_or_notice);
        }
        self.busy = true;
        AutoPlan::Fetch { prev_avail }
    }

    fn begin_manual(&mut self, enabled: bool, now: i64) -> ManualPlan {
        if matches!(
            self.status,
            Footer::Checking | Footer::Downloading(..) | Footer::Installing(..)
        ) {
            return ManualPlan::Ignore;
        }
        if self.busy {
            // Ya hay una consulta automática en curso: se muestra Buscando y al terminar publica el resultado.
            self.status = Footer::Checking;
            return ManualPlan::WaitExisting;
        }
        if let Some(outcome) = self.last_manual_outcome {
            let wait = if outcome == ManualOutcome::Offline {
                MANUAL_NET_COOLDOWN_MS
            } else {
                MANUAL_COOLDOWN_MS
            };
            if now >= self.last_manual_at && now - self.last_manual_at < wait {
                let prev = self.footer(enabled);
                self.status = self.footer_for_manual_outcome(outcome, enabled);
                let post = self.footer(enabled) != prev;
                return ManualPlan::Reuse { post };
            }
        }
        self.busy = true;
        self.status = Footer::Checking;
        ManualPlan::Fetch
    }

    fn footer_for_manual_outcome(&self, outcome: ManualOutcome, enabled: bool) -> Footer {
        if let Some(v) = self.visible_version(enabled) {
            return Footer::Available(v);
        }
        match outcome {
            ManualOutcome::Available | ManualOutcome::UpToDate => Footer::UpToDate,
            ManualOutcome::Offline => Footer::Offline,
            ManualOutcome::Failed => Footer::Failed,
        }
    }

    fn finish_query(
        &mut self,
        enabled: bool,
        now: i64,
        res: Result<Vec<u8>, HttpErr>,
        manual: bool,
        prev_avail: Option<String>,
    ) -> (bool, bool) {
        self.busy = false;
        let visible_manual = manual || self.status == Footer::Checking;
        let mut save = false;

        let outcome = match res {
            Err(HttpErr::Network) => {
                // Sin contacto con GitHub: reintenta más tarde solo en memoria.
                self.retry_at = now.saturating_add(RETRY_MS);
                ManualOutcome::Offline
            }
            Ok(bytes) => {
                self.at = now;
                self.retry_at = 0;
                save = true;
                match extract_valid_tag(&bytes) {
                    Some(tag) => {
                        self.latest = tag;
                        if is_newer(&self.latest, CURRENT) {
                            if visible_manual {
                                self.manual_found = true;
                                self.notified = self.latest.clone();
                            }
                            ManualOutcome::Available
                        } else {
                            self.manual_found = false;
                            ManualOutcome::UpToDate
                        }
                    }
                    None => ManualOutcome::Failed,
                }
            }
            Err(_) => {
                self.at = now;
                self.retry_at = 0;
                save = true;
                ManualOutcome::Failed
            }
        };

        if visible_manual {
            self.last_manual_at = now;
            self.last_manual_outcome = Some(outcome);
            if !matches!(self.status, Footer::Downloading(..) | Footer::Installing(..)) {
                self.status = self.footer_for_manual_outcome(outcome, enabled);
            }
        } else if !matches!(self.status, Footer::Downloading(..) | Footer::Installing(..)) {
            if let Some(v) = self.visible_version(enabled) {
                self.status = Footer::Available(v);
            } else if matches!(self.status, Footer::Available(_)) {
                self.status = Footer::Idle;
            }
        }

        let avail_changed = self.available(enabled) != prev_avail;
        let pending_notice = self.pending_notice(enabled).is_some();
        let post = visible_manual || avail_changed || pending_notice;
        (post, save)
    }

    fn begin_update(&mut self, enabled: bool) -> Option<(String, String)> {
        if matches!(
            self.status,
            Footer::Checking | Footer::Downloading(..) | Footer::Installing(..)
        ) {
            return None;
        }
        let ver = self.visible_version(enabled)?;
        let tag = self.latest.clone();
        parse(&tag)?;
        self.failure = None;
        self.status = Footer::Downloading(ver.clone(), 0);
        Some((tag, ver))
    }

    fn finish_update(&mut self, enabled: bool, err: Option<UpdateError>) {
        if let Some(e) = err {
            self.failure = Some(e);
        }
        self.status = match self.visible_version(enabled) {
            Some(v) => Footer::Available(v),
            None => Footer::Idle,
        };
    }
}

fn lock_state() -> MutexGuard<'static, VersionState> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

fn strip_v(v: &str) -> &str {
    v.strip_prefix('v').unwrap_or(v)
}

fn parse(v: &str) -> Option<(u32, u32, u32)> {
    let s = strip_v(v);
    let mut parts = s.split('.');
    let part = |p: &str| -> Option<u32> {
        if p.is_empty() || !p.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        p.parse().ok()
    };
    let major = part(parts.next()?)?;
    let minor = part(parts.next()?)?;
    let patch = part(parts.next()?)?;
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch))
}

/// Parsea la versión de `VS_FIXEDFILEINFO` (3 o 4 componentes numéricos) y devuelve `(major, minor, patch)`.
fn parse_file_version(v: &str) -> Option<(u32, u32, u32)> {
    let mut parts = v.split('.');
    let part = |p: &str| -> Option<u32> {
        if p.is_empty() || !p.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        p.parse().ok()
    };
    let major = part(parts.next()?)?;
    let minor = part(parts.next()?)?;
    let patch = part(parts.next()?)?;
    if let Some(build) = parts.next() {
        part(build)?;
    }
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch))
}

fn is_newer(latest: &str, current: &str) -> bool {
    match (parse(latest), parse(current)) {
        (Some(l), Some(c)) => l > c,
        _ => false,
    }
}

fn is_due_after(now: i64, at: i64, retry_at: i64, every_ms: i64) -> bool {
    now >= retry_at && (now.saturating_sub(at) >= every_ms || at > now)
}

#[cfg(test)]
fn is_due(now: i64, at: i64, retry_at: i64) -> bool {
    is_due_after(now, at, retry_at, EVERY_MS)
}

fn extract_valid_tag(bytes: &[u8]) -> Option<String> {
    let v: Value = serde_json::from_slice(bytes).ok()?;
    let tag = v.get("tag_name")?.as_str()?;
    parse(tag)?;
    Some(tag.to_string())
}

fn cache_path() -> PathBuf {
    Paths::resolve().file("version-check.json")
}

fn read_cache(path: &Path) -> Option<VersionCache> {
    let text = fs::read_to_string(path).ok()?;
    serde_json::from_str(&text).ok()
}

/// Serializa captura y escritura de `version-check.json` sin retener `STATE` durante el disco.
fn save_cache(path: &Path) {
    if crate::is_revoked() {
        return;
    }
    let _guard = SAVE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    if crate::is_revoked() {
        return;
    }
    let cache = lock_state().cache_snapshot();
    if let Ok(bytes) = serde_json::to_vec(&cache) {
        let _ = write_atomic(path, &bytes);
    }
}

fn ensure_loaded(path: &Path) {
    if lock_state().loaded {
        return;
    }
    let loaded = read_cache(path);
    let mut st = lock_state();
    if !st.loaded {
        if let Some(c) = loaded {
            st.apply_cache(c);
        }
        st.loaded = true;
    }
}

fn post_version(hwnd_raw: isize) {
    let hwnd = hwnd_raw as HWND;
    if !hwnd.is_null() {
        unsafe {
            PostMessageW(hwnd, WM_APP_VERSION, 0, 0);
        }
    }
}

#[cfg(debug_assertions)]
fn update_dir_override() -> Option<PathBuf> {
    let dir = std::env::var_os("AQB_UPDATE_DIR").filter(|v| !v.is_empty())?;
    let p = PathBuf::from(dir);
    if p.is_absolute() { Some(p) } else { None }
}

#[cfg(not(debug_assertions))]
fn update_dir_override() -> Option<PathBuf> {
    None
}

fn fetch_latest_bytes(now: i64) -> Result<Vec<u8>, HttpErr> {
    if let Some(dir) = update_dir_override() {
        let bytes = fs::read(dir.join("latest.json")).map_err(|_| HttpErr::Network)?;
        if bytes.len() > MAX_LATEST_BYTES {
            return Err(HttpErr::Network);
        }
        return Ok(bytes);
    }
    plan::winhttp_get(API_HOST, API_PATH, "", now)
}

fn fetch_release_asset(
    tag: &str,
    name: &str,
    max_bytes: usize,
    now: i64,
    progress: &mut dyn FnMut(usize, Option<usize>),
) -> Result<Vec<u8>, HttpErr> {
    if let Some(dir) = update_dir_override() {
        let bytes = fs::read(dir.join(name)).map_err(|_| HttpErr::Network)?;
        if bytes.len() > max_bytes {
            return Err(HttpErr::Network);
        }
        progress(bytes.len(), Some(bytes.len()));
        return Ok(bytes);
    }
    let path = format!("{DOWNLOAD_PREFIX}{tag}/{name}");
    plan::winhttp_fetch(DOWNLOAD_HOST, &path, "", now, true, max_bytes, progress)
}

// --- API pública ---

pub fn set_enabled(on: bool) {
    ENABLED.store(on, Ordering::Release);
}

pub fn available() -> Option<String> {
    let enabled = ENABLED.load(Ordering::Acquire);
    lock_state().available(enabled)
}

pub fn take_notice() -> Option<String> {
    let enabled = ENABLED.load(Ordering::Acquire);
    lock_state().pending_notice(enabled)
}

pub fn mark_notified() {
    lock_state().mark_notified();
    save_cache(&cache_path());
}

pub fn footer() -> Footer {
    let enabled = ENABLED.load(Ordering::Acquire);
    lock_state().footer(enabled)
}

pub fn has_failure() -> bool {
    lock_state().failure.is_some()
}

pub fn take_failure() -> Option<UpdateError> {
    lock_state().failure.take()
}

/// Comprobación automática y silenciosa desde el hilo de trabajo (síncrona allí).
pub fn check_auto() -> bool {
    run_auto_with_interval(EVERY_MS)
}

fn run_auto_with_interval(every_ms: i64) -> bool {
    let enabled = ENABLED.load(Ordering::Acquire);
    if !enabled || crate::is_revoked() {
        return false;
    }
    let path = cache_path();
    let prev_avail = lock_state().available(enabled);
    ensure_loaded(&path);

    let now = now_ms();
    let plan = lock_state().begin_auto(enabled, now, every_ms, prev_avail);
    let prev_avail = match plan {
        AutoPlan::Skip(notify) => return notify,
        AutoPlan::Fetch { prev_avail } => prev_avail,
    };

    let res = fetch_latest_bytes(now);
    let finish_now = now_ms();
    let enabled_now = ENABLED.load(Ordering::Acquire);
    let (post, should_save) =
        lock_state().finish_query(enabled_now, finish_now, res, false, prev_avail);

    if should_save {
        save_cache(&path);
    }
    post
}

/// Al abrir Ajustes: limpia un resultado previo caducado y comprueba en segundo plano si pasó 1 h.
pub fn check_on_open(hwnd: HWND) {
    let enabled = ENABLED.load(Ordering::Acquire);
    let now = now_ms();
    let should_run = {
        let mut st = lock_state();
        st.reset_stale_on_open();
        !crate::is_revoked() && st.should_check_on_open(enabled, now)
    };
    if !should_run {
        return;
    }
    let hwnd_raw = hwnd as isize;
    let _ = thread::Builder::new()
        .name("version-open".to_string())
        .spawn(move || {
            if run_auto_with_interval(OPEN_STALE_MS) {
                post_version(hwnd_raw);
            }
        });
}

/// Comprobación manual disparada por el usuario (funciona incluso con avisos automáticos apagados).
pub fn check_now(hwnd: HWND) {
    let enabled = ENABLED.load(Ordering::Acquire);
    let now = now_ms();
    let plan = lock_state().begin_manual(enabled, now);
    let hwnd_raw = hwnd as isize;
    match plan {
        ManualPlan::Ignore => return,
        ManualPlan::Reuse { post } => {
            if post {
                post_version(hwnd_raw);
            }
            return;
        }
        ManualPlan::WaitExisting => {
            post_version(hwnd_raw);
            return;
        }
        ManualPlan::Fetch => {
            post_version(hwnd_raw);
        }
    }

    let spawned = thread::Builder::new()
        .name("version-check".to_string())
        .spawn(move || {
            let path = cache_path();
            ensure_loaded(&path);
            let res = fetch_latest_bytes(now_ms());
            let finish_now = now_ms();
            let enabled_now = ENABLED.load(Ordering::Acquire);
            let prev_avail = lock_state().available(enabled_now);
            let (_post, should_save) =
                lock_state().finish_query(enabled_now, finish_now, res, true, prev_avail);
            if should_save {
                save_cache(&path);
            }
            post_version(hwnd_raw);
        });
    if spawned.is_err() {
        let enabled_now = ENABLED.load(Ordering::Acquire);
        let prev_avail = lock_state().available(enabled_now);
        let _ = lock_state().finish_query(
            enabled_now,
            now_ms(),
            Err(HttpErr::Network),
            true,
            prev_avail,
        );
        post_version(hwnd_raw);
    }
}

/// Descarga, verifica e inicia el instalador de la versión anunciada (atómico contra doble clic).
pub fn start_update(hwnd: HWND) {
    if crate::is_revoked() {
        return;
    }
    let enabled = ENABLED.load(Ordering::Acquire);
    let Some((tag, ver)) = lock_state().begin_update(enabled) else {
        return;
    };
    let hwnd_raw = hwnd as isize;
    post_version(hwnd_raw);

    let spawned = thread::Builder::new()
        .name("version-update".to_string())
        .spawn(move || {
            run_update_thread(hwnd_raw, &tag, &ver);
        });
    if spawned.is_err() {
        let enabled_now = ENABLED.load(Ordering::Acquire);
        lock_state().finish_update(enabled_now, Some(UpdateError::Installer));
        post_version(hwnd_raw);
    }
}

/// Envoltorio con salida única para fijar siempre el estado final y limpiar la carpeta temporal.
fn run_update_thread(hwnd_raw: isize, tag: &str, ver: &str) {
    let temp_root = std::env::temp_dir();
    let mut created_dir: Option<PathBuf> = None;

    let result = run_update_steps(hwnd_raw, tag, ver, &temp_root, &mut created_dir);

    if let Some(dir) = created_dir {
        let _ = remove_dir_no_reparse(&dir);
    }
    let err = result.err();
    let enabled = ENABLED.load(Ordering::Acquire);
    lock_state().finish_update(enabled, err);
    post_version(hwnd_raw);
}

fn run_update_steps(
    hwnd_raw: isize,
    tag: &str,
    ver: &str,
    temp_root: &Path,
    created_dir: &mut Option<PathBuf>,
) -> Result<(), UpdateError> {
    let mut on_pct = |pct: u8| {
        {
            let mut st = lock_state();
            if matches!(st.status, Footer::Downloading(..)) {
                st.status = Footer::Downloading(ver.to_string(), pct);
            }
        }
        post_version(hwnd_raw);
    };
    let mut live_fetch =
        |name: &str, max_bytes: usize, progress: &mut dyn FnMut(usize, Option<usize>)| {
            fetch_release_asset(tag, name, max_bytes, now_ms(), progress)
        };

    let (dir, exe) = prepare_update(tag, temp_root, &mut live_fetch, &mut on_pct)?;
    *created_dir = Some(dir);

    if crate::is_revoked() {
        return Ok(());
    }
    // ponytail: una copia portable (fuera de la carpeta instalada) sigue abierta tras instalar; pasar su PID al instalador si llega a importar.
    let mut child = Command::new(&exe)
        .arg("--instalar")
        .current_dir(temp_root)
        .spawn()
        .map_err(|_| UpdateError::Installer)?;
    unsafe {
        AllowSetForegroundWindow(child.id());
    }
    {
        let mut st = lock_state();
        st.status = Footer::Installing(ver.to_string());
    }
    post_version(hwnd_raw);

    let _ = child.wait();
    Ok(())
}

/// Pasos 1 a 4 de la actualización: descarga, SHA-256 en memoria, extracción y verificación de versión.
fn prepare_update(
    tag: &str,
    temp_root: &Path,
    fetch: &mut dyn FnMut(
        &str,
        usize,
        &mut dyn FnMut(usize, Option<usize>),
    ) -> Result<Vec<u8>, HttpErr>,
    on_percent: &mut dyn FnMut(u8),
) -> Result<(PathBuf, PathBuf), UpdateError> {
    let expected_ver = parse(tag).ok_or(UpdateError::Damaged)?;

    // 1. Descarga de .sha256 y .zip anclados a la etiqueta anunciada.
    let sha_bytes = fetch("AIQuotaBar.zip.sha256", MAX_SHA256_BYTES, &mut |_, _| {})
        .map_err(|_| UpdateError::Download)?;
    let expected_hash = parse_sha256_file(&sha_bytes).ok_or(UpdateError::Damaged)?;

    let mut last_pct: u8 = 0;
    let zip_bytes = fetch(
        "AIQuotaBar.zip",
        MAX_ZIP_BYTES,
        &mut |received, content_len| {
            if let Some(total) = content_len.filter(|&t| t > 0) {
                let pct = ((received as u128 * 100) / total as u128).min(100) as u8;
                if pct != last_pct {
                    last_pct = pct;
                    on_percent(pct);
                }
            }
        },
    )
    .map_err(|_| UpdateError::Download)?;

    // 2. Verificación SHA-256 en memoria antes de tocar el disco.
    let actual_hash = sha256(&zip_bytes).ok_or(UpdateError::Damaged)?;
    if actual_hash != expected_hash {
        return Err(UpdateError::Damaged);
    }

    // 3. Carpeta nueva en %TEMP% (falla si ya existe) y extracción con System32\tar.exe.
    let dir = temp_root.join(format!(
        "{UPDATE_DIR_PREFIX}{}-{}",
        std::process::id(),
        now_ms()
    ));
    fs::create_dir(&dir).map_err(|_| UpdateError::Installer)?;

    match extract_and_verify_exe(&dir, &zip_bytes, expected_ver) {
        Ok(exe) => Ok((dir, exe)),
        Err(e) => {
            let _ = remove_dir_no_reparse(&dir);
            Err(e)
        }
    }
}

fn extract_and_verify_exe(
    dir: &Path,
    zip_bytes: &[u8],
    expected_ver: (u32, u32, u32),
) -> Result<PathBuf, UpdateError> {
    let zip_path = dir.join("AIQuotaBar.zip");
    fs::write(&zip_path, zip_bytes).map_err(|_| UpdateError::Installer)?;

    let tar = setup::system32_dir()
        .map(|d| d.join("tar.exe"))
        .ok_or(UpdateError::Installer)?;
    let status = Command::new(&tar)
        .arg("-xf")
        .arg(&zip_path)
        .arg("-C")
        .arg(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .creation_flags(CREATE_NO_WINDOW)
        .status()
        .map_err(|_| UpdateError::Installer)?;
    if !status.success() {
        return Err(UpdateError::Damaged);
    }

    // 4. Localiza el ejecutable y exige que su versión incrustada coincida en major.minor.patch.
    let cand1 = dir.join("AIQuotaBar").join("AIQuotaBar.exe");
    let cand2 = dir.join("AIQuotaBar.exe");
    let exe = if is_plain_file(&cand1) {
        cand1
    } else if is_plain_file(&cand2) {
        cand2
    } else {
        return Err(UpdateError::Damaged);
    };

    let file_ver = setup::read_file_version(&exe).ok_or(UpdateError::Damaged)?;
    if parse_file_version(&file_ver) != Some(expected_ver) {
        return Err(UpdateError::Damaged);
    }
    Ok(exe)
}

fn parse_sha256_file(bytes: &[u8]) -> Option<[u8; 32]> {
    let text = std::str::from_utf8(bytes).ok()?;
    let token = text.split_whitespace().next()?;
    if token.len() != 64 || !token.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = hex_nibble(token.as_bytes()[2 * i])?;
        let lo = hex_nibble(token.as_bytes()[2 * i + 1])?;
        *slot = (hi << 4) | lo;
    }
    Some(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Calcula SHA-256 en memoria con CNG (`BCryptHash`) verificando el NTSTATUS.
fn sha256(data: &[u8]) -> Option<[u8; 32]> {
    let len = u32::try_from(data.len()).ok()?;
    let input = if data.is_empty() {
        ptr::null()
    } else {
        data.as_ptr()
    };
    let mut out = [0u8; 32];
    let status = unsafe {
        BCryptHash(
            BCRYPT_SHA256_ALG_HANDLE,
            ptr::null(),
            0,
            input,
            len,
            out.as_mut_ptr(),
            out.len() as u32,
        )
    };
    if status >= 0 {
        Some(out)
    } else {
        None
    }
}

fn file_attrs(path: &Path) -> u32 {
    let w = wide_str(path.as_os_str());
    unsafe { GetFileAttributesW(w.as_ptr()) }
}

fn is_plain_file(path: &Path) -> bool {
    let attrs = file_attrs(path);
    attrs != INVALID_FILE_ATTRIBUTES
        && (attrs & FILE_ATTRIBUTE_DIRECTORY) == 0
        && (attrs & FILE_ATTRIBUTE_REPARSE_POINT) == 0
}

fn remove_dir_no_reparse(path: &Path) -> io::Result<()> {
    let attrs = file_attrs(path);
    if attrs == INVALID_FILE_ATTRIBUTES {
        return Ok(());
    }
    if (attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0 {
        return Ok(());
    }
    if (attrs & FILE_ATTRIBUTE_DIRECTORY) == 0 {
        return fs::remove_file(path);
    }
    let mut first_err: Option<io::Error> = None;
    let mut record = |e: io::Error| {
        if first_err.is_none() {
            first_err = Some(e);
        }
    };
    match fs::read_dir(path) {
        Ok(entries) => {
            for entry in entries {
                match entry {
                    Ok(e) => {
                        if let Err(err) = remove_dir_no_reparse(&e.path()) {
                            record(err);
                        }
                    }
                    Err(err) => record(err),
                }
            }
        }
        Err(err) => record(err),
    }
    if let Err(err) = fs::remove_dir(path) {
        record(err);
    }
    match first_err {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

fn is_leftover_name(name: &str) -> bool {
    let Some(rest) = name.strip_prefix(UPDATE_DIR_PREFIX) else {
        return false;
    };
    let Some((pid, ts)) = rest.split_once('-') else {
        return false;
    };
    !pid.is_empty()
        && !ts.is_empty()
        && pid.bytes().all(|b| b.is_ascii_digit())
        && ts.bytes().all(|b| b.is_ascii_digit())
}

/// Borra restos de actualizaciones anteriores en `%TEMP%` (sin seguir enlaces ni puntos de unión).
pub fn clean_leftovers() {
    clean_leftovers_in(&std::env::temp_dir());
}

fn clean_leftovers_in(temp_dir: &Path) {
    let Ok(entries) = fs::read_dir(temp_dir) else {
        return;
    };
    for entry in entries.flatten() {
        let fname = entry.file_name();
        let Some(name) = fname.to_str() else {
            continue;
        };
        if !is_leftover_name(name) {
            continue;
        }
        let path = entry.path();
        let attrs = file_attrs(&path);
        if attrs == INVALID_FILE_ATTRIBUTES
            || (attrs & FILE_ATTRIBUTE_DIRECTORY) == 0
            || (attrs & FILE_ATTRIBUTE_REPARSE_POINT) != 0
        {
            continue;
        }
        let _ = remove_dir_no_reparse(&path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TempDir(PathBuf);
    impl TempDir {
        fn new(tag: &str) -> Self {
            let p = std::env::temp_dir().join(format!(
                "aqb-ver-{}-{}-{}",
                tag,
                std::process::id(),
                now_ms()
            ));
            let _ = fs::remove_dir_all(&p);
            fs::create_dir_all(&p).unwrap();
            Self(p)
        }
    }
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn hex_encode(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{:02x}", b)).collect()
    }

    fn tag_json(tag: &str) -> Result<Vec<u8>, HttpErr> {
        Ok(format!(r#"{{"tag_name":"{tag}"}}"#).into_bytes())
    }

    #[test]
    fn parse_and_is_newer_cases() {
        assert_eq!(parse("v0.2.0"), Some((0, 2, 0)));
        assert_eq!(parse("0.1.1"), Some((0, 1, 1)));
        assert_eq!(parse("0.10.0"), Some((0, 10, 0)));
        for bad in [
            "v0.2",
            "v0.2.0-beta",
            "",
            "abc",
            "vv0.2.0",
            "V0.2.0",
            "0.2.0.1",
            "0.+2.0",
        ] {
            assert_eq!(parse(bad), None, "no debe aceptar {:?}", bad);
            assert!(!is_newer(bad, "0.1.1"));
            assert!(!is_newer(bad, "0.0.0"));
        }

        assert!(is_newer("v0.2.0", "0.1.1"));
        assert!(!is_newer("0.1.1", "0.1.1"));
        assert!(!is_newer("v0.1.1", "0.1.1"));
        assert!(!is_newer("0.1.0", "0.1.1"));
        assert!(!is_newer("v0.0.9", "0.1.1"));
        assert!(is_newer("0.10.0", "0.9.9"));
        assert!(!is_newer("0.2.0", "invalida"));

        assert_eq!(parse_file_version("1.3.0"), Some((1, 3, 0)));
        assert_eq!(parse_file_version("1.3.0.4"), Some((1, 3, 0)));
        assert_eq!(parse_file_version("1.3"), None);
    }

    #[test]
    fn is_due_respects_interval_retry_and_clock_rollback() {
        let now = 1_700_000_000_000i64;
        assert!(is_due(now, 0, 0));
        assert!(!is_due(now, now - EVERY_MS + 1, 0));
        assert!(is_due(now, now - EVERY_MS, 0));
        assert!(is_due(now, now - EVERY_MS - 10_000, 0));
        assert!(is_due(now, now + 60_000, 0));
        assert!(!is_due(now, 0, now + 1));
        assert!(!is_due(now, now + 60_000, now + RETRY_MS));
        assert!(is_due(now, 0, now));
        assert!(is_due(now, now - EVERY_MS, now));
    }

    #[test]
    fn state_machine_manual_results_and_cooldowns() {
        let t0 = 1_700_000_000_000i64;

        // No más nueva -> UpToDate; clic repetido antes de 60 s no vuelve a consultar.
        let mut st = VersionState::new();
        assert_eq!(st.begin_manual(true, t0), ManualPlan::Fetch);
        assert_eq!(st.footer(true), Footer::Checking);
        // Ignorado mientras busca.
        assert_eq!(st.begin_manual(true, t0 + 100), ManualPlan::Ignore);
        let (post, save) = st.finish_query(true, t0 + 500, tag_json("v1.3.0"), true, None);
        assert!(post);
        assert!(save);
        assert_eq!(st.footer(true), Footer::UpToDate);
        // Bajo 60 s reutiliza resultado sin red y sin cambiar el pie visible.
        assert_eq!(
            st.begin_manual(true, t0 + 30_000),
            ManualPlan::Reuse { post: false }
        );
        assert_eq!(st.footer(true), Footer::UpToDate);
        // Al reabrir Ajustes se limpia a Idle, pero bajo 60 s un clic vuelve a mostrar UpToDate sin red.
        st.reset_stale_on_open();
        assert_eq!(st.footer(true), Footer::Idle);
        assert_eq!(
            st.begin_manual(true, t0 + 40_000),
            ManualPlan::Reuse { post: true }
        );
        assert_eq!(st.footer(true), Footer::UpToDate);
        // Pasados 60 s sí vuelve a consultar.
        assert_eq!(st.begin_manual(true, t0 + 60_500), ManualPlan::Fetch);

        // Error de red -> Offline; espera de 5 s.
        let (post, save) = st.finish_query(true, t0 + 61_000, Err(HttpErr::Network), true, None);
        assert!(post);
        assert!(!save);
        assert_eq!(st.footer(true), Footer::Offline);
        assert_eq!(
            st.begin_manual(true, t0 + 65_999),
            ManualPlan::Reuse { post: false }
        );
        assert_eq!(st.begin_manual(true, t0 + 66_000), ManualPlan::Fetch);

        // Error HTTP -> Failed; espera de 60 s.
        let (post, save) = st.finish_query(
            true,
            t0 + 66_500,
            Err(HttpErr::Message("api.github.com respondió 503".into())),
            true,
            None,
        );
        assert!(post);
        assert!(save);
        assert_eq!(st.footer(true), Footer::Failed);
        assert_eq!(
            st.begin_manual(true, t0 + 126_499),
            ManualPlan::Reuse { post: false }
        );
        assert_eq!(st.begin_manual(true, t0 + 126_500), ManualPlan::Fetch);

        // Etiqueta inválida -> Failed.
        let (post, _) = st.finish_query(true, t0 + 127_000, tag_json("v9.0.0-rc1"), true, None);
        assert!(post);
        assert_eq!(st.footer(true), Footer::Failed);

        // Versión nueva -> Available sin la 'v'.
        assert_eq!(st.begin_manual(true, t0 + 200_000), ManualPlan::Fetch);
        let (post, _) = st.finish_query(true, t0 + 200_500, tag_json("v9.1.0"), true, None);
        assert!(post);
        assert_eq!(st.footer(true), Footer::Available("9.1.0".into()));
    }

    #[test]
    fn state_machine_click_during_auto_failed_keeps_known_and_disabled_manual() {
        let t0 = 1_700_000_000_000i64;

        // Clic durante consulta automática en vuelo: pasa a Checking y no abre una segunda consulta.
        let mut st = VersionState::new();
        assert_eq!(
            st.begin_auto(true, t0, EVERY_MS, None),
            AutoPlan::Fetch { prev_avail: None }
        );
        assert_eq!(st.footer(true), Footer::Idle); // automática es silenciosa
        assert_eq!(st.begin_manual(true, t0 + 100), ManualPlan::WaitExisting);
        assert_eq!(st.footer(true), Footer::Checking);
        // Al terminar la automática, aplica resultado visible y pide publicar mensaje.
        let (post, _) = st.finish_query(true, t0 + 200, tag_json("v1.3.0"), false, None);
        assert!(post);
        assert_eq!(st.footer(true), Footer::UpToDate);

        // Consulta fallida conserva una versión nueva ya conocida y visible.
        assert_eq!(st.begin_manual(true, t0 + 100_000), ManualPlan::Fetch);
        let _ = st.finish_query(true, t0 + 100_100, tag_json("v9.2.0"), true, None);
        assert_eq!(st.footer(true), Footer::Available("9.2.0".into()));
        assert_eq!(st.begin_manual(true, t0 + 200_000), ManualPlan::Fetch);
        let _ = st.finish_query(
            true,
            t0 + 200_100,
            Err(HttpErr::Network),
            true,
            Some("9.2.0".into()),
        );
        assert_eq!(st.footer(true), Footer::Available("9.2.0".into()));
        assert_eq!(st.begin_manual(true, t0 + 210_000), ManualPlan::Fetch);
        let _ = st.finish_query(
            true,
            t0 + 210_100,
            Err(HttpErr::Message("500".into())),
            true,
            Some("9.2.0".into()),
        );
        assert_eq!(st.footer(true), Footer::Available("9.2.0".into()));

        // Con ENABLED apagado: búsqueda manual funciona, muestra en Ajustes y marca notificada,
        // pero available()/pending_notice() siguen en None (sin menú ni globo).
        let mut st2 = VersionState::new();
        assert_eq!(st2.begin_manual(false, t0), ManualPlan::Fetch);
        let (post, _) = st2.finish_query(false, t0 + 100, tag_json("v9.3.0"), true, None);
        assert!(post);
        assert_eq!(st2.footer(false), Footer::Available("9.3.0".into()));
        assert_eq!(st2.available(false), None);
        assert_eq!(st2.pending_notice(false), None);
        // Aunque después se active ENABLED, 9.3.0 ya fue marcada como notificada.
        assert_eq!(st2.available(true), Some("9.3.0".into()));
        assert_eq!(st2.pending_notice(true), None);

        // Caché vieja con versión nueva pero ENABLED apagado y sin manual_found no se muestra ni bloquea Offline.
        let mut st3 = VersionState::new();
        st3.apply_cache(VersionCache {
            at: t0,
            latest: "v9.4.0".into(),
            notified: String::new(),
        });
        assert_eq!(st3.footer(false), Footer::Idle);
        assert_eq!(st3.begin_manual(false, t0 + 1000), ManualPlan::Fetch);
        let _ = st3.finish_query(false, t0 + 1100, Err(HttpErr::Network), true, None);
        assert_eq!(st3.footer(false), Footer::Offline);
    }

    #[test]
    fn notifications_once_per_version_next_version_and_old_cache() {
        let t0 = 1_700_000_000_000i64;
        let dir = TempDir::new("cache");
        let file = dir.0.join("version-check.json");

        // Archivo viejo sin el campo `notified` debe cargar bien.
        fs::write(&file, r#"{"at":1700000000000,"latest":"v9.4.0"}"#).unwrap();
        let loaded = read_cache(&file).expect("caché vieja debe cargar");
        assert_eq!(loaded.at, t0);
        assert_eq!(loaded.latest, "v9.4.0");
        assert_eq!(loaded.notified, "");

        let mut st = VersionState::new();
        st.apply_cache(loaded);
        st.loaded = true;
        assert_eq!(st.available(true), Some("9.4.0".into()));
        assert_eq!(st.pending_notice(true), Some("9.4.0".into()));

        // Tras avisar una vez, no vuelve a avisar por la misma versión.
        st.mark_notified();
        assert_eq!(st.pending_notice(true), None);
        assert_eq!(
            st.begin_auto(true, t0 + EVERY_MS, EVERY_MS, Some("9.4.0".into())),
            AutoPlan::Fetch {
                prev_avail: Some("9.4.0".into())
            }
        );
        let (post_same, _) = st.finish_query(
            true,
            t0 + EVERY_MS + 100,
            tag_json("v9.4.0"),
            false,
            Some("9.4.0".into()),
        );
        assert!(!post_same);
        assert_eq!(st.pending_notice(true), None);

        // Cuando sale 9.5.0 (cambio de versión disponible, no solo bool), avisa de nuevo.
        assert_eq!(
            st.begin_auto(true, t0 + 2 * EVERY_MS + 100, EVERY_MS, Some("9.4.0".into())),
            AutoPlan::Fetch {
                prev_avail: Some("9.4.0".into())
            }
        );
        let (post_next, _) = st.finish_query(
            true,
            t0 + 2 * EVERY_MS + 200,
            tag_json("v9.5.0"),
            false,
            Some("9.4.0".into()),
        );
        assert!(post_next);
        assert_eq!(st.available(true), Some("9.5.0".into()));
        assert_eq!(st.pending_notice(true), Some("9.5.0".into()));

        // Doble clic en Actualizar inicia una sola descarga y los fallos devuelven a Available.
        assert_eq!(
            st.begin_update(true),
            Some(("v9.5.0".into(), "9.5.0".into()))
        );
        assert_eq!(st.footer(true), Footer::Downloading("9.5.0".into(), 0));
        assert_eq!(st.begin_update(true), None);
        assert_eq!(st.begin_manual(true, t0 + 3 * EVERY_MS), ManualPlan::Ignore);
        st.finish_update(true, Some(UpdateError::Download));
        assert_eq!(st.footer(true), Footer::Available("9.5.0".into()));
        assert_eq!(st.failure.take(), Some(UpdateError::Download));
        assert_eq!(st.failure.take(), None);

        // Descargar gana a una consulta automática en vuelo y finish_query no pisa Downloading.
        assert_eq!(
            st.begin_auto(true, t0 + 4 * EVERY_MS, EVERY_MS, Some("9.5.0".into())),
            AutoPlan::Fetch {
                prev_avail: Some("9.5.0".into())
            }
        );
        assert!(st.busy);
        assert_eq!(
            st.begin_update(true),
            Some(("v9.5.0".into(), "9.5.0".into()))
        );
        assert_eq!(st.footer(true), Footer::Downloading("9.5.0".into(), 0));
        let _ = st.finish_query(
            true,
            t0 + 4 * EVERY_MS + 100,
            tag_json("v9.6.0"),
            false,
            Some("9.5.0".into()),
        );
        assert!(!st.busy);
        assert_eq!(st.footer(true), Footer::Downloading("9.5.0".into(), 0));
        // Durante Installing también rechaza begin_update y finish_query no cambia el estado.
        st.status = Footer::Installing("9.5.0".into());
        assert_eq!(st.begin_update(true), None);
        st.finish_update(true, None);
        assert_eq!(st.footer(true), Footer::Available("9.6.0".into()));
        // Durante Checking sigue rechazando begin_update.
        assert_eq!(st.begin_manual(true, t0 + 5 * EVERY_MS), ManualPlan::Fetch);
        assert_eq!(st.footer(true), Footer::Checking);
        assert_eq!(st.begin_update(true), None);
    }

    #[test]
    fn sha256_matches_known_vectors() {
        assert_eq!(
            hex_encode(&sha256(b"").unwrap()),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex_encode(&sha256(b"abc").unwrap()),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn update_pipeline_verifies_hash_zip_and_version_without_running() {
        let root = TempDir::new("pipe");
        let work_temp = root.0.join("temp");
        fs::create_dir_all(&work_temp).unwrap();

        // Crea un zip válido con el ejecutable actual (versión incrustada == CARGO_PKG_VERSION).
        let stage = root.0.join("stage");
        fs::create_dir_all(stage.join("AIQuotaBar")).unwrap();
        let cur_exe = std::env::current_exe().unwrap();
        fs::copy(&cur_exe, stage.join("AIQuotaBar").join("AIQuotaBar.exe")).unwrap();
        let zip_src = root.0.join("good.zip");
        let tar = setup::system32_dir().unwrap().join("tar.exe");
        let st = Command::new(&tar)
            .args(["-a", "-cf"])
            .arg(&zip_src)
            .arg("-C")
            .arg(&stage)
            .arg("AIQuotaBar")
            .creation_flags(CREATE_NO_WINDOW)
            .status()
            .unwrap();
        assert!(st.success(), "tar.exe debe crear el zip de prueba");
        let good_zip = fs::read(&zip_src).unwrap();
        let good_hash = hex_encode(&sha256(&good_zip).unwrap());
        let good_sha_file = format!("{}  AIQuotaBar.zip\n", good_hash.to_uppercase()).into_bytes();

        let dir_is_empty = |p: &Path| fs::read_dir(p).unwrap().next().is_none();

        // 1. Hash correcto y versión coincidente -> pasa y entrega la ruta del exe.
        let mut percents = Vec::new();
        let mut fetch_ok = |name: &str, _max: usize, prog: &mut dyn FnMut(usize, Option<usize>)| {
            if name == "AIQuotaBar.zip.sha256" {
                Ok(good_sha_file.clone())
            } else {
                let half = good_zip.len() / 2;
                prog(half, Some(good_zip.len()));
                prog(good_zip.len(), Some(good_zip.len()));
                Ok(good_zip.clone())
            }
        };
        let tag_cur = format!("v{CURRENT}");
        let (dir, exe) = prepare_update(&tag_cur, &work_temp, &mut fetch_ok, &mut |p| {
            percents.push(p)
        })
        .expect("actualización válida debe pasar");
        assert!(exe.is_file());
        assert!(percents.contains(&100));
        remove_dir_no_reparse(&dir).unwrap();
        assert!(dir_is_empty(&work_temp));

        // 2. Hash distinto -> Damaged y no crea nada en disco.
        let bad_sha = format!("{}  AIQuotaBar.zip\n", "0".repeat(64)).into_bytes();
        let mut fetch_bad_hash = |name: &str, _max: usize, _prog: &mut dyn FnMut(usize, Option<usize>)| {
            if name == "AIQuotaBar.zip.sha256" {
                Ok(bad_sha.clone())
            } else {
                Ok(good_zip.clone())
            }
        };
        assert_eq!(
            prepare_update(&tag_cur, &work_temp, &mut fetch_bad_hash, &mut |_| {}),
            Err(UpdateError::Damaged)
        );
        assert!(dir_is_empty(&work_temp));

        // 3. Archivo .sha256 mal formado -> Damaged y nada en disco.
        for bad in [&b"corto"[..], &b"zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz"[..], &b""[..]] {
            let mut fetch_mal = |name: &str, _max: usize, _prog: &mut dyn FnMut(usize, Option<usize>)| {
                if name == "AIQuotaBar.zip.sha256" {
                    Ok(bad.to_vec())
                } else {
                    Ok(good_zip.clone())
                }
            };
            assert_eq!(
                prepare_update(&tag_cur, &work_temp, &mut fetch_mal, &mut |_| {}),
                Err(UpdateError::Damaged)
            );
            assert!(dir_is_empty(&work_temp));
        }

        // 4. Zip truncado (incluso con su propio hash correcto) -> Damaged y limpia carpeta.
        let trunc_zip = good_zip[..good_zip.len() / 3].to_vec();
        let trunc_sha = format!("{}  AIQuotaBar.zip\n", hex_encode(&sha256(&trunc_zip).unwrap())).into_bytes();
        let mut fetch_trunc = |name: &str, _max: usize, _prog: &mut dyn FnMut(usize, Option<usize>)| {
            if name == "AIQuotaBar.zip.sha256" {
                Ok(trunc_sha.clone())
            } else {
                Ok(trunc_zip.clone())
            }
        };
        assert_eq!(
            prepare_update(&tag_cur, &work_temp, &mut fetch_trunc, &mut |_| {}),
            Err(UpdateError::Damaged)
        );
        assert!(dir_is_empty(&work_temp));

        // 5. Versión anunciada distinta a la incrustada en el exe -> Damaged y limpia carpeta.
        let mut fetch_mismatch = |name: &str, _max: usize, _prog: &mut dyn FnMut(usize, Option<usize>)| {
            if name == "AIQuotaBar.zip.sha256" {
                Ok(good_sha_file.clone())
            } else {
                Ok(good_zip.clone())
            }
        };
        assert_eq!(
            prepare_update("v9.9.9", &work_temp, &mut fetch_mismatch, &mut |_| {}),
            Err(UpdateError::Damaged)
        );
        assert!(dir_is_empty(&work_temp));
    }

    #[test]
    fn clean_leftovers_name_filter_and_cleanup() {
        assert!(is_leftover_name("AIQuotaBar-actualizar-123-456789"));
        assert!(is_leftover_name("AIQuotaBar-actualizar-0-0"));
        for bad in [
            "AIQuotaBar-actualizar-",
            "AIQuotaBar-actualizar-123",
            "AIQuotaBar-actualizar-123-",
            "AIQuotaBar-actualizar--456",
            "AIQuotaBar-actualizar-12a-456",
            "AIQuotaBar-actualizar-123-456-7",
            "AIQuotaBar-actualizar-123-456.zip",
            "AIQuotaBar-desinstalar-123",
            "aiquotabar-actualizar-123-456",
            "otro",
        ] {
            assert!(!is_leftover_name(bad), "no debe aceptar {:?}", bad);
        }

        let root = TempDir::new("clean");
        let good_dir = root.0.join("AIQuotaBar-actualizar-42-1700000000000");
        let keep_dir = root.0.join("AIQuotaBar-actualizar-42-extra");
        let keep_file = root.0.join("AIQuotaBar-actualizar-99-1700000000001");
        fs::create_dir_all(good_dir.join("sub")).unwrap();
        fs::write(good_dir.join("sub").join("a.bin"), b"x").unwrap();
        fs::create_dir_all(&keep_dir).unwrap();
        fs::write(&keep_file, b"archivo").unwrap();

        clean_leftovers_in(&root.0);
        assert!(!good_dir.exists());
        assert!(keep_dir.exists());
        assert!(keep_file.exists());

        // Un archivo bloqueado no impide borrar el resto del árbol y devuelve error al final.
        use std::os::windows::fs::OpenOptionsExt;
        let partial = root.0.join("parcial");
        fs::create_dir_all(partial.join("sub")).unwrap();
        let locked_path = partial.join("a_bloqueado.bin");
        let other_path = partial.join("z_libre.bin");
        let nested_path = partial.join("sub").join("otro.bin");
        fs::write(&locked_path, b"1").unwrap();
        fs::write(&other_path, b"2").unwrap();
        fs::write(&nested_path, b"3").unwrap();
        let _lock = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .share_mode(0)
            .open(&locked_path)
            .unwrap();
        assert!(remove_dir_no_reparse(&partial).is_err());
        assert!(locked_path.exists());
        assert!(!other_path.exists());
        assert!(!nested_path.exists());
        assert!(!partial.join("sub").exists());
    }

    #[test]
    #[ignore]
    fn download_real_v1_3_0_and_verify_hash() {
        let now = now_ms();
        let sha_bytes = fetch_release_asset(
            "v1.3.0",
            "AIQuotaBar.zip.sha256",
            MAX_SHA256_BYTES,
            now,
            &mut |_, _| {},
        )
        .ok()
        .expect("descargar .sha256 de v1.3.0");
        let expected = parse_sha256_file(&sha_bytes).expect(".sha256 válido");
        let zip_bytes = fetch_release_asset(
            "v1.3.0",
            "AIQuotaBar.zip",
            MAX_ZIP_BYTES,
            now,
            &mut |_, _| {},
        )
        .ok()
        .expect("descargar .zip de v1.3.0");
        let actual = sha256(&zip_bytes).expect("calcular SHA-256");
        assert_eq!(actual, expected);
    }
}
