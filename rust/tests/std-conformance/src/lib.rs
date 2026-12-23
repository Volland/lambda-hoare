//! Events of real `std` calls: seeded inputs, the call, and what it returned or that it panicked,
//! as JSON that `#lh_rs_check_events` (rust/LambdaHoareRust/Std/Report.lean) checks against the
//! assumed contract. When an event fails, the real `std` wins and the contract is fixed.
#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;

/// A seeded generator (SplitMix64), so that every run and Miri see the same inputs.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn bits(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.bits() % (n as u64)).unwrap_or(0)
    }

    pub fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

/// A value of an event, in the shape of the semantics' values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum V {
    /// A Boolean.
    Bool(bool),
    /// An integer, with its type's name.
    Int(&'static str, String),
    /// A variant by declaration order, with its fields.
    Adt(u32, Vec<V>),
    /// The elements of a `Vec`.
    Vec(Vec<V>),
    /// An argument passed as `&mut`.
    Mut(Box<V>),
}

impl V {
    pub fn unit() -> V {
        V::Adt(0, Vec::new())
    }

    fn json(&self, out: &mut String) {
        // writing to a `String` does not fail
        let _ = match self {
            V::Bool(b) => write!(out, "{b}"),
            V::Int(t, n) => write!(out, "{{\"{t}\":\"{n}\"}}"),
            V::Adt(n, fs) => {
                let _ = write!(out, "{{\"adt\":[{n},");
                list(fs, out);
                write!(out, "]}}")
            }
            V::Vec(es) => {
                out.push_str("{\"vec\":");
                list(es, out);
                write!(out, "}}")
            }
            V::Mut(v) => {
                out.push_str("{\"mut\":");
                v.json(out);
                write!(out, "}}")
            }
        };
    }
}

fn list(vs: &[V], out: &mut String) {
    out.push('[');
    for (i, v) in vs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        v.json(out);
    }
    out.push(']');
}

/// How a Rust value is written in an event.
pub trait ToV {
    fn v(&self) -> V;
}

/// A primitive integer: its inputs are the values near zero and the type's limits, then random ones.
pub trait Int: ToV + Copy {
    const NAME: &'static str;
    fn draw(rng: &mut Rng) -> Self;
}

macro_rules! ints {
    ($($t:ident)*) => {$(
        impl ToV for $t {
            fn v(&self) -> V {
                V::Int(stringify!($t), self.to_string())
            }
        }
        impl Int for $t {
            const NAME: &'static str = stringify!($t);
            fn draw(rng: &mut Rng) -> $t {
                const EDGE: [$t; 9] = [0, 1, 2, 3, $t::MAX, $t::MAX - 1, $t::MIN, $t::MIN + 1, $t::MAX / 2];
                if rng.below(3) < 2 {
                    rng.pick(&EDGE)
                } else {
                    // truncation is the point: every bit pattern of the type
                    let wide = (u128::from(rng.bits()) << 64) | u128::from(rng.bits());
                    wide as $t
                }
            }
        }
    )*};
}
ints!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

impl ToV for bool {
    fn v(&self) -> V {
        V::Bool(*self)
    }
}

impl ToV for () {
    fn v(&self) -> V {
        V::unit()
    }
}

impl<T: ToV> ToV for Option<T> {
    fn v(&self) -> V {
        match self {
            None => V::Adt(0, Vec::new()),
            Some(x) => V::Adt(1, vec![x.v()]),
        }
    }
}

impl<T: ToV, E: ToV> ToV for Result<T, E> {
    fn v(&self) -> V {
        match self {
            Ok(x) => V::Adt(0, vec![x.v()]),
            Err(e) => V::Adt(1, vec![e.v()]),
        }
    }
}

impl<T: ToV> ToV for Vec<T> {
    fn v(&self) -> V {
        V::Vec(self.iter().map(ToV::v).collect())
    }
}

/// A recorded call: arguments, answer (`None` for a panic), values behind `&mut` afterwards.
pub struct Event {
    pub args: Vec<V>,
    pub ret: Option<V>,
    pub outs: Vec<V>,
}

/// Calls `f`; `None` when it panics.
pub fn call<R: ToV>(f: impl FnOnce() -> R) -> Option<V> {
    catch_unwind(AssertUnwindSafe(f)).ok().map(|r| r.v())
}

/// The seed of this run (`LH_SEED`, default 0) and the number of inputs per contract.
pub fn seed() -> u64 {
    let s = std::env::var("LH_SEED").ok();
    s.and_then(|s| s.parse().ok()).unwrap_or(0)
}
pub const INPUTS: usize = 200;

/// Records `INPUTS` calls of the contract `lean` (a Lean term in `LambdaHoare.Rust.Std`) and writes
/// them to `<LH_EVENTS_DIR>/<file>.json`; the default directory is `events`.
pub fn record(file: &str, lean: &str, mut one: impl FnMut(&mut Rng) -> Event) {
    // each contract has its own inputs
    let name = file
        .bytes()
        .fold(0, |h: u64, b| h.wrapping_mul(31).wrapping_add(b.into()));
    let mut rng = Rng::new(seed() ^ name);
    let mut out = format!("{{\"contract\":\"{lean}\",\"events\":[\n");
    std::panic::set_hook(Box::new(|_| {}));
    for i in 0..INPUTS {
        let e = one(&mut rng);
        out.push_str(if i == 0 { "" } else { ",\n" });
        out.push_str("{\"args\":");
        list(&e.args, &mut out);
        out.push_str(",\"outs\":");
        list(&e.outs, &mut out);
        out.push_str(",\"ret\":");
        match &e.ret {
            Some(v) => v.json(&mut out),
            None => out.push_str("\"panic\""),
        }
        out.push('}');
    }
    out.push_str("\n]}\n");
    let dir =
        std::env::var_os("LH_EVENTS_DIR").map_or_else(|| PathBuf::from("events"), PathBuf::from);
    std::fs::create_dir_all(&dir).expect("events directory");
    std::fs::write(dir.join(format!("{file}.json")), out).expect("events file");
}
