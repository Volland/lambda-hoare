//! One test per assumed contract: 200 seeded calls of the real function, written as events. The
//! contracts are checked on them by `scripts/run-std-conformance.py`; `rust/tests/StdLib/Events.lean`
//! checks a kept event against a wrong draft.
// @tg: implements:: [[openspec:rs-std-contracts#Conformance against real std]]

use std_conformance::{Event, Int, Rng, ToV, V, call, record};

/// A `Vec<u32>` of length 0 to 4.
fn draw_vec(rng: &mut Rng) -> Vec<u32> {
    (0..rng.below(5)).map(|_| u32::draw(rng)).collect()
}

fn draw_opt(rng: &mut Rng) -> Option<u32> {
    (rng.below(2) == 1).then(|| u32::draw(rng))
}

fn draw_res(rng: &mut Rng) -> Result<u32, u8> {
    if rng.below(2) == 1 {
        Ok(u32::draw(rng))
    } else {
        Err(u8::draw(rng))
    }
}

fn pure(args: Vec<V>, ret: Option<V>) -> Event {
    Event {
        args,
        ret,
        outs: Vec::new(),
    }
}

#[test]
fn vec_new() {
    record("vec_new", "Vec.new", |_| {
        pure(vec![], call(Vec::<u32>::new))
    });
}

#[test]
fn vec_with_capacity() {
    record("vec_with_capacity", "Vec.with_capacity .u32", |rng| {
        // above `isize::MAX` bytes the call panics before it allocates; what lies between is not
        // called, since the allocator would refuse it and abort
        let n = if rng.below(4) == 0 {
            rng.pick(&[1 << 61, usize::MAX / 4, usize::MAX - 1, usize::MAX])
        } else {
            rng.below(64)
        };
        pure(vec![n.v()], call(|| Vec::<u32>::with_capacity(n)))
    });
}

#[test]
fn vec_push() {
    record("vec_push", "Vec.push .u32", |rng| {
        let (mut v, x) = (draw_vec(rng), u32::draw(rng));
        let args = vec![V::Mut(Box::new(v.v())), x.v()];
        let ret = call(|| v.push(x));
        Event {
            args,
            ret,
            outs: vec![v.v()],
        }
    });
}

// @tg: verifies:: [[openspec:rs-std-contracts#Conformance against real std#Vec::pop events pass]]
#[test]
fn vec_pop() {
    record("vec_pop", "Vec.pop", |rng| {
        let mut v = draw_vec(rng);
        let args = vec![V::Mut(Box::new(v.v()))];
        let ret = call(|| v.pop());
        Event {
            args,
            ret,
            outs: vec![v.v()],
        }
    });
}

#[test]
fn option_unwrap() {
    record("option_unwrap", "Option.unwrap", |rng| {
        let o = draw_opt(rng);
        pure(vec![o.v()], call(|| o.unwrap()))
    });
}

#[test]
fn option_unwrap_or() {
    record("option_unwrap_or", "Option.unwrap_or", |rng| {
        let (o, d) = (draw_opt(rng), u32::draw(rng));
        pure(vec![o.v(), d.v()], call(|| o.unwrap_or(d)))
    });
}

#[test]
fn option_ok_or() {
    record("option_ok_or", "Option.ok_or", |rng| {
        let (o, e) = (draw_opt(rng), u8::draw(rng));
        pure(vec![o.v(), e.v()], call(|| o.ok_or(e)))
    });
}

#[test]
fn result_unwrap() {
    record("result_unwrap", "Result.unwrap", |rng| {
        let r = draw_res(rng);
        pure(vec![r.v()], call(|| r.unwrap()))
    });
}

#[test]
fn result_unwrap_or() {
    record("result_unwrap_or", "Result.unwrap_or", |rng| {
        let (r, d) = (draw_res(rng), u32::draw(rng));
        pure(vec![r.v(), d.v()], call(|| r.unwrap_or(d)))
    });
}

// A `&self` argument is recorded as the value behind it, which is what the contract sees.
// @tg: verifies:: [[openspec:rs-std-contracts#Contracts on shared references#Events of Vec::len pass]]
#[test]
fn vec_len() {
    record("vec_len", "Vec.len", |rng| {
        let x = draw_vec(rng);
        pure(vec![x.v()], call(|| x.len()))
    });
}

#[test]
fn vec_is_empty() {
    record("vec_is_empty", "Vec.is_empty", |rng| {
        let x = draw_vec(rng);
        pure(vec![x.v()], call(|| x.is_empty()))
    });
}

#[test]
fn option_is_some() {
    record("option_is_some", "Option.is_some", |rng| {
        let x = draw_opt(rng);
        pure(vec![x.v()], call(|| x.is_some()))
    });
}

#[test]
fn option_is_none() {
    record("option_is_none", "Option.is_none", |rng| {
        let x = draw_opt(rng);
        pure(vec![x.v()], call(|| x.is_none()))
    });
}

#[test]
fn result_is_ok() {
    record("result_is_ok", "Result.is_ok", |rng| {
        let x = draw_res(rng);
        pure(vec![x.v()], call(|| x.is_ok()))
    });
}

#[test]
fn result_is_err() {
    record("result_is_err", "Result.is_err", |rng| {
        let x = draw_res(rng);
        pure(vec![x.v()], call(|| x.is_err()))
    });
}

#[test]
fn u32_from_u8() {
    record("u32_from_u8", "u32_from_u8", |rng| {
        let x = u8::draw(rng);
        pure(vec![x.v()], call(|| u32::from(x)))
    });
}

#[test]
fn u32_from_u16() {
    record("u32_from_u16", "u32_from_u16", |rng| {
        let x = u16::draw(rng);
        pure(vec![x.v()], call(|| u32::from(x)))
    });
}

/// A function of two integers, at every type in the list.
macro_rules! binary {
    ($name:ident, $lean:literal, $f:expr; $($t:ident)*) => {
        #[test]
        fn $name() {
            $(
                let file = format!("{}_{}", stringify!($name), $t::NAME);
                record(&file, &format!(concat!($lean, " .{}"), $t::NAME), |rng| {
                    let (x, y) = ($t::draw(rng), $t::draw(rng));
                    let f: fn($t, $t) -> _ = $f;
                    pure(vec![x.v(), y.v()], call(|| f(x, y)))
                });
            )*
        }
    };
}

macro_rules! each_binary {
    ($($t:ident)*) => {
        binary!(checked_add, "checked_add", |x, y| x.checked_add(y); $($t)*);
        binary!(checked_sub, "checked_sub", |x, y| x.checked_sub(y); $($t)*);
        binary!(checked_mul, "checked_mul", |x, y| x.checked_mul(y); $($t)*);
        binary!(saturating_add, "saturating_add", |x, y| x.saturating_add(y); $($t)*);
        binary!(saturating_sub, "saturating_sub", |x, y| x.saturating_sub(y); $($t)*);
        binary!(min, "Cmp.min", std::cmp::min; $($t)*);
        binary!(max, "Cmp.max", std::cmp::max; $($t)*);
    };
}
each_binary!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize);

macro_rules! abs {
    ($($t:ident)*) => {
        #[test]
        fn abs() {
            $(
                record(&format!("abs_{}", $t::NAME), &format!("abs .{}", $t::NAME), |rng| {
                    let x = $t::draw(rng);
                    pure(vec![x.v()], call(|| x.abs()))
                });
            )*
        }
    };
}
abs!(i8 i16 i32 i64 i128 isize);
