// @tg: implements:: [[openspec:lh-workspace#Charon extraction of safe functions]]
//! Spike S5: `sum` (a loop over a slice), `area` (a `match` on an enum), `bump` (an update
//! through `&mut`), each also annotated with a contract in three ways, to see which reach the
//! LLBC item metadata.
#![forbid(unsafe_code)]
// Route 1: a registered tool attribute, only when Charon builds (`--cfg lh_verify`).
#![cfg_attr(lh_verify, feature(register_tool))]
#![cfg_attr(lh_verify, register_tool(lh))]

pub fn sum(xs: &[u32]) -> u32 {
    let mut s = 0;
    for x in xs {
        s += *x;
    }
    s
}

pub enum Shape {
    Square(u32),
    Rect(u32, u32),
}

pub fn area(s: &Shape) -> u32 {
    match s {
        Shape::Square(a) => a * a,
        Shape::Rect(w, h) => w * h,
    }
}

pub fn bump(x: &mut i32) {
    *x += 1;
}

/// Route 1: `lh::` tool attributes, registered under `cfg(lh_verify)`.
pub mod route_tool {
    #[cfg_attr(lh_verify, lh::requires(*x < i32::MAX))]
    #[cfg_attr(lh_verify, lh::ensures(*x == old(*x) + 1))]
    pub fn bump(x: &mut i32) {
        *x += 1;
    }
}

/// Route 2: the `lh-spec` proc-macro attributes, which expand to the item unchanged.
pub mod route_macro {
    #[lh_spec::requires(*x < i32::MAX)]
    #[lh_spec::ensures(*x == old(*x) + 1)]
    pub fn bump(x: &mut i32) {
        *x += 1;
    }
}

/// Route 3: contract text in doc attributes.
pub mod route_doc {
    #[doc = "lh::requires(*x < i32::MAX)"]
    #[doc = "lh::ensures(*x == old(*x) + 1)"]
    pub fn bump(x: &mut i32) {
        *x += 1;
    }
}
