//! Safe functions that call `std`: each call is opaque to the translator and needs a contract.

/// Appends `2`.
pub fn push2(v: &mut Vec<u32>) {
    v.push(2);
}

/// The value inside; the caller promises there is one.
pub fn unwrap_it(o: Option<u32>) -> u32 {
    o.unwrap()
}

/// Checked addition with a default.
pub fn add_or(a: u32, b: u32, d: u32) -> u32 {
    a.checked_add(b).unwrap_or(d)
}

/// `Option::expect` has no contract: `lh_rs_wp` must say so.
pub fn expect_it(o: Option<u32>, m: &str) -> u32 {
    o.expect(m)
}

/// One call of every other function the library has a contract for, so that a test can check each
/// clause of the path mapping.
pub fn all(v: &mut Vec<u32>, r: Result<u32, u8>, q: Result<u32, u8>, x: i32, y: i32) -> bool {
    let mut w: Vec<u32> = Vec::new();
    let mut z: Vec<u32> = Vec::with_capacity(4);
    let p = v.pop();
    w.push(r.unwrap());
    z.push(q.unwrap_or(1));
    let e: Result<u32, u8> = p.ok_or(3);
    let s = x.saturating_add(y);
    let t = x.saturating_sub(y);
    let m = std::cmp::min(s, t);
    let n = std::cmp::max(s, t);
    let c = x.checked_sub(y).unwrap_or(m);
    let d = x.checked_mul(y).unwrap_or(n);
    let f = u32::from(7u8);
    let g = u32::from(7u16);
    e.unwrap_or(f) == g && c == d.abs()
}
