//! Charon's JSON as ELPI `j.*` terms, with no knowledge of Charon's types
//! (decisions#Charon JSON becomes ELPI terms by one generic mapping).
//!
//! | JSON | ELPI |
//! |---|---|
//! | object | `j.obj [j.pr "k" V, …]`, keys in file order |
//! | array | `j.arr […]` |
//! | string | `j.str "s"` |
//! | integer ≥ 0 / < 0 | `j.num N` / `j.neg N` (exact: `arbitrary_precision`) |
//! | other number | `j.flt "text"` |
//! | `true` / `false` / `null` | `j.true` / `j.false` / `j.null` |

use serde_json::Value;

/// The ELPI term of a JSON value.
// @tg: implements:: [[openspec:rs-translator#Lossless JSON terms]]
pub fn term(v: &Value) -> String {
    let mut out = String::new();
    write(v, &mut out);
    out
}

fn write(v: &Value, out: &mut String) {
    match v {
        Value::Null => out.push_str("j.null"),
        Value::Bool(true) => out.push_str("j.true"),
        Value::Bool(false) => out.push_str("j.false"),
        Value::Number(n) => {
            // With `arbitrary_precision`, the text is the number as written in the file.
            let text = n.to_string();
            let digits = text.strip_prefix('-').unwrap_or(&text);
            if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                let ctor = if text.starts_with('-') {
                    "j.neg"
                } else {
                    "j.num"
                };
                out.push('(');
                out.push_str(ctor);
                out.push(' ');
                out.push_str(digits);
                out.push(')');
            } else {
                out.push_str("(j.flt ");
                string(&text, out);
                out.push(')');
            }
        }
        Value::String(s) => {
            out.push_str("(j.str ");
            string(s, out);
            out.push(')');
        }
        Value::Array(xs) => {
            out.push_str("(j.arr [");
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write(x, out);
            }
            out.push_str("])");
        }
        Value::Object(m) => {
            out.push_str("(j.obj [");
            for (i, (k, x)) in m.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str("j.pr ");
                string(k, out);
                out.push(' ');
                write(x, out);
            }
            out.push_str("])");
        }
    }
}

/// An ELPI string literal: `\`, `"`, newline and tab escaped, everything else as is.
fn string(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::term;

    #[test]
    fn keys_keep_file_order_and_big_integers_survive() {
        let v: serde_json::Value = serde_json::from_str(
            r#"{"z": 340282366920938463463374607431768211455, "a": [-1, "q\"\n"]}"#,
        )
        .expect("json");
        assert_eq!(
            term(&v),
            r#"(j.obj [j.pr "z" (j.num 340282366920938463463374607431768211455), j.pr "a" (j.arr [(j.neg 1), (j.str "q\"\n")])])"#
        );
    }
}
