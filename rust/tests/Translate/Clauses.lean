import LambdaHoareRust

/-! Golden tests of R2's translator clauses (`rust/elpi/lh_rs_translate.elpi`) on Charon JSON
fragments written as `j.*` terms. -/

open LambdaHoare.Rust.Translate

-- @tg: verifies:: [[openspec:rs-translator#One clause per Charon constructor#Assign with a move is translated]]
/-- info: "(s_assign (pl_local (s (s z))) (rv_use (op_move (pl_local (s z)))))" -/
#guard_msgs in
#eval golden "lh.rs.tr.kind (j.obj [j.pr \"Assign\" (j.arr [j.obj [j.pr \"kind\" (j.obj [j.pr \"Local\" (j.num 2)]), j.pr \"ty\" j.null], j.obj [j.pr \"Use\" (j.arr [j.obj [j.pr \"Move\" (j.obj [j.pr \"kind\" (j.obj [j.pr \"Local\" (j.num 1)]), j.pr \"ty\" j.null])], j.str \"No\"])]])]) R"

-- `Copy` carries its place and a trait reference; only the place matters.
/-- info: "(op_copy (pl_deref (pl_local (s z))))" -/
#guard_msgs in
#eval golden "lh.rs.tr.operand (j.obj [j.pr \"Copy\" (j.arr [j.obj [j.pr \"kind\" (j.obj [j.pr \"Projection\" (j.arr [j.obj [j.pr \"kind\" (j.obj [j.pr \"Local\" (j.num 1)])], j.str \"Deref\"])])], j.null])]) R"

-- A `u128` constant above 2^64 keeps every bit (`Lossless JSON terms`): 2^64 + 5.
/-- info: "(v_int u128 (bc k1 (bc k0 (bc k1 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k1 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 bnil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))" -/
#guard_msgs in
#eval golden "lh.rs.tr.ckind (j.obj [j.pr \"Integer\" (j.obj [j.pr \"Unsigned\" (j.arr [j.str \"U128\", j.str \"18446744073709551621\"])])]) R"

-- @tg: verifies:: [[openspec:rs-translator#Lossless JSON terms#u128 constant survives]]
-- `u128::MAX` (340282366920938463463374607431768211455): 128 `k1` bits.
/-- info: "(v_int u128 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 (bc k1 bnil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))" -/
#guard_msgs in
#eval golden "lh.rs.tr.ckind (j.obj [j.pr \"Integer\" (j.obj [j.pr \"Unsigned\" (j.arr [j.str \"U128\", j.str \"340282366920938463463374607431768211455\"])])]) R"
