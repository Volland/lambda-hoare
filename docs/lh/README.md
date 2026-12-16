# λHoare error pages

Every failure of `lh_wp`, `lh_hoare`, `lh_vcgen`, `lh_opsem` and `lh_export` names a rule, a
premise, the certificate entry it came from and one of these pages. A failure says that the
certificate (or the automation) was not enough. It never says that the program is incorrect.

| Rule family | Page |
|---|---|
| Loops (`WpD.whileInv`, `HoareP.whileDo`, `vcj.whileDo`) | [docs/proof-layer.md#loop-invariants](../proof-layer.md#loop-invariants), [docs/vcgen.md#loops](../vcgen.md#loops) |
| Calls and contracts | [docs/proof-layer.md#contracts](../proof-layer.md#contracts), [docs/vcgen.md#calls](../vcgen.md#calls) |
| Side conditions left after unification | [docs/proof-layer.md#residual-goals](../proof-layer.md#residual-goals), [docs/vcgen.md#residual-goals](../vcgen.md#residual-goals) |
| Certificates with cuts | [docs/proof-layer.md#cuts](../proof-layer.md#cuts) |
| Opsem (`BigStep`, `SafeD`) | [docs/opsem.md](../opsem.md) |
| Export into LHL's task format | [export.md](export.md) |
