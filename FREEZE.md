# Frozen statement files

The statement files define every notion the main theorems use and contain no proofs. Each was
frozen after an independent AI review found it faithful to the mathematics, and any change would
void the freeze. `FREEZE.sha256` lists the hashes in the format of `sha256sum -c`, and
`scripts/check.sh` checks them first.

| file | sha256 |
| --- | --- |
| `GrowLean/Statement.lean` | `5043081671a2b47fae8791dde9ca2d88a9c0e2200fe003161b2ca33432518c41` |
| `RK9/Statement.lean` | `a64ac9e1d4b85c2cc2635a062bba66eb71c1a1aa57da0a761dabe6bdbbc0b799` |
| `RK9Lower/Statement.lean` | `18c8390aec36e02daadcbad7123117899588cc4132180167ebd71ee21aa4e5d8` |

`RK9/Statement.lean` and `RK9Lower/Statement.lean` are the same files as in the a(9) = 13
formalization. `GrowLean/Statement.lean` was first frozen on 2026-12-04; on 2026-12-05 a statement
review led to the bundle `GrowthFullClaim` gaining the rational and asymptotic upper bounds, with
the earlier bundle kept as `GrowthFullClaimV1`. The file records this change in its docstring.
The hash above is of the 2026-12-05 version. In the working tree these files were under
`growlean/`, `lean/` and `lean_lower/`; they were copied here byte for byte and module names did
not change.
