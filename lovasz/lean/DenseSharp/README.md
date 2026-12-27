# Lean proof: |bc| ≥ 10⁴² with trivial overlap

[`../../DENSE_SHARP.md`](../../DENSE_SHARP.md). Nothing published is assumed.

| result | Lean, in `Main.lean` |
|---|---|
| Theorem 1 | `DenseSharp.hamilton_cycle_of_chain` |
| Theorem 2 | `DenseSharp.hamilton_cycle_of_colCommon` |
| Theorem 3 | `DenseSharp.hamilton_cycle_of_free_large` |

| files | content |
|---|---|
| `Tree*.lean` | few common neighbours, and a small mixed value; `TreeIface.lean` has the statement `ExactSharp` on almost exact sets |
| `Exact*.lean` | `exactSharp`: almost exact sets are near exact ones; `ExactGeg.lean`, `ExactGeg2.lean`, `ExactCode.lean` have the bound for spherical codes in ℝ¹⁴ |
| `Alg*.lean` | counting pure and mixed values: `even_pure_of_not_colCommon`, and with general constants `even_pure_of_not_colCommon_param` |

`Dense/` is used for the rest, among others `Dense.hamilton_cycle_of_short_ring`.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all 25 modules, one by one.
