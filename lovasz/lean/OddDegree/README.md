# Lean proof: |bc| odd and large

[`../../ODD_DEGREE.md`](../../ODD_DEGREE.md), Theorems 1 and 2: `OddDegree.hamilton_cycle_of_odd_large` and `OddDegree.hamilton_cycle_of_rotations` in `Main.lean`. Nothing published is assumed. The file joins the results of the folders `NoChainLarge`, `OverlapOrder3` and `ReflDense`.

Checks: compiled by calling `lean` directly, not through `lake`. No `sorry`; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`; `leanchecker` accepts all modules, one by one.
