# Lean proof: flips n, n − 1 and k

This is a complete, machine-checked proof of the theorem in [`../SHORT_PROOF.md`](../SHORT_PROOF.md), which implies the theorem in [`../PROOF.md`](../PROOF.md). It uses only Lean's library mathlib. Nothing published is assumed.

## What is proved

```lean
theorem FlipsK.flips_k_hamiltonian {n k : ℕ} (hk : 2 ≤ k)
    (hn : 110 * (k : ℝ) * (Real.log k / Real.log 2) ≤ n)
    (hconn : (flipGraph n k).Connected) :
    ∃ p, ∃ w : (flipGraph n k).Walk p p, w.IsHamiltonianCycle
```

In words: let k ≥ 2 and n ≥ 110 k log₂ k. If the flips of the top n, n − 1 and k pancakes reach every stack, then all n! stacks can be listed once each, in a circle, with every step one of these flips.

```lean
theorem FlipsK.flips_component {n k : ℕ} (hk : 2 ≤ k)
    (hn : 110 * (k : ℝ) * (Real.log k / Real.log 2) ≤ n)
    (c : Perm (Fin n)) (hc : c * c = 1) (h1 : c ≠ 1) (hs : ∀ i : Fin n, k ≤ i.1 → c i = i)
    (v : Perm (Fin n)) :
    ∃ w : (moveGraph n c).Walk v v, w.IsCycle ∧
      ∀ u, (moveGraph n c).Reachable v u → u ∈ w.support
```

In words: the same holds for any involution c of the first k places in place of the flip k, and for each connected component separately.

`flips_k_hamiltonian'` is the first theorem with the bound 1000 k² log₂ k of `../PROOF.md`.

**About the hypothesis `hconn`.** It cannot be dropped, because for some n and k the three flips do not reach every stack. `../PROOF.md`, section 1, quotes the published list of the pairs (n, k) for which they do. That list is not proved here and not used.

## What to read to trust it

Lean checks the proofs, so a reader only has to check the statements. `Walk`, `IsHamiltonianCycle`, `IsCycle`, `Connected` and `Reachable` are mathlib's own. The definitions made here are all in `FlipsK/Stacks.lean`: `flip`, `IsStack` and `flipGraph` for the first theorem, `topRev` and `moveGraph` for the second.

## Files

| file | content | in `SHORT_PROOF.md` |
|---|---|---|
| `Cycle.lean` | two pairings that connect everything give a Hamilton cycle (copied from `flips_2/lean`) | section 1 |
| `Rewire.lean` | facts (A) and (B), and pairing up the ends of a set | sections 1 and 5 |
| `Joint.lean` | the finite check, for all 105 pairings | section 5 |
| `Geo.lean`, `Blocks.lean` | circles, gaps, blocks and states | section 2 |
| `Tree.lean` | the lines, and every cluster is connected | section 2 |
| `Select.lean` | choosing without conflicts | section 3 |
| `Port.lean`, `JoinStep.lean` | using the joint on stacks | section 5 |
| `Assemble.lean`, `JoinAll.lean` | near squares, and everything is connected | sections 4 and 5 |
| `Count.lean` | counting conflicts | section 4 |
| `Stacks.lean` | stacks as lists and as permutations | |
| `Main.lean` | the numbers and the theorems | section 6 |

## Checks

- Lean 4.35.0, mathlib commit `56a005855`. No `sorry`, no `native_decide`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for all three theorems.
- Lean's separate `leanchecker` accepts all compiled files.
- The files were compiled by calling `lean` directly, in about a minute. The `lake` commands below were not run here, because the download of prebuilt mathlib is blocked in our environment.

## Run it

```
cd flips_k/lean
lake exe cache get
lake build
```
