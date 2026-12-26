# Lean proof: flips n, n − 1 and 2

This is a complete, machine-checked proof of the theorem in [`../PROOF.md`](../PROOF.md). It uses only Lean's library mathlib. No published theorem and no computer output is assumed: the finite checks are done by Lean's kernel.

## What is proved

```lean
theorem Flips2.flips_two_hamiltonian (n : ℕ) (hn : 4 ≤ n) :
    ∃ p, ∃ w : (flipGraph n 2).Walk p p, w.IsHamiltonianCycle
```

In words: for every n ≥ 4, the n! stacks of n pancakes can be listed once each, in a circle, so that every step flips the top n, n − 1 or 2 pancakes.

## What to read to trust it

Lean checks the proof, so a reader only has to check the statement. `IsHamiltonianCycle` is mathlib's own. The three definitions behind `flipGraph` are at the top of `Flips2/Stacks.lean`: `flip`, `IsStack` and `flipGraph`.

## How it relates to the written proof

The construction is the same: circles joined by 8-cycles, windows that grow by joining relabelled copies, and a type that repeats with period 3. The bookkeeping is simpler in three places.

- **Only connectivity is proved.** "Flip n − 1" and "flip 2 on the switched stacks, flip n on the others" each pair up all stacks. So together they split the stacks into closed cycles, and it is enough to show that they connect everything. No cyclic order has to be followed.
- **Ports in place of cyclic orders.** Each six-set becomes a port with twelve ends, and its type says which ends are linked. A network is `Robust` if every port sees the links of its type, however the other ports are plugged. This does the work of the "unlinked" condition in section 2. Joining two robust networks at a joint gives a robust network (`merge`).
- **One offset for all joints.** Every joint uses the same relative shift, and the trees of copies are chosen to fit it.

No error was found in `PROOF.md` along the way.

## Files

| file | content | in `PROOF.md` |
|---|---|---|
| `Glue.lean` | robust networks and joining two of them | section 3 |
| `Words.lean`, `Tree.lean`, `Grow.lean` | words, windows, trees of copies, and the finite checks of the joints | sections 2 and 3 |
| `Assemble.lean`, `Step.lean` | joining a whole tree, and passing from one width to the next | section 4 |
| `Chain.lean` | every width from 7 on | section 4 |
| `Base.lean`, `Window6.lean` | the window of width 6 from `../base6.txt` | section 7 |
| `Cycle.lean`, `Stacks.lean` | two pairings that connect everything give a Hamilton cycle; stacks and flips | section 1 |
| `Close.lean`, `Large.lean` | closing the circle, for n ≥ 10 | section 5 |
| `Trees.lean` | the step from width 6 to 7, and n = 9 | sections 4 and 7 |
| `Walk.lean`, `Small.lean`, `Eight.lean` | n = 4 to 8, using the squares in `../n4.txt` to `../n8.txt` | section 7 |
| `Main.lean` | the theorem | |

## Checks

- Lean 4.35.0, mathlib commit `56a005855`. No `sorry`, no `native_decide`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- Lean's separate `leanchecker` accepts all compiled files.
- The files were compiled by calling `lean` directly. The `lake` commands below were not run here, because the download of prebuilt mathlib is blocked in our environment.

`Eight.lean` takes about 3 minutes and 6 GB of memory. The rest takes about 2 minutes in all.

## Run it

```
cd flips_2/lean
lake exe cache get
lake build
```
