# Lean proof of the explicit rule

`Big3.lean` is a complete, machine-checked proof of the theorem in [`../PROOF.md`](../PROOF.md). It uses only Lean's library mathlib. It does not use the other project's proof.

## What is proved

```lean
theorem Big3.rule_visits_every_stack {n : ℕ} (hn : 5 ≤ n) {p : List ℕ} (hp : IsStack n p) :
    walk n p n.factorial = p ∧
      ∀ q, IsStack n q → ∃! i, i < n.factorial ∧ walk n p i = q
```

In words: for n ≥ 5, start from any stack `p` and follow the rule. After n! flips you are back at `p`, and on the way you see every stack exactly once.

```lean
theorem Big3.big3_hamiltonian {n : ℕ} (hn : 4 ≤ n) :
    ∃ p, ∃ w : (big3Graph n).Walk p p, w.IsHamiltonianCycle
```

In words: for every n ≥ 4 the Big-3 pancake network has a Hamilton cycle, which is the conjecture of Sawada and Williams. For n = 4 the walk uses the shortest flip exactly when 4 is at the bottom.

## What to read to trust it

Lean checks the proofs, so a reader only has to check that the definitions say the right thing. They are the first 50 or so lines: `flip`, `phi`, `word`, `InS`, `ruleFlip`, `walk` and `IsStack`, and later `big3Graph`.

## How it relates to the written proof

The rule is the same, and so are the three main ideas: excursions return (`good`), the special words form chains (`C1` to `C6`), and the last gluing joins the chains (`Hc`).

There is one shortcut. "Flip everything" and "do what the rule says" each pair up the stacks, so together they always split the stacks into closed cycles. It is therefore enough to show that these two moves connect all stacks. That replaces the exact count of cycles in sections 3 to 5 of `PROOF.md`. No error was found in `PROOF.md` along the way.

## Checks

- Lean 4.35.0, mathlib commit `56a005855`. No `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for both theorems.
- Lean's separate `leanchecker` accepts the compiled file.
- The Lean definition of the rule was also run for n = 5, 6 and 7. It gives the same flips, one by one, as `../big3_rule.c`.

## Run it

```
cd explicit_rule/lean
lake exe cache get
lake build
```
