# An explicit Hamilton cycle in the Big-3 pancake network for every n ≥ 5

**Status.** A complete written proof, with every intermediate claim also checked by computer for n = 5 to 9 (`check_proof.py`), and the resulting cycle walked in full for the values of n listed in section 7. A second AI session re-derived it and found no gap ([review](review/REVIEW.md)). The theorem is also machine-checked in Lean 4 ([lean](lean/README.md)). The author has checked the written proof; it has not had independent peer review.

Together with the known cycle for n = 4 (`../cycles/big3_n4.txt`), this gives the Big-3 Hamiltonicity conjecture of Sawada and Williams (2016).

## 1. The rule

Write m = n − 1. A, B, C reverse the top n, n − 1, n − 2 pancakes. Define

    φ(1) = m,   φ(3) = m,   φ(r) = r − 1 for 4 ≤ r ≤ m.

For a stack p = p₁…pₙ let x = pₙ be the bottom value, and read p₁…pₘ as a circle K without direction. The pair (x, K) is **in S** when one of these holds:

1. **x ∈ {3, …, m}** and x = φ(r), where r is found as follows: start at n on the circle K, go in the direction that meets 1 before 2, and let r be the first value after n.
2. **x = n** and K is the circle (1 2 3 … m).

Pairs with x = 1 or x = 2 are never in S.

**Theorem.** Let n ≥ 5. Starting anywhere, repeat: do A; then do C if (x, K) of the current stack is in S, and B otherwise. This visits all n! stacks once each and returns to the start.

φ permutes {3, …, m} in one cycle. It needs no value at 2, because 1 is met before 2 and so r ≠ 2.

## 2. Reduction to a map T

B and C keep the bottom value and only rotate or reflect the circle K. So "(x, K) ∈ S" has the same value before and after the flip, and the chosen B/C edges form a perfect matching M. The A edges form another. Their union is a set of disjoint cycles covering all stacks. For fixed-point-free involutions A ≠ M, each such cycle of length 2ℓ splits into exactly two cycles of length ℓ of the permutation T = M∘A. Hence:

> The rule gives a Hamilton cycle **if and only if** T has exactly 2 cycles.

Computing M(A(s)) for s = s₁…sₙ gives

    T(s) = s₂ s₃ … sₙ s₁       if (s₁, [s₂…sₙ]) ∉ S
    T(s) = s₃ … sₙ s₂ s₁       if (s₁, [s₂…sₙ]) ∈ S.

So T = rot∘π, where rot(s) = s₂…sₙs₁, and π(s) = s₁ s₃…sₙ s₂ on states whose pair is in S, π(s) = s otherwise. Think of s as a circle of n beads with a walker at bead s₁. rot moves the walker to the next bead. π first makes the walker's bead jump over the bead ahead.

Each pair (x, K) ∈ S contributes two m-cycles to π, one for each direction of K, and different pairs act on disjoint states.

**Reversal.** Let ρ(s) = s₁ sₙ … s₂. Then ρ rot ρ = rot⁻¹, and ρπρ = π⁻¹ because K has no direction. So θ = ρπ is an involution with θTθ = T⁻¹: it maps T-cycles to T-cycles and reverses their order.

Let S₀ be the pairs of type 1 only, with π₀ and T₀ = rot∘π₀. Since type 2 has a single pair, with bead n, π = π₀∘π\* where π\* is the action of that pair, and **T = T₀∘π\***.

## 3. The structure of S₀

Call a state *canonical* if its circle, read forwards, meets n, 1, 2 in this cyclic order. T₀ never makes 1, 2 or n jump, so it preserves the set X of canonical states. ρ swaps X with its complement.

A canonical circle is given by the word w read from just after n: a permutation w = w₁…wₘ of 1…m with 1 before 2. Let W be the set of these words, and write w@v for the state on circle w with the walker at bead v.

A pair h = (x, K) ∈ S₀ with K read from n in the canonical direction as u₁…u₍ₘ₋₁₎ has x = φ(u₁). It involves m words:

    h₀ = x u₁ … u₍ₘ₋₁₎   (the root),     hᵢ = u₁…uᵢ x uᵢ₊₁…u₍ₘ₋₁₎   for 1 ≤ i ≤ m − 1,

and on canonical states π₀ sends hᵢ@x to hᵢ₊₁@x, with h₍ₘ₋₁₎@x going to h₀@x.

Define the *parent* f(w): delete φ(w₁) from w and put it in front. (φ(w₁) ≠ w₁.) Then f(hᵢ) = h₀ for i ≥ 1.

**Lemma 1.** The beads of circle w at which π₀ acts are exactly φ(w₁), where w is a non-root member, and also w₁ if w is a root, that is, if w₁ = φ(w₂).

*Proof.* Bead x acts iff x = φ(first letter of w with x deleted). That first letter is w₁ if x ≠ w₁, and w₂ if x = w₁. ∎

**Lemma 2.** Let L_j (3 ≤ j ≤ m) be the word j, j+1, …, m, 3, …, j−1, 1, 2. Then f(L_j) = L_φ(j), so these m − 2 words form one loop under f, and every word of W reaches this loop.

*Proof.* The letter before 1 in L_j is φ(j), which f moves to the front. This gives L_φ(j). For any w, f moves φ(w₁), φ²(w₁), … to the front in turn. After m − 2 steps every letter of {3, …, m} has been moved exactly once, so the word is some cyclic order … followed by 1, 2, which is some L_j. ∎

For w not on the loop let D(w) be the set of words that reach w under f, including w. These are finite trees.

**Lemma 3 (excursions).** Let w be off the loop and x = φ(w₁). Start T₀ on circle w at the bead just after x. Then T₀ visits every state on every circle of D(w) exactly once before leaving D(w), and the last state visited is w@x. Among the states with the walker at n, w@n comes before those of all other words of D(w).

*Proof.* Induction on the height of D(w). By Lemma 1, T₀ acts on circle w as rot except at x and, if w is the root h₀ of a pair h, at w₁. When the walker is at w₁ = h₀'s jumping bead, T₀ moves it to circle h₁, just after bead w₁. By induction it covers D(h₁) and ends at h₁@w₁, from which it goes to h₂ just after bead w₁, and so on through h₍ₘ₋₁₎, and then to h₀ = w just after bead w₁. So the walker goes once round w from the bead after x to x, with one inserted trip, at w₁, that covers D(h₁), …, D(h₍ₘ₋₁₎). These sets together with w make up D(w). Since w₁ comes just after n and x ≠ w₁, the walker passes n before it makes the trip. ∎

**Lemma 4.** T₀ has exactly two cycles on X.

- **Cycle II** contains the states L_j@n for all j, and
- **Cycle I** contains none of them.

*Proof.* Let e_j be the pair whose root is L_φ(j) and which contains L_j. In L_j its bead x = φ(j) sits between the last other letter of {3, …, m} and 1, so L_j = (e_j)₍ₘ₋₃₎. All other non-root members of e_j are off the loop.

*Cycle I.* From L_j@φ(j), T₀ covers D((e_j)₍ₘ₋₂₎) and then D((e_j)₍ₘ₋₁₎) by Lemma 3, and then enters the root L_φ(j) just after its first letter. It moves on through the letters of {3, …, m} up to the last one before 1, which is φ(φ(j)). This is the state L_φ(j)@φ(φ(j)), and the pattern repeats with φ(j) for j.

*Cycle II.* From L_j@j, let j′ be the value with φ(j′) = j, so L_j is the root of e_j′. T₀ covers D((e_j′)₁), …, D((e_j′)₍ₘ₋₄₎), then enters L_j′ just after bead j, that is, at bead 1. It visits 1, 2, n and then reaches L_j′@j′, and the pattern repeats with j′.

On each L_j, cycle II takes the beads 1, 2, n, j and cycle I takes the rest. Every word off the loop lies in exactly one D((e_j)ᵢ) with i ≠ 0, m − 3. So the two cycles cover X. ∎

## 4. Where the rotations of 1 … m sit

The last pair, (n, (1 2 … m)), acts on the 2m states

    Pᵢ = n, i, i+1, …, i−1        Qᵢ = n, i, i−1, …, i+1       (indices and values mod m, in 1…m),

by π\*(Pᵢ) = Pᵢ₊₁ and π\*(Qᵢ) = Qᵢ₋₁. Also ρ(Pᵢ) = Qᵢ₋₁. The canonical ones are Pᵢ for i ≠ 2, and Q₁.

**Lemma 5.** Restricted to these 2m states, the four cycles of T₀ have the cyclic orders

    (Q₁, P₄, P₅, …, Pₘ, P₁),   (P₃),   (Qₘ, Qₘ₋₁, …, Q₃, P₂),   (Q₂).

*Proof.* Let c_j = j … m 1 2 … j−1 be the word of P_j (j = 1 or 3 ≤ j ≤ m), and for 4 ≤ j ≤ m let d_j = j … m 1 (j−1) … 3 2, with d₍ₘ₊₁₎ = 1 m … 3 2, the word of Q₁.

- c₃ = L₃, so P₃ = L₃@n is on cycle II.
- The pair e₄ has bead 3 and root L₃. Its last two members are (e₄)₍ₘ₋₂₎ = 4 … m 1 3 2 = d₄ and (e₄)₍ₘ₋₁₎ = 4 … m 1 2 3 = c₄. So cycle I covers D(d₄) and right after it D(c₄).
- f(d₍ⱼ₊₁₎) = d_j for 4 ≤ j ≤ m, so Q₁ is met during D(d₄).
- f(c₍ⱼ₊₁₎) = c_j for 4 ≤ j < m, and f(c₁) = cₘ. So c₄, c₅, …, cₘ, c₁ is a chain of descendants, each the parent of the next. By Lemma 3, applied to each of them, their n-states are met in this order, all during D(c₄).

This gives the first two orders. On states with the walker at n, π₀ is the identity, so there θ = ρ. Applying θ to the first two cycles, and reversing the order, gives the last two: Q₁, P₄, …, Pₘ, P₁ map to P₂, Q₃, …, Qₘ₋₁, Qₘ, and P₃ maps to Q₂. ∎

## 5. The last gluing leaves exactly two cycles

Let ν send each of the 2m states to the next one along its T₀-cycle (Lemma 5). T = T₀∘π\*, so after one of these states s, the next one T meets is ν(π\*(s)). Every T₀-cycle contains some of the 2m states, so every T-cycle does too, and T has as many cycles as ν∘π\* has. From Lemma 5:

| state | image under ν∘π\* |
|---|---|
| P₁ | Qₘ |
| P₂ | P₃ |
| Pᵢ, 3 ≤ i ≤ m−2 | Pᵢ₊₂ |
| Pₘ₋₁ | P₁ |
| Pₘ | Q₁ |
| Q₁ | Qₘ₋₁ |
| Q₂ | P₄ |
| Q₃ | Q₂ |
| Q₄ | P₂ |
| Qᵢ, 5 ≤ i ≤ m | Qᵢ₋₂ |

**m odd.** The cycles are

    P₂ → P₃ → P₅ → … → Pₘ → Q₁ → Qₘ₋₁ → Qₘ₋₃ → … → Q₄ → P₂
    P₁ → Qₘ → Qₘ₋₂ → … → Q₃ → Q₂ → P₄ → P₆ → … → Pₘ₋₁ → P₁.

**m even.** The cycles are

    P₂ → P₃ → P₅ → … → Pₘ₋₁ → P₁ → Qₘ → Qₘ₋₂ → … → Q₄ → P₂
    Q₁ → Qₘ₋₁ → Qₘ₋₃ → … → Q₃ → Q₂ → P₄ → P₆ → … → Pₘ → Q₁.

In both cases all 2m states are used and there are exactly two cycles. So T has exactly two cycles, and by section 2 the rule gives a Hamilton cycle. ∎

## 6. Relation to earlier work

The parent map f is modelled on the successor rules of Sawada and Williams for the sigma-tau problem, where an element jumps to sit next to n. The new points here are fixing the direction of a circle by the order of n, 1, 2, never moving 1 or 2, and joining the last two cycles with one gluing.

A. Luo's 2026 REU report at Indiana University, "On generating Sₙ with three prefix reversals", section 5, gives partial results on the same graph and also merges cycles by local switches. A pull request of 6 October 2026 ([the-omega-institute/trureturing 13759](https://github.com/the-omega-institute/trureturing/pull/13759)) claims a recursive construction for every n ≥ 4, and that project now has a public Lean proof of the same statement, which we rebuilt and which checks. This is therefore not claimed as the first proof. See section 5 of [the review](review/REVIEW.md).

## 7. Computer checks

| check | program | range |
|---|---|---|
| Rule walked in full; returns after exactly n! steps | `big3_rule.c` | n = 5 to 13 (n = 13 has 6,227,020,800 stacks; 77 s) |
| Rule's output passed to the repository's older checkers, which store every visited stack | `verify.py`, `verify_fast.c` | n = 5 to 8, and n = 5, 8 to 11 |
| Section 2 identity, Lemma 1, Lemma 2, Lemma 5, and the theorem, by brute force | `check_proof.py` | n = 5 to 9 |
| Table in section 5 gives two cycles | `check_proof.py` | n = 5 to 301 |

    gcc -O3 -march=native -o big3_rule big3_rule.c
    ./big3_rule 10
    ./big3_rule 10 print | ../verify_fast 10
    python3 check_proof.py
