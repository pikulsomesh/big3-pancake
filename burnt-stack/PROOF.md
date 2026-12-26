# The insertion step, with proof

Notation. A stack is a word of signed numbers read from top to bottom; `+x` means pancake x lies burnt side down, `-x` burnt side up. For a word X, X* is X reversed with every sign changed. Flipping the top part X of a stack [X | Y] gives [X* | Y]; the bar marks the cut. Start: −Iₙ = [−1, −2, …, −n]. Goal: Iₙ = [1, 2, …, n]. T(n) is the least number of flips from −Iₙ to Iₙ.

"Neighbours x, y" means x directly above y, or (the same thing turned over) −y directly above −x. A flip *cuts* the neighbours it separates. Neighbours that are not cut stay neighbours.

## Property (*)

A flip sequence from −Iₙ to Iₙ has property (*) with witness (v, t₁, t₂, t₃), where 1 ≤ v ≤ n−2 and t₁ < t₂ < t₃ are flip numbers, if there is a signed pancake p such that:

- **(T1)** Flip t₁ acts on [P | −(v+1), …], where P starts with p and ends with −v. It is the first flip that cuts the pair −v, −(v+1). After it, −p and −(v+1) are neighbours; call this place **J**.
- **(T2)** Flip t₂ acts on [−v, S | v+1, p, …], with S any word, possibly empty. It makes v, v+1 neighbours, and no later flip cuts them.
- **(T3)** Flip t₃ acts on [Q | −(v+1), −v, …], where Q starts with v+2 and ends with −p. It is the first flip after t₁ that cuts J.

## Insertion lemma

**Lemma.** Suppose a sequence of L flips takes −Iₙ to Iₙ and has (*) with witness (v, t₁, t₂, t₃). Then there is a sequence of L + 6 flips that takes −Iₙ₊₄ to Iₙ₊₄ and has (*) with witness (v+2, t₁, t₂+3, t₃+6).

**Construction.** Add four pancakes with the values v+1, v+2, v+3, v+4, and raise every old value above v by 4. Write a = v+1, b = v+2, c = v+3, d = v+4, e = v+5, f = v+6, so the old v+1 is now e and the old v+2 is now f. Every old flip other than t₁, t₂, t₃ is repeated, cutting directly below the same old pancake (a flip of all n becomes a flip of all n+4). Each of the flips t₁, t₂, t₃, of length k, is replaced by three flips. The claims below show that in each case the three flips have lengths k+2, k+4, k+2 and act on the old pancakes exactly as the single old flip did.

**Before t₁.** The four new pancakes sit between v and e as part of the untouched run v, a, b, c, d, e. No old flip cuts there, by (T1).

**At t₁.** Let R be what follows the cut, starting with −e. The new stack is [P, −a, −b, −c, −d, R]. Let k = |P|.

1. flip k+2: [P, −a, −b | −c, −d, R] → [b, a, P*, −c, −d, R]
2. flip k+4: [b, a, P*, −c, −d | R] → [d, c, P, −a, −b, R]
3. flip k+2: [d, c, P | −a, −b, R] → [P*, −c, −d, −a, −b, R]

On old pancakes the result is [P*, R], as before. The new pancakes −c, −d, −a, −b lie in J, between −p (the end of P*) and −e.

**Between t₁ and t₂.** J is not cut, by (T3), so the new pancakes stay inside it, and the old flips can be repeated.

**At t₂.** The old stack is [−v, S | v+1, p, …]. J is seen turned over here, so the new stack is [−v, S, e, b, a, d, c, p, …]. Let k = |S| + 1.

1. flip k+2: [−v, S, e, b | a, d, c, p, …] → [−b, −e, S*, v, a, d, c, p, …]
2. flip k+4: [−b, −e, S*, v, a, d | c, p, …] → [−d, −a, −v, S, e, b, c, p, …]
3. flip k+2: [−d, −a, −v, S | e, b, c, p, …] → [S*, v, a, d, e, b, c, p, …]

On old pancakes the result is [S*, v, v+1, p, …], as before. Now a, d lie between v and e, and b, c lie in J, between e and p.

**Between t₂ and t₃.** Neither the pair v, v+1 nor J is cut, by (T2) and (T3), so the old flips can be repeated.

**At t₃.** The old stack is [Q | −(v+1), −v, …]. The new stack is [Q, −c, −b, −e, −d, −a, −v, …], where Q starts with f. Let k = |Q|.

1. flip k+2: [Q, −c, −b | −e, −d, −a, −v, …] → [b, c, Q*, −e, −d, −a, −v, …]
2. flip k+4: [b, c, Q*, −e, −d | −a, −v, …] → [d, e, Q, −c, −b, −a, −v, …]
3. flip k+2: [d, e, Q | −c, −b, −a, −v, …] → [Q*, −e, −d, −c, −b, −a, −v, …]

On old pancakes the result is [Q*, −(v+1), −v, …], as before. All four new pancakes now lie, in order, between v and e.

**After t₃.** No old flip cuts the pair v, v+1, by (T2), so the run v, a, b, c, d, e stays together. At the end the old pancakes are sorted, so the whole stack is Iₙ₊₄. The number of flips is L + 3·2 = L + 6.

**The new sequence has (*)** with v′ = v+2 = b, v′+1 = c, v′+2 = d and the same p (relabelled):

- (T1) is the first of the three flips at t₁. It acts on [P, −a, −b | −c, …], whose top part starts with p and ends with −b. The pair b, c was in an untouched run until then. The new place J′ is −p, −c.
- J′ is not cut by flips 2 and 3 at t₁: they cut −d | −e and −v | −a. Between t₁ and t₂ it lies inside the uncut J.
- (T2) is the second of the three flips at t₂. It acts on [−b, …, d | c, p, …] and makes b, c neighbours. J′ (now c, p) is not cut by any of the three flips at t₂, and between t₂ and t₃ it lies inside the uncut J.
- (T3) is the third of the three flips at t₃. It acts on [d, e, Q | −c, −b, …], whose top part starts with d and ends with −p. Flips 1 and 2 at t₃ cut −b | −e and −d | −a, so this is the first cut of J′.
- The pair b, c is not cut after it is made: the later flips at t₂ and t₃ cut S | e (or, if S is empty, −v | e), −b | −e, −d | −a and −p | −c; between t₂ and t₃ the pair lies inside J; and after t₃ it lies inside the run v, …, e.

The three times are t₁, t₂+3 and t₃+6: two extra flips come from t₁ and one from the first flip at t₂, then two from each of t₁ and t₂ and two from within t₃. ∎

