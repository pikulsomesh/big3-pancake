# Lean proofs for CONNECTED.md

This folder proves the results of [`../../CONNECTED.md`](../../CONNECTED.md): Lemmas 1 and 2 on shortest rings, a ring that leaves the other hexagons connected (Theorem 6), and what its chords look like (section 7). No published theorem is assumed: the two results on connectivity that the notes quote from papers are proved here for the case needed. No independent expert has reviewed the written argument, and we have not checked whether it is new. **This does not prove a new Hamilton cycle.** It is one half of a plan for the groups with (ab)³ = 1, and the other half is open.

## What is proved

The setting is `Hex a b c χ` (top of `Group.lean`): involutions a, b, c with a ≠ b that generate a group G, (ab)³ = 1, and a homomorphism χ to {1, −1} that is −1 on a, b and c (so the Cayley graph is bipartite). A hexagon is a coset of ⟨a, b⟩. `Arc` is the digraph Q of hexagons, with an arc for each c-edge from its odd end to its even end. A ring is a directed cycle of Q (`Rg`). `Aba x y z` says that a ring from x through y to z has the letter aba at y. The assumption `S` is (S) of the notes: no double arc, no directed 2-cycle, no twins, no triangle, no square.

* **Theorem 6**, `Tutte.Hex.theorem6`: for finite G with (S), some ring with a letter aba leaves the hexagons outside it connected. (`Best.all` says this for every such ring that has a connected set outside it of the largest possible size.) (If it passes through all of them, nothing is left to connect.)
* **Section 7**, `Tutte.Hex.section7`: such a ring passes through all hexagons, or the set K of hexagons outside it has the properties of Lemma 7, Proposition 9 and Proposition 10, and the last remark of the section holds (if every gap has an arm, all arms are single chords, the ring made of them has no letter aba, and the ring has at least three letters aba).
* **The toggled graph**, `Tutte.links`: the link rule `Lk`, with which Propositions 9 and 10 are stated, is right. If F is any 2-factor of the Cayley graph whose c-edges at a hexagon of the ring are exactly the two that the ring does not use, then F joins the four other vertices of that hexagon in pairs as `Lk` says. This is the table in section 7.

Lemma 8 and Propositions 9 and 10 are proved for any digraph with these properties: `Best.lemma8`, `Best.prop9`, `Best.prop9_two` (two letters aba), `Best.prop10`. **Proposition 3** is `Tutte.prop3`, for any ring with a letter aba and no chord whose complement is connected, if Q has three different arcs out and in at each hexagon. Proposition 9 says in Lean that the cycle contains two arms at one letter aba, where the notes say that it consists of them. "The cycles can be directed consistently" is the definition `Best.Dir`: a sign for each hexagon of K, equal along arcs inside K, that fits the paths of the toggled graph which leave K and come back.

**What to read to trust it.** The statements and these definitions: `Hex`, `Arc`, `Aba`, `S` (`Group.lean`), `Rg`, `HasT`, `Con` (`Ring.lean`), `Tp`, `Prev`, `Arm`, `Lk`, `Best.Dir` (`Chords.lean`).

**What is not covered.** Propositions 4 and 5 (no longer needed, see below), statements (B) and (B′), which are not proved anywhere, and all computer tests. That a loop in a cyclic graph cannot be directed, that is, how `Best.Dir` is used in statement (A), is not formalized, as (A) is open.

## Shortest rings (Lemmas 1 and 2)

Here double arcs are allowed, so (S) is not assumed. A ring with n steps is given by its entries (`Ent`): the even vertices at which it enters its hexagons, which are all different, with one of the steps a, b, aba at each. `Mixed` means that not all letters are a and not all are b, and `Shortest` is a mixed ring with the fewest steps. `Tog` describes the 2-factor F after toggling the ring, and `Unt` says that F still has all edges of the point w.

* `Tutte.Hex.lemma1`: if a point that is not touched lies on at least two hexagons of a shortest mixed ring with n steps, then n ≤ |bc|.
* `Tutte.Hex.lemma2`: if there are more than three points, some hexagon at an untouched point is not on the ring.

The proofs follow the notes. In Lemma 2 the count of the steps is not needed: two hexagons in a row around w must be in a row on the ring (`Hex.next`), so c commutes with ab.

What to read to trust them: `Step`, `Ent`, `Mixed`, `Shortest`, `On`, `Tog`, `Unt` at the top of `Short.lean`.

## How the proof of Theorem 6 differs from the written one

It is shorter: Propositions 4 and 5 and the case distinctions of section 6 are not needed.

Take a ring r₀, r₁, … with a letter aba and a connected set K outside it, with K as large as possible. A hexagon is *free* if it is neither on the ring nor in K. Suppose there is a free one.

1. **Rerouting** (`Best.star`, `Best.chord`). Let a path of free hexagons (or a single arc) lead from r_h to r_q. If the new ring keeps a letter aba, in the kept part, inside the path, or at either end, then no hexagon strictly between r_h and r_q is joined to K. Otherwise K could be enlarged.
2. **`lemB`.** If r_{h+1} is joined to K, no arc leads from r_h to a free hexagon.
3. **`lemC`.** If r_h is not joined to K and r_{h+1} is, the ring has the letter aba at r_h and not at r_{h−1}.
4. **`lemD`.** Then r_{h−1} is joined to K. So there are never two hexagons of the ring in a row that are not joined to K.
5. **`Best.all`.** Free hexagons are entered only from hexagons r_h with r_{h+1} not joined to K. The two connectivity results and (S) then leave no room for them.

The two connectivity results are for an arc-transitive connected digraph with three arcs out and three in at each vertex. For a nonempty set N let N⁺ be the set of vertices outside N that an arc from N reaches.

* `ArcTr.connectivity` (Hamidoune): if N ∪ N⁺ is not everything, |N⁺| ≥ 3. The proof takes a smallest set with the fewest such vertices, in the digraph or its reverse. Two of its translates are equal or disjoint, by submodularity. (Lean proves this for every degree d.)
* `ArcTr.vosperian` (Hamidoune, Lladó and López prove more): without 2-cycles and twins, if N has at least two vertices and N ∪ N⁺ misses at least two, then |N⁺| ≥ 4. The proof is a direct one for degree 3.

## Files

| file | content |
|---|---|
| `Connectivity.lean` | arc-transitive digraphs, (κ) |
| `Vosperian.lean` | (κ′) for degree 3 |
| `Ring.lean` | rings, rerouting, Theorem 6 for digraphs (`exists_ring`) |
| `Chords.lean` | Lemma 7, Lemma 8, Propositions 3, 9 and 10, the case of an arm in every gap |
| `Group.lean` | the digraph of a group, `theorem6`, `section7`, `links` |
| `Short.lean` | Lemmas 1 and 2 |

Each file compiles with Lean 4.35.0 and the mathlib commit in `lakefile.toml`. There is no `sorry`, only the three standard axioms are used, and `leanchecker` accepts every module. The files were compiled with `lean` directly; `lake build` was not run.
