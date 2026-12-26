# Lean proof: cubic graphs with one hexagon at each vertex

This folder proves Theorem 2 of [`../../GIRTH6.md`](../../GIRTH6.md) in Lean, with nothing published assumed. It does not yet contain Theorem 1 of that page (Hamilton paths for all cubic vertex-transitive graphs of girth 6).

## What is proved

X is a finite connected graph in which every vertex has 3 neighbours, any vertex can be moved to any other by an automorphism, and every vertex lies on exactly one 6-cycle. Then:

| theorem in `Graph.lean` | conclusion |
|---|---|
| `hamilton_cycle_of_oneHexagon` | if X is not bipartite, X has a Hamilton cycle |
| `two_cycles_of_oneHexagon` | in every case, X has a Hamilton cycle, or two disjoint cycles that cover all vertices |
| `hamilton_path_of_oneHexagon` | in every case, X has a Hamilton path |

```lean
theorem Girth6.hamilton_cycle_of_oneHexagon [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hcubic : ∀ v, (X.neighborSet v).ncard = 3)
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hhex : OneHexagon X) (hbip : ¬ X.IsBipartite) :
    ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle
```

The assumption that X has girth 6 turned out not to be needed.

**What to read to trust it.** The statements, and one definition, `OneHexagon` in `Graph.lean`: from every vertex there is a cycle of length 6, and all such cycles use the same edges. Everything else in the statements is mathlib's own.

## The proof differs from the written one

Sections 3 to 5 of `GIRTH6.md` are followed in outline. Sections 6 and 7 (the table of random colourings, the cases p = 2, and the doubled case) are replaced by a shorter argument that treats all cases at once. No gap was found in the written argument, but its sections 6 and 7 are not what Lean checked.

Notation: n hexagons, b blocks, "links" are the edges outside the hexagons.

1. **A block has at least 4 hexagons** (`Sym.lean`, `Small.lean`). Suppose the block of h has at most 3. Some automorphism g rotates h by a third of a turn, and maps the block to itself. Then g⁴ still rotates h by a third of a turn, but it fixes every hexagon of the block and preserves the two matchings on each. So g⁴ fixes all the weights that the direction w_h depends on, and hence w_h. But a rotation by a third of a turn has no fixed direction, because GF(2)(t₁, t₂, …) contains no primitive cube root of unity.
2. **At least 6 links leave every proper set of hexagons** (`Cut.lean`). This is the usual argument with a smallest set.
3. **Count** (`Dim.lean`, `Span.lean`, `One.lean`). Suppose no link joins two hexagons of one block. Colour the blocks red and blue so that the number c of links between the colours is at least 3n/2. By step 2 there are at most c/3 one-coloured components. The dimension count of section 6 then gives c/6 + 1 ≤ b. But b ≤ n/4 by step 1, so c/6 + 1 ≥ n/4 + 1 > b. This is a contradiction.
4. So some link joins two hexagons of one block, by symmetry all links do, and there is only one block.

The proof that one block forces X to be bipartite follows Lemma 6 (`Quad.lean`).

| file | content |
|---|---|
| `Field.lean` | rational functions over GF(2), renaming variables, no cube root of unity |
| `Hex.lean` | hexagons, links, the linear systems N(t), two copies of the weights |
| `Blocks.lean` | linked hexagons, blocks, Lemma 3 |
| `Sym.lean`, `Small.lean` | automorphisms acting on weights and solutions, step 1 |
| `Cut.lean`, `Dim.lean`, `Span.lean`, `One.lean` | steps 2 to 4 |
| `Quad.lean` | the quadratic form and the two-colouring |
| `Special.lean` | Lemma 2: from weights to a choice of matchings |
| `Factor.lean`, `Core.lean` | from few cycles to a Hamilton cycle or path |
| `GraphA.lean`, `Graph.lean` | from the graph to hexagons and links, and the theorems |

## Checks

Lean 4.35.0, mathlib commit `56a005855`. No `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` accepts all files. They were compiled by calling `lean` directly; `lake build` was not run, because the download of prebuilt mathlib is blocked in our environment. No human has reviewed the statements.
