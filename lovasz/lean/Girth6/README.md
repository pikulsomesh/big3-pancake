# Lean proof: cubic vertex-transitive graphs of girth 6

This folder proves the three theorems of [`../../GIRTH6.md`](../../GIRTH6.md) in Lean. Theorems 2 and 3 assume nothing. Theorem 1 assumes one published result, the classification of these graphs by Potočnik and Vidali, as a visible hypothesis.

## Theorem 1: Hamilton paths

```lean
theorem Girth6.hamilton_path_of_girth_six (hPV : PotocnikVidali.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (X : SimpleGraph V) (hconn : X.Connected)
    (hcubic : ∀ v, (X.neighborSet v).ncard = 3) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v)
    (hgirth : X.girth = 6) : ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian
```

`PotocnikVidali` in `Main.lean` states [Theorem 1 of Potočnik and Vidali](https://arxiv.org/abs/2005.01635) for finite graphs: X is a hexagonal grid on a torus (`honeycomb Λ`), or has signature (1,1,2), or has signature (0,1,1), or is the Desargues graph. The signature counts the 6-cycles through the three edges at a vertex. We keep only the signatures of their types (b) and (c), so we assume a little less than they prove. We read the theorem through a page-reading tool.

Each of the four types is then proved without further assumptions:

| type | theorem | needs |
|---|---|---|
| (a) grid on a torus | `honeycomb_path` in `Torus.lean` | nothing |
| (b) signature (1,1,2) | `hamilton_path_of_signature_one_one_two` in `Signature.lean` | nothing |
| (c) signature (0,1,1) | `hamilton_path_of_oneHexagon` in `Graph.lean` | nothing |
| (d) Desargues graph | `desargues_path` in `Torus.lean` | nothing |

**Type (b) no longer needs Payan and Sakarovitch.** `GIRTH6.md` cites their theorem on forests in cubic graphs. Here type (b) follows from the argument for type (c). Every vertex lies on two hexagons. Split it into two copies, one for each hexagon, and join the copies by a link (`TwoHex.lean`). The result for links gives at most two cycles through all copies. Shrinking the links again gives a Hamilton cycle, or two cycles that cover X, or one cycle that misses only the two ends of an edge. Each of these gives a Hamilton path.

**What to read to trust it.** The theorem, and the definitions `PotocnikVidali`, `HasSignature`, `eps`, `hexagons`, `honeycomb`, `biGraph` and `desargues`. `check_statement.py` tests `PotocnikVidali` on random Cayley graphs with up to 400 vertices: more than 11,000 graphs of girth 6 (repeats included), all of one of the four types.

## Theorem 3: Hamilton cycles in truncated triangulations

X is a finite connected graph with signature (1,1,2) in which any vertex can be moved to any other by an automorphism. By Potočnik and Vidali, for girth 6 these are the truncations of arc-transitive triangulations of type {3, ℓ}, ℓ ≥ 7, and the hexagons are the truncated triangles.

| theorem in `Orient.lean` | conclusion |
|---|---|
| `hamilton_cycle_of_not_orientable` | if the hexagons cannot be oriented coherently, X has a Hamilton cycle |
| `hamilton_cycle_of_card_hexagons` | if the number of hexagons is 2 modulo 4, X has a Hamilton cycle |

**What to read to trust it.** The two statements, `HasSignature`, and `Orientable` in `Orient.lean`: each hexagon has a cyclic list of its vertices, and no two hexagons run through an edge in the same direction. This is the usual definition of an orientable surface, read on the triangles. Lean does not define surfaces or triangulations. That X is a truncated triangulation, and that its surface is orientable exactly when `Orientable X` holds, is explained in words only.

**The proof.** A two-colouring of the split graph orients the hexagons: run through each doubled edge from colour 1 to colour 2. So without an orientation the split graph is not bipartite, and one cycle is reached. With a two-colouring, `Sign.lean` follows the cycles two steps at a time as a permutation of one colour class. Its sign is the same for every choice of matchings. For the choice of all doubled edges it is an involution with 3n/2 transpositions, so for n ≡ 2 (mod 4) two cycles are impossible. This does not use Euler's formula.

## Theorem 2: one hexagon at each vertex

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

**The Remark on parity** (section 1 of `GIRTH6.md`) is in `Parity.lean`. `IsChoice X F` says that F is a set of edges of X with two edges at every vertex that contains every edge outside the 6-cycles. This is a choice of a perfect matching in every hexagon.

| theorem in `Parity.lean` | conclusion |
|---|---|
| `parity_of_oneHexagon` | if X is bipartite, all choices have the same number of cycles modulo 2 |
| `hamilton_cycle_of_odd_choice` | if some choice has an odd number of cycles, X has a Hamilton cycle |
| `not_connected_of_even_choice` | if X is bipartite and some choice has an even number of cycles, no choice is a single cycle |

**What to read to trust it.** The statements, and one definition, `OneHexagon` in `Graph.lean` (for the Remark also `sixEdges` and `IsChoice`): from every vertex there is a cycle of length 6, and all such cycles use the same edges. Everything else in the statements is mathlib's own.

## The proof

Sections 3 to 6 of `GIRTH6.md` are followed in outline. No gap was found in the written argument.

Notation: n hexagons, b blocks, "links" are the edges outside the hexagons.

The steps of section 6, with the files:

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
| `GraphA.lean`, `Graph.lean` | from the graph to hexagons and links, and Theorem 2 |
| `TwoHex.lean`, `Signature.lean` | two hexagons at each vertex; signatures |
| `Torus.lean` | grids on a torus, the Desargues graph |
| `Sign.lean`, `Orient.lean`, `Parity.lean` | parity of the number of cycles; Theorem 3; the Remark |
| `Main.lean` | the classification as a hypothesis, and Theorem 1 |

## Checks

Lean 4.35.0, mathlib commit `56a005855`. No `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` accepts all files. They were compiled by calling `lean` directly; `lake build` was not run, because the download of prebuilt mathlib is blocked in our environment. No independent expert has reviewed the statements.
