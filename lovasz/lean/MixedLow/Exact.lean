import MixedLow.Round

/-! The two ends, for the points `gD` and the hexagons of the group: the error of `Z` is at most
`m² / 300`. -/

namespace MixedLow

open Dense HardCase OddOrders ShortChains ManyNeighbours ChainsInt
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **Few points.** If the error of a set `Z` is at most `m² / 300` and `0 < v < 3.6 m`, then the
points have an invariant colouring with 3 colours, with one point of each colour on every line. -/
theorem coloured {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
    {pts : L → Finset P} {m : ℕ} {G : Type*} [Group G] [Fintype G] [MulAction G P] [MulAction G L]
    (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)
    [MulAction.IsPretransitive G L] [MulAction.IsPretransitive G P] (A : Lines pts m)
    (hm : 0 < m) (hv0 : 0 < Fintype.card P) (hv : 5 * Fintype.card P < 18 * m) (Z : Finset P)
    (hZ : 300 * err pts Z ≤ m * m) : Coloured G pts := by
  obtain ⟨F, h3, hF, he⟩ := lemmaF hG A hm Z hZ
  have h4 := neg_le_exc F Z
  have h5 : neg F = ∅ := by
    by_contra hne
    have := neg_many A hm h3 hF (Finset.nonempty_iff_ne_empty.2 hne)
    omega
  refine coloured_of_exact hG A hm hv0 hv (fun p => (h3 p).resolve_left fun h => ?_) hF
  have : p ∈ neg F := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  rw [h5] at this; simp at this

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- If `m` is odd, `v < 3.6 m` and `300 · err Z ≤ m²` for some set `Z` of points, then there is no
mixed closed chain of 3 hexagons. -/
theorem no_mixed (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
    (hodd : Odd (orderOf (c * b))) (h3 : (a * b) ^ 3 = 1)
    (hv : 5 * Fintype.card (G ⧸ D) < 18 * orderOf (c * b)) (Z : Finset (G ⧸ D))
    (hZ : 300 * err (trh a b D) Z ≤ orderOf (c * b) * orderOf (c * b)) (x : ℤ) :
    ¬ Mixed a b c x := by
  rintro ⟨y, hy⟩
  have := signs_of_coloured H hodd h3
    (coloured smul_trh (lines H xb xc T) (orderOf_pos _) Fintype.card_pos hv Z hZ)
    (θ₁ := x) (θ₂ := x) (θ₃ := y) (e₁ := -1) (e₂ := 1) (e₃ := 1)
    (by simpa only [zpow_neg, zpow_one, MixedWith] using hy)
  omega

/-- Let `v ≤ 9.005 m` and `300 · err Z ≤ m²`. Then there are no two different points `p, q` on a
common hexagon with more than `m/51` hexagons at `p` whose two other points are not in `Z`, and more
than `m/51` such hexagons at `q`. -/
theorem thin_end (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
    (hv : 1000 * Fintype.card (G ⧸ D) ≤ 9005 * orderOf (c * b)) (Z : Finset (G ⧸ D))
    (hZ : 300 * err (trh a b D) Z ≤ orderOf (c * b) * orderOf (c * b))
    {h₀ : ManyNeighbours.Hx a b} {p q : G ⧸ D} (hpq : p ≠ q) (hp : p ∈ trh a b D h₀)
    (hq : q ∈ trh a b D h₀)
    (h1 : orderOf (c * b) < 51 * (Finset.univ.filter fun h : ManyNeighbours.Hx a b =>
      p ∈ trh a b D h ∧ ∀ s ∈ trh a b D h, s ≠ p → s ∉ Z).card)
    (h2 : orderOf (c * b) < 51 * (Finset.univ.filter fun h : ManyNeighbours.Hx a b =>
      q ∈ trh a b D h ∧ ∀ s ∈ trh a b D h, s ≠ q → s ∉ Z).card) : False :=
  no_two_thin smul_trh (lines H xb xc T) (orderOf_pos _) hv Z hZ hpq hp hq (by convert h1)
    (by convert h2)

end MixedLow
