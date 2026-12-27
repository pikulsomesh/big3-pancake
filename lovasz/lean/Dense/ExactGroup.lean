import Dense.ExactSet
import ManyNeighbours.Group
import ShortChains.Triangle

/-! Almost exact sets are near exact ones, for the points and hexagons of a group. -/

namespace Dense

open HardCase OddOrders ShortChains ManyNeighbours
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- `G` permutes the hexagons with their points. -/
lemma smul_trh (g : G) (h : Hx a b) (p : G ⧸ D) :
    g • p ∈ trh a b D (g • h) ↔ p ∈ trh a b D h := by
  have key : ∀ (g : G) (h : Hx a b) (p : G ⧸ D), p ∈ trh a b D h → g • p ∈ trh a b D (g • h) := by
    intro g h p hp
    obtain ⟨y, rfl, rfl⟩ := mem_trh.1 hp
    exact mem_trh.2 ⟨g * y, rfl, rfl⟩
  refine ⟨fun hp => ?_, key g h p⟩
  have := key g⁻¹ _ _ hp
  rwa [inv_smul_smul, inv_smul_smul] at this

/-- The hexagons are a system of lines. -/
theorem lines (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D) :
    Lines (trh a b D) (orderOf (c * b)) := by
  refine ⟨fun h => ?_, fun h1 h2 h3 h4 h5 => ?_, fun p => ?_⟩
  · obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
    exact (congrArg Finset.card (trh_hx H e)).trans (H.tri_card e)
  · exact T h1 (mem_trh.1 h2) (mem_trh.1 h3) (mem_trh.1 h4) (mem_trh.1 h5)
  · convert deg_hx H xb xc p

/-- **Almost exact sets are near exact ones**: if all but `m² / 10²³` hexagons have exactly one point
in `Z`, then some `Z'` close to `Z` has exactly one point on every hexagon. -/
theorem exact_near (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
    (Z : Finset (G ⧸ D))
    (hZ : 10 ^ 23 * (Finset.univ.filter fun h : Hx a b =>
      ((trh a b D h).filter fun p => p ∈ Z).card ≠ 1).card ≤ orderOf (c * b) * orderOf (c * b))
    (hn : 100 * Z.card ≤ 301 * orderOf (c * b))
    (hv0 : 590 * orderOf (c * b) ≤ 100 * Fintype.card (G ⧸ D))
    (hv : 100 * Fintype.card (G ⧸ D) ≤ 901 * orderOf (c * b)) :
    ∃ Z' : Finset (G ⧸ D),
      (Finset.univ.filter fun h : Hx a b => ((trh a b D h).filter fun p => p ∈ Z').card ≠ 1) = ∅ ∧
      10 ^ 23 * (symmDiff Z' Z).card ≤ 25 * orderOf (c * b) := by
  obtain ⟨Z', h1, h2⟩ := (lines H xb xc T).exact_set smul_trh Z (by unfold bad; convert hZ) hn hv0 hv
  refine ⟨Z', ?_, by convert h2⟩
  unfold bad at h1; convert h1

end Dense
