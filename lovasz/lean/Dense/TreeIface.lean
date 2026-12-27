import ManyNeighbours.Group
import Dense.Defs

/-! The statement on almost exact sets that the tree side needs. -/

namespace Dense

open ManyNeighbours
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G]

/-- the lines without exactly one point in `Z` -/
noncomputable def badL [Fintype G] (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) :
    Finset (Hx a b) :=
  Finset.univ.filter fun h => ((trh a b D h).filter fun p => p ∈ Z).card ≠ 1

/-- Almost exact sets are near exact ones (`m` is the number of lines at a point). -/
def ExactSet [Fintype G] (a b : G) (D : Subgroup G) (m : ℕ) : Prop :=
  ∀ Z : Finset (G ⧸ D), 10 ^ 23 * (badL a b D Z).card ≤ m * m →
    100 * Z.card ≤ 301 * m → 590 * m ≤ 100 * Fintype.card (G ⧸ D) →
    100 * Fintype.card (G ⧸ D) ≤ 901 * m →
    ∃ Z' : Finset (G ⧸ D), badL a b D Z' = ∅ ∧ 1000 * (Z' \ Z).card ≤ m

end Dense
