import Dense.TreeIface

/-! The statement on almost exact sets that the tree side needs, with explicit numbers. -/

namespace DenseSharp

open Dense ManyNeighbours
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G]

/-- Almost exact sets are near exact ones (`m` is the number of lines at a point). -/
def ExactSharp [Fintype G] (a b : G) (D : Subgroup G) (m : ℕ) : Prop :=
  ∀ Z : Finset (G ⧸ D), 50000 * (badL a b D Z).card ≤ m * m →
    10000 * Z.card ≤ 30001 * m → 5998 * m ≤ 1000 * Fintype.card (G ⧸ D) →
    10000 * Fintype.card (G ⧸ D) ≤ 90003 * m →
    ∃ Z' : Finset (G ⧸ D), badL a b D Z' = ∅ ∧ 2000 * (Z' \ Z).card ≤ m

end DenseSharp
