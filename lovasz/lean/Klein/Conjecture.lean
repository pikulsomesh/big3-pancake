import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

/-! **A conjecture. Not proved.** This file only states it. -/

namespace Klein

open Classical in
/-- UNPROVED. A connected graph in which every vertex has at least three neighbours has a spanning
tree `T` for which `1 + adjacency matrix of T` has odd determinant. Checked by computer for all
graphs with at most 7 vertices. With it, the Hamilton path in `Klein.hamilton` would not be
needed when every line has at least three neighbours. -/
def OddTreeConjecture : Prop :=
  ∀ (n : ℕ) (Γ : SimpleGraph (Fin n)), Γ.Connected → (∀ v, 3 ≤ (Γ.neighborSet v).ncard) →
    ∃ T : SimpleGraph (Fin n), T ≤ Γ ∧ T.IsTree ∧
      (1 + T.adjMatrix (ZMod 2)).det ≠ 0

end Klein
