import GirthOther.GirthFour
import GirthOther.Truncation
import Girth6.Main

/-! The corollary for girth 4 and 6, the one truncation with parallel edges, and the conjecture for
longer cycles. -/

open SimpleGraph

namespace GirthOther

universe u

/-- **Corollary of section 1.** Every connected cubic vertex-transitive graph of girth 4 or 6 has a
Hamilton path. Girth 6 rests on the published classification, which is a hypothesis here. -/
theorem path_of_girth_four_or_six (hPV : Girth6.PotocnikVidali.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (X : SimpleGraph V) (hX : X.Connected)
    (hcub : ∀ v, (X.neighborSet v).ncard = 3) (htr : ∀ u v, ∃ φ : X ≃g X, φ u = v)
    (hg : X.girth = 4 ∨ X.girth = 6) : HasHamPath X := by
  rcases hg with hg | hg
  · have h1 : Fintype.card V ≠ 1 := by
      intro h
      have := Fintype.card_le_one_iff_subsingleton.1 h.le
      obtain ⟨v⟩ := hX.nonempty
      obtain ⟨x, y, _, n, _⟩ := nbs hcub v
      exact n (Subsingleton.elim _ _)
    obtain ⟨A, hle, h2, hc⟩ := exists_twoReg (hamiltonian_of_girth_four hX hcub htr hg) h1
    exact path_of_le_two hle hc fun v => (h2 v).le
  · exact Girth6.hamilton_path_of_girth_six hPV X hX hcub htr hg

/-- The triangular prism. It is the truncation of the graph with two vertices and three parallel
edges, which `trunc` does not cover because `Λ` is a simple graph there. -/
def prism : SimpleGraph (Fin 3 × Fin 2) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)
  symm := ⟨by rintro x y (h | h); exacts [Or.inl ⟨h.1.symm, h.2.symm⟩, Or.inr ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨by rintro x (h | h); exacts [h.2 rfl, h.1 rfl]⟩

theorem prism_hamiltonian : prism.IsHamiltonian := by
  refine hamiltonian_of_list (n := 5) (by norm_num)
    ![(0, 0), (1, 0), (2, 0), (2, 1), (1, 1), (0, 1)] (by decide) ?_
  unfold prism; decide

/-- **Conjecture, not proved** (section 4 of `GIRTH_OTHER.md`). Let every vertex of a connected
cubic vertex-transitive graph of girth `2k`, `k ≥ 3`, lie on exactly one `2k`-cycle. If `k` is even
or the graph is not bipartite, then some Hamilton cycle uses all edges outside these cycles. That is
the same as a good choice of one of the two perfect matchings in each `2k`-cycle. -/
def LongCycleConjecture : Prop :=
  ∀ (k : ℕ) (V : Type u) [Finite V] (X : SimpleGraph V), 3 ≤ k → X.Connected →
    (∀ v, (X.neighborSet v).ncard = 3) → (∀ u v, ∃ φ : X ≃g X, φ u = v) → X.girth = 2 * k →
    OneCycle X (2 * k) → (Even k ∨ ¬ X.Colorable 2) →
    ∃ A ≤ X, TwoReg A ∧ A.Connected ∧ ∀ u v, Link X (2 * k) u v → A.Adj u v

/-- The conjecture gives Hamilton cycles. -/
theorem hamiltonian_of_conjecture (h : LongCycleConjecture.{u}) {k : ℕ} {V : Type u} [Fintype V]
    [DecidableEq V] {X : SimpleGraph V} (hk : 3 ≤ k) (hX : X.Connected)
    (hcub : ∀ v, (X.neighborSet v).ncard = 3) (htr : ∀ u v, ∃ φ : X ≃g X, φ u = v)
    (hg : X.girth = 2 * k) (h1 : OneCycle X (2 * k)) (h2 : Even k ∨ ¬ X.Colorable 2) :
    X.IsHamiltonian := by
  obtain ⟨A, hA, ht, hc, -⟩ := h k V X hk hX hcub htr hg h1 h2
  exact ht.hamiltonian hA hc

end GirthOther
