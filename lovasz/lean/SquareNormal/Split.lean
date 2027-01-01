import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! A spanning tree with a prescribed number of edges from one of two graphs.

If the union of two graphs `P` and `M` on `n` vertices is connected and neither has an isolated vertex,
then there is a spanning tree with exactly `⌈n / 2⌉` edges marked as edges of `P`, such that all other
edges are edges of `M`. -/

namespace SquareNormal
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A maximal forest in a graph without isolated vertices has at least `n / 2` edges. -/
lemma card_le_two_mul {P F : SimpleGraph V} (hP : ∀ v, ∃ w, P.Adj v w)
    (hF : Maximal (fun H ↦ H ≤ P ∧ H.IsAcyclic) F) : Fintype.card V ≤ 2 * F.edgeFinset.card := by
  rw [← F.sum_degrees_eq_twice_card_edges]
  have h1 : ∀ v ∈ (univ : Finset V), 1 ≤ F.degree v := by
    intro v _
    obtain ⟨w, hw⟩ := hP v
    have hr : F.Reachable v w := by
      rw [reachable_eq_of_maximal_isAcyclic F hF]; exact hw.reachable
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact absurd rfl hw.ne
    | cons h _ => exact (F.degree_pos_iff_exists_adj v).2 ⟨_, h⟩
  simpa using Finset.sum_le_sum h1

theorem exists_tree_split {P M : SimpleGraph V} (hc : (P ⊔ M).Connected)
    (hP : ∀ v, ∃ w, P.Adj v w) (hM : ∀ v, ∃ w, M.Adj v w) :
    ∃ T F : SimpleGraph V, T.IsTree ∧ F ≤ T ∧ F ≤ P ∧ T ≤ F ⊔ M ∧
      F.edgeFinset.card = (Fintype.card V + 1) / 2 := by
  obtain ⟨M₁, -, hM₁⟩ := M.exists_maximal_isAcyclic_of_le_isAcyclic bot_le isAcyclic_bot
  have m1 := card_le_two_mul hM hM₁
  obtain ⟨T₀, h1, h2, h3⟩ :=
    hc.exists_isTree_le_of_le_of_isAcyclic (hM₁.prop.1.trans le_sup_right) hM₁.prop.2
  have hFP : T₀ \ M₁ ≤ P := by
    intro u v huv
    rw [sdiff_adj] at huv
    rcases (sup_adj _ _ _ _).1 (h2 huv.1) with h | h
    · exact h
    · exfalso
      have hr : M₁.Reachable u v := by
        rw [reachable_eq_of_maximal_isAcyclic M₁ hM₁]; exact h.reachable
      have hb := isAcyclic_iff_forall_adj_isBridge.1 h3.isAcyclic huv.1
      rw [isBridge_iff] at hb
      refine hb (hr.mono fun x y hxy => ?_)
      rw [deleteEdges_adj]
      refine ⟨h1 hxy, fun he => huv.2 ?_⟩
      rw [Set.mem_singleton_iff] at he
      rw [← mem_edgeSet, ← he]; exact hxy
  have hcard : (T₀ \ M₁).edgeFinset.card + M₁.edgeFinset.card + 1 = Fintype.card V := by
    rw [← h3.card_edgeFinset]
    congr 1
    have hs : M₁.edgeFinset ⊆ T₀.edgeFinset := edgeFinset_mono h1
    have e : (T₀ \ M₁).edgeFinset = T₀.edgeFinset \ M₁.edgeFinset := by
      ext x; simp
    rw [e, Finset.card_sdiff_of_subset hs]
    have := Finset.card_le_card hs
    omega
  obtain ⟨H, hFH, hH⟩ := P.exists_maximal_isAcyclic_of_le_isAcyclic hFP (h3.isAcyclic.anti sdiff_le)
  have m2 := card_le_two_mul hP hH
  obtain ⟨S, hS1, hS2, hS3⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono hFH)
    (n := (Fintype.card V + 1) / 2) (by omega) (by omega)
  have hFH' : fromEdgeSet (S : Set (Sym2 V)) ≤ H := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    have := hS2 (mem_coe.1 huv.1)
    rwa [mem_edgeFinset, mem_edgeSet] at this
  have hFS : (fromEdgeSet (S : Set (Sym2 V))).edgeFinset = S := by
    ext x
    rw [mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := hS2 h
    rw [mem_edgeFinset] at this
    exact H.not_isDiag_of_mem_edgeSet this
  have hconn : (fromEdgeSet (S : Set (Sym2 V)) ⊔ M).Connected := by
    refine h3.connected.mono fun u v huv => ?_
    rw [sup_adj]
    by_cases hm : M₁.Adj u v
    · exact Or.inr (hM₁.prop.1 hm)
    · left
      rw [fromEdgeSet_adj]
      refine ⟨mem_coe.2 (hS1 ?_), huv.ne⟩
      rw [mem_edgeFinset, mem_edgeSet, sdiff_adj]
      exact ⟨huv, hm⟩
  obtain ⟨T, hT1, hT2, hT3⟩ :=
    hconn.exists_isTree_le_of_le_of_isAcyclic le_sup_left (hH.prop.2.anti hFH')
  refine ⟨T, _, hT3, hT1, hFH'.trans hH.prop.1, hT2, ?_⟩
  rw [← hS3]
  convert congrArg Finset.card hFS

end SquareNormal
