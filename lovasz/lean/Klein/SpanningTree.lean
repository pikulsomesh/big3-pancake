import Klein.Main
import OddTree.Main

/-! From a spanning tree of the graph of lines, as a graph, to the data in `Klein.Tree`. -/

set_option linter.unusedSectionVars false

namespace Klein
open SimpleGraph Finset
open scoped Classical

universe u

section graph
variable {V : Type*} [Fintype V] {T : SimpleGraph V} {N : ℕ} {s t : ℕ → V}

/-- `s i, t i` for `i < N` lists the edges of `T`, each once. -/
structure Lists (T : SimpleGraph V) (N : ℕ) (s t : ℕ → V) : Prop where
  adj : ∀ i < N, T.Adj (s i) (t i)
  inj : ∀ i < N, ∀ j < N, s(s i, t i) = s(s j, t j) → i = j
  surj : ∀ u v, T.Adj u v → ∃ i < N, s(s i, t i) = s(u, v)

lemma exists_lists [Nonempty V] (T : SimpleGraph V) : ∃ N s t, Lists T N s t := by
  let e := Finite.equivFin T.edgeSet
  have h : ∀ i : ℕ, ∃ p : V × V, ∀ h : i < Nat.card T.edgeSet, s(p.1, p.2) = (e.symm ⟨i, h⟩ : Sym2 V) := by
    intro i
    by_cases hi : i < Nat.card T.edgeSet
    · obtain ⟨⟨x, y⟩, hp⟩ := Quot.exists_rep (e.symm ⟨i, hi⟩ : Sym2 V)
      exact ⟨(x, y), fun _ => hp⟩
    · exact ⟨(Classical.arbitrary V, Classical.arbitrary V), fun h => absurd h hi⟩
  choose p hp using h
  refine ⟨Nat.card T.edgeSet, fun i => (p i).1, fun i => (p i).2, ?_, ?_, ?_⟩
  · intro i hi
    rw [← mem_edgeSet, hp i hi]; exact (e.symm ⟨i, hi⟩).2
  · intro i hi j hj h
    rw [hp i hi, hp j hj] at h
    exact Fin.mk.inj_iff.1 (e.symm.injective (Subtype.ext h))
  · intro u v h
    refine ⟨e ⟨s(u, v), h⟩, (e _).2, ?_⟩
    rw [hp _ (e _).2, Fin.eta, e.symm_apply_apply]

variable (h : Lists T N s t)
include h

lemma Lists.sum (F : V → ZMod 2) (p : V) :
    ∑ i ∈ range N, ((if s i = p then F (t i) else 0) + if t i = p then F (s i) else 0) =
    ∑ v, if T.Adj p v then F v else 0 := by
  have e1 : ∀ i ∈ range N, ((if s i = p then F (t i) else 0) + if t i = p then F (s i) else 0) =
      ∑ v, if s(s i, t i) = s(p, v) then F v else 0 := by
    intro i hi
    have hne := (h.adj i (mem_range.1 hi)).ne
    by_cases h1 : s i = p
    · have h2 : t i ≠ p := fun h2 => hne (h1.trans h2.symm)
      rw [sum_eq_single (t i)]
      · simp [h1, h2]
      · intro v _ hv
        refine ite_eq_right ?_
        rw [Sym2.eq_iff]; rintro (⟨-, a⟩ | ⟨-, a⟩)
        exacts [hv a.symm, h2 a]
      · simp
    · by_cases h2 : t i = p
      · rw [sum_eq_single (s i)]
        · simp [h1, h2, Sym2.eq_swap]
        · intro v _ hv
          refine ite_eq_right ?_
          rw [Sym2.eq_iff]; rintro (⟨a, -⟩ | ⟨a, -⟩)
          exacts [h1 a, hv a.symm]
        · simp
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
        refine (sum_eq_zero fun v _ => ite_eq_right ?_).symm
        rw [Sym2.eq_iff]; rintro (⟨a, -⟩ | ⟨-, a⟩)
        exacts [h1 a, h2 a]
  rw [sum_congr rfl e1, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : T.Adj p v
  · obtain ⟨i, hi, hs⟩ := h.surj p v hv
    rw [ite_eq_left hv, sum_eq_single_of_mem i (mem_range.2 hi), ite_eq_left hs]
    intro j hj hji
    exact ite_eq_right fun hs' => hji (h.inj j (mem_range.1 hj) i hi (hs'.trans hs.symm))
  · rw [ite_eq_right hv]
    refine sum_eq_zero fun i hi => ite_eq_right fun hs => hv ?_
    rw [← mem_edgeSet, ← hs]; exact h.adj i (mem_range.1 hi)

/-- In a forest, weights on the edges with sum zero at every vertex are zero. -/
lemma Lists.acyclic (hT : T.IsAcyclic) (δ : ℕ → ZMod 2)
    (hδ : ∀ p, ∑ i ∈ range N, ((if s i = p then δ i else 0) + if t i = p then δ i else 0) = 0) :
    ∀ i < N, δ i = 0 := by
  intro i hi
  have hb := OddTree.not_reach hT (h.adj i hi)
  set T' := T.deleteEdges {s(s i, t i)} with hT'
  have h0 : ∑ p with T'.Reachable (s i) p,
      ∑ j ∈ range N, ((if s j = p then δ j else 0) + if t j = p then δ j else 0) = 0 :=
    sum_eq_zero fun p _ => hδ p
  rw [sum_comm, sum_eq_single_of_mem i (mem_range.2 hi)] at h0
  · rw [sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (by simp), ite_eq_right (by simpa using hb),
      add_zero] at h0
    exact h0
  · intro j hj hji
    have hj := mem_range.1 hj
    have ha : T'.Adj (s j) (t j) := by
      simp only [hT', deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨h.adj j hj, fun a => hji (h.inj j hj i hi a)⟩
    have hr : T'.Reachable (s i) (s j) ↔ T'.Reachable (s i) (t j) :=
      ⟨fun a => a.trans ha.reachable, fun a => a.trans ha.symm.reachable⟩
    rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
    simp only [mem_filter, mem_univ, true_and, hr]
    exact two _

end graph

variable {G : Type u} [Group G] {a b c : G} {r : ℕ}

lemma Setup.tree_of_graph [Fintype G] (H : Setup a b c r) {T : SimpleGraph (Line b c)}
    (hle : T ≤ lineGraph a b c) (hT : T.IsTree) (hN : OddTree.NS T) :
    ∃ (I : Finset ℕ) (g : ℕ → G), Tree a b c I g := by
  have : Nonempty (Line b c) := ⟨((1 : G) : Line b c)⟩
  obtain ⟨N, s, t, h⟩ := exists_lists T
  have h1 : ∀ i, ∃ g : G, i < N → (g : Line b c) = s i ∧ ((g * a : G) : Line b c) = t i := by
    intro i
    by_cases hi : i < N
    · obtain ⟨g, hg⟩ := H.adj (hle (h.adj i hi)); exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose g hg using h1
  refine ⟨range N, g, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj e
    have hi := mem_range.1 hi; have hj := mem_range.1 hj
    rw [(hg i hi).1, (hg i hi).2, (hg j hj).1, (hg j hj).2] at e
    exact h.inj i hi j hj (Sym2.eq_iff.2 e)
  · intro δ e i hi
    refine h.acyclic hT.2 δ (fun p => ?_) i (mem_range.1 hi)
    refine (sum_congr rfl fun i hi => ?_).trans (e p)
    have hi := mem_range.1 hi
    rw [(hg i hi).1, (hg i hi).2]; congr
  · intro x e
    refine fun p => congrFun (hN x fun p => ?_) p
    have : x p = ∑ v, if T.Adj p v then x v else 0 := by
      rw [← h.sum x p]
      refine (e p).trans (sum_congr rfl fun i hi => ?_)
      have hi := mem_range.1 hi
      rw [(hg i hi).1, (hg i hi).2]; congr
    rw [OddTree.L, ← this, two]
  · intro x e p q
    obtain ⟨w⟩ := hT.1.preconnected p q
    induction w with
    | nil => rfl
    | cons k _ ih =>
      refine Eq.trans ?_ ih
      obtain ⟨i, hi, hs⟩ := h.surj _ _ k
      have := e i (mem_range.2 hi)
      rw [(hg i hi).1, (hg i hi).2] at this
      rcases Sym2.eq_iff.1 hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2, this]
      · rw [← e1, ← e2, this]

end Klein
