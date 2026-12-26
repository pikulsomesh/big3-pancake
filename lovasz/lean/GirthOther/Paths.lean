import GirthOther.Switch
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Hamilton cycles and paths as connected spanning subgraphs with few edges at each vertex. -/

open SimpleGraph

namespace GirthOther

variable {V : Type*} {X : SimpleGraph V}

/-- The graph has a Hamilton path. -/
def HasHamPath [DecidableEq V] (X : SimpleGraph V) : Prop :=
  ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian

/-- The edges of a walk that visits everything form a connected graph. -/
lemma walk_connected {a b : V} (p : X.Walk a b) (h : ∀ v, v ∈ p.support) :
    p.toSubgraph.spanningCoe.Connected := by
  have : Nonempty V := ⟨a⟩
  have key : ∀ i, i ≤ p.length → p.toSubgraph.spanningCoe.Reachable a (p.getVert i) := by
    intro i
    induction i with
    | zero => intro _; rw [Walk.getVert_zero]
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans (Adj.reachable ?_)
      exact p.toSubgraph_adj_getVert (by omega)
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (h u)
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 (h v)
  exact (key i hi).symm.trans (key j hj)

lemma spanningCoe_le (H : X.Subgraph) : H.spanningCoe ≤ X := fun _ _ h => H.adj_sub h

/-- A Hamilton cycle as a connected 2-factor. -/
lemma exists_twoReg [Fintype V] [DecidableEq V] (h : X.IsHamiltonian)
    (h1 : Fintype.card V ≠ 1) : ∃ A, A ≤ X ∧ TwoReg A ∧ A.Connected := by
  obtain ⟨a, p, hp⟩ := h h1
  refine ⟨p.toSubgraph.spanningCoe, spanningCoe_le _, fun v => ?_,
    walk_connected p hp.mem_support⟩
  exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support v)

/-- A Hamilton path as a connected spanning subgraph with at most two edges at each vertex, and
exactly two except at two ends. -/
lemma exists_twoEnds [Fintype V] [DecidableEq V] (h : HasHamPath X) : ∃ A, A ≤ X ∧ A.Connected ∧
    (∀ v, (A.neighborSet v).ncard ≤ 2) ∧ ∃ s e, ∀ v, v ≠ s → v ≠ e → (A.neighborSet v).ncard = 2 := by
  obtain ⟨a, b, p, hp⟩ := h
  have hin : ∀ v, v ≠ a → v ≠ b → (p.toSubgraph.spanningCoe.neighborSet v).ncard = 2 := by
    intro v h1 h2
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (hp.mem_support v)
    refine hp.isPath.ncard_neighborSet_toSubgraph_internal_eq_two ?_ ?_
    · rintro rfl; exact h1 p.getVert_zero
    · refine lt_of_le_of_ne hi ?_
      rintro rfl; exact h2 p.getVert_length
  refine ⟨p.toSubgraph.spanningCoe, spanningCoe_le _, walk_connected p hp.mem_support,
    fun v => ?_, a, b, hin⟩
  by_cases hn : p.Nil
  · have : p.toSubgraph.spanningCoe.neighborSet v ⊆ {b} := by
      intro w hw
      cases p with
      | nil =>
        have h2 : (Subgraph.neighborSet (Walk.nil : X.Walk a a).toSubgraph v) = ∅ := by simp
        have : w ∈ Subgraph.neighborSet (Walk.nil : X.Walk a a).toSubgraph v := hw
        rw [h2] at this; exact absurd this id
      | cons h q => exact absurd hn Walk.not_nil_cons
    exact (Set.ncard_le_ncard this (Set.toFinite _)).trans (by rw [Set.ncard_singleton]; omega)
  by_cases h1 : v = a
  · subst h1
    have : p.toSubgraph.spanningCoe.neighborSet v = {p.snd} :=
      hp.isPath.neighborSet_toSubgraph_startpoint hn
    rw [this, Set.ncard_singleton]; omega
  by_cases h2 : v = b
  · subst h2
    have : p.toSubgraph.spanningCoe.neighborSet v = {p.penultimate} :=
      hp.isPath.neighborSet_toSubgraph_endpoint hn
    rw [this, Set.ncard_singleton]; omega
  exact (hin v h1 h2).le

/-- A connected graph with at most two edges at each vertex has a Hamilton path. -/
theorem path_of_le_two [Fintype V] [DecidableEq V] {A : SimpleGraph V} (hle : A ≤ X)
    (hc : A.Connected) (h2 : ∀ v, (A.neighborSet v).ncard ≤ 2) : HasHamPath X := by
  by_cases hreg : TwoReg A
  · obtain ⟨v⟩ := hc.nonempty
    obtain ⟨p, hp⟩ := Girth6.ham_cycle hle hreg.isCycles hreg.nonempty v
      fun w => hc.preconnected v w
    obtain ⟨h1, h3⟩ := Girth6.tail_support hp.isCycle
    exact ⟨_, _, p.tail, fun w => List.count_eq_one_of_mem h1 ((h3 w).2 (hp.mem_support w))⟩
  unfold TwoReg at hreg; push Not at hreg
  obtain ⟨a, ha⟩ := hreg
  have ha' : (A.neighborSet a).ncard ≤ 1 := by have := h2 a; omega
  -- a longest path that starts at `a`
  obtain ⟨n, b, p, hp, hn, hmax⟩ : ∃ n b, ∃ p : A.Walk a b, p.IsPath ∧ p.length = n ∧
      ∀ c, ∀ q : A.Walk a c, q.IsPath → q.length ≠ n + 1 := by
    by_contra hcon
    push Not at hcon
    have : ∀ n, ∃ b, ∃ p : A.Walk a b, p.IsPath ∧ p.length = n := by
      intro n
      induction n with
      | zero => exact ⟨a, .nil, .nil, rfl⟩
      | succ n ih =>
        obtain ⟨b, p, hp, hn⟩ := ih
        obtain ⟨c, q, h1, h2⟩ := hcon n b p hp hn
        exact ⟨c, q, h1, h2⟩
    obtain ⟨b, p, hp, hn⟩ := this (Fintype.card V)
    exact absurd hp.length_lt (by omega)
  have hadj : ∀ i, i < p.length → A.Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i hi => p.adj_getVert_succ hi
  have hclosed : ∀ u ∈ p.support, ∀ t, A.Adj u t → t ∈ p.support := by
    intro u hu t ht
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hu
    by_cases hil : i = p.length
    · subst hil
      rw [p.getVert_length] at ht
      by_contra hnot
      exact hmax t (p.concat ht) (hp.concat hnot ht) (by rw [Walk.length_concat, hn])
    have a1 := hadj i (by omega)
    by_cases hi0 : i = 0
    · subst hi0
      rw [p.getVert_zero] at a1 ht
      have : t = p.getVert (0 + 1) := Set.ncard_le_one (Set.toFinite _) |>.1 ha' _ ht _ a1
      rw [this]; exact p.getVert_mem_support _
    · have a0 := hadj (i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at a0
      have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h => by
        have := hp.getVert_injOn (by simp only [Set.mem_setOf_eq]; omega)
          (by simp only [Set.mem_setOf_eq]; omega) h
        omega
      have hs : ({p.getVert (i - 1), p.getVert (i + 1)} : Set V) ⊆ A.neighborSet (p.getVert i) := by
        rintro _ (rfl | rfl); exacts [a0.symm, a1]
      have := Set.eq_of_subset_of_ncard_le hs (by rw [Set.ncard_pair hne]; exact h2 _)
        (Set.toFinite _)
      have ht' : t ∈ A.neighborSet (p.getVert i) := ht
      rw [← this] at ht'
      rcases ht' with rfl | rfl <;> exact p.getVert_mem_support _
  have hall : ∀ v, v ∈ p.support := by
    intro v
    obtain ⟨q⟩ := hc.preconnected a v
    have : ∀ u, A.Walk u v → u ∈ p.support → v ∈ p.support := by
      intro u q
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih q (hclosed _ hu _ h)
    exact this a q p.start_mem_support
  refine ⟨a, b, p.mapLe hle, fun v => ?_⟩
  have hs : (p.mapLe hle).support = p.support := by simp [Walk.mapLe]
  rw [hs]
  exact List.count_eq_one_of_mem hp.support_nodup (hall v)

end GirthOther
