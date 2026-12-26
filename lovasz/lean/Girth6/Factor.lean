import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic

/-! Hamilton cycles and paths from a 2-factor with one or two cycles. -/

open SimpleGraph

namespace Girth6

variable {V : Type*} [Fintype V] [DecidableEq V] {X A : SimpleGraph V}

/-- A cycle through all vertices of a component of a 2-factor. -/
lemma comp_cycle (hle : A ≤ X) (hc : A.IsCycles) (hne : ∀ v, (A.neighborSet v).Nonempty) (v : V) :
    ∃ p : X.Walk v v, p.IsCycle ∧ ∀ w, w ∈ p.support ↔ A.Reachable v w := by
  obtain ⟨p, hp, hv⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := A.connectedComponentMk v) rfl (hne v)
  refine ⟨p.mapLe hle, hp.mapLe hle, fun w => ?_⟩
  have hs : (p.mapLe hle).support = p.support := by simp [Walk.mapLe]
  rw [hs, ← Walk.mem_verts_toSubgraph, hv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- A connected 2-factor is a Hamilton cycle. -/
theorem ham_cycle (hle : A ≤ X) (hc : A.IsCycles) (hne : ∀ v, (A.neighborSet v).Nonempty) (v : V)
    (h : ∀ w, A.Reachable v w) : ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨p, hp, hs⟩ := comp_cycle hle hc hne v
  refine ⟨p, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨hp, fun g => ?_⟩
  apply List.count_eq_one_of_mem hp.support_nodup
  have := (hs g).2 (h g)
  rw [Walk.mem_support_iff] at this
  rcases this with rfl | h
  · exact Walk.end_mem_tail_support hp.not_nil
  · exact h

/-- The path that remains when the first edge of a cycle is removed. -/
lemma tail_support {v : V} {p : X.Walk v v} (hp : p.IsCycle) :
    p.tail.support.Nodup ∧ ∀ w, w ∈ p.tail.support ↔ w ∈ p.support := by
  have h1 : p.tail.support = p.support.tail := Walk.support_tail_of_not_nil p hp.not_nil
  rw [h1]
  refine ⟨hp.support_nodup, fun w => ⟨List.mem_of_mem_tail, fun h => ?_⟩⟩
  rw [Walk.mem_support_iff] at h
  rcases h with rfl | h
  · exact Walk.end_mem_tail_support hp.not_nil
  · exact h

/-- Two cycles that cover a connected graph give a Hamilton path. -/
theorem ham_path (hle : A ≤ X) (hc : A.IsCycles) (hne : ∀ v, (A.neighborSet v).Nonempty)
    {v w : V} (hvw : ¬ A.Reachable v w) (h : ∀ x, A.Reachable v x ∨ A.Reachable w x)
    (hX : X.Connected) : ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian := by
  -- an edge between the two cycles
  have hedge : ∃ x y, X.Adj x y ∧ A.Reachable v x ∧ A.Reachable w y := by
    obtain ⟨q⟩ := hX.preconnected v w
    have key : ∀ a b : V, X.Walk a b → A.Reachable v a → A.Reachable w b →
        ∃ x y, X.Adj x y ∧ A.Reachable v x ∧ A.Reachable w y := by
      intro a b q
      induction q with
      | nil => exact fun ha hb => absurd (ha.trans hb.symm) hvw
      | @cons a c b hadj _ ih =>
        intro ha hb
        rcases h c with hc | hc
        · exact ih hc hb
        · exact ⟨a, c, hadj, ha, hc⟩
    exact key v w q (Reachable.refl v) (Reachable.refl w)
  obtain ⟨x, y, hxy, hx, hy⟩ := hedge
  obtain ⟨p, hp, hps⟩ := comp_cycle hle hc hne x
  obtain ⟨q, hq, hqs⟩ := comp_cycle hle hc hne y
  obtain ⟨p1, p2⟩ := tail_support hp
  obtain ⟨q1, q2⟩ := tail_support hq
  refine ⟨_, _, p.tail.append (Walk.cons hxy q.tail.reverse), fun z => ?_⟩
  have hsup : (p.tail.append (Walk.cons hxy q.tail.reverse)).support
      = p.tail.support ++ q.tail.support.reverse := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
  rw [hsup, List.count_append, List.count_reverse]
  rcases h z with hz | hz
  · have a1 : z ∈ p.tail.support := (p2 z).2 ((hps z).2 (hx.symm.trans hz))
    have a2 : z ∉ q.tail.support := fun h' =>
      hvw (hz.trans (((hqs z).1 ((q2 z).1 h')).symm.trans hy.symm))
    rw [List.count_eq_one_of_mem p1 a1, List.count_eq_zero_of_not_mem a2]
  · have a1 : z ∈ q.tail.support := (q2 z).2 ((hqs z).2 (hy.symm.trans hz))
    have a2 : z ∉ p.tail.support := fun h' =>
      hvw (hx.trans (((hps z).1 ((p2 z).1 h')).trans hz.symm))
    rw [List.count_eq_one_of_mem q1 a1, List.count_eq_zero_of_not_mem a2]

end Girth6
