import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-! Two cycles that cover all vertices, and an edge between them, give a Hamilton path. -/

namespace PathTheorem

variable {X : Type*} [Finite X]

/-- In a 2-factor, a path that ends at `u` and visits exactly the component of `u`. -/
lemma exists_path_component {F : SimpleGraph X} (hF : F.IsCycles) (u : X)
    (hu : (F.neighborSet u).Nonempty) :
    ∃ (x : X) (p : F.Walk x u), p.IsPath ∧ ∀ g, g ∈ p.support ↔ F.Reachable u g := by
  obtain ⟨p, hp, hv⟩ := hF.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk u) rfl hu
  refine ⟨_, p.tail, hp.isPath_tail, fun g => ?_⟩
  have h1 : g ∈ p.support ↔ F.Reachable u g := by
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [← h1, SimpleGraph.Walk.support_tail_of_not_nil _ hp.not_nil]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rcases (SimpleGraph.Walk.mem_support_iff _).1 h with rfl | h
    · exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
    · exact h

lemma path_of_two_components [DecidableEq X] {F K : SimpleGraph X} (hF : F.IsCycles) (hFK : F ≤ K)
    (hne : ∀ u, (F.neighborSet u).Nonempty) {u w : X} (huw : K.Adj u w) (hn : ¬ F.Reachable u w)
    (hall : ∀ g, F.Reachable u g ∨ F.Reachable w g) :
    ∃ x y, ∃ p : K.Walk x y, p.IsHamiltonian := by
  obtain ⟨x, p, hp, hp'⟩ := exists_path_component hF u (hne u)
  obtain ⟨y, q, hq, hq'⟩ := exists_path_component hF w (hne w)
  refine ⟨x, y, (p.mapLe hFK).append (.cons huw (q.reverse.mapLe hFK)), ?_⟩
  have hs : ((p.mapLe hFK).append (.cons huw (q.reverse.mapLe hFK))).support
      = p.support ++ q.support.reverse := by
    rw [SimpleGraph.Walk.support_append]
    simp [SimpleGraph.Walk.mapLe]
  apply SimpleGraph.Walk.IsPath.isHamiltonian_of_mem
  · rw [SimpleGraph.Walk.isPath_def, hs, List.nodup_append]
    refine ⟨hp.support_nodup, List.nodup_reverse.2 hq.support_nodup, ?_⟩
    rintro g hg _ hg' rfl
    exact hn (((hp' g).1 hg).trans ((hq' g).1 (List.mem_reverse.1 hg')).symm)
  · intro g
    rw [hs, List.mem_append, List.mem_reverse, hp', hq']
    exact hall g

end PathTheorem
