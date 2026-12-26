import Girth6.GraphA

/-! Cubic vertex-transitive graphs in which every vertex lies on exactly one 6-cycle. -/

open Finset SimpleGraph

namespace Girth6

variable {V : Type*}

/-- Every vertex lies on exactly one 6-cycle: there is a closed walk of length 6 that is a cycle,
and every other one from the same vertex uses the same edges. -/
def OneHexagon (X : SimpleGraph V) : Prop :=
  ∀ v, ∃ w : X.Walk v v, w.IsCycle ∧ w.length = 6 ∧
    ∀ w' : X.Walk v v, w'.IsCycle → w'.length = 6 → ∀ e, e ∈ w'.edges ↔ e ∈ w.edges

/-- The conclusion carries over along an isomorphism. -/
lemma Concl.of_iso {V W : Type*} [DecidableEq V] [DecidableEq W] {X : SimpleGraph V}
    {Y : SimpleGraph W} (e : X ≃g Y) (h : Concl X) : Concl Y := by
  have hb : Function.Bijective e.toHom := e.bijective
  have hc : (∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle) →
      ∃ v, ∃ p : Y.Walk v v, p.IsHamiltonianCycle := by
    rintro ⟨v, p, hp⟩
    exact ⟨_, p.map e.toHom, hp.map hb⟩
  refine ⟨fun h' => hc (h.cycle fun h'' => h' ?_), ?_, ?_⟩
  · exact ⟨h''.some.comp e.symm.toHom⟩
  · rcases h.two with h' | ⟨v, w, p, q, hp, hq, hpq⟩
    · exact Or.inl (hc h')
    · refine Or.inr ⟨_, _, p.map e.toHom, q.map e.toHom, hp.map hb.1, hq.map hb.1, fun x => ?_⟩
      obtain ⟨x, rfl⟩ := hb.2 x
      rw [Walk.support_map, Walk.support_map, List.mem_map_of_injective hb.1,
        List.mem_map_of_injective hb.1]
      exact hpq x
  · obtain ⟨a, b, p, hp⟩ := h.path
    exact ⟨_, _, p.map e.toHom, (Walk.isHamiltonian_map hb).2 hp⟩

theorem oneHexagon [Fintype V] [DecidableEq V] (X : SimpleGraph V) (hconn : X.Connected)
    (hcubic : ∀ v, (X.neighborSet v).ncard = 3) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v)
    (hhex : OneHexagon X) : Concl X := by
  classical
  choose w hw hl hu using hhex
  let HE : V → Set (Sym2 V) := fun v => {e | e ∈ (w v).edges}
  have huniq : ∀ v (w' : X.Walk v v), w'.IsCycle → w'.length = 6 → ∀ e, e ∈ w'.edges ↔ e ∈ HE v :=
    hu
  have L1 : ∀ v y, y ∈ (w v).support → HE y = HE v := by
    intro v y hy
    ext e
    rw [← huniq y ((w v).rotate y hy) ((hw v).rotate hy) (by rw [Walk.length_rotate, hl])]
    exact (Walk.rotate_edges _ _ hy).mem_iff
  let H := Set.range HE
  haveI : Fintype H := Fintype.ofFinite _
  let rep : H → V := fun h => h.2.choose
  have hrep : ∀ h, HE (rep h) = h.1 := fun h => h.2.choose_spec
  let pos : H × Fin 6 → V := fun x => (w (rep x.1)).getVert x.2.val
  have hpos : ∀ x, HE (pos x) = x.1.1 := fun x =>
    (L1 _ _ (Walk.getVert_mem_support _ _)).trans (hrep _)
  have hsucc : ∀ (h : H) (i : Fin 6), pos (h, i + 1) = (w (rep h)).getVert (i.val + 1) := by
    intro h i
    have e0 : (w (rep h)).getVert 6 = (w (rep h)).getVert 0 := by
      rw [← hl (rep h), Walk.getVert_length, Walk.getVert_zero]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact e0.symm
  have hedge : ∀ (h : H) x y, s(x, y) ∈ h.1 ↔ ∃ i : Fin 6, s(pos (h, i), pos (h, i + 1)) = s(x, y) := by
    intro h x y
    rw [← hrep h]
    change s(x, y) ∈ (w (rep h)).edges ↔ _
    rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff, hl]
    constructor
    · rintro ⟨i, h1, h2⟩
      exact ⟨⟨i, h2⟩, by rw [hsucc]; exact h1⟩
    · rintro ⟨i, h1⟩
      exact ⟨i.val, by rw [hsucc] at h1; exact h1, i.2⟩
  have hinj : Function.Injective pos := by
    rintro ⟨h, i⟩ ⟨h', i'⟩ hx
    have h1 : h = h' := Subtype.ext (by rw [← hpos (h, i), hx, hpos])
    subst h1
    have h2 := (hw (rep h)).getVert_injOn' (x₁ := i.val) (x₂ := i'.val)
      (by have := i.2; have := hl (rep h); simp only [Set.mem_setOf_eq]; omega)
      (by have := i'.2; have := hl (rep h); simp only [Set.mem_setOf_eq]; omega) hx
    rw [Fin.ext h2]
  have hsurj : Function.Surjective pos := by
    intro v
    let h : H := ⟨HE v, v, rfl⟩
    have h1 : ∃ y, s(v, y) ∈ HE v := by
      have : (w v).edges ≠ [] := fun h0 => by
        have := (w v).length_edges; rw [h0, hl] at this; simp at this
      refine ⟨(w v).snd, ?_⟩
      have h2 := Walk.toSubgraph_adj_snd (w v) (hw v).not_nil
      exact (Walk.mem_edges_toSubgraph _).1 h2
    obtain ⟨y, hy⟩ := h1
    obtain ⟨i, hi⟩ := (hedge h v y).1 hy
    rw [Sym2.eq_iff] at hi
    rcases hi with hi | hi
    · exact ⟨_, hi.1⟩
    · exact ⟨_, hi.2⟩
  let ee : H × Fin 6 ≃ V := Equiv.ofBijective pos ⟨hinj, hsurj⟩
  -- neighbours on the hexagon
  have hnb : ∀ x y, nb x y ↔ s(pos x, pos y) ∈ HE (pos x) := by
    rintro ⟨h, i⟩ ⟨h', i'⟩
    rw [hpos, hedge]
    constructor
    · rintro ⟨h1, h2⟩
      simp only at h1 h2
      subst h1
      rcases h2 with h2 | h2
      · exact ⟨i, by rw [h2]⟩
      · exact ⟨i', by rw [h2]; exact Sym2.eq_swap⟩
    · rintro ⟨k, hk⟩
      rw [Sym2.eq_iff] at hk
      rcases hk with ⟨a, b⟩ | ⟨a, b⟩
      · have a' := hinj a; have b' := hinj b
        simp only [Prod.mk.injEq] at a' b'
        exact ⟨b'.1, Or.inl (by rw [← b'.2, ← a'.2])⟩
      · have a' := hinj a; have b' := hinj b
        simp only [Prod.mk.injEq] at a' b'
        exact ⟨a'.1, Or.inr (by rw [← b'.2, ← a'.2])⟩
  -- automorphisms preserve the hexagon edges
  have haut : ∀ (φ : X ≃g X) x y, s(x, y) ∈ HE x → s(φ x, φ y) ∈ HE (φ x) := by
    intro φ x y h
    rw [← huniq (φ x) ((w x).map φ.toHom) ((hw x).map φ.injective) (by rw [Walk.length_map, hl]),
      Walk.edges_map]
    exact List.mem_map.2 ⟨_, h, rfl⟩
  let X' : SimpleGraph (H × Fin 6) := X.comap ee
  let iso : X' ≃g X := SimpleGraph.Iso.comap ee X
  refine Concl.of_iso iso (from_nb X' ?_ ?_ ?_ ?_)
  · exact iso.connected_iff.2 hconn
  · intro x y hxy
    exact Walk.edges_subset_edgeSet _ ((hnb x y).1 hxy)
  · intro x
    rw [← hcubic (ee x), ← Set.ncard_image_of_injective _ ee.injective]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      refine ⟨ee.symm y, ?_, ee.apply_symm_apply y⟩
      change X.Adj (ee x) (ee (ee.symm y))
      rw [ee.apply_symm_apply]; exact hy
  · intro x y
    obtain ⟨φ, hφ⟩ := htrans (ee x) (ee y)
    let ψ : X' ≃g X' := (iso.trans φ).trans iso.symm
    have hψ : ∀ a, ee (ψ a) = φ (ee a) := fun a => ee.apply_symm_apply _
    refine ⟨ψ, ee.injective ((hψ x).trans hφ), fun a b => ?_⟩
    rw [hnb, hnb]
    change s(ee a, ee b) ∈ HE (ee a) ↔ s(ee (ψ a), ee (ψ b)) ∈ HE (ee (ψ a))
    rw [hψ, hψ]
    refine ⟨haut φ _ _, fun h => ?_⟩
    have := haut φ.symm _ _ h
    simpa using this

/-- Cubic connected vertex-transitive graph, every vertex on exactly one 6-cycle, not bipartite:
there is a Hamilton cycle. -/
theorem hamilton_cycle_of_oneHexagon [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hcubic : ∀ v, (X.neighborSet v).ncard = 3)
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hhex : OneHexagon X) (hbip : ¬ X.IsBipartite) :
    ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle :=
  (oneHexagon X hconn hcubic htrans hhex).cycle hbip

/-- Without the assumption on bipartiteness: a Hamilton cycle, or two disjoint cycles that together
cover all vertices. -/
theorem two_cycles_of_oneHexagon [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hcubic : ∀ v, (X.neighborSet v).ncard = 3)
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hhex : OneHexagon X) :
    (∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle) ∨
    ∃ v w, ∃ p : X.Walk v v, ∃ q : X.Walk w w, p.IsCycle ∧ q.IsCycle ∧
      ∀ x, x ∈ p.support ↔ x ∉ q.support :=
  (oneHexagon X hconn hcubic htrans hhex).two

/-- In every case there is a Hamilton path. -/
theorem hamilton_path_of_oneHexagon [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hcubic : ∀ v, (X.neighborSet v).ncard = 3)
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hhex : OneHexagon X) :
    ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian :=
  (oneHexagon X hconn hcubic htrans hhex).path

end Girth6

