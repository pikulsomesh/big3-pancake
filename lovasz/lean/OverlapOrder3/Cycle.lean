import OverlapOrder3.Forced
import OverlapOrder3.Seven

/-! The Hamilton cycle of a set `J`, with its edges, near a hexagon whose four hexagons at distance 2
are in `J`. -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

/-- As `ham_of_factor`, and the edges of the cycle are the edges of the 2-factor. -/
lemma ham_edges (F K : SimpleGraph G) (hle : F ≤ K)
    (hdeg : ∀ g, (F.neighborSet g).ncard = 2) (b : G) (hconn : ∀ g, F.Reachable b g) :
    ∃ g, ∃ w : K.Walk g g, w.IsHamiltonianCycle ∧ ∀ u v, s(u, v) ∈ w.edges ↔ F.Adj u v := by
  have hcyc : F.IsCycles := fun g _ => hdeg g
  have hne : (F.neighborSet b).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; rw [hdeg]; norm_num
  obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk b) rfl hne
  have hall : ∀ g, g ∈ p.support := by
    intro g
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact (hconn g).symm
  refine ⟨b, p.mapLe hle, ?_, fun u v => ?_⟩
  · rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
    have hcyc := hp.mapLe hle
    refine ⟨hcyc, fun g => ?_⟩
    have hs : (p.mapLe hle).support = p.support := by simp [SimpleGraph.Walk.mapLe]
    apply List.count_eq_one_of_mem hcyc.support_nodup
    rw [hs]
    have := hall g
    rw [SimpleGraph.Walk.mem_support_iff] at this
    rcases this with rfl | h
    · exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
    · exact h
  · have he : (p.mapLe hle).edges = p.edges := by simp [SimpleGraph.Walk.mapLe]
    rw [he]
    refine ⟨fun h => p.adj_of_mem_edges h, fun h => ?_⟩
    have h1 : p.toSubgraph.neighborSet u = F.neighborSet u := by
      apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset u) _ (Set.toFinite _)
      rw [hdeg, hp.ncard_neighborSet_toSubgraph_eq_two (hall u)]
    have h2 : v ∈ p.toSubgraph.neighborSet u := by rw [h1]; exact h
    exact (SimpleGraph.Walk.mem_edges_toSubgraph p).1 h2

namespace Zig
variable (H : Zig G)
include H

/-- If a flow that vanishes on the other hexagons of `J` vanishes at `g`, then `g` is not in `J`. -/
lemma notMem_J {J : Finset G} (T : Tree H J) {g : G}
    (h : ∀ φ ∈ flow H H.V H.V, (∀ x ∈ J, H.hx x ≠ H.hx g → φ x = 0) → φ g = 0) : g ∉ J := by
  intro hg
  obtain ⟨φ, hφ, h1⟩ := T.free _ (H.cst_pair g)
  have h2 := h φ hφ (fun x hx hne => by
    rw [h1 x hx, ite_eq_right (fun e => hne (by rw [e])), ite_eq_right (fun e => hne (by rw [e, H.hex_t])),
      sub_zero])
  rw [h1 g hg, ite_eq_left rfl, ite_eq_right (H.t1 g).symm] at h2
  norm_num at h2

end Zig
end HexMap

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable {T : Trio G}

/-- The hexagon in the middle and its three neighbours are not in `J`. -/
lemma not_J {h : G} {J : Finset G} (Tr : Tree T.zig J) (hV : F7 T h ⊆ T.zig.V)
    (hV' : ∀ g ∈ F7 T h, T.zig.α g ∈ T.zig.V)
    (h4 : ∀ s i, T.zig.α (T.st i (two T h s)) ∈ J)
    (hn : ∀ s i, T.zig.hx (T.zig.α (T.st i (two T h s))) ≠ T.zig.hx h) :
    ∀ g, T.zig.hx g = T.zig.hx h → g ∉ J ∧ T.zig.α g ∉ J := by
  have inM : ∀ s w, T.zig.hx w = T.zig.hx (T.zig.α (two T h s)) → w ∈ F7 T h := fun s w e =>
    mem_F7.2 (Or.inl ⟨s, e⟩)
  have inH : ∀ w, T.zig.hx w = T.zig.hx h → w ∈ F7 T h := fun w e =>
    mem_F7.2 (Or.inr ⟨true, T.zig.α h, rfl, by rw [T.zig.aa]; exact e⟩)
  have tj : ∀ {x y : G}, T.zig.hx x = T.zig.hx y → y ∈ J → x ∈ J := by
    intro x y e hy
    have h1 := Tr.tc _ hy
    rcases T.zig.hex_cases e with rfl | rfl | rfl
    exacts [hy, h1, Tr.tc _ h1]
  -- the middle hexagons
  have mid : ∀ s w, T.zig.hx w = T.zig.hx (T.zig.α (two T h s)) → w ∉ J := by
    intro s w e hw
    exact T.zig.J_indep Tr (h4 s true) (by rw [T.zig.aa]; exact tj ((hx_st _ _).trans e.symm) hw)
  -- a flow that vanishes on the four vanishes on the middle hexagon
  have key : ∀ φ ∈ flow T.zig T.zig.V T.zig.V,
      (∀ s i, φ (T.zig.α (T.st i (two T h s))) = 0) → ∀ g, T.zig.hx g = T.zig.hx h → φ g = 0 := by
    intro φ hφ h0
    have a0 : ∀ g ∈ F7 T h, φ (T.zig.α g) = 0 → φ g = 0 := by
      intro g hg h1
      rw [hφ.1.2 g (hV hg) (hV' g hg)] at h1
      exact neg_eq_zero.1 h1
    have tri : ∀ x, φ x = 0 → φ (T.zig.τ x) = 0 → φ (T.zig.τ (T.zig.τ x)) = 0 := by
      intro x h1 h2
      have := congrFun hφ.2 x
      rw [cst_apply, h1, h2] at this
      simpa using this
    have ma : ∀ s, φ (T.zig.α (two T h s)) = 0 := by
      intro s
      have m := fun i => a0 _ (inM s _ (hx_st _ _)) (h0 s i)
      have := tri (T.st true (two T h s)) (m true) (m false)
      change φ (T.zig.τ (T.zig.τ (T.zig.τ (T.zig.α (two T h s))))) = 0 at this
      rwa [T.zig.ttt] at this
    have mt : ∀ s, φ (two T h s) = 0 := fun s => a0 _ (inH _ (hx_two h s)) (ma s)
    intro g hg
    rcases T.zig.hex_cases hg with rfl | rfl | rfl
    exacts [mt true, mt false, tri _ (mt true) (mt false)]
  have hodd : ∀ {x y : G}, T.χ x = - T.χ y → T.zig.hx x ≠ T.zig.hx y := by
    intro x y h e
    rw [x_hx e] at h
    rcases T.x1 y with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have hh : ∀ g, T.zig.hx g = T.zig.hx h → g ∉ J := by
    intro g hg hgJ
    exact T.zig.notMem_J Tr (fun φ hφ h0 =>
      key φ hφ (fun s i => h0 _ (h4 s i) (by rw [hg]; exact hn s i)) g hg) hgJ
  intro g hg
  refine ⟨hh g hg, ?_⟩
  rcases T.zig.hex_cases hg with rfl | rfl | rfl
  · exact mid true _ rfl
  · exact mid false _ rfl
  · refine T.zig.notMem_J Tr fun φ hφ h0 => ?_
    have hxx : T.χ (T.zig.α (T.zig.τ (T.zig.τ h))) = - T.χ h := by
      rw [x_α, x_hx (T.zig.hex_t _), x_hx (T.zig.hex_t _)]
    have h1 := key φ hφ (fun s i => h0 _ (h4 s i) (Ne.symm (hodd (by
      rw [hxx, x_α, x_st, x_two, neg_neg])))) _ hg
    rw [hφ.1.2 _ (hV (inH _ hg)) (hV' _ (inH _ hg)), h1, neg_zero]

/-- The edges of the 2-factor near `h`, for even `h`. -/
structure Near (T : Trio G) (F : SimpleGraph G) (h : G) : Prop where
  on : ∀ x, T.χ x = 1 → T.zig.hx x = T.zig.hx h → F.Adj (x * T.b) (x * T.b * T.a)
  off : ∀ x, T.χ x = 1 → T.zig.hx x = T.zig.hx h → ¬ F.Adj x (x * T.b)
  path : ∀ s, F.Adj (two T h s) (two T h s * T.c) ∧
    F.Adj (two T h s * T.c) (two T h s * T.c * T.b) ∧
    F.Adj (two T h s * T.c * T.b) (two T h s * T.c * T.b * T.c) ∧
    F.Adj (two T h s * T.c * T.b * T.c) (two T h s * T.c * T.b * T.c * T.b) ∧
    F.Adj (two T h s * T.c * T.b * T.c * T.b) (two T h s * T.c * T.b * T.c * T.b * T.c)

theorem near {h : G} (hx : T.χ h = 1) {J : Finset G} (Tr : Tree T.zig J) (hV : F7 T h ⊆ T.zig.V)
    (hV' : ∀ g ∈ F7 T h, T.zig.α g ∈ T.zig.V)
    (h4 : ∀ s i, T.zig.α (T.st i (two T h s)) ∈ J)
    (hn : ∀ s i, T.zig.hx (T.zig.α (T.st i (two T h s))) ≠ T.zig.hx h) :
    Near T (factor T.zig J) h := by
  have hj := not_J Tr hV hV' h4 hn
  have inH : ∀ w, T.zig.hx w = T.zig.hx h → w ∈ F7 T h := fun w e =>
    mem_F7.2 (Or.inr ⟨true, T.zig.α h, rfl, by rw [T.zig.aa]; exact e⟩)
  have vD : ∀ {g}, g ∈ T.zig.V → g ∉ T.zig.D := fun h h' => T.zig.mem_V.1 h (T.zig.D_mem_C h')
  -- the two kinds of edges
  have ed : ∀ g, T.zig.α g ∉ J → g ∉ T.zig.D → (factor T.zig J).Adj g (T.zig.φ g) := fun g h1 h2 =>
    Or.inr (Or.inl ⟨rfl, h1, h2⟩)
  have bb : ∀ x : G, x * T.b * T.b = x := fun x => by rw [mul_assoc, T.b2, mul_one]
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun s => ?_⟩
  · have := ed (T.zig.α x) (by rw [T.zig.aa]; exact (hj x h2).1) (vD (hV' x (inH x h2)))
    rwa [φ_o (by rw [x_α, h1])] at this
  · have a1 := hV (inH x h2)
    have a2 := hV' x (inH x h2)
    have ne1 : T.zig.α x ≠ T.zig.φ x := (T.zig.t1 _).symm
    rintro (⟨-, k⟩ | ⟨k, -⟩ | ⟨k, -⟩)
    · rcases k with k | ⟨d, hd, k⟩ | k | k
      · exact vD a1 k
      · refine T.zig.mem_V.1 a1 ⟨d, hd, Or.inr (Or.inl k)⟩
      · exact (hj x h2).1 k
      · exact (hj x h2).2 k
    · exact ne1 k
    · -- `x = φ (α x) = τ x`
      change x = T.zig.φ (T.zig.α x) at k
      rw [T.zig.φa] at k
      exact T.zig.t1 x k.symm
  · have e0 : T.zig.hx (two T h s) = T.zig.hx h := hx_two h s
    have x0 : T.χ (two T h s) = 1 := (x_two h s).trans hx
    set g := two T h s with hg
    have hm : ∀ w, T.zig.hx w = T.zig.hx (T.zig.α g) → w ∈ F7 T h := fun w e =>
      mem_F7.2 (Or.inl ⟨s, e⟩)
    have tj : ∀ {x y : G}, T.zig.hx x = T.zig.hx y → y ∈ J → x ∈ J := by
      intro x y e hy
      have h1 := Tr.tc _ hy
      rcases T.zig.hex_cases e with rfl | rfl | rfl
      exacts [hy, h1, Tr.tc _ h1]
    have hp : ∀ w, T.zig.hx w = T.zig.hx (T.zig.α g) → w ∉ J := fun w e hw =>
      (hj g e0).2 (tj e.symm hw)
    have s1 : T.st true g = g * T.c := st_e x0 true
    have s2 : T.st false g = g * T.c * T.b * T.c := by
      rw [st_e x0 false, sc]
      simp only [Bool.false_eq_true, ite_false]
      rw [← mul_assoc, ← mul_assoc]; word T
    have xc : T.χ (g * T.c * T.b) = 1 := by simp only [map_mul, x0, T.xc, T.xb]; decide
    have xc' : T.χ (g * T.c * T.b * T.c * T.b) = 1 := by
      simp only [map_mul, x0, T.xc, T.xb]; decide
    have m1 : T.zig.hx (g * T.c) = T.zig.hx (T.zig.α g) := by rw [← s1]; exact hx_st _ _
    have m2 : T.zig.hx (g * T.c * T.b * T.c) = T.zig.hx (T.zig.α g) := by rw [← s2]; exact hx_st _ _
    have j1 : T.zig.α (g * T.c) ∈ J := by rw [← s1]; exact h4 s true
    have j2 : T.zig.α (g * T.c * T.b * T.c) ∈ J := by rw [← s2]; exact h4 s false
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := ed g (hj g e0).2 (vD (hV (inH g e0)))
      rwa [φ_e x0] at this
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr j1))⟩
    · have := ed (g * T.c * T.b) (by
        change T.zig.α (T.zig.α (g * T.c)) ∉ J
        rw [T.zig.aa]; exact hp _ m1) (vD (hV' _ (hm _ m1)))
      rwa [φ_e xc] at this
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr j2))⟩
    · have := ed (g * T.c * T.b * T.c * T.b) (by
        change T.zig.α (T.zig.α (g * T.c * T.b * T.c)) ∉ J
        rw [T.zig.aa]; exact hp _ m2) (vD (hV' _ (hm _ m2)))
      rwa [φ_e xc'] at this

end Trio
end Order3
