import Zigzag.Space
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-! From a set `J` of hexagons to a Hamilton cycle (Lemma 3). -/

set_option linter.unusedSectionVars false

open Module

namespace Zigzag

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a x : G}

/-- What is needed of the set `J` (a union of hexagons): its edges determine a flow off the
zigzag, and can be prescribed freely. -/
structure Tree (H : Setup a x) (J : Finset G) : Prop where
  tc : TC a x J
  sub : J ⊆ H.V
  det : ∀ φ ∈ flow a x H.V H.V, (∀ g ∈ J, φ g = 0) → φ = 0
  free : ∀ y : G → ℚ, cst a x y = 0 → ∃ φ ∈ flow a x H.V H.V, ∀ g ∈ J, φ g = y g

/-- A connected spanning 2-factor is a Hamilton cycle. -/
lemma ham_of_factor (F K : SimpleGraph G) (hle : F ≤ K)
    (hdeg : ∀ g, (F.neighborSet g).ncard = 2) (hconn : ∀ g, F.Reachable 1 g) :
    ∃ g, ∃ w : K.Walk g g, w.IsHamiltonianCycle := by
  have hcyc : F.IsCycles := fun g _ => hdeg g
  have hne : (F.neighborSet 1).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; rw [hdeg]; norm_num
  obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk 1) rfl hne
  refine ⟨1, p.mapLe hle, ?_⟩
  have hall : ∀ g, g ∈ p.support := by
    intro g
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact (hconn g).symm
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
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

namespace Setup
variable (H : Setup a x)
include H

lemma edges_V : Edges a H.V H.V := ⟨subset_rfl, fun _ _ h => h⟩

/-- `+1` at `u`, `−1` at the next edge of the same hexagon. -/
lemma cst_pair (u : G) :
    cst a x (fun h => (if h = u then (1 : ℚ) else 0) - if h = u * (a * x) then 1 else 0) = 0 := by
  funext g
  have e1 : ∀ g, g * (a * x) = u * (a * x) ↔ g = u := fun g => mul_left_inj _
  have e2 : g = u * (a * x) ↔ g * (a * x) * (a * x) = u := by
    constructor
    · rintro rfl; exact H.ttt u
    · rintro rfl; rw [H.ttt]
  simp only [cst_apply, e1, e2, Pi.zero_apply]
  ring

lemma x1 : x ≠ 1 := fun h => by
  have := H.x_pow_ne (i := 1) (by omega) (by omega); rw [pow_one] at this; exact this h

lemma ax_ne : a ≠ x := fun h => H.a_notMem_x (by rw [h]; exact Subgroup.mem_zpowers x)

lemma one_notMem_V : (1 : G) ∉ H.V := fun h => H.mem_V.1 h (H.D_mem_C H.D.one_mem)

variable {J : Finset G} (T : Tree H J)
include T

lemma J_indep {g : G} (hg : g ∈ J) : g * a ∉ J := by
  intro hga
  obtain ⟨φ, hφ, h⟩ := T.free _ (show cst a x ((fun h => (if h = g then (1 : ℚ) else 0) -
      if h = g * (a * x) then 1 else 0) + fun h => (if h = g * a then (1 : ℚ) else 0) -
      if h = g * a * (a * x) then 1 else 0) = 0 by
    rw [map_add, H.cst_pair, H.cst_pair, add_zero])
  have h1 := h g hg
  have h2 := h _ hga
  have h3 := hφ.1.2 g (T.sub hg) (T.sub hga)
  have n1 : g ≠ g * (a * x) := (H.gt_ne g).1.symm
  have n2 : g ≠ g * a := fun h => H.a1 (by simpa using h.symm)
  have n3 : g ≠ g * a * (a * x) := fun h => H.x1 (by rw [H.aat] at h; simpa using h.symm)
  have n4 : g * a ≠ g * (a * x) := fun h => H.x1 (by simpa using h.symm)
  have n5 : g * a ≠ g * a * (a * x) := (H.gt_ne _).1.symm
  simp only [Pi.add_apply, ite_true, n1, n2, n3, ite_false] at h1
  simp only [Pi.add_apply, ite_true, n2.symm, n4, n5, ite_false] at h2
  rw [h1, h2] at h3
  norm_num at h3

/-- A union of hexagons outside `J` whose edges all go to itself or to `J` is empty. -/
lemma no_island {R : Finset G} (hR : TC a x R) (hRV : R ⊆ H.V) (hJ : ∀ g ∈ R, g ∉ J)
    (hcl : ∀ g ∈ R, g * a ∉ J → g * a ∈ R) : R = ∅ := by
  have hsum : ∀ φ ∈ flow a x H.V H.V, ∑ h ∈ J.filter (fun h => h * a ∈ R), φ h = 0 := by
    intro φ hφ
    let ψ : G → ℚ := fun g => if g ∈ R then φ g else 0
    have h0 : ∑ g, ψ g = 0 := by
      have h1 : ∀ g, cst a x ψ g = 0 := by
        intro g
        simp only [cst_apply, ψ, H.TC_iff hR]
        by_cases hg : g ∈ R
        · simp only [hg, ite_true]
          exact congrFun hφ.2 g
        · simp [hg]
      have h2 : ∑ g, cst a x ψ g = 0 := Finset.sum_eq_zero fun g _ => h1 g
      simp only [cst_apply, Finset.sum_add_distrib] at h2
      rw [H.sum_t (fun g => ψ (g * (a * x))), H.sum_t ψ] at h2
      linarith
    have h3 : ∀ g, ψ g + ψ (g * a) = -((if g ∈ J ∧ g * a ∈ R then φ g else 0)
        + (if g * a ∈ J ∧ g * a * a ∈ R then φ (g * a) else 0)) := by
      intro g
      have hanti : g ∈ H.V → g * a ∈ H.V → φ (g * a) = - φ g := fun h h' => hφ.1.2 g h h'
      simp only [ψ, H.aa]
      by_cases h1 : g ∈ R
      · have h2 := hJ g h1
        by_cases h4 : g * a ∈ R
        · have h5 := hJ _ h4
          simp only [h1, h2, h4, h5, ite_true, false_and, ite_false]
          rw [hanti (hRV h1) (hRV h4)]; ring
        · have h5 : g * a ∈ J := by by_contra h5; exact h4 (hcl g h1 h5)
          simp only [h1, h2, h4, h5, ite_true, ite_false, and_self]
          rw [hanti (hRV h1) (T.sub h5)]; ring
      · by_cases h4 : g * a ∈ R
        · have h5 : g ∈ J := by
            by_contra h5
            have := hcl _ h4 (by rwa [H.aa])
            rw [H.aa] at this; exact h1 this
          simp only [h1, h4, h5, ite_true, ite_false, and_self, and_false]
          rw [hanti (T.sub h5) (hRV h4)]; ring
        · simp [h1, h4]
    have h4 := Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => h3 g
    rw [Finset.sum_add_distrib, H.sum_a ψ, h0, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      H.sum_a (fun g => if g ∈ J ∧ g * a ∈ R then φ g else 0)] at h4
    have h5 : J.filter (fun h => h * a ∈ R) = Finset.univ.filter (fun h => h ∈ J ∧ h * a ∈ R) := by
      ext h; simp
    rw [h5, Finset.sum_filter]
    linarith
  have hstep : ∀ h ∈ J, h * a ∈ R → h * (a * x) * a ∈ R := by
    intro h hh hha
    by_contra hn
    obtain ⟨φ, hφ, h1⟩ := T.free _ (H.cst_pair h)
    have h2 := hsum φ hφ
    rw [Finset.sum_congr rfl fun g hg => h1 g (Finset.mem_filter.1 hg).1,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at h2
    simp [hh, hha, hn] at h2
  by_contra hne
  obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have h1 := H.univ (A := {g | g ∈ R ∨ g ∈ J ∧ g * a ∈ R}) ⟨g₀, Or.inl hg₀⟩ (by
    rintro g (hg | ⟨hg, hga⟩)
    · by_cases hj : g * a ∈ J
      · exact Or.inr ⟨hj, by rwa [H.aa]⟩
      · exact Or.inl (hcl g hg hj)
    · exact Or.inl hga) (by
    rintro g (hg | ⟨hg, hga⟩)
    · exact Or.inl (hR g hg)
    · exact Or.inr ⟨T.tc g hg, hstep g hg hga⟩) 1
  rcases h1 with h | ⟨h, -⟩
  exacts [H.one_notMem_V (hRV h), H.one_notMem_V (T.sub h)]

end Setup

/-- Edges `{g, ga}` of the 2-factor. -/
def KA (H : Setup a x) (J : Finset G) (g : G) : Prop :=
  g ∈ H.D ∨ (∃ d ∈ H.D, g = d * x) ∨ g ∈ J ∨ g * a ∈ J

/-- Edges `{g, gx}` of the 2-factor. -/
def KX (H : Setup a x) (J : Finset G) (g : G) : Prop := g * a ∉ J ∧ g ∉ H.D

lemma KA_a (H : Setup a x) (J : Finset G) {g : G} (h : KA H J g) : KA H J (g * a) := by
  rcases h with h | ⟨d, hd, rfl⟩ | h | h
  · exact Or.inl (H.D.mul_mem h H.a_mem)
  · exact Or.inr (Or.inl (H.Dx_a hd))
  · exact Or.inr (Or.inr (Or.inr (by rwa [H.aa])))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The 2-factor of Lemma 3. -/
def factor (H : Setup a x) (J : Finset G) : SimpleGraph G where
  Adj u v := (v = u * a ∧ KA H J u) ∨ (v = u * x ∧ KX H J u) ∨ (u = v * x ∧ KX H J v)
  symm := ⟨by
    rintro u v (⟨rfl, h⟩ | h | h)
    · exact Or.inl ⟨(H.aa u).symm, KA_a H J h⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    exacts [H.a1 (by simpa using h.symm), H.x1 (by simpa using h.symm),
      H.x1 (by simpa using h.symm)]⟩

namespace Setup
variable (H : Setup a x) {J : Finset G} (T : Tree H J)
include H T

lemma J_C {g : G} (hg : g ∈ H.C) : g ∉ J := fun h => H.mem_V.1 (T.sub h) hg

lemma factor_deg (g : G) : ((factor H J).neighborSet g).ncard = 2 := by
  have n1 : g * a ≠ g * x := fun h => H.ax_ne (mul_left_cancel h)
  have n2 : g * a ≠ g * x⁻¹ := fun h => H.ax_ne (by
    have := mul_left_cancel h
    rw [← H.ai, this, inv_inv])
  have n3 : g * x ≠ g * x⁻¹ := fun h => by
    have h1 := mul_left_cancel h
    have := H.x_pow_ne (i := 2) (by omega) (by omega)
    rw [sq] at this
    exact this (by nth_rw 1 [h1]; simp)
  have hs : (factor H J).neighborSet g = {v | (v = g * a ∧ KA H J g) ∨ (v = g * x ∧ KX H J g) ∨
      (v = g * x⁻¹ ∧ KX H J (g * x⁻¹))} := by
    ext v
    have : (g = v * x ∧ KX H J v) ↔ (v = g * x⁻¹ ∧ KX H J (g * x⁻¹)) := by
      constructor
      · rintro ⟨rfl, h⟩; simpa using h
      · rintro ⟨rfl, h⟩; simpa using h
    simp only [SimpleGraph.mem_neighborSet, factor, Set.mem_ofPred_eq, this]
  have hJ' : g * x⁻¹ * a ∈ J ↔ g ∈ J := by
    rw [← H.TC_iff T.tc, H.aat]; simp
  have hD' : g * x⁻¹ ∈ H.D ↔ ∃ d ∈ H.D, g = d * x :=
    ⟨fun h => ⟨_, h, by simp⟩, by rintro ⟨d, hd, rfl⟩; simpa using hd⟩
  have hX' : KX H J (g * x⁻¹) ↔ g ∉ J ∧ ¬ ∃ d ∈ H.D, g = d * x := by rw [KX, hJ', hD']
  rw [hs]
  by_cases h1 : g ∈ H.D
  · have k1 : KA H J g := Or.inl h1
    have k2 : ¬ KX H J g := fun h => h.2 h1
    have k3 : KX H J (g * x⁻¹) := hX'.2 ⟨H.J_C T (H.D_mem_C h1), fun ⟨d, hd, h⟩ => H.disj1 h1 hd h⟩
    have : {v | (v = g * a ∧ KA H J g) ∨ (v = g * x ∧ KX H J g) ∨
      (v = g * x⁻¹ ∧ KX H J (g * x⁻¹))} = {g * a, g * x⁻¹} := by ext v; simp [k1, k2, k3]
    rw [this, Set.ncard_pair n2]
  by_cases h2 : ∃ d ∈ H.D, g = d * x
  · have k1 : KA H J g := Or.inr (Or.inl h2)
    have k3 : ¬ KX H J (g * x⁻¹) := fun h => (hX'.1 h).2 h2
    have k2 : KX H J g := by
      refine ⟨?_, h1⟩
      obtain ⟨d, hd, rfl⟩ := h2
      obtain ⟨d', hd', h'⟩ := H.Dx_a hd
      exact H.J_C T ⟨d', hd', Or.inr (Or.inl h')⟩
    have : {v | (v = g * a ∧ KA H J g) ∨ (v = g * x ∧ KX H J g) ∨
      (v = g * x⁻¹ ∧ KX H J (g * x⁻¹))} = {g * a, g * x} := by ext v; simp [k1, k2, k3]
    rw [this, Set.ncard_pair n1]
  by_cases h3 : g ∈ J
  · have h4 := H.J_indep T h3
    have k1 : KA H J g := Or.inr (Or.inr (Or.inl h3))
    have k2 : KX H J g := ⟨h4, h1⟩
    have k3 : ¬ KX H J (g * x⁻¹) := fun h => (hX'.1 h).1 h3
    have : {v | (v = g * a ∧ KA H J g) ∨ (v = g * x ∧ KX H J g) ∨
      (v = g * x⁻¹ ∧ KX H J (g * x⁻¹))} = {g * a, g * x} := by ext v; simp [k1, k2, k3]
    rw [this, Set.ncard_pair n1]
  have k3 : KX H J (g * x⁻¹) := hX'.2 ⟨h3, h2⟩
  by_cases h4 : g * a ∈ J
  · have k1 : KA H J g := Or.inr (Or.inr (Or.inr h4))
    have k2 : ¬ KX H J g := fun h => h.1 h4
    have : {v | (v = g * a ∧ KA H J g) ∨ (v = g * x ∧ KX H J g) ∨
      (v = g * x⁻¹ ∧ KX H J (g * x⁻¹))} = {g * a, g * x⁻¹} := by ext v; simp [k1, k2, k3]
    rw [this, Set.ncard_pair n2]
  · have k1 : ¬ KA H J g := by rintro (h | h | h | h); exacts [h1 h, h2 h, h3 h, h4 h]
    have k2 : KX H J g := ⟨h4, h1⟩
    have : {v | (v = g * a ∧ KA H J g) ∨ (v = g * x ∧ KX H J g) ∨
      (v = g * x⁻¹ ∧ KX H J (g * x⁻¹))} = {g * x, g * x⁻¹} := by ext v; simp [k1, k2, k3]
    rw [this, Set.ncard_pair n3]

/-- The corner of the 2-factor between two edges of a hexagon. -/
lemma corner {u : G} (hu : u ∉ J) (hD : u * a ∉ H.D) :
    (factor H J).Reachable (u * a) (u * (a * x)) := by
  apply SimpleGraph.Adj.reachable
  exact Or.inr (Or.inl ⟨by simp [mul_assoc], by rwa [H.aa], hD⟩)

lemma reach_a (g : G) : (factor H J).Reachable g (g * a) := by
  classical
  set R := (factor H J).Reachable with hR
  let Bad : Finset G := Finset.univ.filter fun g => ¬ R g (g * a)
  have mB : ∀ g, g ∈ Bad ↔ ¬ R g (g * a) := fun g => by simp [Bad]
  have hBa : ∀ g, g ∈ Bad → g * a ∈ Bad := by
    intro g hg
    rw [mB] at hg ⊢
    rw [H.aa]; exact fun h => hg h.symm
  have hBK : ∀ g ∈ Bad, ¬ KA H J g := fun g hg h =>
    (mB g).1 hg (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, h⟩))
  have htwo : ∀ g ∈ H.V, g ∈ Bad → g * (a * x) ∈ Bad ∨ g * (a * x) * (a * x) ∈ Bad := by
    intro g hg hb
    by_contra hcon
    rw [not_or, mB, mB, not_not, not_not] at hcon
    have hj : g ∉ J := fun h => hBK g hb (Or.inr (Or.inr (Or.inl h)))
    have hj1 : g * (a * x) ∉ J := fun h => hj ((H.TC_iff T.tc).1 h)
    have hj2 : g * (a * x) * (a * x) ∉ J := fun h => hj1 ((H.TC_iff T.tc).1 h)
    have hv : ∀ u ∈ H.V, u * a ∉ H.D := fun u hu h => H.mem_V.1 hu (H.D_mem_C (by
      have := H.D.mul_mem h H.a_mem; rwa [H.aa] at this))
    have hg1 := H.TC_V g hg
    have hg2 := H.TC_V _ hg1
    have c1 := H.corner T hj (hv g hg)
    have c2 := H.corner T hj1 (hv _ hg1)
    have c3 := H.corner T hj2 (hv _ hg2)
    rw [H.ttt] at c3
    exact (mB g).1 hb ((((c1.trans hcon.1).trans c2).trans hcon.2).trans c3).symm
  by_contra hbad
  have hbad : g ∈ Bad := (mB g).2 hbad
  let L := Bad ∩ H.V
  let Q := H.V.filter fun g => g ∈ Bad ∨ g * (a * x) ∈ Bad ∨ g * (a * x) * (a * x) ∈ Bad
  have hLQ : Edges a L Q := by
    refine ⟨fun g hg => ?_, fun g hg hq => ?_⟩
    · rw [Finset.mem_inter] at hg
      exact Finset.mem_filter.2 ⟨hg.2, Or.inl hg.1⟩
    · rw [Finset.mem_inter] at hg ⊢
      exact ⟨hBa g hg.1, (Finset.mem_filter.1 hq).1⟩
  have hQ : TC a x Q := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨H.TC_V g hg.1, ?_⟩
    rw [H.ttt]; tauto
  have hLne : L.Nonempty := by
    by_cases hv : g ∈ H.V
    · exact ⟨g, Finset.mem_inter.2 ⟨hbad, hv⟩⟩
    · rw [H.mem_V, not_not] at hv
      have hk := hBK g hbad
      obtain ⟨d, hd, rfl | rfl | rfl⟩ := hv
      · exact absurd (Or.inl hd) hk
      · exact absurd (Or.inr (Or.inl ⟨d, hd, rfl⟩)) hk
      · refine ⟨_, Finset.mem_inter.2 ⟨hBa _ hbad, H.mem_V.2 ?_⟩⟩
        rw [mul_assoc, H.xx_a, ← mul_assoc]
        exact H.xi_notMem (H.D.mul_mem hd (H.D.inv_mem H.z_mem))
  have hQne : Q.Nonempty := hLne.mono hLQ.sub
  have hcount : 2 * Q.card ≤ 3 * L.card := by
    have e : ∀ g, g ∈ L ↔ g ∈ Bad ∧ g ∈ H.V := fun g => Finset.mem_inter
    have h1 : ∑ g, (((if g ∈ L then 1 else 0) + if g * (a * x) ∈ L then 1 else 0) +
        if g * (a * x) * (a * x) ∈ L then (1 : ℚ) else 0) = 3 * L.card := by
      simp only [Finset.sum_add_distrib]
      rw [H.sum_t (fun g => if g * (a * x) ∈ L then (1 : ℚ) else 0),
        H.sum_t (fun g => if g ∈ L then (1 : ℚ) else 0)]
      simp; ring
    have h2 : ∑ g, (if g ∈ Q then (2 : ℚ) else 0) = 2 * Q.card := by simp [mul_comm]
    have h3 : (2 * Q.card : ℚ) ≤ 3 * L.card := by
      rw [← h1, ← h2]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg : g ∈ Q
      · obtain ⟨hv, hb⟩ := Finset.mem_filter.1 hg
        have v1 := H.TC_V g hv
        have v2 := H.TC_V _ v1
        have t0 := htwo g hv
        have t1 := htwo _ v1
        have t2 := htwo _ v2
        rw [H.ttt] at t1 t2
        simp only [e, hv, v1, v2, and_true, hg, ite_true]
        by_cases b0 : g ∈ Bad <;> by_cases b1 : g * (a * x) ∈ Bad <;>
          by_cases b2 : g * (a * x) * (a * x) ∈ Bad <;>
          simp only [b0, b1, b2, ite_true, ite_false, true_implies, or_self, or_false, or_true] at t0 t1 t2 hb ⊢ <;> norm_num
      · simp only [hg, ite_false]
        split_ifs <;> norm_num
    exact_mod_cast h3
  have hpos : 0 < finrank ℚ (flow a x L Q) := by
    by_cases ho : out a L Q = ∅
    · have := H.flow_lower' hLQ hQ hQne ho
      omega
    · have := H.flow_lower hLQ hQ
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ho)
      omega
  obtain ⟨⟨ψ, hψ⟩, hne⟩ := finrank_pos_iff_exists_ne_zero.1 hpos
  apply hne
  refine Subtype.ext (T.det ψ ⟨⟨fun g hg => hψ.1.1 g fun h => hg (Finset.mem_inter.1 h).2,
    fun g hg hga => ?_⟩, hψ.2⟩ fun g hg => hψ.1.1 g fun h =>
      hBK g (Finset.mem_inter.1 h).1 (Or.inr (Or.inr (Or.inl hg))))
  by_cases hb : g ∈ Bad
  · have hl : g ∈ L := Finset.mem_inter.2 ⟨hb, hg⟩
    exact hψ.1.2 g hl (hLQ.sub (Finset.mem_inter.2 ⟨hBa g hb, hga⟩))
  · have hb' : g * a ∉ Bad := fun h => hb (by have := hBa _ h; rwa [H.aa] at this)
    rw [hψ.1.1 g fun h => hb (Finset.mem_inter.1 h).1,
      hψ.1.1 _ fun h => hb' (Finset.mem_inter.1 h).1, neg_zero]

lemma reach_t {g : G} (hg : g ∉ J) : (factor H J).Reachable g (g * (a * x)) := by
  have hj1 : g * (a * x) ∉ J := fun h => hg ((H.TC_iff T.tc).1 h)
  have hj2 : g * (a * x) * (a * x) ∉ J := fun h => hj1 ((H.TC_iff T.tc).1 h)
  have key : ∀ u, u ∉ J → u ∉ H.D → (factor H J).Reachable u (u * (a * x)) := by
    intro u hu hD
    refine (H.reach_a T u).trans (H.corner T hu fun h => hD ?_)
    have := H.D.mul_mem h H.a_mem
    rwa [H.aa] at this
  by_cases hD : g ∈ H.D
  · have hga := H.D.mul_mem hD H.a_mem
    have n1 : g * (a * x) ∉ H.D := fun h => H.disj1 h hga (by group)
    have n2 : g * (a * x) * (a * x) ∉ H.D := by
      have e : g * (a * x) * (a * x) = g * a * (a * zz a x) * (x * x) := by
        have := H.x_ax
        calc g * (a * x) * (a * x) = g * a * (x * (a * x)) := by group
          _ = _ := by rw [this]; group
      exact fun h => H.disj2 h (H.D.mul_mem hga (H.D.mul_mem H.a_mem H.z_mem)) e
    have := (key _ hj1 n1).trans (key _ hj2 n2)
    rw [H.ttt] at this
    exact this.symm
  · exact key g hg hD

lemma reach_D {d : G} (hd : d ∈ H.D) : (factor H J).Reachable 1 d := by
  have hz : ∀ d ∈ H.D, (factor H J).Reachable d (d * zz a x) := by
    intro d hd
    have hdz := H.D.mul_mem hd H.z_mem
    have h1 := H.reach_t T (H.J_C T (H.D_mem_C hd))
    have h2 := H.reach_a T (d * (a * x))
    have h3 := H.reach_t T (H.J_C T (H.D_mem_C (H.D.mul_mem hdz H.a_mem)))
    have h4 := H.reach_a T (d * zz a x)
    have e : d * (a * x) * a = d * zz a x * a * (a * x) := by
      rw [H.aat, mul_assoc d _ x, z_x]; group
    rw [e] at h2
    exact (h1.trans h2).trans (h4.trans h3).symm
  have hzz : ∀ i : ℤ, (factor H J).Reachable 1 (zz a x ^ i) := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one]; exact ih.trans (hz _ (H.zpow_mem _))
    | pred i ih =>
      have := hz _ (H.zpow_mem (-(i : ℤ) - 1))
      rw [← zpow_add_one, sub_add_cancel] at this
      exact ih.trans this.symm
  obtain ⟨i, rfl | rfl⟩ := hd
  · exact hzz i
  · exact (hzz i).trans (H.reach_a T _)

lemma reach_C {g : G} (hg : g ∈ H.C) : (factor H J).Reachable 1 g := by
  obtain ⟨d, hd, rfl | rfl | rfl⟩ := hg
  · exact H.reach_D T hd
  · have hda := H.D.mul_mem hd H.a_mem
    have := (H.reach_D T hda).trans (H.reach_t T (H.J_C T (H.D_mem_C hda)))
    rwa [H.aat] at this
  · have h1 := H.reach_t T (H.J_C T (g := d * (x * x)) ⟨d, hd, Or.inr (Or.inr rfl)⟩)
    rw [mul_assoc d, H.xx_ax] at h1
    exact (H.reach_D T (H.D.mul_mem hd (H.D.inv_mem H.z_mem))).trans h1.symm

lemma factor_conn (g : G) : (factor H J).Reachable 1 g := by
  classical
  have hR := H.no_island T (R := H.V.filter fun g => g ∉ J ∧ ¬ (factor H J).Reachable 1 g) (by
      intro g hg
      simp only [Finset.mem_filter] at hg ⊢
      exact ⟨H.TC_V g hg.1, fun h => hg.2.1 ((H.TC_iff T.tc).1 h), fun h =>
        hg.2.2 (h.trans (H.reach_t T hg.2.1).symm)⟩) (Finset.filter_subset _ _)
    (fun g hg => (Finset.mem_filter.1 hg).2.1) (by
      intro g hg hj
      simp only [Finset.mem_filter] at hg ⊢
      have h1 : ¬ (factor H J).Reachable 1 (g * a) := fun h =>
        hg.2.2 (h.trans (H.reach_a T g).symm)
      exact ⟨H.mem_V.2 fun h => h1 (H.reach_C T h), hj, h1⟩)
  have h1 : ∀ g, g ∉ J → (factor H J).Reachable 1 g := by
    intro g hj
    by_cases hC : g ∈ H.C
    · exact H.reach_C T hC
    · by_contra hn
      have : g ∈ (∅ : Finset G) := by rw [← hR]; simp [H.mem_V.2 hC, hj, hn]
      simp at this
  by_cases hj : g ∈ J
  · exact (h1 _ (H.J_indep T hj)).trans (H.reach_a T g).symm
  · exact h1 g hj

/-- Lemma 3. -/
theorem hamilton_of_tree :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, x} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine ham_of_factor (factor H J) _ ?_ (H.factor_deg T) (H.factor_conn T)
  intro u v huv
  have hne := huv.ne
  rcases huv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, a, by simp, Or.inl h.symm⟩
  · exact (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, x, by simp, Or.inl h.symm⟩
  · exact (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, x, by simp, Or.inr h⟩

end Setup
end Zigzag
