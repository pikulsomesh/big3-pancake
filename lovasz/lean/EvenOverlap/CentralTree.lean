import EvenOverlap.CentralReach
import Explode.TreeEven

/-! The tree for the exploded 2-factor of `Central.lean`: right multiplication by the reflection
exchanges the two cycles over a pair of neighbours of `D`. -/

namespace EvenOverlap

universe u

open Finset HardCase TheoremD Explode
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (I : Invs a b c) {n : ℤ} (R : Ref a b c D n)
include H

/-- `D ∩ aDa` is normalised by `b`. -/
lemma Ref.bnorm (R : Ref a b c D n) : BNorm a b D := by
  intro x hx hxa
  obtain ⟨j, rfl | rfl⟩ := D_form H hx
  · rw [R.rot] at hxa
    rw [bs H, mul_assoc ((c * b) ^ (-j)), H.b2, mul_one, R.rot]; exact dvd_neg.2 hxa
  · have e : (c * b) ^ j * c = (c * b) ^ (j + 1) * b := by rw [sc H, add_sub_cancel_right]
    rw [e, R.ref] at hxa
    have e2 : b * ((c * b) ^ j * c) * b = (c * b) ^ (-(j + 1)) * b := by
      rw [e, ← mul_assoc, bs H]; simp only [mul_assoc, H.b2, mul_one]
    rw [e2, R.ref]
    obtain ⟨k, hk⟩ := hxa
    exact ⟨-k - 1, by rw [show j + 1 = 2 * n * k + n by linarith]; ring⟩

include I in
/-- A point other than `D` and its neighbours is one cycle. -/
lemma out_cycle [Fintype G] {x y : G} (hp : ¬ ∃ q, Pr a b D (rep a D x) q)
    (h : rep a D y = rep a D x ∨ Pr a b D (rep a D x) (rep a D y)) : Re a b c D x y := by
  have h := h.resolve_right fun h => hp ⟨_, h⟩
  have hx : x ∉ D := fun hx => hp ⟨_, x, hx, by rw [rep, ite_eq_left hx], rfl⟩
  have hy : y ∉ D := fun hy => hp ⟨_, y, hy, by rw [← h, rep, ite_eq_left hy], rfl⟩
  rw [rep, rep, ite_eq_right hx, ite_eq_right hy] at h
  have hout : ∀ g : G, (g : G ⧸ D) = x → ((1 : G) : G ⧸ D) ∉ tri a b D g := by
    intro g hg h1
    have hgx : ((g : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]
    obtain ⟨e, he, he', -⟩ := flag2 H h1 hgx (fun h => hx (mk_iff.1 (h.trans hg)))
    refine hp ⟨_, e, mk_iff.1 he.symm, ?_, rfl⟩
    rw [rep, ite_eq_right hx, ← hg, he']
  have hall : ∀ d ∈ Subgroup.closure ({b, c} : Set G), Re a b c D x (x * d) := by
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y := by
      rintro y (rfl | rfl)
      exacts [ib H, ic H]
    have st : ∀ d ∈ Subgroup.closure ({b, c} : Set G), ∀ y ∈ ({b, c} : Set G),
        Re a b c D x (x * d) → Re a b c D x (x * (d * y)) := by
      intro d hd y hy ih
      have hd' : d ∈ D := by rw [H.D_eq]; exact hd
      have h1 : ((x * d : G) : G ⧸ D) = x := QuotientGroup.mk_mul_of_mem x hd'
      rw [← mul_assoc]
      rcases hy with rfl | rfl
      · exact ih.trans (step_b H I (hout _ h1))
      · exact ih.trans (step_c H I fun h => hx ((D.mul_mem_cancel_right hd').1 h))
    intro d hd
    induction hd using Subgroup.closure_induction_right with
    | one => rw [mul_one]
    | mul_right d hd y hy ih => exact st d hd y hy ih
    | mul_inv_cancel d hd y hy ih => rw [hs y hy]; exact st d hd y hy ih
  have h1 := hall (x⁻¹ * y) (by rw [← H.D_eq]; exact QuotientGroup.eq.1 h.symm)
  rwa [mul_inv_cancel_left] at h1

include R

/-- The reflection commutes with `ba`. -/
lemma r_ba : (c * b) ^ n * b * b * a = b * a * ((c * b) ^ n * b) := by
  have h : a * (b * (c * b) ^ n) * a = (c * b) ^ n * b := by
    rw [← R.cen]; simp only [mul_assoc, H.a2, ← mul_assoc a a, one_mul, mul_one]
  calc (c * b) ^ n * b * b * a = (c * b) ^ n * a := by simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul]
    _ = b * a * (a * (b * (c * b) ^ n) * a) := by
        simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, ← mul_assoc b b, H.b2]
    _ = _ := by rw [h]

/-- Right multiplication by the reflection does not change the triple. -/
lemma r_tri (g : G) : tri a b D (g * ((c * b) ^ n * b)) = tri a b D g := by
  have hr : (c * b) ^ n * b ∈ D := D.mul_mem (s_mem H n) H.b_mem
  have hr2 : b * (c * b) ^ n ∈ D := D.mul_mem H.b_mem (s_mem H n)
  have e1 : (c * b) ^ n * b * a = a * (b * (c * b) ^ n) := by
    rw [← R.cen]; simp only [← mul_assoc, H.a2, one_mul]
  have h1 : ((g * ((c * b) ^ n * b) : G) : G ⧸ D) = (g : G) := QuotientGroup.mk_mul_of_mem g hr
  have h2 : ((g * ((c * b) ^ n * b) * a : G) : G ⧸ D) = (g * a : G) := by
    rw [mul_assoc g, e1, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ hr2
  have h3 : ((g * ((c * b) ^ n * b) * b * a : G) : G ⧸ D) = (g * b * a : G) := by
    have : g * ((c * b) ^ n * b) * b * a = g * b * a * ((c * b) ^ n * b) := by
      have := r_ba H R
      calc _ = g * ((c * b) ^ n * b * b * a) := by simp only [mul_assoc]
        _ = _ := by rw [this]; simp only [mul_assoc]
    rw [this]; exact QuotientGroup.mk_mul_of_mem _ hr
  unfold tri
  rw [h1, h2, h3]

/-- Right multiplication by the reflection leads from `C0` to `C1` and back. -/
lemma r_flip {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {x g : G} (hx : x ∈ D)
    (hg : (g : G ⧸ D) = (x * a : G)) (ht : ((1 : G) : G ⧸ D) ∉ tri a b D g) :
    C0 a b c n x (g * ((c * b) ^ n * b)) ↔ ¬ C0 a b c n x g := by
  have hn := R.pos
  have key : ∃ i j, Seg a b c x g i ∧ Seg a b c x (g * ((c * b) ^ n * b)) j ∧
      (j / n = i / n + 1 ∨ j / n = i / n - 1) := by
    obtain ⟨j, hj⟩ := D_form H (QuotientGroup.eq.1 hg.symm)
    rcases hj with hj | hj
    · have e : g = x * a * (c * b) ^ j := by rw [← hj, mul_inv_cancel_left]
      refine ⟨j, j + n - 1, Or.inl e, Or.inr ?_, Or.inl ?_⟩
      · rw [e, mul_assoc _ _ c, ← sc H, zpow_add]; simp only [mul_assoc]
      · have h1 : ¬ n ∣ j + n := by
          rw [dvd_add_self_right, ← tog H R hx, ← e]; exact ht
        rw [div_pred hn h1, show j + n = j + n * 1 by ring, Int.add_mul_ediv_left _ _ hn.ne']
    · have e : g = x * a * (c * b) ^ j * c := by rw [mul_assoc, ← hj, mul_inv_cancel_left]
      refine ⟨j, j + 1 - n, Or.inr e, Or.inl ?_, Or.inr ?_⟩
      · have : (c * b) ^ j * c = (c * b) ^ (j + 1) * b := by rw [sc H, add_sub_cancel_right]
        rw [e, mul_assoc (x * a), this, sub_eq_add_neg, zpow_add _ (j + 1)]
        have h2 : b * ((c * b) ^ n * b) = (c * b) ^ (-n) := by
          rw [← mul_assoc, bs H, mul_assoc, H.b2, mul_one]
        rw [mul_assoc (x * a), mul_assoc _ b, h2]
      · have h1 : ¬ n ∣ j + 1 := by
          rw [← tog' H R hx, ← e]; exact ht
        have h2 := div_pred hn h1
        rw [add_sub_cancel_right] at h2
        rw [h2, show j + 1 - n = j + 1 + n * (-1) by ring, Int.add_mul_ediv_left _ _ hn.ne']; ring
  obtain ⟨i, j, h1, h2, h3⟩ := key
  rcases Int.even_or_odd (i / n) with h4 | h4
  · have h5 : Odd (j / n) := by
      rcases h3 with h3 | h3 <;> rw [h3]
      exacts [h4.add_one, h4.sub_odd odd_one]
    exact iff_of_false (C1.not H R xb xc hx ⟨j, h5, Or.inl h2⟩)
      (not_not_intro (Or.inl ⟨i, h4, Or.inl h1⟩))
  · have h5 : Even (j / n) := by
      rcases h3 with h3 | h3 <;> rw [h3]
      exacts [h4.add_one, h4.sub_odd odd_one]
    exact iff_of_true (Or.inl ⟨j, h5, Or.inl h2⟩) (C1.not H R xb xc hx ⟨i, h4, Or.inl h1⟩)

variable [Fintype G]

/-- the vertex of a cycle -/
noncomputable def pc (C : Cy a b c D) : VV a b D :=
  C.lift (vv H) fun _ _ p _ => vv_reach H (R.bnorm H) ⟨p⟩

lemma pc_cy (g : G) : pc H R (cy a b c D g) = vv H g := rfl

/-- the other cycle over the same vertex -/
noncomputable def oth (C : Cy a b c D) : Cy a b c D :=
  if h : ∃ C', C' ≠ C ∧ pc H R C' = pc H R C then h.choose else C

lemma pc_oth (C : Cy a b c D) : pc H R (oth H R C) = pc H R C := by
  unfold oth
  split_ifs with h
  exacts [h.choose_spec.2, rfl]

/-- the partner hexagon -/
def par (t : TT a b D) : TT a b D := ⟨t.1 * ((c * b) ^ n * b), by rw [r_tri H R]; exact t.2⟩

/-- The vertices of a hexagon are the images of its cycles. -/
lemma tv_image (t : TT a b D) : tv t = (tcy (c := c) t).image (pc H R) := by
  have hK := R.bnorm H
  have key : ∀ g : G, (g : G ⧸ D) ∈ tri a b D t.1 → ∀ W : VV a b D, (g : G ⧸ D) ∈ W.1 ↔ W = vv H g :=
    fun g hg W => ⟨fun h => V_eq H hK h (vv_mem H hg), fun h => h ▸ vv_mem H hg⟩
  ext W
  simp only [tv, tcy, mem_filter, mem_univ, true_and, image_insert, image_singleton, pc_cy,
    mem_insert, mem_singleton]
  rw [← key t.1 (by simp [tri]), ← key (t.1 * a) (by simp [tri]), ← key (t.1 * b * a) (by simp [tri])]
  simp [tri]

include I
variable {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
include xb xc

/-- Over a pair there are exactly two cycles. -/
lemma two_over {C C' : Cy a b c D} (h1 : ww (pc H R C) = 2) (h : pc H R C = pc H R C') :
    oth H R C ≠ C ∧ (C' = C ∨ C' = oth H R C) := by
  have hK := R.bnorm H
  induction C using SimpleGraph.ConnectedComponent.ind with | _ g
  change ww (vv H g) = 2 at h1
  have hp : ∃ q, Pr a b D (rep a D g) q := by
    rcases V_cases H hK (vv H g) with h2 | h2
    · omega
    · exact h2.2 _ (mem_vt _)
  obtain ⟨q, x, hx, hgx, rfl⟩ := hp
  have ovr : ∀ g', vv H g = vv H g' → rep a D g' = (x * a : G) ∨ rep a D g' = (x * b * a : G) := by
    intro g' h
    rw [vv_eq H hK, hgx] at h
    exact h.imp_right fun h => h.unique H hK ⟨x, hx, rfl, rfl⟩
  have ne : ∃ C', C' ≠ cy a b c D g ∧ pc H R C' = pc H R (cy a b c D g) := by
    have hr : ∀ j : ℤ, rep a D (x * a * (c * b) ^ j) = (x * a : G) := fun j => by
      rw [rep, ite_eq_right (xs_notMem H hx j)]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H j)
    have hvv : ∀ j : ℤ, vv H (x * a * (c * b) ^ j) = vv H g := fun j => by
      rw [vv_eq H hK, hr, hgx]; exact Or.inl rfl
    have p0 : C0 a b c n x (x * a * (c * b) ^ (0 : ℤ)) :=
      Or.inl ⟨0, by simp, Or.inl (Or.inl rfl)⟩
    have p1 : ¬ C0 a b c n x (x * a * (c * b) ^ n) :=
      C1.not H R xb xc hx ⟨n, by rw [Int.ediv_self R.pos.ne']; exact odd_one, Or.inl (Or.inl rfl)⟩
    by_cases h2 : C0 a b c n x g
    · refine ⟨cy a b c D (x * a * (c * b) ^ n), fun h3 => p1 ?_, hvv _⟩
      exact ((pair_iff H I R xb xc hx (ovr _ (hvv _).symm) (Or.inl hgx)).1 (cy_eq.1 h3)).2 h2
    · refine ⟨cy a b c D (x * a * (c * b) ^ (0 : ℤ)), fun h3 => h2 ?_, hvv _⟩
      exact ((pair_iff H I R xb xc hx (ovr _ (hvv _).symm) (Or.inl hgx)).1 (cy_eq.1 h3)).1 p0
  have h2 : oth H R (cy a b c D g) = ne.choose := dite_eq_left ne
  have h3 := ne.choose_spec
  rw [← h2] at h3
  refine ⟨h3.1, ?_⟩
  change C' = cy a b c D g ∨ C' = oth H R (cy a b c D g)
  generalize oth H R (cy a b c D g) = E at h3
  induction C' using SimpleGraph.ConnectedComponent.ind with | _ g1
  induction E using SimpleGraph.ConnectedComponent.ind with | _ g2
  change vv H g = vv H g1 at h
  change cy a b c D g2 ≠ cy a b c D g ∧ vv H g2 = vv H g at h3
  change cy a b c D g1 = cy a b c D g ∨ cy a b c D g1 = cy a b c D g2
  have k0 : rep a D g = (x * a : G) ∨ rep a D g = (x * b * a : G) := Or.inl hgx
  have k1 := ovr _ h
  have k2 := ovr _ h3.2.symm
  rw [Ne, cy_eq, pair_iff H I R xb xc hx k2 k0] at h3
  rw [cy_eq, cy_eq, pair_iff H I R xb xc hx k1 k0, pair_iff H I R xb xc hx k1 k2]
  have h4 := h3.1
  generalize C0 a b c n x g = P at h4 ⊢
  generalize C0 a b c n x g1 = P1 at h4 ⊢
  generalize C0 a b c n x g2 = P2 at h4 ⊢
  clear * - h4
  tauto

omit xb xc in
lemma one_over {C C' : Cy a b c D} (h1 : ww (pc H R C) = 1) (h : pc H R C = pc H R C') : C' = C := by
  have hK := R.bnorm H
  induction C using SimpleGraph.ConnectedComponent.ind with | _ g
  induction C' using SimpleGraph.ConnectedComponent.ind with | _ g'
  change ww (vv H g) = 1 at h1
  change vv H g = vv H g' at h
  refine cy_eq.2 (SimpleGraph.Reachable.symm (out_cycle H I ?_ ((vv_eq H hK).1 h)))
  rcases V_cases H hK (vv H g) with h2 | h2
  · exact h2.2 _ (mem_vt _)
  · omega

/-- Right multiplication by the reflection exchanges the cycles. -/
lemma r_oth {g : G} (ht : ((1 : G) : G ⧸ D) ∉ tri a b D g) :
    cy a b c D (g * ((c * b) ^ n * b)) = oth H R (cy a b c D g) := by
  have hK := R.bnorm H
  have hgD : g ∉ D := fun h => ht ((one_mem_tri H).2 (Or.inl h))
  have hr : (c * b) ^ n * b ∈ D := D.mul_mem (s_mem H n) H.b_mem
  have hrep : rep a D (g * ((c * b) ^ n * b)) = rep a D g := by
    rw [rep, rep, ite_eq_right hgD, ite_eq_right fun h => hgD ((D.mul_mem_cancel_right hr).1 h)]
    exact QuotientGroup.mk_mul_of_mem g hr
  have hvv : vv H g = vv H (g * ((c * b) ^ n * b)) := (vv_eq H hK).2 (Or.inl hrep)
  rcases V_cases H hK (vv H g) with h2 | h2
  · have h3 : ∀ C', pc H R C' = pc H R (cy a b c D g) → C' = cy a b c D g := fun C' h =>
      one_over H I R h2.1 h.symm
    rw [h3 (oth H R (cy a b c D g)) (pc_oth H R _), h3 (cy a b c D (g * ((c * b) ^ n * b))) hvv.symm]
  · obtain ⟨q, x, hx, hgx, rfl⟩ := h2.2 _ (mem_vt (rep_ne H g))
    refine ((two_over H I R xb xc (C := cy a b c D g)
      (C' := cy a b c D (g * ((c * b) ^ n * b))) h2.1 hvv).2).resolve_left fun h => ?_
    have h4 := (pair_iff H I R xb xc hx (Or.inl (hrep.trans hgx)) (Or.inl hgx)).1 (cy_eq.1 h)
    have h5 : (g : G ⧸ D) = (x * a : G) := by rw [← hgx, rep, ite_eq_right hgD]
    have h6 := r_flip H R xb xc hx h5 ht
    tauto

/-- The cycles are a double cover of the vertices. -/
lemma dbl : Dbl (tv (a := a) (b := b) (D := D)) ww (tcy (c := c)) (pc H R) (oth H R) (par H R) := by
  have hK := R.bnorm H
  refine ⟨tv_image H R, fun t => card_le_three, ?_, fun _ _ => one_over H I R,
    fun _ _ => two_over H I R xb xc, pc_oth H R, ?_, ?_⟩
  · intro W
    obtain ⟨g, rfl⟩ := vv_surj H hK W
    exact ⟨cy a b c D g, rfl⟩
  · intro t t' h
    exact TT.ext (mul_right_cancel (congrArg TT.fl h))
  · intro t
    have t1 := t.2
    have t2 : ((1 : G) : G ⧸ D) ∉ tri a b D (t.1 * a) := by rw [H.tri_a]; exact t1
    have t3 : ((1 : G) : G ⧸ D) ∉ tri a b D (t.1 * b * a) := by rw [H.tri_a, H.tri_b]; exact t1
    have r1 := r_oth H I R xb xc t1
    have r2 : cy a b c D (t.1 * ((c * b) ^ n * b) * a) = oth H R (cy a b c D (t.1 * a)) := by
      have t4 : ((1 : G) : G ⧸ D) ∉ tri a b D (t.1 * a * b) := by rw [H.tri_b]; exact t2
      have e1 : t.1 * ((c * b) ^ n * b) * a = t.1 * a * b * ((c * b) ^ n * b) * b := by
        have : (c * b) ^ n * b * a = a * (b * (c * b) ^ n) := by
          rw [← R.cen]; simp only [← mul_assoc, H.a2, one_mul]
        rw [mul_assoc t.1, this]; simp only [mul_assoc, H.b2, mul_one]
      rw [e1, ← cy_eq.2 (step_b H I (g := t.1 * a * b * ((c * b) ^ n * b)) (by rw [r_tri H R]; exact t4)),
        r_oth H I R xb xc t4, cy_eq.2 (step_b H I t2)]
    have r3 : cy a b c D (t.1 * ((c * b) ^ n * b) * b * a) = oth H R (cy a b c D (t.1 * b * a)) := by
      have e2 := r_ba H R
      rw [← r_oth H I R xb xc t3, mul_assoc t.1, mul_assoc t.1, e2]; simp only [mul_assoc]
    simp only [tcy, image_insert, image_singleton, ← r1, ← r2, ← r3]; rfl

/-- The tree. The vertices are the cycles. -/
theorem exists_tree {k : ℕ} (hd : (nbrs a D).ncard = 2 * k) (hk : 42000 ≤ k)
    (hv : Even (Nat.card (G ⧸ D))) (hv' : 102 * (nbrs a D).ncard ≤ 100 * Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have hK := R.bnorm H
  have E := dbl H I R xb xc
  have S := toSysX H hK hd (by omega)
  have h1 := sum_ww H hK
  refine SysY.exists_forest (E.toSysY S (by omega) (cut₂ H hK hd hk)) ?_
  rw [E.card S.w12]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - 1, by omega⟩

end

end EvenOverlap
