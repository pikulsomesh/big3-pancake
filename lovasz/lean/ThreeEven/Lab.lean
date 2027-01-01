import EvenSmall.Refl

/-! The circles that are left if the links of the point `D` are left out and `D ∩ aDa` contains a reflection
that commutes with `a` and `b` (`THREE_ORDERS.md`, section 8). A point that is not a neighbour of `D` is one
circle. The neighbours of `D` come in pairs, and over each pair there are two circles. Every circle is named
by a point: a circle over a pair is named by the point that contains its first half. -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open Finset HardCase Explode EvenOverlap
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The other point of the pair of a neighbour of `D`. -/
noncomputable def prt (a b : G) (D : Subgroup G) (p : G ⧸ D) : G ⧸ D :=
  if h : ∃ q, Pr a b D p q then h.choose else p

/-- `g` lies on the second half of a neighbour of `D`. -/
def Od (a b c : G) (D : Subgroup G) (n : ℤ) (g : G) : Prop := ∃ x ∈ D, ∃ j, Odd (j / n) ∧ Seg a b c x g j

/-- The point that names the circle of `g`. -/
noncomputable def lab (a b c : G) (D : Subgroup G) (n : ℤ) (g : G) : G ⧸ D :=
  if Od a b c D n g then prt a b D g else g

section arith

lemma odd_div {n i j : ℤ} (hn : 0 < n) (h : 2 * n ∣ i - j) : Odd (i / n) ↔ Odd (j / n) := by
  obtain ⟨k, hk⟩ := h
  rw [show i = j + n * (2 * k) by linarith, Int.add_mul_ediv_left _ _ hn.ne', Int.odd_add]
  exact ⟨fun h => h.2 (even_two_mul k), fun h => ⟨fun _ => even_two_mul k, fun _ => h⟩⟩

lemma neg_div {n j : ℤ} (hn : 0 < n) : (-j - 1) / n = -(j / n) - 1 := by
  have h1 := Int.emod_add_mul_ediv j n
  have h2 := Int.emod_nonneg j hn.ne'
  have h3 := Int.emod_lt_of_pos j hn
  have h5 : (-(j / n) - 1) * n = -(n * (j / n)) - n := by ring
  rw [Int.ediv_eq_iff_of_pos hn]
  constructor <;> linarith

end arith

section
variable (H : Pts a b c D) {n : ℤ} (R : Ref a b c D n)
include H

lemma prt_pr (hK : BNorm a b D) {p q : G ⧸ D} (h : Pr a b D p q) : prt a b D p = q := by
  have h1 : ∃ q, Pr a b D p q := ⟨q, h⟩
  unfold prt
  rw [dite_eq_left h1]
  exact h1.choose_spec.unique H hK h

omit H in
lemma prt_no {p : G ⧸ D} (h : ¬ ∃ q, Pr a b D p q) : prt a b D p = p := by
  unfold prt; rw [dite_eq_right h]

lemma prt_ne (hK : BNorm a b D) {p : G ⧸ D} (hp : p ≠ ((1 : G) : G ⧸ D)) :
    prt a b D p ≠ ((1 : G) : G ⧸ D) := by
  by_cases h : ∃ q, Pr a b D p q
  · obtain ⟨q, h⟩ := h
    rw [prt_pr H hK h]; exact ((h.symm H).ne H).2
  · rwa [prt_no h]

lemma prt_prt (hK : BNorm a b D) (p : G ⧸ D) : prt a b D (prt a b D p) = p := by
  by_cases h : ∃ q, Pr a b D p q
  · obtain ⟨q, h⟩ := h
    rw [prt_pr H hK h, prt_pr H hK (h.symm H)]
  · rw [prt_no h, prt_no h]

lemma seg_pt {x g : G} {j : ℤ} (h : Seg a b c x g j) : (g : G ⧸ D) = (x * a : G) := by
  rcases h with rfl | rfl
  · exact QuotientGroup.mk_mul_of_mem _ (s_mem H j)
  · rw [QuotientGroup.mk_mul_of_mem _ H.c_mem]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H j)

lemma exists_seg {x g : G} (h : (g : G ⧸ D) = (x * a : G)) : ∃ j, Seg a b c x g j := by
  obtain ⟨j, hj⟩ := D_form H (QuotientGroup.eq.1 h.symm)
  refine ⟨j, hj.imp (fun h => ?_) fun h => ?_⟩
  · rw [← h, mul_inv_cancel_left]
  · rw [mul_assoc, ← h, mul_inv_cancel_left]

include R

/-- The numbers of one element. -/
lemma seg_num {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {x g : G} {i j : ℤ} (h1 : Seg a b c x g i)
    (h2 : Seg a b c x g j) : 2 * n ∣ i - j := by
  have xs : ∀ j : ℤ, χ ((c * b) ^ j) = 1 := fun j => by simp [xb, xc]
  have k1 : ∀ i j : ℤ, (c * b) ^ i = (c * b) ^ j → 2 * n ∣ i - j := by
    intro i j e
    rw [← R.rot, zpow_sub, e, mul_inv_cancel, mul_one, H.a2]; exact D.one_mem
  have k2 : ∀ i j : ℤ, (c * b) ^ i ≠ (c * b) ^ j * c := by
    intro i j e
    have := congrArg χ e
    rw [map_mul, xs, xs, xc] at this
    exact absurd this (by decide)
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact k1 _ _ (mul_left_cancel h2)
  · rw [mul_assoc (x * a) _ c] at h2; exact (k2 i j (mul_left_cancel h2)).elim
  · rw [mul_assoc (x * a) _ c] at h2; exact (k2 j i (mul_left_cancel h2).symm).elim
  · exact k1 _ _ (mul_left_cancel (mul_right_cancel h2))

/-- The half does not depend on the element of `D`. -/
lemma seg_move {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {x x' g : G} {i j : ℤ} (hx : x ∈ D) (hx' : x' ∈ D)
    (h : Seg a b c x g i) (h' : Seg a b c x' g j) : Odd (i / n) ↔ Odd (j / n) := by
  have hn := R.pos
  have h1 := (seg_pt H h).symm.trans (seg_pt H h')
  have h2 := QuotientGroup.eq.1 h1
  rw [show (x * a)⁻¹ * (x' * a) = a * (x⁻¹ * x') * a by rw [mul_inv_rev, ia H]; group] at h2
  obtain ⟨l, hl⟩ := D_form H (D.mul_mem (D.inv_mem hx) hx')
  rcases hl with hl | hl
  · rw [hl, R.rot] at h2
    have e : x' * a = x * a * (c * b) ^ (-l) := by
      rw [← a_rot H R h2, ← hl]
      simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, mul_inv_cancel_left]
    have h3 : Seg a b c x g (-l + j) := by
      unfold Seg at h' ⊢
      rw [e] at h'
      simpa only [zpow_add, mul_assoc] using h'
    rw [odd_div hn (seg_num H R xb xc h h3)]
    exact odd_div hn ⟨-(l / (2 * n)), by
      obtain ⟨k, rfl⟩ := h2
      rw [Int.mul_ediv_cancel_left _ (by omega)]; ring⟩
  · have e0 : (c * b) ^ l * c = (c * b) ^ (l + 1) * b := by rw [sc H, add_sub_cancel_right]
    rw [hl, e0, R.ref] at h2
    have e : x' * a = x * a * ((c * b) ^ (-(l + 1)) * b) := by
      rw [← a_ref H R h2, ← e0, ← hl]
      simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, mul_inv_cancel_left]
    have e1 : ∀ j : ℤ, x' * a * (c * b) ^ j = x * a * (c * b) ^ (-(l + 1) + -j - 1) * c := fun j => by
      rw [e, mul_assoc (x * a), mul_assoc _ b, bs H, ← mul_assoc ((c * b) ^ (-(l + 1))), ← zpow_add, sc H,
        ← mul_assoc]
    have h3 : Seg a b c x g (-(l + 1) + -j - 1) := by
      unfold Seg at h' ⊢
      rw [e1] at h'
      rw [mul_assoc _ c c, H.c2, mul_one] at h'
      exact h'.symm
    rw [odd_div hn (seg_num H R xb xc h h3)]
    obtain ⟨k, hk⟩ := h2
    rw [show -(l + 1) + -j - 1 = (-j - 1) + n * (-(2 * k) - 1) by linarith, Int.add_mul_ediv_left _ _ hn.ne',
      neg_div hn, show -(j / n) - 1 + (-(2 * k) - 1) = -(j / n) + 2 * (-k - 1) by ring, Int.odd_add, odd_neg]
    exact ⟨fun h => h.2 (even_two_mul _), fun h => ⟨fun _ => even_two_mul _, fun _ => h⟩⟩

variable {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
include xb xc

lemma od_iff {x g : G} {j : ℤ} (hx : x ∈ D) (h : Seg a b c x g j) : Od a b c D n g ↔ Odd (j / n) :=
  ⟨fun ⟨_, hx', _, h1, h2⟩ => (seg_move H R xb xc hx' hx h2 h).1 h1, fun h1 => ⟨x, hx, j, h1, h⟩⟩

lemma lab_odd {x g : G} {j : ℤ} (hx : x ∈ D) (h : Seg a b c x g j) (ho : Odd (j / n)) :
    lab a b c D n g = (x * b * a : G) := by
  rw [lab, ite_eq_left ((od_iff H R xb xc hx h).2 ho), seg_pt H h, prt_pr H (R.bnorm H) ⟨x, hx, rfl, rfl⟩]

lemma lab_even {x g : G} {j : ℤ} (hx : x ∈ D) (h : Seg a b c x g j) (ho : ¬ Odd (j / n)) :
    lab a b c D n g = (x * a : G) := by
  rw [lab, ite_eq_right (mt (od_iff H R xb xc hx h).1 ho), seg_pt H h]

omit R xb xc H in
lemma lab_out {g : G} (h : ¬ ∃ q, Pr a b D (g : G ⧸ D) q) : lab a b c D n g = g := by
  unfold lab; rw [prt_no h, ite_self]

omit xb xc in
lemma lab_ne {g : G} (hg : g ∉ D) : lab a b c D n g ≠ ((1 : G) : G ⧸ D) := by
  have h1 : (g : G ⧸ D) ≠ ((1 : G) : G ⧸ D) := fun h => hg (mk_iff.1 h.symm)
  unfold lab
  split_ifs
  exacts [prt_ne H (R.bnorm H) h1, h1]

omit R xb xc H in
/-- The name depends only on the point and the half. -/
lemma lab_congr {g g' : G} (h : (g : G ⧸ D) = g') (h' : Od a b c D n g ↔ Od a b c D n g') :
    lab a b c D n g = lab a b c D n g' := by
  unfold lab; simp only [h, h']

omit R xb xc in
lemma lab_c (g : G) : lab a b c D n (g * c) = lab a b c D n g := by
  refine lab_congr (QuotientGroup.mk_mul_of_mem _ H.c_mem) ?_
  have key : ∀ g, Od a b c D n g → Od a b c D n (g * c) := by
    rintro g ⟨x, hx, j, h1, rfl | rfl⟩
    · exact ⟨x, hx, j, h1, Or.inr rfl⟩
    · exact ⟨x, hx, j, h1, Or.inl (by rw [mul_assoc _ c c, H.c2, mul_one])⟩
  refine ⟨fun h => ?_, key g⟩
  have := key _ h
  rwa [mul_assoc, H.c2, mul_one] at this

omit xb xc in
/-- A diagonal away from `D` stays on its circle. -/
lemma lab_b {g : G} (hg : ((1 : G) : G ⧸ D) ∉ tri a b D g) : lab a b c D n (g * b) = lab a b c D n g := by
  refine lab_congr (QuotientGroup.mk_mul_of_mem _ H.b_mem) ?_
  have hn := R.pos
  have key : ∀ g, ((1 : G) : G ⧸ D) ∉ tri a b D g → Od a b c D n g → Od a b c D n (g * b) := by
    rintro g hg ⟨x, hx, j, h1, rfl | rfl⟩
    · rw [tog H R hx] at hg
      exact ⟨x, hx, j - 1, by rwa [div_pred hn hg], Or.inr (by rw [mul_assoc (x * a), sc H, ← mul_assoc])⟩
    · rw [tog' H R hx] at hg
      refine ⟨x, hx, j + 1, ?_, Or.inl (by rw [mul_assoc (x * a), mul_assoc (x * a), sc' H])⟩
      have := div_pred hn hg
      rwa [← this, add_sub_cancel_right]
  refine ⟨fun h => ?_, key g hg⟩
  have := key _ (by rwa [H.tri_b]) h
  rwa [H.bb] at this

omit R xb xc in
lemma seg0 (x : G) : Seg a b c x (x * a) 0 := Or.inl (by rw [zpow_zero, mul_one])

omit R xb xc in
lemma segm (x : G) : Seg a b c x (x * a * b) (-1) := Or.inr (by
  rw [zpow_neg_one, mul_inv_rev, ib H, ic H, ← mul_assoc, mul_assoc _ c c, H.c2, mul_one])

/-- The circles of the four other vertices of a hexagon at `D`. -/
lemma lab_at {x : G} (hx : x ∈ D) : lab a b c D n (x * a) = (x * a : G) ∧
    lab a b c D n (x * a * b) = (x * b * a : G) ∧ lab a b c D n (x * b * a) = (x * b * a : G) ∧
    lab a b c D n (x * b * a * b) = (x * a : G) := by
  have hn := R.pos
  have h0 : ¬ Odd ((0 : ℤ) / n) := by rw [Int.zero_ediv]; decide
  have h1 : Odd ((-1 : ℤ) / n) := by
    have := neg_div (j := 0) hn
    rw [neg_zero, zero_sub, Int.zero_ediv, neg_zero, zero_sub] at this
    rw [this]; decide
  have hxb := D.mul_mem hx H.b_mem
  refine ⟨lab_even H R xb xc hx (seg0 H x) h0, lab_odd H R xb xc hx (segm H x) h1,
    lab_even H R xb xc hxb (seg0 H _) h0, ?_⟩
  have := lab_odd H R xb xc hxb (segm H (x * b)) h1
  rwa [H.bb] at this

/-- Right multiplication by the reflection exchanges the two circles over a pair. -/
lemma lab_r {g : G} (ht : ((1 : G) : G ⧸ D) ∉ tri a b D g) :
    lab a b c D n (g * ((c * b) ^ n * b)) = prt a b D (lab a b c D n g) := by
  have hn := R.pos
  have hK := R.bnorm H
  have hr : (c * b) ^ n * b ∈ D := D.mul_mem (s_mem H n) H.b_mem
  have hp : ((g * ((c * b) ^ n * b) : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem _ hr
  by_cases h : ∃ q, Pr a b D (g : G ⧸ D) q
  swap
  · rw [lab_out h, lab_out (by rw [hp]; exact h), hp, prt_no h]
  obtain ⟨q, x, hx, hg, rfl⟩ := h
  obtain ⟨i, j, h1, h2, h3⟩ : ∃ i j, Seg a b c x g i ∧ Seg a b c x (g * ((c * b) ^ n * b)) j ∧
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
  have hpq : Pr a b D ((x * a : G) : G ⧸ D) (x * b * a : G) := ⟨x, hx, rfl, rfl⟩
  have h4 : Odd (j / n) ↔ ¬ Odd (i / n) := by
    rcases h3 with h3 | h3 <;> rw [h3, Int.odd_iff, Int.odd_iff] <;> omega
  by_cases h5 : Odd (i / n)
  · rw [lab_odd H R xb xc hx h1 h5, lab_even H R xb xc hx h2 (by rwa [h4, not_not]), prt_pr H hK (hpq.symm H)]
  · rw [lab_even H R xb xc hx h1 h5, lab_odd H R xb xc hx h2 (h4.2 h5), prt_pr H hK hpq]

end

end ThreeEven
