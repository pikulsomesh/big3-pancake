import ReflAbel.Curve

/-! The cycles of the 2-factor: single points, the cycle of the curve, and two cycles through the bands. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Uc Rx Ord)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {v t : ℕ}

/-- The two kinds of cut edges. -/
noncomputable abbrev ct (a b c : G) (k : ZMod 3) (s : Bool) : G := Uc a b c (cu a b c) k 1 s

namespace Tor
variable (T : Tor a b c r D χ v t)
include T

lemma X_nat (i : ℕ) : X b c ^ (i : ℤ) = (c * b) ^ (2 * i) := by rw [zpow_natCast, X, ← pow_mul]

lemma ct_next (k : ZMod 3) : ct a b c k true = ct a b c (k + 1) false * (c * b) ^ (2 * v) := by
  rw [← T.X_nat]; exact T.Uc_next k

lemma ct_pt (k : ZMod 3) : ((ct a b c (k + 1) false : G) : G ⧸ D) = ct a b c k true := by
  rw [T.ct_next k, p_pow T.H]

variable (v0 : 0 < v) (vt : v < t)
include v0 vt

lemma ndvd : ¬ (t : ℤ) ∣ (v : ℤ) := fun h => by
  have := Int.le_of_dvd (by omega) h
  omega

lemma ct_next' (k : ZMod 3) : ct a b c (k + 1) false = ct a b c k true * (c * b) ^ (2 * t - 2 * v) := by
  rw [T.ct_next k, mul_assoc, ← pow_add, show 2 * v + (2 * t - 2 * v) = 2 * t by omega, ← T.ord, pow_orderOf_eq_one,
    mul_one]

variable (I : Invs a b c) [Finite G]
include I

lemma cut_ct {x : G} (h : Cut a b c (cu a b c) (fun _ => 2 - 1) (fun _ => False) x) : ∃ k s, x = ct a b c k s := by
  obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc T.H T.xa T.xb T.xc (T.rg (T.ndvd v0 vt)) h
  obtain rfl : j = 1 := by omega
  exact ⟨k, s, rfl⟩

lemma ct_cut (k : ZMod 3) (s : Bool) : Cut a b c (cu a b c) (fun _ => 2 - 1) (fun _ => False) (ct a b c k s) :=
  Uc_cut T.H T.xa T.xb T.xc (T.rg (T.ndvd v0 vt)) s one_pos one_lt_two

/-- The cut edges at a point. -/
lemma ct_at {k l : ZMod 3} {s : Bool} (h : ((ct a b c l s : G) : G ⧸ D) = ct a b c k true) :
    ct a b c l s = ct a b c k true ∨ ct a b c l s = ct a b c (k + 1) false := by
  cases s
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by ring⟩
    rw [T.ct_pt] at h
    rw [T.Uct_inj h]; exact Or.inr rfl
  · rw [T.Uct_inj h]; exact Or.inl rfl

lemma arcF (k : ZMod 3) {l : ℕ} (hl : l < 2 * v) :
    Rx a b c (cu a b c) 2 (ct a b c (k + 1) false) (ct a b c (k + 1) false * (c * b) ^ l) ∧
    Rx a b c (cu a b c) 2 (ct a b c (k + 1) false) (ct a b c (k + 1) false * (c * b) ^ l * c) := by
  have R := T.rg (T.ndvd v0 vt)
  have o := T.ord
  refine run T.H I T.xa T.xb T.xc R (T.ct_cut v0 vt I _ _) (N := 2 * v) (fun d d0 d1 h => ?_) hl
  obtain ⟨m, s, h⟩ := T.cut_ct v0 vt I h
  have h1 : ((ct a b c m s : G) : G ⧸ D) = ct a b c k true := by rw [← h, p_pow T.H, T.ct_pt]
  rcases T.ct_at v0 vt I h1 with h2 | h2 <;> rw [h2] at h
  · rw [T.ct_next] at h
    have := pow_inj (by omega) (by omega) h; omega
  · have := pow_inj (b := b) (c := c) (u := ct a b c (k + 1) false) (j := d) (l := 0) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; exact h)
    omega

lemma arcT (k : ZMod 3) {l : ℕ} (hl : l < 2 * t - 2 * v) :
    Rx a b c (cu a b c) 2 (ct a b c k true) (ct a b c k true * (c * b) ^ l) ∧
    Rx a b c (cu a b c) 2 (ct a b c k true) (ct a b c k true * (c * b) ^ l * c) := by
  have R := T.rg (T.ndvd v0 vt)
  have o := T.ord
  refine run T.H I T.xa T.xb T.xc R (T.ct_cut v0 vt I _ _) (N := 2 * t - 2 * v) (fun d d0 d1 h => ?_) hl
  obtain ⟨m, s, h⟩ := T.cut_ct v0 vt I h
  have h1 : ((ct a b c m s : G) : G ⧸ D) = ct a b c k true := by rw [← h, p_pow T.H]
  rcases T.ct_at v0 vt I h1 with h2 | h2 <;> rw [h2] at h
  · have := pow_inj (b := b) (c := c) (u := ct a b c k true) (j := d) (l := 0) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; exact h)
    omega
  · rw [T.ct_next' v0 vt] at h
    have := pow_inj (by omega) (by omega) h; omega

/-- Over a band. -/
lemma crs (k : ZMod 3) :
    Rx a b c (cu a b c) 2 (ct a b c k false * b) (ct a b c k true) ∧
    Rx a b c (cu a b c) 2 (ct a b c k false) (ct a b c k true * b) ∧
    Rx a b c (cu a b c) 2 (ct a b c k false * b) (cu a b c k * (c * b) ^ 1) ∧
    Rx a b c (cu a b c) 2 (cu a b c k * (c * b) ^ 1 * b) (ct a b c k true) := by
  have R := T.rg (T.ndvd v0 vt)
  have C := R.cv T.H T.xb T.xc
  obtain ⟨h1, h2, h3⟩ := band_ends T.H I T.xa T.xb T.xc C (k := k) one_pos le_rfl
  have e1 : ct a b c k false = cu a b c k * (c * b) ^ 1 * a * b := by
    rw [ct, Dense.Uc, W]; simp only [Bool.false_eq_true, ite_false, mul_assoc]
  have e2 : ct a b c k true = cu a b c k * (c * b) ^ 1 * b * a := by
    rw [ct, Dense.Uc, W]; simp only [ite_true, mul_assoc]
  rw [e1, e2, T.H.bb]
  refine ⟨h2, h3, h1, step_a T.H I C (Or.inl ⟨k, 0, by omega, Or.inr ?_⟩)⟩
  exact pow_b T.H _ 0

lemma T_step (k : ZMod 3) : Rx a b c (cu a b c) 2 (ct a b c k true) (ct a b c (k + 1) true) := by
  have h1 := (T.arcT v0 vt I k (l := 2 * t - 2 * v - 1) (by omega)).2
  rw [← pow_b T.H, show 2 * t - 2 * v - 1 + 1 = 2 * t - 2 * v by omega, ← T.ct_next' v0 vt] at h1
  exact h1.trans (T.crs v0 vt I _).1

lemma F_step (k : ZMod 3) : Rx a b c (cu a b c) 2 (ct a b c (k + 1) false) (ct a b c k false) := by
  have h1 := (T.arcF v0 vt I k (l := 2 * v - 1) (by omega)).2
  rw [← pow_b T.H, show 2 * v - 1 + 1 = 2 * v by omega, ← T.ct_next] at h1
  exact h1.trans (T.crs v0 vt I _).2.1.symm

lemma T_all (k : ZMod 3) : Rx a b c (cu a b c) 2 (ct a b c k true) (ct a b c 0 true) := by
  rcases z3 k with rfl | rfl | rfl
  · exact .refl _
  · exact (T.T_step v0 vt I 1).trans (T.T_step v0 vt I 2)
  · exact T.T_step v0 vt I 2

lemma F_all (k : ZMod 3) : Rx a b c (cu a b c) 2 (ct a b c k false) (ct a b c 0 false) := by
  rcases z3 k with rfl | rfl | rfl
  · exact .refl _
  · exact T.F_step v0 vt I 0
  · exact (T.F_step v0 vt I 1).trans (T.F_step v0 vt I 0)

/-- **Every cycle** is a single point, the cycle of the curve, or one of two cycles through the bands. -/
theorem cases (x : G) : Ord a b c D (cu a b c) 2 (x : G ⧸ D) ∨ Rx a b c (cu a b c) 2 x 1 ∨
    Rx a b c (cu a b c) 2 x (ct a b c 0 true) ∨ Rx a b c (cu a b c) 2 x (ct a b c 0 false) := by
  have R := T.rg (T.ndvd v0 vt)
  have C := R.cv T.H T.xb T.xc
  have o := T.ord
  by_cases hP : ∃ k, (x : G ⧸ D) = cu a b c k
  · obtain ⟨k, hk⟩ := hP
    right
    by_cases hi : Inner b c (cu a b c) (fun _ => 2 - 1) x
    · right; left
      obtain ⟨l, j, h0, hj, h⟩ := hi
      obtain rfl : j = 1 := by have : j ≤ 1 := hj; omega
      obtain ⟨h1, -, h3, h4⟩ := T.crs v0 vt I l
      rcases h with rfl | rfl
      · exact (h3.symm.trans h1).trans (T.T_all v0 vt I l)
      · exact h4.trans (T.T_all v0 vt I l)
    · left
      have h1 := (full_P T.H I T.xa T.xb T.xc C hk hi).symm.trans (curve_P T.H I T.xa T.xb T.xc R k).symm
      rwa [cu0] at h1
  by_cases hB : ∃ k j s, 0 < j ∧ j < 2 ∧ (x : G ⧸ D) = Uc a b c (cu a b c) k j s
  · obtain ⟨k, j, s, h0, hj, h⟩ := hB
    obtain rfl : j = 1 := by omega
    right; right
    obtain ⟨m, hm⟩ : ∃ m, (x : G ⧸ D) = ct a b c (m + 1) false := by
      cases s
      · exact ⟨k - 1, by rw [sub_add_cancel]; exact h⟩
      · exact ⟨k, by rw [T.ct_pt]; exact h⟩
    obtain ⟨l, hl, h1⟩ := mem_coset T.H hm
    by_cases hlv : l < 2 * v
    · right
      obtain ⟨h2, h3⟩ := T.arcF v0 vt I m hlv
      rcases h1 with rfl | rfl
      exacts [h2.symm.trans (T.F_all v0 vt I _), h3.symm.trans (T.F_all v0 vt I _)]
    · left
      have e : ct a b c (m + 1) false * (c * b) ^ l = ct a b c m true * (c * b) ^ (l - 2 * v) := by
        rw [T.ct_next m, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [e] at h1
      obtain ⟨h2, h3⟩ := T.arcT v0 vt I m (l := l - 2 * v) (by omega)
      rcases h1 with rfl | rfl
      exacts [h2.symm.trans (T.T_all v0 vt I _), h3.symm.trans (T.T_all v0 vt I _)]
  · left
    push Not at hP hB
    exact ⟨hP, hB⟩

/-- Elements at a point of the curve that are an even number of steps from `cu k` are not inner. -/
lemma curve_out (k : ZMod 3) (i : ℤ) : ¬ Inner b c (cu a b c) (fun _ => 2 - 1) (cu a b c k * X b c ^ i) := by
  have R := T.rg (T.ndvd v0 vt)
  have o := T.ord
  have h1 : ((cu a b c k * X b c ^ i : G) : G ⧸ D) = cu a b c k := QuotientGroup.mk_mul_of_mem _ (T.XD i)
  rintro ⟨l, j, h0, hj, h⟩
  obtain rfl : j = 1 := by have : j ≤ 1 := hj; omega
  have hl : ((cu a b c k : G) : G ⧸ D) = cu a b c l := by
    rw [← h1]
    rcases h with h | h <;> rw [h]
    · exact p_pow T.H _ _
    · rw [T.H.pb, p_pow T.H]
  obtain rfl := R.B.inj _ _ hl
  have hs : χ (cu a b c k) = 1 := R.B.sign k
  rcases h with h | h
  · have h3 := mul_left_cancel h
    have h4 : (c * b) ^ (2 * i - 1) = 1 := by
      have h5 : (c * b) ^ (2 * i) = X b c ^ i := by rw [zpow_mul, X]; norm_cast
      rw [zpow_sub, h5, h3, pow_one, zpow_one, mul_inv_cancel]
    have h5 := orderOf_dvd_iff_zpow_eq_one.2 h4
    rw [o] at h5
    obtain ⟨q, hq⟩ := h5
    push_cast at hq
    have : (2 : ℤ) ∣ 1 := ⟨i - t * q, by linarith⟩
    omega
  · have h3 := congrArg χ h
    rw [map_mul, T.chiX, chi_b T.xb, chi_pow T.xb T.xc, hs] at h3
    exact absurd h3 (by decide)

lemma at_curve (k : ZMod 3) (i : ℤ) : Rx a b c (cu a b c) 2 (cu a b c k * X b c ^ i) 1 ∧
    Rx a b c (cu a b c) 2 (cu a b c k * X b c ^ i * b) 1 := by
  have R := T.rg (T.ndvd v0 vt)
  have C := R.cv T.H T.xb T.xc
  have h1 : ((cu a b c k * X b c ^ i : G) : G ⧸ D) = cu a b c k := QuotientGroup.mk_mul_of_mem _ (T.XD i)
  have h2 := T.curve_out v0 vt I k i
  have h5 := (curve_P T.H I T.xa T.xb T.xc R k).symm
  rw [cu0] at h5
  refine ⟨(full_P T.H I T.xa T.xb T.xc C h1 h2).symm.trans h5,
    (full_P T.H I T.xa T.xb T.xc C (by rw [T.H.pb]; exact h1) ?_).symm.trans h5⟩
  rintro ⟨l, j, h0, hj, h | h⟩
  · exact h2 ⟨l, j, h0, hj, Or.inr (by rw [← h, T.H.bb])⟩
  · exact h2 ⟨l, j, h0, hj, Or.inl (mul_right_cancel h)⟩

/-- The element with the first two points `P i`, `Q j`. -/
lemma curve_e1 (i : ℤ) : Rx a b c (cu a b c) 2 (Z a b c ^ i * X b c ^ (1 - i) * b * a) 1 := by
  have h := (T.at_curve v0 vt I 1 i).1
  rwa [T.r0', show i + (1 - i) = 1 by ring, zpow_one, ← mul_assoc (X b c), ← gg, ← cu1]

lemma curve_e2 (i : ℤ) : Rx a b c (cu a b c) 2 (Z a b c ^ i * X b c ^ (0 : ℤ) * a) 1 := by
  have h := (T.at_curve v0 vt I 2 (1 - i)).2
  have e : cu a b c 2 * X b c ^ (1 - i) * b = Z a b c ^ i * X b c ^ (0 : ℤ) * a := by
    calc _ = Z a b c * a * (b * X b c ^ (1 - i)) * b := by rw [T.cu2]; simp only [mul_assoc]
      _ = Z a b c * (a * X b c ^ (-(1 - i))) * (b * b) := by rw [T.b_X]; simp only [mul_assoc]
      _ = Z a b c * Z a b c ^ (-(1 - i)) * a := by rw [T.a_X, T.H.b2, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [← zpow_one_add, zpow_zero, mul_one]; congr 2; ring
  rwa [e] at h

lemma curve_e3 (i : ℤ) : Rx a b c (cu a b c) 2 (Z a b c ^ (0 : ℤ) * X b c ^ i) 1 := by
  have h := (T.at_curve v0 vt I 0 i).1
  rwa [cu0, show (1 : G) * X b c ^ i = Z a b c ^ (0 : ℤ) * X b c ^ i by rw [zpow_zero]] at h

omit v0 vt I in
lemma ct1 : ct a b c 1 true = Z a b c ^ (v : ℤ) * (c * b) := T.Uc1t_eq
omit v0 vt I in
lemma ct2 : ct a b c 2 false = Z a b c ^ (v : ℤ) * X b c ^ (-v : ℤ) * (c * b) := T.Uc2f_eq

omit v0 vt I in
lemma s_s (w : G) (j : ℤ) (l : ℕ) : w * X b c ^ j * (c * b) * (c * b) ^ (2 * l + 1) = w * X b c ^ (j + l + 1) := by
  have h : X b c ^ ((l : ℤ) + 1) = c * b * (c * b) ^ (2 * l + 1) := by
    have := T.X_nat (l + 1)
    push_cast at this
    rw [this, ← pow_succ']
    congr 1
  rw [add_assoc, zpow_add, h]; simp only [mul_assoc]

lemma band_F {j : ℕ} (hj : j < v) :
    Rx a b c (cu a b c) 2 (ct a b c 0 false) (Z a b c ^ (v : ℤ) * X b c ^ (-v + j + 1 : ℤ)) := by
  have h := (T.arcF v0 vt I 1 (l := 2 * j + 1) (by omega)).1
  have h2 := T.F_all v0 vt I 2
  rw [show (1 : ZMod 3) + 1 = 2 from rfl, T.ct2, T.s_s, ← T.ct2] at h
  exact h2.symm.trans h

lemma band_T {j : ℕ} (hj : j < t - v) :
    Rx a b c (cu a b c) 2 (ct a b c 0 true) (Z a b c ^ (v : ℤ) * X b c ^ (j + 1 : ℤ)) := by
  have h := (T.arcT v0 vt I 1 (l := 2 * j + 1) (by omega)).1
  have h2 := T.T_all v0 vt I 1
  have h3 := T.s_s (Z a b c ^ (v : ℤ)) 0 j
  rw [zpow_zero, mul_one, zero_add] at h3
  rw [T.ct1, h3, ← T.ct1] at h
  exact h2.symm.trans h

lemma band_T1 (h : 2 ≤ t - v) :
    Rx a b c (cu a b c) 2 (ct a b c 0 true) (Z a b c ^ (v : ℤ) * X b c ^ (1 : ℤ) * (c * b)) := by
  have h := (T.arcT v0 vt I 1 (l := 2) (by omega)).1
  have h2 := T.T_all v0 vt I 1
  have h3 : Z a b c ^ (v : ℤ) * (c * b) * (c * b) ^ 2 = Z a b c ^ (v : ℤ) * X b c ^ (1 : ℤ) * (c * b) := by
    rw [zpow_one, X, mul_assoc _ (c * b) ((c * b) ^ 2), mul_assoc _ ((c * b) ^ 2) (c * b), ← pow_succ, ← pow_succ']
  rw [T.ct1, h3, ← T.ct1] at h
  exact h2.symm.trans h

end Tor
end ReflAbel
