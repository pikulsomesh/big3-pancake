import ReflAbel.WCurve

/-! The cycles of the 2-factor: single points, the cycle of the curve, and two cycles through the bands. -/

namespace ReflAbelW

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open ReflAbel (X Z gg)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {v t o : ℕ}

/-- The two kinds of cut edges. -/
noncomputable abbrev ct (a b c : G) (o : ℕ) (k : ZMod (3 * o)) (s : Bool) : G := Uc a b c (cu a b c o) k 1 s

namespace Tor
variable (T : Tor a b c r D χ v t o) [NeZero (3 * o)]
include T

lemma X_nat (i : ℕ) : X b c ^ (i : ℤ) = (c * b) ^ (2 * i) := by rw [zpow_natCast, X, ← pow_mul]

lemma ct_next (k : ZMod (3 * o)) : ct a b c o k true = ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false * (c * b) ^ (2 * v) := by
  rw [← T.X_nat]; exact T.Uc_next k

lemma ct_pt (k : ZMod (3 * o)) : ((ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false : G) : G ⧸ D) = ct a b c o k true := by
  rw [T.ct_next k, p_pow T.H]

variable (v0 : 0 < v) (vt : v < t)
include v0 vt

lemma ndvd : ¬ (t : ℤ) ∣ (v : ℤ) := fun h => by
  have := Int.le_of_dvd (by omega) h
  omega

lemma ct_next' (k : ZMod (3 * o)) : ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false = ct a b c o k true * (c * b) ^ (2 * t - 2 * v) := by
  rw [T.ct_next k, mul_assoc, ← pow_add, show 2 * v + (2 * t - 2 * v) = 2 * t by omega, ← T.ord, pow_orderOf_eq_one,
    mul_one]

variable (I : Invs a b c) [Finite G]
include I

lemma cut_ct {x : G} (h : Cut a b c (cu a b c o) (fun _ => 2 - 1) (fun _ => False) x) : ∃ k s, x = ct a b c o k s := by
  obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc T.H T.xa T.xb T.xc (T.rg (T.ndvd v0 vt)) h
  obtain rfl : j = 1 := by omega
  exact ⟨k, s, rfl⟩

lemma ct_cut (k : ZMod (3 * o)) (s : Bool) : Cut a b c (cu a b c o) (fun _ => 2 - 1) (fun _ => False) (ct a b c o k s) :=
  Uc_cut T.H T.xa T.xb T.xc (T.rg (T.ndvd v0 vt)) s one_pos one_lt_two

/-- The cut edges at a point. -/
lemma ct_at {k l : ZMod (3 * o)} {s : Bool} (h : ((ct a b c o l s : G) : G ⧸ D) = ct a b c o k true) :
    ct a b c o l s = ct a b c o k true ∨ ct a b c o l s = ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false := by
  cases s
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + ((3 * v - 2 : ℤ) : ZMod (3 * o)) := ⟨l - ((3 * v - 2 : ℤ) : ZMod (3 * o)), by rw [sub_add_cancel]⟩
    rw [T.ct_pt] at h
    rw [T.Uct_inj h]; exact Or.inr rfl
  · rw [T.Uct_inj h]; exact Or.inl rfl

lemma arcF (k : ZMod (3 * o)) {l : ℕ} (hl : l < 2 * v) :
    Rx a b c (cu a b c o) 2 (ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false) (ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false * (c * b) ^ l) ∧
    Rx a b c (cu a b c o) 2 (ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false) (ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false * (c * b) ^ l * c) := by
  have R := T.rg (T.ndvd v0 vt)
  have od := T.ord
  refine run T.H I T.xa T.xb T.xc R (T.ct_cut v0 vt I _ _) (N := 2 * v) (fun d d0 d1 h => ?_) hl
  obtain ⟨m, s, h⟩ := T.cut_ct v0 vt I h
  have h1 : ((ct a b c o m s : G) : G ⧸ D) = ct a b c o k true := by rw [← h, p_pow T.H, T.ct_pt]
  rcases T.ct_at v0 vt I h1 with h2 | h2 <;> rw [h2] at h
  · rw [T.ct_next] at h
    have := pow_inj (by omega) (by omega) h; omega
  · have := pow_inj (b := b) (c := c) (u := ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false) (j := d) (l := 0) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; exact h)
    omega

lemma arcT (k : ZMod (3 * o)) {l : ℕ} (hl : l < 2 * t - 2 * v) :
    Rx a b c (cu a b c o) 2 (ct a b c o k true) (ct a b c o k true * (c * b) ^ l) ∧
    Rx a b c (cu a b c o) 2 (ct a b c o k true) (ct a b c o k true * (c * b) ^ l * c) := by
  have R := T.rg (T.ndvd v0 vt)
  have od := T.ord
  refine run T.H I T.xa T.xb T.xc R (T.ct_cut v0 vt I _ _) (N := 2 * t - 2 * v) (fun d d0 d1 h => ?_) hl
  obtain ⟨m, s, h⟩ := T.cut_ct v0 vt I h
  have h1 : ((ct a b c o m s : G) : G ⧸ D) = ct a b c o k true := by rw [← h, p_pow T.H]
  rcases T.ct_at v0 vt I h1 with h2 | h2 <;> rw [h2] at h
  · have := pow_inj (b := b) (c := c) (u := ct a b c o k true) (j := d) (l := 0) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; exact h)
    omega
  · rw [T.ct_next' v0 vt] at h
    have := pow_inj (by omega) (by omega) h; omega

/-- Over a band. -/
lemma crs (k : ZMod (3 * o)) :
    Rx a b c (cu a b c o) 2 (ct a b c o k false * b) (ct a b c o k true) ∧
    Rx a b c (cu a b c o) 2 (ct a b c o k false) (ct a b c o k true * b) ∧
    Rx a b c (cu a b c o) 2 (ct a b c o k false * b) (cu a b c o k * (c * b) ^ 1) ∧
    Rx a b c (cu a b c o) 2 (cu a b c o k * (c * b) ^ 1 * b) (ct a b c o k true) := by
  have R := T.rg (T.ndvd v0 vt)
  have C := R.cv T.H T.xb T.xc
  obtain ⟨h1, h2, h3⟩ := band_ends T.H I T.xa T.xb T.xc C (k := k) one_pos le_rfl
  have e1 : ct a b c o k false = cu a b c o k * (c * b) ^ 1 * a * b := by
    rw [ct, Uc, W]; simp only [Bool.false_eq_true, ite_false, mul_assoc]
  have e2 : ct a b c o k true = cu a b c o k * (c * b) ^ 1 * b * a := by
    rw [ct, Uc, W]; simp only [ite_true, mul_assoc]
  rw [e1, e2, T.H.bb]
  refine ⟨h2, h3, h1, step_a T.H I C (Or.inl ⟨k, 0, by omega, Or.inr ?_⟩)⟩
  exact pow_b T.H _ 0

lemma T_step (k : ZMod (3 * o)) : Rx a b c (cu a b c o) 2 (ct a b c o k true) (ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) true) := by
  have h1 := (T.arcT v0 vt I k (l := 2 * t - 2 * v - 1) (by omega)).2
  rw [← pow_b T.H, show 2 * t - 2 * v - 1 + 1 = 2 * t - 2 * v by omega, ← T.ct_next' v0 vt] at h1
  exact h1.trans (T.crs v0 vt I _).1

lemma F_step (k : ZMod (3 * o)) : Rx a b c (cu a b c o) 2 (ct a b c o (k + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false) (ct a b c o k false) := by
  have h1 := (T.arcF v0 vt I k (l := 2 * v - 1) (by omega)).2
  rw [← pow_b T.H, show 2 * v - 1 + 1 = 2 * v by omega, ← T.ct_next] at h1
  exact h1.trans (T.crs v0 vt I _).2.1.symm

/-- The steps go through all residues. -/
lemma all_k (k : ZMod (3 * o)) : ∃ n : ℕ, k + n * ((3 * v - 2 : ℤ) : ZMod (3 * o)) = 0 := by
  refine ⟨2 * k.val, ?_⟩
  have h1 : (2 : ZMod (3 * o)) * ((3 * v - 2 : ℤ) : ZMod (3 * o)) = -1 := by
    have h : ((2 * (3 * v - 2) : ℤ) : ZMod (3 * o)) = ((-1 : ℤ) : ZMod (3 * o)) := by
      rw [z_eq]
      have := mul_dvd_mul_left 3 T.ou
      rwa [show (3 : ℤ) * (2 * v - 1) = 2 * (3 * v - 2) - -1 by ring] at this
    push_cast at h ⊢; exact h
  have h2 : ((k.val : ℕ) : ZMod (3 * o)) = k := by simp
  push_cast
  rw [h2, mul_comm (2 : ZMod (3 * o)) k, mul_assoc]
  push_cast at h1
  rw [h1]; ring

lemma T_all (k : ZMod (3 * o)) : Rx a b c (cu a b c o) 2 (ct a b c o k true) (ct a b c o 0 true) := by
  have h : ∀ n : ℕ, Rx a b c (cu a b c o) 2 (ct a b c o k true) (ct a b c o (k + n * ((3 * v - 2 : ℤ) : ZMod (3 * o))) true) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih => rw [Nat.cast_succ, add_one_mul, ← add_assoc]; exact ih.trans (T.T_step v0 vt I _)
  obtain ⟨n, hn⟩ := T.all_k v0 vt I k
  have := h n
  rwa [hn] at this

lemma F_all (k : ZMod (3 * o)) : Rx a b c (cu a b c o) 2 (ct a b c o k false) (ct a b c o 0 false) := by
  have h : ∀ n : ℕ, Rx a b c (cu a b c o) 2 (ct a b c o (k + n * ((3 * v - 2 : ℤ) : ZMod (3 * o))) false) (ct a b c o k false) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih => rw [Nat.cast_succ, add_one_mul, ← add_assoc]; exact (T.F_step v0 vt I _).trans ih
  obtain ⟨n, hn⟩ := T.all_k v0 vt I k
  have := h n
  rw [hn] at this
  exact this.symm

/-- **Every cycle** is a single point, the cycle of the curve, or one of two cycles through the bands. -/
theorem cases (x : G) : Ord a b c D (cu a b c o) 2 (x : G ⧸ D) ∨ Rx a b c (cu a b c o) 2 x 1 ∨
    Rx a b c (cu a b c o) 2 x (ct a b c o 0 true) ∨ Rx a b c (cu a b c o) 2 x (ct a b c o 0 false) := by
  have R := T.rg (T.ndvd v0 vt)
  have C := R.cv T.H T.xb T.xc
  have od := T.ord
  by_cases hP : ∃ k, (x : G ⧸ D) = cu a b c o k
  · obtain ⟨k, hk⟩ := hP
    right
    by_cases hi : Inner b c (cu a b c o) (fun _ => 2 - 1) x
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
  by_cases hB : ∃ k j s, 0 < j ∧ j < 2 ∧ (x : G ⧸ D) = Uc a b c (cu a b c o) k j s
  · obtain ⟨k, j, s, h0, hj, h⟩ := hB
    obtain rfl : j = 1 := by omega
    right; right
    obtain ⟨m, hm⟩ : ∃ m, (x : G ⧸ D) = ct a b c o (m + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false := by
      cases s
      · exact ⟨k - ((3 * v - 2 : ℤ) : ZMod (3 * o)), by rw [sub_add_cancel]; exact h⟩
      · exact ⟨k, by rw [T.ct_pt]; exact h⟩
    obtain ⟨l, hl, h1⟩ := mem_coset T.H hm
    by_cases hlv : l < 2 * v
    · right
      obtain ⟨h2, h3⟩ := T.arcF v0 vt I m hlv
      rcases h1 with rfl | rfl
      exacts [h2.symm.trans (T.F_all v0 vt I _), h3.symm.trans (T.F_all v0 vt I _)]
    · left
      have e : ct a b c o (m + ((3 * v - 2 : ℤ) : ZMod (3 * o))) false * (c * b) ^ l = ct a b c o m true * (c * b) ^ (l - 2 * v) := by
        rw [T.ct_next m, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [e] at h1
      obtain ⟨h2, h3⟩ := T.arcT v0 vt I m (l := l - 2 * v) (by omega)
      rcases h1 with rfl | rfl
      exacts [h2.symm.trans (T.T_all v0 vt I _), h3.symm.trans (T.T_all v0 vt I _)]
  · left
    push Not at hP hB
    exact ⟨hP, hB⟩

/-- Elements at a point of the curve that are an even number of steps from `cu k` are not inner. -/
lemma curve_out (k : ZMod (3 * o)) (i : ℤ) : ¬ Inner b c (cu a b c o) (fun _ => 2 - 1) (cu a b c o k * X b c ^ i) := by
  have R := T.rg (T.ndvd v0 vt)
  have od := T.ord
  have h1 : ((cu a b c o k * X b c ^ i : G) : G ⧸ D) = cu a b c o k := QuotientGroup.mk_mul_of_mem _ (T.XD i)
  rintro ⟨l, j, h0, hj, h⟩
  obtain rfl : j = 1 := by have : j ≤ 1 := hj; omega
  have hl : ((cu a b c o k : G) : G ⧸ D) = cu a b c o l := by
    rw [← h1]
    rcases h with h | h <;> rw [h]
    · exact p_pow T.H _ _
    · rw [T.H.pb, p_pow T.H]
  obtain rfl := R.B.inj _ _ hl
  have hs : χ (cu a b c o k) = 1 := R.B.sign k
  rcases h with h | h
  · have h3 := mul_left_cancel h
    have h4 : (c * b) ^ (2 * i - 1) = 1 := by
      have h5 : (c * b) ^ (2 * i) = X b c ^ i := by rw [zpow_mul, X]; norm_cast
      rw [zpow_sub, h5, h3, pow_one, zpow_one, mul_inv_cancel]
    have h5 := orderOf_dvd_iff_zpow_eq_one.2 h4
    rw [od] at h5
    obtain ⟨q, hq⟩ := h5
    push_cast at hq
    have : (2 : ℤ) ∣ 1 := ⟨i - t * q, by linarith⟩
    omega
  · have h3 := congrArg χ h
    rw [map_mul, T.chiX, chi_b T.xb, chi_pow T.xb T.xc, hs] at h3
    exact absurd h3 (by decide)

lemma at_curve (k : ZMod (3 * o)) (i : ℤ) : Rx a b c (cu a b c o) 2 (cu a b c o k * X b c ^ i) 1 ∧
    Rx a b c (cu a b c o) 2 (cu a b c o k * X b c ^ i * b) 1 := by
  have R := T.rg (T.ndvd v0 vt)
  have C := R.cv T.H T.xb T.xc
  have h1 : ((cu a b c o k * X b c ^ i : G) : G ⧸ D) = cu a b c o k := QuotientGroup.mk_mul_of_mem _ (T.XD i)
  have h2 := T.curve_out v0 vt I k i
  have h5 := (curve_P T.H I T.xa T.xb T.xc R k).symm
  rw [T.cu0] at h5
  refine ⟨(full_P T.H I T.xa T.xb T.xc C h1 h2).symm.trans h5,
    (full_P T.H I T.xa T.xb T.xc C (by rw [T.H.pb]; exact h1) ?_).symm.trans h5⟩
  rintro ⟨l, j, h0, hj, h | h⟩
  · exact h2 ⟨l, j, h0, hj, Or.inr (by rw [← h, T.H.bb])⟩
  · exact h2 ⟨l, j, h0, hj, Or.inl (mul_right_cancel h)⟩

/-- The elements of hexagons that are on the cycle of the curve. -/
lemma curve_e1 (i h : ℤ) : Rx a b c (cu a b c o) 2 (el a b c i (1 - i) h * b * a) 1 := by
  have h1 := (T.at_curve v0 vt I ((3 * (h - i) + 1 : ℤ) : ZMod (3 * o)) i).1
  have e : el a b c i (1 - i) h * b * a = cu a b c o ((3 * (h - i) + 1 : ℤ) : ZMod (3 * o)) * X b c ^ i := by
    rw [T.el_ba, T.cu3, zpow_one, gg, mul_assoc (X b c), show i + (1 - i) = 1 by ring, zpow_one]
  rwa [← e] at h1

lemma curve_e3 (i h : ℤ) : Rx a b c (cu a b c o) 2 (el a b c 0 i h) 1 := by
  have h1 := (T.at_curve v0 vt I ((3 * h + 0 : ℤ) : ZMod (3 * o)) i).1
  have e : el a b c 0 i h = cu a b c o ((3 * h + 0 : ℤ) : ZMod (3 * o)) * X b c ^ i := by
    rw [el, T.cu3, zpow_zero, zpow_zero, one_mul, mul_one]
  rwa [← e] at h1

lemma curve_e2 (i h : ℤ) : Rx a b c (cu a b c o) 2 (el a b c i 0 h * a) 1 := by
  have h1 := (T.at_curve v0 vt I ((3 * (h - 1) + 2 : ℤ) : ZMod (3 * o)) (1 - i)).2
  have hZ := T.Zw 1 1
  have e : cu a b c o ((3 * (h - 1) + 2 : ℤ) : ZMod (3 * o)) * X b c ^ (1 - i) * b = el a b c i 0 h * a := by
    have e2 : gg a b c ^ (2 : ℤ) = om a b c * Z a b c * a * b := by rw [← T.gg_sq]; norm_cast
    calc _ = om a b c ^ (h - 1) * (om a b c * Z a b c * a) * (b * X b c ^ (1 - i)) * b := by rw [T.cu3, e2]; simp only [mul_assoc]
      _ = om a b c ^ (h - 1) * (om a b c ^ (1 : ℤ) * Z a b c) * (a * X b c ^ (-(1 - i))) * (b * b) := by
          rw [T.b_X, zpow_one]; simp only [mul_assoc]
      _ = om a b c ^ h * (Z a b c * Z a b c ^ (-(1 - i))) * a := by
          rw [T.a_X, T.H.b2, mul_one, ← mul_assoc (om a b c ^ (h - 1)), ← zpow_add, sub_add_cancel]; simp only [mul_assoc]
      _ = _ := by rw [← zpow_one_add, el, zpow_zero, mul_one]; congr 3; ring
  rwa [e] at h1

omit v0 vt I in
lemma s_s (w : G) (j : ℤ) (l : ℕ) : w * X b c ^ j * (c * b) * (c * b) ^ (2 * l + 1) = w * X b c ^ (j + l + 1) := by
  have h : X b c ^ ((l : ℤ) + 1) = c * b * (c * b) ^ (2 * l + 1) := by
    have := T.X_nat (l + 1)
    push_cast at this
    rw [this, ← pow_succ']
    congr 1
  rw [add_assoc, zpow_add, h]; simp only [mul_assoc]

lemma band_F {j : ℕ} (hj : j < v) (h : ℤ) :
    Rx a b c (cu a b c o) 2 (ct a b c o 0 false) (el a b c v (-v + j + 1) h) := by
  obtain ⟨k, hk⟩ : ∃ k : ZMod (3 * o), k + ((3 * v - 2 : ℤ) : ZMod (3 * o)) = ((3 * (h - 1) + 2 : ℤ) : ZMod (3 * o)) := ⟨_, sub_add_cancel _ _⟩
  have h1 := (T.arcF v0 vt I k (l := 2 * j + 1) (by omega)).1
  have h2 := T.F_all v0 vt I (k + ((3 * v - 2 : ℤ) : ZMod (3 * o)))
  rw [hk] at h1 h2
  have e : ct a b c o ((3 * (h - 1) + 2 : ℤ) : ZMod (3 * o)) false = _ := T.Uc2f_eq (h - 1)
  rw [sub_add_cancel h 1] at e
  have e2 := T.s_s (om a b c ^ h * Z a b c ^ (v : ℤ)) (-v) j
  rw [show om a b c ^ h * Z a b c ^ (v : ℤ) * X b c ^ (-v : ℤ) * (c * b) = ct a b c o ((3 * (h - 1) + 2 : ℤ) : ZMod (3 * o)) false by
    rw [e]; simp only [mul_assoc]] at e2
  rw [e2, mul_assoc] at h1
  exact h2.symm.trans h1

lemma band_T {j : ℕ} (hj : j < t - v) (h : ℤ) :
    Rx a b c (cu a b c o) 2 (ct a b c o 0 true) (el a b c v (j + 1) h) := by
  have h1 := (T.arcT v0 vt I ((3 * (h - v) + 1 : ℤ) : ZMod (3 * o)) (l := 2 * j + 1) (by omega)).1
  have h2 := T.T_all v0 vt I ((3 * (h - v) + 1 : ℤ) : ZMod (3 * o))
  have e : ct a b c o ((3 * (h - v) + 1 : ℤ) : ZMod (3 * o)) true = _ := T.Uc1t_eq (h - v)
  rw [sub_add_cancel h (v : ℤ)] at e
  have e2 := T.s_s (om a b c ^ h * Z a b c ^ (v : ℤ)) 0 j
  rw [show om a b c ^ h * Z a b c ^ (v : ℤ) * X b c ^ (0 : ℤ) * (c * b) = ct a b c o ((3 * (h - v) + 1 : ℤ) : ZMod (3 * o)) true by
    rw [e, zpow_zero]; simp only [mul_assoc, one_mul], zero_add] at e2
  rw [e2, mul_assoc] at h1
  exact h2.symm.trans h1

end Tor
end ReflAbelW
