import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Counting pairs with a commuting difference. -/

namespace Dense

open scoped Classical
open Finset

lemma sq_sum_le_card {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℤ)) (fun i => (f i : ℤ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

variable {m : ℕ} [NeZero m]

lemma card_gcd_eq {g : ℕ} (hg : g ∣ m) :
    (univ.filter fun e : ZMod m => Nat.gcd e.val m = g).card ≤ m / g := by
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos hg (NeZero.pos m)
  rw [← Finset.card_range (m / g)]
  refine Finset.card_le_card_of_injOn (fun e => e.val / g) (fun e he => ?_) (fun e he e' he' h => ?_)
  · have h1 : g ∣ e.val := (mem_filter.1 he).2 ▸ Nat.gcd_dvd_left _ _
    exact mem_coe.2 (mem_range.2 (Nat.div_lt_div_of_lt_of_dvd hg (ZMod.val_lt e)))
  · have h1 : g ∣ e.val := (mem_filter.1 he).2 ▸ Nat.gcd_dvd_left _ _
    have h2 : g ∣ e'.val := (mem_filter.1 he').2 ▸ Nat.gcd_dvd_left _ _
    exact ZMod.val_injective m ((Nat.div_left_inj h1 h2).1 h)

/-- Sum of a function of `gcd(e, m)`. -/
lemma sum_gcd_le (f : ℕ → ℕ) :
    ∑ e : ZMod m, f (Nat.gcd e.val m) ≤ ∑ g ∈ m.divisors, m / g * f g := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : ZMod m => Nat.gcd e.val m) (t := m.divisors)
    (fun e _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, NeZero.ne m⟩)]
  refine Finset.sum_le_sum fun g hg => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f g) (fun e he => by rw [(mem_filter.1 he).2]),
    sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_gcd_eq (Nat.dvd_of_mem_divisors hg))

lemma card_gcd_gt (Q : ℕ) :
    Q * (univ.filter fun e : ZMod m => Q < Nat.gcd e.val m).card ≤ m * m.divisors.card := by
  have h1 := sum_gcd_le (m := m) (fun g => g)
  have h2 : ∑ g ∈ m.divisors, m / g * g = m * m.divisors.card := by
    rw [Finset.sum_congr rfl (g := fun _ => m)
      (fun g hg => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hg)), sum_const, smul_eq_mul, mul_comm]
  rw [h2] at h1
  refine le_trans ?_ h1
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact (Finset.sum_le_sum fun e he => (mem_filter.1 he).2.le).trans
    (Finset.sum_le_sum_of_subset (filter_subset _ _))

lemma sum_gcd_sq : ∑ e : ZMod m, Nat.gcd e.val m ^ 2 ≤ m * ∑ g ∈ m.divisors, g := by
  refine (sum_gcd_le (fun g => g ^ 2)).trans (le_of_eq ?_)
  rw [mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [pow_two, ← mul_assoc, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hg)]

/-- At most `W²` elements of `ℤ/m` have `gcd` at least `m/W` with `m`. -/
lemma card_big_gcd (W : ℕ) :
    (univ.filter fun e : ZMod m => m ≤ Nat.gcd e.val m * W).card ≤ W * W := by
  have h : ((range W) ×ˢ (range W)).card = W * W := by simp
  rw [← h]
  refine Finset.card_le_card_of_injOn
    (fun e => (m / Nat.gcd e.val m - 1, e.val / Nat.gcd e.val m)) (fun e he => ?_)
    (fun e he e' he' h => ?_)
  · have h1 := (mem_filter.1 (mem_coe.1 he)).2
    have g0 : 0 < Nat.gcd e.val m := Nat.gcd_pos_of_pos_right _ (NeZero.pos m)
    have h2 : m / Nat.gcd e.val m ≤ W := Nat.div_le_of_le_mul h1
    have h3 : 0 < m / Nat.gcd e.val m :=
      Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_right _ _)) g0
    have h4 : e.val / Nat.gcd e.val m < m / Nat.gcd e.val m :=
      Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right _ _) (ZMod.val_lt e)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · have pos : ∀ e : ZMod m, 0 < m / Nat.gcd e.val m := fun e =>
      Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_right _ _))
        (Nat.gcd_pos_of_pos_right _ (NeZero.pos m))
    simp only [Prod.mk.injEq] at h
    have h1 : m / Nat.gcd e.val m = m / Nat.gcd e'.val m := by
      have := pos e; have := pos e'; omega
    have h2 : Nat.gcd e.val m = Nat.gcd e'.val m := by
      rw [← Nat.div_div_self (Nat.gcd_dvd_right e.val m) (NeZero.ne m), h1,
        Nat.div_div_self (Nat.gcd_dvd_right e'.val m) (NeZero.ne m)]
    have h3 := h.2
    rw [h2] at h3
    have d1 : Nat.gcd e'.val m ∣ e.val := h2 ▸ Nat.gcd_dvd_left e.val m
    exact ZMod.val_injective m ((Nat.div_left_inj d1 (Nat.gcd_dvd_left _ _)).1 h3)

/-- The elements `x` of `A` with `x + d ∈ A`. -/
noncomputable def overlap (A : Finset (ZMod m)) (d : ZMod m) : Finset (ZMod m) :=
  A.filter fun x => x + d ∈ A

omit [NeZero m] in
lemma mem_shift {A : Finset (ZMod m)} {d x : ZMod m} : x ∈ overlap A d ↔ x ∈ A ∧ x + d ∈ A :=
  mem_filter

lemma shift_card_le (A : Finset (ZMod m)) (d : ZMod m) : (overlap A d).card ≤ m :=
  (Finset.card_le_univ _).trans (by rw [ZMod.card])

/-- (4.0): double counting of quadruples. -/
lemma double_count (A S : Finset (ZMod m)) :
    ∑ d : ZMod m, (((overlap A d) ×ˢ (overlap A d)).filter fun p => p.2 - p.1 ∈ S).card =
      ∑ t ∈ S, (overlap A t).card ^ 2 := by
  have e : ∀ t, (overlap A t).card ^ 2 = ((overlap A t) ×ˢ (overlap A t)).card := fun t => by
    rw [card_product, pow_two]
  simp only [e]
  rw [← Finset.card_sigma, ← Finset.card_sigma]
  refine Finset.card_bij' (fun q _ => ⟨q.2.2 - q.2.1, (q.2.1, q.2.1 + q.1)⟩)
    (fun q _ => ⟨q.2.2 - q.2.1, (q.2.1, q.2.1 + q.1)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, x, x'⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_product, mem_shift] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
    exact ⟨h5, ⟨h1, by simpa using h3⟩, h2, by convert h4 using 1; ring⟩
  · rintro ⟨d, x, x'⟩ h
    simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_product, mem_shift] at h ⊢
    obtain ⟨h5, ⟨h1, h2⟩, h3, h4⟩ := h
    exact ⟨⟨⟨h1, by simpa using h3⟩, h2, by convert h4 using 1; ring⟩, by simpa using h5⟩
  · rintro ⟨d, x, x'⟩ h; simp
  · rintro ⟨d, x, x'⟩ h; simp

lemma sum_shift (A : Finset (ZMod m)) : ∑ d : ZMod m, (overlap A d).card = A.card ^ 2 := by
  rw [pow_two, ← card_product, ← Finset.card_sigma]
  refine Finset.card_bij' (fun q _ => (q.2, q.2 + q.1)) (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, x⟩ h
    simpa [mem_shift] using h
  · rintro ⟨x, x'⟩ h
    simpa [mem_shift] using h
  · rintro ⟨d, x⟩ h; simp
  · rintro ⟨x, x'⟩ h; simp

omit [NeZero m] in
/-- Cauchy–Schwarz on the classes mod `g`. -/
lemma class_count (B S : Finset (ZMod m)) {g : ℕ} (g0 : 0 < g)
    (h : ∀ x ∈ B, ∀ x' ∈ B, (g : ℤ) ∣ (x'.val : ℤ) - x.val → x' - x ∈ S) :
    B.card ^ 2 ≤ g * ((B ×ˢ B).filter fun p => p.2 - p.1 ∈ S).card := by
  have h1 : B.card = ∑ i ∈ range g, (B.filter fun x => x.val % g = i).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ g0))
  have h2 := sq_sum_le_card (range g)
    (fun i => (B.filter fun x => x.val % g = i).card)
  rw [← h1, card_range] at h2
  refine h2.trans (Nat.mul_le_mul_left _ ?_)
  have h3 : ∑ i ∈ range g, (B.filter fun x => x.val % g = i).card ^ 2 =
      ((range g).sigma fun i => (B.filter fun x => x.val % g = i) ×ˢ
        (B.filter fun x => x.val % g = i)).card := by
    rw [card_sigma]; exact Finset.sum_congr rfl fun i _ => by rw [card_product, pow_two]
  rw [h3]
  refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
  · rintro ⟨i, x, x'⟩ hq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter] at hq ⊢
    obtain ⟨-, ⟨h4, h5⟩, h6, h7⟩ := hq
    refine ⟨⟨h4, h6⟩, h x h4 x' h6 ?_⟩
    exact (Nat.modEq_iff_dvd).1 (h5.trans h7.symm)
  · rintro ⟨i, x, x'⟩ hq ⟨j, y, y'⟩ hq' e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter] at hq hq' e
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain rfl : i = j := hq.2.1.2.symm.trans hq'.2.1.2
    rfl

/-- The common count for pure and for mixed values. -/
theorem main_count (A S : Finset (ZMod m)) (g : ZMod m → ℕ) (g0 : ∀ d, 0 < g d)
    (h1 : ∀ d, ∀ x ∈ overlap A d, ∀ x' ∈ overlap A d, (g d : ℤ) ∣ (x'.val : ℤ) - x.val → x' - x ∈ S)
    (h2 : ∀ x ∈ A, ∃ φ : ZMod m → ZMod m, (∀ d d', x + d ∈ A → x + d' ∈ A → φ d = φ d' → d = d') ∧
      ∀ d, x + d ∈ A → g d = Nat.gcd (φ d).val m) :
    A.card ^ 5 ≤ 16 * m ^ 2 * m.divisors.card * ∑ t ∈ S, (overlap A t).card ^ 2 := by
  rcases Nat.eq_zero_or_pos A.card with hA | hA
  · rw [hA]; simp
  set k := m.divisors.card
  set T := ∑ t ∈ S, (overlap A t).card ^ 2 with hT
  have hAm : A.card ≤ m := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have k0 : 0 < k := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 (NeZero.ne m)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * m * k / A.card + 1 := ⟨_, rfl⟩
  have Q1 : 2 * m * k ≤ Q * A.card := by
    rw [hQ, mul_comm (_ + 1)]; exact (Nat.lt_mul_div_succ _ hA).le
  have Q2 : Q * A.card ≤ 4 * m * k := by
    have := Nat.div_mul_le_self (2 * m * k) A.card
    have : A.card ≤ m * k := hAm.trans (Nat.le_mul_of_pos_right _ k0)
    rw [hQ, add_mul]; nlinarith
  have Q0 : 0 < Q := by rw [hQ]; exact Nat.succ_pos _
  -- few pairs with large `g`
  have bad : 2 * ∑ d ∈ univ.filter (fun d => Q < g d), (overlap A d).card ≤ A.card ^ 2 := by
    have e1 : ∑ d ∈ univ.filter (fun d => Q < g d), (overlap A d).card =
        ∑ x ∈ A, ((univ.filter (fun d => Q < g d)).filter fun d => x + d ∈ A).card := by
      simp only [overlap, card_filter]
      exact Finset.sum_comm
    rw [e1, mul_sum, pow_two, ← smul_eq_mul, ← sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨φ, p1, p2⟩ := h2 x hx
    have e2 : ((univ.filter (fun d => Q < g d)).filter fun d => x + d ∈ A).card ≤
        (univ.filter fun e : ZMod m => Q < Nat.gcd e.val m).card := by
      refine Finset.card_le_card_of_injOn φ (fun d hd => ?_) (fun d hd d' hd' e => ?_)
      · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
        rw [← p2 d hd.2]; exact hd.1
      · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd hd'
        exact p1 d d' hd.2 hd'.2 e
    have e3 := card_gcd_gt (m := m) Q
    refine le_of_mul_le_mul_left ?_ Q0
    calc Q * (2 * _) ≤ 2 * (Q * (univ.filter fun e : ZMod m => Q < Nat.gcd e.val m).card) := by
          rw [mul_left_comm]; gcongr
      _ ≤ 2 * (m * k) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; exact Q1
  have good : A.card ^ 2 ≤ 2 * ∑ d ∈ univ.filter (fun d => ¬ Q < g d), (overlap A d).card := by
    have := Finset.sum_filter_add_sum_filter_not univ (fun d => Q < g d) fun d => (overlap A d).card
    rw [sum_shift] at this
    omega
  have cs : (∑ d ∈ univ.filter (fun d => ¬ Q < g d), (overlap A d).card) ^ 2 ≤ m * (Q * T) := by
    refine (sq_sum_le_card _ _).trans ?_
    refine Nat.mul_le_mul ((Finset.card_le_univ _).trans (by rw [ZMod.card])) ?_
    rw [hT, ← double_count A S, mul_sum]
    refine (Finset.sum_le_sum fun d hd => ?_).trans
      (Finset.sum_le_sum_of_subset (filter_subset _ _))
    refine (class_count _ S (g0 d) (h1 d)).trans (Nat.mul_le_mul_right _ ?_)
    exact not_lt.1 (mem_filter.1 hd).2
  have h4 : A.card ^ 4 ≤ 4 * (m * (Q * T)) := by
    calc A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
      _ ≤ (2 * ∑ d ∈ univ.filter (fun d => ¬ Q < g d), (overlap A d).card) ^ 2 := by gcongr
      _ = 4 * (∑ d ∈ univ.filter (fun d => ¬ Q < g d), (overlap A d).card) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc A.card ^ 5 = A.card ^ 4 * A.card := by ring
    _ ≤ 4 * (m * (Q * T)) * A.card := by gcongr
    _ = 4 * m * T * (Q * A.card) := by ring
    _ ≤ 4 * m * T * (4 * m * k) := by gcongr
    _ = _ := by ring

/-! Bounds for the number and the sum of the divisors, in terms of `q = m^(1/4)`. -/

omit [NeZero m] in
lemma card_divisors_le {p : ℝ} (hp : 0 ≤ p) (h : p ^ 2 = m) (hm : m ≠ 0) :
    (m.divisors.card : ℝ) ≤ 2 * p := by
  have key : ∀ g ∈ m.divisors, g ≤ ⌊p⌋₊ ∨ m / g ≤ ⌊p⌋₊ := by
    intro g hg
    by_contra hc
    push Not at hc
    have h1 := (Nat.floor_lt hp).1 hc.1
    have h2 := (Nat.floor_lt hp).1 hc.2
    have h3 : ((m / g : ℕ) : ℝ) * g = m := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hg)
    nlinarith
  have h1 : m.divisors ⊆ (Icc 1 ⌊p⌋₊) ∪ ((Icc 1 ⌊p⌋₊).image fun k => m / k) := by
    intro g hg
    have g0 := Nat.pos_of_mem_divisors hg
    have gd := Nat.dvd_of_mem_divisors hg
    rcases key g hg with h | h
    · exact mem_union_left _ (mem_Icc.2 ⟨g0, h⟩)
    · refine mem_union_right _ (mem_image.2 ⟨m / g, mem_Icc.2 ⟨?_, h⟩, Nat.div_div_self gd hm⟩)
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) gd) g0
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ((Icc 1 ⌊p⌋₊).image fun k => m / k).card ≤ (Icc 1 ⌊p⌋₊).card := card_image_le
  rw [Nat.card_Icc] at h2 h3
  have h4 : m.divisors.card ≤ 2 * ⌊p⌋₊ := by omega
  have h5 := Nat.floor_le hp
  have h6 : (m.divisors.card : ℝ) ≤ 2 * ⌊p⌋₊ := by exact_mod_cast h4
  linarith

lemma harmonic_le (n : ℕ) : ∀ q : ℝ, 0 ≤ q → q ^ 4 = n → ∑ k ∈ Icc 1 n, (1 / k : ℝ) ≤ 4 * q := by
  induction n with
  | zero => intro q hq _; simpa using hq
  | succ n ih =>
    intro q hq h
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := ih (Real.sqrt (Real.sqrt n)) (Real.sqrt_nonneg _) (by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)])
    set p := Real.sqrt (Real.sqrt n)
    have hp : 0 ≤ p := Real.sqrt_nonneg _
    have hp4 : p ^ 4 = n := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast at h ⊢
    have q1 : 1 ≤ q := by
      by_contra hc
      have : q ^ 4 < 1 := pow_lt_one₀ hq (not_le.1 hc) (by norm_num)
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have pq : p ≤ q := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hq (by rw [h, hp4]; linarith)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 4 * (q - p) := by
      rw [← h, div_le_iff₀ (by positivity)]
      have e : (q - p) * (q ^ 3 + q ^ 2 * p + q * p ^ 2 + p ^ 3) = 1 := by
        have : q ^ 4 - p ^ 4 = 1 := by rw [h, hp4]; ring
        linear_combination this
      have e2 : q ^ 3 + q ^ 2 * p + q * p ^ 2 + p ^ 3 ≤ 4 * q ^ 4 := by
        have a1 : q ^ 2 * p ≤ q ^ 2 * q := by gcongr
        have a2 : q * p ^ 2 ≤ q * q ^ 2 := by gcongr
        have a3 : p ^ 3 ≤ q ^ 3 := by gcongr
        have a4 : q ^ 3 * 1 ≤ q ^ 3 * q := by gcongr
        nlinarith
      calc (1 : ℝ) = (q - p) * (q ^ 3 + q ^ 2 * p + q * p ^ 2 + p ^ 3) := e.symm
        _ ≤ (q - p) * (4 * q ^ 4) := mul_le_mul_of_nonneg_left e2 (by linarith)
        _ = _ := by ring
    linarith

omit [NeZero m] in
lemma sum_divisors_le {q : ℝ} (hq : 0 ≤ q) (h : q ^ 4 = m) (hm : m ≠ 0) :
    ((∑ g ∈ m.divisors, g : ℕ) : ℝ) ≤ m * (4 * q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le m q hq h) (Nat.cast_nonneg m))
  rw [← Nat.sum_div_divisors m (fun g => g), Nat.cast_sum, mul_sum]
  refine (Finset.sum_le_sum fun g hg => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (s := m.divisors) (fun g hg => mem_Icc.2 ⟨Nat.pos_of_mem_divisors hg, Nat.divisor_le hg⟩)
    fun g _ _ => by positivity)
  rw [mul_one_div]; exact Nat.cast_div_le

end Dense
