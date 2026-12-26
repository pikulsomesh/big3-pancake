import Mathlib.Tactic

/-!
# Lifts: how far the circle is from being sorted

A circle of `n` pancakes is unrolled to a line. A *lift* `e : ℤ → ℤ` says where each place of the line has
to go: the pancake at place `x` ends at place `e x`. `N n e` is twice the number of pairs of pancakes that
still have to cross, counted with multiplicity.
-/

namespace Big3Sort
open Finset

/-- `e` is a lift: it commutes with the shift by `n`, and different pancakes have different targets. -/
structure Aff (n : ℤ) (e : ℤ → ℤ) : Prop where
  per : ∀ x, e (x + n) = e x + n
  inj : ∀ x y, n ∣ e x - e y → n ∣ x - y

/-- How many times the pancake at `x` still has to overtake the pancake at `y`. -/
def F (n : ℤ) (e : ℤ → ℤ) (x y : ℤ) : ℤ := (e x - e y) / n - (x - y) / n

/-- Twice the number of crossings that are still needed (each pair is counted in both orders). -/
def N (n : ℤ) (e : ℤ → ℤ) : ℤ := ∑ x ∈ Ico 0 n, ∑ y ∈ Ico 0 n, |F n e x y|

/-! ## Rounding -/

theorem fl {n q r : ℤ} (h0 : 0 ≤ r) (h1 : r < n) : (n * q + r) / n = q := by
  have hn : 0 < n := by omega
  rw [Int.add_comm, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem fl_ex {n : ℤ} (hn : 0 < n) (a : ℤ) : ∃ q r, a = n * q + r ∧ 0 ≤ r ∧ r < n ∧ a / n = q :=
  ⟨a / n, a % n, (Int.mul_ediv_add_emod a n).symm, Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn, rfl⟩

theorem fl_neg {n a : ℤ} (hn : 0 < n) (h : ¬ n ∣ a) : (-a) / n = -(a / n) - 1 := by
  obtain ⟨q, r, e, h0, h1, h2⟩ := fl_ex hn a
  have : r ≠ 0 := by rintro rfl; exact h ⟨q, by simpa using e⟩
  rw [h2, show -a = n * (-q - 1) + (n - r) by rw [e]; ring]
  exact fl (by omega) (by omega)

theorem fl_succ {n a : ℤ} (hn : 0 < n) (h : ¬ n ∣ a + 1) : (a + 1) / n = a / n := by
  obtain ⟨q, r, e, h0, h1, h2⟩ := fl_ex hn a
  have : r + 1 ≠ n := by intro h3; exact h ⟨q + 1, by rw [e]; linear_combination h3⟩
  rw [h2, show a + 1 = n * q + (r + 1) by rw [e]; ring]
  exact fl (by omega) (by omega)

theorem fl_succ' {n a : ℤ} (hn : 0 < n) (h : n ∣ a + 1) : (a + 1) / n = a / n + 1 := by
  obtain ⟨k, hk⟩ := h
  rw [hk, Int.mul_ediv_cancel_left _ hn.ne', show a = n * (k - 1) + (n - 1) by linear_combination hk,
    fl (by omega) (by omega)]
  ring

theorem fl_add_mul {n : ℤ} (hn : 0 < n) (a k : ℤ) : (a + n * k) / n = a / n + k :=
  Int.add_mul_ediv_left _ _ hn.ne'

theorem fl_add_le {n : ℤ} (hn : 0 < n) (a b : ℤ) :
    a / n + b / n ≤ (a + b) / n ∧ (a + b) / n ≤ a / n + b / n + 1 := by
  obtain ⟨q, r, e, h0, h1, h2⟩ := fl_ex hn a
  obtain ⟨q', r', e', h0', h1', h2'⟩ := fl_ex hn b
  rw [h2, h2', show a + b = r + r' + n * (q + q') by rw [e, e']; ring, fl_add_mul hn]
  by_cases h : r + r' < n
  · rw [Int.ediv_eq_zero_of_lt (by omega) h]; omega
  · rw [show r + r' = n * 1 + (r + r' - n) by ring, fl (by omega) (by omega)]; omega

theorem not_dvd_small {n a : ℤ} (h0 : 0 < a) (h1 : a < n) : ¬ n ∣ a := fun h => by
  have := Int.le_of_dvd h0 h; omega

theorem not_dvd_window {n c x y : ℤ} (hx : c ≤ x ∧ x < c + n) (hy : c ≤ y ∧ y < c + n) (h : x ≠ y) :
    ¬ n ∣ x - y := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [dvd_sub_comm]; exact not_dvd_small (by omega) (by omega)
  · exact not_dvd_small (by omega) (by omega)

/-! ## Basic facts on lifts -/

theorem Aff.mul {n e} (h : Aff n e) (k x : ℤ) : e (x + n * k) = e x + n * k := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih => rw [show x + n * ((i : ℤ) + 1) = (x + n * i) + n by ring, h.per, ih]; ring
  | pred i ih =>
    have := h.per (x + n * (-(i : ℤ) - 1))
    rw [show x + n * (-(i : ℤ) - 1) + n = x + n * (-(i : ℤ)) by ring, ih] at this
    linear_combination -this

theorem Aff.dvd {n e} (h : Aff n e) {x y : ℤ} (hd : n ∣ x - y) : n ∣ e x - e y := by
  obtain ⟨k, hk⟩ := hd
  rw [show x = y + n * k by linear_combination hk, h.mul]
  exact ⟨k, by ring⟩

theorem Aff.injective {n e} (h : Aff n e) (hn : 0 < n) {x y : ℤ} (he : e x = e y) : x = y := by
  obtain ⟨k, hk⟩ := h.inj x y (by simp [he])
  have hx : x = y + n * k := by linear_combination hk
  rw [hx, h.mul] at he
  have : n * k = 0 := by linarith
  rw [hx, this, add_zero]

theorem F_self {n e x} : F n e x x = 0 := by simp [F]

theorem F_antisymm {n e} (h : Aff n e) (hn : 0 < n) {x y : ℤ} (hd : ¬ n ∣ x - y) :
    F n e y x = - F n e x y := by
  have h1 := fl_neg hn hd
  have h2 := fl_neg hn (fun h' => hd (h.inj x y h'))
  rw [neg_sub] at h1 h2
  simp only [F, h1, h2]; ring

theorem F_add_left {n e} (h : Aff n e) (hn : 0 < n) (x y k : ℤ) : F n e (x + n * k) y = F n e x y := by
  simp only [F, h.mul]
  rw [show e x + n * k - e y = (e x - e y) + n * k by ring, show x + n * k - y = (x - y) + n * k by ring,
    fl_add_mul hn, fl_add_mul hn]; ring

theorem F_add_right {n e} (h : Aff n e) (hn : 0 < n) (x y k : ℤ) : F n e x (y + n * k) = F n e x y := by
  simp only [F, h.mul]
  rw [show e x - (e y + n * k) = (e x - e y) + n * (-k) by ring,
    show x - (y + n * k) = (x - y) + n * (-k) by ring, fl_add_mul hn, fl_add_mul hn]; ring

theorem F_abs_symm {n e} (h : Aff n e) (hn : 0 < n) (x y : ℤ) : |F n e x y| = |F n e y x| := by
  by_cases hd : n ∣ x - y
  · obtain ⟨k, hk⟩ := hd
    rw [show x = y + n * k by linear_combination hk, F_add_left h hn, F_add_right h hn]
  · rw [F_antisymm h hn hd, abs_neg]

/-! ## Sums over one turn of the circle -/

theorem sum_window {n : ℤ} (hn : 0 < n) {f : ℤ → ℤ} (hf : ∀ x, f (x + n) = f x) (c : ℤ) :
    ∑ x ∈ Ico c (c + n), f x = ∑ x ∈ Ico 0 n, f x := by
  have key : ∀ c, ∑ x ∈ Ico (c + 1) (c + 1 + n), f x = ∑ x ∈ Ico c (c + n), f x := by
    intro c
    have h1 : Ico c (c + n) = insert c (Ico (c + 1) (c + n)) := by ext; simp; omega
    have h2 : Ico (c + 1) (c + 1 + n) = insert (c + n) (Ico (c + 1) (c + n)) := by ext; simp; omega
    rw [h1, h2, sum_insert (by simp), sum_insert (by simp), hf]
  induction c using Int.induction_on with
  | zero => simp
  | succ i ih => rw [key, ih]
  | pred i ih => rw [← key, ← ih]; congr 2 <;> ring

theorem N_window {n e} (h : Aff n e) (hn : 0 < n) (c : ℤ) :
    N n e = ∑ x ∈ Ico c (c + n), ∑ y ∈ Ico c (c + n), |F n e x y| := by
  unfold N
  rw [sum_window hn (f := fun x => ∑ y ∈ Ico c (c + n), |F n e x y|)]
  · refine sum_congr rfl fun x _ => (sum_window hn (f := fun y => |F n e x y|) (fun y => ?_) c).symm
    simpa using congrArg _ (F_add_right h hn x y 1)
  · intro x
    refine sum_congr rfl fun y _ => ?_
    simpa using congrArg _ (F_add_left h hn x y 1)

theorem split_two {S : Finset ℤ} {i j : ℤ} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (G : ℤ → ℤ → ℤ)
    (h0 : ∀ x, G x x = 0) (hs : ∀ x y, G x y = G y x) :
    ∑ x ∈ S, ∑ y ∈ S, G x y = 2 * G i j + 2 * ∑ m ∈ (S.erase i).erase j, (G i m + G j m)
      + ∑ x ∈ (S.erase i).erase j, ∑ y ∈ (S.erase i).erase j, G x y := by
  have hj' : j ∈ S.erase i := mem_erase.2 ⟨hij.symm, hj⟩
  have e (f : ℤ → ℤ) : ∑ x ∈ S, f x = f i + (f j + ∑ x ∈ (S.erase i).erase j, f x) := by
    rw [add_sum_erase _ _ hj', add_sum_erase _ _ hi]
  rw [e]
  simp only [e, sum_add_distrib, h0]
  rw [sum_congr rfl fun x _ => hs x i, sum_congr rfl fun x _ => hs x j, hs j i]
  ring

theorem N_nonneg {n e} : 0 ≤ N n e := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-! ## Swapping two neighbours -/

/-- Swap the pancakes at places `c - 1` and `c` (and at all their copies). -/
def sw (n : ℤ) {β : Type*} (c : ℤ) (e : ℤ → β) (x : ℤ) : β :=
  if n ∣ x - c then e (x - 1) else if n ∣ x - (c - 1) then e (x + 1) else e x

theorem sw_right {n : ℤ} {β} (c : ℤ) (e : ℤ → β) : sw n c e c = e (c - 1) := by simp [sw]

theorem sw_left {n : ℤ} (hn : 2 ≤ n) {β} (c : ℤ) (e : ℤ → β) : sw n c e (c - 1) = e c := by
  have : ¬ n ∣ c - 1 - c := by
    rw [dvd_sub_comm]; exact not_dvd_small (by omega) (by omega)
  simp only [sw, this, ite_false, sub_self, dvd_zero, ite_true, sub_add_cancel]

theorem sw_other {n : ℤ} {β} {c x : ℤ} (e : ℤ → β) (h1 : ¬ n ∣ x - c) (h2 : ¬ n ∣ x - (c - 1)) :
    sw n c e x = e x := by simp [sw, h1, h2]

/-- Inside a window of length at most `n` a swap only touches the two places. -/
theorem sw_window {n : ℤ} {β} {L c x : ℤ} (e : ℤ → β) (hc : L < c ∧ c < L + n) (hx : L ≤ x ∧ x < L + n)
    (h1 : x ≠ c) (h2 : x ≠ c - 1) : sw n c e x = e x :=
  sw_other e (not_dvd_window hx (by omega) h1) (not_dvd_window hx (by omega) h2)

theorem sw_sw {n : ℤ} (hn : 2 ≤ n) {β} (c : ℤ) (e : ℤ → β) : sw n c (sw n c e) = e := by
  funext x
  have key : ∀ x, n ∣ x - c → ¬ n ∣ x - (c - 1) := by
    intro x h h'
    have := dvd_sub h' h
    rw [show x - (c - 1) - (x - c) = 1 by ring] at this
    exact not_dvd_small (by omega) (by omega) this
  by_cases h1 : n ∣ x - c
  · have h2 : n ∣ x - 1 - (c - 1) := by simpa using h1
    have h3 : ¬ n ∣ x - 1 - c := fun h => key _ h h2
    simp only [sw, h1, h2, h3, ite_true, ite_false]; congr 1; ring
  · by_cases h2 : n ∣ x - (c - 1)
    · have h3 : n ∣ x + 1 - c := by rwa [show x + 1 - c = x - (c - 1) by ring]
      simp only [sw, h1, h2, h3, ite_true, ite_false]; congr 1; ring
    · simp only [sw, h1, h2, ite_false]

/-- The rearrangement of places behind `sw`. -/
theorem sw_eq_comp {n : ℤ} {β} (c : ℤ) (e : ℤ → β) (x : ℤ) : sw n c e x = e (sw n c id x) := by
  simp only [sw, id]; split_ifs <;> rfl

theorem aff_id {n : ℤ} : Aff n id := ⟨fun _ => rfl, fun _ _ h => h⟩

theorem Aff.comp {n e f} (h : Aff n e) (h' : Aff n f) : Aff n (fun x => e (f x)) :=
  ⟨fun x => by simp only [h'.per, h.per], fun x y hd => h'.inj _ _ (h.inj _ _ hd)⟩

theorem aff_sw_id {n : ℤ} (hn : 2 ≤ n) (c : ℤ) : Aff n (sw n c id) := by
  have hper : ∀ x, sw n c id (x + n) = sw n c id x + n := by
    intro x
    have e1 : n ∣ x + n - c ↔ n ∣ x - c := by
      rw [show x + n - c = x - c + n by ring]; exact dvd_add_self_right
    have e2 : n ∣ x + n - (c - 1) ↔ n ∣ x - (c - 1) := by
      rw [show x + n - (c - 1) = x - (c - 1) + n by ring]; exact dvd_add_self_right
    simp only [sw, e1, e2, id]; split_ifs <;> ring
  have hmul : ∀ k x, sw n c id (x + n * k) = sw n c id x + n * k := by
    intro k x
    induction k using Int.induction_on generalizing x with
    | zero => simp
    | succ i ih => rw [show x + n * ((i : ℤ) + 1) = (x + n * i) + n by ring, hper, ih]; ring
    | pred i ih =>
      have := hper (x + n * (-(i : ℤ) - 1))
      rw [show x + n * (-(i : ℤ) - 1) + n = x + n * (-(i : ℤ)) by ring, ih] at this
      linear_combination -this
  refine ⟨hper, fun x y ⟨k, hk⟩ => ?_⟩
  have h1 : sw n c id x = sw n c id (y + n * k) := by rw [hmul]; linear_combination hk
  have h2 := sw_eq_comp (n := n) c (sw n c id) x
  have h3 := sw_eq_comp (n := n) c (sw n c id) (y + n * k)
  rw [sw_sw hn] at h2 h3
  rw [← h1, ← h2] at h3
  exact ⟨k, by simp only [id] at h3; linear_combination -h3⟩

theorem Aff.sw {n e} (h : Aff n e) (hn : 2 ≤ n) (c : ℤ) : Aff n (sw n c e) := by
  have := h.comp (aff_sw_id hn c)
  rwa [← funext (sw_eq_comp (n := n) c e)] at this

theorem N_sw {n e} (h : Aff n e) (hn : 2 ≤ n) (c : ℤ) :
    N n (sw n c e) = N n e + 2 * (|F n e (c - 1) c - 1| - |F n e (c - 1) c|) := by
  have h0 : 0 < n := by omega
  have h' := h.sw hn c
  have hi : c - 1 ∈ Ico (c - 1) (c - 1 + n) := by simp; omega
  have hj : c ∈ Ico (c - 1) (c - 1 + n) := by simp; omega
  have hd : ¬ n ∣ c - 1 - c := by rw [dvd_sub_comm]; exact not_dvd_small (by omega) (by omega)
  rw [N_window h h0 (c - 1), N_window h' h0 (c - 1),
    split_two hi hj (by omega) _ (by simp [F_self]) (F_abs_symm h h0),
    split_two hi hj (by omega) _ (by simp [F_self]) (F_abs_symm h' h0)]
  have hR : ∀ m ∈ ((Ico (c - 1) (c - 1 + n)).erase (c - 1)).erase c,
      ¬ n ∣ c - m ∧ ¬ n ∣ c - 1 - m ∧ sw n c e m = e m := by
    intro m hm
    simp only [mem_erase, mem_Ico] at hm
    refine ⟨not_dvd_window (c := c - 1) (by omega) (by omega) (by omega),
      not_dvd_window (c := c - 1) (by omega) (by omega) (by omega), ?_⟩
    exact sw_other e (not_dvd_window (c := c - 1) (by omega) (by omega) (by omega))
      (not_dvd_window (c := c - 1) (by omega) (by omega) (by omega))
  have e1 : ∑ m ∈ ((Ico (c - 1) (c - 1 + n)).erase (c - 1)).erase c,
        (|F n (sw n c e) (c - 1) m| + |F n (sw n c e) c m|) =
      ∑ m ∈ ((Ico (c - 1) (c - 1 + n)).erase (c - 1)).erase c, (|F n e (c - 1) m| + |F n e c m|) := by
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨a, b, d⟩ := hR m hm
    have : (c - m) / n = (c - 1 - m) / n := by
      have := fl_succ h0 (a := c - 1 - m) (by rwa [show c - 1 - m + 1 = c - m by ring])
      rwa [show c - 1 - m + 1 = c - m by ring] at this
    simp only [F, d, sw_left hn, sw_right, this]; ring
  have e2 : ∑ x ∈ ((Ico (c - 1) (c - 1 + n)).erase (c - 1)).erase c,
        ∑ y ∈ ((Ico (c - 1) (c - 1 + n)).erase (c - 1)).erase c, |F n (sw n c e) x y| =
      ∑ x ∈ ((Ico (c - 1) (c - 1 + n)).erase (c - 1)).erase c,
        ∑ y ∈ ((Ico (c - 1) (c - 1 + n)).erase (c - 1)).erase c, |F n e x y| :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
      simp only [F, (hR x hx).2.2, (hR y hy).2.2]
  have e3 : |F n (sw n c e) (c - 1) c| = |F n e (c - 1) c - 1| := by
    have a := fl_neg h0 (fun h' => hd (h.inj _ _ h'))
    have b : (c - 1 - c) / n = -1 := by
      rw [show c - 1 - c = n * (-1) + (n - 1) by ring, fl (by omega) (by omega)]
    rw [neg_sub] at a
    simp only [F, sw_left hn, sw_right, a, b]
    rw [← abs_neg]; congr 1; ring
  rw [e1, e2, e3]; ring

/-- Swapping two neighbours in the wrong order removes exactly one crossing. -/
theorem N_sw_desc {n e} (h : Aff n e) (hn : 2 ≤ n) {c : ℤ} (hc : e c < e (c - 1)) :
    N n (sw n c e) + 2 = N n e := by
  have h0 : 0 < n := by omega
  have b : (c - 1 - c) / n = -1 := by
    rw [show c - 1 - c = n * (-1) + (n - 1) by ring, fl (by omega) (by omega)]
  have a : 0 ≤ (e (c - 1) - e c) / n := Int.ediv_nonneg (by omega) (by omega)
  have hF : 1 ≤ F n e (c - 1) c := by simp only [F, b]; omega
  rw [N_sw h hn, abs_of_nonneg (by omega : 0 ≤ F n e (c - 1) c - 1), abs_of_nonneg (by omega)]
  ring

theorem N_sw_le {n e} (h : Aff n e) (hn : 2 ≤ n) (c : ℤ) : N n (sw n c e) ≤ N n e + 2 := by
  rw [N_sw h hn]
  have := abs_sub (F n e (c - 1) c) 1
  simp at this; linarith

end Big3Sort
