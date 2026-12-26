import Sorting.Plain

/-!
# An explicit formula for `M(p)`

Main result: `Big3Sort.fewestSwaps_formula`. The number `M(p)` of `plain_bounds` is the least of `2 n`
explicit numbers, one for each direction and each rotation of the sorted circle. Each of them is a sum over
pairs of pancakes, so all of them together take about `n³` steps.
-/

namespace Big3Sort
open Finset

/-! ## Definitions -/

/-- How far to the right pancake `i` is from its place, for direction `s` and rotation `r`; at least `0`
and below `n`. -/
def disp (n : ℕ) (p : List ℕ) (s : Bool) (r : ℕ) (i : ℤ) : ℤ :=
  ((if s then (p.getD i.toNat 0 : ℤ) else -(p.getD i.toNat 0 : ℤ)) + r - i) % n

/-- The pancakes that go left instead: the `(∑ d) / n` largest `d`, ties broken from left to right. -/
def goLeft (n : ℕ) (d : ℤ → ℤ) : Finset ℤ :=
  (Ico 0 (n : ℤ)).filter fun i =>
    (((Ico 0 (n : ℤ)).filter fun j => d i < d j ∨ (d j = d i ∧ j < i)).card : ℤ) < (∑ j ∈ Ico 0 (n : ℤ), d j) / n

/-- The target place of pancake `i`. -/
def target (n : ℕ) (d : ℤ → ℤ) (i : ℤ) : ℤ := i + d i - if i ∈ goLeft n d then (n : ℤ) else 0

/-- Shi's formula for the number of swaps. -/
def shi (n : ℕ) (t : ℤ → ℤ) : ℤ := ∑ i ∈ Ico 0 (n : ℤ), ∑ j ∈ Ico 0 (n : ℤ), if i < j then |(t j - t i) / n| else 0

/-! ## Sums over a window -/

theorem res_image {n : ℤ} {e} (h : Aff n e) (hn : 0 < n) :
    (Ico 0 n).image (fun l => e l % n) = Ico 0 n := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro v hv
    obtain ⟨l, _, rfl⟩ := mem_image.1 hv
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  · rw [card_image_of_injOn]
    intro x hx y hy hxy
    rw [mem_coe, mem_Ico] at hx hy
    by_contra q
    exact not_dvd_window (c := 0) (by omega) (by omega) q (h.inj x y (mod_eq_iff.1 hxy))

theorem res_injOn {n : ℤ} {e} (h : Aff n e) : Set.InjOn (fun l => e l % n) (Ico 0 n : Finset ℤ) := by
  intro x hx y hy hxy
  rw [mem_coe, mem_Ico] at hx hy
  by_contra q
  exact not_dvd_window (c := 0) (by omega) (by omega) q (h.inj x y (mod_eq_iff.1 hxy))

theorem floor_sum_succ {n : ℤ} {e} (h : Aff n e) (hn : 0 < n) (y : ℤ) :
    ∑ l ∈ Ico 0 n, (y + 1 - e l) / n = ∑ l ∈ Ico 0 n, (y - e l) / n + 1 := by
  have hm : (y + 1) % n ∈ (Ico 0 n).image (fun l => e l % n) := by
    rw [res_image h hn]; exact mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  obtain ⟨l0, hl0, h0⟩ := mem_image.1 hm
  have h1 : ∀ l ∈ Ico 0 n, (y + 1 - e l) / n = (y - e l) / n + if l = l0 then 1 else 0 := by
    intro l hl
    rw [show y + 1 - e l = y - e l + 1 by ring]
    split_ifs with q
    · subst q
      exact fl_succ' hn (by rw [show y - e l + 1 = y + 1 - e l by ring]; exact mod_eq_iff.1 h0.symm)
    · rw [add_zero]
      refine fl_succ hn fun hd => q (res_injOn h hl hl0 ?_)
      rw [show y - e l + 1 = y + 1 - e l by ring] at hd
      exact (mod_eq_iff.2 hd).symm.trans h0.symm
  rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq' _ l0]
  simp only [hl0, ite_true]

theorem floor_sum {n : ℤ} {e} (h : Aff n e) (hn : 0 < n) (x y : ℤ) :
    ∑ l ∈ Ico 0 n, (x - e l) / n = ∑ l ∈ Ico 0 n, (y - e l) / n + (x - y) := by
  have : ∀ k : ℤ, ∑ l ∈ Ico 0 n, (y + k - e l) / n = ∑ l ∈ Ico 0 n, (y - e l) / n + k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [← add_assoc, floor_sum_succ h hn, ih]; ring
    | pred i ih =>
      have := floor_sum_succ h hn (y + (-(i : ℤ) - 1))
      rw [show y + (-(i : ℤ) - 1) + 1 = y + -(i : ℤ) by ring, ih] at this
      linarith
  have := this (x - y)
  rwa [show y + (x - y) = x by ring] at this

/-- The total overtaking of `i`, compared with that of `j`, is the difference of their displacements. -/
theorem sum_F {n : ℤ} {e} (h : Aff n e) (hn : 0 < n) (i j : ℤ) :
    ∑ l ∈ Ico 0 n, (F n e i l - F n e j l) = (e i - i) - (e j - j) := by
  have a := floor_sum h hn (e i) (e j)
  have b := floor_sum (aff_id (n := n)) hn i j
  simp only [id] at b
  simp only [F, sum_sub_distrib]
  rw [a, b]; ring

theorem F_le_one {n : ℤ} {e} (hn : 0 < n) {x y : ℤ} (h : (e x - x) - (e y - y) ≤ n) : F n e x y ≤ 1 := by
  have : (e x - e y) / n ≤ (x - y + n * 1) / n := Int.ediv_le_ediv hn (by linarith)
  rw [fl_add_mul hn] at this
  simp only [F]; omega

theorem F_nonneg {n : ℤ} {e} (hn : 0 < n) {x y : ℤ} (h : e y - y ≤ e x - x) : 0 ≤ F n e x y := by
  have : (x - y) / n ≤ (e x - e y) / n := Int.ediv_le_ediv hn (by linarith)
  simp only [F]; omega

/-- Exact effect of one exchange between the pancake with the largest and the one with the smallest
displacement. -/
theorem N_bump_one {n : ℤ} {e} (h : Aff n e) (hn : 0 < n) {i j : ℤ} (hi : i ∈ Ico 0 n) (hj : j ∈ Ico 0 n)
    (hF : ∀ x y, F n e x y ≤ 1) (hmax : ∀ l ∈ Ico 0 n, e l - l ≤ e i - i)
    (hmin : ∀ l ∈ Ico 0 n, e j - j ≤ e l - l) (hd : n ≤ (e i - i) - (e j - j)) :
    N n (bump n 1 i j e) = N n e + 4 * (n - ((e i - i) - (e j - j))) := by
  have hij : i ≠ j := by rintro rfl; omega
  have hw := mem_Ico.1 hi
  have hw' := mem_Ico.1 hj
  have hnd : ¬ n ∣ i - j := not_dvd_window (c := 0) (by omega) (by omega) hij
  have f1 : F n e i j = 1 := by
    have : (i - j + n * 1) / n ≤ (e i - e j) / n := Int.ediv_le_ediv hn (by linarith)
    rw [fl_add_mul hn] at this
    have := hF i j
    simp only [F] at this ⊢; omega
  have f2 : F n e j i = -1 := by rw [F_antisymm h hn hnd, f1]
  have hj' : j ∈ (Ico 0 n).erase i := mem_erase.2 ⟨hij.symm, hj⟩
  have hs := sum_F h hn i j
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj', F_self, F_self, f1, f2] at hs
  have hc : (((Ico 0 n).erase i).erase j).card = (n - 2).toNat := by
    rw [card_erase_of_mem hj', card_erase_of_mem hi, Int.card_Ico]; omega
  have hn2 : 2 ≤ n := by omega
  have ht : ∑ m ∈ ((Ico 0 n).erase i).erase j,
      ((|F n e i m - 1| - |F n e i m|) + (|F n e j m + 1| - |F n e j m|)) =
      ∑ m ∈ ((Ico 0 n).erase i).erase j, (2 - 2 * (F n e i m - F n e j m)) := by
    refine sum_congr rfl fun m hm => ?_
    have hm' : m ∈ Ico 0 n := mem_of_mem_erase (mem_of_mem_erase hm)
    have hmj : m ≠ j := (mem_erase.1 hm).1
    have := mem_Ico.1 hm'
    have a1 := hF i m
    have a2 := F_nonneg hn (hmax m hm')
    have b1 := hF m j
    have b2 := F_nonneg hn (hmin m hm')
    have b3 := F_antisymm h hn (x := m) (y := j) (not_dvd_window (c := 0) (by omega) (by omega) hmj)
    rw [b3]
    generalize F n e i m = u at *
    generalize F n e m j = v at *
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    all_goals obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    all_goals norm_num
  have hs' : ∑ x ∈ ((Ico 0 n).erase i).erase j, (F n e i x - F n e j x) = (e i - i) - (e j - j) - 2 := by
    linarith
  rw [N_bump h hn hi hj hij, ht, f1, sum_sub_distrib, ← mul_sum, hs', sum_const, hc]
  simp only [nsmul_eq_mul, Int.toNat_of_nonneg (show 0 ≤ n - 2 by omega)]
  norm_num
  linarith

/-- In a best lift all displacements are within `n` of each other. -/
theorem Best.spread {n : ℤ} {e} (h : Best n 1 e) (hn : 0 < n) {x y : ℤ} (hx : x ∈ Ico 0 n) (hy : y ∈ Ico 0 n) :
    (e x - x) - (e y - y) ≤ n := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image (Ico 0 n) (fun l => e l - l) ⟨x, hx⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image (Ico 0 n) (fun l => e l - l) ⟨x, hx⟩
  by_contra q
  have a := hmax x hx
  have b := hmin y hy
  have := N_bump_one h.1 hn hi hj (fun x y => by have := h.F_lt hn one_pos x y; omega) hmax hmin (by omega)
  have := h.2 (bump n 1 i j e) (aff_bump h.1) (fun _ => bump_dvd)
  omega

/-! ## The lifts of the formula -/

/-- The lift with displacements `d`, lowered by `n` on the set `W`. -/
def lft (n : ℕ) (d : ℤ → ℤ) (W : Finset ℤ) (x : ℤ) : ℤ :=
  x % n + d (x % n) - (if x % n ∈ W then (n : ℤ) else 0) + n * (x / n)

theorem lft_window {n : ℕ} {d W} {x : ℤ} (hx : x ∈ Ico 0 (n : ℤ)) :
    lft n d W x = x + d x - if x ∈ W then (n : ℤ) else 0 := by
  rw [mem_Ico] at hx
  rw [lft, Int.emod_eq_of_lt hx.1 hx.2, Int.ediv_eq_zero_of_lt hx.1 hx.2]; ring

theorem N_eq_shi {n : ℕ} (hn : 0 < n) {e t : ℤ → ℤ} (h : Aff n e) (ht : ∀ x ∈ Ico 0 (n : ℤ), e x = t x) :
    N n e = 2 * shi n t := by
  have h1 : ∀ x ∈ Ico 0 (n : ℤ), ∀ y ∈ Ico 0 (n : ℤ), |F n e x y| =
      (if x < y then |(t y - t x) / n| else 0) + if y < x then |(t x - t y) / n| else 0 := by
    intro x hx y hy
    have key : ∀ x ∈ Ico 0 (n : ℤ), ∀ y ∈ Ico 0 (n : ℤ), y < x → |F n e x y| = |(t x - t y) / n| := by
      intro x hx y hy q
      rw [F, ht x hx, ht y hy]
      rw [mem_Ico] at hx hy
      rw [Int.ediv_eq_zero_of_lt (a := x - y) (by omega) (by omega), sub_zero]
    rcases lt_trichotomy x y with q | rfl | q
    · rw [F_abs_symm h (by omega), key y hy x hx q]; simp [q, q.le]
    · simp [F_self]
    · rw [key x hx y hy q]; simp [q, q.le]
  unfold N
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => h1 x hx y hy]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => if y < x then |(t x - t y) / (n : ℤ)| else 0)]
  simp only [shi]; ring

/-- The sorted circle or its mirror image. -/
def dirT (n : ℕ) (s : Bool) : ℤ → ℕ := if s then plainT n else mir (plainT n)

theorem dir_iff {n : ℕ} (hn : 3 ≤ n) (s : Bool) {v : ℕ} (hv : 1 ≤ v ∧ v ≤ n) (y : ℤ) :
    dirT n s y = v ↔ (n : ℤ) ∣ y - ((if s then (v : ℤ) else -v) + if s then -1 else 0) := by
  have hT := plainT_line hn
  have h0 : plainT n (v - 1) = v := by
    simp only [plainT]; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  cases s
  · simp only [dirT, mir, Bool.false_eq_true, ite_false]
    conv_lhs => rw [← h0]
    rw [hT.inj, mul_one, ← dvd_neg]
    refine iff_of_eq (congrArg _ ?_); ring
  · simp only [dirT, ite_true]
    conv_lhs => rw [← h0]
    rw [hT.inj, mul_one]
    refine iff_of_eq (congrArg _ ?_); ring

theorem N_add_const {n : ℤ} {e} (c : ℤ) : N n (fun x => e x + c) = N n e := by
  unfold N F
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [add_sub_add_right_eq_sub]

theorem aff_add_const {n : ℤ} {e} (h : Aff n e) (c : ℤ) : Aff n (fun x => e x + c) :=
  ⟨fun x => by rw [h.per]; ring, fun x y hd => h.inj x y (by rwa [add_sub_add_right_eq_sub] at hd)⟩

/-- `S` is an upper set for `d`. -/
def Top (n : ℕ) (d : ℤ → ℤ) (W : Finset ℤ) : Prop :=
  W ⊆ Ico 0 (n : ℤ) ∧ ∀ i ∈ W, ∀ j ∈ Ico 0 (n : ℤ), j ∉ W → d j ≤ d i

/-- All choices of the `m` largest displacements give the same number of crossings. -/
theorem top_same {n : ℕ} (hn : 0 < n) {d : ℤ → ℤ} (hd : ∀ x, 0 ≤ d x ∧ d x < n) (k : ℕ) :
    ∀ {W W' : Finset ℤ}, (W \ W').card = k → W.card = W'.card → Top n d W → Top n d W' →
      Aff n (lft n d W) → (∀ U, Aff n (lft n d U) → N n (lft n d W) ≤ N n (lft n d U)) →
      Aff n (lft n d W') ∧ N n (lft n d W') = N n (lft n d W) := by
  induction k with
  | zero =>
    intro W W' h1 h2 _ _ h5 _
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h1
    rw [← eq_of_subset_of_card_le h1 h2.ge]
    exact ⟨h5, rfl⟩
  | succ k ih =>
    intro W W' h1 h2 h3 h4 h5 h6
    obtain ⟨i, hi⟩ : (W \ W').Nonempty := card_pos.1 (by omega)
    obtain ⟨j, hj⟩ : (W' \ W).Nonempty := by
      refine card_pos.1 ?_
      have a := card_sdiff_add_card_inter W W'
      have b := card_sdiff_add_card_inter W' W
      rw [inter_comm] at b; omega
    rw [mem_sdiff] at hi hj
    have hi0 := h3.1 hi.1
    have hj0 := h4.1 hj.1
    have hij : i ≠ j := by rintro rfl; exact hj.2 hi.1
    have hde : d i = d j := le_antisymm (h4.2 j hj.1 i hi0 hi.2) (h3.2 i hi.1 j hj0 hj.2)
    -- displacements inside the window
    have D : ∀ l ∈ Ico 0 (n : ℤ), lft n d W l - l = d l - if l ∈ W then (n : ℤ) else 0 := fun l hl => by
      rw [lft_window hl]; ring
    have Dj : lft n d W j - j = d j := by rw [D j hj0]; simp [hj.2]
    have Di : lft n d W i - i = d j - n := by rw [D i hi0]; simp [hi.1, hde]
    have hmax : ∀ l ∈ Ico 0 (n : ℤ), lft n d W l - l ≤ lft n d W j - j := by
      intro l hl
      rw [Dj, D l hl]
      split_ifs with q
      · have := hd l; have := hd j; omega
      · have := h3.2 i hi.1 l hl q; omega
    have hmin : ∀ l ∈ Ico 0 (n : ℤ), lft n d W i - i ≤ lft n d W l - l := by
      intro l hl
      rw [Di, D l hl]
      split_ifs with q
      · have := h3.2 l q j hj0 hj.2; omega
      · have := hd l; have := hd j; omega
    have hF : ∀ x y, F n (lft n d W) x y ≤ 1 := by
      intro x y
      have m : ∀ z : ℤ, z % n ∈ Ico 0 (n : ℤ) := fun z =>
        mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      rw [F_emod h5 (by omega)]
      refine F_le_one (by omega) ?_
      have a := hmax _ (m x)
      have b := hmin _ (m y)
      omega
    have hN := N_bump_one h5 (by omega) hj0 hi0 hF hmax hmin (by omega)
    rw [show (n : ℤ) - (lft n d W j - j - (lft n d W i - i)) = 0 by omega, mul_zero, add_zero] at hN
    have hB : bump n 1 j i (lft n d W) = lft n d (insert j (W.erase i)) := by
      funext x
      have mj : (n : ℤ) ∣ x - j ↔ x % n = j := by
        rw [← mod_eq_iff, Int.emod_eq_of_lt (mem_Ico.1 hj0).1 (mem_Ico.1 hj0).2]
      have mi : (n : ℤ) ∣ x - i ↔ x % n = i := by
        rw [← mod_eq_iff, Int.emod_eq_of_lt (mem_Ico.1 hi0).1 (mem_Ico.1 hi0).2]
      simp only [bump, mj, mi, lft, mem_insert, mem_erase]
      by_cases q1 : x % n = j
      · simp [q1, hj.2]; ring
      by_cases q2 : x % n = i
      · simp [q2, hi.1, hij]; ring
      · simp [q1, q2]
    rw [hB] at hN
    have hA : Aff n (lft n d (insert j (W.erase i))) := hB ▸ aff_bump h5
    have key := ih (W := insert j (W.erase i)) (W' := W') ?_ ?_ ?_ h4 hA (fun U hU => hN ▸ h6 U hU)
    · exact ⟨key.1, key.2.trans hN⟩
    · have : insert j (W.erase i) \ W' = (W \ W').erase i := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨a, b⟩, c⟩
          · exact absurd hj.1 c
          · exact ⟨a, b, c⟩
        · rintro ⟨a, b, c⟩; exact ⟨.inr ⟨a, b⟩, c⟩
      rw [this, card_erase_of_mem (mem_sdiff.2 hi)]; omega
    · rw [card_insert_of_notMem (by simp [hj.2]), card_erase_of_mem hi.1, ← h2]
      have := card_pos.2 ⟨i, hi.1⟩; omega
    · refine ⟨insert_subset hj0 ((erase_subset _ _).trans h3.1), fun a ha b hb hb' => ?_⟩
      simp only [mem_insert, mem_erase, not_or, not_and] at ha hb'
      have hbb : d b ≤ d j := by
        by_cases q : b ∈ W
        · have : b = i := by by_contra q'; exact hb'.2 q' q
          rw [this, hde]
        · rw [← hde]; exact h3.2 i hi.1 b hb q
      rcases ha with rfl | ⟨_, ha⟩
      · exact hbb
      · exact hbb.trans (h3.2 a ha j hj0 hj.2)

/-- `goLeft` really picks the `m` largest displacements, where `n m` is their sum. -/
theorem goLeft_top {n : ℕ} (hn : 0 < n) {d : ℤ → ℤ} {m : ℕ} (hm : m ≤ n)
    (hs : ∑ j ∈ Ico 0 (n : ℤ), d j = n * m) : Top n d (goLeft n d) ∧ (goLeft n d).card = m := by
  have hdiv : (∑ j ∈ Ico 0 (n : ℤ), d j) / n = m := by rw [hs, Int.mul_ediv_cancel_left _ (by omega)]
  let κ : ℤ → ℤ := fun i => -(d i * n) + i
  have hκ : ∀ i ∈ Ico 0 (n : ℤ), ∀ j ∈ Ico 0 (n : ℤ), κ j < κ i ↔ d i < d j ∨ (d j = d i ∧ j < i) := by
    intro i hi j hj
    rw [mem_Ico] at hi hj
    simp only [κ]
    constructor
    · intro h
      rcases lt_trichotomy (d i) (d j) with q | q | q
      · exact .inl q
      · right; rw [q] at h; exact ⟨q.symm, by omega⟩
      · have : (d j + 1) * n ≤ d i * n := mul_le_mul_of_nonneg_right q (by omega)
        rw [add_mul] at this; omega
    · rintro (q | ⟨q, q'⟩)
      · have : (d i + 1) * n ≤ d j * n := mul_le_mul_of_nonneg_right q (by omega)
        rw [add_mul] at this; omega
      · rw [q]; omega
  have hinj : Set.InjOn κ (Ico 0 (n : ℤ) : Finset ℤ) := by
    intro x hx y hy hxy
    have a := (hκ x hx y hy).not.1 (by omega)
    have b := (hκ y hy x hx).not.1 (by omega)
    push Not at a b
    have : d x = d y := le_antisymm (b.1) (a.1)
    exact le_antisymm (a.2 this.symm) (b.2 this)
  obtain ⟨τ, hτ⟩ := threshold ((Ico 0 (n : ℤ)).image κ) m (by
    rw [card_image_of_injOn hinj, Int.card_Ico]; omega)
  have hcard : ∀ σ, ((Ico 0 (n : ℤ)).filter fun j => κ j < σ).card = (((Ico 0 (n : ℤ)).image κ).filter (· < σ)).card := by
    intro σ
    rw [filter_image, card_image_of_injOn (hinj.mono (coe_subset.2 (filter_subset _ _)))]
  have hG : goLeft n d = (Ico 0 (n : ℤ)).filter fun i => κ i < τ := by
    unfold goLeft
    refine filter_congr fun i hi => ?_
    rw [hdiv, ← filter_congr (hκ i hi)]
    rw [← hcard] at hτ
    constructor
    · intro h
      by_contra q
      have : ((Ico 0 (n : ℤ)).filter fun j => κ j < τ).card ≤ ((Ico 0 (n : ℤ)).filter fun j => κ j < κ i).card :=
        card_le_card fun x hx => by rw [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
      omega
    · intro h
      have : ((Ico 0 (n : ℤ)).filter fun j => κ j < κ i).card < ((Ico 0 (n : ℤ)).filter fun j => κ j < τ).card := by
        refine card_lt_card ⟨fun x hx => ?_, fun hx => ?_⟩
        · rw [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
        · have := hx (mem_filter.2 ⟨hi, h⟩); rw [mem_filter] at this; omega
      omega
  refine ⟨⟨hG ▸ filter_subset _ _, fun i hi j hj hj' => ?_⟩, by rw [hG, hcard, hτ]⟩
  rw [hG, mem_filter] at hi hj'
  have : κ i < κ j := by have : ¬ κ j < τ := fun q => hj' ⟨hj, q⟩; omega
  rcases (hκ j hj i hi.1).1 this with q | q
  · exact q.le
  · exact q.1.ge

/-- **The formula for `M(p)`.** It is the least of the `2 n` numbers `shi n (target n (disp n p s r))`, where
`s` is one of the two directions and `r < n` a rotation. -/
theorem fewestSwaps_formula {n : ℕ} (hn : 3 ≤ n) {p : List ℕ} (hp : p.Perm (List.range' 1 n)) :
    IsLeast {m : ℤ | ∃ s : Bool, ∃ r < n, m = shi n (target n (disp n p s r))} (fewestSwaps n p) := by
  have hT := plainT_line hn
  have hn0 : (0 : ℤ) < n := by omega
  have mW : ∀ z : ℤ, z % n ∈ Ico 0 (n : ℤ) := fun z =>
    mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  obtain ⟨m, hm, _, ⟨T0, e, h0, hb, hf, hN⟩, hmin, _, _⟩ := plain_core hn hp
  obtain ⟨e0, he0, hf0⟩ := plainF_lift hn hp
  have hv : ∀ x : ℤ, 1 ≤ plainF n p x ∧ plainF n p x ≤ n := by
    intro x
    have a := Int.emod_nonneg (e0 x) (by omega : (n : ℤ) ≠ 0)
    have b := Int.emod_lt_of_pos (e0 x) hn0
    rw [hf0]; simp only [plainT]; omega
  have hinj : ∀ x y, plainF n p x = plainF n p y → (n : ℤ) ∣ x - y := by
    intro x y h
    rw [hf0] at h
    refine he0.inj x y ?_
    have := (hT.inj _ _).1 h
    rwa [mul_one] at this
  have hd : ∀ s r x, 0 ≤ disp n p s r x ∧ disp n p s r x < n := fun s r x =>
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hn0⟩
  have two : ∀ s, Two (plainT n) (dirT n s) := by
    intro s; cases s
    · exact .inr rfl
    · exact .inl rfl
  -- every lift of the formula is a lift of the stack
  have good : ∀ s r W, let e1 := fun x => lft n (disp n p s r) W x + ((if s then -1 else 0) - (r : ℤ))
      plainF n p = (fun x => dirT n s (e1 x)) ∧ Aff n e1 := by
    intro s r W e1
    have h1 : plainF n p = (fun x => dirT n s (e1 x)) := by
      funext x
      symm
      rw [dir_iff hn s (hv x)]
      have a : (n : ℤ) ∣ (if s then (plainF n p x : ℤ) else -(plainF n p x : ℤ)) + r - x % n - disp n p s r (x % n) :=
        by
          simp only [disp, plainF]
          exact Int.dvd_self_sub_emod
      have b : (n : ℤ) ∣ if x % n ∈ W then (n : ℤ) else 0 := by split_ifs <;> simp
      have c := dvd_sub (dvd_sub (Dvd.intro (x / n) rfl : (n : ℤ) ∣ n * (x / n)) b) a
      convert c using 1
      simp only [e1, lft]; ring
    refine ⟨h1, ⟨fun x => ?_, fun x y hxy => hinj x y ?_⟩⟩
    · have := fl_add_mul hn0 x 1
      rw [mul_one] at this
      simp only [e1, lft, Int.add_emod_right, this]; ring
    · rw [h1]
      refine ((hT.two (two s)).inj _ _).2 ?_
      rwa [mul_one]
  have good' : ∀ s r W, Aff n (lft n (disp n p s r) W) := fun s r W => by
    have := aff_add_const (good s r W).2 (-((if s then -1 else 0) - (r : ℤ)))
    simp only [add_neg_cancel_right] at this
    exact this
  have shiN : ∀ s r, N n (lft n (disp n p s r) (goLeft n (disp n p s r))) = 2 * shi n (target n (disp n p s r)) :=
    fun s r => N_eq_shi (by omega) (good' s r _) fun x hx => lft_window hx
  have low : ∀ s r W, 2 * (m : ℤ) ≤ N n (lft n (disp n p s r) W) := by
    intro s r W
    obtain ⟨a, b⟩ := good s r W
    have := hmin _ _ (two s) b a
    rwa [N_add_const] at this
  rw [hm]
  constructor
  · -- the best lift is one of them
    obtain ⟨s, rfl⟩ : ∃ s, T0 = dirT n s := by
      rcases h0 with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, ∑ x ∈ Ico 0 (n : ℤ), (e x - x) = n * c := by
      refine ⟨∑ x ∈ Ico 0 (n : ℤ), e x / n, ?_⟩
      have a : ∑ x ∈ Ico 0 (n : ℤ), e x % n = ∑ x ∈ Ico 0 (n : ℤ), x := by
        conv_rhs => rw [← res_image hb.1 hn0]
        rw [sum_image (res_injOn hb.1)]
      rw [mul_sum, sum_sub_distrib, ← a, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      have := Int.mul_ediv_add_emod (e x) n; linarith
    let D : ℤ → ℤ := fun x => e x - c - x
    have hD0 : ∑ x ∈ Ico 0 (n : ℤ), D x = 0 := by
      have : ∑ x ∈ Ico 0 (n : ℤ), D x = ∑ x ∈ Ico 0 (n : ℤ), (e x - x) - ∑ x ∈ Ico 0 (n : ℤ), c := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by simp only [D]; ring
      rw [this, hc, sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul, sub_self]
    have hsp : ∀ x ∈ Ico 0 (n : ℤ), ∀ y ∈ Ico 0 (n : ℤ), D x - D y ≤ n := by
      intro x hx y hy
      have := hb.spread hn0 hx hy
      simp only [D]; linarith
    have hhi : ∀ x ∈ Ico 0 (n : ℤ), D x < n := by
      intro x hx
      by_contra q
      have : D x ≤ ∑ y ∈ Ico 0 (n : ℤ), D y :=
        single_le_sum (fun y hy => by have := hsp x hx y hy; omega) hx
      omega
    have hlo : ∀ x ∈ Ico 0 (n : ℤ), -n ≤ D x := by
      intro x hx
      by_contra q
      have : -D x ≤ ∑ y ∈ Ico 0 (n : ℤ), -D y :=
        single_le_sum (f := fun y => -D y) (fun y hy => by have := hsp y hy x hx; omega) hx
      rw [sum_neg_distrib] at this
      omega
    obtain ⟨r, hr, hrd⟩ : ∃ r < n, (n : ℤ) ∣ ((if s then -1 else 0) - c) - (r : ℤ) := by
      refine ⟨(((if s then -1 else 0) - c) % n).toNat, ?_, ?_⟩
      · have := Int.emod_nonneg ((if s then -1 else 0) - c) (by omega : (n : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos ((if s then -1 else 0) - c) hn0
        omega
      · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        exact Int.dvd_self_sub_emod
    let W : Finset ℤ := (Ico 0 (n : ℤ)).filter fun x => D x < 0
    have hdD : ∀ x ∈ Ico 0 (n : ℤ), disp n p s r x = D x + if x ∈ W then (n : ℤ) else 0 := by
      intro x hx
      have hx' := mem_Ico.1 hx
      have a : (n : ℤ) ∣ D x - disp n p s r x := by
        have a1 := (dir_iff hn s (hv x) (e x)).1 (congrFun hf x).symm
        have a2 : (n : ℤ) ∣ (if s then (plainF n p x : ℤ) else -(plainF n p x : ℤ)) + r - x - disp n p s r x := by
          simp only [disp, plainF]
          rw [Int.emod_eq_of_lt hx'.1 hx'.2]
          exact Int.dvd_self_sub_emod
        have := dvd_add (dvd_add a1 a2) hrd
        convert this using 1
        simp only [D]; ring
      have b := hd s r x
      have b1 := hhi x hx
      have b2 := hlo x hx
      obtain ⟨k, hk⟩ := a
      have hW : x ∈ W ↔ D x < 0 := by simp only [W, mem_filter, hx, true_and]
      by_cases q : D x < 0
      · rw [ite_eq_left (hW.2 q)]
        have k1 : k = -1 := by
          have : k < 0 := by by_contra q'; have := mul_nonneg hn0.le (not_lt.1 q'); omega
          have : -2 < k := by
            by_contra q'
            have := mul_le_mul_of_nonneg_left (not_lt.1 q') hn0.le; omega
          omega
        rw [k1] at hk; omega
      · rw [ite_eq_right (hW.not.2 q)]
        have k1 : k = 0 := by
          have : k < 1 := by
            by_contra q'
            have := mul_le_mul_of_nonneg_left (not_lt.1 q') hn0.le; omega
          have : -1 < k := by
            by_contra q'
            have := mul_le_mul_of_nonneg_left (not_lt.1 q') hn0.le; omega
          omega
        rw [k1] at hk; omega
    have heq : ∀ x ∈ Ico 0 (n : ℤ), lft n (disp n p s r) W x = e x + -c := by
      intro x hx
      rw [lft_window hx, hdD x hx]; simp only [D]; ring
    have hNW : N n (lft n (disp n p s r) W) = 2 * m := by
      rw [← hN, ← N_add_const (e := e) (-c), N_eq_shi (by omega) (good' s r W) fun x _ => rfl,
        N_eq_shi (by omega) (aff_add_const hb.1 (-c)) fun x hx => (heq x hx).symm]
    have hWsub : W ⊆ Ico 0 (n : ℤ) := filter_subset _ _
    have hsum : ∑ j ∈ Ico 0 (n : ℤ), disp n p s r j = n * (W.card : ℕ) := by
      rw [sum_congr rfl hdD, sum_add_distrib, hD0, zero_add, sum_ite_mem, inter_eq_right.2 hWsub, sum_const,
        nsmul_eq_mul, mul_comm]
    have hWc : W.card ≤ n := by have := card_le_card hWsub; rwa [Int.card_Ico, sub_zero, Int.toNat_natCast] at this
    obtain ⟨t1, t2⟩ := goLeft_top (by omega) hWc hsum
    have hWtop : Top n (disp n p s r) W := by
      refine ⟨hWsub, fun i hi j hj hj' => ?_⟩
      have := hsp j hj i (hWsub hi)
      rw [hdD j hj, hdD i (hWsub hi), ite_eq_left hi, ite_eq_right hj']; omega
    have key := (top_same (by omega) (hd s r) _ rfl t2.symm hWtop t1 (good' s r W)
      (fun U _ => hNW ▸ low s r U)).2
    exact ⟨s, r, hr, by have := shiN s r; omega⟩
  · rintro _ ⟨s, r, _, rfl⟩
    have := low s r (goLeft n (disp n p s r))
    have := shiN s r
    omega

end Big3Sort

#print axioms Big3Sort.fewestSwaps_formula
