import Sorting.Affine

/-!
# Choosing the best lift

A pancake may go round the circle a few more or fewer times. `bump` sends pancake `i` round `w` units less
and pancake `j` round `w` units more. If `i` overtakes `j` at least `2 w` times, this lowers `N`. So in a
best lift nobody overtakes anybody that often, and the targets in one window are close together.
-/

namespace Big3Sort
open Finset

theorem N_shift {n r : ℤ} : N n (fun x => x + r) = 0 := by
  unfold N
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  simp [F]

/-- Either some neighbours are in the wrong order, or the circle is sorted. -/
theorem desc_or_sorted {n e} (h : Aff n e) (hn : 0 < n) :
    (∃ c, e c < e (c - 1)) ∨ ∃ r, e = fun x => x + r := by
  by_cases hd : ∃ c, e c < e (c - 1)
  · exact .inl hd
  · refine .inr ⟨e 0, ?_⟩
    push Not at hd
    have h1 : ∀ x, e x + 1 ≤ e (x + 1) := by
      intro x
      have a := hd (x + 1)
      rw [add_sub_cancel_right] at a
      have : e x ≠ e (x + 1) := fun q => by have := h.injective hn q; omega
      omega
    have h2 : ∀ (j : ℕ) x, e x + j ≤ e (x + j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => intro x; have := ih x; have := h1 (x + j); push_cast; rw [← add_assoc x]; omega
    have h3 : ∀ x, e (x + 1) = e x + 1 := by
      intro x
      have a := h2 (n - 1).toNat (x + 1)
      rw [Int.toNat_of_nonneg (by omega), show x + 1 + (n - 1) = x + n by ring, h.per] at a
      have := h1 x; omega
    funext x
    induction x using Int.induction_on with
    | zero => simp
    | succ i ih => rw [h3, ih]; ring
    | pred i ih => have := h3 (-(i : ℤ) - 1); rw [sub_add_cancel, ih] at this; linarith

/-- Pancake `i` goes `n w` places less far, pancake `j` goes `n w` places further. -/
def bump (n w i j : ℤ) (e : ℤ → ℤ) (x : ℤ) : ℤ :=
  if n ∣ x - i then e x - n * w else if n ∣ x - j then e x + n * w else e x

theorem bump_dvd {n w i j e x} : n * w ∣ bump n w i j e x - e x := by
  unfold bump; split_ifs
  · exact ⟨-1, by ring⟩
  · exact ⟨1, by ring⟩
  · simp

theorem aff_of_congr {n e e'} (h : Aff n e) (hp : ∀ x, e' (x + n) = e' x + n) (hd : ∀ x, n ∣ e' x - e x) :
    Aff n e' := ⟨hp, fun x y hxy => h.inj x y <| by
  have := dvd_add (dvd_sub hxy (hd x)) (hd y)
  rwa [show e' x - e' y - (e' x - e x) + (e' y - e y) = e x - e y by ring] at this⟩

theorem aff_bump {n w i j e} (h : Aff n e) : Aff n (bump n w i j e) := by
  refine aff_of_congr h (fun x => ?_) (fun x => (Dvd.intro _ rfl).trans bump_dvd)
  have e1 : n ∣ x + n - i ↔ n ∣ x - i := by
    rw [show x + n - i = x - i + n by ring]; exact dvd_add_self_right
  have e2 : n ∣ x + n - j ↔ n ∣ x - j := by
    rw [show x + n - j = x - j + n by ring]; exact dvd_add_self_right
  simp only [bump, e1, e2, h.per]; split_ifs <;> ring

theorem N_bump {n w i j e} (h : Aff n e) (hn : 0 < n) (hi : i ∈ Ico 0 n) (hj : j ∈ Ico 0 n) (hij : i ≠ j) :
    N n (bump n w i j e) = N n e + 2 * (|F n e i j - 2 * w| - |F n e i j|)
      + 2 * ∑ m ∈ ((Ico 0 n).erase i).erase j,
        ((|F n e i m - w| - |F n e i m|) + (|F n e j m + w| - |F n e j m|)) := by
  have h' := aff_bump (w := w) (i := i) (j := j) h
  simp only [mem_Ico] at hi hj
  unfold N
  rw [split_two (by simpa using hi) (by simpa using hj) hij _ (by simp [F_self]) (F_abs_symm h hn),
    split_two (by simpa using hi) (by simpa using hj) hij _ (by simp [F_self]) (F_abs_symm h' hn)]
  have bi : bump n w i j e i = e i - n * w := by simp [bump]
  have bj : bump n w i j e j = e j + n * w := by
    have : ¬ n ∣ j - i := not_dvd_window (c := 0) (by omega) (by omega) hij.symm
    simp [bump, this]
  have bm : ∀ m ∈ ((Ico 0 n).erase i).erase j, bump n w i j e m = e m := by
    intro m hm
    simp only [mem_erase, mem_Ico] at hm
    have a : ¬ n ∣ m - i := not_dvd_window (c := 0) (by omega) (by omega) (by omega)
    have b : ¬ n ∣ m - j := not_dvd_window (c := 0) (by omega) (by omega) (by omega)
    simp [bump, a, b]
  have e0 : F n (bump n w i j e) i j = F n e i j - 2 * w := by
    simp only [F, bi, bj]
    rw [show e i - n * w - (e j + n * w) = e i - e j + n * (-2 * w) by ring, fl_add_mul hn]; ring
  have e1 : ∑ m ∈ ((Ico 0 n).erase i).erase j, (|F n (bump n w i j e) i m| + |F n (bump n w i j e) j m|) =
      ∑ m ∈ ((Ico 0 n).erase i).erase j, (|F n e i m - w| + |F n e j m + w|) := by
    refine sum_congr rfl fun m hm => ?_
    simp only [F, bi, bj, bm m hm]
    rw [show e i - n * w - e m = e i - e m + n * (-w) by ring,
      show e j + n * w - e m = e j - e m + n * w by ring, fl_add_mul hn, fl_add_mul hn]
    congr 2 <;> ring
  have e2 : ∑ x ∈ ((Ico 0 n).erase i).erase j, ∑ y ∈ ((Ico 0 n).erase i).erase j, |F n (bump n w i j e) x y| =
      ∑ x ∈ ((Ico 0 n).erase i).erase j, ∑ y ∈ ((Ico 0 n).erase i).erase j, |F n e x y| :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp only [F, bm x hx, bm y hy]
  rw [e0, e1, e2]
  simp only [sum_add_distrib, sum_sub_distrib]; ring

/-- Overtaking is almost additive. -/
theorem F_triangle {n e} (hn : 0 < n) (i m j : ℤ) : F n e i j ≤ F n e i m + F n e m j + 1 := by
  have a := (fl_add_le hn (e i - e m) (e m - e j)).2
  have b := (fl_add_le hn (i - m) (m - j)).1
  rw [show e i - e m + (e m - e j) = e i - e j by ring] at a
  rw [show i - m + (m - j) = i - j by ring] at b
  simp only [F]; omega

/-- If `i` overtakes `j` at least `2 w` times, then turning `i` back and `j` on lowers `N`. -/
theorem N_bump_lt {n w i j e} (h : Aff n e) (hn : 0 < n) (hw : 0 < w) (hi : i ∈ Ico 0 n) (hj : j ∈ Ico 0 n)
    (hF : 2 * w ≤ F n e i j) : N n (bump n w i j e) < N n e := by
  have hij : i ≠ j := by rintro rfl; rw [F_self] at hF; omega
  rw [N_bump h hn hi hj hij, abs_of_nonneg (by omega : 0 ≤ F n e i j - 2 * w),
    abs_of_nonneg (by omega : 0 ≤ F n e i j)]
  have : ∑ m ∈ ((Ico 0 n).erase i).erase j,
      ((|F n e i m - w| - |F n e i m|) + (|F n e j m + w| - |F n e j m|)) ≤ 0 := by
    refine sum_nonpos fun m hm => ?_
    simp only [mem_erase, mem_Ico] at hm hi hj
    have hd : ¬ n ∣ m - j := not_dvd_window (c := 0) (by omega) (by omega) (by omega)
    rw [F_antisymm h hn hd]
    have t := F_triangle (e := e) hn i m j
    generalize F n e i m = u at *
    generalize F n e m j = v at *
    simp only [abs_eq_max_neg]; omega
  omega

theorem F_emod {n e} (h : Aff n e) (hn : 0 < n) (x y : ℤ) : F n e x y = F n e (x % n) (y % n) := by
  have a := F_add_left h hn (x % n) y (x / n)
  have b := F_add_right h hn (x % n) (y % n) (y / n)
  rw [Int.emod_add_mul_ediv] at a b
  rw [a, b]

/-- A best lift among those that differ by multiples of `n w`. -/
def Best (n w : ℤ) (e : ℤ → ℤ) : Prop :=
  Aff n e ∧ ∀ e', Aff n e' → (∀ x, n * w ∣ e' x - e x) → N n e ≤ N n e'

theorem exists_best {n w e} (h : Aff n e) :
    ∃ e', Best n w e' ∧ (∀ x, n * w ∣ e' x - e x) ∧ N n e' ≤ N n e := by
  have hex : ∃ k : ℕ, ∃ e', Aff n e' ∧ (∀ x, n * w ∣ e' x - e x) ∧ N n e' = k :=
    ⟨(N n e).toNat, e, h, by simp, (Int.toNat_of_nonneg N_nonneg).symm⟩
  classical
  obtain ⟨e', a, b, c⟩ := Nat.find_spec hex
  have hmin : ∀ e'', Aff n e'' → (∀ x, n * w ∣ e'' x - e x) → N n e' ≤ N n e'' := by
    intro e'' a' b'
    rw [c, ← Int.toNat_of_nonneg (N_nonneg (n := n) (e := e''))]
    exact_mod_cast Nat.find_min' hex ⟨e'', a', b', (Int.toNat_of_nonneg N_nonneg).symm⟩
  refine ⟨e', ⟨a, fun e'' a' b' => hmin e'' a' fun x => ?_⟩, b, hmin e h (by simp)⟩
  have := dvd_add (b' x) (b x)
  rwa [sub_add_sub_cancel] at this

theorem Best.F_lt {n w e} (h : Best n w e) (hn : 0 < n) (hw : 0 < w) (x y : ℤ) : F n e x y < 2 * w := by
  by_contra hF
  rw [F_emod h.1 hn] at hF
  have m : ∀ z, z % n ∈ Ico 0 n := fun z =>
    mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  have := N_bump_lt h.1 hn hw (m x) (m y) (by omega)
  have := h.2 (bump n w (x % n) (y % n) e) (aff_bump h.1) (fun _ => bump_dvd)
  omega

/-- In a best lift the targets in a window are less than `2 w n` apart. -/
theorem Best.span {n w e} (h : Best n w e) (hn : 0 < n) (hw : 0 < w) {c x y : ℤ} (hx : x < c + n) (hy : c ≤ y) :
    e x - e y ≤ 2 * w * n := by
  have a := h.F_lt hn hw x y
  have b : (x - y) / n ≤ 0 := by
    have : (x - y) / n < 1 := Int.ediv_lt_of_lt_mul hn (by omega)
    omega
  have c : (e x - e y) / n < 2 * w := by unfold F at a; omega
  exact (Int.lt_mul_of_ediv_lt hn c).le

end Big3Sort
