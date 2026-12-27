import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import SmallM.Numbers

/-! **Large sets, the numbers** (`SMALL_M.md`, section 7). `m = |bc|`, and `r` is the number of steps for which the group
looks like the tiling. For
small `r` the kernel checks everything; for larger `r` a power is compared with a square. -/

namespace SmallM

/-- a lower bound for the points at distance at most `r` -/
def bb (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2 * m + 1
  | 2 => 4 * m * m - 2 * m + 1
  | r + 3 => (m - 2) * bb m (r + 2)

/-- a bound for the sum of the distances in a ball with exactly `bb m r` points -/
def sd (m r : ℕ) : ℕ := if r = 2 then 2 * bb m 2 - (2 * m + 2) else r * bb m r

/-- a bound for the leaving edges -/
def mm (m r : ℕ) : ℕ := 2 * (8 * (m - 1) - 1) + (2 * r + 2) * (2 * m - 2)

/-- the density in a large set is at least `pp / qq` -/
def qq (m : ℕ) : ℕ := Nm m + 1
def pp (m : ℕ) : ℕ := (4 * m - 5) * qq m - 4 * (8 * (m - 1) - 1)

/-- a lower bound for the points of a dense set in reach of one of its points -/
def gr (m : ℕ) : ℕ → ℕ
  | 0 => (pp m + 6 * qq m + 6 * qq m - 1) / (6 * qq m)
  | r + 1 => (pp m * gr m r + qq m * (6 + 6 * gr m 0) + 12 * qq m - 1) / (12 * qq m)

/-- for shorter lengths the kernel checks everything -/
def ct (m : ℕ) : ℕ := if m ≤ 6 then 30 else 12

/-- a lower bound for the points of a large set -/
def n0 (m r : ℕ) : ℕ := if r < ct m then max (qq m) (gr m (r - 1)) else 3 * r * (r + 5)

lemma gr_le {m : ℕ} {k : ℕ → ℕ} {R : ℕ} (hR : 1 ≤ R) (h0 : k 0 = 1)
    (h : ∀ j < R, pp m * k j + qq m * (12 + 6 * (k 1 - 1)) ≤ qq m * (12 * k (j + 1))) : ∀ j < R, gr m j ≤ k (j + 1) := by
  have q0 : 0 < qq m := Nat.succ_pos _
  have h1 := h 0 hR
  rw [h0, zero_add, mul_one] at h1
  have k1 : 1 ≤ k 1 := by
    by_contra hk
    rw [show k 1 = 0 by omega] at h1; omega
  obtain ⟨t, ht⟩ : ∃ t, k 1 = t + 1 := ⟨k 1 - 1, by omega⟩
  have g0 : gr m 0 ≤ k 1 := by
    unfold gr
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    rw [ht] at h1 ⊢
    rw [Nat.add_sub_cancel] at h1
    have : (t + 1).succ * (6 * qq m) = 6 * (qq m * t) + 12 * qq m := by rw [Nat.succ_eq_add_one]; ring
    have e1 : qq m * (12 + 6 * t) = 12 * qq m + 6 * (qq m * t) := by ring
    have e2 : qq m * (12 * (t + 1)) = 12 * qq m + 12 * (qq m * t) := by ring
    omega
  intro j
  induction j with
  | zero => intro _; exact g0
  | succ j ih =>
    intro hj
    have h2 := ih (by omega)
    have h3 := h (j + 1) hj
    unfold gr
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    have h4 := Nat.mul_le_mul_left (pp m) h2
    have h5 : qq m * (6 + 6 * gr m 0) ≤ qq m * (12 + 6 * (k 1 - 1)) := Nat.mul_le_mul_left _ (by omega)
    have e1 : (k (j + 1 + 1)).succ * (12 * qq m) = qq m * (12 * k (j + 1 + 1)) + 12 * qq m := by
      rw [Nat.succ_eq_add_one]; ring
    omega

/-- The test for one `m` and one `r`. -/
def chk (m r : ℕ) : Bool :=
  4 * (2 * r + 1) * mm m r ≤ 3 * m * bb m r && 4 * (2 * r + 2) + 2 * n0 m r ≤ bb m r &&
    (List.range (2 * r * mm m r / (3 * m) + 1 - n0 m r)).all fun x =>
      (List.range (r - 1)).any fun y => let s := n0 m r + x; let ρ := y + 2
        decide (mm m r * sd m ρ < 2 * m * (s * (bb m ρ - s)))

lemma chk_all : ∀ m < 21, 7 ≤ m → (∀ r < 12, 2 ≤ r → chk m r = true) ∧ 3 * 12 * 17 ≤ gr m 11 ∧ 149 * (12 * qq m) ≤ 100 * pp m := by
  decide +kernel

lemma chk_six : (∀ r < 30, 11 ≤ r → chk 6 r = true) ∧ 3 * 30 * 35 ≤ gr 6 29 ∧ 120 * (12 * qq 6) ≤ 100 * pp 6 := by
  decide +kernel

/-- **All that is needed.** For `m = 6` the length has to be at least 23. -/
theorem num {m r : ℕ} (hm : 6 ≤ m) (hm' : m ≤ 20) (hr : 2 ≤ r) (h6 : m ≤ 6 → 11 ≤ r) :
    4 * (2 * r + 1) * mm m r ≤ 3 * m * bb m r ∧ 4 * (2 * r + 2) + 2 * n0 m r ≤ bb m r ∧ n0 m r ≤ max (qq m) (gr m (r - 1)) ∧
      ∀ s, n0 m r ≤ s → 3 * m * s ≤ 2 * r * mm m r → ∃ ρ, 2 ≤ ρ ∧ ρ ≤ r ∧ mm m r * sd m ρ < 2 * m * (s * (bb m ρ - s)) := by
  have h12 : 12 ≤ ct m := by unfold ct; split_ifs <;> omega
  have h1 : r < ct m → chk m r = true := fun h => by
    rcases hm.eq_or_lt with rfl | h7
    · exact chk_six.1 r h (h6 le_rfl)
    · rw [ct, if_neg (by omega)] at h; exact (chk_all m (by omega) h7).1 r h hr
  by_cases h : r < ct m
  · have h4 := h1 h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at h4
    obtain ⟨⟨h5, h6⟩, h7⟩ := h4
    refine ⟨h5, h6, by rw [n0, if_pos h], fun s hs hs' => ?_⟩
    have h8 : s ≤ 2 * r * mm m r / (3 * m) := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hs')
    obtain ⟨y, hy, h9⟩ := h7 (s - n0 m r) (by omega)
    rw [Nat.add_sub_cancel' hs] at h9
    exact ⟨y + 2, by omega, by omega, h9⟩
  · have hM : mm m r + 2 = 4 * (m - 1) * (r + 5) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      unfold mm
      rw [show 2 * (k + 6) - 2 = 2 * (k + 5) by omega, show k + 6 - 1 = k + 5 by omega]
      have : 2 * (8 * (k + 5) - 1) + 2 = 16 * (k + 5) := by omega
      calc _ = 2 * (8 * (k + 5) - 1) + 2 + (2 * r + 2) * (2 * (k + 5)) := by ring
        _ = _ := by rw [this]; ring
    have hM' : mm m r ≤ 4 * m * (r + 5) := by
      have : 4 * (m - 1) * (r + 5) ≤ 4 * m * (r + 5) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hb : ∀ r, 12 ≤ r → 12 * r * (r + 6) ≤ bb m r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        have e : bb m 12 = (m - 2) ^ 10 * bb m 2 := by simp only [bb]; ring
        have h4 : 4 ^ 10 ≤ (m - 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
        have h5 : 1 ≤ bb m 2 := by unfold bb; omega
        have := Nat.mul_le_mul h4 h5
        rw [e]; norm_num at this ⊢; omega
      | succ r hr ih =>
        obtain ⟨j, rfl⟩ : ∃ j, r = j + 12 := ⟨r - 12, by omega⟩
        have h4 : bb m (j + 12 + 1) = (m - 2) * bb m (j + 12) := rfl
        have h5 : 4 * bb m (j + 12) ≤ (m - 2) * bb m (j + 12) := Nat.mul_le_mul_right _ (by omega)
        rw [h4]; nlinarith
    -- one step of the growth
    have st : ∀ x y f j, f * (12 * qq m) ≤ 100 * pp m → x ≤ gr m j → 100 * y ≤ f * x → y ≤ gr m (j + 1) := by
      intro x y f j h3 hx hy
      have q0 : 0 < qq m := Nat.succ_pos _
      rw [gr]
      refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
      have h4 := Nat.mul_le_mul_right (gr m j) h3
      have h6 := Nat.mul_le_mul_right (12 * qq m) (hy.trans (Nat.mul_le_mul_left f hx))
      have h7 : 100 * (y * (12 * qq m)) ≤ 100 * (pp m * gr m j) := by
        calc _ = 100 * y * (12 * qq m) := by ring
          _ ≤ f * gr m j * (12 * qq m) := h6
          _ = f * (12 * qq m) * gr m j := by ring
          _ ≤ 100 * pp m * gr m j := h4
          _ = _ := by ring
      have h8 := Nat.le_of_mul_le_mul_left h7 (by norm_num : 0 < 100)
      refine h8.trans (Nat.le_sub_of_add_le ?_)
      clear h1 hb h4 h6 h7 h8 hM hM' hx hy h3
      generalize pp m * gr m j = x
      generalize qq m * (6 + 6 * gr m 0) = z
      omega
    have hg : 3 * r * (r + 5) ≤ gr m (r - 1) := by
      rcases hm.eq_or_lt with rfl | h7
      · obtain ⟨-, h2, h3⟩ := chk_six
        obtain ⟨j, rfl⟩ : ∃ j, r = j + 30 := ⟨r - 30, by have : ct 6 = 30 := rfl; omega⟩
        clear h h1 hM hM' hr h6
        rw [show j + 30 - 1 = j + 29 by omega]
        induction j with
        | zero => exact h2
        | succ j ih => exact st _ _ 120 _ h3 ih (by nlinarith)
      · obtain ⟨-, h2, h3⟩ := chk_all m (by omega) h7
        obtain ⟨j, rfl⟩ : ∃ j, r = j + 12 := ⟨r - 12, by omega⟩
        clear h h1 hM hM' hr h6
        rw [show j + 12 - 1 = j + 11 by omega]
        induction j with
        | zero => exact h2
        | succ j ih => exact st _ _ 149 _ h3 ih (by nlinarith)
    have hb := hb r (by omega)
    have hn : n0 m r = 3 * r * (r + 5) := by rw [n0, if_neg h]
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 12 := ⟨r - 12, by omega⟩
    refine ⟨?_, ?_, ?_, fun s hs hs' => ?_⟩
    · calc _ ≤ 4 * (2 * (j + 12) + 1) * (4 * m * (j + 12 + 5)) := Nat.mul_le_mul_left _ hM'
        _ ≤ 3 * m * (12 * (j + 12) * (j + 12 + 6)) := by nlinarith [Nat.zero_le (m * j), Nat.zero_le (m * j * j)]
        _ ≤ _ := Nat.mul_le_mul_left _ hb
    · rw [hn]; nlinarith
    · rw [hn]; exact le_max_of_le_right hg
    · exfalso
      rw [hn] at hs
      have h4 := Nat.mul_le_mul_left (3 * m) hs
      have h5 := Nat.mul_le_mul_left (2 * (j + 12)) hM'
      have h6 : 0 < m * ((j + 12) * (j + 12 + 5)) := by positivity
      nlinarith

end SmallM
