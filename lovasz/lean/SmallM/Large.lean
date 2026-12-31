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
def ct (m : ℕ) : ℕ := if m ≤ 6 then 35 else 12

/-- For `m = 5` and `6` a first round gives at least 50 points, then the density is at least `ps / 50`. -/
def ps (m : ℕ) : ℕ := (4 * m - 5) * 50 - 4 * (8 * (m - 1) - 1)

/-- the same as `gr` for `m = 5` and `6`, from the planar bound -/
def gs (m : ℕ) : ℕ → ℕ
  | 0 => 4
  | r + 1 => (ps m * gs m r + 1499) / 500

/-- the two growth bounds together -/
def gm (m j : ℕ) : ℕ := if m ≤ 6 then gs m j else gr m j

/-- a lower bound for the points of a large set -/
def n0 (m r : ℕ) : ℕ := if r < ct m then max (qq m) (gm m (r - 1)) else 3 * r * (r + 5)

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

/-- the first round -/
lemma fifty_le {m : ℕ} (hm : 5 ≤ m) (hm' : m ≤ 6) {k : ℕ → ℕ} {R : ℕ} (hR : 9 ≤ R) (h0 : k 0 = 1)
    (h : ∀ j < R, pp m * k j + 6 * qq m ≤ qq m * (6 * k (j + 1)) ∨ pp m * k j + 20 * qq m ≤ qq m * (10 * k (j + 1))) :
    50 ≤ k 9 := by
  have hpq : (pp m = 491 ∧ qq m = 41) ∨ (pp m = 338 ∧ qq m = 26) := by
    rcases (by omega : m = 5 ∨ m = 6) with rfl | rfl <;> decide
  have a1 : 3 ≤ k 1 := by
    have h5 := h 0 (by omega)
    rw [h0, zero_add] at h5
    rcases hpq with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7] at h5 <;> omega
  have nx : ∀ x y j, j < R → x ≤ k j → 3 ≤ x → 410 * y ≤ 491 * x + 1229 → y ≤ k (j + 1) := by
    intro x y j hj h2 h3 h4
    have h5 := h j hj
    rcases hpq with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rw [h6, h7] at h5 <;> omega
  have a2 := nx 3 6 1 (by omega) a1 (by norm_num) (by norm_num)
  have a3 := nx 6 10 2 (by omega) a2 (by norm_num) (by norm_num)
  have a4 := nx 10 14 3 (by omega) a3 (by norm_num) (by norm_num)
  have a5 := nx 14 19 4 (by omega) a4 (by norm_num) (by norm_num)
  have a6 := nx 19 25 5 (by omega) a5 (by norm_num) (by norm_num)
  have a7 := nx 25 32 6 (by omega) a6 (by norm_num) (by norm_num)
  have a8 := nx 32 41 7 (by omega) a7 (by norm_num) (by norm_num)
  have a9 := nx 41 52 8 (by omega) a8 (by norm_num) (by norm_num)
  exact le_trans (by norm_num) a9

lemma gs_le {m : ℕ} (hm : 5 ≤ m) (hm' : m ≤ 6) {k : ℕ → ℕ} {R : ℕ} (h0 : k 0 = 1)
    (h : ∀ j < R, ps m * k j + 6 * 50 ≤ 50 * (6 * k (j + 1)) ∨ ps m * k j + 20 * 50 ≤ 50 * (10 * k (j + 1))) :
    ∀ j < R, gs m j ≤ k (j + 1) := by
  have hpq : ps m = 626 ∨ ps m = 794 := by
    rcases (by omega : m = 5 ∨ m = 6) with rfl | rfl <;> decide
  have h3 : ∀ j, 4 ≤ gs m j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [gs]; rcases hpq with h1 | h1 <;> rw [h1] <;> omega
  intro j
  induction j with
  | zero =>
    intro hj
    have h1 := h 0 hj
    rw [h0] at h1
    change 4 ≤ _
    rw [zero_add] at h1 ⊢
    rcases hpq with h2 | h2 <;> rw [h2] at h1 <;> omega
  | succ j ih =>
    intro hj
    have h2 := ih (by omega)
    have h1 := h (j + 1) hj
    have h4 := h3 j
    rw [gs]
    rcases hpq with h2' | h2' <;> rw [h2'] at h1 ⊢ <;> omega

/-- The test for one `m` and one `r`. -/
def chk (m r : ℕ) : Bool :=
  4 * (2 * r + 1) * mm m r ≤ 3 * m * bb m r && 4 * (2 * r + 2) + 2 * n0 m r ≤ bb m r &&
    (List.range (2 * r * mm m r / (3 * m) + 1 - n0 m r)).all fun x =>
      (List.range (r - 1)).any fun y => let s := n0 m r + x; let ρ := y + 2
        decide (mm m r * sd m ρ < 2 * m * (s * (bb m ρ - s)))

lemma chk_all : ∀ m < 21, 7 ≤ m → (∀ r < 12, 2 ≤ r → chk m r = true) ∧ 3 * 12 * 17 ≤ gr m 11 ∧ 149 * (12 * qq m) ≤ 100 * pp m := by
  decide +kernel

lemma chk_five : (∀ r < 35, 14 ≤ r → chk 5 r = true) ∧ 3 * 35 * 40 ≤ gs 5 34 ∧ 119 * 500 ≤ 100 * ps 5 := by
  decide +kernel

lemma chk_six : (∀ r < 35, 9 ≤ r → chk 6 r = true) ∧ 3 * 35 * 40 ≤ gs 6 34 ∧ 119 * 500 ≤ 100 * ps 6 := by
  decide +kernel

/-- **All that is needed.** For `m = 6` the length has to be at least 19, for `m = 5` at least 29. -/
theorem num {m r : ℕ} (hm : 5 ≤ m) (hm' : m ≤ 20) (hr : 2 ≤ r) (h6 : m ≤ 6 → 9 ≤ r) (h5 : m ≤ 5 → 14 ≤ r) :
    4 * (2 * r + 1) * mm m r ≤ 3 * m * bb m r ∧ 4 * (2 * r + 2) + 2 * n0 m r ≤ bb m r ∧ n0 m r ≤ max (qq m) (gm m (r - 1)) ∧
      ∀ s, n0 m r ≤ s → 3 * m * s ≤ 2 * r * mm m r → ∃ ρ, 2 ≤ ρ ∧ ρ ≤ r ∧ mm m r * sd m ρ < 2 * m * (s * (bb m ρ - s)) := by
  have h12 : 12 ≤ ct m := by unfold ct; split_ifs <;> omega
  have h1 : r < ct m → chk m r = true := fun h => by
    rcases (by omega : m = 5 ∨ m = 6 ∨ 6 < m) with rfl | rfl | h7
    · exact chk_five.1 r h (h5 le_rfl)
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
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
      unfold mm
      rw [show 2 * (k + 5) - 2 = 2 * (k + 4) by omega, show k + 5 - 1 = k + 4 by omega]
      have : 2 * (8 * (k + 4) - 1) + 2 = 16 * (k + 4) := by omega
      calc _ = 2 * (8 * (k + 4) - 1) + 2 + (2 * r + 2) * (2 * (k + 4)) := by ring
        _ = _ := by rw [this]; ring
    have hM' : mm m r ≤ 4 * m * (r + 5) := by
      have : 4 * (m - 1) * (r + 5) ≤ 4 * m * (r + 5) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hb : ∀ r, 12 ≤ r → 12 * r * (r + 6) ≤ bb m r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        have e : bb m 12 = (m - 2) ^ 10 * bb m 2 := by simp only [bb]; ring
        have h4 : 3 ^ 10 ≤ (m - 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
        have h5 : 1 ≤ bb m 2 := by unfold bb; omega
        have := Nat.mul_le_mul h4 h5
        rw [e]; norm_num at this ⊢; omega
      | succ r hr ih =>
        obtain ⟨j, rfl⟩ : ∃ j, r = j + 12 := ⟨r - 12, by omega⟩
        have h4 : bb m (j + 12 + 1) = (m - 2) * bb m (j + 12) := rfl
        have h5 : 3 * bb m (j + 12) ≤ (m - 2) * bb m (j + 12) := Nat.mul_le_mul_right _ (by omega)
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
    -- the same for `m = 5` and `6`
    have st' : ∀ x y j, 119 * 500 ≤ 100 * ps m → x ≤ gs m j → 100 * y ≤ 119 * x → y ≤ gs m (j + 1) := by
      intro x y j h3 hx hy
      rw [gs]
      refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
      have h4 := Nat.mul_le_mul_right (gs m j) h3
      have h6 := Nat.mul_le_mul_right 500 (hy.trans (Nat.mul_le_mul_left 119 hx))
      have h7 : 100 * (y * 500) ≤ 100 * (ps m * gs m j) := by
        calc _ = 100 * y * 500 := by ring
          _ ≤ 119 * gs m j * 500 := h6
          _ = 119 * 500 * gs m j := by ring
          _ ≤ 100 * ps m * gs m j := h4
          _ = _ := by ring
      have h8 := Nat.le_of_mul_le_mul_left h7 (by norm_num : 0 < 100)
      exact h8.trans (Nat.le_add_right _ _)
    have hs : m ≤ 6 → 3 * 35 * 40 ≤ gs m 34 → 119 * 500 ≤ 100 * ps m → 3 * r * (r + 5) ≤ gm m (r - 1) := by
      intro h7 h2 h3
      rw [ct, if_pos h7] at h
      rw [gm, if_pos h7]
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 35 := ⟨r - 35, by omega⟩
      clear h h1 hM hM' hr h6 h5
      rw [show j + 35 - 1 = j + 34 by omega]
      induction j with
      | zero => exact h2
      | succ j ih => exact st' _ _ _ h3 ih (by nlinarith)
    have hg : 3 * r * (r + 5) ≤ gm m (r - 1) := by
      rcases (by omega : m = 5 ∨ m = 6 ∨ 6 < m) with rfl | rfl | h7
      · exact hs (by norm_num) chk_five.2.1 chk_five.2.2
      · exact hs le_rfl chk_six.2.1 chk_six.2.2
      · obtain ⟨-, h2, h3⟩ := chk_all m (by omega) h7
        rw [gm, if_neg (by omega)]
        obtain ⟨j, rfl⟩ : ∃ j, r = j + 12 := ⟨r - 12, by omega⟩
        clear h h1 hM hM' hr h6 h5 hs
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
