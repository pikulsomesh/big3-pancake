import MixedTop.Vals

/-! **Few short values.** If there is no value between `0` and `x`, then at most `(v / m) (f(m) + 1)` pure
values lie between `0` and `x`, and at most so many mixed chains have a third turn below `x`. -/

namespace MixedTop

open Finset Dense DenseSharp SmallTurns HardCase MixedLow
open OddOrders (mem_coset)
open scoped Classical

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

lemma dih_of [Finite G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) : Dih b (c * b) D χ := by
  have hb : b ∈ D := by rw [H.D_eq]; exact Subgroup.subset_closure (by simp)
  have hc : c ∈ D := by rw [H.D_eq]; exact Subgroup.subset_closure (by simp)
  have xr : χ (c * b) = 1 := by rw [map_mul, xb, xc]; rfl
  refine ⟨hb, D.mul_mem hc hb, xb, xr, fun x hx h => ?_⟩
  obtain ⟨j, -, h1 | h1⟩ := mem_coset H (u := 1) (x := x)
    (QuotientGroup.eq.2 (by rw [mul_one]; exact D.inv_mem hx))
  · exact ⟨j, by rw [h1, one_mul, zpow_natCast]⟩
  · rw [h1, map_mul, map_mul, map_pow, xr, xc, map_one, one_pow] at h
    exact absurd h (by decide)

lemma comm_of_step {a b r s u w : G} {m : ℕ} [NeZero m] (H : Sys a b r s u w) {e : ℕ}
    (C : Commute (r ^ (e : ℤ)) (s ^ (e : ℤ))) {t n : ℤ} (h : r ^ t = r ^ ((e : ℤ) * n)) :
    Commute (r ^ t) (s ^ t) := by
  have hs : s ^ t = s ^ ((e : ℤ) * n) := by
    have h2 := congrArg (fun z => (a * z * a)⁻¹) h
    simpa only [H.ar, zpow_neg, inv_inv] using h2
  rw [hs, h, zpow_mul, zpow_mul]
  exact (C.zpow_left n).zpow_right n

theorem few [Fintype G] (H : Pts a b c D) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hD : Nat.card D = 2 * orderOf (c * b))
    (hodd : Odd (orderOf (c * b))) (h1 : orderOf (c * b) ≠ 1) {x : ℕ}
    (hv : ∀ y, 0 < y → y < x → ¬ Val a b c y) (δ : Bool) :
    ((US a b c x).card * orderOf (c * b) : ℝ) ≤
        Fintype.card (G ⧸ D) * (fs (orderOf (c * b)) + 1) ∧
      ((VS a b c δ x).card * orderOf (c * b) : ℝ) ≤
        Fintype.card (G ⧸ D) * (fs (orderOf (c * b)) + 1) := by
  have S := sys_of H.a2 H.b2 H.c2 h3 hF
  have K := dih_of H xb xc
  obtain ⟨m, em⟩ : ∃ m, orderOf (c * b) = m := ⟨_, rfl⟩
  rw [em] at hD hodd h1 ⊢
  have m0 : 0 < m := hodd.pos
  have : NeZero m := ⟨m0.ne'⟩
  have cG : Fintype.card G = Fintype.card (G ⧸ D) * Nat.card D := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup D
  obtain ⟨e, k, hek, e0, C, he⟩ := exists_step S em
  constructor
  · refine card_mul_le S em hodd K hD cG hek C he (US a b c x)
      (fun p => (c * b) ^ (p : ℤ) * (b * a)) (fun p hp => ?_) fun p hp p' hp' n h => ?_
    · exact (pure_fix S K ((S.pure_iff _).1 (pure_of_ttt H (mem_filter.1 hp).2))).1
    have P := (S.pure_iff _).1 (pure_of_ttt H (mem_filter.1 hp).2)
    have P' := (S.pure_iff _).1 (pure_of_ttt H (mem_filter.1 hp').2)
    have l1 := mem_range.1 (mem_filter.1 hp).1
    have l1' := mem_range.1 (mem_filter.1 hp').1
    have h2 := pure_inj S K P h
    have hpp : p = p' := by
      by_contra hne
      obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (p : ℤ) - p' := ⟨_, rfl⟩
      rw [← ht] at h2
      have Ct : Commute ((c * b) ^ t) (((b * a)⁻¹ * (c * b) * (b * a)) ^ t) :=
        comm_of_step (m := m) S C (n := 2 * -n) (by rw [h2]; congr 1; ring)
      have g0 : 0 < Int.gcd t m := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast m0.ne')
      obtain ⟨k, q, q0, qg, hk⟩ := neg_rep (p' : ℤ) g0
      obtain ⟨j, hj⟩ := bez (r := c * b) (m := m) em (e := t) (t := Int.gcd t m * k) (dvd_mul_right _ _)
      have h4 := S.coset Ct P' (by rw [ht, add_sub_cancel]; exact P) j
      have h5 : Int.gcd t m ≤ t.natAbs := Nat.le_of_dvd (by omega) (Int.gcd_dvd_natAbs_left _ _)
      refine hv q q0 (by omega) (Or.inr (Or.inr ((S.pure_iff _).2 ?_)))
      rw [← hk]
      refine (S.pr_congr ?_).2 h4
      rw [zpow_add, zpow_add, hj]
    refine ⟨hpp, half em hodd ?_⟩
    rw [hpp, sub_self, zpow_zero] at h2
    have h3 := congrArg (·⁻¹) h2
    rw [inv_one, ← zpow_neg] at h3
    rw [show 2 * ((e : ℤ) * n) = -(2 * -((e : ℤ) * n)) by ring]
    exact h3.symm
  · obtain ⟨τ, lo, inj, hτ⟩ : ∃ (τ : ℕ → ℕ) (lo : ℤ), (∀ p ∈ VS a b c δ x, ∀ q ∈ VS a b c δ x,
        τ p = τ q → p = q) ∧ ∀ p ∈ VS a b c δ x, τ p < m ∧ ∃ y : ℤ, lo ≤ y ∧ y < lo + x ∧
          MixedWith a b c (τ p) y := by
      cases δ
      · refine ⟨fun p => m - p, m - x, fun p hp q hq h => ?_, fun p hp => ?_⟩
        · obtain ⟨_, -, h1⟩ := (mem_filter.1 hp).2
          obtain ⟨_, -, h2⟩ := (mem_filter.1 hq).2
          have := h1.p1
          have := h2.p1
          simp only at h; omega
        · obtain ⟨y, hy, h1⟩ := (mem_filter.1 hp).2
          have := h1.p0
          have := h1.s0
          have := h1.s1
          have h2 := mixedWith_of_tc H (by simpa using (h1.rev H).rot)
          rw [em] at h2
          exact ⟨by show m - p < m; omega, _, by omega, by omega, h2⟩
      · refine ⟨id, 0, fun p _ q _ h => h, fun p hp => ?_⟩
        obtain ⟨h0, y, hy, h1⟩ := mem_filter.1 hp
        exact ⟨by rw [← em]; exact mem_range.1 h0, y, by omega, by omega, mixedWith_of_tc H h1⟩
    refine card_mul_le S em hodd K hD cG hek C he (VS a b c δ x)
      (fun p => ((b * a)⁻¹ * (c * b) * (b * a)) ^ (τ p : ℤ)) (fun p hp => ?_) fun p hp p' hp' n h => ?_
    · obtain ⟨-, y, -, -, h2⟩ := hτ p hp
      exact mixed_fix S K ((S.mixed_iff _ _).1 h2)
    obtain ⟨l1, y, y1, y2, M⟩ := hτ p hp
    obtain ⟨l1', y', y1', y2', M'⟩ := hτ p' hp'
    have M := (S.mixed_iff _ _).1 M
    have M' := (S.mixed_iff _ _).1 M'
    have h2 := mixed_inj S K xa M' h
    have hpp : p = p' := by
      by_contra hne
      have hne' : τ p ≠ τ p' := fun h => hne (inj p hp p' hp' h)
      obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (τ p : ℤ) - τ p' := ⟨_, rfl⟩
      rw [← ht] at h2
      have Ct : Commute ((c * b) ^ t) (((b * a)⁻¹ * (c * b) * (b * a)) ^ t) :=
        comm_of_step (m := m) S C (n := 2 * n) (by rw [h2]; congr 1; ring)
      have g0 : 0 < Int.gcd t m := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast m0.ne')
      have M2 : (c * b) ^ ((τ p' : ℤ) + t) * ((b * a)⁻¹ * (c * b) * (b * a)) ^ ((τ p' : ℤ) + t) *
          ((c * b) ^ y * (b * a)) = 1 := by rw [ht, add_sub_cancel]; exact M
      -- the least element of the coset
      have g2 : 2 * x ≤ Int.gcd t m := by
        obtain ⟨k, z, hz, hk⟩ := mid_rep (τ p' : ℤ) g0
        obtain ⟨j, hj⟩ := bez (r := c * b) (m := m) em (e := t) (t := Int.gcd t m * k)
          (dvd_mul_right _ _)
        have h4 := mixed_coset S Ct M' M2 j
        have h5 := (S.mx_congr (i := z) (j := (τ p' : ℤ) + t * j)
          (by rw [← hk, zpow_add, zpow_add, hj]) _).2 h4
        have z0 : z ≠ 0 := by
          rintro rfl
          exact not_mixed_zero S (by omega) _ h5
        have h6 : Mixed a b c z := ⟨_, (S.mixed_iff _ _).2 h5⟩
        by_contra hlt
        rw [Int.abs_eq_natAbs] at hz
        refine hv z.natAbs (Int.natAbs_pos.2 z0) (by omega) ?_
        rcases Int.natAbs_eq z with h | h
        · left; rwa [← h]
        · right; left; rwa [← h]
      -- so the third turns are equal
      have h7 := S.m1 M' M2
      have h8 : (Int.gcd t m : ℤ) ∣ y' - y := by
        refine gcd_dvd_of em ?_
        have h9 := congrArg (· ^ ((m / Int.gcd t m : ℕ) : ℤ)) h7
        simp only [conj_zpow, Ct.mul_zpow, ← zpow_mul] at h9
        rw [one_of_gcd em, S.s_one.2 (one_of_gcd em t), one_mul, eq_comm, mul_inv_eq_one] at h9
        simpa using h9
      have h9 : y' - y = 0 := by
        by_contra hy
        have := Int.le_of_dvd (Int.natCast_pos.2 (Int.natAbs_pos.2 hy)) (Int.dvd_natAbs.2 h8)
        omega
      have h10 := S.inj_y M' M2 (by rw [h9, zpow_zero])
      rw [zpow_one_iff em] at h10
      have := Int.le_of_dvd (Int.natCast_pos.2 (Int.natAbs_pos.2 (show t ≠ 0 by omega)))
        (Int.dvd_natAbs.2 h10)
      omega
    refine ⟨hpp, half em hodd ?_⟩
    rw [hpp, sub_self, zpow_zero] at h2
    exact h2.symm

/-- **The numbers, if there are at most `12 m` points.** -/
theorem few_short [Fintype G] (H : Pts a b c D) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hD : Nat.card D = 2 * orderOf (c * b))
    (hodd : Odd (orderOf (c * b))) (h1 : 4210850 ≤ orderOf (c * b))
    (hV : Fintype.card (G ⧸ D) ≤ 12 * orderOf (c * b)) {x : ℕ}
    (hv : ∀ y, 0 < y → y < x → ¬ Val a b c y) (δ : Bool) :
    1974 * (US a b c x).card + 668 * (VS a b c δ x).card + 1000000 ≤ orderOf (c * b) := by
  obtain ⟨k1, k2⟩ := few H h3 hF xa xb xc hD hodd (by omega) hv δ
  obtain ⟨m, em⟩ : ∃ m, orderOf (c * b) = m := ⟨_, rfl⟩
  rw [em] at k1 k2 hodd h1 hV ⊢
  have mR : (4210850 : ℝ) ≤ m := by exact_mod_cast h1
  have m0 : (0 : ℝ) < m := by linarith
  have f0 := fs_nonneg m
  have hV' : (Fintype.card (G ⧸ D) : ℝ) ≤ 12 * m := by exact_mod_cast hV
  have up : ∀ q : ℕ, (q * m : ℝ) ≤ Fintype.card (G ⧸ D) * (fs m + 1) → (q : ℝ) ≤ 12 * (fs m + 1) := by
    intro q h
    refine le_of_mul_le_mul_right (a := (m : ℝ)) (h.trans ?_) m0
    calc _ ≤ 12 * m * (fs m + 1) := by gcongr
      _ = _ := by ring
  have u1 := up _ k1
  have u2 := up _ k2
  have hf : fs m ≤ m / 43000 := by
    by_contra hcon
    push Not at hcon
    have h5 : ((m : ℝ) / 43000) ^ 5 ≤ 1902 * m :=
      (pow_le_pow_left₀ (by positivity) hcon.le 5).trans (fs_bound hodd)
    have h6 : (4210850 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) mR 4
    have h7 : (m : ℝ) * (m ^ 4 / 43000 ^ 5) ≤ m * 1902 := by
      calc _ = ((m : ℝ) / 43000) ^ 5 := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h8 := le_of_mul_le_mul_left h7 m0
    rw [div_le_iff₀ (by positivity)] at h8
    have h9 : (1902 * 43000 ^ 5 : ℝ) < 4210850 ^ 4 := by norm_num
    linarith
  have : (1974 * (US a b c x).card + 668 * (VS a b c δ x).card + 1000000 : ℝ) ≤ m := by linarith
  exact_mod_cast this

end MixedTop
