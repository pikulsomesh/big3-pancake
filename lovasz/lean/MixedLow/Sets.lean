import MixedLow.Table

/-! Mixed values whose third turns lie in a short interval, and pure values in a short interval:
bounds for their numbers, if no coset of a large subgroup consists of mixed or pure values. -/

namespace MixedLow

open Finset Dense DenseSharp
open scoped Classical

/-- An odd number `W` with `W B ≤ m` such that a divisor `g` of `m` with `g W < m` is below `B`. -/
lemma exists_width {m B : ℕ} (hodd : Odd m) (hB : 0 < B) (hBm : B ≤ m) :
    ∃ W, 0 < W ∧ W * B ≤ m ∧ ∀ g, g ∣ m → g * W < m → g < B := by
  have q1 : 0 < m / B := Nat.div_pos hBm hB
  have h1 : m / B * B ≤ m := Nat.div_mul_le_self m B
  have h2 : m < (m / B + 1) * B := by
    have := Nat.lt_div_mul_add (a := m) hB
    rw [add_mul, one_mul]; exact this
  obtain ⟨W, w0, wq, wo, qw⟩ : ∃ W, 0 < W ∧ W ≤ m / B ∧ Odd W ∧ m / B ≤ W + 1 := by
    rcases Nat.even_or_odd (m / B) with h | h
    · obtain ⟨k, hk⟩ := h
      exact ⟨m / B - 1, by omega, by omega, ⟨k - 1, by omega⟩, by omega⟩
    · exact ⟨m / B, q1, le_rfl, h, by omega⟩
  refine ⟨W, w0, (Nat.mul_le_mul_right B wq).trans h1, fun g hg hgW => ?_⟩
  obtain ⟨e, he⟩ := hg
  have eo : Odd e := (Nat.odd_mul.1 (he ▸ hodd)).2
  have h3 : W < e := by rw [he] at hgW; exact lt_of_mul_lt_mul_left hgW (Nat.zero_le g)
  have h4 : m / B + 1 ≤ e := by
    obtain ⟨u, hu⟩ := wo
    obtain ⟨v, hv⟩ := eo
    omega
  by_contra h5
  push Not at h5
  have h6 : (m / B + 1) * B ≤ e * g := Nat.mul_le_mul h4 h5
  rw [mul_comm e, ← he] at h6
  omega

/-- The sum of `gcd(k, m)` for `0 < k < B`. -/
lemma gcd_sum (m B : ℕ) (m0 : 0 < m) :
    ((∑ k ∈ Ico 1 B, Nat.gcd k m : ℕ) : ℝ) ≤ B * fs m := by
  have e1 : fs m = ∑ g ∈ m.divisors, (Nat.totient g : ℝ) / g := by
    unfold fs divSum fF
    exact Nat.sum_div_divisors m fun g => (Nat.totient g : ℝ) / (g : ℝ)
  have e2 : ∑ k ∈ Ico 1 B, Nat.gcd k m =
      ∑ g ∈ m.divisors, ∑ _k ∈ (Ico 1 B).filter (fun k => g ∣ k), Nat.totient g := by
    rw [Finset.sum_congr rfl fun k (_ : k ∈ Ico 1 B) => (Nat.sum_totient (Nat.gcd k m)).symm]
    refine Finset.sum_comm' fun k g => ?_
    simp only [Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨⟨h1, h2.trans (Nat.gcd_dvd_left _ _)⟩, h2.trans (Nat.gcd_dvd_right _ _), m0.ne'⟩
    · rintro ⟨⟨h1, h2⟩, h3, -⟩
      exact ⟨h1, Nat.dvd_gcd h2 h3, (Nat.gcd_pos_of_pos_right _ m0).ne'⟩
  rw [e1, e2, mul_sum]
  push_cast
  refine Finset.sum_le_sum fun g hg => ?_
  have g0 : 0 < g := Nat.pos_of_mem_divisors hg
  rw [sum_const, nsmul_eq_mul]
  have h1 : ((Ico 1 B).filter fun k => g ∣ k).card ≤ B / g := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_le_card fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    obtain ⟨h3, h4⟩ := mem_Ico.1 h1
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨h3, h4.le⟩, h2⟩
  have h2 : (((Ico 1 B).filter fun k => g ∣ k).card : ℝ) ≤ (B : ℝ) / g :=
    (by exact_mod_cast h1 : (((Ico 1 B).filter fun k => g ∣ k).card : ℝ) ≤ ((B / g : ℕ) : ℝ)).trans
      Nat.cast_div_le
  calc (((Ico 1 B).filter fun k => g ∣ k).card : ℝ) * (Nat.totient g : ℝ)
      ≤ (B : ℝ) / g * Nat.totient g := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- The sum over a set of integers `k ≠ 0` with `|k| < B`. -/
lemma gcd_sum_int (m B : ℕ) (K : Finset ℤ) (h0 : ∀ k ∈ K, k ≠ 0) (hB : ∀ k ∈ K, |k| < B) :
    ∑ k ∈ K, Int.gcd k m ≤ 2 * ∑ k ∈ Ico 1 B, Nat.gcd k m := by
  have h1 : K ⊆ (Ico 1 B).image (fun k : ℕ => (k : ℤ)) ∪ (Ico 1 B).image fun k : ℕ => -(k : ℤ) := by
    intro k hk
    have h2 := h0 k hk
    have h3 := hB k hk
    rw [abs_lt] at h3
    rcases lt_or_gt_of_ne h2 with h | h
    · exact mem_union_right _ (mem_image.2 ⟨k.natAbs, mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩)
    · exact mem_union_left _ (mem_image.2 ⟨k.natAbs, mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩)
  refine (sum_le_sum_of_subset h1).trans ?_
  refine (Nat.le_add_right _ _).trans ((sum_union_inter).le.trans ?_)
  rw [sum_image (fun x _ y _ h => by simpa using h), sum_image (fun x _ y _ h => by simpa using h),
    two_mul]
  refine Nat.add_le_add (sum_le_sum fun k _ => ?_) (sum_le_sum fun k _ => ?_)
  · rw [Int.gcd_natCast_natCast]
  · rw [Int.neg_gcd, Int.gcd_natCast_natCast]

variable {m : ℕ} [NeZero m] {G : Type*} [Group G] {a b r s u w : G}

/-- **Mixed values with third turns in a short interval.** `A` is a set of mixed values with third
turns `Y x`, and any two of these differ by less than `B`. If no coset of a subgroup `gℤ/m` with
`g W < m` consists of mixed values, and `2 W B ≤ m`, then `|A|³ ≤ m |A| + m² f(m)`. -/
theorem mixed_interval (H : Sys a b r s u w) (hm : orderOf r = m) {W B : ℕ} (hW : 0 < W)
    (hWB : W * (2 * B) ≤ m) (A : Finset (ZMod m)) (Y : ZMod m → ℤ)
    (hY : ∀ x ∈ A, r ^ (x.val : ℤ) * s ^ (x.val : ℤ) * (r ^ Y x * w) = 1)
    (hYB : ∀ x ∈ A, ∀ x' ∈ A, |Y x - Y x'| < B)
    (hno : ∀ g, g ∣ m → g * W < m → ∀ x : ℤ, ∃ k : ℤ, ∀ y : ℤ,
      r ^ (x + g * k) * s ^ (x + g * k) * (r ^ y * w) ≠ 1) :
    (A.card : ℝ) ^ 3 ≤ m * A.card + m ^ 2 * fs m := by
  have hY' : ∀ x : ZMod m, x ∈ A → ∀ X : ℤ, x = (X : ZMod m) →
      r ^ X * s ^ X * (r ^ Y x * w) = 1 := by
    intro x hx X e
    have h : r ^ (x.val : ℤ) = r ^ X := (zpow_eq_iff hm).2 (by rw [← e]; simp)
    exact (H.mx_congr h _).1 (hY x hx)
  let φ : ZMod m → ZMod m → ℤ := fun x d => Y x - Y (x + d)
  let g : ZMod m → ℕ := fun d => if h : (overlap A d).Nonempty then Int.gcd (φ h.choose d) m else m
  have ind : ∀ d x x', x ∈ overlap A d → x' ∈ overlap A d →
      Int.gcd (φ x d) m ∣ Int.gcd (φ x' d) m := by
    intro d x x' hx hx'
    rw [mem_shift] at hx hx'
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨X', rfl⟩ := ZMod.intCast_surjective x'
    have h := H.mixed_order (hY' _ hx.1 X rfl) (hY' _ hx.2 (X + D) (by push_cast; rfl))
      (hY' _ hx'.1 X' rfl) (hY' _ hx'.2 (X' + D) (by push_cast; rfl))
      ((m / Int.gcd (Y (X : ZMod m) - Y ((X : ZMod m) + (D : ZMod m))) m : ℕ) : ℤ)
    have h2 := gcd_dvd_of hm (h.1 (one_of_gcd hm _))
    have h3 : ((Int.gcd (Y (X : ZMod m) - Y ((X : ZMod m) + (D : ZMod m))) m : ℕ) : ℤ) ∣ (m : ℤ) :=
      Int.gcd_dvd_right _ _
    exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h2 h3)
  have ge : ∀ d x, x ∈ overlap A d → g d = Int.gcd (φ x d) m := by
    intro d x hx
    have hne : (overlap A d).Nonempty := ⟨x, hx⟩
    simp only [g, dite_eq_left hne]
    exact Nat.dvd_antisymm (ind d _ _ hne.choose_spec hx) (ind d _ _ hx hne.choose_spec)
  have m0 : 0 < m := NeZero.pos m
  have gpos : ∀ d, 0 < g d := by
    intro d
    by_cases h : (overlap A d).Nonempty
    · simp only [g, dite_eq_left h]
      exact Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast m0.ne')
    · simp only [g, dite_eq_right h]; exact m0
  have few : ∀ d, (overlap A d).card ≤ g d * W := by
    intro d
    refine card_le_classes _ (gpos d) hW fun x hx x' hx' hne hg => ?_
    have g1 := ge d x hx
    have g2 := ge d x' hx'
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨X, hX⟩ : ∃ X : ℤ, X = x.val := ⟨_, rfl⟩
    obtain ⟨X', hX'⟩ : ∃ X : ℤ, X = x'.val := ⟨_, rfl⟩
    have eX : x = (X : ZMod m) := by rw [hX]; simp
    have eX' : x' = (X' : ZMod m) := by rw [hX']; simp
    rw [← hX, ← hX'] at hg ⊢
    rw [mem_shift] at hx hx'
    obtain ⟨k, hk⟩ := bez (r := r) hm (g1 ▸ hg)
    obtain ⟨l, hl⟩ := bez (r := r) hm (g2 ▸ hg)
    have C := H.mixed_comm (hY' _ hx.1 X eX) (hY' _ hx.2 (X + D) (by rw [eX]; push_cast; rfl))
      (hY' _ hx'.1 X' eX') (hY' _ hx'.2 (X' + D) (by rw [eX']; push_cast; rfl)) hk hl
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := hno _ (by exact_mod_cast Int.gcd_dvd_right (X' - X) (m : ℤ)) hlt X
    obtain ⟨j, hj⟩ := bez (r := r) (m := m) hm (e := X' - X) (t := Int.gcd (X' - X) m * k)
      (dvd_mul_right _ _)
    refine hk _ ((H.mx_congr ?_ _).2 (mixed_coset H C (hY' _ hx.1 X eX) (hY' _ hx'.1 (X + (X' - X))
      (by rw [eX']; congr 1; ring)) j))
    rw [zpow_add, zpow_add, hj]
  -- for each `x` the third turns are different
  set Γ := ∑ k ∈ Ico 1 B, Nat.gcd k m with hΓ
  have nz : ∀ x ∈ A, ∀ d d', x + d ∈ A → x + d' ∈ A → Y (x + d) = Y (x + d') → d = d' := by
    intro x hx d d' hd hd' e
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨D', rfl⟩ := ZMod.intCast_surjective d'
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    have h := H.inj_y (d := D' - D) (hY' _ hd (X + D) (by push_cast; rfl))
      (hY' _ hd' (X + D + (D' - D)) (by push_cast; ring)) (by rw [e, sub_self, zpow_zero])
    have h2 : r ^ D' = r ^ D := by rwa [zpow_sub, mul_inv_eq_one] at h
    exact ((zpow_eq_iff hm).1 h2).symm
  have inner : ∀ x ∈ A, ∑ d ∈ univ.filter (fun d => d ≠ 0 ∧ x + d ∈ A), g d ≤ 2 * Γ := by
    intro x hx
    rw [Finset.sum_congr rfl fun d hd => ge d x (mem_shift.2 ⟨hx, (mem_filter.1 hd).2.2⟩)]
    rw [← Finset.sum_image (s := univ.filter fun d => d ≠ 0 ∧ x + d ∈ A)
      (f := fun e : ℤ => Int.gcd e m) (g := φ x)]
    · refine gcd_sum_int m B _ (fun k hk => ?_) fun k hk => ?_
      · obtain ⟨d, hd, rfl⟩ := mem_image.1 hk
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hd
        intro h3
        exact h1 (nz x hx d 0 h2 (by rwa [add_zero]) (by rw [add_zero]; simp only [φ] at h3; omega))
      · obtain ⟨d, hd, rfl⟩ := mem_image.1 hk
        exact hYB _ hx _ (mem_filter.1 hd).2.2
    · intro d hd d' hd' e
      exact nz x hx d d' (mem_filter.1 hd).2.2 (mem_filter.1 hd').2.2 (by simp only [φ] at e; omega)
  have s1 : A.card ^ 4 ≤ m * ∑ d, (overlap A d).card ^ 2 := by
    have := sq_sum_le_card univ fun d => (overlap A d).card
    rw [sum_shift, card_univ, ZMod.card] at this
    calc A.card ^ 4 = (A.card ^ 2) ^ 2 := by ring
      _ ≤ _ := this
  have e0 : overlap A 0 = A := by ext x; simp [mem_shift]
  have s2 : ∑ d, (overlap A d).card ^ 2 ≤ A.card ^ 2 +
      W * ∑ d ∈ univ.erase 0, ∑ _x ∈ overlap A d, g d := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod m)), e0, mul_sum]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun d _ => ?_) _
    rw [sum_const, smul_eq_mul]
    calc (overlap A d).card ^ 2 = (overlap A d).card * (overlap A d).card := pow_two _
      _ ≤ (overlap A d).card * (g d * W) := Nat.mul_le_mul_left _ (few d)
      _ = _ := by ring
  have s3 : ∑ d ∈ univ.erase 0, ∑ _x ∈ overlap A d, g d =
      ∑ x ∈ A, ∑ d ∈ univ.filter (fun d => d ≠ 0 ∧ x + d ∈ A), g d := by
    refine Finset.sum_comm' fun d x => ?_
    simp only [mem_shift, mem_filter, mem_univ, true_and, mem_erase, and_true]; tauto
  have s4 : ∑ d ∈ univ.erase 0, ∑ _x ∈ overlap A d, g d ≤ A.card * (2 * Γ) := by
    rw [s3, ← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ inner
  have s5 : A.card ^ 4 ≤ m * (A.card ^ 2 + W * (A.card * (2 * Γ))) :=
    s1.trans (Nat.mul_le_mul_left _ (s2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ s4) _)))
  have s6 : (A.card : ℝ) ^ 4 ≤ m * (A.card ^ 2 + W * (A.card * (2 * (Γ : ℝ)))) := by exact_mod_cast s5
  have s7 : (Γ : ℝ) ≤ B * fs m := gcd_sum m B m0
  have hWB' : (W : ℝ) * (2 * B) ≤ m := by exact_mod_cast hWB
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · rw [h0]; have := fs_nonneg m; norm_num; positivity
  have c0 : (0 : ℝ) < A.card := by exact_mod_cast h0
  have mR : (0 : ℝ) < m := by exact_mod_cast m0
  refine le_of_mul_le_mul_left (a := (A.card : ℝ)) ?_ c0
  calc (A.card : ℝ) * A.card ^ 3 = A.card ^ 4 := by ring
    _ ≤ _ := s6
    _ ≤ m * (A.card ^ 2 + W * (A.card * (2 * (B * fs m)))) := by gcongr
    _ = A.card * (m * A.card + m * (W * (2 * B)) * fs m) := by ring
    _ ≤ A.card * (m * A.card + m * m * fs m) := by have := fs_nonneg m; gcongr
    _ = _ := by ring

end MixedLow
