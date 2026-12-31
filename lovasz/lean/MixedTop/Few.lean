import MixedTop.Count

/-! At most `(v / m) (f(m) + 1)` pure and mixed values with different residues modulo `e`, where `e` is
the least positive number for which `r^e` and `s^e` commute. -/

namespace MixedTop

open Finset Dense DenseSharp MixedLow
open scoped Classical

variable {G : Type*} [Group G] {a b r s u w : G} {m : ℕ} [NeZero m]
  {D : Subgroup G} {χ : G →* ℤˣ} [Fintype G]

/-- Points `q t` fixed by `a`, moved by the powers of `r^e s^-e`. -/
lemma card_Th_ge (H : Sys a b r s u w) (hm : orderOf r = m) {e k : ℕ} (hek : e * k = m)
    (C : Commute (r ^ (e : ℤ)) (s ^ (e : ℤ))) {ι : Type*} (T : Finset ι) (q : ι → G)
    (hq : ∀ t ∈ T, (q t)⁻¹ * a * q t ∈ D)
    (inj : ∀ t ∈ T, ∀ t' ∈ T, ∀ n : ℤ,
      (q t')⁻¹ * (r ^ ((e : ℤ) * n) * s ^ (-((e : ℤ) * n)) * q t) ∈ D → t = t' ∧ r ^ ((e : ℤ) * n) = 1) :
    k * T.card * Nat.card D ≤ (Th a D).card := by
  have m0 := NeZero.pos m
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have e0 : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hek; omega
  have cD : Nat.card D = (univ.filter fun x : G => x ∈ D).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have C' : ∀ i j : ℤ, Commute (r ^ ((e : ℤ) * i)) (s ^ ((e : ℤ) * j)) := fun i j => by
    rw [zpow_mul, zpow_mul]; exact (C.zpow_left i).zpow_right j
  set c : ℤ → G := fun n => r ^ ((e : ℤ) * n) * s ^ (-((e : ℤ) * n)) with hc
  have cc : ∀ i j, (c j)⁻¹ * c i = c (i - j) := by
    intro i j
    have h1 := (C' (i - j) j).eq
    have h2 : r ^ ((e : ℤ) * i) = r ^ ((e : ℤ) * j) * r ^ ((e : ℤ) * (i - j)) := by
      rw [← zpow_add]; congr 1; ring
    have h3 : s ^ (-((e : ℤ) * (i - j))) = s ^ ((e : ℤ) * j) * s ^ (-((e : ℤ) * i)) := by
      rw [← zpow_add]; congr 1; ring
    simp only [hc]
    rw [h2, h3, ← mul_assoc (r ^ ((e : ℤ) * (i - j))), h1, zpow_neg s ((e : ℤ) * j)]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have ca : ∀ n, (c n)⁻¹ * a * c n = a := by
    intro n
    have h1 : a * c n * a = c n := by
      simp only [hc]
      rw [H.aconj, H.ar, H.as, neg_neg]
      have := (C' n (-n)).eq
      rw [mul_neg] at this
      exact this.symm
    have h2 : a * c n = c n * a := by
      calc a * c n = a * c n * a * a := by rw [mul_assoc _ a a, H.a2, mul_one]
        _ = _ := by rw [h1]
    rw [mul_assoc, h2, inv_mul_cancel_left]
  rw [cD, ← card_range k, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun z => c z.1.1 * q z.1.2 * z.2) (fun z hz => ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hz)
    obtain ⟨-, h3⟩ := mem_product.1 h1
    have h2 := (mem_filter.1 h2).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have h4 : (c z.1.1 * q z.1.2 * z.2)⁻¹ * a * (c z.1.1 * q z.1.2 * z.2) =
        z.2⁻¹ * ((q z.1.2)⁻¹ * ((c z.1.1)⁻¹ * a * c z.1.1) * q z.1.2) * z.2 := by group
    simp only [h4, ca]
    exact D.mul_mem (D.mul_mem (D.inv_mem h2) (hq _ h3)) h2
  · rintro ⟨⟨i, t⟩, d⟩ hz ⟨⟨i', t'⟩, d'⟩ hz' h
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hz)
    obtain ⟨h1', h2'⟩ := mem_product.1 (mem_coe.1 hz')
    obtain ⟨hi, ht⟩ := mem_product.1 h1
    obtain ⟨hi', ht'⟩ := mem_product.1 h1'
    have h2 := (mem_filter.1 h2).2
    have h2' := (mem_filter.1 h2').2
    have hi := mem_range.1 hi
    have hi' := mem_range.1 hi'
    simp only at h hi hi' ht ht' h2 h2'
    have h5 : (q t')⁻¹ * (c ((i : ℤ) - i') * q t) = d' * d⁻¹ := by
      rw [← cc]
      have h6 : c i * q t = c i' * q t' * d' * d⁻¹ := by rw [← h, mul_inv_cancel_right]
      rw [mul_assoc (c i')⁻¹, h6]; group
    obtain ⟨rfl, h7⟩ := inj t ht t' ht' (i - i') (by
      show _ * (c _ * _) ∈ D
      rw [h5]; exact D.mul_mem h2' (D.inv_mem h2))
    rw [← orderOf_dvd_iff_zpow_eq_one, hm, ← hek] at h7
    push_cast at h7
    have h8 := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast e0.ne') h7
    have h9 : i = i' := by
      obtain ⟨l, hl⟩ := h8
      have k0 : (0 : ℤ) < k := by omega
      have : l = 0 := by
        by_contra hl0
        rcases lt_or_gt_of_ne hl0 with h | h
        · have := Int.mul_le_mul_of_nonneg_left (show l ≤ -1 by omega) k0.le
          omega
        · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ l by omega) k0.le
          omega
      rw [this, mul_zero] at hl; omega
    subst h9
    rw [mul_right_inj] at h
    rw [h]

/-- **The bound.** -/
theorem card_mul_le (H : Sys a b r s u w) (hm : orderOf r = m) (hodd : Odd m) (K : Dih b r D χ)
    (hD : Nat.card D = 2 * m) {v : ℕ} (hv : Fintype.card G = v * Nat.card D) {e k : ℕ} (hek : e * k = m)
    (C : Commute (r ^ (e : ℤ)) (s ^ (e : ℤ)))
    (he : ∀ t : ℕ, 0 < t → Commute (r ^ (t : ℤ)) (s ^ (t : ℤ)) → e ≤ t)
    {ι : Type*} (T : Finset ι) (q : ι → G) (hq : ∀ t ∈ T, (q t)⁻¹ * a * q t ∈ D)
    (inj : ∀ t ∈ T, ∀ t' ∈ T, ∀ n : ℤ,
      (q t')⁻¹ * (r ^ ((e : ℤ) * n) * s ^ (-((e : ℤ) * n)) * q t) ∈ D → t = t' ∧ r ^ ((e : ℤ) * n) = 1) :
    (T.card * m : ℝ) ≤ v * (fs m + 1) := by
  have m0 := NeZero.pos m
  have h1 := (Nat.mul_le_mul_left m (card_Th_ge H hm hek C T q hq inj)).trans (mul_card_Th H hm hodd K)
  have h2 : (∑ j ∈ range m, (Fx r j).card) * e ≤ Fintype.card G * ∑ j ∈ range m, Nat.gcd j m := by
    rw [sum_mul, mul_sum]
    exact sum_le_sum fun j _ => card_Fx H hm he j
  have h3 : ∑ j ∈ range m, Nat.gcd j m = m + ∑ j ∈ Ico 1 m, Nat.gcd j m := by
    rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot m0, Nat.gcd_zero_left]
  have h4 : ((∑ j ∈ range m, Nat.gcd j m : ℕ) : ℝ) ≤ m * (fs m + 1) := by
    rw [h3]; have := gcd_sum m m m0; push_cast at this ⊢; linarith
  have h5 := (Nat.mul_le_mul_right e h1).trans h2
  rw [hv, hD] at h5
  have h6 : ((T.card * m : ℕ) : ℝ) * (2 * m * m) ≤ (v * (∑ j ∈ range m, Nat.gcd j m : ℕ) : ℝ) * (2 * m) := by
    have : T.card * m * (2 * m * m) ≤ v * (∑ j ∈ range m, Nat.gcd j m) * (2 * m) := by
      calc _ = m * (k * T.card * (2 * m)) * e := by rw [← hek]; ring
        _ ≤ _ := h5
        _ = _ := by ring
    exact_mod_cast this
  have mR : (0 : ℝ) < m := by exact_mod_cast m0
  refine le_of_mul_le_mul_right (a := (2 * m * m : ℝ)) ?_ (by positivity)
  push_cast at h6 ⊢
  push_cast at h4
  calc _ ≤ _ := h6
    _ ≤ (v * (m * (fs m + 1)) : ℝ) * (2 * m) := by gcongr
    _ = _ := by ring

omit [Fintype G] in
/-- The least commuting step divides `m`. -/
lemma exists_step (H : Sys a b r s u w) (hm : orderOf r = m) : ∃ e k : ℕ, e * k = m ∧ 0 < e ∧
    Commute (r ^ (e : ℤ)) (s ^ (e : ℤ)) ∧
      ∀ t : ℕ, 0 < t → Commute (r ^ (t : ℤ)) (s ^ (t : ℤ)) → e ≤ t := by
  have m0 := NeZero.pos m
  have ex : ∃ t : ℕ, 0 < t ∧ Commute (r ^ (t : ℤ)) (s ^ (t : ℤ)) :=
    ⟨m, m0, by rw [zpow_natCast r, ← hm, pow_orderOf_eq_one]; exact Commute.one_left _⟩
  obtain ⟨e0, C⟩ := Nat.find_spec ex
  set e := Nat.find ex
  have hmin : ∀ t : ℕ, 0 < t → Commute (r ^ (t : ℤ)) (s ^ (t : ℤ)) → e ≤ t :=
    fun t h0 h => Nat.find_min' ex ⟨h0, h⟩
  have h1 : e ≤ Nat.gcd e m := by
    refine hmin _ (Nat.gcd_pos_of_pos_left _ e0) ?_
    obtain ⟨n, hn⟩ := bez (r := r) hm (e := (e : ℤ)) (t := (Nat.gcd e m : ℤ)) (by
      rw [Int.gcd_natCast_natCast])
    have hs : s ^ ((Nat.gcd e m : ℕ) : ℤ) = s ^ ((e : ℤ) * n) := by
      have h2 := congrArg (fun z => (a * z * a)⁻¹) hn
      simpa only [H.ar, zpow_neg, inv_inv] using h2
    rw [hs, hn, zpow_mul, zpow_mul]
    exact (C.zpow_left n).zpow_right n
  have h2 : Nat.gcd e m = e := le_antisymm (Nat.gcd_le_left _ e0) h1
  obtain ⟨k, hk⟩ : e ∣ m := h2 ▸ Nat.gcd_dvd_right e m
  exact ⟨e, k, hk.symm, e0, C, hmin⟩

end MixedTop
