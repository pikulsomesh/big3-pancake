import MixedLow.Values

/-! The elements that conjugate a power of `r` into `⟨r⟩`. If `r^t` and `s^t` do not commute for
`0 < t < e`, then there are at most `|G| gcd(j, m) / e` of them for `r^j`. -/

namespace MixedTop

open Finset Dense DenseSharp
open scoped Classical

variable {G : Type*} [Group G] {a b r s u w : G}

lemma conj_iter {y ρ : G} {n : ℤ} (h : y * ρ * y⁻¹ = ρ ^ n) (k : ℕ) (c : ℤ) :
    ∃ l : ℤ, y ^ k * ρ ^ c * (y ^ k)⁻¹ = ρ ^ l := by
  induction k generalizing c with
  | zero => exact ⟨c, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih (n * c)
    refine ⟨l, ?_⟩
    rw [← hl, pow_succ, zpow_mul, ← h, conj_zpow]; group

variable {m : ℕ} [NeZero m]

/-- If `r^i` normalizes `⟨s^j⟩`, then `r^t` and `s^t` commute for `t = i gcd(j, m)`. -/
lemma step (H : Sys a b r s u w) (hm : orderOf r = m) {i j : ℕ} {n : ℤ}
    (h : r ^ (i : ℤ) * s ^ (j : ℤ) * (r ^ (i : ℤ))⁻¹ = s ^ ((j : ℤ) * n)) :
    Commute (r ^ ((i * Nat.gcd j m : ℕ) : ℤ)) (s ^ ((i * Nat.gcd j m : ℕ) : ℤ)) := by
  have h1 := congrArg (fun z => (a * z * a)⁻¹) h
  simp only [H.aconj, ← zpow_neg, H.as, H.ar, neg_neg] at h1
  simp only [mul_inv_rev, ← zpow_neg, neg_neg] at h1
  have h2 : (s ^ (i : ℤ))⁻¹ * r ^ (j : ℤ) * ((s ^ (i : ℤ))⁻¹)⁻¹ = (r ^ (j : ℤ)) ^ n := by
    rw [← zpow_neg, ← zpow_neg, ← zpow_mul, neg_neg, mul_assoc]
    simpa only [mul_assoc] using h1
  obtain ⟨c, hc⟩ := bez (r := r) hm (e := (j : ℤ)) (t := ((i * Nat.gcd j m : ℕ) : ℤ)) (by
    rw [Int.gcd_natCast_natCast]; exact_mod_cast dvd_mul_left _ _)
  obtain ⟨l, hl⟩ := conj_iter h2 (Nat.gcd j m) c
  obtain ⟨l', hl'⟩ := conj_iter h2 ((m - 1) * Nat.gcd j m) c
  have m0 := NeZero.pos m
  have sm : s ^ (m : ℤ) = 1 := H.s_one.2 (by rw [zpow_natCast, ← hm, pow_orderOf_eq_one])
  have e1 : ((s ^ (i : ℤ))⁻¹) ^ Nat.gcd j m = (s ^ ((i * Nat.gcd j m : ℕ) : ℤ))⁻¹ := by
    push_cast
    rw [inv_pow, zpow_mul, zpow_natCast (s ^ (i : ℤ))]
  have e2 : ((s ^ (i : ℤ))⁻¹) ^ ((m - 1) * Nat.gcd j m) = s ^ ((i * Nat.gcd j m : ℕ) : ℤ) := by
    have e3 : ((m - 1 : ℕ) : ℤ) = m - 1 := by push_cast [Nat.cast_sub (show 1 ≤ m from m0)]; ring
    rw [← zpow_neg, ← zpow_natCast, ← zpow_mul]
    push_cast [e3]
    rw [show -(i : ℤ) * ((m - 1) * (Nat.gcd j m : ℤ)) =
      i * (Nat.gcd j m : ℤ) + m * (-(i * (Nat.gcd j m : ℤ))) by ring, zpow_add, zpow_mul s (m : ℤ),
      sm, one_zpow, mul_one]
  rw [e1, inv_inv, ← zpow_mul, ← hc, ← zpow_mul] at hl
  rw [e2, ← zpow_mul, ← hc, ← zpow_mul] at hl'
  exact H.comm_of_norm hl hl'

/-- Two powers of `r` of the same order are powers of each other. -/
lemma same_order (hm : orderOf r = m) {x y : ℤ} (h : orderOf (r ^ x) = orderOf (r ^ y)) :
    ∃ k : ℤ, r ^ x = (r ^ y) ^ k := by
  have h1 := one_of_gcd (r := r) hm y
  rw [zpow_mul, zpow_natCast, ← orderOf_dvd_iff_pow_eq_one, ← h, orderOf_dvd_iff_pow_eq_one,
    ← zpow_natCast, ← zpow_mul] at h1
  obtain ⟨k, hk⟩ := bez (r := r) hm (gcd_dvd_of hm h1)
  exact ⟨k, by rw [hk, zpow_mul]⟩

variable [Fintype G]

/-- The elements that conjugate `r^j` into `⟨r⟩`. -/
noncomputable def Fx (r : G) (j : ℕ) : Finset G :=
  univ.filter fun x => x⁻¹ * r ^ (j : ℤ) * x ∈ Subgroup.zpowers r

/-- If `r^t` and `s^t` do not commute for `0 < t < e`, then at most `|G| gcd(j, m) / e` elements `x` have
`x⁻¹ r^j x` in `⟨r⟩`. -/
theorem card_Fx (H : Sys a b r s u w) (hm : orderOf r = m) {e : ℕ}
    (he : ∀ t : ℕ, 0 < t → Commute (r ^ (t : ℤ)) (s ^ (t : ℤ)) → e ≤ t) (j : ℕ) :
    (Fx r j).card * e ≤ Fintype.card G * Nat.gcd j m := by
  have m0 := NeZero.pos m
  have ex : ∃ i : ℕ, 0 < i ∧ ∃ n : ℤ,
      r ^ (i : ℤ) * s ^ (j : ℤ) * (r ^ (i : ℤ))⁻¹ = s ^ ((j : ℤ) * n) :=
    ⟨m, m0, 1, by rw [zpow_natCast r, ← hm, pow_orderOf_eq_one]; simp⟩
  set i := Nat.find ex with hi
  obtain ⟨i0, n, hn⟩ := Nat.find_spec ex
  rw [← hi] at i0 hn
  have g0 : 0 < Nat.gcd j m := Nat.gcd_pos_of_pos_right _ m0
  have h1 := he _ (Nat.mul_pos i0 g0) (step H hm hn)
  have h2 : i * (Fx r j).card ≤ Fintype.card G := by
    rw [← card_range i, ← card_product, ← card_univ]
    refine card_le_card_of_injOn (fun q => r ^ (q.1 : ℤ) * a * q.2) (fun _ _ => mem_univ _) ?_
    -- the element conjugates `r^l s^j r^-l` into `⟨r⟩`
    have key : ∀ (l : ℕ) (x : G), (r ^ (l : ℤ) * a * x)⁻¹ *
        (r ^ (l : ℤ) * s ^ (-(j : ℤ)) * (r ^ (l : ℤ))⁻¹) * (r ^ (l : ℤ) * a * x) =
          x⁻¹ * r ^ (j : ℤ) * x := by
      intro l x
      have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
      have h := H.as (-(j : ℤ))
      rw [neg_neg] at h
      rw [← h]; nth_rw 3 [← ai]; group
    have ord : ∀ (x : G) (k : ℤ), x⁻¹ * r ^ (j : ℤ) * x = r ^ k → orderOf (r ^ k) = orderOf (r ^ (j : ℤ)) := by
      intro x k h
      rw [← h]
      have := orderOf_injective (MulAut.conj x⁻¹).toMonoidHom (MulAut.conj x⁻¹).injective (r ^ (j : ℤ))
      simpa using this
    have main : ∀ l l' : ℕ, l < l' → l' < i → ∀ x x', x ∈ Fx r j → x' ∈ Fx r j →
        r ^ (l : ℤ) * a * x ≠ r ^ (l' : ℤ) * a * x' := by
      intro l l' hl hl' x x' hx hx' e
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (mem_filter.1 hx).2
      obtain ⟨k', hk'⟩ := Subgroup.mem_zpowers_iff.1 (mem_filter.1 hx').2
      obtain ⟨c, hc⟩ := same_order (r := r) (m := m) hm ((ord x' k' hk'.symm).trans (ord x k hk.symm).symm)
      have k1 := key l x
      have k2 := key l' x'
      rw [← hk] at k1
      rw [← hk', hc, ← k1, ← e] at k2
      set y := r ^ (l : ℤ) * a * x
      have k3 : r ^ (l' : ℤ) * s ^ (-(j : ℤ)) * (r ^ (l' : ℤ))⁻¹ =
          (r ^ (l : ℤ) * s ^ (-(j : ℤ)) * (r ^ (l : ℤ))⁻¹) ^ c := by
        have h := congrArg (fun z => y * z * y⁻¹) k2
        have h' : (y⁻¹ * (r ^ (l : ℤ) * s ^ (-(j : ℤ)) * (r ^ (l : ℤ))⁻¹) * y) ^ c =
            y⁻¹ * (r ^ (l : ℤ) * s ^ (-(j : ℤ)) * (r ^ (l : ℤ))⁻¹) ^ c * y := by
          have := conj_zpow (a := y⁻¹) (b := r ^ (l : ℤ) * s ^ (-(j : ℤ)) * (r ^ (l : ℤ))⁻¹) (i := c)
          simpa only [inv_inv] using this
        simp only [h'] at h
        simpa [mul_assoc] using h
      rw [conj_zpow] at k3
      refine Nat.find_min ex (m := l' - l) (by omega) ⟨by omega, c, ?_⟩
      have e4 : ((l' - l : ℕ) : ℤ) = -(l : ℤ) + l' := by rw [Nat.cast_sub hl.le]; ring
      have k4 := congrArg (fun z => ((r ^ (l : ℤ))⁻¹ * z * r ^ (l : ℤ))⁻¹) k3
      rw [e4, zpow_add, zpow_neg, zpow_mul]
      simp only [zpow_neg, inv_zpow, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one,
        inv_mul_cancel_left] at k4 ⊢
      exact k4
    rintro ⟨l, x⟩ hq ⟨l', x'⟩ hq' e
    obtain ⟨q1, q2⟩ := mem_product.1 (mem_coe.1 hq)
    obtain ⟨q1', q2'⟩ := mem_product.1 (mem_coe.1 hq')
    have q1 := mem_range.1 q1
    have q1' := mem_range.1 q1'
    simp only at e q1 q1' q2 q2'
    rcases lt_trichotomy l l' with h | rfl | h
    · exact absurd e (main l l' h q1' x x' q2 q2')
    · rw [mul_right_inj] at e; rw [e]
    · exact absurd e.symm (main l' l h q1 x' x q2' q2)
  calc (Fx r j).card * e ≤ (Fx r j).card * (i * Nat.gcd j m) := Nat.mul_le_mul_left _ h1
    _ = i * (Fx r j).card * Nat.gcd j m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h2

end MixedTop
