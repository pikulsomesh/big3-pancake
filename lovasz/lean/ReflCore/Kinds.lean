import ReflFine.Main
import ReflBlow.Count

/-! The number `kinds m` against `m`, and the number of solutions of `(sᵉx)³ = 1` if no nontrivial power of `s`
commutes with its conjugate by `x`. -/

namespace ReflCore

open ReflDense (Sol)
open ReflEv (kinds exists_classes)

lemma kinds_big {m w : ℕ} (hm : 165 ≤ m) (h : (m.primeFactors.erase 2).card = w) :
    18 * 2 ^ kinds m + 21 ≤ m ∧ 2 ^ kinds m * 2 ^ kinds m + 8 * 2 ^ kinds m + 32 ≤ m := by
  have m0 : m ≠ 0 := by omega
  set P := m.primeFactors.erase 2 with hP
  have pP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have n2 : 2 ∉ P := Finset.notMem_erase _ _
  set M := ∏ p ∈ P, p with hM
  have hodd : Odd M := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, hM, Nat.prime_two.prime.dvd_finsetProd_iff]
    rintro ⟨p, hp, h⟩
    exact n2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pP p hp)).1 h ▸ hp)
  have hdvd : M ∣ m := (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
    (Nat.prod_primeFactors_dvd m)
  have hMP : M.primeFactors = P := Nat.primeFactors_prod pP
  have hk : kinds m = w + if 4 ∣ m then 1 else 0 := by rw [kinds, ← hP, h]
  have h4 : 4 ∣ m → 4 * M ≤ m := fun h => Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by rw [show 4 = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)) h hdvd)
  have h1 : M ≤ m := Nat.le_of_dvd (by omega) hdvd
  rcases (by omega : w ≤ 2 ∨ w = 3 ∨ 4 ≤ w) with hw | hw | hw
  · have hk3 : kinds m ≤ 3 := by rw [hk]; split_ifs <;> omega
    interval_cases kinds m <;> constructor <;> omega
  · have h105 : 105 ≤ M := by
      by_contra hc
      have := ReflFine.three_primes hodd (by omega) (by rw [hMP, h, hw])
      omega
    by_cases hd : 4 ∣ m
    · rw [ite_eq_left hd, hw] at hk
      have := h4 hd
      rw [hk]; constructor <;> omega
    · rw [ite_eq_right hd, hw] at hk
      rw [hk]; constructor <;> omega
  · have h3 := ReflTop.pow_le_prod (P := insert 2 P) (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      exacts [Nat.prime_two, pP p hp])
    rw [Finset.card_insert_of_notMem n2, Finset.prod_insert n2, h, ← hM] at h3
    obtain ⟨t, rfl⟩ : ∃ t, w = 4 + t := ⟨w - 4, by omega⟩
    have h6 : 15 ^ (4 + t + 1) = 15 ^ 5 * 15 ^ t := by rw [pow_add, pow_add]; ring
    rw [h6] at h3
    have h7 : 1001 * 15 ^ t ≤ M := by omega
    have h8 : 4 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
    have h9 : 2 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by norm_num) _
    have h12 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h13 : 2 ^ t * 2 ^ t = 4 ^ t := by rw [← mul_pow]; norm_num
    by_cases hd : 4 ∣ m
    · rw [ite_eq_left hd] at hk
      have := h4 hd
      have h11 : 2 ^ (4 + t + 1) = 32 * 2 ^ t := by rw [pow_add, pow_add]; ring
      have h10 : 32 * 2 ^ t * (32 * 2 ^ t) = 1024 * 4 ^ t := by rw [← h13]; ring
      rw [hk, h11, h10]
      constructor <;> omega
    · rw [ite_eq_right hd, add_zero] at hk
      have h11 : 2 ^ (4 + t) = 16 * 2 ^ t := by rw [pow_add]; norm_num
      have h10 : 16 * 2 ^ t * (16 * 2 ^ t) = 256 * 4 ^ t := by rw [← h13]; ring
      rw [hk, h11, h10]
      constructor <;> omega

/-- `kinds m = 0` only for `m ≤ 2`. -/
lemma kinds_zero {m : ℕ} (h : kinds m = 0) (hm : 3 ≤ m) : False := by
  unfold kinds at h
  have h1 : (m.primeFactors.erase 2).card = 0 := by omega
  have h2 : ¬ 4 ∣ m := fun h4 => by rw [ite_eq_left h4] at h; omega
  have h3 : ∀ p ∈ m.primeFactors, p = 2 := fun p hp => by
    by_contra hne
    have := Finset.card_pos.2 ⟨p, Finset.mem_erase.2 ⟨hne, hp⟩⟩
    omega
  have h5 := Nat.eq_prime_pow_of_unique_prime_dvd (n := m) (p := 2) (by omega) fun {d} hd hdm =>
    h3 d (Nat.mem_primeFactors.2 ⟨hd, hdm, by omega⟩)
  have h6 : m.primeFactorsList.length ≤ 1 := by
    by_contra hc
    exact h2 (by rw [h5]; exact pow_dvd_pow 2 (by omega : 2 ≤ m.primeFactorsList.length))
  have h7 : 2 ^ m.primeFactorsList.length ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos h6
  omega

/-- **Few solutions.** If no nontrivial power of `s` commutes with its conjugate by `x`, there are at most
`2 ^ kinds m`. -/
theorem card_le {G : Type*} [Group G] {s x : G} {m : ℕ} (hx : x * x = 1) (x1 : x ≠ 1) (hs : orderOf s = m)
    (hm : 2 ≤ m) {n : ℤ} (hn : Sol s x n)
    (hcom : ∀ d : ℤ, Commute ((x * s * x) ^ d) (s ^ d) → s ^ d = 1) (F : Finset ℕ)
    (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) : F.card ≤ 2 ^ kinds m := by
  obtain ⟨τ, k, τ0, -, hk, com, cnt⟩ := exists_classes hx (show m ≠ 0 by omega) (by rw [← hs, pow_orderOf_eq_one]) hn
  have h0 : ¬ Sol s x 0 := fun h => x1 (by
    unfold Sol at h
    simpa [hx] using h.symm)
  have := cnt (F.image Nat.cast) 1 (m - 1) m (by omega) (fun e he => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2⟩ := hF z hz
    have : z ≠ 0 := fun h => h0 (by rw [h] at h2; exact h2)
    exact ⟨by omega, by omega, h2⟩) fun e d d0 h _ => by
      have h1 := hcom d (com d h)
      rw [zpow_natCast] at h1
      exact Nat.le_of_dvd d0 (hs ▸ orderOf_dvd_of_pow_eq_one h1)
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.div_eq_of_lt (show m - 1 < m by omega)] at this
  exact this.trans (by rw [zero_add, mul_one]; exact Nat.pow_le_pow_right two_pos hk)

end ReflCore
