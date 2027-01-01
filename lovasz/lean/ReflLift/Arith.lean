import ReflFine.Main

/-! The conditions for an odd index. -/

namespace ReflLift

set_option maxRecDepth 100000

/-- `p` divides `m`, and `p` has no proper divisor from 2 to 21. -/
def chk (m p : ℕ) : Bool := m % p == 0 && Nat.ble 2 p && (List.range 22).all fun q => q == 0 || q == 1 || p % q != 0 || q == p

/-- A finite check. -/
lemma small : ∀ m ∈ Finset.Ico 93 453, m % 2 = 1 → m ≠ 105 → m ∉ ({93, 95, 99, 111, 115, 165, 195} : Finset ℕ) →
    28 * 2 ^ ((Finset.range 453).filter fun p => chk m p = true).card + 4 ≤ m := by
  decide +kernel

lemma odd_primes {m : ℕ} (ho : Odd m) (hm : 93 ≤ m) (h105 : m ≠ 105)
    (h : m ∉ ({93, 95, 99, 111, 115, 165, 195} : Finset ℕ)) : 28 * 2 ^ m.primeFactors.card + 4 ≤ m := by
  by_cases h1 : m < 453
  · refine le_trans ?_ (small m (Finset.mem_Ico.2 ⟨hm, h1⟩) (Nat.odd_iff.1 ho) h105 h)
    have h2 : m.primeFactors ⊆ (Finset.range 453).filter fun p => chk m p = true := by
      intro p hp
      have p1 := Nat.prime_of_mem_primeFactors hp
      have p2 := Nat.dvd_of_mem_primeFactors hp
      have p3 := Nat.le_of_dvd (by omega) p2
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      simp only [chk, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne]
      refine ⟨⟨Nat.mod_eq_zero_of_dvd p2, p1.two_le⟩, fun q _ => ?_⟩
      by_cases hd : p % q = 0
      · rcases (Nat.dvd_prime p1).1 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> simp [h]
      · simp [hd]
    have := Nat.pow_le_pow_right two_pos (Finset.card_le_card h2)
    convert Nat.add_le_add_right (Nat.mul_le_mul_left 28 this) 4 using 3
  · obtain ⟨-, h2⟩ := ReflFine.odd_primes ho hm h105
    rcases Nat.lt_or_ge m.primeFactors.card 5 with h3 | h3
    · have := Nat.pow_le_pow_right two_pos (show m.primeFactors.card ≤ 4 by omega)
      omega
    · have h4 := Nat.pow_le_pow_right two_pos h3
      have := Nat.mul_le_mul_right (2 ^ m.primeFactors.card) h4
      omega

end ReflLift
