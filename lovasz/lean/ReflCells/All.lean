import ReflCells.Main4
import ReflCubic.Main4

/-! All odd indices `m' = |bc|/|K₀|` together. -/

namespace ReflCells

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **An odd index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, and `m' = |bc|/|K₀|` is odd; modulo `K₀` `r = (cb)ᵏ b`. Then the Cayley graph has a Hamilton cycle, where two
things are assumed. If `k` is prime to `m'`, `m'` has two prime divisors, 3 divides `|K₀|` and 6 divides the number of points,
then this number is at least `3m' - 3`. If `m' = 45`, `3 ∣ k`, `5 ∤ k` and `9 ∤ k`, then two points on a common hexagon have
at most two common neighbours. -/
theorem hamilton_cycle_of_odd_index {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀)
    (hmany : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ) → 2 ≤ (orderOf (b * c) / Nat.card K₀).primeFactors.card →
      3 ∣ Nat.card K₀ → 6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3)
    (h45 : orderOf (b * c) / Nat.card K₀ = 45 → 3 ∣ k → ¬ 5 ∣ k → ¬ 9 ∣ k → ColCommon a (Subgroup.closure {b, c}) 2) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)
  · exact ReflCubic.hamilton_cycle_of_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (hmany hco) hk hco
  by_cases h : orderOf (b * c) / Nat.card K₀ = 45 → 5 ∣ k ∨ 9 ∣ k
  · exact hamilton_cycle_of_gcd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho hk hco h
  push Not at h
  obtain ⟨h1, h5, h9⟩ := h
  have h3k : 3 ∣ k := by
    by_contra h6
    refine hco ?_
    rw [h1]
    have p3 : Prime ((3 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num)
    have p5 : Prime ((5 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num)
    have e : ((45 : ℕ) : ℤ) = (3 : ℕ) * (3 : ℕ) * (5 : ℕ) := by norm_num
    rw [e]
    have q3 := (p3.coprime_iff_not_dvd).2 h6
    exact (IsCoprime.mul_left (IsCoprime.mul_left q3 q3) ((p5.coprime_iff_not_dvd).2 h5)).symm
  exact ReflMini.hamilton_cycle_of_two_common ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (h45 h1 h3k h5 h9) (by omega)

end ReflCells
