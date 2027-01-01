import ReflCells.Col
import ReflMini.All

/-! `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`, and modulo
`K₀` `r = (cb)ᵏ b` with `k` not prime to `m' = |bc|/|K₀|`. For small odd `m'` two points on a common hexagon have at most two
common neighbours, so the cases `m' = 33, 35, 39` and most of `m' = 45` follow. -/

namespace ReflCells

set_option linter.unusedSectionVars false


set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
private lemma odd_cases : ∀ m < 47, Odd m → ¬ m.Prime → ¬ m = 15 → ¬ m = 21 →
    m = 9 ∨ m ≤ 5 ∨ (23 ≤ m ∧ m.primeFactors.card ≤ 1) ∨ (23 ≤ m ∧ m ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ)) := by
  decide +kernel

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflCubic
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **At most two common neighbours** if `k` is not prime to `m' = |bc|/|K₀|`, for `m' = 9, 15, 21, 33, 35, 39`, and for
`m' = 45` if 5 or 9 divides `k`. -/
theorem col_two_of_not_coprime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (I : TheoremD.Invs a b c) (braid : a * b * a = b * a * b)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (haD : a ∉ Subgroup.closure ({b, c} : Set G))
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : ¬ IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ))
    (hm : orderOf (b * c) / Nat.card K₀ ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ))
    (h45 : orderOf (b * c) / Nat.card K₀ = 45 → 5 ∣ k ∨ 9 ∣ k) :
    ColCommon a (Subgroup.closure {b, c}) 2 := by
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  -- `k` is `n'` modulo `m'`
  have hkn : ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) ∣ n' - k := by
    rw [← hord]
    refine orderOf_dvd_iff_zpow_eq_one.2 ?_
    have e1 : QuotientGroup.mk' K₀ r * ((QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ k * QuotientGroup.mk' K₀ b) = 1 := by
      rw [← map_mul, ← map_zpow, ← map_mul, ← map_mul]; exact (QuotientGroup.eq_one_iff _).2 hk
    have e2 : QuotientGroup.mk' K₀ r * ((QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ (n' : ℤ) * QuotientGroup.mk' K₀ b) = 1 := by
      rw [zpow_natCast, ← E.eq]; exact E.sq
    have e3 := mul_right_cancel (mul_left_cancel (e1.trans e2.symm))
    rw [zpow_sub, ← e3, mul_inv_cancel]
  obtain ⟨q, hq⟩ := hkn
  have hq : (n' : ℤ) = k + (orderOf (b * c) / Nat.card K₀ : ℕ) * q := by omega
  refine (ReflLift.col_map hπ₀ hKD).1 (col_two H₀ za zb zc E (by rwa [hord]) ?_ ?_)
  · rw [hord]
    intro h
    have h3 := Nat.isCoprime_iff_coprime.2 h
    rw [hq] at h3
    exact hco (IsCoprime.add_mul_left_left_iff.1 h3)
  · rw [hord]
    intro h
    have h4 := h45 h
    rw [h] at hq
    push_cast at hq
    omega

/-- **`k` not prime to the index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, `(rb)² ∉ K₀`, and modulo `K₀` `r = (cb)ᵏ b` with `k` not prime to `m' = |bc|/|K₀|`. If `m'` is odd and not 15 or
21, then the Cayley graph has a Hamilton cycle; for `m' = 45` it is assumed that 5 or 9 divides `k`. -/
theorem hamilton_cycle_of_not_coprime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : ¬ IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ))
    (h15 : orderOf (b * c) / Nat.card K₀ ≠ 15) (h21 : orderOf (b * c) / Nat.card K₀ ≠ 21)
    (h45 : orderOf (b * c) / Nat.card K₀ = 45 → 5 ∣ k ∨ 9 ∣ k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  by_cases h47 : 47 ≤ orderOf (b * c) / Nat.card K₀
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inr (Or.inl h47))
  by_cases hp : (orderOf (b * c) / Nat.card K₀).Prime
  · exfalso
    obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
    have H : Pts a b c (Subgroup.closure {b, c}) :=
      ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
    obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
    have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
    obtain ⟨q, hq⟩ : ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) ∣ k := by
      by_contra h
      exact hco (((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 h).symm
    have h9 : (c * b : G) ^ k ∈ K₀ := by
      refine (QuotientGroup.eq_one_iff _).1 (?_ : QuotientGroup.mk' K₀ ((c * b) ^ k) = 1)
      rw [map_zpow, map_mul, hq, ← hord, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have h10 : r * b ∈ K₀ := by
      have e : r * b = r * ((c * b) ^ k * b) * (b * ((c * b) ^ k)⁻¹ * b⁻¹) := by
        rw [inv_eq_of_mul_eq_one_left H.b2]
        calc r * b = r * (c * b) ^ k * (((c * b) ^ k)⁻¹ * b) := by simp only [mul_assoc, mul_inv_cancel_left]
          _ = r * (c * b) ^ k * (b * b) * (((c * b) ^ k)⁻¹ * b) := by rw [H.b2, mul_one]
          _ = _ := by simp only [mul_assoc]
      rw [e]
      exact mul_mem hk (hn.conj_mem _ (inv_mem h9) _)
    exact h2 (Subgroup.pow_mem _ h10 2)
  rcases odd_cases _ (by omega) ho hp h15 h21 with h | h | h | ⟨h, h'⟩
  · exact hamilton_cycle_of_nine ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 h
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inl h)
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inr (Or.inr h))
  · exact ReflMini.hamilton_cycle_of_two_common ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho
      (col_two_of_not_coprime I braid hgen hbip haD hr hrot har hK h2 hk hco h' h45) h

end ReflCells
