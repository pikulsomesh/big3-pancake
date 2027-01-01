import ReflTiny.Twins
import ReflJoin.Main

/-! The reflection case for an odd index `|bc|/|K₀|`: prime powers from 41 on, and all odd numbers from 51 on. -/

namespace ReflTiny

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

lemma num_old {m l : ℕ} (h85 : 85 ≤ m) (hm : 30 * l ≤ m + 75) (l0 : 0 < l) : Num m l := by
  refine ⟨by omega, fun w h7 _ => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have k1 : (m : ℤ) * (w + 1) + w * 22 ≤ w * (10 * l) + m * l := by exact_mod_cast hcon
  have k2 : (3 : ℤ) * l ≤ 2 * w + 2 := by exact_mod_cast h7
  have k3 : (30 : ℤ) * l ≤ m + 75 := by exact_mod_cast hm
  have k4 : (85 : ℤ) ≤ m := by exact_mod_cast h85
  have k5 : (1 : ℤ) ≤ l := by exact_mod_cast l0
  have k6 : 0 ≤ (2 * (w : ℤ) + 2 - 3 * l) * (m + 22 - 10 * l) := mul_nonneg (by linarith) (by linarith)
  have k7 : (m : ℤ) * l ≤ 30 * l * l - 86 * l + 44 := by nlinarith
  rcases le_or_gt l 4 with h | h
  · interval_cases l <;> norm_num at k7 <;> omega
  · have k8 : (5 : ℤ) ≤ l := by exact_mod_cast h
    nlinarith

/-- The numbers for an odd index. -/
lemma odd_nums {m : ℕ} (ho : Odd m) (hm : 41 ≤ m) (h : m.primeFactors.card ≤ 1 ∨ 51 ≤ m) :
    Nice m (2 ^ m.primeFactors.card) ∧
      ∀ l, l ≤ 2 ^ m.primeFactors.card → Even l → 0 < l → Num m l := by
  have h3 := ReflFine.three_primes ho
  have h4 : 4 ≤ m.primeFactors.card → 93 ≤ m ∧ m ≠ 105 := by
    intro h4
    have h2 : 2 ∉ m.primeFactors := fun h => by
      have := Nat.dvd_of_mem_primeFactors h
      exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 this)
    have h3 := ReflTop.pow_le_prod (P := insert 2 m.primeFactors) (fun p hp => by
      rcases Finset.mem_insert.1 hp with rfl | hp
      exacts [Nat.prime_two, Nat.prime_of_mem_primeFactors hp])
    rw [Finset.card_insert_of_notMem h2, Finset.prod_insert h2] at h3
    have h5 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    have h6 : 15 ^ 5 ≤ 15 ^ (m.primeFactors.card + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have big := ReflFine.odd_primes ho
  set w := m.primeFactors.card with hw
  rcases (by omega : w ≤ 1 ∨ w = 2 ∨ w = 3 ∨ 4 ≤ w) with h5 | h5 | h5 | h5
  · have hL : 2 ^ w ≤ 2 := (Nat.pow_le_pow_right two_pos h5).trans (by norm_num)
    refine ⟨Or.inl ⟨hL, hm⟩, fun l hl he l0 => ?_⟩
    obtain rfl : l = 2 := by
      obtain ⟨k, hk⟩ := he; omega
    refine ⟨by omega, fun x hx _ => ?_⟩
    have := Nat.mul_le_mul_left m (show 2 ≤ x by omega)
    nlinarith
  · rw [h5] at h ⊢
    have hm51 : 51 ≤ m := by omega
    refine ⟨Or.inr (Or.inl ⟨by norm_num, hm51⟩), fun l hl he l0 => ?_⟩
    obtain rfl | rfl : l = 2 ∨ l = 4 := by
      obtain ⟨k, hk⟩ := he; norm_num at hl; omega
    · refine ⟨by omega, fun x hx _ => ?_⟩
      have := Nat.mul_le_mul_left m (show 2 ≤ x by omega)
      nlinarith
    · refine ⟨by omega, fun x hx _ => ?_⟩
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ x by omega)
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hm51
      nlinarith
  · have h105 : 105 ≤ m := by
      by_cases h6 : m < 165
      · rw [h3 h6 h5]
      · omega
    rw [h5]
    refine ⟨Or.inr (Or.inr (Or.inl ⟨by norm_num, h105⟩)), fun l hl he l0 => ?_⟩
    obtain rfl | rfl | rfl | rfl : l = 2 ∨ l = 4 ∨ l = 6 ∨ l = 8 := by
      obtain ⟨k, hk⟩ := he; norm_num at hl; omega
    · refine ⟨by omega, fun x hx _ => ?_⟩
      have := Nat.mul_le_mul_left m (show 2 ≤ x by omega)
      nlinarith
    · refine ⟨by omega, fun x hx _ => ?_⟩
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ x by omega)
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h105
      nlinarith
    · refine ⟨by omega, fun x hx _ => ?_⟩
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ x by omega)
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h105
      nlinarith
    · refine ⟨by omega, fun x hx h17 => ?_⟩
      by_cases h6 : m < 165
      · have := h3 h6 h5
        have := h17 this rfl
        subst m
        omega
      · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 11 ≤ x by omega)
        obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le (show 165 ≤ m by omega)
        nlinarith
  · obtain ⟨h6, h7⟩ := h4 h5
    obtain ⟨k1, k2⟩ := big h6 h7
    refine ⟨Or.inr (Or.inr (Or.inr ⟨by omega, k1, k2⟩)), fun l hl _ l0 => num_old (by omega) ?_ l0⟩
    have := ReflJoin.pow_bound (n := m) (w := w) (by omega) k1 (by
      rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow])
    omega

/-- **An odd index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, and `m' = |bc|/|K₀|` is odd. If `m' ≥ 51`, or if `m' ≥ 41` is a prime power, then the Cayley graph has a
Hamilton cycle. -/
theorem hamilton_cycle_of_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hm : 41 ≤ orderOf (b * c) / Nat.card K₀)
    (h51 : (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 1 ∨ 51 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  obtain ⟨k1, k2⟩ := odd_nums ho hm h51
  have hL := ReflLift.col_odd H₀ za zb zc E (by rwa [hord])
  refine hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
    ((ReflLift.col_map hπ₀ hKD).1 hL) (by rw [hord]; exact k1) fun _ h6 => ?_
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h7 := many_points H₀ I₀ za zb zc E hL (by rwa [hord]) fun l h1 h2 _ h3 => by
    rw [hord] at h1 ⊢; exact k2 l h1 h2 h3
  rw [hord, ← Nat.card_congr φ] at h7
  obtain ⟨o, ho⟩ := ho
  omega

/-- **Every odd index from `47` on.** -/
theorem hamilton_cycle_of_odd_large {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hm : 47 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (by omega) ?_
  by_contra h
  push Not at h
  obtain ⟨h4, h5⟩ := h
  have h6 : ∀ m < 51, 47 ≤ m → Odd m → m.primeFactors.card ≤ 1 := by decide +kernel
  exact absurd (h6 _ h5 hm ho) (by omega)

end ReflTiny
