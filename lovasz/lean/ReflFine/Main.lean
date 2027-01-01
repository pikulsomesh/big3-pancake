import ReflFine.Tree
import ReflMap.Main
import ReflTop.Count
import ReflDense.Few
import ReflDense.Main

/-! Hamilton cycles, if `D ∩ aDa = {1, r}` for a reflection `r` with `(rb)² ≠ 1`, where `D = ⟨b, c⟩`. -/

namespace ReflFine

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflMap
open Dense (ColCommon)
open ReflDense (Sol solZ)
open Reflection (Fl exists_fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **One reflection.** `D = ⟨b, c⟩`, `r` is a reflection of `D` with `D ∩ aDa = {1, r}` and `(rb)² ≠ 1`. Points
on a common hexagon have at most `L` common neighbours, and `m = |bc|` is at least `85`, `18L + 21` and
`L² + 8L + 32`. Then there is a Hamilton cycle. The number `m` may be odd or even. -/
theorem hamilton_cycle_of_few {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (h85 : 85 ≤ orderOf (b * c)) (h18 : 18 * L + 21 ≤ orderOf (b * c))
    (hQ : L * L + 8 * L + 32 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have ho : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hD : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (c * b) := by rw [card_dihedral I, ho]
  rw [ho] at h85 h18 hQ
  obtain ⟨n, E⟩ := exists_fl H I xa xb xc hr hrot har hfree h2
  obtain ⟨g, i, neg, R, -⟩ := exists_ring' H xa xb xc E
  obtain ⟨col, k1, k2⟩ := one_cycle H I xa xb xc E R hL hD h85 h18 hQ hv
  exact I.hamiltonian k1 k2

/-- **One reflection, odd order.** `D = ⟨b, c⟩`, `r` is a reflection of `D` with `D ∩ aDa = {1, r}` and
`(rb)² ≠ 1`. If `m = |bc|` is odd, `ω` is the number of primes that divide `m`, and `m` is at least `85`,
`18·2^ω + 21` and `4^ω + 8·2^ω + 32`, then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_odd_primes {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) (ho : Odd (orderOf (b * c))) (h85 : 85 ≤ orderOf (b * c))
    (h18 : 18 * 2 ^ (orderOf (b * c)).primeFactors.card + 21 ≤ orderOf (b * c))
    (hm : 4 ^ (orderOf (b * c)).primeFactors.card + 8 * 2 ^ (orderOf (b * c)).primeFactors.card + 32 ≤
      orderOf (b * c)) :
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
  have ho' : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  obtain ⟨n, E⟩ := exists_fl H I xa xb xc hr hrot har hfree h2
  haveI : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  set L := (solZ (c * b) (a * r) (orderOf (c * b))).card with hLdef
  have hL : ColCommon a (Subgroup.closure {b, c}) L := ReflDense.col_sol H xa xb xc E
  have hle : L ≤ 2 ^ (orderOf (b * c)).primeFactors.card := by
    rw [ho']
    refine card_sol_odd (E.xx H) (fun z w h => ?_) rfl (by rwa [← ho'])
    have h1 := E.conj_a H z
    rw [h] at h1
    have h2 := E.rot H xa xb xc (-z) (by
      rw [← h1]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.c_mem H.b_mem) _)
    rwa [zpow_neg, inv_eq_one] at h2
  have h4 : (4 : ℕ) ^ (orderOf (b * c)).primeFactors.card =
      2 ^ (orderOf (b * c)).primeFactors.card * 2 ^ (orderOf (b * c)).primeFactors.card := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at hm
  have hLL := Nat.mul_le_mul hle hle
  exact hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL h85 (by omega) (by omega)

/-- Three primes divide an odd number below `165` only if it is `105`. -/
lemma three_primes {m : ℕ} (ho : Odd m) (hm : m < 165) (h : m.primeFactors.card = 3) : m = 105 := by
  have m0 : 0 < m := ho.pos
  have hp : ∀ p ∈ m.primeFactors, p.Prime ∧ 3 ≤ p ∧ ¬ 2 ∣ p := fun p hp => by
    have h1 := Nat.prime_of_mem_primeFactors hp
    have h2 : ¬ 2 ∣ p := fun h => (Nat.not_even_iff_odd.2 ho)
      (even_iff_two_dvd.2 (h.trans (Nat.dvd_of_mem_primeFactors hp)))
    have := h1.two_le
    exact ⟨h1, by omega, h2⟩
  have h4 : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  have h5 := Nat.le_of_dvd m0 h4
  by_cases hs : m.primeFactors ⊆ {3, 5, 7}
  · have e := Finset.eq_of_subset_of_card_le hs (by rw [h]; decide)
    rw [e, show ∏ p ∈ ({3, 5, 7} : Finset ℕ), p = 105 by decide] at h4
    obtain ⟨k, hk⟩ := h4
    have := ho.pos
    omega
  · exfalso
    obtain ⟨p, h1, h2⟩ := Finset.not_subset.1 hs
    obtain ⟨p1, p2, p3⟩ := hp p h1
    have p4 : 11 ≤ p := by
      by_contra h6
      have h7 : p < 11 := by omega
      interval_cases p <;> first | exact h2 (by decide) | exact p3 (by decide) | exact absurd p1 (by norm_num)
    have h6 : (m.primeFactors.erase p).card = 2 := by rw [Finset.card_erase_of_mem h1, h]
    obtain ⟨q, q', hq, e⟩ := Finset.card_eq_two.1 h6
    have k1 := hp q (Finset.mem_of_mem_erase (by rw [e]; simp))
    have k2 := hp q' (Finset.mem_of_mem_erase (by rw [e]; simp))
    rw [← Finset.mul_prod_erase _ _ h1, e, Finset.prod_pair hq] at h5
    have h7 : 15 ≤ q * q' := by
      rcases (by omega : 5 ≤ q ∨ 5 ≤ q') with h8 | h8
      · exact Nat.mul_le_mul h8 k2.2.1
      · exact Nat.mul_le_mul k1.2.1 h8
    have := Nat.mul_le_mul p4 h7
    omega

/-- The conditions hold for every odd number from `93` on, except `105`. -/
lemma odd_primes {m : ℕ} (ho : Odd m) (hm : 93 ≤ m) (h105 : m ≠ 105) :
    18 * 2 ^ m.primeFactors.card + 21 ≤ m ∧
      2 ^ m.primeFactors.card * 2 ^ m.primeFactors.card + 8 * 2 ^ m.primeFactors.card + 32 ≤ m := by
  have h6 := three_primes ho
  set w := m.primeFactors.card with hw
  rcases (by omega : w ≤ 2 ∨ w = 3 ∨ 4 ≤ w) with h | h | h
  · interval_cases w <;> constructor <;> omega
  · have : 165 ≤ m := by
      by_contra h7
      exact h105 (h6 (by omega) h)
    rw [h]; constructor <;> omega
  have h2 : 2 ∉ m.primeFactors := fun h => by
    have := Nat.dvd_of_mem_primeFactors h
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 this)
  have h3 := ReflTop.pow_le_prod (P := insert 2 m.primeFactors) (fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    exacts [Nat.prime_two, Nat.prime_of_mem_primeFactors hp])
  rw [Finset.card_insert_of_notMem h2, Finset.prod_insert h2, ← hw] at h3
  have h4 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  obtain ⟨t, ht⟩ : ∃ t, w = 4 + t := ⟨w - 4, by omega⟩
  rw [ht] at h3 ⊢
  have h6 : 15 ^ (4 + t + 1) = 15 ^ 5 * 15 ^ t := by rw [pow_add, pow_add]; ring
  rw [h6] at h3
  have h7 : 1001 * 15 ^ t ≤ m := by omega
  have h8 : 4 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
  have h9 : 2 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by norm_num) _
  have h10 : 2 ^ (4 + t) * 2 ^ (4 + t) = 256 * 4 ^ t := by
    rw [pow_add, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring
  have h11 : 2 ^ (4 + t) = 16 * 2 ^ t := by rw [pow_add]; norm_num
  have h12 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rw [h10, h11]
  constructor <;> omega

/-- **One reflection, odd order, explicit bound.** `D = ⟨b, c⟩`, `r` is a reflection of `D` with
`D ∩ aDa = {1, r}` and `(rb)² ≠ 1`, and `|bc|` is odd, at least `93` and not `105`. Then the Cayley graph has a Hamilton
cycle. -/
theorem hamilton_cycle_of_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) (ho : Odd (orderOf (b * c))) (hm : 93 ≤ orderOf (b * c))
    (h105 : orderOf (b * c) ≠ 105) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨k1, k2⟩ := odd_primes ho hm h105
  refine hamilton_cycle_of_odd_primes ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 ho (by omega) k1 ?_
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

end ReflFine
