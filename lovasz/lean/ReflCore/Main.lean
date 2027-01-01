import ReflCore.Tree
import ReflCore.Kinds
import ReflBlow.One
import ReflBlow.Main

/-! Hamilton cycles, if `D ∩ aDa = {1, r}` for a reflection `r` with `(rb)² ≠ 1`, where `D = ⟨b, c⟩`, for `|bc|` even
or odd. -/

namespace ReflCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflMap
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open Reflection (Fl exists_fl)
open ReflTop (exists_pure lift_exp)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **No commuting conjugates.** `D ∩ aDa = {1, r}` for a reflection `r` of `D = ⟨b, c⟩` with `(rb)² ≠ 1`,
and a power `x` of `bc` commutes with `axa` only if `x = 1`. If `m = |bc|` is at least `165`, then the Cayley graph has
a Hamilton cycle. For smaller `m` the three inequalities suffice, where `kinds m` is the number of odd primes dividing
`m`, plus one if `4 ∣ m`. -/
theorem hamilton_cycle_of_no_commuting' {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
    (hcom : ∀ x ∈ Subgroup.zpowers (b * c), Commute (a * x * a) x → x = 1)
    (h85 : 85 ≤ orderOf (b * c)) (h18 : 18 * 2 ^ kinds (orderOf (b * c)) + 21 ≤ orderOf (b * c))
    (hm : 4 ^ kinds (orderOf (b * c)) + 8 * 2 ^ kinds (orderOf (b * c)) + 32 ≤ orderOf (b * c)) :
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
  have : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  set S := solZ (c * b) (a * r) (orderOf (c * b)) with hS
  have hL : ColCommon a (Subgroup.closure {b, c}) S.card := ReflDense.col_sol H xa xb xc E
  have hz : ∀ j : ℤ, (c * b) ^ j ∈ Subgroup.zpowers (b * c) := fun j => by
    refine Subgroup.zpow_mem _ ?_ j
    rw [show c * b = (b * c)⁻¹ by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have xx := E.xx H
  have hle : S.card ≤ 2 ^ kinds (orderOf (b * c)) := by
    rw [ho']
    rcases S.eq_empty_or_nonempty with h0 | ⟨z, hz0⟩
    · rw [h0]; simp
    have hn : Sol (c * b) (a * r) (z.val : ℤ) := (Finset.mem_filter.1 hz0).2
    have := card_le xx (fun h => haD (by
        rw [mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_left E.sq] at h; rw [h]; exact E.mem)) rfl (by omega) hn
      (fun d c1 => by
        have e1 : (a * r * (c * b) * (a * r)) ^ d = a * r * (c * b) ^ d * (a * r) :=
          (ReflDense.conj_pow xx _).symm
        have e2 := E.conj_a H d
        rw [e1, e2] at c1
        have e3 := hcom _ (hz (-d)) (by have := c1.inv_right; rwa [← zpow_neg] at this)
        rwa [zpow_neg, inv_eq_one] at e3) (S.image ZMod.val) fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
    rwa [Finset.card_image_of_injective _ (ZMod.val_injective _)] at this
  have h4 : (4 : ℕ) ^ kinds (orderOf (b * c)) = 2 ^ kinds (orderOf (b * c)) * 2 ^ kinds (orderOf (b * c)) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at hm
  have hLL := Nat.mul_le_mul hle hle
  exact ReflFine.hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL h85 (by omega) (by omega)

/-- **No commuting conjugates, explicit bound.** As before, for `|bc| ≥ 165`, even or odd. -/
theorem hamilton_cycle_of_no_commuting {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
    (hcom : ∀ x ∈ Subgroup.zpowers (b * c), Commute (a * x * a) x → x = 1)
    (hm : 165 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨k1, k2⟩ := kinds_big hm rfl
  refine hamilton_cycle_of_no_commuting' ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hcom (by omega) k1 ?_
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

/-- **`r` not too far from `b`.** `D ∩ aDa = {1, r}` for a reflection `r = (cb)ᵏ b` of `D = ⟨b, c⟩` with
`(rb)² ≠ 1`, and points on a common hexagon have at most `L` common neighbours. Put `m = |bc|`. If `m ≥ 1000`,
`20L + 21 ≤ m` and `2|k| + 3L + 33 ≤ m`, then the Cayley graph has a Hamilton cycle. Nothing is asked of `L²`. -/
theorem hamilton_cycle_of_wide {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm : 1000 ≤ orderOf (b * c)) (h20 : 20 * L + 21 ≤ orderOf (b * c))
    (h : ∃ k : ℤ, r = (c * b) ^ k * b ∧ 2 * |k| + 3 * L + 33 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h28 : L < 28
  · refine ReflFine.hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL (by omega) (by omega) ?_
    have : L * L ≤ 27 * 27 := Nat.mul_le_mul (by omega) (by omega)
    omega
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
  rw [ho] at hm h20 h
  obtain ⟨n, E⟩ := exists_fl H I xa xb xc hr hrot har hfree h2
  obtain ⟨g, i, neg, R, hi⟩ := exists_ring' H xa xb xc E
  obtain ⟨col, k1, k2⟩ := one_cycle H I xa xb xc E R hL hD hm (by omega) h20 (by
    obtain ⟨k, k1, k2⟩ := h
    have e1 : (c * b) ^ (n : ℤ) = (c * b) ^ k := by
      rw [zpow_natCast]; exact mul_right_cancel (E.eq.symm.trans k1)
    have e2 : (orderOf (c * b) : ℤ) ∣ k - n := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, e1, mul_inv_cancel]
    have w := R.wide 0
    have := (lift_exp E.nm e2).1
    omega) hv
  exact I.hamiltonian k1 k2

end ReflCore
