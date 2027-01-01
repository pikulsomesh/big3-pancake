import ReflCellsSmall.Main

/-! Without a condition on the common neighbours. -/

namespace ReflCellsSmall

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **At most two common neighbours** if `k` is not prime to `m' = |bc|/|K₀|`, for `m' = 6, 8, 10`, and for `m' = 12` if
4 divides `k`. -/
theorem col_two_of_not_coprime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (I : TheoremD.Invs a b c) (braid : a * b * a = b * a * b)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (haD : a ∉ Subgroup.closure ({b, c} : Set G))
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : ¬ IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ))
    (hm : orderOf (b * c) / Nat.card K₀ ∈ ({6, 8, 10, 12} : Finset ℕ))
    (h12 : orderOf (b * c) / Nat.card K₀ = 12 → 4 ∣ k) :
    ColCommon a (Subgroup.closure {b, c}) 2 := by
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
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
    have h4 := h12 h
    rw [h] at hq
    push_cast at hq
    omega

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀)
include ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk

/-- **Index 6**, `k` not prime to 6 (that is `k ≡ ±2`). No condition on the common neighbours. -/
theorem hamilton_cycle_of_six (hm : orderOf (b * c) / Nat.card K₀ = 6) (hco : ¬ IsCoprime k 6) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  exact hamilton_cycle_of_two_common ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
    (col_two_of_not_coprime I braid hgen hbip haD hr hrot har hK h2 hk (by rw [hm]; exact hco) (by rw [hm]; decide)
      (by omega)) (by rw [hm]; decide) (Or.inr (Or.inl hm))

/-- **Index 12**, `k ≡ ±4`. No condition on the common neighbours. -/
theorem hamilton_cycle_of_twelve (hm : orderOf (b * c) / Nat.card K₀ = 12) (h4 : 4 ∣ k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  have hco : ¬ IsCoprime k ((12 : ℕ) : ℤ) := fun h => by
    have h5 := h.isUnit_of_dvd' h4 (by norm_num)
    rw [Int.isUnit_iff] at h5; omega
  exact hamilton_cycle_of_two_common ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
    (col_two_of_not_coprime I braid hgen hbip haD hr hrot har hK h2 hk (by rw [hm]; exact hco) (by rw [hm]; decide)
      (fun _ => h4)) (by rw [hm]; decide) (Or.inr (Or.inr (Or.inl hm)))

/-- **Index 10**, `k` not prime to 10 (that is `k ≡ ±2, ±4`). No condition on the common neighbours. -/
theorem hamilton_cycle_of_ten (hm : orderOf (b * c) / Nat.card K₀ = 10) (hco : ¬ IsCoprime k 10) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  exact hamilton_cycle_of_two_common ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
    (col_two_of_not_coprime I braid hgen hbip haD hr hrot har hK h2 hk (by rw [hm]; exact hco) (by rw [hm]; decide)
      (by omega)) (by rw [hm]; decide) (Or.inr (Or.inr (Or.inr hm)))

end

end ReflCellsSmall
