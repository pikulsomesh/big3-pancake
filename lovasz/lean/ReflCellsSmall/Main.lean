import ReflCellsEven.Main
import ReflCellsSmall.Inst
import ReflCellsSmall.TInst
import ReflCellsSmall.UInst
import ReflCellsSmall.Col
import ReflCellsEven.EInst
import ReflCellsEven.ELift
import ReflCellsEven.TInst
import ReflCells.Main3
import ReflEvenCubic.Main

/-! `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`,
`m' = |bc|/|K₀|` is even and `r = (cb)ᵏ b` modulo `K₀`, where `k` need not be prime to `m'`. -/

namespace ReflCellsSmall

open ReflCellsEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **Index 6, 10, 12, or even and at least 14.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its
subgroup of rotations, `(rb)² ∉ K₀`, `m' = |bc|/|K₀|` is even, at least 6 and not 8, and two points on a common hexagon
have at most two common neighbours. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_two_common {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hL : ColCommon a (Subgroup.closure {b, c}) 2)
    (he : Even (orderOf (b * c) / Nat.card K₀))
    (h18 : 14 ≤ orderOf (b * c) / Nat.card K₀ ∨ orderOf (b * c) / Nat.card K₀ = 6 ∨ orderOf (b * c) / Nat.card K₀ = 12 ∨
      orderOf (b * c) / Nat.card K₀ = 10) :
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
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h8 := ReflEvenCubic.v_ge3 H₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL)
  rw [hord, ← Nat.card_congr φ] at h8
  generalize hm : orderOf (b * c) / Nat.card K₀ = m at *
  obtain ⟨o, ho⟩ := id he
  -- `r` as a power of `cb` times `b`
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ := by
    refine ⟨n', ?_⟩
    have h4 : QuotientGroup.mk' K₀ (r * ((c * b) ^ (n' : ℤ) * b)) = 1 := by
      rw [map_mul, map_mul, map_zpow, map_mul, zpow_natCast, ← E.eq]; exact E.sq
    exact (QuotientGroup.eq_one_iff _).1 h4
  have hpow : ∀ j : ℤ, (c * b) ^ ((m : ℤ) * j) ∈ K₀ := by
    intro j
    have h9 : (c * b : G) ^ (m : ℤ) ∈ K₀ := by
      have h10 : (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ m = 1 := by
        rw [← hord]; exact pow_orderOf_eq_one _
      rw [← map_mul, ← map_pow] at h10
      have h11 : (c * b : G) ^ m ∈ K₀ := (QuotientGroup.eq_one_iff _).1 h10
      rw [zpow_natCast]; exact h11
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h9 j
  have hk' : ∀ j : ℤ, r * ((c * b) ^ (k₀ + (m : ℤ) * j) * b) ∈ K₀ := by
    intro j
    have e : r * ((c * b) ^ (k₀ + (m : ℤ) * j) * b) = r * ((c * b) ^ k₀ * b) * (b * (c * b) ^ ((m : ℤ) * j) * b⁻¹) := by
      rw [zpow_add, inv_eq_of_mul_eq_one_left H.b2]
      simp only [mul_assoc]
      rw [← mul_assoc b b, H.b2, one_mul]
    rw [e]
    exact mul_mem hk₀ (hn.conj_mem _ (hpow j) _)
  -- twice the turn is not a multiple of `m`
  have hnz : ∀ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ → ¬ (m : ℤ) ∣ 2 * k := by
    rintro k hk ⟨j, hj⟩
    refine h2 ((QuotientGroup.eq_one_iff _).1 ?_)
    have h4 : QuotientGroup.mk' K₀ r * QuotientGroup.mk' K₀ ((c * b) ^ k * b) = 1 := by
      rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).2 hk
    have h5 := mul_left_cancel (h4.trans E.sq.symm)
    have h6 : QuotientGroup.mk' K₀ ((c * b) ^ (2 * k)) = 1 := by
      rw [hj]; exact (QuotientGroup.eq_one_iff _).2 (hpow j)
    change QuotientGroup.mk' K₀ ((r * b) ^ 2) = 1
    rw [map_pow, map_mul, ← h5, ← map_mul, mul_assoc, H.b2, mul_one, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm k]
    exact h6
  obtain ⟨k, hk, hkm⟩ : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 2 * |k| < m := by
    have m0 : (0 : ℤ) < m := by omega
    have h4 := Int.emod_nonneg k₀ m0.ne'
    have h5 := Int.emod_lt_of_pos k₀ m0
    have h6 := Int.emod_add_mul_ediv k₀ m
    have e1 : k₀ + (m : ℤ) * (-(k₀ / m)) = k₀ % m := by linear_combination -h6
    have e2 : k₀ + (m : ℤ) * (-(k₀ / m) - 1) = k₀ % m - m := by linear_combination -h6
    have a1 := hk' (-(k₀ / m))
    have a2 := hk' (-(k₀ / m) - 1)
    rw [e1] at a1
    rw [e2] at a2
    have h7 := hnz _ a1
    have h8 : 2 * (k₀ % m) ≠ m := fun h => h7 (by rw [h])
    by_cases h9 : 2 * (k₀ % m) < m
    · exact ⟨_, a1, by rw [abs_of_nonneg h4]; exact h9⟩
    · exact ⟨_, a2, by rw [abs_of_nonpos (by omega)]; omega⟩
  have m6 : 6 ≤ m := by omega
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, |k| = κ := ⟨k.natAbs, Int.abs_eq_natAbs k⟩
  have κ0 : 0 < κ := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · rw [h, Nat.cast_zero, abs_eq_zero] at hκ
      exact absurd (by rw [hκ]; simp) (hnz k hk)
    · exact h
  have hκm : 2 * κ < m := by rw [hκ] at hkm; exact_mod_cast hkm
  have hgc : Nat.gcd κ m ∣ κ := Nat.gcd_dvd_left _ _
  by_cases hco : Nat.gcd κ m = 1
  · refine ReflEvenCubic.hamilton_cycle_of_even_two ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by rw [hm]; exact he) hL hk ?_
    rw [hm, Int.isCoprime_iff_gcd_eq_one]
    have e : k.natAbs = κ := by have := Int.natCast_natAbs k; omega
    change Nat.gcd k.natAbs m = 1
    rw [e]; exact hco
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL (κ := κ) ⟨hk, hκ⟩ (by rw [hm]; exact hκm)
    (by have := min_le_left 2 (κ - 1); omega) (fun _ _ => by omega) ?_
  intro Q _ _ a' b' c' D' χ' r' n₁ g i neg H I xa xb xc E R hL hD hord' hi hneg hv
  rw [hm] at hord'
  have hgn : Nat.gcd n₁ m = Nat.gcd κ m := by
    have h10 := ReflCubic.turn_eq H xb xc E R
    rw [hi, hord'] at h10
    rcases h10 with h | h
    · rw [h]
    · rw [← h, Nat.gcd_self_add_right, Nat.gcd_add_self_right, Nat.gcd_comm]
  obtain ⟨μ, hμ⟩ : Nat.gcd n₁ m ∣ m := Nat.gcd_dvd_right _ _
  have g0 : 0 < Nat.gcd n₁ m := Nat.gcd_pos_of_pos_right _ (by omega)
  obtain ⟨t, ht⟩ : Nat.gcd n₁ m ∣ κ := hgn ▸ hgc
  have t0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ht; omega
  have tμ : 2 * t < μ := by
    by_contra h
    have h11 : Nat.gcd n₁ m * μ ≤ Nat.gcd n₁ m * (2 * t) := Nat.mul_le_mul_left _ (by omega)
    have h12 : Nat.gcd n₁ m * (2 * t) = 2 * κ := by rw [ht]; ring
    omega
  have g2 : 2 ≤ Nat.gcd n₁ m := by
    have h1 : Nat.gcd n₁ m ≠ 1 := fun h => hco (hgn ▸ h)
    omega
  by_cases h4 : 4 ≤ μ ∧ ¬ 14 ≤ m
  · obtain ⟨h4, h14⟩ := h4
    have a1 : Nat.gcd n₁ m * 4 ≤ Nat.gcd n₁ m * μ := Nat.mul_le_mul_left _ h4
    rcases h18 with h18 | h18 | m12 | m10
    · omega
    · omega
    swap
    · exact U.tree_ten H I xa xb xc E R hL hD (μ := μ) (κ := κ) (by rw [hord']; exact hμ) hi h4 (by rw [hord', m10])
        (by rw [hord']; exact he) (by rw [hord']; exact g2) (by rw [hord']; exact hκm) hv
    have a2 : Nat.gcd n₁ m ≤ 3 := by omega
    have a3 : κ ≤ Nat.gcd n₁ m := by
      rw [hgn, m12]
      rw [m12] at hκm hco hgn
      rw [m12, hgn] at a2
      have : κ < 6 := by omega
      interval_cases κ <;> revert hco a2 <;> decide
    exact T.tree_twelve H I xa xb xc E R hL hD (μ := μ) (κ := κ) (by rw [hord']; exact hμ) hi h4 (by rw [hord', m12])
      (by rw [hord']; exact he) (by rw [hord']; exact g2) (by rw [hord']; exact hκm) (by rw [hord']; exact a3) hv
  have h14 : 4 ≤ μ → 14 ≤ m := fun h => by omega
  by_cases h4 : 4 ≤ μ
  · refine tree_e H I xa xb xc E R hL hD (μ := μ) (κ := κ) (by rw [hord']; exact hμ) hi h4 (by rw [hord']; exact h14 h4)
      (by rw [hord']; exact he)
      (fun _ => by rw [hord']; exact g2) (by rw [hord']; exact hκm) (fun h => ?_) hv
    have : t = 1 := by omega
    rw [hord', ht, this, mul_one]
  · have h5 : μ = 3 := by omega
    have h6 : t = 1 := by omega
    rw [h6, mul_one] at ht
    rw [h5, ← ht] at hμ
    have hκn : κ ∣ n₁ := ht ▸ Nat.gcd_dvd_left _ _
    rcases (by omega : κ = 2 ∨ κ = 4 ∨ 5 ≤ κ) with rfl | rfl | h7
    · exact tree_two H I xa xb xc E R hL hD (by rw [hord']; omega) hκn hi hv
    · exact tree_four H I xa xb xc E R hL hD (by rw [hord']; omega) hκn hi hv
    exact ReflCells.tree_ge H I xa xb xc E R hL hD (m := κ) (by omega) (by rw [hord']; omega) (ht ▸ Nat.gcd_dvd_left _ _) hi hv

end ReflCellsSmall
