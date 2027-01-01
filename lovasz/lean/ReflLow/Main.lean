import EvenFull.Lift
import ReflLow.Chain
import ReflLow.Count
import ReflLow.Few

/-! `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations, and `(rb)² ∉ K₀`: a Hamilton
cycle if `|bc|/|K₀| ≥ 7.5·10¹³`. -/

namespace ReflLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open OddOverlap (Ker least)
open EvenRefl (Fl RotN)
open Reflection (mem_of_map)
open ReflEvenCore (quot_facts normal_sub ker_form mem_rot normal_K)
open Dense (Pure Od ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **A small even turn**, if two points on a common hexagon have many common neighbours. -/
lemma exists_even_pure {G : Type u} [Group G] [Finite G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {n : ℕ}
    (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n) {L : ℕ}
    (hL : ¬ ColCommon a D L) (hm : orderOf (c * b) ≤ 14 * 10 ^ 5 * (L + 1))
    (hm0 : 75 * 10 ^ 12 ≤ orderOf (c * b)) :
    (∀ p : ℤ, Pure a b c p → Even p) ∧
      ∃ j : ℕ, 0 < j ∧ 104000 * (j + 1) ≤ orderOf (c * b) ∧ Pure a b c j := by
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have : NeZero (orderOf (c * b)) := ⟨m0.ne'⟩
  set S := ReflDense.solZ (c * b) (a * r) (orderOf (c * b)) with hS
  have hc : L < S.card := by
    by_contra h
    exact hL fun p q hpq => (EvenFull.col_sol H xa xb xc E p q hpq).trans (not_lt.1 h)
  have xx := E.xx H
  have hn : ReflDense.Sol (c * b) (a * r) (n : ℤ) := by
    have := (EvenFull.sol_pure H E (EvenFull.pure_zero H E)).neg xx
    rwa [zero_sub, neg_neg] at this
  obtain ⟨h1, e, d, d0, d1, h4⟩ := many xx (EvenFull.free_rel H xa xb xc E) rfl hm0 hn
    (S.image ZMod.val) (fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩)
    (by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]
      exact hm.trans (Nat.mul_le_mul_left _ hc))
  refine ⟨fun p hp => ?_, ?_⟩
  · have := h1 _ (EvenFull.sol_pure H E hp)
    rwa [sub_add_cancel] at this
  have q1 := Int.emod_add_mul_ediv ((e : ℤ) + n - 1) d
  have q2 := Int.emod_nonneg ((e : ℤ) + n - 1) (show (d : ℤ) ≠ 0 by exact_mod_cast d0.ne')
  have q3 := Int.emod_lt_of_pos ((e : ℤ) + n - 1) (show (0 : ℤ) < d by exact_mod_cast d0)
  set ρ := ((e : ℤ) + n - 1) % d
  set q := ((e : ℤ) + n - 1) / d
  refine ⟨(ρ + 1).toNat, by omega, by omega, ?_⟩
  have h5 := (h4 (-q)).cube xx
  unfold Dense.Pure
  rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ρ + 1)]
  rw [show (c * b) ^ (ρ + 1) * (b * a) = (c * b) ^ ((e : ℤ) + d * (-q)) * (a * r) by
    rw [E.com, E.eq, ← zpow_natCast (c * b) n]
    simp only [← mul_assoc]
    rw [← zpow_add]
    congr 3
    rw [mul_neg]; linarith]
  exact h5

/-- **Many common neighbours.** `D = ⟨b, c⟩`, `r ∈ D ∩ aDa` is a reflection of `D`, `K₀` consists of the
rotations in `D ∩ aDa`, and two points on a common hexagon have more than `L` common neighbours. -/
theorem hamilton_cycle_of_common {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    {L : ℕ} (hL : ¬ ColCommon a (Subgroup.closure {b, c}) L)
    (hLm : orderOf (b * c) / Nat.card K₀ ≤ 14 * 10 ^ 5 * (L + 1))
    (hm0 : 75 * 10 ^ 12 ≤ orderOf (b * c) / Nat.card K₀) :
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
  have hrotK : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have hnorm : K₀.Normal := normal_K H I xa xb xc hK
  have hq : 0 < Nat.card K₀ := Nat.card_pos
  obtain ⟨N, N0, hN, e⟩ := ker_form hrotK
  have hN' : orderOf (b * c) / Nat.card K₀ = N := by rw [hN, Nat.mul_div_cancel_left _ hq]
  -- `r` is not `b` modulo `K₀`
  have hrbK : r * b ∉ K₀ := fun h => haD (by
    have h4 := ((hK _).1 h).2
    have h5 : a * b * a ∈ Subgroup.closure ({b, c} : Set G) := by
      have := mul_mem (inv_mem har) h4
      rwa [show (a * r * a)⁻¹ * (a * (r * b) * a) = a⁻¹ * b * a by group,
        inv_eq_of_mul_eq_one_left I.a2] at this
    rw [braid] at h5
    have h6 := mul_mem (mul_mem H.b_mem h5) H.b_mem
    rwa [show b * (b * a * b) * b = b * b * a * (b * b) by group, I.b2, one_mul, mul_one] at h6)
  have hbcK : b * c ∉ K₀ := fun h4 => hrbK (by
    have h5 : χ (r * b) = 1 := by
      rcases Int.units_eq_one_or (χ r) with h6 | h6
      · exact absurd (mem_rot H I xa xb xc hr h6) hrot
      · rw [map_mul, h6, xb]; decide
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (mem_rot H I xa xb xc (mul_mem hr H.b_mem) h5)
    rw [← hj]; exact Subgroup.zpow_mem _ h4 j)
  -- the quotient by `K₀`
  let π₀ : G →* G ⧸ K₀ := QuotientGroup.mk' _
  have hπ₀ : Function.Surjective π₀ := QuotientGroup.mk'_surjective _
  have hk₀ : π₀.ker = K₀ := QuotientGroup.ker_mk' _
  have hK1 : ∀ x : G, π₀ x = 1 ↔ x ∈ K₀ := fun x => by rw [← MonoidHom.mem_ker, hk₀]
  obtain ⟨I₀, H₀, hKD₀, χ₀, hχ₀⟩ := quot_facts H I xa xb xc hπ₀ (by rwa [hk₀]) (by rwa [hk₀])
  have hzq : ∀ y ∈ Subgroup.zpowers (π₀ b * π₀ c), ∃ x ∈ Subgroup.zpowers (b * c), π₀ x = y := by
    intro y hy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact ⟨(b * c) ^ j, Subgroup.zpow_mem_zpowers _ _, by simp⟩
  have hrq : π₀ r ∉ Subgroup.zpowers (π₀ b * π₀ c) := fun h => by
    obtain ⟨x, hx, h1⟩ := hzq _ h
    have h4 : x⁻¹ * r ∈ K₀ := by rw [← hK1, map_mul, map_inv, h1, inv_mul_cancel]
    have := mul_mem hx (hrotK h4)
    rw [mul_inv_cancel_left] at this
    exact hrot this
  have za : χ₀ (π₀ a) = -1 := by rw [hχ₀, xa]
  have zb : χ₀ (π₀ b) = -1 := by rw [hχ₀, xb]
  have zc : χ₀ (π₀ c) = -1 := by rw [hχ₀, xc]
  obtain ⟨n, E⟩ := EvenRefl.exists_fl (r := π₀ r) H₀ I₀ za zb zc (Subgroup.mem_map_of_mem π₀ hr) hrq
    (by rw [← map_mul, ← map_mul]; exact Subgroup.mem_map_of_mem π₀ har)
    (fun h => hrbK ((hK1 _).1 (by rw [map_mul, h, ← map_mul, H.b2, map_one]))) (fun y hy h => by
      obtain ⟨x, hx, rfl⟩ := hzq y hy
      rw [← map_mul, ← map_mul] at h
      exact (hK1 x).2 ((hK x).2 ⟨hx, mem_of_map hKD₀ h⟩))
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hD : Nat.card ((Subgroup.closure {b, c}).map π₀) = 2 * orderOf (π₀ c * π₀ b) := by
    rw [H₀.D_eq, card_dihedral I₀, ← orderOf_inv (π₀ b * π₀ c), mul_inv_rev,
      inv_eq_of_mul_eq_one_left H₀.b2, inv_eq_of_mul_eq_one_left H₀.c2]
  have hcbK : ∀ j, (c * b) ^ j = ((b * c) ^ j)⁻¹ := fun j => by
    rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hord : orderOf (π₀ c * π₀ b) = N := by
    have h1 : ∀ j, (π₀ c * π₀ b) ^ j = 1 ↔ (b * c) ^ j ∈ Ker b c N := fun j => by
      rw [← map_mul, ← map_pow, hK1, hcbK, inv_mem_iff, e]
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((h1 _).2 (Subgroup.mem_zpowers _)))
      (least ⟨_, by rw [hN, mul_comm]⟩ _ ((h1 _).1 (pow_orderOf_eq_one _)))
  have hP : ∀ p : ℕ, ((c * b) ^ p * (b * a)) ^ 3 ∈ K₀ ↔ Pure (π₀ a) (π₀ b) (π₀ c) (p : ℤ) := fun p => by
    unfold Dense.Pure; rw [← hK1, zpow_natCast]; simp only [map_mul, map_pow]
  obtain ⟨h1, j, j0, j1, hj⟩ := exists_even_pure H₀ za zb zc E
    (fun h => hL (EvenFull.col_up hπ₀ hKD₀ h)) (by rw [hord, ← hN']; exact hLm) (by rw [hord, ← hN']; exact hm0)
  refine hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK (by omega) j0
    (by exact_mod_cast h1 _ hj) ((hP j).2 hj) (by rw [hN', ← hord]; exact j1) fun p o h => ?_
  exact Nat.not_even_iff_odd.2 o (by exact_mod_cast h1 _ ((hP p).1 h))

/-- **A reflection `r` with `(rb)² ∉ K₀`.** `D = ⟨b, c⟩`, `r ∈ D ∩ aDa` is a reflection of `D`, `K₀` consists of
the rotations in `D ∩ aDa`, and `|bc|/|K₀| ≥ 7.5·10¹³`: then the Cayley graph has a Hamilton cycle. The order
`|bc|` may be even or odd. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm : 75 * 10 ^ 12 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hL : ColCommon a (Subgroup.closure {b, c}) (orderOf (b * c) / Nat.card K₀ / (14 * 10 ^ 5))
  · exact hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm (Nat.mul_div_le _ _)
  · exact hamilton_cycle_of_common ha hb hc hab hac hbc hgen h3 hr hrot har hK hL
      (Nat.lt_mul_div_succ _ (by positivity)).le hm

end ReflLow
