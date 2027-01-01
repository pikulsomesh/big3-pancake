import EvenFull.Lift
import ReflTop.Main
import ReflSharp.Near
import ReflSharp.Chain
import ReflEv.Count
import ReflSharp.OddTurn
import ReflSharp.EvTurn

/-! `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations, and `(rb)² ∉ K₀`. Put
`m' = |bc|/|K₀| ≥ 10⁶` and let `q` be the number of odd primes dividing `m'`, plus one if `4 ∣ m'`. There is a
Hamilton cycle if `m' ≥ 83420·2^q + 24080` and `|K₀|` is odd, and for any `K₀` if `m' ≥ 232800·2^q + 3200`. -/

namespace ReflEv

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open OddOverlap (Ker least)
open EvenRefl (Fl RotN)
open Reflection (mem_of_map)
open ReflEvenCore (quot_facts normal_sub ker_form mem_rot normal_K)
open Dense (Pure Od ColCommon)
open TheoremD hiding Good Good.const Good.connected
open ReflSharp (hamilton_cycle_of_even_turn hamilton_cycle_of_odd_turn hamilton_cycle_of_near_reflection
  hamilton_cycle_of_even_pure)
open ReflTop (exists_pure lift_exp SolK solK_iff)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- If `|K₀|` is odd, every turn is odd. -/
theorem odd_turn {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c r : G}
    (H : Pts a b c (Subgroup.closure {b, c})) (I : Invs a b c) {χ : G →* ℤˣ}
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (ho : Odd (Nat.card K₀)) {ρ : G} (hρ : ρ ∈ Subgroup.closure {b, c}) (h : r * ρ ∈ K₀) :
    Odd (orderOf (a * ρ * (a * ρ))) := by
  have h1 : a * ρ * a ∈ Subgroup.closure ({b, c} : Set G) := by
    have := mul_mem (inv_mem har) ((hK _).1 h).2
    rwa [show (a * r * a)⁻¹ * (a * (r * ρ) * a) = a⁻¹ * ρ * a by group,
      inv_eq_of_mul_eq_one_left I.a2] at this
  have h2 : a * ρ * (a * ρ) ∈ K₀ := by
    refine (hK _).2 ⟨mem_rot H I xa xb xc ?_ ?_, ?_⟩
    · rw [← mul_assoc]; exact mul_mem h1 hρ
    · rw [map_mul]; exact Int.units_mul_self _
    · rw [show a * (a * ρ * (a * ρ)) * a = (a * a) * (ρ * (a * ρ * a)) by group, I.a2, one_mul]
      exact mul_mem hρ h1
  rw [← Subgroup.orderOf_mk _ h2]
  exact ho.of_dvd_nat (orderOf_dvd_natCard _)

/-- **Few solutions.** `D = ⟨b, c⟩`; `r ∈ D ∩ aDa` is a reflection and `(rb)² ∉ K₀`. Points on a common
hexagon have at most `L` common neighbours, and there are at most `J` solutions `e` with `|e| < |M|`, where
`(cb)^M b` is the shortest lift of `r`. -/
theorem hamilton_cycle_of_few {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L J K m' : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm' : orderOf (b * c) / Nat.card K₀ = m')
    (hJ : ∀ M : ℤ, 2 * |M| < (m' : ℤ) → r * ((c * b) ^ M * b) ∈ K₀ →
      ((Finset.Ioo (-|M|) |M|).filter fun e => SolK a b c r K₀ e).card ≤ J ∧ 4 * (|M| * L) ≤ (K * m' : ℤ))
    (hm6 : 1000000 ≤ m') (hmJ : 744 * J + 24080 ≤ m')
    (hmJ' : Odd (Nat.card K₀) ∨ 2400 * J + 3200 ≤ m') (hmL : 21 * L ≤ m') (hmK : 400 * K ≤ m')
    (hm3 : 700 * J + 160 * L + 24080 ≤ m' ∨ ∀ M : ℤ, 2 * |M| < (m' : ℤ) → r * ((c * b) ^ M * b) ∈ K₀ → 400 * |M| ≤ 90 * m')
    (hk : ∃ k : ℤ, 2 * |k| < (m' : ℤ) ∧ r * ((c * b) ^ k * b) ∈ K₀)
    (hodd : Odd (Nat.card K₀) → ∀ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ →
      Odd (orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b))))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hev : ∀ k : ℤ, 2 * |k| < (m' : ℤ) → r * ((c * b) ^ k * b) ∈ K₀ →
      Even (orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b))))
  · refine hmJ'.elim (fun ho => ?_) fun hmJ' => ?_
    · obtain ⟨k, k1, k2⟩ := hk
      exact absurd (hev k k1 k2) (Nat.not_even_iff_odd.2 (hodd ho k k2))
    exact hamilton_cycle_of_even_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm' hJ (by omega) (by omega) (Or.inr hmJ')
      (by omega) hmK hev
  · push Not at hev
    obtain ⟨k, h4, h5, h6⟩ := hev
    exact hamilton_cycle_of_odd_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm'
      (fun M h7 h8 => (hJ M h7 h8).1) hm6 (by omega) hmL hm3 ⟨k, h4, h5, by simpa using h6⟩

set_option maxHeartbeats 800000 in
/-- **A reflection `r` with `(rb)² ∉ K₀`.** `D = ⟨b, c⟩`, `r ∈ D ∩ aDa` is a reflection of `D`, `K₀` consists of
the rotations in `D ∩ aDa`, `m' = |bc|/|K₀| ≥ 10⁶`, and `q = kinds m'` is the number of odd primes dividing `m'`,
plus one if `4 ∣ m'`. If `m' ≥ 83420·2^q + 24080`, and `|K₀|` is odd or `m' ≥ 232800·2^q + 3200`, then the Cayley
graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm6 : 1000000 ≤ orderOf (b * c) / Nat.card K₀)
    (hm : 83420 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 24080 ≤ orderOf (b * c) / Nat.card K₀)
    (hm2 : Odd (Nat.card K₀) ∨
      232800 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 3200 ≤ orderOf (b * c) / Nat.card K₀) :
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
  rw [hN'] at hm hm2 hm6
  have hnm := E.nm
  rw [hord] at hnm
  -- the exponents of the lifts of `r`
  have hlift : ∀ M : ℤ, r * ((c * b) ^ M * b) ∈ K₀ → (N : ℤ) ∣ M - n := fun M h => by
    have h4 := (hK1 _).2 h
    rw [map_mul, map_mul, map_zpow, map_mul] at h4
    have h5 : (π₀ c * π₀ b) ^ M * π₀ b = (π₀ c * π₀ b) ^ n * π₀ b := by
      rw [← E.eq]
      exact mul_left_cancel (h4.trans E.sq.symm)
    rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_right_cancel h5, zpow_natCast, mul_inv_cancel]
  -- the solutions
  have xx := E.xx H₀
  have : NeZero (orderOf (π₀ c * π₀ b)) := ⟨by omega⟩
  set S := ReflDense.solZ (π₀ c * π₀ b) (π₀ a * π₀ r) (orderOf (π₀ c * π₀ b)) with hS
  have hL : ColCommon a (Subgroup.closure {b, c}) S.card :=
    EvenFull.col_up hπ₀ hKD₀ (EvenFull.col_sol H₀ za zb zc E)
  have memS : ∀ e : ℤ, ReflDense.Sol (π₀ c * π₀ b) (π₀ a * π₀ r) e →
      ((e : ZMod (orderOf (π₀ c * π₀ b)))) ∈ S := fun e he => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hv : (π₀ c * π₀ b) ^ (((e : ZMod (orderOf (π₀ c * π₀ b))).val : ℕ) : ℤ) = (π₀ c * π₀ b) ^ e := by
      rw [ZMod.val_intCast, zpow_mod_orderOf]
    unfold ReflDense.Sol
    rw [zpow_neg, hv, ← zpow_neg]; exact he
  have hn : ReflDense.Sol (π₀ c * π₀ b) (π₀ a * π₀ r) (n : ℤ) := by
    have := (EvenFull.sol_pure H₀ E (EvenFull.pure_zero H₀ E)).neg xx
    rwa [zero_sub, neg_neg] at this
  have hF : ∀ e ∈ S.image ZMod.val, e < N ∧ ReflDense.Sol (π₀ c * π₀ b) (π₀ a * π₀ r) (e : ℤ) := fun e he => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact ⟨hord ▸ ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
  have cF : (S.image ZMod.val).card = S.card := Finset.card_image_of_injective _ (ZMod.val_injective _)
  have hodd : Odd (Nat.card K₀) → ∀ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ →
      Odd (orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b)))) := fun ho k hk =>
    odd_turn H I xa xb xc har hK ho
      (mul_mem (Subgroup.zpow_mem _ (mul_mem H.c_mem H.b_mem) k) H.b_mem) hk
  have hk : ∃ k : ℤ, 2 * |k| < (N : ℤ) ∧ r * ((c * b) ^ k * b) ∈ K₀ := by
    have k1 : r * ((c * b) ^ (n : ℤ) * b) ∈ K₀ := by
      rw [← hK1, map_mul, map_mul, map_zpow, map_mul, zpow_natCast, ← E.eq]; exact E.sq
    have k0 : (π₀ c * π₀ b) ^ (N : ℤ) = 1 := by rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
    have k2 : r * ((c * b) ^ ((n : ℤ) - N) * b) ∈ K₀ := by
      rw [← hK1, map_mul, map_mul, map_zpow, map_mul, zpow_sub, k0, inv_one, mul_one, zpow_natCast,
        ← E.eq]; exact E.sq
    have k3 : 2 * n ≠ N := fun h => h2 (by
      rw [← hK1, map_pow, map_mul, E.eq, mul_assoc, H₀.b2, mul_one, ← pow_mul, mul_comm n, h,
        ← zpow_natCast, k0])
    rcases lt_or_gt_of_ne k3 with h | h
    · exact ⟨n, by rw [abs_of_nonneg (by omega)]; omega, k1⟩
    · exact ⟨n - N, by rw [abs_of_nonpos (by omega)]; omega, k2⟩
  by_cases hs : 860 * S.card + 24080 ≤ N ∧ (Odd (Nat.card K₀) ∨ 2400 * S.card + 3200 ≤ N)
  · refine hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (J := S.card)
      (K := 2 * S.card) hL hN' (fun M hM _ => ⟨?_, ?_⟩) hm6 (by omega) hs.2 (by omega) (by omega)
      (Or.inl (by omega)) hk hodd
    · refine Finset.card_le_card_of_injOn (fun e : ℤ => (e : ZMod (orderOf (π₀ c * π₀ b)))) (fun e he => ?_)
        fun e he f hf h => ?_
      · exact memS e ((solK_iff hK1).2 (Finset.mem_filter.1 he).2)
      · have a1 := Finset.mem_Ioo.1 (Finset.mem_filter.1 he).1
        have a2 := Finset.mem_Ioo.1 (Finset.mem_filter.1 hf).1
        have h4 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
        rw [hord] at h4
        have := Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.2 ⟨by omega, by omega⟩)
        omega
    · push_cast
      have : 2 * |M| * S.card ≤ (N : ℤ) * S.card := mul_le_mul_of_nonneg_right hM.le (by positivity)
      linarith
  -- many solutions
  set W := 2 ^ kinds N with hW
  have hsW : 97 * W < S.card := by
    by_contra h
    exact hs ⟨by omega, hm2.imp id fun _ => by omega⟩
  obtain ⟨p1, ⟨e₀, d, d0, d1, hd⟩, w, τ, w1, cnt⟩ := many xx (EvenFull.free_rel H₀ za zb zc E) hord hm6 hn
    (S.image ZMod.val) hF (by rw [cF]; omega)
  rw [← hW] at w1
  have hev : ∀ p : ℤ, Pure (π₀ a) (π₀ b) (π₀ c) p → Even p := fun p hp => by
    have := p1 _ (EvenFull.sol_pure H₀ E hp)
    rwa [sub_add_cancel] at this
  -- `r` is close to `b`
  by_cases hs1 : 104 * min n (N - n) ≤ N
  · refine hamilton_cycle_of_near_reflection ha hb hc hab hac hbc hgen h3 hK (n := n)
      (mem_of_map hKD₀ ?_) (fun h => ?_) (by omega) (by omega) (by rw [hN']; exact hs1)
    · have e1 : π₀ ((c * b) ^ n * b) = π₀ r := by rw [E.eq]; simp
      rw [map_mul, map_mul, e1, ← map_mul, ← map_mul]
      exact Subgroup.mem_map_of_mem π₀ har
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h
      have := congrArg χ hj
      simp [xb, xc] at this
  -- the smallest turn
  have hex : ∃ j : ℕ, 0 < j ∧ Pure (π₀ a) (π₀ b) (π₀ c) j := by
    obtain ⟨j, j0, -, hj⟩ := exists_pure H₀ E d0 hd; exact ⟨j, j0, hj⟩
  obtain ⟨j0, hj⟩ := Nat.find_spec hex
  have jmin : ∀ (e : ℤ) (d : ℕ), 0 < d →
      (∀ k : ℤ, ReflDense.Sol (π₀ c * π₀ b) (π₀ a * π₀ r) (e + d * k)) → Nat.find hex ≤ d := fun e d d0 h => by
    obtain ⟨j', j1, j2, h4⟩ := exists_pure H₀ E d0 h
    exact (Nat.find_min' hex ⟨j1, h4⟩).trans j2
  set j := Nat.find hex
  have jd := jmin e₀ d d0 hd
  by_cases hs2 : 96 * (j + 1) ≤ N ∧ 32 * (j + 1) ≤ min n (N - n)
  · refine hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK (by omega) j0
      (by exact_mod_cast hev _ hj) ((hP j).2 hj) (by omega) (fun M hM => ?_) fun p o h => ?_
    · have := (lift_exp hnm (hlift M hM)).1
      omega
    · exact Nat.not_even_iff_odd.2 o (by exact_mod_cast hev _ ((hP p).1 h))
  -- few solutions near `0`
  have full : ∀ δ : ℕ, 0 < δ → (∀ (e : ℤ) (d : ℕ), 0 < d → τ ∣ d →
      (∀ k : ℤ, ReflDense.Sol (π₀ c * π₀ b) (π₀ a * π₀ r) (e + d * k)) → δ ≤ d) →
      S.card ≤ w * (N / δ + 1) := fun δ δ0 h => by
    have := cnt (S.image fun z => ((z.val : ℕ) : ℤ)) 0 N δ δ0 (fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      have := ZMod.val_lt z
      exact ⟨by omega, by omega, (Finset.mem_filter.1 hz).2⟩) h
    rwa [Finset.card_image_of_injective _ fun z z' h => ZMod.val_injective _ (Nat.cast_injective (R := ℤ) h)] at this
  have hLj := full j j0 fun e d d0 _ h => jmin e d d0 h
  have hs3 : 96 * (j + 1) ≤ N := by
    by_contra h
    have h4 : N / j ≤ 96 := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
    have h5 : w * (N / j + 1) ≤ W * 97 := Nat.mul_le_mul w1 (by omega)
    omega
  have hs4 : min n (N - n) < 32 * (j + 1) := by
    by_contra h
    exact hs2 ⟨hs3, by omega⟩
  have jbig : 299 ≤ j := by omega
  have qj := Nat.div_mul_le_self N j
  have hLs : S.card ≤ 3340 * W := by
    have h4 : N / j ≤ 3339 := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
    have h5 : w * (N / j + 1) ≤ W * 3340 := Nat.mul_le_mul w1 (by omega)
    omega
  have hsh : 700 * (65 * W) + 160 * S.card + 24080 ≤ N ∨ ∀ M : ℤ, 2 * |M| < (N : ℤ) →
      r * ((c * b) ^ M * b) ∈ K₀ → 400 * |M| ≤ 90 * N := by
    by_cases h : 400 * min n (N - n) ≤ 90 * N
    · refine Or.inr fun M hM hM' => ?_
      have hM1 := (lift_exp hnm (hlift M hM')).2 hM
      omega
    · have h4 : N / j ≤ 142 := by
        rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
      have h5 : w * (N / j + 1) ≤ W * 143 := Nat.mul_le_mul w1 (by omega)
      exact Or.inl (by omega)
  refine hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (J := 65 * W)
    (K := 136 * W) hL hN' (fun M hM hM' => ?_) hm6 (by omega)
    (hm2.imp id fun _ => by omega) (by omega) (by omega) hsh hk hodd
  have hM1 := (lift_exp hnm (hlift M hM')).2 hM
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |M| = A := ⟨_, hM1⟩
  have hA1 : A < 32 * (j + 1) := by omega
  rw [hA] at hM ⊢
  constructor
  · refine (cnt _ (-A) (2 * A) j j0 (fun e he => ?_) fun e d d0 _ h => jmin e d d0 h).trans ?_
    · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 he
      have h4 := Finset.mem_Ioo.1 h4
      exact ⟨h4.1.le, by push_cast; omega, (solK_iff hK1).2 h5⟩
    · have h4 : 2 * A / j ≤ 64 := by
        rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
      exact (Nat.mul_le_mul w1 (by omega : 2 * A / j + 1 ≤ 65)).trans (by omega)
  · have h4 : A * S.card ≤ W * (34 * N) := by
      refine (Nat.mul_le_mul_left _ (hLj.trans (Nat.mul_le_mul_right _ w1))).trans ?_
      rw [mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      have h5 : A * (N / j) ≤ 33 * j * (N / j) := Nat.mul_le_mul_right _ (by omega)
      have h6 : 33 * j * (N / j) = 33 * (N / j * j) := by ring
      rw [mul_add, mul_one]
      omega
    have : 4 * (A * S.card) ≤ 136 * W * N := by
      rw [show 136 * W * N = 4 * (W * (34 * N)) by ring]; omega
    exact_mod_cast this

end ReflEv
