import EvenFull.Lift
import ReflLow.Near
import ReflTop.Chain
import ReflTop.Count
import ReflTop.OddTurn
import ReflTop.EvTurn

/-! `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations, and `(rb)² ∉ K₀`: a Hamilton
cycle if `|bc|/|K₀| ≥ 1.8·10⁹`. -/

namespace ReflTop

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
    (h2 : (r * b) ^ 2 ∉ K₀) {L J K K' m' : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm' : orderOf (b * c) / Nat.card K₀ = m')
    (hJ : ∀ M : ℤ, 2 * |M| < (m' : ℤ) → r * ((c * b) ^ M * b) ∈ K₀ →
      ((Finset.Ioo (-|M|) |M|).filter fun e => SolK a b c r K₀ e).card ≤ J ∧ 8 * (|M| * L) ≤ (K * m' : ℤ))
    (hm8 : 10 ^ 8 ≤ m') (hmJ : 7200 * J + 10000 ≤ m') (hmL : 400 * L ≤ m') (hmK : 1600 * K ≤ m')
    (hK' : 20 ≤ K') (hm : 800 * (24 + 10 * J + 8 * K' + m' / K') ≤ m')
    (hm3 : 3000 * L ≤ m' ∨ 400 * L ≤ m' ∧ 2500 * (24 + 10 * J + 8 * K' + m' / K') ≤ m') :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hev : ∀ k : ℤ, 2 * |k| < (m' : ℤ) → r * ((c * b) ^ k * b) ∈ K₀ →
      Even (orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b))))
  · exact hamilton_cycle_of_even_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm' hJ hm8 hmJ hmL
      hmK hev
  · push Not at hev
    obtain ⟨k, h4, h5, h6⟩ := hev
    exact hamilton_cycle_of_odd_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm'
      (fun M h7 h8 => (hJ M h7 h8).1) hK' (by omega) hm hm3 ⟨k, h4, h5, by simpa using h6⟩

/-- A small turn from a residue class of solutions. -/
lemma exists_pure {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {n : ℕ}
    (H : Pts a b c D) (E : Fl a b c D χ r n) {e : ℤ} {d : ℕ} (d0 : 0 < d)
    (h4 : ∀ k : ℤ, ReflDense.Sol (c * b) (a * r) (e + d * k)) : ∃ j : ℕ, 0 < j ∧ j ≤ d ∧ Pure a b c j := by
  have q1 := Int.emod_add_mul_ediv (e + n - 1) d
  have q2 := Int.emod_nonneg (e + n - 1) (show (d : ℤ) ≠ 0 by exact_mod_cast d0.ne')
  have q3 := Int.emod_lt_of_pos (e + n - 1) (show (0 : ℤ) < d by exact_mod_cast d0)
  set ρ := (e + n - 1) % d
  set q := (e + n - 1) / d
  refine ⟨(ρ + 1).toNat, by omega, by omega, ?_⟩
  have h5 := (h4 (-q)).cube (E.xx H)
  unfold Dense.Pure
  rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ ρ + 1)]
  rw [show (c * b) ^ (ρ + 1) * (b * a) = (c * b) ^ (e + d * (-q)) * (a * r) by
    rw [E.com, E.eq, ← zpow_natCast (c * b) n]
    simp only [← mul_assoc]
    rw [← zpow_add]
    congr 3
    rw [mul_neg]; linarith]
  exact h5

/-- The exponents of the lifts of `r`. -/
lemma lift_exp {N n : ℕ} {M : ℤ} (hn : n < N) (h : (N : ℤ) ∣ M - n) :
    (min n (N - n) : ℕ) ≤ |M| ∧ (2 * |M| < N → |M| = (min n (N - n) : ℕ)) := by
  obtain ⟨t, ht⟩ := h
  have N0 : (0 : ℤ) < N := by omega
  rcases lt_trichotomy t (-1) with h1 | rfl | h1
  · have : (N : ℤ) * t ≤ N * (-2) := mul_le_mul_of_nonneg_left (by omega) N0.le
    have h2 : M ≤ -N := by omega
    rw [abs_of_nonpos (by omega)]
    constructor <;> omega
  · have h2 : M = n - N := by omega
    rw [h2, abs_of_nonpos (by omega)]
    constructor <;> omega
  · rcases eq_or_lt_of_le (show 0 ≤ t by omega) with rfl | h3
    · have h2 : M = n := by omega
      rw [h2, abs_of_nonneg (by omega)]
      constructor <;> omega
    · have : (N : ℤ) * 1 ≤ N * t := mul_le_mul_of_nonneg_left (by omega) N0.le
      have h2 : (N : ℤ) ≤ M := by omega
      rw [abs_of_nonneg (by omega)]
      constructor <;> omega

/-- **A reflection `r` with `(rb)² ∉ K₀`.** `D = ⟨b, c⟩`, `r ∈ D ∩ aDa` is a reflection of `D`, `K₀` consists of
the rotations in `D ∩ aDa`, and `|bc|/|K₀| ≥ 1.8·10⁹`: then the Cayley graph has a Hamilton cycle. The order
`|bc|` may be even or odd. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm : 18 * 10 ^ 8 ≤ orderOf (b * c) / Nat.card K₀) :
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
  rw [hN'] at hm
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
  by_cases hs : 9000 * S.card ≤ N
  · refine hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (J := S.card)
      (K := 4 * S.card) (K' := 15000) hL hN' (fun M hM _ => ⟨?_, ?_⟩) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (Or.inl (by omega))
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
  have hn : ReflDense.Sol (π₀ c * π₀ b) (π₀ a * π₀ r) (n : ℤ) := by
    have := (EvenFull.sol_pure H₀ E (EvenFull.pure_zero H₀ E)).neg xx
    rwa [zero_sub, neg_neg] at this
  obtain ⟨p1, ⟨e₀, d, d0, d1, hd⟩, w, τ, τ0, w1, w2, cnt⟩ := many xx (EvenFull.free_rel H₀ za zb zc E) hord hm hn
    (S.image ZMod.val) (fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨hord ▸ ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩)
    (by
      rw [Finset.card_image_of_injective _ (ZMod.val_injective _)]
      omega)
  have hev : ∀ p : ℤ, Pure (π₀ a) (π₀ b) (π₀ c) p → Even p := fun p hp => by
    have := p1 _ (EvenFull.sol_pure H₀ E hp)
    rwa [sub_add_cancel] at this
  -- `r` is close to `b`
  by_cases hs1 : 1040 * min n (N - n) ≤ N
  · refine ReflLow.hamilton_cycle_of_near_reflection ha hb hc hab hac hbc hgen h3 hK (n := n)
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
  by_cases hs2 : 100 * (j + 1) ≤ min n (N - n)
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
  have jbig : 17000 ≤ j := by omega
  have qj := Nat.div_mul_le_self N j
  have hLs : 400 * S.card ≤ N := by
    rcases w2 with w2 | w2
    · have h4 : N / j ≤ 104007 := by
        rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
      have h5 : w * (N / j + 1) ≤ 32 * 104008 := Nat.mul_le_mul w2 (by omega)
      omega
    · have h4 := full τ τ0 fun e d d0 h _ => Nat.le_of_dvd d0 h
      have h5 : 468 * w * (N / τ) ≤ τ * (N / τ) := Nat.mul_le_mul_right _ w2
      have h6 := Nat.mul_div_le N τ
      rw [mul_add, mul_one] at h4
      rw [mul_assoc] at h5
      omega
  refine hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (J := 25728)
    (K := 104448) (K' := 15000) hL hN' (fun M hM hM' => ?_) (by omega) (by omega) hLs (by omega)
    (by omega) (by omega) (Or.inr ⟨hLs, by omega⟩)
  have hM1 := (lift_exp hnm (hlift M hM')).2 hM
  obtain ⟨A, hA⟩ : ∃ A : ℕ, |M| = A := ⟨_, hM1⟩
  have hA1 : A < 100 * (j + 1) := by omega
  rw [hA] at hM ⊢
  constructor
  · refine (cnt _ (-A) (2 * A) j j0 (fun e he => ?_) fun e d d0 _ h => jmin e d d0 h).trans ?_
    · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 he
      have h4 := Finset.mem_Ioo.1 h4
      exact ⟨h4.1.le, by push_cast; omega, (solK_iff hK1).2 h5⟩
    · have h4 : 2 * A / j ≤ 200 := by
        rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
      exact (Nat.mul_le_mul w1 (by omega : 2 * A / j + 1 ≤ 201)).trans (by norm_num)
  · have h4 : A * S.card ≤ 128 * (102 * N) := by
      refine (Nat.mul_le_mul_left _ (hLj.trans (Nat.mul_le_mul_right _ w1))).trans ?_
      rw [mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      have h5 : A * (N / j) ≤ 101 * j * (N / j) := Nat.mul_le_mul_right _ (by omega)
      have h6 : 101 * j * (N / j) = 101 * (N / j * j) := by ring
      rw [mul_add, mul_one]
      omega
    have : 8 * (A * S.card) ≤ 104448 * N := by omega
    exact_mod_cast this

end ReflTop
