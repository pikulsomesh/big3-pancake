import EvenSparse.Setup
import ReflSharp.EvCyc
import ReflTop.Short

/-! `D ∩ aDa` contains a reflection modulo `K₀`, and two points on a common hexagon have few common
neighbours: a Hamilton cycle if the closed curve closes only after an even number of rounds. As in
`EvenSparse`, with smaller constants. -/

namespace ReflSharp

set_option linter.unusedSectionVars false

open EvenSparse hiding one_of_odd hamilton_cycle_of_even_turn
open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore
open OddOverlap (Ker least)
open Dense (ColCommon)
open EvenRefl (RotN)
open Reflection (exists_fl mem_of_map)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

open ReflTop

universe u

/-- **The even case.** `K₀` may have any order. The element `ρ = (cb)^k b` with `r ρ ∈ K₀` and
`2|k| < |bc|/|K₀|` satisfies: the order of `(aρ)²` is even. -/
theorem hamilton_cycle_of_even_turn {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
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
    (hm6 : 10 ^ 6 ≤ m') (hmJ : 744 * J + 992 ≤ m')
    (hmJ' : 26 * 10 ^ 5 ≤ m' ∨ 2400 * J + 3200 ≤ m') (hmL : 12 * L ≤ m') (hmK : 400 * K ≤ m')
    (hev : ∀ k : ℤ, 2 * |k| < (m' : ℤ) → r * ((c * b) ^ k * b) ∈ K₀ →
      Even (orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b))))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := by
    intro h
    have h1 : Subgroup.closure {b, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact h
      · exact Subgroup.subset_closure hx
    have h2 : Nat.card (G ⧸ Subgroup.closure {b, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hrotK : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have hnorm : K₀.Normal := normal_K H I xa xb xc hK
  have hq : 0 < Nat.card K₀ := Nat.card_pos
  obtain ⟨n, n0, hn, e⟩ := ker_form hrotK
  have hn' : orderOf (b * c) / Nat.card K₀ = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
  rw [hn'] at hm'
  subst hm'
  have hbcK : b * c ∉ K₀ := fun h4 => h2 (Subgroup.pow_mem _ (by
    have h5 : χ (r * b) = 1 := by
      rcases Int.units_eq_one_or (χ r) with h6 | h6
      · exact absurd (mem_rot H I xa xb xc hr h6) hrot
      · rw [map_mul, h6, xb]; decide
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (mem_rot H I xa xb xc (mul_mem hr H.b_mem) h5)
    rw [← hj]; exact Subgroup.zpow_mem _ h4 j) 2)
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
  obtain ⟨n', E⟩ := exists_fl (r := π₀ r) H₀ I₀ za zb zc (Subgroup.mem_map_of_mem π₀ hr) hrq
    (by rw [← map_mul, ← map_mul]; exact Subgroup.mem_map_of_mem π₀ har) (fun y hy h => by
      obtain ⟨x, hx, rfl⟩ := hzq y hy
      rw [← map_mul, ← map_mul] at h
      exact (hK1 x).2 ((hK x).2 ⟨hx, mem_of_map hKD₀ h⟩))
    (fun h => h2 ((hK1 _).1 (by rw [map_pow, map_mul]; exact h)))
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hD : Nat.card ((Subgroup.closure {b, c}).map π₀) = 2 * orderOf (π₀ c * π₀ b) := by
    rw [H₀.D_eq, card_dihedral I₀, ← orderOf_inv (π₀ b * π₀ c), mul_inv_rev,
      inv_eq_of_mul_eq_one_left H₀.b2, inv_eq_of_mul_eq_one_left H₀.c2]
  have hcbK : ∀ j, (c * b) ^ j = ((b * c) ^ j)⁻¹ := fun j => by
    rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hord : orderOf (π₀ c * π₀ b) = n := by
    have h1 : ∀ j, (π₀ c * π₀ b) ^ j = 1 ↔ (b * c) ^ j ∈ Ker b c n := fun j => by
      rw [← map_mul, ← map_pow, hK1, hcbK, inv_mem_iff, e]
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((h1 _).2 (Subgroup.mem_zpowers _)))
      (least ⟨_, by rw [hn, mul_comm]⟩ _ ((h1 _).1 (pow_orderOf_eq_one _)))
  obtain ⟨ρ, N, neg, r1, r2, r3, r4, r5, r6, N0, N2, hN, r7, r8⟩ := exists_rho H xb xc E
  rw [hk₀] at r7
  rw [hord] at N2
  -- `ρ` as a power of `cb` times `b`
  obtain ⟨M, hM, hM1⟩ : ∃ M : ℤ, ρ = (c * b) ^ M * b ∧ |M| = N := by
    by_cases h : neg
    · refine ⟨-N, ?_, by simp⟩
      have h1 : ρ * b = ((c * b) ^ N)⁻¹ := eq_inv_of_mul_eq_one_left (r6 h)
      rw [zpow_neg, zpow_natCast, ← h1, mul_assoc, H.b2, mul_one]
    · exact ⟨N, by rw [zpow_natCast]; exact r4 h, by simp⟩
  have hrρ : r * ρ ∈ K₀ := by
    rw [← hK1, map_mul, r8]; exact E.sq
  have heven := hev M (by rw [hM1]; exact_mod_cast N2) (by rwa [← hM])
  rw [← hM] at heven
  have R₀ : Rf (π₀ a) (π₀ b) (π₀ c) ((Subgroup.closure {b, c}).map π₀) χ₀ (π₀ ρ) N neg :=
    rf_map H hχ₀ r1 r2 r3 r4 r6 N0 (by omega) (by rwa [hk₀])
  have P₀ : Pl a b c (Subgroup.closure {b, c}) (dat a b ρ neg) (fun _ => N - 1) fun _ => neg := by
    rw [← pl_map hKD₀]
    simp only [dat_map]
    exact pl_dat H₀ za zb R₀ I₀ zc (n := n') (by rw [r8]; exact E) (by rw [hord]; exact N2)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = Subgroup.zpowers (a * ρ * (a * ρ)) := ⟨_, rfl⟩
  have h10 : K₁ ≤ K₀ := by rw [hK₁, Subgroup.zpowers_le]; exact r7
  have norm1 : K₁.Normal := by
    subst e; exact normal_sub hnorm h10
  obtain ⟨m, m0, hmc, e'⟩ := ker_form (h10.trans hrotK)
  have O : RotN a b c m := ⟨m0, ⟨_, by rw [hmc, mul_comm]⟩, by
    have := norm1; rw [e'] at this; exact this⟩
  -- the subgroup of index two
  have cK : Nat.card K₁ = orderOf (a * ρ * (a * ρ)) := by rw [hK₁]; exact Nat.card_zpowers _
  have O2 : RotN a b c (2 * m) := by
    refine ⟨by omega, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := heven
      exact ⟨q, by rw [hmc, cK, hq]; ring⟩
    · refine normal_sub O.normal ?_
      rw [Subgroup.zpowers_le, mul_comm, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
  let π : G →* G ⧸ K₁ := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker = K₁ := QuotientGroup.ker_mk' _
  obtain ⟨Iq, Hq, hKD, χq, hχq⟩ := quot_facts H I xa xb xc hπ (by rw [hk]; exact h10.trans hrotK)
    (by rw [hk]; exact fun h => hbcK (h10 h))
  have : Fintype (G ⧸ K₁) := Fintype.ofFinite _
  have ya : χq (π a) = -1 := by rw [hχq, xa]
  have yb : χq (π b) = -1 := by rw [hχq, xb]
  have yc : χq (π c) = -1 := by rw [hχq, xc]
  have hle : orderOf (π₀ c * π₀ b) ≤ orderOf (π c * π b) := by
    refine Nat.le_of_dvd (orderOf_pos _) (orderOf_dvd_of_pow_eq_one ?_)
    have h1 := pow_orderOf_eq_one (π c * π b)
    rw [← map_mul, ← map_pow, ← MonoidHom.mem_ker, hk] at h1
    rw [← map_mul π₀, ← map_pow, hK1]
    simpa only [map_mul] using h10 h1
  have R₁ : Rf (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) χq (π ρ) N neg :=
    rf_map H hχq r1 r2 r3 r4 r6 N0 (by omega) (by rw [hk, hK₁]; exact Subgroup.mem_zpowers _)
  have R := wk_dat Hq ya yb R₁ (by
    have := (pl_map hKD).2 P₀
    simpa only [dat_map] using this)
  have A : Dat a b c (Subgroup.closure {b, c}) χ π χq (dat (π a) (π b) (π ρ) neg) (fun _ => N - 1)
      (fun _ => neg) m := ⟨H, I, xa, xb, xc, O, O2, hπ, hk.trans e', Hq, Iq, ya, yb, yc, R⟩
  have B : Quo a b c (Subgroup.closure {b, c}) π₀ χ₀ ρ n' := ⟨hπ₀, hKD₀, H₀, zb, zc, by rw [r8]; exact E, hD⟩
  have nmm : n ≤ m := by
    have h1 : n ∣ m := by
      refine least ⟨_, by rw [hn, mul_comm]⟩ _ ?_
      rw [← e]; exact h10 (by rw [e']; exact Subgroup.mem_zpowers _)
    exact Nat.le_of_dvd m0 h1
  have P : Rho a b c m ρ := by
    refine ⟨r3, ⟨M, hM, fun h => ?_⟩, ?_⟩
    · have := Int.eq_zero_of_abs_lt_dvd h (by rw [hM1]; omega)
      rw [this, abs_zero] at hM1; omega
    · obtain ⟨u, hu⟩ := A.ctx.ker_iff.1 (show a * ρ * (a * ρ) ∈ Ker b c m by
        rw [← e', hK₁]; exact Subgroup.mem_zpowers _)
      refine ⟨u, ?_, ?_⟩
      · rw [← hu]
        rw [show a * ρ * (a * ρ) * ρ = a * ρ * a * (ρ * ρ) by simp only [mul_assoc], r3, mul_one]
      · by_contra h
        -- then `(aρ)²` would be in the subgroup of index two
        have h4 : a * ρ * (a * ρ) ∈ Ker b c (2 * m) := A.ctx.ker_iff.2 ⟨u / 2, by
          rw [hu]; congr 1; push_cast
          rw [show (2 * m * (u / 2) : ℤ) = m * (2 * (u / 2)) by ring]; congr 1; omega⟩
        have h5 : (c * b) ^ (m : ℤ) ∈ Ker b c (2 * m) := by
          have : Ker b c m ≤ Ker b c (2 * m) := by
            rw [← e', hK₁, Subgroup.zpowers_le]; exact h4
          exact this A.ctx.zeta_mem
        have h6 := A.ctx.two_ne' h5
        exact h6
  obtain ⟨j1, j2⟩ := hJ M (by rw [hM1]; exact_mod_cast N2) (by rwa [← hM])
  have W₀ : Wk (π₀ a) (π₀ b) (π₀ c) ((Subgroup.closure {b, c}).map π₀) χ₀ (dat (π₀ a) (π₀ b) (π₀ ρ) neg)
      (fun _ => N - 1) fun _ => neg :=
    wk_dat H₀ za zb R₀ (pl_dat H₀ za zb R₀ I₀ zc (n := n') (by rw [r8]; exact E) (by rw [hord]; exact N2))
  have R' : Reflection.Ring (π₀ a) (π₀ b) (π₀ c) ((Subgroup.closure {b, c}).map π₀) χ₀
      (dat (π₀ a) (π₀ b) (π₀ ρ) neg) (fun _ => N - 1) fun _ => neg :=
    ⟨W₀.toBas, fun _ => by rw [hord]; omega, W₀.far, W₀.sym, W₀.si, W₀.sn⟩
  have hC₀ : {p | Reflection.Cm (π₀ a) (π₀ b) (π₀ c) ((Subgroup.closure {b, c}).map π₀)
      (dat (π₀ a) (π₀ b) (π₀ ρ) neg) (fun _ => N - 1) p}.ncard ≤ J := by
    obtain ⟨t1, t2⟩ := turn_num (N := N) (neg := neg) H₀ (by rw [← r8]; exact R₀) E (by rw [hord]; exact N2)
    refine (card_cm_short (N := N) H₀ za zb zc E R' (by omega) t1 t2).trans
      ((Finset.card_le_card fun e he => ?_).trans j1)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨by rw [hM1]; exact h1, (solK_iff hK1).1 h2⟩
  let θ : G ⧸ K₁ →* G ⧸ K₀ := QuotientGroup.map K₁ K₀ (MonoidHom.id G) h10
  have hθ : Function.Surjective θ := fun y => by
    obtain ⟨x, rfl⟩ := hπ₀ y; exact ⟨π x, rfl⟩
  have hDD : ((Subgroup.closure {b, c}).map π).map θ = (Subgroup.closure {b, c}).map π₀ := by
    rw [Subgroup.map_map]; rfl
  have hKθ : θ.ker ≤ (Subgroup.closure {b, c}).map π := fun y hy => by
    obtain ⟨x, rfl⟩ := hπ y
    exact Subgroup.mem_map_of_mem π (hKD₀ (MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 hy)))
  have hg : dat (π₀ a) (π₀ b) (π₀ ρ) neg = fun k => θ (dat (π a) (π b) (π ρ) neg k) :=
    funext fun k => (dat_map (a := π a) (b := π b) (r := π ρ) (neg := neg) θ k).symm
  rw [hg, ← hDD] at hC₀
  have hCq := (cm_quot (a := π a) (b := π b) (c := π c) (g := dat (π a) (π b) (π ρ) neg)
    (i := fun _ => N - 1) hθ hKθ).trans hC₀
  exact ReflSharp.one_cycle_of_odd A B P (by rw [hk, hk₀]; exact h10) hL hCq (N := N) (fun _ => by omega)
    (by rw [hord]; omega) (K := K) (by rw [hord]; rw [hM1] at j2; exact_mod_cast j2)
    ((num_map hπ₀ hKD₀).1 fun u j l s hj hl h => E.num H₀ zb zc hj hl s h) hle (by rw [hord]; exact hm6)
    (by rw [hord]; exact hmJ) (by rw [hord]; exact hmJ') (by rw [hord]; exact hmL) (by rw [hord]; exact hmK)
    (odd_lift H xa xb xc Hq ya yb yc R I Iq hπ hχq (dat_map π 0) (fun κ hκ =>
      turn_gen H N0 r3 r4 r5 r6 (by rwa [← hK₁, ← hk])) hv)

end ReflSharp
