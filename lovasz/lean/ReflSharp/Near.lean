import ReflSharp.NearLift

/-! `D ∩ aDa` contains a reflection close to `b` modulo `K₀`: a Hamilton cycle, as in `ReflEvenCore.Main` with
small constants. -/

namespace ReflSharp

open ReflEvenCore hiding tree_quot tree_few tree_bag one_lift core hamilton_cycle_of_near_reflection
open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (Ker least)
open EvenRefl (RotN)
open Reflection (exists_fl mem_of_map)
open ReflEven (pow_mem_K dvd_of_mem)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The common part. Modulo `K₀` the element `r` is `(cb)ᵏb` with `min(k, |bc|/|K₀| - k)` small. -/
theorem core {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm0 : 1000000 ≤ orderOf (b * c) / Nat.card K₀)
    (hm : ∀ k, 0 < k → k < orderOf (b * c) / Nat.card K₀ → r * ((c * b) ^ k * b) ∈ K₀ →
      104 * min k (orderOf (b * c) / Nat.card K₀ - k) ≤ orderOf (b * c) / Nat.card K₀) :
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
  rw [hn'] at hm hm0
  -- `bc` is not in `K₀`
  have hbcK : b * c ∉ K₀ := fun h4 => h2 (Subgroup.pow_mem _ (by
    have h5 : χ (r * b) = 1 := by
      rcases Int.units_eq_one_or (χ r) with h6 | h6
      · exact absurd (mem_rot H I xa xb xc hr h6) hrot
      · rw [map_mul, h6, xb]; decide
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (mem_rot H I xa xb xc (mul_mem hr H.b_mem) h5)
    rw [← hj]; exact Subgroup.zpow_mem _ h4 j) 2)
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
  -- the lifted reflection
  obtain ⟨ρ, N, neg, r1, r2, r3, r4, r5, r6, N0, N2, hN, r7, r8⟩ := exists_rho H xb xc E
  rw [hk₀] at r7
  have hs := hm n' E.n0 (hord ▸ E.nm) (by
    have e1 : π₀ ((c * b) ^ n' * b) = π₀ r := by rw [E.eq]; simp
    rw [← hK1, map_mul, e1]; exact E.sq)
  rw [hord] at hN
  rw [← hN] at hs
  have R₀ : Rf (π₀ a) (π₀ b) (π₀ c) ((Subgroup.closure {b, c}).map π₀) χ₀ (π₀ ρ) N neg :=
    rf_map H hχ₀ r1 r2 r3 r4 r6 N0 (by omega) (by rwa [hk₀])
  have P₀ : Pl a b c (Subgroup.closure {b, c}) (dat a b ρ neg) (fun _ => N - 1) fun _ => neg := by
    rw [← pl_map hKD₀]
    simp only [dat_map]
    exact pl_dat H₀ za zb R₀ I₀ zc (n := n') (by rw [r8]; exact E) N2
  -- the quotient by `K₁ = ⟨(aρ)²⟩`
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = Subgroup.zpowers (a * ρ * (a * ρ)) := ⟨_, rfl⟩
  have h10 : K₁ ≤ K₀ := by rw [hK₁, Subgroup.zpowers_le]; exact r7
  have norm1 : K₁.Normal := by
    subst e; exact normal_sub hnorm h10
  obtain ⟨m, m0, hmc, e'⟩ := ker_form (h10.trans hrotK)
  have O : RotN a b c m := ⟨m0, ⟨_, by rw [hmc, mul_comm]⟩, by
    have := norm1; rw [e'] at this; exact this⟩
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
  exact one_lift O H I xb xc hπ (hk.trans e') hKD Hq Iq ya yb yc R (J := N - 1) (fun _ => le_rfl)
    hπ₀ hKD₀ H₀ zb zc E hD (by rw [hord]; exact hm0) (by rw [hord, show N - 1 + 1 = N by omega]; exact hs) hle
    (odd_lift H xa xb xc Hq ya yb yc R I Iq hπ hχq (dat_map π 0) (fun κ hκ =>
      turn_gen H N0 r3 r4 r5 r6 (by rwa [← hK₁, ← hk])) hv)

/-- **A reflection close to `b`.** A finite group is generated by distinct involutions `a, b, c` with
`(ab)³ = 1`; `D = ⟨b, c⟩`; `|bc|` may be even or odd. The group `D ∩ aDa` contains a reflection
`r = (cb)ⁿb`; its subgroup `K₀` of powers of `bc` may have even or odd order. Put `M = |bc|/|K₀|` and let
`n ≤ M`, `M ≥ 10⁶`. If `104 min(n, M - n) ≤ M`, then the Cayley graph has a Hamilton cycle. There is no condition
on common neighbours. -/
theorem hamilton_cycle_of_near_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    {n : ℕ} (har : a * ((c * b) ^ n * b) * a ∈ Subgroup.closure {b, c})
    (hrot : (c * b) ^ n * b ∉ Subgroup.zpowers (b * c)) (hn : n ≤ orderOf (b * c) / Nat.card K₀)
    (hm0 : 1000000 ≤ orderOf (b * c) / Nat.card K₀)
    (hm : 104 * min n (orderOf (b * c) / Nat.card K₀ - n) ≤
      orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have mb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have mc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hKr : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have cbz : ∀ k : ℕ, (c * b) ^ k = (b * c) ^ (-(k : ℤ)) := fun k => by
    rw [zpow_neg, ← inv_zpow, mul_inv_rev, ib, ic, zpow_natCast]
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · refine cycle_of_odd I ha hb hc hgen h3 ?_
    have h1 : Subgroup.closure ({b, c} : Set G) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact haD
      · exact Subgroup.subset_closure hx
    rw [show Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) = 1 by
      rw [h1]; exact Subgroup.index_top]
    decide
  set M := orderOf (b * c) / Nat.card K₀ with hM
  -- `(cb)ⁿ` is not in `K₀`
  have hnK : (c * b) ^ n ∉ K₀ := fun h => haD (by
    have h4 := ((hK _).1 h).2
    have h5 : a * b * a ∈ Subgroup.closure ({b, c} : Set G) := by
      have := mul_mem (inv_mem h4) har
      rwa [show (a * (c * b) ^ n * a)⁻¹ * (a * ((c * b) ^ n * b) * a) = a⁻¹ * b * a by group,
        inv_eq_of_mul_eq_one_left I.a2] at this
    rw [braid] at h5
    have h6 := mul_mem (mul_mem mb h5) mb
    rwa [show b * (b * a * b) * b = b * b * a * (b * b) by group, I.b2, one_mul, mul_one] at h6)
  have hMn : ¬ ((M : ℤ) ∣ (n : ℤ)) := by
    rintro ⟨t, ht⟩
    refine hnK ?_
    rw [cbz, ht, ← mul_neg, zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem _ (pow_mem_K hKr) _
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => hMn (by rw [h]; exact dvd_zero _)
  have nM : n < M := lt_of_le_of_ne hn fun h => hMn (by rw [h])
  refine core ha hb hc hab hac hbc hgen h3 (mul_mem (pow_mem (mul_mem mc mb) n) mb) hrot har hK
    (fun h => ?_) hm0 fun k k0 kM h => ?_
  · -- `2n` is not a multiple of `M`
    rw [mul_assoc, I.b2, mul_one, ← pow_mul, cbz] at h
    have h1 := dvd_of_mem hKr h
    rw [dvd_neg] at h1
    have h2 : M ∣ n * 2 := by exact_mod_cast h1
    obtain ⟨t, ht⟩ := h2
    have t1 : t = 1 := by
      have : t < 2 := by
        by_contra hcon
        have := Nat.mul_le_mul_left M (not_lt.1 hcon)
        omega
      interval_cases t <;> omega
    rw [t1] at ht
    omega
  · -- the number `n` is unique
    have h1 : b * (c * b) ^ k * b = (b * c) ^ (k : ℤ) := by
      have h2 := _root_.conj_pow (i := k) (a := b) (b := c * b)
      rw [ib] at h2
      rw [← h2, zpow_natCast]; congr 1
      rw [show b * (c * b) * b = b * c * (b * b) by group, I.b2, mul_one]
    rw [show (c * b) ^ n * b * ((c * b) ^ k * b) = (c * b) ^ n * (b * (c * b) ^ k * b) by
      simp only [mul_assoc], h1, cbz, ← zpow_add] at h
    obtain ⟨t, ht⟩ := dvd_of_mem hKr h
    have : (k : ℤ) = n := by
      have a1 : -(M : ℤ) < M * t := by rw [← hM] at ht; omega
      have a2 : (M : ℤ) * t < M * 1 := by rw [← hM] at ht; omega
      have a3 : (M : ℤ) * (-1) < M * t := by linarith
      have mp : (0 : ℤ) < M := by omega
      have b1 := lt_of_mul_lt_mul_left a2 mp.le
      have b2 := lt_of_mul_lt_mul_left a3 mp.le
      have : t = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    have : k = n := by exact_mod_cast this
    subst this
    rw [← hM]
    omega

end ReflSharp
