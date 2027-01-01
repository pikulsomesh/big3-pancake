import ReflOdd.Sums
import ReflOdd.Tree
import ReflMap.Main
import EvenLast.Trees
import EvenHalf.Alg
import EvenSparse.Setup

/-! `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`, and `|bc|/|K₀|` is
odd. The tree of hexagons of `ReflMap` is used in `G/K₀` and carried over to `G/⟨(aρ)²⟩`, where the curve is
closed; the Hamilton cycle there has a preimage that is one cycle, if the order of `(aρ)²` is a power
of 2. -/

namespace ReflOdd

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore
open OddOverlap (Ker least OddNormal)
open ReflDense (solZ)
open Reflection (exists_fl mem_of_map cyl cyl_eq Cyl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **The bound of `ReflMap`.** Let `ρ = (cb)^k b` with `r ρ ∈ K₀` and `2|k| < |bc|/|K₀|`. Each
prime factor of the order of `(aρ)²` is 2, or `k > 0` and it is 3 or divides the number of points. -/
theorem hamilton_cycle_of_turn {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm1 : Odd (orderOf (b * c) / Nat.card K₀))
    (hm0 : 800 ≤ orderOf (b * c) / Nat.card K₀)
    (hm : 11 * 4 ^ (orderOf (b * c) / Nat.card K₀).primeFactors.card +
      206 * 2 ^ (orderOf (b * c) / Nat.card K₀).primeFactors.card + 270 ≤ orderOf (b * c) / Nat.card K₀)
    (hod : ∀ k : ℤ, 2 * |k| < ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) → r * ((c * b) ^ k * b) ∈ K₀ →
      ∀ p : ℕ, p.Prime → p ∣ orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b))) → p ∣ Nat.card K₀ →
        p = 2 ∨ 0 < k ∧ (p = 3 ∨ p ∣ (Subgroup.closure {b, c}).index)) :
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
  rw [hn'] at hm hm0 hm1 hod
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
  obtain ⟨M, hM, hM1, hM2⟩ : ∃ M : ℤ, ρ = (c * b) ^ M * b ∧ |M| = N ∧ (0 < M → ¬ neg) := by
    by_cases h : neg
    · refine ⟨-N, ?_, by simp, fun h => by omega⟩
      have h1 : ρ * b = ((c * b) ^ N)⁻¹ := eq_inv_of_mul_eq_one_left (r6 h)
      rw [zpow_neg, zpow_natCast, ← h1, mul_assoc, H.b2, mul_one]
    · exact ⟨N, by rw [zpow_natCast]; exact r4 h, by simp, fun _ => h⟩
  have hrρ : r * ρ ∈ K₀ := by
    rw [← hK1, map_mul, r8]; exact E.sq
  have hodd : ∀ p : ℕ, p.Prime → p ∣ orderOf (a * ρ * (a * ρ)) →
      p = 2 ∨ ¬ neg ∧ (p = 3 ∨ p ∣ (Subgroup.closure {b, c}).index) := fun p pp hp => by
    have h1 := hod M (by omega) (by rw [← hM]; exact hrρ) p pp (by rw [← hM]; exact hp) (hp.trans (by
      rw [← Nat.card_zpowers]
      exact Subgroup.card_dvd_of_le (by rw [Subgroup.zpowers_le]; exact r7)))
    exact h1.imp id fun h => ⟨hM2 h.1, h.2⟩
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
  let θ : G ⧸ K₁ →* G ⧸ K₀ := QuotientGroup.map K₁ K₀ (MonoidHom.id G) h10
  have hθπ : ∀ x, θ (π x) = π₀ x := fun x => rfl
  have hθ : Function.Surjective θ := fun y => by
    obtain ⟨x, rfl⟩ := hπ₀ y; exact ⟨π x, rfl⟩
  have hDD : ((Subgroup.closure {b, c}).map π).map θ = (Subgroup.closure {b, c}).map π₀ := by
    rw [Subgroup.map_map]; rfl
  have hKθ : θ.ker ≤ (Subgroup.closure {b, c}).map π := fun y hy => by
    obtain ⟨x, rfl⟩ := hπ y
    exact Subgroup.mem_map_of_mem π (hKD₀ (MonoidHom.mem_ker.2 (MonoidHom.mem_ker.1 hy)))
  have W₀ : Wk (π₀ a) (π₀ b) (π₀ c) ((Subgroup.closure {b, c}).map π₀) χ₀ (dat (π₀ a) (π₀ b) (π₀ ρ) neg)
      (fun _ => N - 1) fun _ => neg :=
    wk_dat H₀ za zb R₀ (pl_dat H₀ za zb R₀ I₀ zc (n := n') (by rw [r8]; exact E) (by rw [hord]; exact N2))
  have R' : Reflection.Ring (π₀ a) (π₀ b) (π₀ c) ((Subgroup.closure {b, c}).map π₀) χ₀
      (dat (π₀ a) (π₀ b) (π₀ ρ) neg) (fun _ => N - 1) fun _ => neg :=
    ⟨W₀.toBas, fun _ => by rw [hord]; omega, W₀.far, W₀.sym, W₀.si, W₀.sn⟩
  have hg : dat (π₀ a) (π₀ b) (π₀ ρ) neg = fun k => θ (dat (π a) (π b) (π ρ) neg k) :=
    funext fun k => (dat_map (a := π a) (b := π b) (r := π ρ) (neg := neg) θ k).symm
  rw [hg] at R'
  have hv₀ : Even (Nat.card ((G ⧸ K₀) ⧸ (Subgroup.closure {b, c}).map π₀)) := by
    obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD₀
    rwa [← Nat.card_congr φ]
  -- common neighbours in `G/K₀`
  have : NeZero (orderOf (π₀ c * π₀ b)) := ⟨(orderOf_pos _).ne'⟩
  set L := (solZ (π₀ c * π₀ b) (π₀ a * π₀ r) (orderOf (π₀ c * π₀ b))).card with hLdef
  have hL : Dense.ColCommon (π₀ a) ((Subgroup.closure {b, c}).map π₀) L := ReflDense.col_sol H₀ za zb zc E
  have hle' : L ≤ 2 ^ n.primeFactors.card := by
    rw [← hord]
    refine ReflMap.card_sol_odd (E.xx H₀) (fun z w h => ?_) rfl (by rwa [hord])
    have h1 := E.conj_a H₀ z
    rw [h] at h1
    have h2 := E.rot H₀ za zb zc (-z) (by
      rw [← h1]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ H₀.c_mem H₀.b_mem) _)
    rwa [zpow_neg, inv_eq_one] at h2
  have hLL := Nat.mul_le_mul hle' hle'
  have h44 : (4 : ℕ) ^ n.primeFactors.card = 2 ^ n.primeFactors.card * 2 ^ n.primeFactors.card := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h44] at hm
  have h9 : 11 * (L * L) + 206 * L + 270 ≤ n := by omega
  have h8 : 8 * (L * L) + 192 * L + 352 ≤ n := by
    rcases Nat.lt_or_ge L 4 with h | h
    · rcases Nat.lt_or_ge L 3 with h' | h'
      · interval_cases L <;> omega
      · have h5 : 2 ≤ n.primeFactors.card := by
          by_contra h6
          have := Nat.pow_le_pow_right two_pos (show n.primeFactors.card ≤ 1 by omega)
          omega
        have h6 := Nat.pow_le_pow_right two_pos h5
        have h7 := Nat.mul_le_mul h6 h6
        have h8 : L = 3 := by omega
        rw [h8]; omega
    · have := Nat.mul_le_mul_right L h
      omega
  rw [hg] at W₀
  rw [← hDD] at H₀ E R' W₀ hv₀ hD hL
  obtain ⟨S, s1, s2, s3, s4⟩ := exists_tree H₀ I₀ za zb zc E R' hL hD (by rw [hord]; exact hm0)
    (by rw [hord]; exact h8) hv₀ (Or.inr ⟨by rw [hord]; exact hm1, by rw [hord]; exact h9⟩)
  -- the tree in `G/K₁`
  obtain ⟨S', t1, -, t3, t4, t5, t6⟩ := EvenLast.lift_tree (θ := θ) (χq := χ₀) Hq Iq ya yb yc R hθ hKθ H₀ I₀
    za zb zc W₀ s1 s2 s3
  have : Fintype (Cyl (π a) (π b) (π c) (dat (π a) (π b) (π ρ) neg) (fun _ => N - 1) fun _ => neg) :=
    Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at t6
  obtain ⟨cq, hd⟩ := OverlapDense.done_of_tree Hq.toHex Iq (ShortChains.col0_valid Hq (cv Hq yb yc R))
    (fun z => z.exists_rep) (fun x y => cyl_eq) t4 t5 t6
  have F := fin_of_done Hq Iq ya yb yc R t4 (fun e he e' he' h => t3 e he e' he' (s4 _ (t1 e he) _ (t1 e' he')
    ((hx_iff H₀).1 (OddOverlap.map_hexagon (π := θ) ((hx_iff Hq).2 h))))) hd
  -- the kernel
  set M₁ := orderOf (π c * π b) with hM₁
  have k1 : ∀ j : ℤ, (c * b) ^ j ∈ K₁ ↔ (M₁ : ℤ) ∣ j := fun j => by
    rw [hM₁, orderOf_dvd_iff_zpow_eq_one, ← map_mul, ← map_zpow, ← MonoidHom.mem_ker, hk]
  have hkz : K₁ = Subgroup.zpowers ((c * b) ^ M₁) := by
    refine le_antisymm (fun κ hκ => ?_) ?_
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hrotK (h10 hκ))
      have h1 : (b * c) ^ j = (c * b) ^ (-j) := by
        rw [zpow_neg, ← inv_zpow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
      rw [h1] at hκ ⊢
      obtain ⟨t, ht⟩ := (k1 _).1 hκ
      rw [ht, zpow_mul, zpow_natCast]; exact Subgroup.zpow_mem_zpowers _ _
    · rw [Subgroup.zpowers_le, ← zpow_natCast]; exact (k1 _).2 dvd_rfl
  have hco : orderOf ((c * b) ^ M₁) = orderOf (a * ρ * (a * ρ)) := by
    rw [← Nat.card_zpowers, ← hkz, hK₁, Nat.card_zpowers]
  refine lift_uniform H I hπ Iq Hq hKD ya yb yc R hd.valid hd.one F (hk.trans hkz) rfl (fun x hx' => ?_)
    (g₀ := dat a b ρ neg 0) (dat_map π 0)
    (fun κ hκ => turn_gen H N0 r3 r4 r5 r6 (by rwa [← hK₁, ← hk])) hv fun p pp hp => ?_
  · have h1 := EvenHalf.conj_K H I xa xb xc hK (h10 (by rw [hkz]; exact Subgroup.mem_zpowers _)) x
    rw [← hχq, hx'] at h1
    simpa using mul_inv_eq_iff_eq_mul.1 h1
  · rw [hco] at hp
    refine (hodd p pp hp).imp id fun h => ⟨h.1, h.2.elim ?_ id⟩
    rintro rfl
    rw [← hco] at hp
    obtain ⟨t, ht⟩ := hp
    have h1 : M₁ ∣ orderOf (c * b) := by
      rw [hM₁, ← map_mul]; exact orderOf_map_dvd π _
    have h2 : orderOf (c * b) = 3 * (M₁ * t) := by
      have h3 := orderOf_pow_of_dvd (orderOf_pos _).ne' h1
      rw [ht] at h3
      rw [← Nat.div_mul_cancel h1, ← h3]; ring
    refine EvenHalf.three_dvd H I xa xb xc rfl h2 ?_
    have h4 : Subgroup.zpowers ((c * b) ^ (M₁ * t)) ≤ K₀ := by
      rw [Subgroup.zpowers_le, pow_mul]
      exact h10 (Subgroup.pow_mem _ (by rw [hkz]; exact Subgroup.mem_zpowers _) _)
    subst e; exact normal_sub hnorm h4

/-- **Odd quotient, explicit bound.** `D = ⟨b, c⟩`, `r ∈ D ∩ aDa` is a reflection of `D`, `K₀` is the group of
rotations in `D ∩ aDa`, `(rb)² ∉ K₀`, and `|bc|/|K₀|` is odd and at least `18126`. Let `r ∈ K₀ (cb)^k b` with
`2|k| < |bc|/|K₀|`. Each prime factor of `|K₀|` is 2, or `k > 0` and it is 3 or divides `|G : D|`. Then the
Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_turn_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm : 18126 ≤ orderOf (b * c) / Nat.card K₀)
    (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hp : ∀ k : ℤ, 2 * |k| < ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) → r * ((c * b) ^ k * b) ∈ K₀ →
      ∀ p : ℕ, p.Prime → p ∣ Nat.card K₀ →
        p = 2 ∨ 0 < k ∧ (p = 3 ∨ p ∣ (Subgroup.closure {b, c}).index)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (by omega) ?_
    fun k h4 h5 p pp _ h6 => hp k h4 h5 p pp h6
  have := ReflMap.odd_primes ho hm
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

/-- **The order of `K₀` is a power of 2.** There is then no condition on `r` except `(rb)² ∉ K₀`. -/
theorem hamilton_cycle_of_reflection_two_power {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm : 18126 ≤ orderOf (b * c) / Nat.card K₀)
    (ho : Odd (orderOf (b * c) / Nat.card K₀)) {e : ℕ} (he : Nat.card K₀ = 2 ^ e) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  hamilton_cycle_of_turn_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hm ho fun _ _ _ p pp h => by
    rw [he] at h
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow h))

end ReflOdd
