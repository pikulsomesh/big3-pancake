import EvenLast.Ears
import EvenSparse.Setup
import EvenFull.Main

/-! `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations, and `(rb)² ∉ K₀`: a Hamilton
cycle if `|bc|/|K₀|` is large. -/

namespace EvenLast

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore
open OddOverlap (Ker least OddNormal)
open Dense (ColCommon)
open Reflection (exists_fl mem_of_map)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **The odd case.** `ρ = (cb)^k b` with `r ρ ∈ K₀` and `2|k| < |bc|/|K₀|`, and the order of `(aρ)²` is odd. -/
theorem hamilton_cycle_of_odd_turn {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm0 : 10 ^ 64 ≤ orderOf (b * c) / Nat.card K₀) (hm : 10 ^ 35 * L ≤ orderOf (b * c) / Nat.card K₀)
    (hod : ∃ k : ℤ, 2 * |k| < ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) ∧ r * ((c * b) ^ k * b) ∈ K₀ ∧
      Odd (orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b))))) :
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
  rw [hn'] at hm hm0 hod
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
  have hodd : Odd (orderOf (a * ρ * (a * ρ))) := by
    obtain ⟨k, k1, k2, k3⟩ := hod
    have h1 : π₀ c * π₀ b = π₀ (c * b) := (map_mul _ _ _).symm
    have h2 : (π₀ c * π₀ b) ^ k = (π₀ c * π₀ b) ^ M := by
      rw [h1, ← map_zpow, ← map_zpow]
      have h3 := (hK1 _).2 k2
      have h4 := (hK1 _).2 hrρ
      rw [hM] at h4
      rw [map_mul, map_mul _ _ b] at h3 h4
      exact mul_right_cancel (mul_left_cancel (h3.trans h4.symm))
    have h5 : (n : ℤ) ∣ k - M := by
      rw [← hord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, h2, mul_inv_cancel]
    have h6 : k = M := by
      have := Int.eq_zero_of_abs_lt_dvd h5 (by have := abs_sub k M; omega)
      omega
    rw [h6, ← hM] at k3; exact k3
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
  have O : OddNormal a b c m := ⟨m0, ⟨_, by rw [hmc, mul_comm]⟩, by
    have := norm1; rw [e'] at this; exact this, by
    rw [← Nat.card_zpowers]
    have : Nat.card (Subgroup.zpowers ((b * c) ^ m)) = Nat.card K₁ := by rw [e']
    rw [this, hK₁, Nat.card_zpowers]; exact hodd⟩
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
  have hL₀ := ReflDense.col_quot hπ₀ hKD₀ hL
  rw [← hDD] at H₀ E R' hv₀ hD hL₀
  obtain ⟨cq, e₁, hE⟩ := exists_ears (θ := θ) (χq := χ₀) Hq Iq ya yb yc R hθ hKθ H₀ I₀ za zb zc E R' hv₀ hD
    hL₀ (by rw [← hord] at hm0; exact hm0) (by rw [← hord] at hm; exact hm)
  exact OverlapDense.ears_lift O H I xb xc hπ (hk.trans e') Hq Iq hE

/-- **Few common neighbours.** `D = ⟨b, c⟩`; `r ∈ D ∩ aDa` is a reflection and `(rb)² ∉ K₀`. Points on a
common hexagon have at most `L` common neighbours. -/
theorem hamilton_cycle_of_few {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm0 : 10 ^ 64 ≤ orderOf (b * c) / Nat.card K₀) (hm : 10 ^ 35 * L ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hev : ∀ k : ℤ, 2 * |k| < ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) → r * ((c * b) ^ k * b) ∈ K₀ →
      Even (orderOf (a * ((c * b) ^ k * b) * (a * ((c * b) ^ k * b))))
  · exact EvenSparse.hamilton_cycle_of_even_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL
      (by omega) hev
  · push Not at hev
    obtain ⟨k, h4, h5, h6⟩ := hev
    exact hamilton_cycle_of_odd_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm0 hm
      ⟨k, h4, h5, by simpa using h6⟩

/-- **A reflection `r` with `(rb)² ∉ K₀`.** `D = ⟨b, c⟩`, `r ∈ D ∩ aDa` is a reflection of `D`, `K₀` consists of
the rotations in `D ∩ aDa`, and `|bc|/|K₀| ≥ 10³⁵⁴`: then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hm : 10 ^ 354 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  EvenFull.hamilton_cycle_of_few_case ha hb hc hab hac hbc hgen h3 hr hrot har hK hm fun _ hL h =>
    hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans hm) h

end EvenLast
