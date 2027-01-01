import ReflOddAll.Lift
import ReflLift.Numbers
import ReflLift.Many
import ReflLift.Three
import ReflOdd.Tree
import EvenHalf.Alg
import EvenSparse.Setup

/-! `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`. The order `|bc|/|K₀|`
may be even or odd, and `K₀` is any group. The tree of hexagons of `ReflFine` is used in `G/K₀` and carried over to
`G/⟨(aρ)²⟩`, where the curve is closed; the hexagons are then switched in some of their lifts to `G`. -/

namespace ReflLift

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore ReflOdd
open ReflOddAll (Cxt exists_one_cycle)
open OddOverlap (Ker least OddNormal)
open Dense (ColCommon)
open Reflection (exists_fl mem_of_map cyl cyl_eq Cyl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- Common neighbours in a quotient. -/
lemma col_map {G Q : Type u} [Group G] [Group Q] {a : G} {D : Subgroup G} {π : G →* Q} (hπ : Function.Surjective π)
    (hK : π.ker ≤ D) {L : ℕ} : ColCommon (π a) (D.map π) L ↔ ColCommon a D L := by
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points (D := D) hπ hK
  have h1 : ∀ p q, Nb (π a) (D.map π) (φ p) (φ q) ↔ Nb a D p q := by
    intro p q
    constructor
    · rintro ⟨y, h1, h2⟩
      obtain ⟨x, rfl⟩ := hπ y
      refine ⟨x, φ.injective ((hφ x).trans h1), φ.injective ((hφ _).trans ?_)⟩
      rw [map_mul]; exact h2
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨π x, (hφ x).symm, by rw [← map_mul]; exact (hφ _).symm⟩
  have h2 : ∀ p q, {r | Nb (π a) (D.map π) (φ p) r ∧ Nb (π a) (D.map π) (φ q) r}.ncard =
      {r | Nb a D p r ∧ Nb a D q r}.ncard := by
    intro p q
    rw [← Set.ncard_image_of_injective _ φ.injective]
    congr 1
    ext r
    obtain ⟨r, rfl⟩ := φ.surjective r
    simp only [Set.mem_setOf_eq, h1, Set.mem_image, φ.injective.eq_iff, exists_eq_right]
  constructor
  · intro h p q hpq
    rw [← h2]; exact h _ _ ((h1 _ _).2 hpq)
  · intro h p q hpq
    obtain ⟨p, rfl⟩ := φ.surjective p
    obtain ⟨q, rfl⟩ := φ.surjective q
    rw [h2]; exact h _ _ ((h1 _ _).1 hpq)

/-- **The quotient by `K₀`.** -/
lemma setup {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} (H : Pts a b c (Subgroup.closure {b, c}))
    (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) : ∃ (_ : K₀.Normal) (χ₀ : G ⧸ K₀ →* ℤˣ) (n' : ℕ),
      Function.Surjective (QuotientGroup.mk' K₀) ∧ (QuotientGroup.mk' K₀).ker ≤ Subgroup.closure {b, c} ∧
      Pts (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c)
        ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) ∧
      Invs (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c) ∧
      χ₀ (QuotientGroup.mk' K₀ a) = -1 ∧ χ₀ (QuotientGroup.mk' K₀ b) = -1 ∧ χ₀ (QuotientGroup.mk' K₀ c) = -1 ∧
      Reflection.Fl (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c)
        ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) χ₀ (QuotientGroup.mk' K₀ r) n' ∧
      orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) = orderOf (b * c) / Nat.card K₀ := by
  have hrotK : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have hnorm : K₀.Normal := normal_K H I xa xb xc hK
  have hq : 0 < Nat.card K₀ := Nat.card_pos
  obtain ⟨n, n0, hn, e⟩ := ker_form hrotK
  have hn' : orderOf (b * c) / Nat.card K₀ = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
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
  exact ⟨hnorm, χ₀, n', hπ₀, hKD₀, H₀, I₀, za, zb, zc, E, hord.trans hn'.symm⟩

/-- **Few common neighbours, any index.** `K₀` is any group and `m' = |bc|/|K₀|` may be even or odd. Points on a common
hexagon have at most `L` common neighbours. If `|K₀|` is divisible by 3, it is also assumed that there are more than
`3m' + 1` points. -/
theorem hamilton_cycle_of_points {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (h85 : 85 ≤ orderOf (b * c) / Nat.card K₀) (h18 : 18 * L + 21 ≤ orderOf (b * c) / Nat.card K₀)
    (hQ : L * L + 8 * L + 32 ≤ orderOf (b * c) / Nat.card K₀)
    (hmany : 3 ∣ Nat.card K₀ → 3 * (orderOf (b * c) / Nat.card K₀) + 2 ≤ Nat.card (G ⧸ Subgroup.closure {b, c})) :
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
  rw [hn'] at h85 h18 hQ hmany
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
  obtain ⟨M, hM, hM1, hM2⟩ : ∃ M : ℤ, ρ = (c * b) ^ M * b ∧ |M| = N ∧ (neg → M < 0) := by
    by_cases h : neg
    · refine ⟨-N, ?_, by simp, fun _ => by omega⟩
      have h1 : ρ * b = ((c * b) ^ N)⁻¹ := eq_inv_of_mul_eq_one_left (r6 h)
      rw [zpow_neg, zpow_natCast, ← h1, mul_assoc, H.b2, mul_one]
    · exact ⟨N, by rw [zpow_natCast]; exact r4 h, by simp, fun h' => absurd h' h⟩
  have hrρ : r * ρ ∈ K₀ := by
    rw [← hK1, map_mul, r8]; exact E.sq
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
  have hL := (col_map hπ₀ hKD₀).2 hL
  rw [hg] at W₀
  rw [← hDD] at H₀ E R' W₀ hv₀ hD hL
  obtain ⟨S, s1, s2, s3, s4⟩ := tree H₀ I₀ za zb zc E R' hL hD (by rwa [hord]) (by rwa [hord]) (by rwa [hord]) hv₀
  -- the tree in `G/K₁`
  obtain ⟨S', t1, -, t3, t4, t5, t6⟩ := EvenLast.lift_tree (θ := θ) (χq := χ₀) Hq Iq ya yb yc R hθ hKθ H₀ I₀
    za zb zc W₀ s1 s2 s3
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
  -- the end of the lift of the curve
  set ζ := (c * b) ^ M₁ with hζ
  have hgk : ∀ κ ∈ π.ker, ∃ j : ℤ, κ = (dat a b ρ neg 0 * ste a b c (fun _ => N - 1) (fun _ => neg) *
      ste a b c (fun _ => N - 1) (fun _ => neg) * (dat a b ρ neg 0)⁻¹) ^ j := fun κ hκ =>
    turn_gen H N0 r3 r4 r5 r6 (by rwa [← hK₁, ← hk])
  have hkζ : π.ker = Subgroup.zpowers ζ := hk.trans hkz
  have g0π : π (dat a b ρ neg 0) = dat (π a) (π b) (π ρ) neg 0 := dat_map π 0
  obtain ⟨t, ht⟩ : ∃ t : ℤ, dat a b ρ neg 0 * ste a b c (fun _ => N - 1) (fun _ => neg) *
      ste a b c (fun _ => N - 1) (fun _ => neg) * (dat a b ρ neg 0)⁻¹ = ζ ^ t := by
    have h5 := ste_pt Hq yb yc R (ste_pt Hq yb yc R g0π)
    rw [(Reflection.u1 0).2] at h5
    have h6 : dat a b ρ neg 0 * ste a b c (fun _ => N - 1) (fun _ => neg) *
      ste a b c (fun _ => N - 1) (fun _ => neg) * (dat a b ρ neg 0)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, h5, map_inv, g0π, mul_inv_cancel]
    rw [hkζ] at h6
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 h6
    exact ⟨t, ht.symm⟩
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ hKD
  have hζK : ζ ∈ K₀ := h10 (by rw [hkz]; exact Subgroup.mem_zpowers _)
  have hbcζ : b * c ∉ Subgroup.zpowers ζ := fun h => hbcK (h10 (by rw [hkz]; exact h))
  have X : Cxt a b c (Subgroup.closure {b, c}) π χ χq (dat (π a) (π b) (π ρ) neg) (fun _ => N - 1)
      (fun _ => neg) ζ (dat a b ρ neg 0) t S' :=
    ⟨H, I, xa, xb, xc, hπ, Iq, Hq, ya, yb, yc, R, hkζ, rfl, hbcζ, fun x hx' => by
        have h1 := EvenHalf.conj_K H I xa xb xc hK hζK x
        rw [← hχq, hx'] at h1
        simpa using mul_inv_eq_iff_eq_mul.1 h1, g0π, ht, t4, t5, t6,
      fun e he e' he' h => t3 e he e' he' (s4 _ (t1 e he) _ (t1 e' he')
        ((hx_iff H₀).1 (OddOverlap.map_hexagon (π := θ) ((hx_iff Hq).2 h))))⟩
  have hcard : Nat.card ((G ⧸ K₁) ⧸ (Subgroup.closure {b, c}).map π) = Nat.card (G ⧸ Subgroup.closure {b, c}) :=
    (Nat.card_congr φ).symm
  have hθo : orderOf (θ (π c) * θ (π b)) = n := hord
  obtain ⟨w1, w2, w3, w4⟩ := wt_facts Hq Iq ya yb yc R hθ hKθ H₀ I₀ za zb zc W₀ E R' hL hD
    (by rwa [hθo]) (by rwa [hθo]) (by rwa [hθo])
  rw [hθo] at w3 w4
  rw [hcard] at w4
  have hu : ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → ¬ (p : ℤ) ∣ t := fun p pp hp h => by
    obtain ⟨j, hj⟩ := hgk ζ (by rw [hkζ]; exact Subgroup.mem_zpowers _)
    rw [ht, ← zpow_mul] at hj
    have h1 : ζ ^ (t * j - 1) = 1 := by rw [zpow_sub, ← hj, zpow_one, mul_inv_cancel]
    have h2 := (Int.natCast_dvd_natCast.2 hp).trans (orderOf_dvd_iff_zpow_eq_one.2 h1)
    have h3 := dvd_sub (h.mul_right j) h2
    rw [sub_sub_cancel] at h3
    exact pp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h3))
  have hv2 : 2 ∣ Nat.card ((G ⧸ K₁) ⧸ (Subgroup.closure {b, c}).map π) := by rw [hcard]; exact hv.two_dvd
  by_cases h33 : neg ∧ ¬ 3 ∣ orderOf ζ
  · exact one_cycle_no3 X h33.1 h33.2 hu hv2 w1
  refine exists_one_cycle X hu hv2 (fun hp => ?_) w1 w2 (by omega) fun hneg => ?_
  · rw [hcard]
    obtain ⟨s, hs⟩ := hp
    have h1 : M₁ ∣ orderOf (c * b) := by
      rw [hM₁, ← map_mul]; exact orderOf_map_dvd π _
    have h2 : orderOf (c * b) = 3 * (M₁ * s) := by
      have h3 := orderOf_pow_of_dvd (orderOf_pos _).ne' h1
      rw [← hζ, hs] at h3
      rw [← Nat.div_mul_cancel h1, ← h3]; ring
    refine EvenHalf.three_dvd H I xa xb xc rfl h2 ?_
    have h4 : Subgroup.zpowers ((c * b) ^ (M₁ * s)) ≤ K₀ := by
      rw [Subgroup.zpowers_le, pow_mul]
      exact Subgroup.pow_mem _ hζK _
    subst e; exact normal_sub hnorm h4
  · have h3 : 3 ∣ orderOf ζ := by
      by_contra h; exact h33 ⟨hneg, h⟩
    have many := hmany (h3.trans (Subgroup.orderOf_dvd_natCard K₀ hζK))
    rw [hcard]
    change Nat.card (G ⧸ Subgroup.closure {b, c}) ≤ Nat.card (Cyl (π a) (π b) (π c) (dat (π a) (π b) (π ρ) neg)
      (fun _ => N - 1) fun _ => neg) + n at w4
    omega

/-- **Few common neighbours, any index.** As before, with `28L + 4 ≤ m'` in place of the number of points. -/
theorem hamilton_cycle_of_few {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (h85 : 85 ≤ orderOf (b * c) / Nat.card K₀) (h18 : 18 * L + 21 ≤ orderOf (b * c) / Nat.card K₀)
    (hQ : L * L + 8 * L + 32 ≤ orderOf (b * c) / Nat.card K₀)
    (h28 : 3 ∣ Nat.card K₀ → 28 * L + 4 ≤ orderOf (b * c) / Nat.card K₀) :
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
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  refine hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL h85 h18 hQ fun h => ?_
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  rw [Nat.card_congr φ, ← hord]
  exact many_points H₀ I₀ za zb zc E ((col_map hπ₀ hKD).2 hL) (by rw [hord]; exact h28 h)

end ReflLift
