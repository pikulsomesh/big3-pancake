import ReflCells45.Tree
import ReflCells.All
import ReflEvenCubic.Geo

/-! The index `m' = |bc|/|K₀| = 45` with `3 ∣ k`, and all odd indices `m'` without a condition for 45. -/

namespace ReflCells45

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **The index 45.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, `|bc|/|K₀| = 45`, and modulo `K₀` `r = (cb)ᵏ b` with `3 ∣ k`. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_45 {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (h45 : orderOf (b * c) / Nat.card K₀ = 45)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (h3k : 3 ∣ k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hL' : ColCommon a (Subgroup.closure {b, c}) 4 := by
    refine (ReflLift.col_map hπ₀ hKD).1 (ReflLift.col_mono (ReflLift.col_odd H₀ za zb zc E (by rwa [hord])) ?_)
    rw [hord, h45]
    have : (Nat.primeFactors 45).card ≤ 2 := by decide +kernel
    exact (Nat.pow_le_pow_right two_pos this).trans (by norm_num)
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h8 := ReflEvenCubic.v_ge3 H₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL')
  rw [hord, ← Nat.card_congr φ] at h8
  set m := orderOf (b * c) / Nat.card K₀ with hm
  have ho1 := ho
  obtain ⟨o, ho⟩ := ho
  obtain ⟨o', hv⟩ := hv
  -- the smaller turn
  have hpow : ∀ j : ℤ, (c * b) ^ ((m : ℤ) * j) ∈ K₀ := by
    intro j
    have h9 : (c * b : G) ^ (m : ℤ) ∈ K₀ := by
      have h10 : (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ m = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      rw [← map_mul, ← map_pow] at h10
      rw [zpow_natCast]
      exact (QuotientGroup.eq_one_iff _).1 h10
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h9 j
  have hk' : ∀ j : ℤ, r * ((c * b) ^ (k + m * j) * b) ∈ K₀ := by
    intro j
    have e : r * ((c * b) ^ (k + m * j) * b) = r * ((c * b) ^ k * b) * (b * (c * b) ^ ((m : ℤ) * j) * b⁻¹) := by
      rw [zpow_add, inv_eq_of_mul_eq_one_left H.b2]
      simp only [mul_assoc]
      rw [← mul_assoc b b, H.b2, one_mul]
    rw [e]
    exact mul_mem hk (hn.conj_mem _ (hpow j) _)
  have fin : ∀ j : ℤ, 2 * |k + m * j| < m → ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
    intro j hj
    have h12 : 3 ∣ k + m * j := dvd_add h3k (Dvd.dvd.mul_right (by rw [h45]; norm_num) j)
    have hκ3 : 3 ∣ (k + m * j).natAbs := by omega
    have h11 : ((k + m * j).natAbs : ℤ) = |k + m * j| := Int.natCast_natAbs _
    have h13 : 2 * (k + m * j).natAbs < m := by omega
    clear h12 hj
    generalize hκ : (k + m * j).natAbs = κ at h11 h13 hκ3
    refine ReflCubic.hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL'
      (κ := κ) ⟨k + m * j, hk' j, h11.symm⟩ (by omega) (by
        have := min_le_left 4 (κ - 1); omega) (fun h1 h2 => by omega) ?_
    intro Q _ _ a' b' c' D' χ' r' n' g i neg H I xa xb xc E R hL hD hord' hi hv
    exact tree_45 H I xa xb xc E R hL hD (by rw [hord']; exact h45) hv
  have m0 : (0 : ℤ) < m := by omega
  have e1 := Int.emod_add_mul_ediv k m
  have e2 := Int.emod_nonneg k m0.ne'
  have e3 := Int.emod_lt_of_pos k m0
  by_cases h9 : 2 * (k % m) < m
  · refine fin (-(k / m)) ?_
    have : k + m * (-(k / m)) = k % m := by rw [mul_neg]; omega
    rw [this, abs_of_nonneg e2]; exact h9
  · refine fin (-(k / m) - 1) ?_
    have : k + m * (-(k / m) - 1) = k % m - m := by rw [mul_sub, mul_neg, mul_one]; omega
    rw [this, abs_of_neg (by omega)]; omega

/-- **An odd index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, and `m' = |bc|/|K₀|` is odd; modulo `K₀` `r = (cb)ᵏ b`. Then the Cayley graph has a Hamilton cycle, where one
thing is assumed. If `k` is prime to `m'`, `m'` has two prime divisors, 3 divides `|K₀|` and 6 divides the number of points,
then this number is at least `3m' - 3`. -/
theorem hamilton_cycle_of_odd_index' {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀)
    (hmany : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ) → 2 ≤ (orderOf (b * c) / Nat.card K₀).primeFactors.card →
      3 ∣ Nat.card K₀ → 6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)
  · exact ReflCubic.hamilton_cycle_of_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (hmany hco) hk hco
  by_cases h : orderOf (b * c) / Nat.card K₀ = 45 → 5 ∣ k ∨ 9 ∣ k
  · exact ReflCells.hamilton_cycle_of_gcd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho hk hco h
  push Not at h
  obtain ⟨h1, h5, h9⟩ := h
  have h3k : 3 ∣ k := by
    by_contra h6
    refine hco ?_
    rw [h1]
    have p3 : Prime ((3 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num)
    have p5 : Prime ((5 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num)
    have e : ((45 : ℕ) : ℤ) = (3 : ℕ) * (3 : ℕ) * (5 : ℕ) := by norm_num
    rw [e]
    have q3 := (p3.coprime_iff_not_dvd).2 h6
    exact (IsCoprime.mul_left (IsCoprime.mul_left q3 q3) ((p5.coprime_iff_not_dvd).2 h5)).symm
  exact hamilton_cycle_of_45 ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho h1 hk h3k

end ReflCells45
