import ReflCubic.Inst4

/-! An odd index `m' ≥ 15` with at most four common neighbours, and the summary for odd `m'` and `k` prime to `m'`. -/

namespace ReflCubic

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **The number of points** is at least `2|bc| - 4`. -/
lemma v_ge {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
    (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Reflection.Fl a b c D χ r n)
    (hL : ColCommon a D 4) : 2 * orderOf (c * b) ≤ Nat.card (G ⧸ D) + 4 := by
  let N : G → Finset (G ⧸ D) := fun y => (Finset.range (orderOf (c * b))).image fun j : ℕ => pt a b c D y (j : ℤ)
  have hN : ∀ y, (N y).card = orderOf (c * b) := fun y => by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj l hl h
    have := pt_inj H xa xb xc E h
    rw [zpow_natCast, zpow_natCast] at this
    exact pow_injOn_Iio_orderOf (Finset.mem_range.1 (Finset.mem_coe.1 hj)) (Finset.mem_range.1 (Finset.mem_coe.1 hl)) this
  have h1 := Finset.card_union_add_card_inter (N 1) (N (1 * a))
  rw [hN, hN] at h1
  have h2 : (N 1 ∩ N (1 * a)).card ≤ 4 := by
    refine le_trans ?_ (hL ((1 : G) : G ⧸ D) ((1 * a : G) : G ⧸ D) ⟨1, rfl, rfl⟩)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun q hq => ?_) (Set.toFinite _)
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hq)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h3
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 h4
    exact ⟨nb_pt H xa xb xc E 1 _, by rw [← e]; exact nb_pt H xa xb xc E _ _⟩
  have h3 := Finset.card_le_univ (N 1 ∪ N (1 * a))
  rw [Nat.card_eq_fintype_card]
  omega

/-- **An odd index, more common neighbours.** `m' = |bc|/|K₀| ≥ 15` is odd, `r = (cb)ᵏ b` modulo `K₀` with `k` prime to
`m'`, and two points on a common hexagon have at most four common neighbours, for example if `m'` has at most two prime
divisors. If 3 divides `|K₀|` and 6 divides the number of points, this number is at least `3m' - 3`. Then the Cayley graph
has a Hamilton cycle. -/
theorem hamilton_cycle_of_four {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hL : (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 2 ∨ ColCommon a (Subgroup.closure {b, c}) 4)
    (h15 : 15 ≤ orderOf (b * c) / Nat.card K₀)
    (hmany : 3 ∣ Nat.card K₀ → 6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)) :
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
    rcases hL with hw | hL
    · refine (ReflLift.col_map hπ₀ hKD).1 (ReflLift.col_mono (ReflLift.col_odd H₀ za zb zc E (by rwa [hord])) ?_)
      rw [hord]
      exact (Nat.pow_le_pow_right two_pos hw).trans (by norm_num)
    · exact hL
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h8 := v_ge H₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL')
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
  have hco' : ∀ j : ℤ, IsCoprime (k + m * j) (m : ℤ) := fun j => hco.add_mul_left_left j
  have fin : ∀ j : ℤ, 2 * |k + m * j| < m → ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
    intro j hj
    have h10 := hco' j
    have h11 : ((k + m * j).natAbs : ℤ) = |k + m * j| := Int.natCast_natAbs _
    rw [Int.isCoprime_iff_gcd_eq_one] at h10
    have hco1 : Nat.Coprime (k + m * j).natAbs m := h10
    set κ := (k + m * j).natAbs with hκ
    refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL'
      (κ := κ) ⟨k + m * j, hk' j, by simp [hκ]⟩ (by omega) (by
        have := min_le_left 4 (κ - 1); omega) (fun h1 h2 => by have := hmany h1 h2; omega) ?_
    intro Q _ _ a' b' c' D' χ' r' n' g i neg H I xa xb xc E R hL hD hord' hi hv
    have hcop : Nat.Coprime (i 0 + 1) (orderOf (c' * b')) := by rw [hord', hi]; exact hco1
    refine tree4 H I xa xb xc E R hL hD ?_ (by rw [hord']; exact ho1) (by rw [hord']; exact h15) (fun h3m => ?_) hv
    · rcases turn_eq H xb xc E R with h | h
      · rw [h]; exact hcop
      · rw [← h, Nat.coprime_add_self_right] at hcop
        rw [← h, Nat.coprime_self_add_right]; exact hcop.symm
    · rw [← h3m] at hcop
      have h7 : i 0 + 1 = 1 := (Nat.Coprime.coprime_mul_left_right hcop).eq_one_of_dvd dvd_rfl
      rw [h7, hord'] at h3m
      omega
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

/-- **Every odd index, `k` prime to it.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, `(rb)² ∉ K₀`, `m' = |bc|/|K₀|` is odd, and modulo `K₀` `r = (cb)ᵏ b` with `k` prime to `m'`. Then the Cayley
graph has a Hamilton cycle; if 3 divides `|K₀|`, `m'` has two prime divisors and 6 divides the number of points, it is
assumed that this number is at least `3m' - 3`. -/
theorem hamilton_cycle_of_coprime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hmany : 2 ≤ (orderOf (b * c) / Nat.card K₀).primeFactors.card → 3 ∣ Nat.card K₀ →
      6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h1 : (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 1
  · exact hamilton_cycle_of_odd_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inl h1) hk hco
  by_cases h47 : 47 ≤ orderOf (b * c) / Nat.card K₀
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inr (Or.inl h47))
  have key : ∀ m < 47, Odd m → ¬ m.primeFactors.card ≤ 1 → 15 ≤ m ∧ m.primeFactors.card ≤ 2 := by decide +kernel
  obtain ⟨h4, h5⟩ := key _ (by omega) ho h1
  exact hamilton_cycle_of_four ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inl h5) h4 (hmany (by omega)) hk hco

end ReflCubic
