import ReflCells.LInst
import ReflCells.Main3

/-! `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`, and
`m' = |bc|/|K₀|` is odd and not prime to `k`, where `r = (cb)ᵏ b` modulo `K₀`: the Cayley graph has a Hamilton cycle, except
perhaps for `m' = 45` with `3 ∣ k`, `5 ∤ k`, `9 ∤ k`. -/

namespace ReflCells

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflCubic
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **Three chains.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, `m' = |bc|/|K₀| = 15` or `21`, and modulo `K₀` `r = (cb)ᵏ b` where `k` is a multiple of 3 and not of `m'/3`.
Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_chains {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {m : ℕ} (hm : m = 5 ∨ m = 7)
    (h9 : orderOf (b * c) / Nat.card K₀ = 3 * m) {k₀ : ℤ} (hk₀ : r * ((c * b) ^ k₀ * b) ∈ K₀) (h31 : 3 ∣ k₀) (h32 : ¬ (m : ℤ) ∣ k₀) :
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
  rw [h9] at hord
  have hbip' := hbip
  have hL' : ColCommon a (Subgroup.closure {b, c}) 2 := by
    refine col_two_of_not_coprime I braid hgen hbip haD hr hrot har hK h2 hk₀ ?_ ?_ ?_
    · rw [h9]
      intro h
      have h5 := Int.isCoprime_iff_gcd_eq_one.1 h
      have h6 : (3 : ℤ) ∣ (Int.gcd k₀ (3 * m : ℕ) : ℤ) := Int.dvd_coe_gcd h31 ⟨m, by push_cast; ring⟩
      rw [h5] at h6
      have := Int.le_of_dvd (by norm_num) h6
      omega
    · rw [h9]; rcases hm with rfl | rfl <;> decide
    · rw [h9]; intro h; omega
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h8 := ReflTiny.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL') (by rw [hord]; rcases hm with rfl | rfl <;> decide)
    fun l h1 h2 _ h3 => by rw [hord]; exact ReflMini.num_two (by omega) h1 h2 h3
  rw [hord, ← Nat.card_congr φ] at h8
  have hpow : ∀ j : ℤ, (c * b) ^ (((3 * m : ℕ) : ℤ) * j) ∈ K₀ := by
    intro j
    have h9 : (c * b : G) ^ ((3 * m : ℕ) : ℤ) ∈ K₀ := by
      have h10 : (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ (3 * m) = 1 := by
        rw [← hord]; exact pow_orderOf_eq_one _
      rw [← map_mul, ← map_pow] at h10
      have h11 : (c * b : G) ^ (3 * m) ∈ K₀ := (QuotientGroup.eq_one_iff _).1 h10
      rw [zpow_natCast]; exact h11
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h9 j
  have hk' : ∀ j : ℤ, r * ((c * b) ^ (k₀ + ((3 * m : ℕ) : ℤ) * j) * b) ∈ K₀ := by
    intro j
    have e : r * ((c * b) ^ (k₀ + ((3 * m : ℕ) : ℤ) * j) * b) = r * ((c * b) ^ k₀ * b) * (b * (c * b) ^ (((3 * m : ℕ) : ℤ) * j) * b⁻¹) := by
      rw [zpow_add, inv_eq_of_mul_eq_one_left H.b2]
      simp only [mul_assoc]
      rw [← mul_assoc b b, H.b2, one_mul]
    rw [e]
    exact mul_mem hk₀ (hn.conj_mem _ (hpow j) _)
  have key : ∃ κ : ℕ, (m = 5 ∧ (κ = 3 ∨ κ = 6) ∨ m = 7 ∧ (κ = 3 ∨ κ = 6 ∨ κ = 9)) ∧ ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = κ := by
    obtain ⟨j, hj⟩ : ∃ j : ℤ, m = 5 ∧ (|k₀ + 15 * j| = 3 ∨ |k₀ + 15 * j| = 6) ∨
        m = 7 ∧ (|k₀ + 21 * j| = 3 ∨ |k₀ + 21 * j| = 6 ∨ |k₀ + 21 * j| = 9) := by
      rcases hm with rfl | rfl
      · refine ⟨-((k₀ + 7) / 15), Or.inl ⟨rfl, ?_⟩⟩
        rw [abs_eq (by norm_num), abs_eq (by norm_num)]
        push_cast at h32
        omega
      · refine ⟨-((k₀ + 10) / 21), Or.inr ⟨rfl, ?_⟩⟩
        rw [abs_eq (by norm_num), abs_eq (by norm_num), abs_eq (by norm_num)]
        push_cast at h32
        omega
    have h5 := hk' j
    rcases hj with ⟨rfl, h | h⟩ | ⟨rfl, h | h | h⟩
    · exact ⟨3, by omega, _, h5, h⟩
    · exact ⟨6, by omega, _, h5, h⟩
    · exact ⟨3, by omega, _, h5, h⟩
    · exact ⟨6, by omega, _, h5, h⟩
    · exact ⟨9, by omega, _, h5, h⟩
  obtain ⟨κ, hκ, key⟩ := key
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL' (κ := κ) key (by rw [h9]; omega)
    (by have := min_le_left 2 (κ - 1); omega) (fun _ h6 => by omega) ?_
  intro Q _ _ a' b' c' D' χ' r' n₁ g i neg H I xa xb xc E R hL hD hord' hi hv
  rw [h9] at hord'
  have h10 := turn_eq H xb xc E R
  exact tree_l H I xa xb xc E R hL hD hord' hi (by omega) hκ hv

/-- **`k` not prime to the index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, `(rb)² ∉ K₀`, and modulo `K₀` `r = (cb)ᵏ b` with `k` not prime to `m' = |bc|/|K₀|`. If `m'` is odd, then the Cayley
graph has a Hamilton cycle; for `m' = 45` it is assumed that 5 or 9 divides `k`. -/
theorem hamilton_cycle_of_gcd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : ¬ IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ))
    (h45 : orderOf (b * c) / Nat.card K₀ = 45 → 5 ∣ k ∨ 9 ∣ k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have main : ∀ m : ℕ, m = 5 ∨ m = 7 → orderOf (b * c) / Nat.card K₀ = 3 * m →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    intro m hm h9
    by_cases h5 : (m : ℤ) ∣ k
    · exact hamilton_cycle_of_tetrahedra ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hm h9 hk h5
    by_cases h6 : 3 ∣ k
    · exact hamilton_cycle_of_chains ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hm h9 hk h6 h5
    exfalso
    refine hco ?_
    rw [h9]
    have p3 : Prime ((3 : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num)
    have pm : Prime (m : ℤ) := Nat.prime_iff_prime_int.1 (by rcases hm with rfl | rfl <;> norm_num)
    push_cast
    exact (IsCoprime.mul_left ((p3.coprime_iff_not_dvd).2 h6) ((pm.coprime_iff_not_dvd).2 h5)).symm
  by_cases h15 : orderOf (b * c) / Nat.card K₀ = 15
  · exact main 5 (Or.inl rfl) h15
  by_cases h21 : orderOf (b * c) / Nat.card K₀ = 21
  · exact main 7 (Or.inr rfl) h21
  exact hamilton_cycle_of_not_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho hk hco h15 h21 h45

end ReflCells
