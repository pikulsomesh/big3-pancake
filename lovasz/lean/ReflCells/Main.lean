import ReflCells.Inst
import ReflCubic.Main4

/-! `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`, and
`|bc| = 9 |K₀|`: the Cayley graph has a Hamilton cycle. -/

namespace ReflCells

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflCubic
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **Index nine.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, and `|bc|/|K₀| = 9`. Then the Cayley graph has a Hamilton cycle. There is no condition on `r` or `K₀`. -/
theorem hamilton_cycle_of_nine {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (h9 : orderOf (b * c) / Nat.card K₀ = 9) :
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
  have ho9 : Odd 9 := by decide
  have pf : (Nat.primeFactors 9).card ≤ 1 := by decide +kernel
  have hL' : ColCommon a (Subgroup.closure {b, c}) 2 := by
    refine (ReflLift.col_map hπ₀ hKD).1 (ReflLift.col_mono (ReflLift.col_odd H₀ za zb zc E (by rwa [hord])) ?_)
    rw [hord]
    exact (Nat.pow_le_pow_right two_pos pf).trans (by norm_num)
  -- `r` as a power of `cb` times `b`
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ := by
    refine ⟨n', ?_⟩
    have h4 : QuotientGroup.mk' K₀ (r * ((c * b) ^ (n' : ℤ) * b)) = 1 := by
      rw [map_mul, map_mul, map_zpow, map_mul, zpow_natCast, ← E.eq]; exact E.sq
    exact (QuotientGroup.eq_one_iff _).1 h4
  by_cases hco : IsCoprime k₀ (9 : ℤ)
  · exact hamilton_cycle_of_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by rw [h9]; exact ho9)
      (fun h => by rw [h9] at h; omega) hk₀ (by rw [h9]; exact hco)
  have h31 : (3 : ℤ) ∣ k₀ := by
    by_contra h
    refine hco ?_
    have h5 : IsCoprime k₀ (3 : ℤ) := ((Int.prime_three.coprime_iff_not_dvd).2 h).symm
    have := h5.pow_right (n := 2)
    norm_num at this
    exact this
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h8 := v_ge H₀ za zb zc E (ReflLift.col_mono ((ReflLift.col_map hπ₀ hKD).2 hL') (by norm_num))
  rw [hord, ← Nat.card_congr φ] at h8
  obtain ⟨o', hv⟩ := hv
  have hpow : ∀ j : ℤ, (c * b) ^ ((9 : ℤ) * j) ∈ K₀ := by
    intro j
    have h9 : (c * b : G) ^ (9 : ℤ) ∈ K₀ := by
      have h10 : (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ 9 = 1 := by
        rw [← hord]; exact pow_orderOf_eq_one _
      rw [← map_mul, ← map_pow] at h10
      have h11 : (c * b : G) ^ 9 ∈ K₀ := (QuotientGroup.eq_one_iff _).1 h10
      exact_mod_cast h11
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h9 j
  have hk' : ∀ j : ℤ, r * ((c * b) ^ (k₀ + 9 * j) * b) ∈ K₀ := by
    intro j
    have e : r * ((c * b) ^ (k₀ + 9 * j) * b) = r * ((c * b) ^ k₀ * b) * (b * (c * b) ^ ((9 : ℤ) * j) * b⁻¹) := by
      rw [zpow_add, inv_eq_of_mul_eq_one_left H.b2]
      simp only [mul_assoc]
      rw [← mul_assoc b b, H.b2, one_mul]
    rw [e]
    exact mul_mem hk₀ (hn.conj_mem _ (hpow j) _)
  have key : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = (3 : ℕ) := by
    obtain ⟨q, hq⟩ := h31
    have h0 : k₀ % 9 ≠ 0 := by
      intro h
      have h5 := hk' (-(k₀ / 9))
      rw [show k₀ + 9 * (-(k₀ / 9)) = 0 by omega, zpow_zero, one_mul] at h5
      exact h2 (Subgroup.pow_mem _ h5 2)
    have h6 : k₀ % 9 = 3 ∨ k₀ % 9 = 6 := by omega
    rcases h6 with h6 | h6
    · refine ⟨_, hk' (-(k₀ / 9)), ?_⟩
      rw [show k₀ + 9 * (-(k₀ / 9)) = 3 by omega]; rfl
    · refine ⟨_, hk' (-(k₀ / 9) - 1), ?_⟩
      rw [show k₀ + 9 * (-(k₀ / 9) - 1) = -3 by omega]; rfl
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL' (κ := 3) key (by rw [h9]; norm_num)
    (by have := min_le_left 2 (3 - 1); omega) (fun _ h6 => by omega) ?_
  intro Q _ _ a' b' c' D' χ' r' n₁ g i neg H I xa xb xc E R hL hD hord' hi hv
  rw [h9] at hord'
  refine tree9 H I xa xb xc E R hL hD hord' ?_ (by omega) hv
  rcases turn_eq H xb xc E R with h | h <;> omega

end ReflCells
