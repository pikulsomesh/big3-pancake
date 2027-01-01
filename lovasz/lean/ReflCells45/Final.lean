import ReflCells45.Corner

/-! **Every odd index `m' = |bc|/|K₀|`**, without any other condition. -/

namespace ReflCells45

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **Every odd index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations, and
`|bc|/|K₀|` is odd. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (ho : Odd (orderOf (b * c) / Nat.card K₀)) :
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
  -- `(rb)²` is not in `K₀`
  have h2 : (r * b) ^ 2 ∉ K₀ := by
    intro h2
    have h5 : χ (r * b) = 1 := by
      rcases Int.units_eq_one_or (χ r) with h6 | h6
      · exact absurd (ReflEvenCore.mem_rot H I xa xb xc hr h6) hrot
      · rw [map_mul, h6, xb]; decide
    have h6 := ReflEvenCore.mem_rot H I xa xb xc (mul_mem hr H.b_mem) h5
    have h7 : (r * b) ^ (orderOf (b * c) / Nat.card K₀) ∈ K₀ := by
      have hle : K₀ ≤ Subgroup.zpowers (b * c) := fun y hy => ((hK y).1 hy).1
      haveI : (K₀.subgroupOf (Subgroup.zpowers (b * c))).Normal := inferInstance
      have h8 := (K₀.subgroupOf (Subgroup.zpowers (b * c))).pow_index_mem ⟨_, h6⟩
      have h9 := (K₀.subgroupOf (Subgroup.zpowers (b * c))).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, Nat.card_zpowers] at h9
      rw [← h9, Nat.mul_div_cancel_left _ Nat.card_pos]
      exact h8
    have h10 : r * b ∈ K₀ := by
      obtain ⟨t, ht⟩ := ho
      rw [ht, pow_succ, pow_mul] at h7
      exact (Subgroup.mul_mem_cancel_left _ (pow_mem h2 t)).1 h7
    have h11 := ((hK _).1 h10).2
    have h12 : a * b * a ∈ Subgroup.closure ({b, c} : Set G) := by
      have := mul_mem (inv_mem har) h11
      have e : (a * r * a)⁻¹ * (a * (r * b) * a) = a⁻¹ * b * a := by group
      rwa [e, inv_eq_of_mul_eq_one_left I.a2] at this
    have h13 : a = b * (a * b * a) * b := by
      have h14 : a * b * a = b * a * b := by have := H.aba 1; simpa only [one_mul] using this
      rw [h14]
      calc a = (b * b) * a * (b * b) := by rw [I.b2, one_mul, mul_one]
        _ = b * (b * a * b) * b := by simp only [mul_assoc]
    exact haD (by rw [h13]; exact mul_mem (mul_mem H.b_mem h12) H.b_mem)
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hk : r * ((c * b) ^ (n' : ℤ) * b) ∈ K₀ := by
    refine (QuotientGroup.eq_one_iff _).1 ?_
    have e2 : QuotientGroup.mk' K₀ r * ((QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ (n' : ℤ) * QuotientGroup.mk' K₀ b) = 1 := by
      rw [zpow_natCast, ← E.eq]; exact E.sq
    rw [← map_mul, ← map_zpow, ← map_mul, ← map_mul] at e2
    exact e2
  by_cases h47 : 47 ≤ orderOf (b * c) / Nat.card K₀
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inr (Or.inl h47))
  refine hamilton_cycle_of_odd_index' ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho hk fun hco hw _ h6 => ?_
  have key : ∀ m < 47, Odd m → 2 ≤ m.primeFactors.card →
      15 ≤ m ∧ m.primeFactors.card ≤ 2 ∧ m ∈ [15, 21, 33, 35, 39, 45] := by decide +kernel
  obtain ⟨m15, h5, hm⟩ := key _ (by omega) ho hw
  have hL : ColCommon (QuotientGroup.mk' K₀ a) ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) 4 := by
    refine ReflLift.col_mono (ReflLift.col_odd H₀ za zb zc E (by rwa [hord])) ?_
    rw [hord]
    exact (Nat.pow_le_pow_right two_pos h5).trans (by norm_num)
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h8 := ReflEvenCubic.v_ge3 H₀ za zb zc E hL
  rw [hord, ← Nat.card_congr φ] at h8
  by_contra hlt
  refine corner H₀ I₀ za zb zc E (by rw [hord]; exact hm) ?_ ?_
  · rw [hord]
    exact Nat.isCoprime_iff_coprime.1 hco
  · rw [hord, ← Nat.card_congr φ]
    obtain ⟨o, ho⟩ := ho
    omega

end ReflCells45
