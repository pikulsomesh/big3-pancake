import ReflCubic.Main

/-! The corollary for a prime index: `k` is then prime to `m'` automatically. -/

namespace ReflCubic

open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **A prime index.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀` and `|bc|/|K₀|` is an odd prime. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_prime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hp : (orderOf (b * c) / Nat.card K₀).Prime) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    {k : ℤ} (hk : r = (c * b) ^ k * b) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have b2 : b * b = 1 := I.b2
  have hrr : r * r = 1 := by
    have e : b * (c * b) ^ k * b⁻¹ = ((c * b) ^ k)⁻¹ := by
      rw [← conj_zpow, ← inv_zpow]; congr 1
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left b2, inv_eq_of_mul_eq_one_left I.c2, mul_assoc, mul_assoc, b2, mul_one]
    rw [inv_eq_of_mul_eq_one_left b2] at e
    rw [hk, mul_assoc, ← mul_assoc b, e, mul_inv_cancel]
  refine hamilton_cycle_of_odd_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho
    (Or.inl (by rw [hp.primeFactors]; simp)) (k := k) (by rw [← hk, hrr]; exact one_mem _) ?_
  refine ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 fun h => h2 ?_).symm
  have hz : ∀ x ∈ Subgroup.zpowers (b * c), orderOf x ∣ Nat.card K₀ → x ∈ K₀ := by
    intro x hx hd
    have hle : K₀ ≤ Subgroup.zpowers (b * c) := fun y hy => ((hK y).1 hy).1
    have h1 : Nat.card (Subgroup.zpowers x) ∣ Nat.card K₀ := by rwa [Nat.card_zpowers]
    have h2 : Subgroup.zpowers x ≤ K₀ := by
      have c1 := IsCyclic.card_pow_eq_one_le (α := Subgroup.zpowers (b * c)) (Nat.card_pos (α := K₀))
      have hs : (Finset.univ.filter fun y : Subgroup.zpowers (b * c) => (y : G) ∈ K₀) ⊆
          Finset.univ.filter fun y : Subgroup.zpowers (b * c) => y ^ Nat.card K₀ = 1 := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have h5 := congrArg Subtype.val (pow_card_eq_one' (G := K₀) (x := ⟨y, hy⟩))
        refine Subtype.ext ?_
        rw [Subgroup.coe_pow] at h5 ⊢
        exact h5
      have hcd : (Finset.univ.filter fun y : Subgroup.zpowers (b * c) => (y : G) ∈ K₀).card = Nat.card K₀ := by
        rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
        exact Fintype.card_congr ⟨fun y => ⟨y.1.1, y.2⟩, fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩, fun _ => rfl, fun _ => rfl⟩
      have he := Finset.eq_of_subset_of_card_le hs (by rw [hcd]; convert c1)
      rw [Subgroup.zpowers_le]
      have hx' : (⟨x, hx⟩ : Subgroup.zpowers (b * c)) ∈
          Finset.univ.filter fun y : Subgroup.zpowers (b * c) => (y : G) ∈ K₀ := by
        rw [he, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Subtype.ext (by simpa using orderOf_dvd_iff_pow_eq_one.1 hd)⟩
      simpa using hx'
    exact h2 (Subgroup.mem_zpowers x)
  have hcb : (b * c : G)⁻¹ = c * b := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left b2, inv_eq_of_mul_eq_one_left I.c2]
  have hrb : (r * b) ^ 2 = (c * b) ^ (2 * k) := by
    rw [hk, mul_assoc, b2, mul_one, mul_comm, zpow_mul]; norm_cast
  rw [hrb]
  refine hz _ (by rw [← hcb]; exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers _)) _) ?_
  obtain ⟨j, hj⟩ := h
  have hdv : Nat.card K₀ ∣ orderOf (b * c) := by
    rw [← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le fun y hy => ((hK y).1 hy).1
  rw [orderOf_dvd_iff_pow_eq_one, ← zpow_natCast, ← zpow_mul, hj]
  have : (2 * (((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) * j) * (Nat.card K₀ : ℤ)) = (orderOf (b * c) : ℤ) * (2 * j) := by
    conv_rhs => rw [← Nat.div_mul_cancel hdv]
    push_cast; ring
  rw [this, zpow_mul, ← hcb, inv_zpow, zpow_natCast, pow_orderOf_eq_one, inv_one, one_zpow]

end ReflCubic
