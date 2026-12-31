import ReflTop.Special
import ReflDense.Few
import ReflEvenCore.Curve

/-! A point that is in a band at `P_0` and in one at `P_1` belongs to a solution `e` of `(sᵉx)³ = 1` with
`|e| < N`, where `N` is the turn of the curve and one. -/

namespace ReflTop

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0 exists_choice2 exists_red
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H R xa xb xc E

/-- The points in a band at `P_0` and in one at `P_1`. -/
lemma cm_sol [Finite G] {N : ℕ} (hi : i 0 + 1 = N) (hp : ¬ neg 0 → n = N) (hq : neg 0 → n + N = orderOf (c * b)) :
    ∃ u : G, ∀ p, Cm a b c D g i p → ∃ e : ℤ, -(N : ℤ) < e ∧ e < N ∧ ReflDense.Sol (c * b) (a * r) e ∧
      p = ((u * (c * b) ^ e * a : G) : G ⧸ D) := by
  -- the second point of a hexagon
  have key : ∀ (v : G) (z : ℤ), ((v * (c * b) ^ z * b * a : G) : G ⧸ D) = (v * (c * b) ^ (z - n) * a : G) := by
    intro v z
    have hb : (c * b) ^ z * b = (c * b) ^ (z - n) * r := by
      rw [E.eq, ← zpow_natCast, ← mul_assoc, ← zpow_add, sub_add_cancel]
    have e1 : v * (c * b) ^ z * b * a = v * (c * b) ^ (z - n) * a * r := by
      rw [mul_assoc v, hb, ← mul_assoc v, mul_assoc _ r a, ← E.com, mul_assoc _ a r]
    rw [e1, QuotientGroup.mk_mul_of_mem _ E.mem]
  obtain ⟨t, h0, h1⟩ : ∃ t : ℤ, (g (0 + 1) : G ⧸ D) = (g 0 * (c * b) ^ t * a : G) ∧
      ((t = 0 ∧ n = N) ∨ (t = N ∧ n + N = orderOf (c * b))) := by
    by_cases h : neg 0
    · refine ⟨N, ?_, Or.inr ⟨rfl, hq h⟩⟩
      rw [R.next' 0 h, nxt, hi, zpow_natCast]
      rw [show g 0 * (c * b) ^ N * b * a * b * a = g 0 * (c * b) ^ N * (b * a * b) * a by
        simp only [mul_assoc], ← H.braid]
      rw [show g 0 * (c * b) ^ N * (a * b * a) * a = g 0 * (c * b) ^ N * a * b * (a * a) by
        simp only [mul_assoc], H.a2, mul_one, H.pb]
    · refine ⟨0, ?_, Or.inl ⟨rfl, hp h⟩⟩
      rw [R.next 0 h, nxt, hi, ← zpow_natCast, key, hp h, sub_self]
  refine ⟨g 0 * (c * b) ^ t, fun p hc => ?_⟩
  obtain ⟨q', h2⟩ := hc (0 + 1)
  have h2 := h2.nbr H xb xc E R
  obtain ⟨q, j, s, j0, hj, h3, -⟩ := hc 0
  have sm : ((c * b) ^ (orderOf (c * b) : ℤ) : G) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : ℤ, -(N : ℤ) < e ∧ e < N ∧
      p = ((g 0 * (c * b) ^ t * (c * b) ^ e * a : G) : G ⧸ D) := by
    cases s
    · have h4 : p = ((g 0 * (c * b) ^ (j : ℤ) * a : G) : G ⧸ D) := by rw [h3, zpow_natCast]; simp [nb]
      refine ⟨j - t, by omega, by omega, ?_⟩
      rw [h4, mul_assoc (g 0) ((c * b) ^ t), ← zpow_add, add_sub_cancel]
    · have h4 : p = ((g 0 * (c * b) ^ (j - n : ℤ) * a : G) : G ⧸ D) := by
        rw [h3, ← key, zpow_natCast]; simp [nb]
      rcases h1 with ⟨h1, h5⟩ | ⟨h1, h5⟩
      · refine ⟨j - n, by omega, by omega, ?_⟩
        rw [h4, h1, zpow_zero, mul_one]
      · refine ⟨j, by omega, by omega, ?_⟩
        rw [h4, mul_assoc (g 0) ((c * b) ^ t), ← zpow_add]
        have : (t + j : ℤ) = (j - n) + orderOf (c * b) := by omega
        rw [this, zpow_add, sm, mul_one]
  refine ⟨e, e1, e2, ?_, e3⟩
  rw [h0, e3] at h2
  exact E.tri H xa xb xc h2

/-- **The number of these points.** -/
theorem card_cm_short [Finite G] {N : ℕ} (hi : i 0 + 1 = N) (hp : ¬ neg 0 → n = N)
    (hq : neg 0 → n + N = orderOf (c * b)) : {p | Cm a b c D g i p}.ncard ≤
      ((Finset.Ioo (-(N : ℤ)) N).filter fun e => ReflDense.Sol (c * b) (a * r) e).card := by
  obtain ⟨u, hu⟩ := cm_sol H xa xb xc E R hi hp hq
  refine (Set.ncard_le_ncard (t := (((Finset.Ioo (-(N : ℤ)) N).filter fun e =>
    ReflDense.Sol (c * b) (a * r) e).image fun e => ((u * (c * b) ^ e * a : G) : G ⧸ D) :
      Finset (G ⧸ D))) (fun p h => ?_) (Set.toFinite _)).trans ?_
  · obtain ⟨e, e1, e2, e3, e4⟩ := hu p h
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨e1, e2⟩, e3⟩,
      e4.symm⟩)
  · rw [Set.ncard_coe_finset]; exact Finset.card_image_le

end

/-- The two forms of the turn. -/
lemma turn_num {N : ℕ} {neg : Prop} (H : Pts a b c D) (E : ReflEvenCore.Rf a b c D χ r N neg)
    (F : Fl a b c D χ r n) (h2 : 2 * N < orderOf (c * b)) :
    (¬ neg → n = N) ∧ (neg → n + N = orderOf (c * b)) := by
  have hn := E.n0
  have hm := F.nm
  constructor
  · intro h
    have := E.pos h
    rw [F.eq] at this
    exact pow_injOn_Iio_orderOf (Set.mem_Iio.2 hm) (Set.mem_Iio.2 (by omega)) (mul_right_cancel this)
  · intro h
    have := E.ne h
    rw [F.eq, mul_assoc _ b b, H.b2, mul_one, ← pow_add] at this
    have h1 := orderOf_dvd_of_pow_eq_one this
    obtain ⟨t, ht⟩ := h1
    have t1 : t = 1 := by
      have : t < 2 := by
        by_contra hcon
        have := Nat.mul_le_mul_left (orderOf (c * b)) (not_lt.1 hcon)
        omega
      interval_cases t <;> omega
    rw [t1] at ht; omega

/-- The points on two bands, in a quotient. -/
lemma cm_quot {Q : Type u} [Group Q] [Finite G] [Finite Q] {θ : G →* Q} (hθ : Function.Surjective θ)
    (hK : θ.ker ≤ D) : {p | Cm a b c D g i p}.ncard ≤
      {p | Cm (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i p}.ncard := by
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points (D := D) hθ hK
  rw [← Set.ncard_image_of_injective _ φ.injective]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨p, hp, rfl⟩ k
  obtain ⟨q, j, s, j0, hj, rfl, rfl⟩ := hp k
  exact ⟨_, j, s, j0, hj, by rw [hφ]; cases s <;> simp [nb], rfl⟩

/-- `(sᵉx)³ = 1` modulo `K₀`, for `s = cb` and `x = ar`. -/
def SolK (a b c r : G) (K₀ : Subgroup G) (e : ℤ) : Prop :=
  a * r * (c * b) ^ e * (a * r) * ((c * b) ^ (-e) * (a * r) * (c * b) ^ (-e))⁻¹ ∈ K₀

lemma solK_iff {Q : Type u} [Group Q] {π : G →* Q} {K₀ : Subgroup G} (h : ∀ x, π x = 1 ↔ x ∈ K₀) {e : ℤ} :
    ReflDense.Sol (π c * π b) (π a * π r) e ↔ SolK a b c r K₀ e := by
  unfold SolK ReflDense.Sol
  rw [← h, map_mul, map_inv, mul_inv_eq_one]
  simp only [map_mul, map_zpow]

end ReflTop
