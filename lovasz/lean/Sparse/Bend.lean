import NoChainLarge.CurveOf

/-! The direction of the curve (`SPARSE.md`, Lemma 2). -/

namespace Sparse

open HardCase PathTheorem OddOrders NoChainLarge

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}

section
variable (H : Pts a b c D)
include H

/-- The cycle run through in the other sense. -/
lemma geo_rev {y : ZMod L → G} (g : Geo a b D y) : Geo a b D fun k => y (-k) * a := by
  have h0 : ∀ (k : ZMod L) (e : Bool), nod a b D (fun k => y (-k) * a) k e =
      nod a b D y (-k + if e then 0 else 1) e := by
    intro k e
    cases e
    · simp only [nod, Bool.false_eq_true, ite_false]; rw [g.adj]
    · simp only [nod, ite_true, add_zero, hx_a H]
  refine ⟨fun k => ?_, fun k l h => ?_, fun k l h => ?_, fun k l e e' X h8 hX => ?_⟩
  · beta_reduce
    rw [H.aa, g.adj]; congr 2; ring
  · beta_reduce at h
    rw [g.adj, g.adj] at h
    have := g.pinj _ _ h
    linear_combination -this
  · beta_reduce at h
    rw [hx_a H, hx_a H] at h
    have := g.hinj _ _ h
    linear_combination -this
  · rw [h0, h0] at hX
    obtain ⟨t, h1, h2⟩ := g.iso _ _ _ _ X h8 hX
    refine ⟨-t + (if e then 1 else 0) - (if e' then 1 else 0), ?_, ?_⟩
    · cases e <;> cases e' <;>
        simp only [ite_true, ite_false, Bool.false_eq_true] at h1 ⊢ <;> push_cast <;>
        linear_combination -h1
    · cases e <;> cases e' <;> simp only [ite_true, ite_false, Bool.false_eq_true] at h2 ⊢ <;> omega

variable (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include xb

lemma same_sign {x y : G} (h1 : (x : G ⧸ D) = y) (h2 : hx a b x = hx a b y) (h3 : χ x = χ y) : x = y := by
  rcases same H h2 h1 with h | h
  · exact h.symm
  · have := congrArg χ h
    rw [chi_b xb, h3] at this
    rcases Int.units_eq_one_or (χ y) with h4 | h4 <;> rw [h4] at this <;> exact absurd this (by decide)

omit xb in
/-- The hexagons of the curve. -/
lemma hx_curve (hG : NoShort a b D) (hL : 5 ≤ L) {y : ZMod L → G} (geo : Geo a b D y) {g : ZMod L → G} {i : ZMod L → ℕ}
    {neg : ZMod L → Prop} (C : Curve a b c D χ L g i neg) (hg : ∀ k, (g k : G ⧸ D) = y k) (k : ZMod L) :
    hx a b (g k * (c * b) ^ (i k + 1)) = hx a b (y k) ∧ hx a b (g (k + 1)) = hx a b (y k) := by
  have h1 : hx a b (g (k + 1)) = hx a b (g k * (c * b) ^ (i k + 1)) := by
    by_cases h : neg k
    · rw [C.next' k h, hx_a H, hx_b H, nxt, hx_a H, hx_b H]
    · rw [C.next k h, nxt, hx_a H, hx_b H]
  have hne : (y k : G ⧸ D) ≠ y (k + 1) := fun h => by
    have := geo.pinj _ _ h
    have h1 : (1 : ZMod L) = 0 := by linear_combination -this
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero h1
  have h2 : hx a b (g k * (c * b) ^ (i k + 1)) = hx a b (y k) := by
    refine inc2 H hG hne ⟨_, (p_pow H _ _).trans (hg k), rfl⟩ ⟨g (k + 1), hg _, h1⟩ ⟨_, rfl, rfl⟩ ?_
    exact ⟨y k * a, geo.adj k, hx_a H _⟩
  exact ⟨h2, h1.trans h2⟩

include xa xc

/-- **Lemma 2.** The new curve is the old one, or the old one run through in the other sense. -/
theorem direction_of [Finite G] (hG : NoShort a b D) (hL : 5 ≤ L) (hm : 3 ≤ orderOf (c * b)) {y : ZMod L → G}
    (geo : Geo a b D y) (hac : ¬ ∀ k, y (k + 1) = y k * a * c) {P : (ZMod L → G) → Prop} (hP : P y)
    (hP' : P fun k => y (-k) * a) :
    ∃ (y g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop), P y ∧ Geo a b D y ∧ Curve a b c D χ L g i neg ∧
      (∀ k, (g k : G ⧸ D) = y k) ∧ (∃ k, neg k) ∧ ∃ k, i k + 3 ≤ orderOf (c * b) := by
  have hneq : ∀ k : ZMod L, k - 1 ≠ k := by
    intro k h
    have h1 : (1 : ZMod L) = 0 := by linear_combination -h
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero h1
  -- a turn is never 0
  have wide : ∀ {y : ZMod L → G}, Geo a b D y → ∃ k, ¬ Near b c 1 ((y k * a)⁻¹ * y (k + 1)) := by
    intro y geo
    refine ⟨0, ?_⟩
    rintro ⟨j, hj, h⟩
    obtain rfl : j = 0 := by omega
    rw [zpow_zero, one_mul] at h
    have h1 : hx a b (y (0 + 1)) = hx a b (y 0) := by
      rcases h with h | h
      · rw [inv_mul_eq_one] at h; rw [← h, hx_a H]
      · rw [inv_mul_eq_iff_eq_mul] at h; rw [h, hx_b H, hx_a H]
    have := geo.hinj _ _ h1
    exact hneq 1 (by rw [sub_self]; simpa using this.symm)
  have mk : ∀ {y : ZMod L → G}, Geo a b D y → ∃ (g : ZMod L → G) (i : ZMod L → ℕ),
      Curve a b c D χ L g i (fun k => χ (y k) = 1) ∧ ∀ k, (g k : G ⧸ D) = y k := by
    intro y geo
    obtain ⟨g, i, C, h, -⟩ := curve_of_ring' H xa xb xc hG (by omega) (geo.ring H hG hL (wide geo)) hneq
    exact ⟨g, i, C, h⟩
  -- the widest turn
  have back : ∀ x : G, x * (c * b) ^ (orderOf (c * b) - 1) = x * (c * b)⁻¹ := by
    intro x
    congr 1
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
  have xi : ∀ x : G, χ (x * (c * b)⁻¹) = χ x := fun x => by
    rw [map_mul, map_inv, map_mul, xb, xc]; simp
  -- all steps against the direction, with the widest turns
  have all : ∀ {y : ZMod L → G} (geo : Geo a b D y) {g : ZMod L → G} {i : ZMod L → ℕ},
      Curve a b c D χ L g i (fun k => χ (y k) = 1) → (∀ k, (g k : G ⧸ D) = y k) →
      (∀ k, χ (y k) = 1) → (∀ k, ¬ i k + 3 ≤ orderOf (c * b)) → ∀ k, y (k + 1) = y k * a * c := by
    intro y geo g i C hg h1 h2 k
    have t := C.turn (k + 1)
    have e : i (k + 1) + 1 = orderOf (c * b) - 1 := by have := h2 (k + 1); omega
    obtain ⟨h3, -⟩ := hx_curve H hG hL geo C hg (k + 1)
    obtain ⟨-, h4⟩ := hx_curve H hG hL geo C hg k
    rw [e, back] at h3
    have h5 : g (k + 1) = y k * a * b := by
      refine same_sign H xb ?_ ?_ ?_
      · rw [hg, H.pb, geo.adj]
      · rw [h4, hx_b H, hx_a H]
      · rw [C.sign, chi_b xb, chi_a xa, h1, neg_neg]
    have h6 : g (k + 1) * (c * b)⁻¹ = y (k + 1) := by
      refine same_sign H xb ?_ h3 ?_
      · rw [QuotientGroup.mk_mul_of_mem _ (D.inv_mem (D.mul_mem H.c_mem H.b_mem)), hg]
      · rw [xi, C.sign, h1]
    rw [← h6, h5, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2, ← mul_assoc, H.bb]
  obtain ⟨g, i, C, hg⟩ := mk geo
  have geo' := geo_rev H geo
  obtain ⟨g', i', C', hg'⟩ := mk geo'
  by_cases h1 : (∃ k, χ (y k) = 1) ∧ ∃ k, i k + 3 ≤ orderOf (c * b)
  · exact ⟨y, g, i, _, hP, geo, C, hg, h1⟩
  by_cases h2 : (∃ k, χ (y (-k) * a) = 1) ∧ ∃ k, i' k + 3 ≤ orderOf (c * b)
  · exact ⟨_, g', i', _, hP', geo', C', hg', h2⟩
  exfalso
  have u1 : ∀ x : G, χ x ≠ 1 → χ x = -1 := fun x h => (Int.units_eq_one_or _).resolve_left h
  have all2 : (∀ k, χ (y (-k) * a) = 1) → (∀ k, ¬ i' k + 3 ≤ orderOf (c * b)) → False := by
    intro h3 h4
    have h5 := all geo' C' hg' h3 h4
    refine hac fun k => ?_
    have h6 := h5 (-(k + 1))
    beta_reduce at h6
    rw [show -(-(k + 1) + 1) = k by ring, neg_neg, H.aa] at h6
    rw [h6, cc H]
  by_cases h3 : ∃ k, χ (y k) = 1
  swap
  · push Not at h3
    have h4 : ∀ k, χ (y (-k) * a) = 1 := fun k => by rw [chi_a xa, u1 _ (h3 _), neg_neg]
    exact all2 h4 fun k hk => h2 ⟨⟨0, h4 0⟩, k, hk⟩
  have i1 : ∀ k, ¬ i k + 3 ≤ orderOf (c * b) := fun k hk => h1 ⟨h3, k, hk⟩
  by_cases h4 : ∃ k, χ (y (-k) * a) = 1
  swap
  · push Not at h4
    refine hac (all geo C hg (fun k => ?_) i1)
    have := u1 _ (h4 (-k))
    rw [neg_neg, chi_a xa] at this
    exact neg_injective this
  have i2 : ∀ k, ¬ i' k + 3 ≤ orderOf (c * b) := fun k hk => h2 ⟨h4, k, hk⟩
  -- two turns at one point
  have t1 := C.turn 1
  have t2 := C'.turn 0
  obtain ⟨p1, -⟩ := hx_curve H hG hL geo C hg 1
  obtain ⟨-, p2⟩ := hx_curve H hG hL geo C hg 0
  obtain ⟨p3, -⟩ := hx_curve H hG hL geo' C' hg' 0
  obtain ⟨-, p4⟩ := hx_curve H hG hL geo' C' hg' (-1)
  rw [show i 1 + 1 = orderOf (c * b) - 1 by have := i1 1; omega, back] at p1
  rw [show i' 0 + 1 = orderOf (c * b) - 1 by have := i2 0; omega, back] at p3
  rw [zero_add] at p2
  rw [neg_add_cancel, neg_neg, hx_a H] at p4
  rw [neg_zero, hx_a H] at p3
  have hD : (c * b)⁻¹ ∈ D := D.inv_mem (D.mul_mem H.c_mem H.b_mem)
  have q : (g' 0 : G ⧸ D) = g 1 := by rw [hg', hg, neg_zero, geo.adj, zero_add]
  have e1 : g 1 * (c * b)⁻¹ = g' 0 := same_sign H xb (by rw [QuotientGroup.mk_mul_of_mem _ hD, q])
    (p1.trans p4.symm) (by rw [xi, C.sign, C'.sign])
  have e2 : g' 0 * (c * b)⁻¹ = g 1 := same_sign H xb (by rw [QuotientGroup.mk_mul_of_mem _ hD, q])
    (p3.trans p2.symm) (by rw [xi, C.sign, C'.sign])
  have e3 : (c * b) ^ 2 = 1 := by
    rw [← e1, mul_assoc, mul_eq_left, ← mul_inv_rev, inv_eq_one] at e2
    rw [pow_two, e2]
  have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one e3)
  omega

theorem direction [Finite G] (hG : NoShort a b D) (hL : 5 ≤ L) (hm : 3 ≤ orderOf (c * b)) {y : ZMod L → G}
    (geo : Geo a b D y) (hac : ¬ ∀ k, y (k + 1) = y k * a * c) :
    ∃ (y g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop), Geo a b D y ∧ Curve a b c D χ L g i neg ∧
      (∀ k, (g k : G ⧸ D) = y k) ∧ (∃ k, neg k) ∧ ∃ k, i k + 3 ≤ orderOf (c * b) := by
  obtain ⟨y, g, i, neg, -, h⟩ := direction_of H xa xb xc hG hL hm geo hac (P := fun _ => True) trivial trivial
  exact ⟨y, g, i, neg, h⟩

end

end Sparse
