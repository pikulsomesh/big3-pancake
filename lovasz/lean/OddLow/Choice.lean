import ManyNeighbours.Choice

/-! The choice of the closed chain of 4 hexagons if two points have many common neighbours
(`CHAINS.md`, section 2, "Choice of the chain"), with 10 intervals, as in
`ChainsQ.Choice`. -/

namespace OddLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem OddOrders ShortChains ManyNeighbours

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

section
variable [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D))
include H xa xb xc T

/-- **A closed chain with steps of both signs, short arcs and few overlaps.** -/
theorem exists_good (hm : 1000000 ≤ orderOf (c * b)) {p q : G ⧸ D} (hpq : p ≠ q)
    (hJ : 200 < {r | ShortChains.Nb a D p r ∧ ShortChains.Nb a D q r}.ncard) :
    ∃ (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop), Bas a b c D χ 4 g i neg ∧
      (∃ k, neg k) ∧ ∑ k, (i k + 1) ≤ 2 * orderOf (c * b) ∧
      ∃ k₀ k₁ : ZMod 4, k₀ ≠ k₁ ∧ (∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁) ∧
        1000 * (i k₀ + i k₁ + 4) ≤ 651 * orderOf (c * b) := by
  classical
  set m := orderOf (c * b) with hmdef
  set S := {r | ShortChains.Nb a D p r ∧ ShortChains.Nb a D q r} with hS
  obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk_surjective p
  -- the data of a common neighbour
  have hdat : ∀ r : S, ∃ (e f : G) (j l : ℕ), (e : G ⧸ D) = p ∧ ((e * a : G) : G ⧸ D) = r.1 ∧
      (f : G ⧸ D) = r.1 ∧ ((f * a : G) : G ⧸ D) = q ∧ j < m ∧ l < m ∧
      iv χ b e = iv χ b x₀ * (c * b) ^ j ∧ iv χ b f = iv χ b (e * a) * (c * b) ^ l := by
    rintro ⟨r, ⟨e, h1, h2⟩, x, h3, h4⟩
    have h5 : ((x * a * a : G) : G ⧸ D) = q := by rw [mul_assoc, H.a2, mul_one, h3]
    obtain ⟨j, hj, hj'⟩ := idx H xb xc (u := iv χ b x₀) (x := iv χ b e) (iv_chi xb _) (iv_chi xb _)
      (by rw [iv_pt H, iv_pt H, h1]; exact hx₀.symm)
    obtain ⟨l, hl, hl'⟩ := idx H xb xc (u := iv χ b (e * a)) (x := iv χ b (x * a)) (iv_chi xb _)
      (iv_chi xb _) (by rw [iv_pt H, iv_pt H, h2, h4])
    exact ⟨e, x * a, j, l, h1, h2, h4, h5, hj, hl, hj', hl'⟩
  choose e f j l e1 e2 f1 f2 hj hl hj' hl' using hdat
  have m0 : 0 < m := by omega
  have hbox : ∀ n, n < m → 10 * n / m < 10 := fun n hn => by
    rw [Nat.div_lt_iff_lt_mul m0]; omega
  -- pigeonhole
  let F : S → Bool × Fin 10 × Fin 10 := fun r =>
    (decide (χ (e r) = 1), ⟨10 * j r / m, hbox _ (hj r)⟩, ⟨10 * l r / m, hbox _ (hl r)⟩)
  have hF : ¬ Function.Injective F := fun h => by
    have h1 := Nat.card_le_card_of_injective F h
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h1
    omega
  obtain ⟨r, r', hF, hrr⟩ := Function.not_injective_iff.1 hF
  simp only [F, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hF
  obtain ⟨F1, F2, F3⟩ := hF
  have near : ∀ x y : ℕ, 10 * x / m = 10 * y / m → 10 * x < 10 * y + m := fun x y h => by
    have h1 := Nat.div_add_mod (10 * x) m
    have h2 := Nat.div_mul_le_self (10 * y) m
    have h3 := Nat.mod_lt (10 * x) m0
    rw [h, mul_comm] at h1
    omega
  have n1 := near _ _ F2
  have n2 := near _ _ F2.symm
  have n3 := near _ _ F3
  have n4 := near _ _ F3.symm
  have hrr' : r.1 ≠ r'.1 := fun h => hrr (Subtype.ext h)
  -- the four hexagons
  have nr : ∀ r : S, p ≠ r.1 ∧ q ≠ r.1 := fun r => ⟨by
    rw [← e1 r, ← e2 r]; exact H.ne1 _, by rw [← f1 r, ← f2 r]; exact (H.ne1 _).symm⟩
  have o1 : ∀ r, On a b D p (hx a b (e r)) := fun r => ⟨_, rfl, e1 r⟩
  have o2 : ∀ r, On a b D r.1 (hx a b (e r)) := fun r => ⟨_, hx_a H _, e2 r⟩
  have o3 : ∀ r, On a b D r.1 (hx a b (f r)) := fun r => ⟨_, rfl, f1 r⟩
  have o4 : ∀ r, On a b D q (hx a b (f r)) := fun r => ⟨_, hx_a H _, f2 r⟩
  have L12 : ∀ r r' : S, r.1 ≠ r'.1 → hx a b (e r) ≠ hx a b (f r) := by
    intro r r' hr h
    have h1 := T.tri hpq (nr r').2 (nr r').1.symm (o1 r) (h ▸ o4 r) (o4 r') (o3 r') (o2 r') (o1 r')
    exact four_pts H xa xb xc T hpq (nr r).1 (nr r').1 (nr r).2 (nr r').2 hr (o1 r) (h ▸ o4 r)
      (o2 r) (h1 ▸ o3 r')
  have L23 : hx a b (f r) ≠ hx a b (f r') := by
    intro h
    have h1 := T.tri hrr' (nr r').1.symm (nr r).1 (o3 r) (h ▸ o3 r') (o2 r') (o1 r') (o1 r) (o2 r)
    exact four_pts H xa xb xc T hpq (nr r).1 (nr r').1 (nr r).2 (nr r').2 hrr' (h1 ▸ o1 r')
      (o4 r) (o3 r) (h ▸ o3 r')
  have L41 : hx a b (e r') ≠ hx a b (e r) := by
    intro h
    have h1 := T.tri hrr' (nr r').2.symm (nr r).2 (o2 r) (h ▸ o2 r') (o3 r') (o4 r') (o4 r) (o3 r)
    exact four_pts H xa xb xc T hpq (nr r).1 (nr r').1 (nr r).2 (nr r').2 hrr' (o1 r)
      (h1 ▸ o4 r') (o2 r) (h ▸ o2 r')
  let y : ZMod 4 → G := ![e r, f r, f r' * a, e r' * a]
  have y0 : y 0 = e r := rfl
  have y1 : y 1 = f r := rfl
  have y2 : y 2 = f r' * a := rfl
  have y3 : y 3 = e r' * a := rfl
  have z4 : ∀ {Q : ZMod 4 → Prop}, Q 0 → Q 1 → Q 2 → Q 3 → ∀ k, Q k := by
    intro Q h0 h1 h2 h3 k
    fin_cases k
    exacts [h0, h1, h2, h3]
  have a30 : (3 : ZMod 4) + 1 = 0 := by decide
  have a12 : (1 : ZMod 4) + 1 = 2 := by decide
  have a23 : (2 : ZMod 4) + 1 = 3 := by decide
  have adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1) := by
    refine z4 ?_ ?_ ?_ ?_
    · rw [zero_add, y0, y1, e2, f1]
    · rw [a12, y1, y2, f2, f2]
    · rw [a23, y2, y3, e2, mul_assoc, H.a2, mul_one, f1]
    · rw [a30, y3, y0, mul_assoc, H.a2, mul_one, e1, e1]
  have hne : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1)) := by
    refine z4 ?_ ?_ ?_ ?_
    · rw [zero_add, y0, y1]; exact L12 r r' hrr'
    · rw [a12, y1, y2, hx_a H]; exact L23
    · rw [a23, y2, y3, hx_a H, hx_a H]; exact (L12 r' r hrr'.symm).symm
    · rw [a30, y3, y0, hx_a H]; exact L41
  obtain ⟨g, i, neg, C, pg, hg, hneg⟩ := exists_bas' H xa xb xc T adj hne
  have hg' : ∀ k, hx a b (g (k + 1)) = hx a b (y k) := fun k => by rw [hg, add_sub_cancel_right]
  have g0 : hx a b (g 0) = hx a b (e r') := by
    have := hg' 3; rwa [a30, y3, hx_a H] at this
  have g1 : hx a b (g 1) = hx a b (e r) := by
    have := hg' 0; rwa [zero_add, y0] at this
  have g2 : hx a b (g 2) = hx a b (f r) := by
    have := hg' 1; rwa [a12, y1] at this
  have g3 : hx a b (g 3) = hx a b (f r') := by
    have := hg' 2; rwa [a23, y2, hx_a H] at this
  -- the turns
  have t0 := turn_num H xb xc C (k := 0) (u := iv χ b x₀) (A₀ := iv χ b (e r')) (B₀ := iv χ b (e r))
    (iv_chi xb _) (iv_chi xb _) (by rw [iv_pt H, e1, pg, y0, e1]) (by rw [iv_pt H, pg, y0])
    (by rw [iv_hx H, g0]) (by rw [iv_hx H, zero_add, g1]) (hj' r') (hj' r) (hj r') (hj r)
  have t1 := turn_num H xb xc C (k := 1) (u := iv χ b (e r * a)) (A₀ := iv χ b (e r * a))
    (B₀ := iv χ b (f r)) (α := 0) (iv_chi xb _) (iv_chi xb _) (by rw [iv_pt H, e2, pg, y1, f1])
    (by rw [iv_pt H, pg, y1]) (by rw [iv_hx H, hx_a H, g1]) (by rw [iv_hx H, a12, g2])
    (by rw [pow_zero, mul_one]) (hl' r) m0 (hl r)
  have t3 := turn_num H xb xc C (k := 3) (u := iv χ b (e r' * a)) (A₀ := iv χ b (f r'))
    (B₀ := iv χ b (e r' * a)) (β := 0) (iv_chi xb _) (iv_chi xb _)
    (by rw [iv_pt H, f1, pg, y3, e2]) (by rw [iv_pt H, pg, y3]) (by rw [iv_hx H, g3])
    (by rw [iv_hx H, hx_a H, a30, g0]) (hl' r') (by rw [pow_zero, mul_one]) (hl r') m0
  have u0 := C.turn 0
  have u1 := C.turn 1
  have u2 := C.turn 2
  have u3 := C.turn 3
  rw [← hmdef] at t0 t1 t3 u0 u1 u2 u3
  -- the signs of the steps
  have hmix : (∃ k, neg k) ∧ ∃ k, ¬ neg k := by
    have h0 := hneg 0
    have h3 := hneg 3
    rw [y0] at h0
    rw [y3, chi_a xa] at h3
    rcases Int.units_eq_one_or (χ (e r)) with h | h
    · have h' := F1.1 h
      exact ⟨⟨0, h0.2 h⟩, 3, fun h4 => by
        have := h3.1 h4; rw [h'] at this; exact absurd this (by decide)⟩
    · have h' : χ (e r') = -1 := (Int.units_eq_one_or _).resolve_left fun h4 => by
        have := F1.2 h4; rw [h] at this; exact absurd this (by decide)
      exact ⟨⟨3, h3.2 (by rw [h', neg_neg])⟩, 0, fun h4 => by
        have := h0.1 h4; rw [h] at this; exact absurd this (by decide)⟩
  -- the bounds, for both senses
  have fin : ∀ i : ZMod 4 → ℕ, (∀ k, i k + 2 ≤ m) → 9 * m ≤ 10 * (i 1 + i 3 + 2) →
      10 * (i 1 + i 3 + 2) ≤ 11 * m →
      (10 * (i 0 + 1) ≤ m ∨ 9 * m ≤ 10 * (i 0 + 1)) → ∑ k, (i k + 1) ≤ 2 * m →
      ∃ k₀ k₁ : ZMod 4, k₀ ≠ k₁ ∧ (∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁) ∧
        1000 * (i k₀ + i k₁ + 4) ≤ 651 * m := by
    intro i ht h1 h2 h3 h4
    rw [sum4] at h4
    rcases h3 with h3 | h3 <;> rcases le_total (i 1) (i 3) with h5 | h5
    · exact ⟨0, 1, by decide, by decide, by omega⟩
    · exact ⟨0, 3, by decide, by decide, by omega⟩
    · exact ⟨2, 1, by decide, by decide, by omega⟩
    · exact ⟨2, 3, by decide, by decide, by omega⟩
  by_cases hs : ∑ k, (i k + 1) ≤ 2 * m
  · exact ⟨g, i, neg, C, hmix.1, hs, fin i C.turn (by omega) (by omega) (by omega) hs⟩
  · have C' := C.rev H xb xc
    have hs' : ∑ k, (m - 2 - i (-k) + 1) ≤ 2 * m := by
      rw [sum4] at hs ⊢
      rw [neg_zero, show -(1 : ZMod 4) = 3 by decide, show -(2 : ZMod 4) = 2 by decide,
        show -(3 : ZMod 4) = 1 by decide]
      omega
    refine ⟨_, _, _, C', ?_, hs', fin _ C'.turn ?_ ?_ ?_ hs'⟩
    · obtain ⟨k, hk⟩ := hmix.2
      exact ⟨-(k + 1), by rwa [show -(-(k + 1)) - 1 = k by ring]⟩
    all_goals
      rw [← hmdef]
      simp only [neg_zero, show -(1 : ZMod 4) = 3 by decide, show -(3 : ZMod 4) = 1 by decide]
      omega

end

end OddLow
