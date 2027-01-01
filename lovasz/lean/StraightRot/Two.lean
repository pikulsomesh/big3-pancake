import StraightRot.CaseTwo
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The overlap has index 2 in the group of the powers of `s` (`m = 2`), and there is no ring of three
hexagons. Then two hexagons without a common point exist, or the number of points is odd
(`STRAIGHT_OVERLAP.md`, section 7). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G]

namespace Geo
variable {a b c t s z : G} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z 2 D χ)
  (h : ¬ RSe D a b s)
include g

lemma v_fre : Fre D a b (a * s) := by
  have := g.fre_nat 0 (i := 1) one_pos one_lt_two
  rwa [zpow_zero, one_mul, pow_one] at this

lemma v_co : Co D a (a * s) := Co.of_mem a g.sD

lemma ss : s * s = z := by rw [← g.hz, pow_two]

lemma s_not : s ∉ Subgroup.zpowers z := fun h => by
  have := g.hm 1 (by rwa [zpow_one])
  omega

lemma st_not : s * t ∉ Subgroup.zpowers z := fun h => by
  have := g.χN h
  rw [g.χm, g.χs, g.χt] at this
  exact absurd this (by decide)

/-- The letters on a hexagon. -/
lemma letters {y y' : G} (hy : y = a ∧ y' = b ∨ y = b ∧ y' = a) :
    y * y = 1 ∧ y' * y' = 1 ∧ y * y' = y' * t ∧ y' * y = y * t ∧ t * y = y' * t ∧ t * y' = y * t := by
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨g.a2, g.b2, g.bt'.symm, g.at'.symm, by rw [g.ta', g.bt'], by rw [g.tb', g.at']⟩
  · exact ⟨g.b2, g.a2, g.at'.symm, g.bt'.symm, by rw [g.tb', g.at'], by rw [g.ta', g.bt']⟩

lemma letter_or {y y' : G} (hy : y = a ∨ y = b) (hy' : y' = a ∨ y' = b) (hne : y ≠ y') :
    y = a ∧ y' = b ∨ y = b ∧ y' = a := by
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-- If an element `r` of `D` moves the hexagon of `a s` to one with a common point, it fixes this point. -/
lemma share_same {r : G} (hr : r ∈ D) (hrr : r * r ∈ Subgroup.zpowers z) (hrz : r ∉ Subgroup.zpowers z)
    {y y' : G} (hy : y = a ∨ y = b) (hy' : y' = a ∨ y' = b)
    (hc : Co D (a * s * y) (r * (a * s * y'))) : y = y' := by
  by_contra hne
  have hyy := g.letter_or hy hy' hne
  have c1 : Co D (r * (a * s * y)) (a * s * y') := by
    have h1 := hc.left r
    refine h1.trans ?_
    rw [← mul_assoc r r]; exact (g.co_N hrr).symm
  have c2 : Co D (a * s * y * y') (r * (a * s * y') * y) := by
    refine (g.third (a * s) hyy).trans (c1.symm.trans ?_)
    rw [mul_assoc r]
    exact ((g.third (a * s) (hyy.symm.imp And.symm And.symm)).left r).symm
  have hc2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hc2 (χ r) with h0 | h0
  · have h1 := (g.same_hex (x := a * s * y) (x' := r * (a * s * y')) (by
      rw [g.χm r, h0, g.χm _ y, g.χm _ y', g.χy hy, g.χy hy', zero_add]) hy' hy hc c2).1
    exact hne h1.symm
  · obtain ⟨_, _, k3, _, _, k6⟩ := g.letters hyy
    have h1 := (g.same_hex (x := a * s * y) (x' := r * (a * s * y') * t) (by
      rw [g.χm _ t, g.χm r, h0, g.χm _ y, g.χm _ y', g.χy hy, g.χy hy', g.χt]
      generalize χ (a * s) = u
      revert u; decide) hy' hy' (hc.trans (g.co_t _)) (by
        rw [mul_assoc _ t y', k6, ← mul_assoc]; exact c2.trans (g.co_t _))).2
    obtain ⟨u, hu, hu'⟩ := g.zx' (a * s * y) h1
    rw [mul_inv_cancel_left, mul_assoc r, mul_assoc (a * s) y' t, ← k3] at hu'
    have h2 : Co D (r * (a * s)) (a * s) := by
      have h3 : Co D (r * (a * s * (y * y')) * (y' * y)) (r * (a * s)) := Co.of_eq (by
        obtain ⟨k1, k2, _⟩ := g.letters hyy
        calc r * (a * s * (y * y')) * (y' * y) = r * (a * s) * (y * (y' * y') * y) := by
              simp only [mul_assoc]
          _ = _ := by rw [k2, mul_one, k1, mul_one])
      refine h3.symm.trans ?_
      rw [hu']
      obtain ⟨k1, k2, _, k4, _⟩ := g.letters hyy
      have e : u * (a * s * y) * (y' * y) = u * (a * s * t) := by
        rw [k4]
        calc u * (a * s * y) * (y * t) = u * (a * s * (y * y) * t) := by simp only [mul_assoc]
          _ = _ := by rw [k1, mul_one]
      rw [e]
      exact (g.co_N hu).symm.trans (g.co_t _).symm
    have h3 : Co D (r * a) a := ((g.v_co.left r).trans h2).trans g.v_co.symm
    refine hrz (Subgroup.inv_mem_iff _ |>.1 (g.one _ (D.inv_mem hr) ?_))
    unfold Co at h3
    rwa [mul_inv_rev, g.ia] at h3

include h

/-- `t` moves every point of the hexagon of `a s`. -/
lemma t_move {y : G} (hy : y = a ∨ y = b) : ¬ Co D (t * (a * s * y)) (a * s * y) := by
  intro hc
  refine g.ring_RS h (v := a * s) (v' := t * (a * s)) (j := 0) g.v_fre ((g.fre_left g.tD).2 g.v_fre) ?_ ?_
    hy hy ?_
  · rw [zpow_zero, one_mul]; exact g.v_co
  · rw [zpow_zero, one_mul, ← mul_assoc, g.ta', ← g.bt', mul_assoc]
    exact Co.of_mem b (D.mul_mem g.tD g.sD)
  · rw [mul_assoc t]; exact hc.symm

/-- If each of the two outer points of the hexagon of `a s` is fixed by an element of `D` outside the overlap,
there are no other points. -/
lemma all_points (hgen : Subgroup.closure {a, b, c} = ⊤) (hfix : ∀ e, e = a ∨ e = b → ∃ r ∈ D,
    r ∉ Subgroup.zpowers z ∧ Co D (a * s * e) (r * (a * s * e))) (x : G) :
    ∃ d ∈ D, Co D d x ∨ Co D (d * a) x ∨ Co D (d * (a * s * a)) x ∨ Co D (d * (a * s * b)) x := by
  let S : G → Prop := fun x =>
    ∃ d ∈ D, Co D d x ∨ Co D (d * a) x ∨ Co D (d * (a * s * a)) x ∨ Co D (d * (a * s * b)) x
  have Sl : ∀ r ∈ D, ∀ x, S x → S (r * x) := by
    rintro r hr x ⟨d, hd, h1⟩
    refine ⟨r * d, D.mul_mem hr hd, ?_⟩
    simp only [mul_assoc r d]
    rcases h1 with h1 | h1 | h1 | h1
    exacts [Or.inl (h1.left r), Or.inr (Or.inl (h1.left r)), Or.inr (Or.inr (Or.inl (h1.left r))),
      Or.inr (Or.inr (Or.inr (h1.left r)))]
  have Sc : ∀ x y, S x → Co D x y → S y := by
    rintro x y ⟨d, hd, h1⟩ h2
    refine ⟨d, hd, ?_⟩
    rcases h1 with h1 | h1 | h1 | h1
    exacts [Or.inl (h1.trans h2), Or.inr (Or.inl (h1.trans h2)), Or.inr (Or.inr (Or.inl (h1.trans h2))),
      Or.inr (Or.inr (Or.inr (h1.trans h2)))]
  have Sa : S a := ⟨1, D.one_mem, Or.inr (Or.inl (Co.of_eq (one_mul a)))⟩
  have Sv : ∀ e, e = a ∨ e = b → S (a * s * e) := by
    rintro e (rfl | rfl)
    exacts [⟨1, D.one_mem, Or.inr (Or.inr (Or.inl (Co.of_eq (one_mul _))))⟩,
      ⟨1, D.one_mem, Or.inr (Or.inr (Or.inr (Co.of_eq (one_mul _))))⟩]
  have Sb : S b := Sc _ _ (Sl t g.tD _ Sa) (by rw [g.ta', ← g.bt']; exact (g.co_t b).symm)
  have Se : ∀ e, e = a ∨ e = b → S e := by rintro e (rfl | rfl); exacts [Sa, Sb]
  have ue : ∀ (p e : G) {u : G}, u ∈ Subgroup.zpowers z → Co D (p * e) (p * u * e) := fun p e u hu => by
    unfold Co
    have h1 := g.zx e⁻¹ hu
    rw [inv_inv] at h1
    have e1 : (p * e)⁻¹ * (p * u * e) = e⁻¹ * u * e := by group
    rw [e1]; exact g.ND h1
  have other : ∀ e, e = a ∨ e = b → ∃ e', (e' = a ∨ e' = b) ∧ (e = a ∧ e' = b ∨ e = b ∧ e' = a) := by
    rintro e (rfl | rfl)
    exacts [⟨b, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨a, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩]
  -- the neighbours of the four kinds of points
  have Svv : ∀ e₀, e₀ = a ∨ e₀ = b → ∀ e, e = a ∨ e = b → S (a * s * e₀ * e) := by
    intro e₀ h0 e he
    by_cases hee : e₀ = e
    · subst hee
      have hsq : e₀ * e₀ = 1 := by rcases h0 with rfl | rfl; exacts [g.a2, g.b2]
      rw [mul_assoc, hsq, mul_one]
      exact Sc _ _ Sa g.v_co
    · exact Sc _ _ (Sv e he) (g.third (a * s) (g.letter_or h0 he hee)).symm
  have key : ∀ p, (p = 1 ∨ p = a ∨ ∃ e₀, (e₀ = a ∨ e₀ = b) ∧ p = a * s * e₀) →
      ∀ e, e = a ∨ e = b → S (p * e) ∧ S (p * s * e) := by
    rintro p (rfl | rfl | ⟨e₀, h0, rfl⟩) e he
    · rw [one_mul, one_mul]; exact ⟨Se e he, Sl s g.sD _ (Se e he)⟩
    · refine ⟨?_, Sv e he⟩
      rcases he with rfl | rfl
      · rw [g.a2]; exact ⟨1, D.one_mem, Or.inl (Co.refl 1)⟩
      · rw [← g.ta']; exact Sl t g.tD _ Sa
    · refine ⟨Svv e₀ h0 e he, ?_⟩
      obtain ⟨r, hr, hrz, hc⟩ := hfix e₀ h0
      obtain ⟨e', he', hee⟩ := other e he
      obtain ⟨_, _, _, _, k5, _⟩ := g.letters hee
      generalize hp : a * s * e₀ = p at hc ⊢
      have hpe : ∀ e, e = a ∨ e = b → S (r * (p * e)) := fun e he => Sl r hr _ (hp ▸ Svv e₀ h0 e he)
      have hd : p⁻¹ * (r * p) ∈ D := hc
      have hrp : r * p = p * (p⁻¹ * (r * p)) := by rw [mul_inv_cancel_left]
      -- the element of `D` is not in the hexagon
      have hno : ∀ u ∈ Subgroup.zpowers z, r * p ≠ p * u ∧ r * p ≠ p * u * t := by
        intro u hu
        obtain ⟨u', hu', hpu⟩ := g.zx' p hu
        rw [hpu]
        refine ⟨fun h1 => hrz ?_, fun h1 => ?_⟩
        · rw [mul_right_cancel h1]; exact hu'
        · obtain ⟨e₁, h1', h11⟩ := other e₀ h0
          obtain ⟨j1, _, j3, _, _, _⟩ := g.letters h11
          have e1 : r * (a * s) = u' * (a * s * e₁) := by
            have h2 : r * (a * s) = r * p * e₀ := by
              rw [← hp]
              calc r * (a * s) = r * (a * s) * (e₀ * e₀) := by rw [j1, mul_one]
                _ = _ := by simp only [mul_assoc]
            have h3 : e₀ * t * e₀ = e₁ := by
              obtain ⟨_, _, _, _, j5, _⟩ := g.letters h11
              rw [mul_assoc, j5, ← mul_assoc, j3, mul_assoc, g.t2, mul_one]
            rw [h2, h1, ← hp]
            calc u' * (a * s * e₀) * t * e₀ = u' * (a * s * (e₀ * t * e₀)) := by simp only [mul_assoc]
              _ = _ := by rw [h3]
          have h4 : Co D (a * s * e₁) (r * a) := by
            have h5 := g.co_N (x := a * s * e₁) hu'
            rw [← e1] at h5
            exact h5.trans (g.v_co.left r).symm
          have h5 := g.outer h g.v_fre (Or.inl ⟨0, by rw [zpow_zero, one_mul]; exact g.v_co⟩) h1'
          obtain ⟨j, rfl | rfl⟩ := g.dih r hr
          · exact h5.1 ⟨j, h4.symm⟩
          · refine h5.2 ⟨j, ?_⟩
            rw [mul_assoc (s ^ j), g.ta', ← g.bt', ← mul_assoc (s ^ j)] at h4
            exact (g.co_t _).trans h4.symm
      obtain ⟨l, hl⟩ := g.dih _ hd
      obtain ⟨i, hi, u, hu, hlu⟩ := g.split l
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exfalso
        rw [pow_zero, one_mul] at hlu
        rw [hlu] at hl
        rcases hl with hl | hl
        · exact (hno u hu).1 (by rw [hrp, hl])
        · exact (hno u hu).2 (by rw [hrp, hl, ← mul_assoc])
      · rw [pow_one] at hlu
        rw [hlu] at hl
        have hu1 := Subgroup.inv_mem _ hu
        rcases hl with hl | hl
        · have e1 : p * s = r * p * u⁻¹ := by rw [hrp, hl]; group
          rw [e1]
          refine Sc _ _ (hpe e he) ?_
          rw [← mul_assoc]; exact ue (r * p) e hu1
        · have e1 : p * s * e = r * p * t * u⁻¹ * e := by
            rw [hrp, hl]
            have h6 : ∀ w : G, w * t * t = w := fun w => by rw [mul_assoc, g.t2, mul_one]
            rw [← mul_assoc p, h6]; group
          rw [e1]
          refine Sc _ _ (hpe e' he') ((?_ : Co D _ (r * p * t * e)).trans (ue (r * p * t) e hu1))
          rw [mul_assoc (r * p) t e, k5, ← mul_assoc, ← mul_assoc]
          exact g.co_t _
  have red : ∀ p, (p = 1 ∨ p = a ∨ ∃ e₀, (e₀ = a ∨ e₀ = b) ∧ p = a * s * e₀) →
      ∀ d ∈ D, ∀ e, e = a ∨ e = b → S (p * d * e) := by
    intro p hp d hd e he
    have h1 : ∀ i : ℕ, i < 2 → ∀ e, e = a ∨ e = b → S (p * s ^ i * e) := by
      intro i hi e he
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · rw [pow_zero, mul_one]; exact (key p hp e he).1
      · rw [pow_one]; exact (key p hp e he).2
    obtain ⟨l, hl⟩ := g.dih d hd
    obtain ⟨i, hi, u, hu, hlu⟩ := g.split l
    rw [hlu] at hl
    rcases hl with rfl | rfl
    · rw [← mul_assoc]
      exact Sc _ _ (h1 i hi e he) (ue _ e hu)
    · obtain ⟨e', he', hee⟩ := other e he
      obtain ⟨_, _, _, _, k5, _⟩ := g.letters hee
      have e1 : p * (s ^ i * u * t) * e = p * s ^ i * u * e' * t := by
        calc _ = p * s ^ i * u * (t * e) := by simp only [mul_assoc]
          _ = _ := by rw [k5]; simp only [mul_assoc]
      rw [e1]
      exact Sc _ _ (h1 i hi e' he') ((ue _ e' hu).trans (g.co_t _))
  have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  have step : ∀ x, S x → ∀ y ∈ ({a, b, c} : Set G), S (x * y) := by
    intro x hSx y hy
    have h1 : ∀ e, e = a ∨ e = b → S (x * e) := by
      intro e he
      have h2 : ∃ d ∈ D, ∃ p, (p = 1 ∨ p = a ∨ ∃ e₀, (e₀ = a ∨ e₀ = b) ∧ p = a * s * e₀) ∧ Co D (d * p) x := by
        obtain ⟨d, hd, h1 | h1 | h1 | h1⟩ := hSx
        · exact ⟨d, hd, 1, Or.inl rfl, by rwa [mul_one]⟩
        · exact ⟨d, hd, a, Or.inr (Or.inl rfl), h1⟩
        · exact ⟨d, hd, _, Or.inr (Or.inr ⟨a, Or.inl rfl, rfl⟩), h1⟩
        · exact ⟨d, hd, _, Or.inr (Or.inr ⟨b, Or.inr rfl, rfl⟩), h1⟩
      obtain ⟨d, hd, p, hp, h3⟩ := h2
      have e1 : x * e = d * (p * ((d * p)⁻¹ * x) * e) := by group
      rw [e1]
      exact Sl d hd _ (red p hp _ h3 e he)
    rcases hy with rfl | rfl | rfl
    · exact h1 _ (Or.inl rfl)
    · exact h1 _ (Or.inr rfl)
    · exact Sc _ _ hSx (Co.of_mem x g.cD)
  have hi : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl | rfl)
    exacts [g.ia, g.ib, g.ic]
  change S x
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨1, D.one_mem, Or.inl (Co.refl 1)⟩
  | mul_right x _ y hy ih => exact step x ih y hy
  | mul_inv_cancel x _ y hy ih => rw [hi y hy]; exact step x ih y hy

omit h in
/-- A conjugate of `t` in `D` is `t` up to the overlap. -/
lemma conj_t {d : G} (hd : d ∈ D) : ∃ u ∈ Subgroup.zpowers z, d⁻¹ * t * d = u * t := by
  have e2 : ∀ j : ℤ, s ^ (2 * j) ∈ Subgroup.zpowers z := fun j =>
    ⟨j, by change z ^ j = _; rw [← g.hz, zpow_mul]; norm_cast⟩
  obtain ⟨j, rfl | rfl⟩ := g.dih d hd
  · refine ⟨s ^ (2 * -j), e2 _, ?_⟩
    rw [mul_assoc, g.tsj, ← mul_assoc, ← zpow_neg, ← zpow_add]
    congr 2; ring
  · refine ⟨s ^ (2 * j), e2 _, ?_⟩
    calc (s ^ j * t)⁻¹ * t * (s ^ j * t) = t⁻¹ * (s ^ j)⁻¹ * (t * s ^ j) * t := by group
      _ = t * (s ^ (-j) * s ^ (-j)) * t * t := by rw [g.tsj, g.it, ← zpow_neg]; simp only [mul_assoc]
      _ = s ^ (2 * j) * t := by
        rw [← zpow_add, g.tsj, mul_assoc _ t t, g.t2, mul_one, ← zpow_neg]
        congr 2; ring

/-- In the case of `all_points`, `t` fixes only the point `D`. -/
lemma fix_one (hgen : Subgroup.closure {a, b, c} = ⊤) (hfix : ∀ e, e = a ∨ e = b → ∃ r ∈ D,
    r ∉ Subgroup.zpowers z ∧ Co D (a * s * e) (r * (a * s * e))) {x : G} (hx : Co D (t * x) x) : x ∈ D := by
  obtain ⟨d, hd, h1⟩ := g.all_points h hgen hfix x
  obtain ⟨u, hu, hd'⟩ := g.conj_t hd
  have key : ∀ p, Co D (d * p) x → Co D (u * t * p) p := fun p h1 => by
    have h2 := ((h1.left t).trans hx).trans h1.symm
    have h3 := h2.left d⁻¹
    rw [inv_mul_cancel_left] at h3
    rw [← hd']
    exact (Co.of_eq (by simp only [mul_assoc])).trans h3
  have hv : ∀ e, e = a ∨ e = b → ¬ Co D (d * (a * s * e)) x := fun e he h1 => by
    refine g.t_move h he ?_
    have h2 := key _ h1
    rw [mul_assoc] at h2
    exact (g.co_N hu).trans h2
  rcases h1 with h1 | h1 | h1 | h1
  · exact h1.mem.1 hd
  · exfalso
    have h2 := key a h1
    have h3 : (u * t)⁻¹ ∈ Subgroup.zpowers z := by
      refine g.one _ (D.inv_mem (D.mul_mem (g.ND hu) g.tD)) ?_
      unfold Co at h2
      rwa [mul_inv_rev, g.ia] at h2
    have h4 := g.χN h3
    rw [g.χi, g.χm, g.χN hu, g.χt] at h4
    exact absurd h4 (by decide)
  · exact absurd h1 (hv a (Or.inl rfl))
  · exact absurd h1 (hv b (Or.inr rfl))

/-- **Two hexagons without a common point**, or only one point is fixed by `t`. -/
lemma pick_two (hgen : Subgroup.closure {a, b, c} = ⊤) :
    (∃ w, Pick D a b s 2 w) ∨ ∀ x, Co D (t * x) x → x ∈ D := by
  have hdec : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by decide
  -- a choice with two disjoint hexagons
  have mk : ∀ w : Fin 2 → G, (∀ j : Fin 2, ∃ i : ℕ, 0 < i ∧ i < 2 ∧
      (w j = s ^ ((j : ℕ) : ℤ) * a * s ^ i ∨ w j = s ^ ((j : ℕ) : ℤ) * b * s ^ i)) →
      (∀ y y', (y = a ∨ y = b) → (y' = a ∨ y' = b) → ¬ Co D (w 0 * y) (w 1 * y')) → Pick D a b s 2 w := by
    intro w h1 h2
    refine ⟨h1, fun i j hij y y' hy hy' => ?_⟩
    rcases hdec i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2 y y' hy hy'
    · exact fun h3 => h2 y' y hy' hy h3.symm
  have fin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have hw0 : (s ^ (((0 : Fin 2) : ℕ) : ℤ) * a * s ^ 1 : G) = a * s := by simp
  by_cases A1 : ∃ y y', (y = a ∨ y = b) ∧ (y' = a ∨ y' = b) ∧ Co D (a * s * y) (s * (a * s * y'))
  swap
  · refine Or.inl ⟨fun j => s ^ ((j : ℕ) : ℤ) * a * s ^ 1, mk _ (fun j => ⟨1, one_pos, one_lt_two, Or.inl rfl⟩) ?_⟩
    intro y y' hy hy' hc
    refine A1 ⟨y, y', hy, hy', ?_⟩
    have e1 : (s ^ (((1 : Fin 2) : ℕ) : ℤ) * a * s ^ 1 : G) = s * (a * s) := by simp [mul_assoc]
    simp only [hw0, e1] at hc
    rwa [mul_assoc s] at hc
  by_cases A2 : ∃ y y', (y = a ∨ y = b) ∧ (y' = a ∨ y' = b) ∧ Co D (a * s * y) (s * t * (a * s * y'))
  swap
  · refine Or.inl ⟨fun j => if j = 0 then a * s else s * b * s, mk _ (fun j => ⟨1, one_pos, one_lt_two, ?_⟩) ?_⟩
    · rcases fin2 j with rfl | rfl
      · left; rw [hw0]; rfl
      · right; simp
    · intro y y' hy hy' hc
      obtain ⟨y₂, hy₂, hyy⟩ : ∃ y₂, (y₂ = a ∨ y₂ = b) ∧ (y' = a ∧ y₂ = b ∨ y' = b ∧ y₂ = a) := by
        rcases hy' with rfl | rfl
        exacts [⟨b, Or.inr rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨a, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩]
      obtain ⟨_, _, _, _, _, k6⟩ := g.letters hyy
      refine A2 ⟨y, y₂, hy, hy₂, ?_⟩
      have hc : Co D (a * s * y) (s * b * s * y') := by simpa using hc
      refine hc.trans ?_
      have e1 : s * t * (a * s * y₂) = s * b * s⁻¹ * (y' * t) := by
        have h5 : t * s = s⁻¹ * t := by have := g.tsj 1; rwa [zpow_one] at this
        calc s * t * (a * s * y₂) = s * (t * a) * s * y₂ := by simp only [mul_assoc]
          _ = s * b * (t * s) * y₂ := by rw [g.ta', ← g.bt']; simp only [mul_assoc]
          _ = s * b * s⁻¹ * (t * y₂) := by rw [h5]; simp only [mul_assoc]
          _ = _ := by rw [k6]
      have e2 : s * b * s = z⁻¹ * (s * b * s⁻¹) := by
        have h5 : χ (s * b * s⁻¹) = 1 := by rw [g.χm, g.χm, g.χi, g.χs, g.χb]; decide
        rw [← g.zo _ h5, ← g.ss]; group
      rw [e1, e2, ← mul_assoc (s * b * s⁻¹), mul_assoc z⁻¹]
      exact (g.co_N (Subgroup.inv_mem _ (Subgroup.mem_zpowers z))).symm.trans (g.co_t _)
  right
  obtain ⟨y₁, y₁', h1, h1', c1⟩ := A1
  obtain ⟨y₂, y₂', h2, h2', c2⟩ := A2
  have hst : s * t * (s * t) = 1 := by
    have h5 : t * s * t = s⁻¹ := g.tst
    calc s * t * (s * t) = s * (t * s * t) := by simp only [mul_assoc]
      _ = 1 := by rw [h5, mul_inv_cancel]
  obtain rfl := g.share_same g.sD (by rw [g.ss]; exact Subgroup.mem_zpowers z) g.s_not h1 h1' c1
  obtain rfl := g.share_same (D.mul_mem g.sD g.tD) (by rw [hst]; exact Subgroup.one_mem _) g.st_not h2 h2' c2
  have hne : y₁ ≠ y₂ := by
    rintro rfl
    refine g.t_move h h1 ?_
    have c3 := (c1.symm.trans c2).left s⁻¹
    rw [inv_mul_cancel_left, mul_assoc s t, inv_mul_cancel_left] at c3
    exact c3.symm
  refine fun x hx => g.fix_one h hgen (fun e he => ?_) hx
  have hcov : e = y₁ ∨ e = y₂ := by
    rcases g.letter_or h1 h2 hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [he, he.symm]
  rcases hcov with rfl | rfl
  · exact ⟨s, g.sD, g.s_not, c1⟩
  · exact ⟨s * t, D.mul_mem g.sD g.tD, g.st_not, c2⟩

end Geo

/-- If all powers of `s` are in the overlap, there are only three points. -/
lemma Geo.all_one {a b c t s z : G} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z 1 D χ)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (x : G) : x ∈ D ∨ Co D a x ∨ Co D b x := by
  have hz : s = z := by rw [← g.hz, pow_one]
  have step : ∀ {a b : G}, Geo a b c t s z 1 D χ → ∀ x, (x ∈ D ∨ Co D a x ∨ Co D b x) →
      (x * a ∈ D ∨ Co D a (x * a) ∨ Co D b (x * a)) := by
    intro a b g x hx
    -- a vertex of `p D`
    have red : ∀ p, Co D p x → ∃ y, (y = a ∨ y = b) ∧ Co D (p * y) (x * a) := by
      intro p hp
      have e0 : x = p * (p⁻¹ * x) := by rw [mul_inv_cancel_left]
      obtain ⟨j, hj | hj⟩ := g.dih _ hp
      · obtain ⟨u, hu, hu'⟩ := g.zx' p (u := s ^ j) (by rw [hz]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) j)
        refine ⟨a, Or.inl rfl, ?_⟩
        rw [e0, hj, hu', mul_assoc]; exact g.co_N hu
      · obtain ⟨u, hu, hu'⟩ := g.zx' p (u := s ^ j) (by rw [hz]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) j)
        refine ⟨b, Or.inr rfl, ?_⟩
        have e1 : x * a = u * (p * b) * t := by
          rw [e0, hj, ← mul_assoc, hu']
          calc u * p * t * a = u * p * (t * a) := by rw [mul_assoc]
            _ = _ := by rw [g.ta', ← g.bt']; simp only [mul_assoc]
        rw [e1]; exact (g.co_N hu).trans (g.co_t _)
    have hab : Co D b (a * b) := by rw [← g.bt']; exact g.co_t b
    have hba : Co D a (b * a) := by rw [← g.at']; exact g.co_t a
    rcases hx with hx | hx | hx
    · obtain ⟨y, hy, h1⟩ := red 1 (Co.one_iff.2 hx).symm
      rw [one_mul] at h1
      rcases hy with rfl | rfl
      exacts [Or.inr (Or.inl h1), Or.inr (Or.inr h1)]
    · obtain ⟨y, hy, h1⟩ := red a hx
      rcases hy with rfl | rfl
      · rw [g.a2] at h1; exact Or.inl (h1.mem.1 D.one_mem)
      · exact Or.inr (Or.inr (hab.trans h1))
    · obtain ⟨y, hy, h1⟩ := red b hx
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inl (hba.trans h1))
      · rw [g.b2] at h1; exact Or.inl (h1.mem.1 D.one_mem)
  have all : ∀ x, (x ∈ D ∨ Co D a x ∨ Co D b x) → ∀ y ∈ ({a, b, c} : Set G),
      (x * y ∈ D ∨ Co D a (x * y) ∨ Co D b (x * y)) := by
    intro x h1 y hy
    rcases hy with rfl | rfl | rfl
    · exact step g x h1
    · have := step g.swap x (by tauto)
      tauto
    · rcases h1 with h1 | h1 | h1
      exacts [Or.inl (D.mul_mem h1 g.cD), Or.inr (Or.inl (h1.trans (Co.of_mem x g.cD))),
        Or.inr (Or.inr (h1.trans (Co.of_mem x g.cD)))]
  have hi : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl | rfl)
    exacts [g.ia, g.ib, g.ic]
  have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  induction hx using Subgroup.closure_induction_right with
  | one => exact Or.inl D.one_mem
  | mul_right x _ y hy ih => exact all x ih y hy
  | mul_inv_cancel x _ y hy ih => rw [hi y hy]; exact all x ih y hy

lemma Geo.fix_one' {a b c t s z : G} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z 1 D χ)
    (hgen : Subgroup.closure {a, b, c} = ⊤) {x : G} (hx : Co D (t * x) x) : x ∈ D := by
  have key : ¬ Co D a b := fun h =>
    g.not_RS (x := b) ⟨0, by rw [zpow_zero, one_mul]; exact h⟩ ⟨0, by rw [zpow_zero, one_mul]; exact Co.refl b⟩
  rcases g.all_one hgen x with h | h | h
  · exact h
  · have h2 := h.left t
    rw [g.ta', ← g.bt'] at h2
    exact absurd (h.trans (((g.co_t b).trans h2).trans hx).symm) key
  · have h2 := h.left t
    rw [g.tb', ← g.at'] at h2
    exact absurd ((((g.co_t a).trans h2).trans hx).trans h.symm) key

/-- If an involution fixes exactly one point, the number of points is odd. -/
lemma odd_of_fix [Fintype G] {D : Subgroup G} {t : G} (ht : t * t = 1) (htD : t ∈ D)
    (h : ∀ x : G, Co D (t * x) x → x ∈ D) : Odd (Fintype.card (G ⧸ D)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let σ : Function.End (G ⧸ D) := fun q => t • q
  have h1 : σ ^ 2 ^ 1 = 1 := by
    funext q; change t • t • q = q; rw [smul_smul, ht, one_smul]
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  have h3 : Fintype.card (Function.fixedPoints σ) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨((1 : G) : G ⧸ D), ?_⟩, ?_⟩
    · change ((t * 1 : G) : G ⧸ D) = _
      rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, mul_one]; exact htD
    · rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have h4 : ((t * x : G) : G ⧸ D) = (x : G ⧸ D) := hq
      refine Subtype.ext ?_
      change (x : G ⧸ D) = ((1 : G) : G ⧸ D)
      rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
      exact h x (QuotientGroup.eq.1 h4)
  rw [h3] at h2
  exact Nat.odd_iff.2 h2

end Straight
