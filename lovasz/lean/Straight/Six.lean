import Straight.Odd
import Straight.Alt
import Straight.SixNB

/-! An involution `a` and an element `x` of order 6 (`STRAIGHT.md`, Theorem 2). Hexagons are the
cosets of `⟨x⟩`, points the cosets of `D = ⟨a, x³⟩`. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G]

/-- The hexagons of `a` and `g`. -/
noncomputable def hexes6 {a g : G} (a2 : a * a = 1) (a1 : a ≠ 1) (hg : orderOf g = 6)
    {col : G → ZMod 2} (hc : ∀ x, col (x * g) = col x + 1) : Hexes G where
  τ x := x * a
  α := alt g col 0
  β := alt g col 1
  ττ x := by rw [mul_assoc, a2, mul_one]
  αα := alt_alt hc 0
  ββ := alt_alt hc 1
  braid x := by
    have h6 : g ^ 6 = 1 := hg ▸ pow_orderOf_eq_one g
    exact (alt_three hc h6 0 x).trans (alt_three hc h6 1 x).symm
  τ_ne x h := a1 (by simpa using h)
  α_ne := alt_ne hc 0
  β_ne := alt_ne hc 1
  αβ_ne := alt_alt_ne hc (pow_ne_one_of_lt_orderOf (by decide) (by omega))
  o_ne x h := by
    have h6 : g ^ 6 = 1 := hg ▸ pow_orderOf_eq_one g
    rw [show alt g col 0 (alt g col 1 (alt g col 0 x)) = _ from alt_three hc h6 0 x] at h
    exact pow_ne_one_of_lt_orderOf (by decide) (by omega : 3 < orderOf g) (by simpa using h)
  τα_ne := ne_alt (pow_ne_one_of_lt_orderOf (by decide) (by omega)) a2 0
  τβ_ne := ne_alt (pow_ne_one_of_lt_orderOf (by decide) (by omega)) a2 1

section
variable {a g : G} (a2 : a * a = 1) (a1 : a ≠ 1) (hg : orderOf g = 6)
    {col : G → ZMod 2} (hc : ∀ x, col (x * g) = col x + 1)

lemma hexes6_o (x : G) : (hexes6 a2 a1 hg hc).o x = x * g ^ 3 :=
  alt_three hc (hg ▸ pow_orderOf_eq_one g) 0 x

/-- The points of `a, g`, if `g` is not in `D`. -/
lemma circles6 [Fintype G] {D : Subgroup G} (hD : D = Subgroup.closure {a, g ^ 3})
    (hgen : Subgroup.closure {a, g} = ⊤) (hg1 : g ∉ D) :
    Circles (hexes6 a2 a1 hg hc) (fun x => (x : G ⧸ D)) (orderOf (a * g ^ 3)) := by
  have h6 : g ^ 6 = 1 := hg ▸ pow_orderOf_eq_one g
  have h33 : g ^ 3 * g ^ 3 = 1 := by rw [← pow_add, h6]
  have h31 : g ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have ha : a ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have ho : g ^ 3 ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hmk : ∀ (x : G) {d : G}, d ∈ D → ((x * d : G) : G ⧸ D) = x := fun x d hd =>
    QuotientGroup.mk_mul_of_mem x hd
  refine ⟨fun x => hmk x ha, fun x => ?_, alt_out hg1 0, alt_out hg1 1, alt_out2 ho hg1,
    fun q => ?_, fun f q k1 k2 x y hx hy => ?_, fun R hR p q hp => ?_⟩
  · rw [hexes6_o]; exact hmk x ho
  · rw [card_coset, hD, card_two a2 h33 a1 h31]
  · refine const_coset hD f q (fun x hx y hy => ?_) x y hx hy
    rcases hy with rfl | rfl
    · exact k1 x hx
    · rw [← hexes6_o a2 a1 hg hc]; exact k2 x hx
  · refine con_of (Z := hexes6 a2 a1 hg hc) (fun x => hmk x ha)
      (fun x => by rw [hexes6_o]; exact hmk x ho) QuotientGroup.mk_surjective
      (fun R r1 r2 r3 x y => ?_) R hR p q hp
    have hs := alt_closed (g := g) (col := col) r2 r3
    refine conn_of_gen hgen R ?_ ?_ x y
    · rintro x y (rfl | rfl) hx
      exacts [r1 x hx, (hs x hx).1]
    · rintro x y (rfl | rfl) hx
      · rw [inv_eq_of_mul_eq_one_left a2]; exact r1 x hx
      · exact (hs x hx).2

/-- Two points are on at most one hexagon if `D ∩ gDg⁻¹ = ⟨g³⟩` and no element of `gDg` is in `D`. -/
lemma ps6 [Fintype G] {D : Subgroup G} (hD : D = Subgroup.closure {a, g ^ 3})
    (hgen : Subgroup.closure {a, g} = ⊤)
    (h1 : ∀ d ∈ D, g⁻¹ * d * g ∈ D → d = 1 ∨ d = g ^ 3) (h2 : ∀ d ∈ D, g * d * g ∉ D) :
    PS (hexes6 a2 a1 hg hc) (fun x => (x : G ⧸ D)) (orderOf (a * g ^ 3)) := by
  have hg1 : g ∉ D := fun h => h2 g h (D.mul_mem (D.mul_mem h h) h)
  exact ⟨circles6 a2 a1 hg hc hD hgen hg1, fun x y h h' => alt_one hc h1 h2 0 h h'⟩

/-- Left multiplication. Where the colours differ, it exchanges the two matchings. -/
lemma symm6 [Fintype G] (D : Subgroup G) (n : ℕ) :
    Symm (hexes6 a2 a1 hg hc) (fun x => (x : G ⧸ D)) (fun _ => True) n G where
  act γ := ⟨Equiv.mulLeft γ, fun x => by
    have hm : ∀ z : G, ((γ * z : G) : G ⧸ D) = γ • (z : G ⧸ D) := fun _ => rfl
    change ({((γ * x : G) : G ⧸ D), ((alt g col 0 (γ * x) : G) : G ⧸ D),
      ((alt g col 1 (γ * x) : G) : G ⧸ D)} : Finset (G ⧸ D)) =
      ({(x : G ⧸ D), ((alt g col 0 x : G) : G ⧸ D), ((alt g col 1 x : G) : G ⧸ D)} :
        Finset (G ⧸ D)).image (γ • ·)
    simp only [image_insert, image_singleton, ← hm]
    congr 1
    rw [pair_alt (fun z : G => ((z : G) : G ⧸ D)), pair_alt (fun z : G => ((γ * z : G) : G ⧸ D)),
      mul_assoc, mul_assoc]⟩
  trans x y _ := by
    have h : ∀ z : G, (y * x⁻¹) • ((x * z : G) : G ⧸ D) = ((y * z : G) : G ⧸ D) := fun z => by
      change ((y * x⁻¹ * (x * z) : G) : G ⧸ D) = _
      congr 1; group
    have h1 : (y * x⁻¹) • (x : G ⧸ D) = (y : G ⧸ D) := by
      have := h 1; rwa [mul_one, mul_one] at this
    refine ⟨y * x⁻¹, h1, ?_⟩
    change ((y * x⁻¹) • ((alt g col 0 x : G) : G ⧸ D) = (alt g col 0 y : G) ∧
      (y * x⁻¹) • ((alt g col 1 x : G) : G ⧸ D) = (alt g col 1 y : G)) ∨
      ((y * x⁻¹) • ((alt g col 0 x : G) : G ⧸ D) = (alt g col 1 y : G) ∧
      (y * x⁻¹) • ((alt g col 1 x : G) : G ⧸ D) = (alt g col 0 y : G))
    rcases alt_or (g := g) (col := col) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases alt_or (g := g) (col := col) y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4]
    exacts [Or.inl ⟨h _, h _⟩, Or.inr ⟨h _, h _⟩, Or.inr ⟨h _, h _⟩, Or.inl ⟨h _, h _⟩]
  crα _ := Iff.rfl
  crβ _ := Iff.rfl
  kind := Or.inl fun _ => trivial

end

/-- The parts of the two theorems. -/
lemma six_start {a g : G} (ha : orderOf a = 2) (hg : orderOf g = 6) :
    a ≠ 1 ∧ a * a = 1 ∧ (1 : G) ∉ ({a, g} : Set G) := by
  have a1 : a ≠ 1 := fun h => by rw [h, orderOf_one] at ha; omega
  refine ⟨a1, by rw [← pow_two, ← ha]; exact pow_orderOf_eq_one a, ?_⟩
  rintro (h | h)
  · exact a1 h.symm
  · rw [← h, orderOf_one] at hg; omega

/-- **Theorem 2 (b)** of `STRAIGHT.md`: an odd number of points. A finite group is generated by an
involution `a` and an element `g` of order 6. If `D = ⟨a, g³⟩` has odd index and `g` is not in `D`, the
Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_six_odd [Fintype G] [DecidableEq G] (a g : G) (ha : orderOf a = 2)
    (hg : orderOf g = 6) (hgen : Subgroup.closure {a, g} = ⊤)
    (hD : g ∉ Subgroup.closure {a, g ^ 3}) (hn : Odd (Subgroup.closure {a, g ^ 3}).index) :
    ∃ v, ∃ w : (mulCayley ({a, g} : Set G)).Walk v v, w.IsHamiltonianCycle := by
  obtain ⟨a1, a2, hA⟩ := six_start ha hg
  obtain ⟨col, hc⟩ := exists_col g (by rw [hg]; decide)
  obtain ⟨p, hp⟩ := (circles6 a2 a1 hg hc rfl hgen hD).cycle (symm6 a2 a1 hg hc _ _)
    (by rwa [← Nat.card_eq_fintype_card])
    (mulCayley ({a, g} : Set G)) (adj_mul hA (by simp)) (adj_alt hA (by simp) col 0)
    (adj_alt hA (by simp) col 1) 1
  exact ⟨1, p, by convert hp⟩

/-- **Theorem 2 (a)** of `STRAIGHT.md`. A finite group is generated by an involution `a` and an
element `g` of order 6. Let `D = ⟨a, g³⟩`. Suppose that `g⁻¹dg` is in `D` only for `d = 1` and
`d = g³`, and `gdg` is never in `D`, for `d` in `D`. If `|ag³|` is at least 27, or even and at least 6,
then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_six [Fintype G] [DecidableEq G] (a g : G) (ha : orderOf a = 2)
    (hg : orderOf g = 6) (hgen : Subgroup.closure {a, g} = ⊤)
    (h1 : ∀ d ∈ Subgroup.closure {a, g ^ 3}, g⁻¹ * d * g ∈ Subgroup.closure {a, g ^ 3} →
      d = 1 ∨ d = g ^ 3)
    (h2 : ∀ d ∈ Subgroup.closure {a, g ^ 3}, g * d * g ∉ Subgroup.closure {a, g ^ 3})
    (hn : 27 ≤ orderOf (a * g ^ 3) ∨ 6 ≤ orderOf (a * g ^ 3) ∧ Even (orderOf (a * g ^ 3))) :
    ∃ v, ∃ w : (mulCayley ({a, g} : Set G)).Walk v v, w.IsHamiltonianCycle := by
  obtain ⟨a1, a2, hA⟩ := six_start ha hg
  obtain ⟨col, hc⟩ := exists_col g (by rw [hg]; decide)
  have H := ps6 a2 a1 hg hc rfl hgen h1 h2
  have S := symm6 a2 a1 hg hc (Subgroup.closure {a, g ^ 3}) (orderOf (a * g ^ 3))
  have hX := adj_mul hA (y := a) (by simp)
  have hX' := adj_alt hA (g := g) (by simp) col
  by_cases he : Even (orderOf (a * g ^ 3))
  · obtain ⟨p, hp⟩ := H.cycle S (by omega) he (mulCayley ({a, g} : Set G)) hX (hX' 0) (hX' 1) 1
    exact ⟨1, p, by convert hp⟩
  · by_cases hbip : (mulCayley ({a, g} : Set G)).IsBipartite
    · obtain ⟨χ, hχ⟩ := exists_chi hbip
      obtain ⟨p, hp⟩ := H.cycle_odd S (hn.resolve_right fun h => he h.2) (Nat.not_even_iff_odd.1 he)
        (χ := χ) (fun x => hχ _ _ (hX x)) (fun x => hχ _ _ (hX' 0 x)) (fun x => hχ _ _ (hX' 1 x))
        (mulCayley ({a, g} : Set G)) hX (hX' 0) (hX' 1) 1
      exact ⟨1, p, by convert hp⟩
    · exact hamilton_cycle_six_not_bipartite a g ha hg hgen hbip

end Straight
