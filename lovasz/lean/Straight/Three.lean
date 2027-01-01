import Straight.Main
import Straight.Cosets
import PathTheorem.Main

/-! Three involutions `a, b, c` with `(ab)³ = 1` (`STRAIGHT.md`, Theorem 1). Hexagons are the cosets of
`⟨a, b⟩`, points the cosets of `D = ⟨aba, c⟩`; a point is on `|abac|` hexagons if `D ∩ aDa = 1`. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

/-- The hexagons of `a, b, c`. -/
def hexes3 (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) : Hexes G where
  τ x := x * c
  α x := x * a
  β x := x * b
  ττ x := by rw [mul_assoc, I.c2, mul_one]
  αα x := by rw [mul_assoc, I.a2, mul_one]
  ββ x := by rw [mul_assoc, I.b2, mul_one]
  braid x := by simpa only [mul_assoc] using congrArg (x * ·) h3
  τ_ne x h := I.c1 (by simpa using h)
  α_ne x h := I.a1 (by simpa using h)
  β_ne x h := I.b1 (by simpa using h)
  αβ_ne x h := I.ab (mul_left_cancel h)
  o_ne x h := by
    have h1 : a * b * a = 1 := by simpa [mul_assoc] using h
    have h2 : a * b = a := by
      calc a * b = a * b * a * a := by rw [mul_assoc (a * b), I.a2, mul_one]
        _ = a := by rw [h1, one_mul]
    exact I.b1 (by simpa using h2)
  τα_ne x h := I.ac (mul_left_cancel h).symm
  τβ_ne x h := I.bc (mul_left_cancel h).symm

section
variable (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) {D : Subgroup G}
  (hD : D = Subgroup.closure {a * b * a, c}) (hne : a * b * a ≠ c)

lemma hexes3_o (x : G) : (hexes3 I h3).o x = x * (a * b * a) := by
  simp only [Hexes.o, hexes3, mul_assoc]

include I h3 hD hne

/-- The points of `a, b, c`, if `D ∩ aDa = 1`. -/
lemma ps3 [Fintype G] (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) :
    PS (hexes3 I h3) (fun x => (x : G ⧸ D)) (orderOf (a * b * a * c)) := by
  have hc : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have ho : a * b * a ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have ha : a ∉ D := fun h => I.a1 (hfree a h (by rw [I.a2, one_mul]; exact h))
  have hb : b ∉ D := fun h => ha (by
    have : a = b * (a * b * a) * b := by
      rw [h3]
      calc a = b * b * a * (b * b) := by rw [I.b2, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [this]; exact D.mul_mem (D.mul_mem h ho) h)
  have hab : a * b ∉ D := fun h => ha (by
    have : a = (a * b)⁻¹ * (a * b * a) := by group
    rw [this]; exact D.mul_mem (D.inv_mem h) ho)
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have hoo : a * b * a * (a * b * a) = 1 := by
    calc _ = a * (b * (a * a) * b) * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, I.b2, mul_one, I.a2]
  have I' : TheoremD.Invs a (a * b * a) c := by
    refine ⟨I.a2, hoo, I.c2, I.a1, fun h => ?_, I.c1, fun h => ?_, I.ac, hne⟩
    · exact (hexes3 I h3).o_ne 1 (by simpa [hexes3] using h)
    · exact ha (h ▸ ho)
  have hcard : Nat.card D = 2 * orderOf (a * b * a * c) := by
    rw [hD]; exact PathTheorem.card_dihedral I'
  refine ⟨fun x => ?_, fun x => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x y h h' => ?_,
    fun q => ?_, fun f q h1 h2 x y hx hy => ?_, fun R hR p q hp => ?_⟩
  · exact QuotientGroup.mk_mul_of_mem x hc
  · rw [hexes3_o]; exact QuotientGroup.mk_mul_of_mem x ho
  · have := QuotientGroup.eq.1 h.symm
    exact ha (by simpa [hexes3] using this)
  · have := QuotientGroup.eq.1 h.symm
    exact hb (by simpa [hexes3] using this)
  · have := QuotientGroup.eq.1 h
    refine hab ?_
    have e : (x * a)⁻¹ * (x * b) = a * b := by rw [mul_inv_rev, ia]; group
    rwa [← e]
  · have k1 := QuotientGroup.eq.1 h
    have k2 := QuotientGroup.eq.1 h'
    have e : (x * a)⁻¹ * (y * a) = a * (x⁻¹ * y) * a := by rw [mul_inv_rev, ia]; group
    have k3 := hfree _ k1 (by rw [← e]; exact k2)
    exact inv_mul_eq_one.1 k3
  · rw [card_coset, hcard]
  · refine const_coset hD f q (fun x hx y hy => ?_) x y hx hy
    rcases hy with rfl | rfl
    · rw [← hexes3_o I h3]; exact h2 x hx
    · exact h1 x hx
  · refine con_of (Z := hexes3 I h3) (fun x => QuotientGroup.mk_mul_of_mem x hc)
      (fun x => by rw [hexes3_o]; exact QuotientGroup.mk_mul_of_mem x ho) QuotientGroup.mk_surjective
      (fun R r1 r2 r3 x y => ?_) R hR p q hp
    have hi : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y := by
      rintro y (rfl | rfl | rfl)
      exacts [ia, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
    have hs : ∀ x, ∀ y ∈ ({a, b, c} : Set G), R x → R (x * y) := by
      rintro x y (rfl | rfl | rfl)
      exacts [r2 x, r3 x, r1 x]
    exact conn_of_gen hgen R hs (fun x y hy => by rw [hi y hy]; exact hs x y hy) x y

omit I h3 hD hne in
/-- Left multiplication. -/
lemma symm3 [Fintype G] (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) (D : Subgroup G) (n : ℕ) :
    Symm (hexes3 I h3) (fun x => (x : G ⧸ D)) (fun _ => True) n G where
  act γ := ⟨Equiv.mulLeft γ, fun x => by
    simp only [tri, hexes3, image_insert, image_singleton, Equiv.coe_mulLeft, mul_assoc]
    rfl⟩
  trans x y _ := by
    have h : ∀ z : G, (y * x⁻¹) • ((x * z : G) : G ⧸ D) = ((y * z : G) : G ⧸ D) := fun z => by
      change ((y * x⁻¹ * (x * z) : G) : G ⧸ D) = _
      congr 1; group
    refine ⟨y * x⁻¹, ?_, Or.inl ⟨h a, h b⟩⟩
    have := h 1
    rwa [mul_one, mul_one] at this
  crα _ := Iff.rfl
  crβ _ := Iff.rfl
  kind := Or.inl fun _ => trivial

end

/-- **Theorem 1, first part** of `STRAIGHT.md`. A finite group is generated by involutions `a, b, c`
with `(ab)³ = 1`. Let `D = ⟨aba, c⟩` and `D ∩ aDa = 1`. If `|abac|` is even and at least 6, or if `D`
has odd index, then the Cayley graph has a Hamilton cycle. There is no condition on the orders of `ac`
and `bc`. -/
theorem hamilton_cycle_three [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hne : a * b * a ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} →
      x = 1)
    (hn : Odd (Subgroup.closure {a * b * a, c}).index ∨
      6 ≤ orderOf (a * b * a * c) ∧ Even (orderOf (a * b * a * c))) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have H := ps3 I braid rfl hne hgen hfree
  have hadj : ∀ x, ∀ y ∈ ({a, b, c} : Set G), (mulCayley ({a, b, c} : Set G)).Adj x (x * y) := by
    intro x y hy
    refine (mulCayley_adj' _ _ _).2 ⟨fun h => ?_, y, hy, Or.inl rfl⟩
    have h1 : y = 1 := by simpa using h
    rcases hy with rfl | rfl | rfl
    exacts [I.a1 h1, I.b1 h1, I.c1 h1]
  have h := H.cycle (symm3 I braid _ _) (hn.imp_left fun h => by
    rwa [← Nat.card_eq_fintype_card]) (mulCayley ({a, b, c} : Set G))
    (fun x => hadj x c (by simp)) (fun x => hadj x a (by simp)) (fun x => hadj x b (by simp)) 1
  obtain ⟨p, hp⟩ := h
  exact ⟨1, p, by convert hp⟩

end Straight
