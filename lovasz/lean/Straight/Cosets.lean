import Straight.Points

/-! Points that are cosets of a subgroup: three facts used for every family (`STRAIGHT.md`). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {D : Subgroup G}

/-- A function on a coset that does not change along generators of the subgroup is constant. -/
lemma const_coset {s : Set G} (hD : D = Subgroup.closure s) {M : Type*} (f : G → M) (q : G ⧸ D)
    (h : ∀ x : G, (x : G ⧸ D) = q → ∀ y ∈ s, f (x * y) = f x) (x y : G) (hx : (x : G ⧸ D) = q)
    (hy : (y : G ⧸ D) = q) : f x = f y := by
  have key : ∀ d ∈ Subgroup.closure s, ∀ x : G, (x : G ⧸ D) = q → f (x * d) = f x := by
    intro d hd
    induction hd using Subgroup.closure_induction with
    | mem y hy => exact fun x hx => h x hx y hy
    | one => intro x _; rw [mul_one]
    | mul d e hd _ h1 h2 =>
      intro x hx
      rw [← mul_assoc, h2 (x * d) (by rw [← hx]; exact QuotientGroup.mk_mul_of_mem x (hD ▸ hd)),
        h1 x hx]
    | inv d hd h1 =>
      intro x hx
      have := h1 (x * d⁻¹) (by
        rw [← hx]; exact QuotientGroup.mk_mul_of_mem x (hD ▸ Subgroup.inv_mem _ hd))
      rw [inv_mul_cancel_right] at this; exact this.symm
  have h1 : x⁻¹ * y ∈ Subgroup.closure s := by
    rw [← hD]; exact QuotientGroup.eq.1 (hx.trans hy.symm)
  have := key _ h1 x hx
  rwa [mul_inv_cancel_left, eq_comm] at this

/-- A property that passes along generators and their inverses holds everywhere. -/
lemma conn_of_gen {s : Set G} (hs : Subgroup.closure s = ⊤) (R : G → Prop)
    (h : ∀ x, ∀ y ∈ s, R x → R (x * y)) (h' : ∀ x, ∀ y ∈ s, R x → R (x * y⁻¹)) (x y : G)
    (hx : R x) : R y := by
  have key : ∀ d ∈ Subgroup.closure s, ∀ x, (R x → R (x * d)) ∧ (R x → R (x * d⁻¹)) := by
    intro d hd
    induction hd using Subgroup.closure_induction with
    | mem y hy => exact fun x => ⟨h x y hy, h' x y hy⟩
    | one => intro x; rw [inv_one, mul_one]; exact ⟨id, id⟩
    | mul d e _ _ h1 h2 =>
      intro x
      rw [mul_inv_rev, ← mul_assoc, ← mul_assoc]
      exact ⟨fun hx => (h2 _).1 ((h1 x).1 hx), fun hx => (h1 _).2 ((h2 x).2 hx)⟩
    | inv d _ h1 => intro x; rw [inv_inv]; exact ⟨(h1 x).2, (h1 x).1⟩
  have := (key (x⁻¹ * y) (by rw [hs]; trivial) x).1 hx
  rwa [mul_inv_cancel_left] at this

/-- The vertices on a point. -/
lemma card_coset [Fintype G] (q : G ⧸ D) :
    (univ.filter fun x : G => (x : G ⧸ D) = q).card = Nat.card D := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine (card_bij (fun (x : D) _ => p * x) (fun x _ => ?_) (fun x _ z _ h => ?_) (fun g hg => ?_)).symm
  · exact mem_filter.2 ⟨mem_univ _, QuotientGroup.mk_mul_of_mem p x.2⟩
  · exact Subtype.ext (mul_left_cancel h)
  · have := QuotientGroup.eq.1 (mem_filter.1 hg).2.symm
    exact ⟨⟨_, this⟩, mem_univ _, by group⟩

/-- Connectedness for points from connectedness for vertices. -/
lemma con_of {E Q : Type*} {Z : Hexes E} {pt : E → Q} (pτ : ∀ x, pt (Z.τ x) = pt x)
    (po : ∀ x, pt (Z.o x) = pt x) (hsurj : Function.Surjective pt)
    (hconn : ∀ R : E → Prop, (∀ x, R x → R (Z.τ x)) → (∀ x, R x → R (Z.α x)) →
      (∀ x, R x → R (Z.β x)) → ∀ x y, R x → R y)
    (R : Q → Prop) (hR : ∀ x, R (pt x) → R (pt (Z.α x))) (p q : Q) (hp : R p) : R q := by
  obtain ⟨x, rfl⟩ := hsurj p
  obtain ⟨y, rfl⟩ := hsurj q
  refine hconn (fun x => R (pt x)) (fun x h => ?_) hR (fun x h => ?_) x y hp
  · rw [pτ]; exact h
  · have h1 := hR (Z.o x) (by rw [po]; exact h)
    rwa [Z.αo, ← Z.oβ, po] at h1

end Straight
