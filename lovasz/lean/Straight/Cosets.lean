import Straight.Points
import PathTheorem.Main
import HardCase.LoopGroup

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

/-- The order of a dihedral group, given by two involutions that may be equal. -/
lemma card_two [Finite G] {b c : G} (b2 : b * b = 1) (c2 : c * c = 1) (b1 : b ≠ 1) (c1 : c ≠ 1) :
    Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  by_cases hbc : b = c
  · subst hbc
    rw [Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers, b2, orderOf_one,
      orderOf_eq_prime (by rw [pow_two, b2]) b1]
  · by_cases hcm : b * c = c * b
    · refine PathTheorem.card_dihedral (a := b * c) ⟨?_, b2, c2, fun h => hbc ?_, b1, c1, fun h => c1 ?_,
        fun h => b1 ?_, hbc⟩
      · calc b * c * (b * c) = b * (c * b) * c := by simp only [mul_assoc]
          _ = b * b * (c * c) := by rw [← hcm]; simp only [mul_assoc]
          _ = 1 := by rw [b2, c2, mul_one]
      · rw [← ic]; exact eq_inv_of_mul_eq_one_left h
      · simpa using h
      · simpa using h
    · refine PathTheorem.card_dihedral (a := b * c * b) ⟨?_, b2, c2, fun h => c1 ?_, b1, c1,
        fun h => hbc ?_, fun h => hcm ?_, hbc⟩
      · calc b * c * b * (b * c * b) = b * (c * (b * b) * c) * b := by simp only [mul_assoc]
          _ = 1 := by rw [b2, mul_one, c2, mul_one, b2]
      · calc c = b * (b * c * b) * b := by
              rw [← mul_assoc, ← mul_assoc, b2, one_mul, mul_assoc, b2, mul_one]
          _ = 1 := by rw [h, mul_one, b2]
      · have h1 : b * c = 1 := by simpa using h
        rw [← ic]; exact eq_inv_of_mul_eq_one_left h1
      · calc b * c = b * c * b * b := by rw [mul_assoc (b * c), b2, mul_one]
          _ = c * b := by rw [h]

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

/-- An element of order 6 is not in the group generated by its cube and an involution. -/
lemma not_mem_two {a t g : G} (a2 : a * a = 1) (hg : orderOf g = 6) (ht : g ^ 3 = t) :
    g ∉ Subgroup.closure {a, t} := by
  have t2 : t * t = 1 := by
    rw [← ht, ← pow_add]; exact (congrArg (g ^ ·) hg).symm.trans (pow_orderOf_eq_one g)
  have hgt : t * g = g * t := by rw [← ht]; exact ((Commute.refl g).pow_right 3).symm
  intro h
  have key : g ^ 2 = 1 := by
    obtain ⟨n, h | h⟩ := (HardCase.mem_dihedral a2 t2).1 h
    · -- a rotation is inverted by `t`, and `g` commutes with `t`
      have h1 := HardCase.conj_zpow_right a2 t2 n
      rw [zpow_neg, ← h, hgt, mul_assoc, t2, mul_one] at h1
      rw [pow_two]
      exact (congrArg (· * g) h1).trans (inv_mul_cancel g)
    · have h1 := HardCase.conj_zpow_right a2 t2 n
      calc g ^ 2 = (a * t) ^ n * (t * (a * t) ^ n * t) := by rw [h, pow_two]; group
        _ = 1 := by rw [h1, zpow_neg, mul_inv_cancel]
  have := orderOf_dvd_of_pow_eq_one key
  rw [hg] at this; omega

end Straight
