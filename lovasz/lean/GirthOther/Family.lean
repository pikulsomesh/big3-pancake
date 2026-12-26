import Parity.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! Section 4, item 1 of `GIRTH_OTHER.md`: the family `L(t) = {t·a(w) + b(w)}`. It consists of
isotropic spaces exactly if `B(w, w') = ω(a w, b w')` is symmetric. If a quadratic form vanishes on it
as well, `B` is alternating, and then the dimension of the space of all `w` is even. -/

open Module

namespace GirthOther

universe u

variable {F : Type u} [Field F] {U : Type*} [AddCommGroup U] [Module F U] {W : Type u}
  [AddCommGroup W] [Module F W] (ω : U →ₗ[F] U →ₗ[F] F) (halt : ∀ x, ω x x = 0) (a b : W →ₗ[F] U)

/-- The form `B`. -/
def famForm : W →ₗ[F] W →ₗ[F] F := LinearMap.compl₁₂ ω a b

lemma famForm_apply (w w' : W) : famForm ω a b w w' = ω (a w) (b w') := rfl

include halt in
/-- All `L(t)` are isotropic exactly if `B` is symmetric. -/
theorem isotropic_iff (ha : ∀ w w', ω (a w) (a w') = 0) (hb : ∀ w w', ω (b w) (b w') = 0) :
    (∀ (t : F) w w', ω (t • a w + b w) (t • a w' + b w') = 0) ↔
      ∀ w w', famForm ω a b w w' = famForm ω a b w' w := by
  have hs : ∀ x y, ω x y = -ω y x := fun x y => by
    have := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at this
    linear_combination this
  have e : ∀ (t : F) w w', ω (t • a w + b w) (t • a w' + b w') =
      t * (famForm ω a b w w' - famForm ω a b w' w) := by
    intro t w w'
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha, hb,
      famForm_apply, hs (b w) (a w')]
    ring
  constructor
  · intro h w w'
    have := h 1 w w'
    rw [e, one_mul] at this
    exact sub_eq_zero.1 this
  · intro h t w w'
    rw [e, h w w', sub_self, mul_zero]

/-- If a quadratic form `Q` with polar form `ω` vanishes on `L(t)` for all `t` and on `L(∞)`, then
`B` is alternating. -/
theorem alternating_of_vanish (Q : QuadraticForm F U) (hQ : ∀ x y, QuadraticMap.polar Q x y = ω x y)
    (h1 : ∀ w, Q (a w) = 0) (h2 : ∀ (t : F) w, Q (t • a w + b w) = 0) (w : W) :
    famForm ω a b w w = 0 := by
  have h3 := h2 0 w
  have h4 := h2 1 w
  rw [zero_smul, zero_add] at h3
  rw [one_smul] at h4
  rw [famForm_apply, ← hQ, QuadraticMap.polar, h4, h1, h3]; ring

/-- So the dimension `k - 1` of the space of all `w` is even, if `L(0)` and `L(∞)` span the space and
`ω` is nondegenerate. -/
theorem even_of_vanish [FiniteDimensional F W] (Q : QuadraticForm F U)
    (hQ : ∀ x y, QuadraticMap.polar Q x y = ω x y) (h1 : ∀ w, Q (a w) = 0)
    (h2 : ∀ (t : F) w, Q (t • a w + b w) = 0) (hnd : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (hspan : LinearMap.range a ⊔ LinearMap.range b = ⊤) (hinj : Function.Injective a) :
    Even (finrank F W) := by
  refine Parity.even_of_alt _ W (famForm ω a b) rfl (alternating_of_vanish ω a b Q hQ h1 h2)
    fun w hw => hinj ?_
  rw [map_zero]
  refine hnd _ fun y => ?_
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    (hspan ▸ Submodule.mem_top : y ∈ LinearMap.range a ⊔ LinearMap.range b)
  have e1 : ω (a w) (b q) = 0 := LinearMap.congr_fun hw q
  have e2 : ω (a w) (a p) = 0 := by
    rw [← hQ, QuadraticMap.polar, ← map_add, h1, h1, h1]; ring
  rw [map_add, e1, e2, add_zero]

end GirthOther
