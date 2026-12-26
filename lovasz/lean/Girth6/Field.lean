import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic

/-! The field of rational functions over `GF(2)` in a set of variables, and renaming of variables. -/

open MvPolynomial

namespace Girth6

/-- Rational functions over `GF(2)` with variables indexed by `A`. -/
abbrev Rat2 (A : Type*) := FractionRing (MvPolynomial A (ZMod 2))

variable {A B C : Type*}

/-- The variable `a`. -/
noncomputable def var (a : A) : Rat2 A := algebraMap (MvPolynomial A (ZMod 2)) (Rat2 A) (X a)

instance : CharP (Rat2 A) 2 :=
  charP_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial A (ZMod 2)) (Rat2 A)) 2

lemma ren_inj {m : A → B} (hm : Function.Injective m) : Function.Injective
    ((algebraMap (MvPolynomial B (ZMod 2)) (Rat2 B)).comp (rename (R := ZMod 2) m).toRingHom) :=
  (IsFractionRing.injective _ (Rat2 B)).comp (rename_injective m hm)

/-- Rename the variables along an injective map. -/
noncomputable def ren (m : A → B) (hm : Function.Injective m) : Rat2 A →+* Rat2 B :=
  IsFractionRing.lift (ren_inj hm)

@[simp] lemma ren_var (m : A → B) (hm : Function.Injective m) (a : A) :
    ren m hm (var a) = var (m a) := by
  simp [ren, var]

lemma hom_ext {L : Type*} [Field L] {f g : Rat2 A →+* L} (h : ∀ a, f (var a) = g (var a)) :
    f = g := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial A (ZMod 2))
  intro x
  have : f.comp (algebraMap (MvPolynomial A (ZMod 2)) (Rat2 A))
      = g.comp (algebraMap (MvPolynomial A (ZMod 2)) (Rat2 A)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact congrFun (congrArg DFunLike.coe (Subsingleton.elim
        ((f.comp (algebraMap (MvPolynomial A (ZMod 2)) (Rat2 A))).comp MvPolynomial.C)
        ((g.comp (algebraMap (MvPolynomial A (ZMod 2)) (Rat2 A))).comp MvPolynomial.C))) r
    · exact h
  exact congrFun (congrArg DFunLike.coe this) x

lemma ren_ren (m : A → B) (hm : Function.Injective m) (m' : B → C) (hm' : Function.Injective m')
    (x : Rat2 A) : ren m' hm' (ren m hm x) = ren (m' ∘ m) (hm'.comp hm) x := by
  have : (ren m' hm').comp (ren m hm) = ren (m' ∘ m) (hm'.comp hm) := hom_ext fun a => by simp
  exact congrFun (congrArg DFunLike.coe this) x

lemma ren_congr {m m' : A → B} (hm : Function.Injective m) (h : m = m') (x : Rat2 A) :
    ren m hm x = ren m' (h ▸ hm) x := by subst h; rfl

lemma ren_injective (m : A → B) (hm : Function.Injective m) : Function.Injective (ren m hm) :=
  (ren m hm).injective

/-- A polynomial with a nonzero value is nonzero in the field. -/
lemma ne_zero_of_eval (p : MvPolynomial A (ZMod 2)) (e : A → ZMod 2) (h : eval e p ≠ 0) :
    algebraMap (MvPolynomial A (ZMod 2)) (Rat2 A) p ≠ 0 := by
  intro h0
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ (Rat2 A))] at h0
  exact h (by rw [h0, map_zero])

lemma var_add_ne {a b : A} (h : a ≠ b) : var a + var b ≠ 0 := by
  classical
  have := ne_zero_of_eval (X a + X b) (Pi.single a 1) (by simp [h.symm])
  rwa [map_add] at this

lemma var_det_ne {a b c d : A} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    var a * var b + var c * var d ≠ 0 := by
  classical
  have := ne_zero_of_eval (X a * X b + X c * X d) (fun x => if x = a ∨ x = b then 1 else 0)
    (by simp [h1.symm, h2.symm, h3.symm, h4.symm])
  rwa [map_add, map_mul, map_mul] at this

/-- `GF(2)(X)` contains no primitive cube root of unity. -/
lemma no_cube_root (x y : Rat2 A) (h : x * x + x * y + y * y = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy; simpa using h
  exfalso
  let z := x / y
  have hz : z * z + z + 1 = 0 := by
    simp only [z]; field_simp; linear_combination h
  have hint : IsIntegral (MvPolynomial A (ZMod 2)) z := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
    linear_combination hz
  obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (R := MvPolynomial A (ZMod 2))).1 hint
  have h1 : p * p + p + 1 = 0 := by
    apply IsFractionRing.injective (MvPolynomial A (ZMod 2)) (Rat2 A)
    rw [map_add, map_add, map_mul, hp, map_one, map_zero, hz]
  have h2 := congrArg (eval fun _ => (0 : ZMod 2)) h1
  simp only [map_add, map_mul, map_one, map_zero] at h2
  revert h2
  generalize eval (fun _ => (0 : ZMod 2)) p = q
  revert q
  decide

instance [Nonempty A] : Infinite (Rat2 A) :=
  Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial A (ZMod 2)) (Rat2 A))

end Girth6
