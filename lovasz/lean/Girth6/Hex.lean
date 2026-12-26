import Girth6.Field
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Hexagons joined by links, and the linear systems attached to a choice of weights.

A vertex is a pair `(h, i)` of a hexagon and a position. Position `i` is described by an ordered pair
`(sa i, sb i)` of different elements of `Fin 3`: `sa` is constant on the edges `01, 23, 45` of the
hexagon, `sb` on the edges `12, 34, 50`, and the antipode swaps the two. -/

open Finset

namespace Girth6

def sa : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
def sb : Fin 6 → Fin 3 := ![1, 2, 2, 0, 0, 1]

/-- Partner in the first matching `01, 23, 45` and in the second matching `12, 34, 50`. -/
def ma : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def mb : Fin 6 → Fin 6 := ![5, 2, 1, 4, 3, 0]

section Bracket
variable {F : Type*} [Field F] [CharP F 2]

/-- Alternating form on triples modulo constants. -/
def br (p q : Fin 3 → F) : F := (p 0 + p 2) * (q 1 + q 2) + (p 1 + p 2) * (q 0 + q 2)

/-- The triple is not constant. -/
def NC (p : Fin 3 → F) : Prop := p 0 + p 2 ≠ 0 ∨ p 1 + p 2 ≠ 0

/-- `q` is `c` times `p`, modulo constants. -/
def Scal (c : F) (p q : Fin 3 → F) : Prop := q 0 + q 2 = c * (p 0 + p 2) ∧ q 1 + q 2 = c * (p 1 + p 2)

omit [CharP F 2] in
lemma br_comm (p q : Fin 3 → F) : br p q = br q p := by unfold br; ring

lemma add_self (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma two0 : (2 : F) = 0 := CharTwo.two_eq_zero

lemma eq_of_add {x y : F} (h : x + y = 0) : x = y := by
  linear_combination h - y * two0 (F := F)

lemma exists_scal {p q : Fin 3 → F} (hp : NC p) (h : br p q = 0) : ∃ c, Scal c p q := by
  unfold br at h
  have h' := eq_of_add h
  by_cases h0 : p 0 + p 2 = 0
  · have h1 := hp.resolve_left (not_not.2 h0)
    refine ⟨(q 1 + q 2) / (p 1 + p 2), ?_, by field_simp⟩
    rw [h0, zero_mul] at h'
    rw [h0, mul_zero]
    exact (mul_eq_zero.1 h'.symm).resolve_left h1
  · refine ⟨(q 0 + q 2) / (p 0 + p 2), by field_simp, ?_⟩
    field_simp
    linear_combination h'

lemma br_self (p : Fin 3 → F) : br p p = 0 := by
  unfold br; linear_combination (p 0 + p 2) * (p 1 + p 2) * two0 (F := F)

omit [CharP F 2] in
lemma Scal.br_right {c : F} {p q : Fin 3 → F} (h : Scal c p q) (r : Fin 3 → F) :
    br r q = c * br r p := by unfold br; rw [h.1, h.2]; ring

omit [CharP F 2] in
lemma Scal.br_left {c : F} {p q : Fin 3 → F} (h : Scal c p q) (r : Fin 3 → F) :
    br q r = c * br p r := by unfold br; rw [h.1, h.2]; ring

omit [CharP F 2] in
lemma Scal.trans {c d : F} {p q r : Fin 3 → F} (h : Scal c p q) (h' : Scal d q r) :
    Scal (d * c) p r := ⟨by rw [h'.1, h.1]; ring, by rw [h'.2, h.2]; ring⟩

omit [CharP F 2] in
lemma Scal.ne {c : F} {p q : Fin 3 → F} (h : Scal c p q) (hq : NC q) : c ≠ 0 := by
  rintro rfl
  rcases hq with hq | hq
  · exact hq (by rw [h.1, zero_mul])
  · exact hq (by rw [h.2, zero_mul])

lemma par_trans {p q r : Fin 3 → F} (hq : NC q) (h : br p q = 0) (h' : br q r = 0) : br p r = 0 := by
  obtain ⟨c, hc⟩ := exists_scal hq h'
  rw [hc.br_right, h, mul_zero]

omit [CharP F 2] in
lemma br_zero_of_not_nc {p : Fin 3 → F} (h : ¬ NC p) (q : Fin 3 → F) : br p q = 0 := by
  unfold NC at h; push Not at h
  unfold br; rw [h.1, h.2]; ring

end Bracket

section Sol
variable {F : Type*} [Field F] {H : Type*}

/-- The function on vertices given by the weights `u, v` and the triples `P`. -/
def val (u v : H → F) (P : H → Fin 3 → F) (x : H × Fin 6) : F :=
  u x.1 * P x.1 (sa x.2) + v x.1 * P x.1 (sb x.2)

/-- The system `N(t)`: the function has equal values at the two ends of each link. -/
def Sol (τ : H × Fin 6 → H × Fin 6) (u v : H → F) : Submodule F (H → Fin 3 → F) where
  carrier := {P | ∀ x, val u v P (τ x) = val u v P x}
  zero_mem' := fun x => by simp [val]
  add_mem' := fun {P Q} hP hQ x => by
    have h1 := hP x; have h2 := hQ x
    simp only [val, Pi.add_apply] at *
    linear_combination h1 + h2
  smul_mem' := fun c P hP x => by
    have h1 := hP x
    simp only [val, Pi.smul_apply, smul_eq_mul] at *
    linear_combination c * h1

lemma mem_Sol {τ : H × Fin 6 → H × Fin 6} {u v : H → F} {P : H → Fin 3 → F} :
    P ∈ Sol τ u v ↔ ∀ x, val u v P (τ x) = val u v P x := Iff.rfl

variable [CharP F 2]

/-- Pairing two functions on one hexagon. -/
lemma hex_pair (u v u' v' : F) (p q : Fin 3 → F) :
    ∑ i : Fin 6, (u * p (sa i) + v * p (sb i)) * (u' * q (sa i) + v' * q (sb i))
      = (u * v' + v * u') * br p q := by
  simp only [Fin.sum_univ_six, sa, sb, br]
  simp only [Fin.isValue, Matrix.cons_val]
  linear_combination ((u * u' + v * v') * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2)
    - (u * v' + v * u') * p 2 * q 2) * two0 (F := F)

/-- Functions that agree along links are orthogonal. -/
lemma sum_link [Fintype H] {τ : H × Fin 6 → H × Fin 6} (inv : ∀ x, τ (τ x) = x)
    (ne : ∀ x, τ x ≠ x) (f : H × Fin 6 → F) (hf : ∀ x, f (τ x) = f x) : ∑ x, f x = 0 :=
  Finset.sum_involution (fun x _ => τ x) (fun x _ => by rw [hf, add_self])
    (fun x _ _ => ne x) (fun _ _ => mem_univ _) (fun x _ => inv x)

lemma iso_sum [Fintype H] {τ : H × Fin 6 → H × Fin 6} (inv : ∀ x, τ (τ x) = x)
    (ne : ∀ x, τ x ≠ x) {u v u' v' : H → F} {P Q : H → Fin 3 → F} (hP : P ∈ Sol τ u v)
    (hQ : Q ∈ Sol τ u' v') : ∑ h, (u h * v' h + v h * u' h) * br (P h) (Q h) = 0 := by
  have := sum_link inv ne (fun x => val u v P x * val u' v' Q x) fun x => by rw [hP x, hQ x]
  rw [Fintype.sum_prod_type] at this
  rw [← this]
  exact Finset.sum_congr rfl fun h _ => (hex_pair ..).symm

end Sol

section Shift
variable {H : Type*} [DecidableEq H]

/-- The generic weights. -/
noncomputable def gu (h : H) : Rat2 (H × Bool) := var (h, false)
noncomputable def gv (h : H) : Rat2 (H × Bool) := var (h, true)

/-- Two independent copies of the weights, chosen by a set of hexagons. -/
noncomputable def sh (s : Finset H) : Rat2 (H × Bool) →+* Rat2 (Bool × H × Bool) :=
  ren (fun x => (decide (x.1 ∈ s), x.1, x.2)) fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2

/-- Exchange the two copies on the hexagons of `t`. -/
noncomputable def sw (t : Finset H) : Rat2 (Bool × H × Bool) →+* Rat2 (Bool × H × Bool) :=
  ren (fun x => (xor x.1 (decide (x.2.1 ∈ t)), x.2)) fun x y h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact Prod.ext (by simpa using h1) h2

lemma sw_sh (s t : Finset H) (x : Rat2 (H × Bool)) : sw t (sh s x) = sh (symmDiff s t) x := by
  refine (ren_ren _ _ _ _ x).trans (ren_congr _ ?_ x)
  funext y
  by_cases h1 : y.1 ∈ s <;> by_cases h2 : y.1 ∈ t <;> simp [h1, h2, Finset.mem_symmDiff]

/-- Shifted triples. -/
noncomputable def shP (s : Finset H) (P : H → Fin 3 → Rat2 (H × Bool)) (h : H) (x : Fin 3) :
    Rat2 (Bool × H × Bool) := sh s (P h x)

lemma sh_inj (s : Finset H) : Function.Injective (sh s : Rat2 (H × Bool) → _) := (sh s).injective

lemma nc_shP {s : Finset H} {P : H → Fin 3 → Rat2 (H × Bool)} {h : H} :
    NC (shP s P h) ↔ NC (P h) := by
  unfold NC shP
  simp only [← map_add, ne_eq, map_eq_zero]

lemma br_shP (s : Finset H) (P Q : H → Fin 3 → Rat2 (H × Bool)) (h : H) :
    br (shP s P h) (shP s Q h) = sh s (br (P h) (Q h)) := by
  simp [br, shP]

lemma br_sw (s s' t : Finset H) (P Q : H → Fin 3 → Rat2 (H × Bool)) (h : H) :
    br (shP (symmDiff s t) P h) (shP (symmDiff s' t) Q h)
      = sw t (br (shP s P h) (shP s' Q h)) := by
  simp [br, shP, ← sw_sh]

lemma scal_sw {s s' : Finset H} (t : Finset H) {P Q : H → Fin 3 → Rat2 (H × Bool)} {h : H}
    {c : Rat2 (Bool × H × Bool)} (hc : Scal c (shP s P h) (shP s' Q h)) :
    Scal (sw t c) (shP (symmDiff s t) P h) (shP (symmDiff s' t) Q h) := by
  have h1 := congrArg (sw t) hc.1
  have h2 := congrArg (sw t) hc.2
  constructor
  · simpa [shP, ← sw_sh] using h1
  · simpa [shP, ← sw_sh] using h2

/-- The value `t t'` for two independent copies. -/
noncomputable def det2 (h : H) : Rat2 (Bool × H × Bool) :=
  var (false, h, false) * var (true, h, true) + var (false, h, true) * var (true, h, false)

omit [DecidableEq H] in
lemma det2_ne (h : H) : det2 h ≠ 0 := var_det_ne (by simp) (by simp) (by simp) (by simp)

lemma det_eq (s s' : Finset H) (h : H) :
    sh s (gu h) * sh s' (gv h) + sh s (gv h) * sh s' (gu h)
      = if h ∈ symmDiff s s' then det2 h else 0 := by
  have := two0 (F := Rat2 (Bool × H × Bool))
  simp only [sh, gu, gv, ren_var, det2, Finset.mem_symmDiff]
  by_cases h1 : h ∈ s <;> by_cases h2 : h ∈ s' <;> simp [h1, h2]
  · linear_combination (var (true, h, false) * var (true, h, true)) * this
  · ring
  · linear_combination (var (false, h, false) * var (false, h, true)) * this

variable {τ : H × Fin 6 → H × Fin 6}

/-- The generic system. -/
noncomputable abbrev GSol (τ : H × Fin 6 → H × Fin 6) :
    Submodule (Rat2 (H × Bool)) (H → Fin 3 → Rat2 (H × Bool)) :=
  Sol τ (gu : H → Rat2 (H × Bool)) gv

lemma shP_mem {P : H → Fin 3 → Rat2 (H × Bool)} (hP : P ∈ GSol τ) (s : Finset H) :
    shP s P ∈ Sol τ (fun h => sh s (gu h)) (fun h => sh s (gv h)) := by
  intro x
  have := congrArg (sh s) (hP x)
  simpa [val, shP] using this

lemma iso [Fintype H] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x)
    {P Q : H → Fin 3 → Rat2 (H × Bool)} (hP : P ∈ GSol τ) (hQ : Q ∈ GSol τ) (s s' : Finset H) :
    ∑ h ∈ symmDiff s s', det2 h * br (shP s P h) (shP s' Q h) = 0 := by
  have := iso_sum inv ne (shP_mem hP s) (shP_mem hQ s')
  simp only [det_eq, ite_mul, zero_mul] at this
  rwa [Finset.sum_ite_mem, Finset.univ_inter] at this

/-- The direction at `h` does not depend on the weight at `h`. -/
lemma dir_h [Fintype H] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x)
    {P Q : H → Fin 3 → Rat2 (H × Bool)} (hP : P ∈ GSol τ) (hQ : Q ∈ GSol τ) {s s' : Finset H} {h : H}
    (hs : symmDiff s s' = {h}) : br (shP s P h) (shP s' Q h) = 0 := by
  have := iso inv ne hP hQ s s'
  rw [hs, Finset.sum_singleton] at this
  exact (mul_eq_zero.1 this).resolve_left (det2_ne h)

/-- All solutions have the same direction at `h`. -/
lemma dir_same [Fintype H] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x)
    {P Q : H → Fin 3 → Rat2 (H × Bool)} (hP : P ∈ GSol τ) (hQ : Q ∈ GSol τ) {h : H}
    (hn : NC (P h)) : br (P h) (Q h) = 0 := by
  have h1 : br (shP ∅ P h) (shP {h} P h) = 0 := dir_h inv ne hP hP (by simp [symmDiff])
  have h2 : br (shP {h} P h) (shP ∅ Q h) = 0 := dir_h inv ne hP hQ (by simp [symmDiff])
  have := par_trans (nc_shP.2 hn) h1 h2
  rw [br_shP] at this
  exact (map_eq_zero _).1 this

end Shift

end Girth6
