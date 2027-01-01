import Shifts.Products
import Shifts.Linear
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Orthogonal and unitary groups acting on any set

`W` is a finite-dimensional vector space over a field `F`, for example a finite one, and `B` is a
nondegenerate form on `W` with `B y x = σ (B x y)`, where either `σ` is the identity and `F` does not
have characteristic 2 (a symmetric bilinear form), or `σ` is another automorphism of `F` (a hermitian
form). `isoms B` is the group of all linear automorphisms that preserve `B`. A *reflection* is an
element of this group that fixes every vector of some hyperplane. Let `isoms B` act transitively on the
vertices of a finite graph so that each reflection moves each vertex to a neighbour or leaves it where
it is. Then the graph has a Hamilton cycle, through any given edge from `x` to `r • x` with `r` a
reflection.
-/

open Equiv

namespace Shifts

universe v

section isometry
variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {σ : F →+* F}

/-- The linear automorphisms that preserve the form `B`. -/
def isoms (B : W →ₛₗ[σ] W →ₗ[F] F) : Subgroup (W ≃ₗ[F] W) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x y => by
    show B (f (g x)) (f (g y)) = B x y
    rw [hf, hg]
  inv_mem' := fun {g} hg x y => by
    have h := hg (g⁻¹ x) (g⁻¹ y)
    have h1 : ∀ z, g (g⁻¹ z) = z := g.apply_symm_apply
    rw [h1, h1] at h
    exact h.symm

variable (B : W →ₛₗ[σ] W →ₗ[F] F)

/-- The elements of `isoms B` that fix every vector of `U`. -/
def ifix (U : Submodule F W) : Subgroup (W ≃ₗ[F] W) := isoms B ⊓ fixer U

/-- The reflections in `ifix B U`. -/
def irefl (U : Submodule F W) : Set (ifix B U) := {s | (s : W ≃ₗ[F] W) ∈ reflections F W}

/-- The vectors orthogonal to `U`. -/
def perp (U : Submodule F W) : Submodule F W where
  carrier := {x | ∀ y ∈ U, B y x = 0}
  zero_mem' := fun y _ => map_zero _
  add_mem' := fun {a b} ha hb y hy => by rw [map_add, ha y hy, hb y hy, add_zero]
  smul_mem' := fun c x hx y hy => by rw [map_smul, hx y hy, smul_zero]

variable {B} {U : Submodule F W}

lemma irefl_one : (1 : ifix B U) ∈ irefl B U := one_mem_reflections
lemma irefl_inv : ∀ s ∈ irefl B U, s⁻¹ ∈ irefl B U := fun _ hs => reflections_inv _ hs
lemma irefl_conj : ∀ g : ifix B U, ∀ s ∈ irefl B U, g * s * g⁻¹ ∈ irefl B U :=
  fun g _ hs => reflections_conj (g : W ≃ₗ[F] W) _ hs

lemma form_add (x y a : W) (c d : F) :
    B (x + c • a) (y + d • a) = B x y + d * B x a + σ c * B a y + σ c * d * B a a := by
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.map_smulₛₗ,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

lemma form_smul (c : F) (x y : W) : B (c • x) y = σ c * B x y := by
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

/-- Two vectors of a subspace that are not orthogonal give a vector of it with `B u u ≠ 0`. -/
lemma exists_aniso (hB : B.IsSymm) (hσ : (2 : F) ≠ 0 ∨ σ ≠ RingHom.id F) {Y : Submodule F W}
    {y z : W} (hy : y ∈ Y) (hz : z ∈ Y) (h : B y z ≠ 0) : ∃ u ∈ Y, B u u ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : ∀ w ∈ Y, B w y = - B y w := by
    intro w hw
    have h2 := hc _ (Y.add_mem hy hw)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hc y hy, hc w hw, zero_add,
      add_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h3 : ∀ c, σ c = c := by
    intro c
    have h4 := h1 _ (Y.smul_mem c hz)
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, h1 z hz, map_smul, smul_eq_mul, smul_eq_mul,
      mul_neg, neg_inj] at h4
    exact mul_right_cancel₀ h h4
  rcases hσ with h5 | h5
  · have h6 := h1 z hz
    rw [← hB.eq, h3] at h6
    have : (2 : F) * B y z = 0 := by rw [two_mul]; nth_rw 1 [h6]; exact neg_add_cancel _
    exact (mul_ne_zero h5 h) this
  · exact h5 (RingHom.ext h3)

/-- A scalar other than 1 of norm 1. -/
lemma exists_norm_one (hB : B.IsSymm) (hσ : (2 : F) ≠ 0 ∨ σ ≠ RingHom.id F) {u : W}
    (hu : B u u ≠ 0) : ∃ c : F, σ c * c = 1 ∧ σ c ≠ 1 := by
  rcases hσ with h | h
  · refine ⟨-1, by rw [map_neg, map_one]; ring, ?_⟩
    rw [map_neg, map_one]
    intro h1
    apply h
    linear_combination -h1
  · have h2 : ∀ d, σ (σ d) = d := by
      intro d
      have e : B u ((d * (B u u)⁻¹) • u) = d := by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one]
      rw [← e, hB.eq, hB.eq]
    obtain ⟨c, hc⟩ : ∃ c, σ c ≠ c := by
      by_contra hc
      push Not at hc
      exact h (RingHom.ext hc)
    have hc0 : c ≠ 0 := by rintro rfl; exact hc (map_zero σ)
    have hs0 : σ c ≠ 0 := (map_ne_zero σ).2 hc0
    refine ⟨c / σ c, ?_, ?_⟩
    · rw [map_div₀, h2, div_mul_div_comm, mul_comm, div_self (mul_ne_zero hc0 hs0)]
    · rw [map_div₀, h2]
      intro h1
      exact hc ((div_eq_one_iff_eq hc0).1 h1)

/-- **A reflection that takes `w` to `u`.** -/
lemma exists_move_refl (hB : B.IsSymm) {u w : W} (h : B u u = B w w) (h0 : B (u - w) w ≠ 0) :
    ∃ s ∈ isoms B, s ∈ reflections F W ∧ s w = u ∧ ∀ y, B (u - w) y = 0 → s y = y := by
  let a := u - w
  have ha : a = u - w := rfl
  rw [← ha] at h0 ⊢
  have hu : u = w + a := by rw [ha]; abel
  have h1 : B w a + B a w + B a a = 0 := by
    have : B (w + a) (w + a) = B w w := by rw [← hu, h]
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply] at this
    linear_combination this
  have h2 : B w a ≠ 0 := by
    rw [← hB.eq]; exact (map_ne_zero σ).2 h0
  let f : Module.Dual F W := (B a w)⁻¹ • B a
  have hf : ∀ y, f y = (B a w)⁻¹ * B a y := fun y => rfl
  have h3 : 1 + f a ≠ 0 := by
    rw [hf]
    intro h4
    apply h2
    have h5 : B a w + B a a = 0 := by
      have := congrArg (B a w * ·) h4
      simp only [mul_add, mul_one, mul_zero, ← mul_assoc, mul_inv_cancel₀ h0, one_mul] at this
      exact this
    linear_combination h1 - h5
  have hs : ∀ y, reflect f a h3 y = y + f y • a := fun y => rfl
  refine ⟨reflect f a h3, fun x y => ?_, reflect_mem _ _ _, ?_, fun y hy => ?_⟩
  · rw [hs, hs, form_add, hf, hf, map_mul, map_inv₀, hB.eq, hB.eq]
    have h6 : (B a w)⁻¹ + (B w a)⁻¹ + (B w a)⁻¹ * (B a w)⁻¹ * B a a = 0 := by
      have h7 : B a a = - (B w a + B a w) := by linear_combination h1
      rw [h7]
      field_simp
      ring
    linear_combination (B x a * B a y) * h6
  · rw [hs, hf, inv_mul_cancel₀ h0, one_smul, hu]
  · rw [hs, hf, hy, mul_zero, zero_smul, add_zero]

/-- `B` is nondegenerate on the vectors orthogonal to `U`. -/
def NonDeg (B : W →ₛₗ[σ] W →ₗ[F] F) (U : Submodule F W) : Prop :=
  ∀ x ∈ perp B U, x ≠ 0 → ∃ z ∈ perp B U, B x z ≠ 0

lemma mem_sup_line {U : Submodule F W} {u x : W} :
    x ∈ U ⊔ Submodule.span F {u} ↔ ∃ y ∈ U, ∃ c : F, x = y + c • u := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨y, hy, c, rfl⟩
  · rintro ⟨y, hy, c, rfl⟩
    exact ⟨y, hy, _, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, rfl⟩

lemma mem_perp_sup {U : Submodule F W} {u x : W} :
    x ∈ perp B (U ⊔ Submodule.span F {u}) ↔ x ∈ perp B U ∧ B u x = 0 := by
  constructor
  · intro h
    exact ⟨fun y hy => h y (mem_sup_line.2 ⟨y, hy, 0, by rw [zero_smul, add_zero]⟩),
      h u (mem_sup_line.2 ⟨0, U.zero_mem, 1, by rw [one_smul, zero_add]⟩)⟩
  · rintro ⟨h1, h2⟩ z hz
    obtain ⟨y, hy, c, rfl⟩ := mem_sup_line.1 hz
    rw [map_add, LinearMap.add_apply, h1 y hy, LinearMap.map_smulₛₗ, LinearMap.smul_apply, h2,
      smul_zero, add_zero]

/-- The step from `U` to `U + F u`. -/
lemma NonDeg.sup (hB : B.IsSymm) (h : NonDeg B U) {u : W} (hu : u ∈ perp B U) (huu : B u u ≠ 0) :
    NonDeg B (U ⊔ Submodule.span F {u}) := by
  intro x hx hx0
  obtain ⟨h1, h2⟩ := mem_perp_sup.1 hx
  obtain ⟨z, hz, hxz⟩ := h x h1 hx0
  have h3 : B x u = 0 := by rw [← hB.eq, h2, map_zero]
  refine ⟨z - (B u z * (B u u)⁻¹) • u, mem_perp_sup.2 ⟨(perp B U).sub_mem hz
    ((perp B U).smul_mem _ hu), ?_⟩, ?_⟩
  · rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ huu, mul_one, sub_self]
  · rw [map_sub, map_smul, h3, smul_zero, sub_zero]; exact hxz

/-- An element of `ifix B U` changes each vector by a vector orthogonal to `U`. -/
lemma sub_mem_perp (g : ifix B U) (x : W) : (g : W ≃ₗ[F] W) x - x ∈ perp B U := by
  intro y hy
  have h := g.2.1 y x
  rw [g.2.2 y hy] at h
  rw [map_sub, h, sub_self]

/-- A reflection `x ↦ x + f x • a` fixes all vectors orthogonal to `a`. -/
lemma refl_fix (hnd : B.SeparatingLeft) (hB : B.IsSymm) {s : W ≃ₗ[F] W} (hs : s ∈ isoms B)
    {f : Module.Dual F W} {a : W} (hf : ∀ x, s x = x + f x • a) {x : W} (hx : B a x = 0) :
    s x = x := by
  by_cases ha : a = 0
  · rw [hf, ha, smul_zero, add_zero]
  obtain ⟨z, hz⟩ : ∃ z, B a z ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (hnd a hc)
  have hxa : B x a = 0 := by rw [← hB.eq, hx, map_zero]
  obtain ⟨y, hy⟩ := s.surjective z
  have h1 := hs x y
  rw [hf x, hf y, form_add, hxa] at h1
  have h2 : σ (f x) * B a z = 0 := by
    rw [← hy, hf y, map_add, map_smul, smul_eq_mul]
    linear_combination h1
  have h3 : f x = 0 := (map_eq_zero σ).1 ((mul_eq_zero.1 h2).resolve_right hz)
  rw [hf, h3, zero_smul, add_zero]

/-- The elements of `ifix B U` that map the line of `u` to itself. -/
def lineStab (B : W →ₛₗ[σ] W →ₗ[F] F) (U : Submodule F W) (u : W) : Subgroup (ifix B U) where
  carrier := {g | ∃ c : F, c ≠ 0 ∧ (g : W ≃ₗ[F] W) u = c • u}
  one_mem' := ⟨1, one_ne_zero, (one_smul F u).symm⟩
  mul_mem' := by
    rintro a b ⟨c, hc, h1⟩ ⟨d, hd, h2⟩
    refine ⟨d * c, mul_ne_zero hd hc, ?_⟩
    show (a : W ≃ₗ[F] W) ((b : W ≃ₗ[F] W) u) = _
    rw [h2, map_smul, h1, smul_smul]
  inv_mem' := by
    rintro a ⟨c, hc, h1⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    apply (a : W ≃ₗ[F] W).injective
    have h2 : (a : W ≃ₗ[F] W) ((a : W ≃ₗ[F] W)⁻¹ u) = u := (a : W ≃ₗ[F] W).apply_symm_apply u
    show (a : W ≃ₗ[F] W) ((a : W ≃ₗ[F] W)⁻¹ u) = _
    rw [h2, map_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma mem_lineStab {u : W} {g : ifix B U} :
    g ∈ lineStab B U u ↔ ∃ c : F, c ≠ 0 ∧ (g : W ≃ₗ[F] W) u = c • u := Iff.rfl

/-- **Reflections meet every coset of the stabilizer of a line.** -/
lemma lineStab_coset (hB : B.IsSymm) (hσ : (2 : F) ≠ 0 ∨ σ ≠ RingHom.id F) {u : W}
    (hu : u ∈ perp B U) (huu : B u u ≠ 0) (k : ifix B U) :
    ∃ s ∈ irefl B U, ∃ h ∈ lineStab B U u, s = h * k := by
  let w := (k : W ≃ₗ[F] W)⁻¹ u
  have hkw : (k : W ≃ₗ[F] W) w = u := (k : W ≃ₗ[F] W).apply_symm_apply u
  have hw : B w w = B u u := by rw [← hkw]; exact (k.2.1 w w).symm
  have hwU : w ∈ perp B U := by
    have := (perp B U).sub_mem hu (sub_mem_perp k w)
    rwa [hkw, sub_sub_cancel] at this
  -- a reflection that takes `w` to a multiple of `u`
  have key : ∀ c : F, σ c * c = 1 → B (c • u - w) w ≠ 0 →
      ∃ s ∈ irefl B U, ∃ h ∈ lineStab B U u, s = h * k := by
    intro c hc h0
    have hcc : B (c • u) (c • u) = B w w := by
      rw [form_smul, map_smul, smul_eq_mul, ← mul_assoc, hc, one_mul, hw]
    obtain ⟨s, h1, h2, h3, h4⟩ := exists_move_refl hB hcc h0
    have hsU : s ∈ ifix B U := ⟨h1, fun y hy => h4 y (by
      rw [← hB.eq, ((perp B U).sub_mem ((perp B U).smul_mem c hu) hwU) y hy, map_zero])⟩
    refine ⟨⟨s, hsU⟩, h2, ⟨s, hsU⟩ * k⁻¹, ⟨c, ?_, ?_⟩, by rw [inv_mul_cancel_right]⟩
    · rintro rfl; rw [mul_zero] at hc; exact zero_ne_one hc
    · exact h3
  by_cases h0 : B (u - w) w = 0
  · obtain ⟨c, hc, hc1⟩ := exists_norm_one hB hσ huu
    refine key c hc fun h => hc1 ?_
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h h0
    rw [form_smul, h0, hw] at h
    exact mul_right_cancel₀ huu (h.trans (one_mul _).symm)
  · exact key 1 (by rw [map_one, one_mul]) (by rwa [one_smul])

/-- What is proved by induction on `U`: reflections generate `ifix B U`, and in every transitive action
every edge is on a tour. -/
def IsomGood (B : W →ₛₗ[σ] W →ₗ[F] F) (U : Submodule F W) : Prop :=
  Subgroup.closure (irefl B U) = ⊤ ∧ ∀ (A : Type v) [MulAction (ifix B U) A] [Finite A]
    [MulAction.IsPretransitive (ifix B U) A], AllEdges (irefl B U) A

/-- The elements of `ifix B U` that map the line of `u` to itself and fix all vectors orthogonal to
`u`. -/
def axisStab (B : W →ₛₗ[σ] W →ₗ[F] F) (U : Submodule F W) (u : W) : Subgroup (ifix B U) where
  carrier := {n | n ∈ lineStab B U u ∧ ∀ y, B u y = 0 → (n : W ≃ₗ[F] W) y = y}
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun y hy => by
    show (a : W ≃ₗ[F] W) ((b : W ≃ₗ[F] W) y) = y
    rw [hb.2 y hy, ha.2 y hy]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun y hy => by
    apply (a : W ≃ₗ[F] W).injective
    rw [ha.2 y hy]; exact (a : W ≃ₗ[F] W).apply_symm_apply y⟩

/-- **The stabilizer of a line.** If `U + F u` is good, the stabilizer of the line of `u` in `ifix B U`
is generated by reflections, and tours of its orbits exist in every action. -/
lemma lineStab_full (hB : B.IsSymm) {u : W} (hu : u ∈ perp B U) (huu : B u u ≠ 0)
    (ih : IsomGood.{v} B (U ⊔ Submodule.span F {u})) :
    lineStab B U u ≤ Subgroup.closure (irefl B U ∩ lineStab B U u) ∧
      ∀ (A : Type v) [MulAction (ifix B U) A] [Finite A],
        EdgeFull (irefl B U) (lineStab B U u) A := by
  have hUU' : U ≤ U ⊔ Submodule.span F {u} := le_sup_left
  have huU' : u ∈ U ⊔ Submodule.span F {u} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  let ι : ifix B (U ⊔ Submodule.span F {u}) →* ifix B U :=
    Subgroup.inclusion (inf_le_inf_left _ (fixer_mono hUU'))
  -- the elements that fix `u`
  have hfix : ∀ g : ifix B U, (g : W ≃ₗ[F] W) u = u → ∃ g', g = ι g' := by
    intro g hg
    refine ⟨⟨g, g.2.1, fun y hy => ?_⟩, rfl⟩
    obtain ⟨z, hz, c, rfl⟩ := mem_sup_line.1 hy
    rw [map_add, map_smul, hg, g.2.2 z hz]
  refine full_of_mul irefl_one irefl_inv irefl_conj (N := axisStab B U u) ih.1 ih.2 ι
    (fun k => ⟨1, one_ne_zero, by rw [one_smul]; exact k.2.2 u huU'⟩) (fun _ ht => ht)
    (fun n hn => hn.1) (fun n hn => ?_) (fun g hg n hn => ⟨mul_mem (mul_mem hg hn.1) (inv_mem hg),
      fun y hy => ?_⟩) (fun g hg => ?_) fun s hs hsH => ?_
  · -- elements of `axisStab` are reflections
    refine ⟨(B u u)⁻¹ • B u, (n : W ≃ₗ[F] W) u - u, fun y => ?_⟩
    have h1 := hn.2 (y - ((B u u)⁻¹ * B u y) • u) (by
      rw [map_sub, map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ huu, one_mul, sub_self])
    show (n : W ≃ₗ[F] W) y = y + ((B u u)⁻¹ * B u y) • _
    rw [map_sub, map_smul] at h1
    rw [smul_sub, ← sub_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]; abel
  · -- `axisStab` is normal
    obtain ⟨c, hc, h1⟩ := hg
    have h2 : (g : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W)⁻¹ y) = y := (g : W ≃ₗ[F] W).apply_symm_apply y
    show (g : W ≃ₗ[F] W) ((n : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W)⁻¹ y)) = y
    rw [hn.2 _ ?_, h2]
    have h3 := g.2.1 u ((g : W ≃ₗ[F] W)⁻¹ y)
    rw [h2, h1, form_smul, hy, mul_zero] at h3
    exact h3.symm
  · -- every element is a product
    obtain ⟨c, hc, h1⟩ := hg
    have h2 : σ c * c = 1 := by
      have h3 := g.2.1 u u
      rw [h1, form_smul, map_smul, smul_eq_mul, ← mul_assoc] at h3
      exact mul_right_cancel₀ huu (h3.trans (one_mul _).symm)
    by_cases hc1 : c = 1
    · obtain ⟨g', h⟩ := hfix g (by rw [h1, hc1, one_smul])
      exact ⟨1, one_mem _, g', by rw [one_mul]; exact h⟩
    · have hc2 : σ c ≠ 1 := fun h => hc1 (by rwa [h, one_mul] at h2)
      have h4 : ∀ y, B (c • u - u) y = (σ c - 1) * B u y := by
        intro y
        rw [map_sub, LinearMap.sub_apply, form_smul]; ring
      obtain ⟨s, s1, s2, s3, s4⟩ := exists_move_refl hB (u := c • u) (w := u) (by
        rw [form_smul, map_smul, smul_eq_mul, ← mul_assoc, h2, one_mul]) (by
        rw [h4]; exact mul_ne_zero (sub_ne_zero.2 hc2) huu)
      let n : ifix B U := ⟨s, s1, fun y hy => s4 y (by
        rw [h4, ← hB.eq, hu y hy, map_zero, mul_zero])⟩
      obtain ⟨g', h⟩ := hfix (n⁻¹ * g) (by
        show s⁻¹ ((g : W ≃ₗ[F] W) u) = u
        rw [h1, ← s3]; exact s.symm_apply_apply u)
      exact ⟨n, ⟨⟨c, hc, s3⟩, fun y hy => s4 y (by rw [h4, hy, mul_zero])⟩, g',
        by rw [← h, mul_inv_cancel_left]⟩
  · -- a reflection that maps the line to itself fixes `u` or is in `axisStab`
    obtain ⟨f, a, hf⟩ := id hs
    obtain ⟨c, hc, h1⟩ := id hsH
    have h2 := hf u
    by_cases h3 : f u = 0
    · obtain ⟨s', rfl⟩ := hfix s (by rw [h2, h3, zero_smul, add_zero])
      exact Or.inr ⟨s', hs, rfl⟩
    refine Or.inl ⟨hsH, fun y hy => ?_⟩
    have h4 : a = ((f u)⁻¹ * (c - 1)) • u := by
      rw [mul_smul, sub_smul, one_smul, ← h1, h2, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ h3, one_smul]
    have h5 := s.2.1 u y
    have h6 := hf y
    rw [h4, smul_smul] at h6
    rw [h1, h6, form_smul, map_add, map_smul, hy, zero_add, smul_eq_mul] at h5
    have h7 := ((mul_eq_zero.1 h5).resolve_left ((map_ne_zero σ).2 hc))
    rw [h6, (mul_eq_zero.1 h7).resolve_right huu, zero_smul, add_zero]

/-- The elements of `ifix B U` that fix `a`. -/
def vecStab (B : W →ₛₗ[σ] W →ₗ[F] F) (U : Submodule F W) (a : W) : Subgroup (ifix B U) where
  carrier := {g | (g : W ≃ₗ[F] W) a = a}
  one_mem' := rfl
  mul_mem' := fun {g h} h1 h2 => by
    show (g : W ≃ₗ[F] W) ((h : W ≃ₗ[F] W) a) = a
    rw [show (h : W ≃ₗ[F] W) a = a from h2]; exact h1
  inv_mem' := fun {g} h1 => by
    apply (g : W ≃ₗ[F] W).injective
    rw [show (g : W ≃ₗ[F] W) a = a from h1]
    exact (g : W ≃ₗ[F] W).apply_symm_apply a

lemma mem_vecStab {a : W} {g : ifix B U} : g ∈ vecStab B U a ↔ (g : W ≃ₗ[F] W) a = a := Iff.rfl

/-- **Theorem 15, inductive form.** -/
theorem isom_good [FiniteDimensional F W] (hB : B.IsSymm) (hσ : (2 : F) ≠ 0 ∨ σ ≠ RingHom.id F)
    (hnd : B.SeparatingLeft) (U : Submodule F W) (hU : NonDeg B U) : IsomGood.{v} B U := by
  induction U using WellFoundedGT.induction with
  | ind U ih =>
  have hih : ∀ u ∈ perp B U, B u u ≠ 0 → IsomGood.{v} B (U ⊔ Submodule.span F {u}) := by
    intro u hu huu
    have huU' : u ∈ U ⊔ Submodule.span F {u} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    exact ih _ (lt_of_le_of_ne le_sup_left fun h => huu (hu u (h ▸ huU'))) (hU.sup hB hu huu)
  have hgen : Subgroup.closure (irefl B U) = ⊤ := by
    refine top_unique fun k _ => ?_
    by_cases h0 : ∃ x ∈ perp B U, x ≠ 0
    · obtain ⟨x, hx, hx0⟩ := h0
      obtain ⟨z, hz, h⟩ := hU x hx hx0
      obtain ⟨u, hu, huu⟩ := exists_aniso hB hσ hx hz h
      have h1 := (lineStab_full hB hu huu (hih u hu huu)).1
      obtain ⟨s, hs, h, hh, e⟩ := lineStab_coset hB hσ hu huu k
      have : k = h⁻¹ * s := by rw [e, inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem (Subgroup.closure_mono Set.inter_subset_left (h1 hh)))
        (Subgroup.subset_closure hs)
    · push Not at h0
      have : k = 1 := by
        apply Subtype.ext
        ext1 y
        exact sub_eq_zero.1 (h0 _ (sub_mem_perp k y))
      rw [this]; exact one_mem _
  refine ⟨hgen, fun A _ _ _ x r hr hrx => ?_⟩
  obtain ⟨f, a, hf⟩ := id hr
  obtain ⟨z, hz⟩ : ∃ z, f z • a ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hrx
    have : r = 1 := by
      apply Subtype.ext
      ext1 y
      rw [hf, hc, add_zero]; rfl
    rw [this, one_smul]
  have ha0 : a ≠ 0 := fun h => hz (by rw [h, smul_zero])
  have hfz : f z ≠ 0 := fun h => hz (by rw [h, zero_smul])
  have ha : a ∈ perp B U := by
    have h1 := (perp B U).smul_mem (f z)⁻¹ (sub_mem_perp r z)
    rwa [hf, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hfz, one_smul] at h1
  -- if every element is a reflection, there is nothing to do
  have hall : (∀ g : ifix B U, g ∈ irefl B U) →
      ∃ τ : Perm A, Tour (irefl B U) ⊤ (Set.univ : Set A) τ ∧ τ x = r • x := by
    intro h
    have := EdgeFull.of_subset (V := A) (K := ⊤) irefl_one (fun k _ => h k) x r hr trivial hrx
    rwa [orbit_top_eq] at this
  by_cases hcase : ∃ u ∈ perp B U, B u u ≠ 0 ∧ B a u = 0
  · obtain ⟨u, hu, huu, hau⟩ := hcase
    obtain ⟨h1, h2⟩ := lineStab_full hB hu huu (hih u hu huu)
    have h3 := tour_of_adjacent (K := ⊤) irefl_one irefl_inv irefl_conj le_top h1 (h2 A) (x := x)
      (fun v _ w _ _ => by
        obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq (ifix B U) v w
        obtain ⟨s, hs, h, hh, rfl⟩ := lineStab_coset hB hσ hu huu k
        exact ⟨_, hs, trivial, ⟨h, hh⟩, by rw [mul_smul]; rfl⟩) hr
      (mem_lineStab.2 ⟨1, one_ne_zero, by
        rw [one_smul]; exact refl_fix hnd hB r.2.1 hf hau⟩) hrx
    rwa [orbit_top_eq] at h3
  push Not at hcase
  -- now `perp B U` has dimension 1 or 2
  obtain ⟨b₀, hb₀, hab₀⟩ := hU a ha ha0
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ perp B U, B a b = 1 :=
    ⟨(B a b₀)⁻¹ • b₀, (perp B U).smul_mem _ hb₀, by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hab₀]⟩
  have hYY : ∀ y ∈ perp B U, B a y = 0 → ∀ z ∈ perp B U, B a z = 0 → B y z = 0 := by
    intro y hy hay z hz haz
    by_contra h
    obtain ⟨u, hu, huu⟩ := exists_aniso hB hσ (Y := perp B (U ⊔ Submodule.span F {a}))
      (mem_perp_sup.2 ⟨hy, hay⟩) (mem_perp_sup.2 ⟨hz, haz⟩) h
    obtain ⟨h1, h2⟩ := mem_perp_sup.1 hu
    exact hcase u h1 huu h2
  have hline : ∀ y ∈ perp B U, B a y = 0 → y = B b y • a := by
    intro y hy hay
    by_contra hne
    obtain ⟨z, hz, h⟩ := hU (y - B b y • a) ((perp B U).sub_mem hy ((perp B U).smul_mem _ ha))
      (sub_ne_zero.2 hne)
    apply h
    have h1 := hYY y hy hay (z - B a z • b) ((perp B U).sub_mem hz ((perp B U).smul_mem _ hb)) (by
      rw [map_sub, map_smul, hab, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul] at h1
    rw [map_sub, LinearMap.sub_apply, form_smul, hB.eq]
    linear_combination h1
  by_cases haa : B a a = 0
  · -- `a` is isotropic: transvections of a hyperbolic plane
    have hHS : ∀ g ∈ vecStab B U a, g ∈ irefl B U := by
      intro g hg
      refine ⟨(B b).comp ((g : W ≃ₗ[F] W).toLinearMap - LinearMap.id), a, fun y => ?_⟩
      have h1 := hline _ (sub_mem_perp g y) (by
        have h2 := g.2.1 a y
        rw [mem_vecStab.1 hg] at h2
        rw [map_sub, h2, sub_self])
      show (g : W ≃ₗ[F] W) y = y + B b ((g : W ≃ₗ[F] W) y - y) • a
      rw [← h1, add_sub_cancel]
    have hSM : ∀ s ∈ irefl B U, s ∈ lineStab B U a → s ∈ vecStab B U a := by
      rintro s ⟨f', a', hf'⟩ ⟨c, hc, h1⟩
      rw [mem_vecStab]
      by_cases h3 : f' a = 0
      · rw [hf', h3, zero_smul, add_zero]
      refine refl_fix hnd hB s.2.1 hf' ?_
      have h4 : a' = ((f' a)⁻¹ * (c - 1)) • a := by
        rw [mul_smul, sub_smul, one_smul, ← h1, hf', add_sub_cancel_left, smul_smul,
          inv_mul_cancel₀ h3, one_smul]
      rw [h4, form_smul, haa, mul_zero]
    by_cases hM : lineStab B U a = ⊤
    · refine hall fun g => hHS g ?_
      have h1 : Subgroup.closure (irefl B U) ≤ vecStab B U a :=
        (Subgroup.closure_le _).2 fun s hs => hSM s hs (hM ▸ Subgroup.mem_top s)
      exact h1 (hgen ▸ Subgroup.mem_top g)
    · refine tour_of_parts irefl_one irefl_inv irefl_conj (H := vecStab B U a) (M := lineStab B U a)
        (fun h hh => ⟨1, one_ne_zero, by rw [one_smul]; exact hh⟩) hM ?_
        (fun s hs hsM => Or.inl (hSM s hs hsM))
        (fun h hh => Subgroup.subset_closure ⟨hHS h hh, hh⟩) (.of_subset irefl_one hHS) ?_ hr
        (refl_fix hnd hB r.2.1 hf haa) hrx
      · intro m hm h hh
        obtain ⟨c, hc, h1⟩ := (lineStab B U a).inv_mem hm
        show (m : W ≃ₗ[F] W) ((h : W ≃ₗ[F] W) ((m : W ≃ₗ[F] W)⁻¹ a)) = a
        have h1 : (m : W ≃ₗ[F] W)⁻¹ a = c • a := h1
        have h2 : (m : W ≃ₗ[F] W) ((m : W ≃ₗ[F] W)⁻¹ a) = a := (m : W ≃ₗ[F] W).apply_symm_apply a
        rw [h1, map_smul, mem_vecStab.1 hh, ← h1, h2]
      · intro k hk
        let w := (k : W ≃ₗ[F] W)⁻¹ a
        have hkw : (k : W ≃ₗ[F] W) w = a := (k : W ≃ₗ[F] W).apply_symm_apply a
        have hw : B w w = B a a := by rw [← hkw]; exact (k.2.1 w w).symm
        have hwU : w ∈ perp B U := by
          have := (perp B U).sub_mem ha (sub_mem_perp k w)
          rwa [hkw, sub_sub_cancel] at this
        have haw : B a w ≠ 0 := by
          intro h
          have h1 := hline w hwU h
          apply hk
          have h2 : B b w ≠ 0 := by
            intro h3
            rw [h3, zero_smul] at h1
            rw [h1, map_zero] at hkw
            exact ha0 hkw.symm
          rw [← (lineStab B U a).inv_mem_iff]
          exact ⟨_, h2, h1⟩
        obtain ⟨s, h1, h2, h3, h4⟩ := exists_move_refl hB hw.symm (by
          rw [map_sub, LinearMap.sub_apply, hw, haa, sub_zero]; exact haw)
        have hsU : s ∈ ifix B U := ⟨h1, fun y hy => h4 y (by
          rw [← hB.eq, ((perp B U).sub_mem ha hwU) y hy, map_zero])⟩
        exact ⟨⟨s, hsU⟩, h2, ⟨s, hsU⟩ * k⁻¹, h3, by rw [inv_mul_cancel_right]⟩
  · -- `perp B U` is the line of `a`
    refine hall fun g => ?_
    refine ⟨(B a a)⁻¹ • (B a).comp ((g : W ≃ₗ[F] W).toLinearMap - LinearMap.id), a, fun y => ?_⟩
    show (g : W ≃ₗ[F] W) y = y + ((B a a)⁻¹ * B a ((g : W ≃ₗ[F] W) y - y)) • a
    have h1 := sub_mem_perp g y
    generalize hv : (g : W ≃ₗ[F] W) y - y = v at h1 ⊢
    have h2 : B a (v - ((B a a)⁻¹ * B a v) • a) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ haa, one_mul, sub_self]
    have h3 := hline _ ((perp B U).sub_mem h1 ((perp B U).smul_mem _ ha)) h2
    have h4 := h2
    rw [h3, map_smul, smul_eq_mul] at h4
    rw [(mul_eq_zero.1 h4).resolve_right haa, zero_smul, sub_eq_zero] at h3
    rw [← h3, ← hv, add_sub_cancel]

variable (B) in
/-- The reflections in `isoms B`. -/
def isomReflections : Set (isoms B) := {s | (s : W ≃ₗ[F] W) ∈ reflections F W}

/-- **Theorem 15.** Every edge is on a tour, for every transitive action of `isoms B`; and `isoms B` is
generated by reflections. -/
theorem isom_allEdges [FiniteDimensional F W] (hB : B.IsSymm)
    (hσ : (2 : F) ≠ 0 ∨ σ ≠ RingHom.id F) (hnd : B.SeparatingLeft) :
    Subgroup.closure (isomReflections B) = ⊤ ∧ ∀ (A : Type v) [MulAction (isoms B) A] [Finite A]
      [MulAction.IsPretransitive (isoms B) A], AllEdges (isomReflections B) A := by
  have hmem : ∀ x : W, x ∈ perp B ⊥ := fun x y hy => by
    rw [(Submodule.mem_bot F).1 hy, map_zero, LinearMap.zero_apply]
  have hgood := isom_good.{v} hB hσ hnd ⊥ fun x _ hx0 => by
    by_contra hc
    push Not at hc
    exact hx0 (hnd x fun y => hc y (hmem y))
  have hle : ∀ g : isoms B, (g : W ≃ₗ[F] W) ∈ ifix B ⊥ := fun g =>
    ⟨g.2, fun x hx => by rw [(Submodule.mem_bot F).1 hx, map_zero]⟩
  let ι : ifix B ⊥ →* isoms B := Subgroup.inclusion inf_le_left
  refine ⟨top_unique fun g _ => ?_, fun A _ _ _ x r hr hrx => ?_⟩
  · have h1 : (⟨g, hle g⟩ : ifix B ⊥) ∈ Subgroup.closure (irefl B ⊥) :=
      hgood.1 ▸ Subgroup.mem_top _
    have h2 : Subgroup.closure (irefl B ⊥) ≤ (Subgroup.closure (isomReflections B)).comap ι :=
      (Subgroup.closure_le _).2 fun s hs => Subgroup.subset_closure hs
    exact h2 h1
  · let _ : MulAction (ifix B ⊥) A := MulAction.compHom A ι
    have : MulAction.IsPretransitive (ifix B ⊥) A := ⟨fun d e => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (isoms B) d e
      exact ⟨⟨g, hle g⟩, hg⟩⟩
    obtain ⟨τ, t1, t2⟩ := hgood.2 A x ⟨r, hle r⟩ hr hrx
    refine ⟨τ, ⟨t1.out, fun y hy => ?_, t1.one⟩, t2⟩
    obtain ⟨s, s1, -, s3⟩ := t1.arc y hy
    exact ⟨ι s, s1, trivial, s3⟩

/-- **Orthogonal and unitary groups.** `B` is a nondegenerate form on the finite-dimensional space `W`
with `B y x = σ (B x y)`, and `2 ≠ 0` in `F` or `σ` is not the identity. The group of all linear
automorphisms that preserve `B` acts transitively on the vertices of a finite graph with at least three
vertices, and each reflection in it moves each vertex to a neighbour or fixes it. Every edge from `x` to
`r • x` with `r` a reflection is on a Hamilton cycle. -/
theorem isometry_cycle_through_edge [FiniteDimensional F W] (hB : B.IsSymm)
    (hσ : (2 : F) ≠ 0 ∨ σ ≠ RingHom.id F) (hnd : B.SeparatingLeft) {X : Type v} [Fintype X]
    [DecidableEq X] [MulAction (isoms B) X] [MulAction.IsPretransitive (isoms B) X]
    (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ isomReflections B, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x))
    {r : isoms B} (hr : r ∈ isomReflections B) {x : X} (hrx : r • x ≠ x) :
    ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges :=
  ((isom_allEdges hB hσ hnd).2 X).cycle h3 hadj hr hrx

/-- The graph is Hamiltonian. -/
theorem isHamiltonian_of_isometry [FiniteDimensional F W] (hB : B.IsSymm)
    (hσ : (2 : F) ≠ 0 ∨ σ ≠ RingHom.id F) (hnd : B.SeparatingLeft) {X : Type v} [Fintype X]
    [DecidableEq X] [MulAction (isoms B) X] [MulAction.IsPretransitive (isoms B) X]
    (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ isomReflections B, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) : Γ.IsHamiltonian := by
  obtain ⟨h1, h2⟩ := isom_allEdges.{v} hB hσ hnd
  refine (h2 X).isHamiltonian h3 hadj ?_
  by_contra hc
  push Not at hc
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card X)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (isoms B) x y
  have hle : Subgroup.closure (isomReflections B) ≤ MulAction.stabilizer _ x :=
    (Subgroup.closure_le _).2 fun s hs => hc s hs x
  exact hxy (hle (h1 ▸ Subgroup.mem_top g)).symm

end isometry

/-- **Orthogonal groups.** The special case of a symmetric bilinear form in characteristic other than 2. -/
theorem isHamiltonian_of_orthogonal_reflections {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (h2 : (2 : F) ≠ 0) (B : LinearMap.BilinForm F W) (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {X : Type v} [Fintype X] [DecidableEq X]
    [MulAction (isoms B) X] [MulAction.IsPretransitive (isoms B) X] (h3 : 3 ≤ Fintype.card X)
    {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ isomReflections B, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) : Γ.IsHamiltonian :=
  isHamiltonian_of_isometry ⟨hB⟩ (Or.inl h2) hnd h3 hadj

end Shifts

#print axioms Shifts.isometry_cycle_through_edge
#print axioms Shifts.isHamiltonian_of_isometry
#print axioms Shifts.isHamiltonian_of_orthogonal_reflections
