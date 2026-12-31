import Shifts.Parts
import Shifts.Linear
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Special linear groups acting on any set

`W` is a finite-dimensional vector space over a field, for example a finite one, and `SL(W)` is the
group of its linear automorphisms of determinant 1. A *transvection* is a map `x ↦ x + f x • u` with
`f u = 0`. Let `SL(W)` act transitively on the vertices of a finite graph so that each transvection
moves each vertex to a neighbour or leaves it where it is. Then the graph has a Hamilton cycle, through
any given edge from `x` to `r • x` with `r` a transvection.
-/

open Equiv

namespace Shifts

universe v

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

variable (F W) in
/-- The maps `x ↦ x + f x • u` with `f u = 0`. -/
def transvections : Set (W ≃ₗ[F] W) :=
  {g | ∃ (f : Module.Dual F W) (u : W), f u = 0 ∧ ∀ x, g x = x + f x • u}

lemma transvections_subset : transvections F W ⊆ reflections F W :=
  fun _ ⟨f, u, _, h⟩ => ⟨f, u, h⟩

lemma one_mem_transvections : (1 : W ≃ₗ[F] W) ∈ transvections F W :=
  ⟨0, 0, map_zero _, fun x => by simp⟩

lemma transvections_inv : ∀ s ∈ transvections F W, s⁻¹ ∈ transvections F W := by
  rintro s ⟨f, u, h0, h⟩
  refine ⟨f, -u, by rw [map_neg, h0, neg_zero], fun x => ?_⟩
  apply s.injective
  have h1 : s (s⁻¹ x) = x := s.apply_symm_apply x
  rw [h1, h, map_add, map_smul, map_neg, h0]
  simp

lemma transvections_conj :
    ∀ g : W ≃ₗ[F] W, ∀ s ∈ transvections F W, g * s * g⁻¹ ∈ transvections F W := by
  rintro g s ⟨f, u, h0, h⟩
  refine ⟨f.comp (g⁻¹ : W ≃ₗ[F] W).toLinearMap, g u, ?_, fun x => ?_⟩
  · show f (g⁻¹ (g u)) = 0
    rw [show g⁻¹ (g u) = u from g.symm_apply_apply u, h0]
  · have h1 : g (g⁻¹ x) = x := g.apply_symm_apply x
    show g (s (g⁻¹ x)) = x + f (g⁻¹ x) • g u
    rw [h, map_add, map_smul, h1]

/-- The determinant of `x ↦ x + f x • u` is `1 + f u`. -/
lemma det_of_form [FiniteDimensional F W] {g : W →ₗ[F] W} {f : Module.Dual F W} {u : W}
    (h : ∀ x, g x = x + f x • u) : LinearMap.det g = 1 + f u := by
  classical
  let b := Module.finBasis F W
  have e : LinearMap.toMatrix b b g =
      1 + Matrix.replicateCol Unit (fun i => b.repr u i) * Matrix.replicateRow Unit fun j => f (b j) := by
    ext i j
    rw [LinearMap.toMatrix_apply, h, map_add, map_smul, Matrix.add_apply, Matrix.mul_apply]
    simp [Matrix.one_apply, Finsupp.single_apply, mul_comm, eq_comm]
  rw [← LinearMap.det_toMatrix b, e, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  conv_rhs => rw [← b.sum_repr u, map_sum]
  simp [dotProduct, mul_comm]

/-- The automorphisms of determinant 1 that fix every vector of `U`. -/
noncomputable def sfixer (U : Submodule F W) : Subgroup (W ≃ₗ[F] W) :=
  fixer U ⊓ (LinearEquiv.det : (W ≃ₗ[F] W) →* Fˣ).ker

lemma mem_sfixer {U : Submodule F W} {g : W ≃ₗ[F] W} :
    g ∈ sfixer U ↔ (∀ x ∈ U, g x = x) ∧ LinearEquiv.det g = 1 := Iff.rfl

lemma sfixer_mono {U U' : Submodule F W} (h : U ≤ U') : sfixer U' ≤ sfixer U :=
  fun _ hg => ⟨fixer_mono h hg.1, hg.2⟩

lemma mem_sfixer_sup {U : Submodule F W} {w : W} {g : W ≃ₗ[F] W} (h : g ∈ sfixer U) (hw : g w = w) :
    g ∈ sfixer (U ⊔ Submodule.span F {w}) := ⟨mem_fixer_sup h.1 hw, h.2⟩

lemma transvections_det [FiniteDimensional F W] {s : W ≃ₗ[F] W} (hs : s ∈ transvections F W) :
    LinearEquiv.det s = 1 := by
  obtain ⟨f, u, h0, h⟩ := hs
  apply Units.ext
  rw [LinearEquiv.coe_det, det_of_form (g := (s : W →ₗ[F] W)) (f := f) (u := u) h, h0, add_zero]
  rfl

/-- The transvection `x ↦ x + f x • u`. -/
def transvect (f : Module.Dual F W) (u : W) (h : f u = 0) : W ≃ₗ[F] W :=
  reflect f u (by rw [h, add_zero]; exact one_ne_zero)

lemma transvect_apply (f : Module.Dual F W) (u : W) (h : f u = 0) (x : W) :
    transvect f u h x = x + f x • u := rfl

lemma transvect_mem (f : Module.Dual F W) (u : W) (h : f u = 0) :
    transvect f u h ∈ transvections F W := ⟨f, u, h, fun _ => rfl⟩

lemma mem_span_sup {U : Submodule F W} {w z : W} :
    z ∈ U ⊔ Submodule.span F {w} ↔ ∃ y ∈ U, ∃ c : F, z = y + c • w := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨y, hy, c, rfl⟩
  · rintro ⟨y, hy, c, rfl⟩
    exact ⟨y, hy, _, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w), rfl⟩

/-- Exchange: if `v ∉ U` is in the span of `U` and `w`, then `w` is in the span of `U` and `v`. -/
lemma mem_span_exchange {U : Submodule F W} {v w : W} (hv : v ∉ U)
    (h : v ∈ U ⊔ Submodule.span F {w}) : w ∈ U ⊔ Submodule.span F {v} := by
  obtain ⟨y, hy, c, rfl⟩ := mem_span_sup.1 h
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hv; exact hv hy
  refine mem_span_sup.2 ⟨-c⁻¹ • y, U.smul_mem _ hy, c⁻¹, ?_⟩
  rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_smul, neg_add_cancel_left]

/-- **Transvections move `v` to any `w` that is independent of `v` modulo `U`.** -/
lemma exists_transvection [FiniteDimensional F W] {U : Submodule F W} {v w : W} (hv : v ∉ U)
    (hw : w ∉ U ⊔ Submodule.span F {v}) :
    ∃ s ∈ transvections F W, s ∈ sfixer U ∧ s v = w := by
  have h1 : v ∉ U ⊔ Submodule.span F {w - v} := by
    intro h
    obtain ⟨y, hy, c, e⟩ := mem_span_sup.1 h
    by_cases hc : c = 0
    · rw [hc, zero_smul, add_zero] at e
      exact hv (e ▸ hy)
    · apply hw
      refine mem_span_sup.2 ⟨-c⁻¹ • y, U.smul_mem _ hy, c⁻¹ + 1, ?_⟩
      have h2 : c⁻¹ • v = c⁻¹ • y + (w - v) := by
        conv_lhs => rw [e]
        rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [add_smul, one_smul, h2, neg_smul]; abel
  obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem h1
  have hf : f ((f v)⁻¹ • (w - v)) = 0 := by
    have : f (w - v) = 0 := f2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rw [map_smul, this, smul_zero]
  refine ⟨transvect f _ hf, transvect_mem _ _ _, ⟨fun x hx => ?_,
    transvections_det (transvect_mem _ _ _)⟩, ?_⟩
  · rw [transvect_apply, show f x = 0 from f2 (Submodule.mem_sup_left hx), zero_smul, add_zero]
  · rw [transvect_apply, smul_smul, mul_inv_cancel₀ f1, one_smul, add_sub_cancel]

/-- **Generation.** The automorphisms of determinant 1 that fix `U` pointwise are products of
transvections that fix `U` pointwise. -/
theorem sfixer_gen [FiniteDimensional F W] (U : Submodule F W) :
    sfixer U ≤ Subgroup.closure (transvections F W ∩ sfixer U) := by
  induction U using WellFoundedGT.induction with
  | ind U ih =>
    intro g hg
    by_cases hU : U = ⊤
    · have : g = 1 := by
        ext x; exact hg.1 x (hU ▸ Submodule.mem_top)
      rw [this]; exact one_mem _
    obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
      by_contra h
      push Not at h
      exact hU (top_unique fun x _ => h x)
    have hwU' : w ∈ U ⊔ Submodule.span F {w} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    have hlt : U < U ⊔ Submodule.span F {w} :=
      lt_of_le_of_ne le_sup_left fun h => hw (h ▸ hwU')
    by_cases htop : U ⊔ Submodule.span F {w} = ⊤
    · -- `U` is a hyperplane
      obtain ⟨f, h1, h2, -⟩ := exists_form hw hw
      have hform : ∀ x, g x = x + f x • (f w)⁻¹ • (g w - w) := by
        intro x
        obtain ⟨y, hy, c, rfl⟩ := mem_span_sup.1 (htop ▸ Submodule.mem_top : x ∈ U ⊔ Submodule.span F {w})
        rw [map_add, map_smul, hg.1 y hy, map_add, map_smul, h1 y hy, zero_add, smul_eq_mul, smul_smul,
          mul_assoc, mul_inv_cancel₀ h2, mul_one, smul_sub]
        abel
      have hd := det_of_form (g := (g : W →ₗ[F] W)) hform
      rw [← LinearEquiv.coe_det, hg.2, Units.val_one] at hd
      exact Subgroup.subset_closure ⟨⟨f, _, by simpa using hd.symm, hform⟩, hg⟩
    · -- move `g w` back to `w`
      have hgw : g w ∉ U := by
        intro h
        have := hg.1 _ h
        exact hw (g.injective this ▸ h)
      obtain ⟨t, ht, htU, htw⟩ : ∃ t ∈ Subgroup.closure (transvections F W ∩ sfixer U),
          t ∈ sfixer U ∧ t (g w) = w := by
        by_cases h : w ∈ U ⊔ Submodule.span F {g w}
        · obtain ⟨z, hz⟩ : ∃ z, z ∉ U ⊔ Submodule.span F {w} := by
            by_contra h
            push Not at h
            exact htop (top_unique fun x _ => h x)
          have hz' : z ∉ U ⊔ Submodule.span F {g w} := by
            intro h'
            apply hz
            have h3 : U ⊔ Submodule.span F {g w} ≤ U ⊔ Submodule.span F {w} := by
              refine sup_le le_sup_left ?_
              rw [Submodule.span_singleton_le_iff_mem]
              exact mem_span_exchange hw h
            exact h3 h'
          obtain ⟨t₁, a1, a2, a3⟩ := exists_transvection hgw hz'
          obtain ⟨t₂, b1, b2, b3⟩ := exists_transvection hw hz
          refine ⟨t₂⁻¹ * t₁, mul_mem (inv_mem (Subgroup.subset_closure ⟨b1, b2⟩))
            (Subgroup.subset_closure ⟨a1, a2⟩), mul_mem (inv_mem b2) a2, ?_⟩
          show t₂⁻¹ (t₁ (g w)) = w
          rw [a3, ← b3]; exact t₂.symm_apply_apply w
        · obtain ⟨t, a1, a2, a3⟩ := exists_transvection hgw h
          exact ⟨t, Subgroup.subset_closure ⟨a1, a2⟩, a2, a3⟩
      have h1 := ih _ hlt (mem_sfixer_sup (mul_mem htU hg) htw)
      have h2 := Subgroup.closure_mono (Set.inter_subset_inter_right (transvections F W)
        (sfixer_mono hlt.le)) h1
      have : g = t⁻¹ * (t * g) := by rw [inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem ht) h2

/-- The transvections in `sfixer U`. -/
def transv (U : Submodule F W) : Set (sfixer U) := {g | (g : W ≃ₗ[F] W) ∈ transvections F W}

/-- The elements `g` of `sfixer U` such that `g x - x ∈ U` for all `x`. -/
def nil (U : Submodule F W) : Subgroup (sfixer U) where
  carrier := {g | ∀ x, (g : W ≃ₗ[F] W) x - x ∈ U}
  one_mem' := fun x => by
    show (1 : W ≃ₗ[F] W) x - x ∈ U
    rw [show (1 : W ≃ₗ[F] W) x = x from rfl, sub_self]; exact U.zero_mem
  mul_mem' := fun {a b} ha hb x => by
    show (a : W ≃ₗ[F] W) ((b : W ≃ₗ[F] W) x) - x ∈ U
    have := U.add_mem (ha ((b : W ≃ₗ[F] W) x)) (hb x)
    rwa [sub_add_sub_cancel] at this
  inv_mem' := fun {a} ha x => by
    show (a : W ≃ₗ[F] W)⁻¹ x - x ∈ U
    have h1 : (a : W ≃ₗ[F] W) ((a : W ≃ₗ[F] W)⁻¹ x) = x := (a : W ≃ₗ[F] W).apply_symm_apply x
    have := U.neg_mem (ha ((a : W ≃ₗ[F] W)⁻¹ x))
    rwa [h1, neg_sub] at this

instance (U : Submodule F W) : (nil U).Normal := ⟨fun n hn g x => by
  show (g : W ≃ₗ[F] W) ((n : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W)⁻¹ x)) - x ∈ U
  have h1 : (g : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W)⁻¹ x) = x := (g : W ≃ₗ[F] W).apply_symm_apply x
  have h2 := hn ((g : W ≃ₗ[F] W)⁻¹ x)
  have h3 := g.2.1 _ h2
  rw [map_sub, h1] at h3
  rw [h3]; exact h2⟩

lemma transv_one (U : Submodule F W) : (1 : sfixer U) ∈ transv U := one_mem_transvections

lemma transv_inv (U : Submodule F W) : ∀ s ∈ transv U, s⁻¹ ∈ transv U :=
  fun _ hs => transvections_inv _ hs

lemma transv_conj (U : Submodule F W) : ∀ g : sfixer U, ∀ s ∈ transv U, g * s * g⁻¹ ∈ transv U :=
  fun _ _ hs => transvections_conj _ _ hs

lemma transv_gen [FiniteDimensional F W] (U : Submodule F W) :
    Subgroup.closure (transv U) = ⊤ := closure_subtype (sfixer_gen U)

/-- **The induction.** If the elements of `nil U` act trivially on a set on which `sfixer U` acts
transitively, every edge made by a transvection is on a tour. -/
theorem transv_full [FiniteDimensional F W] (U : Submodule F W) :
    ∀ (A : Type v) [MulAction (sfixer U) A] [Finite A] [MulAction.IsPretransitive (sfixer U) A],
      (∀ n ∈ nil U, ∀ a : A, n • a = a) → AllEdges (transv U) A := by
  induction U using WellFoundedGT.induction with
  | ind U ih =>
    intro A _ _ _ hnil x r hr hrx
    obtain ⟨f, u, h0, hf⟩ := id hr
    have hu0 : u ≠ 0 := by
      rintro rfl
      apply hrx
      have : r = 1 := by
        apply Subtype.ext
        ext y
        rw [hf, smul_zero, add_zero]; rfl
      rw [this, one_smul]
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      have h1 := hf y
      rw [r.2.1 y hy, left_eq_add, smul_eq_zero] at h1
      exact h1.resolve_right hu0
    have huU : u ∉ U := fun h => hrx (hnil r (fun y => by
      rw [hf, add_sub_cancel_left]; exact U.smul_mem _ h) x)
    let U' := U ⊔ Submodule.span F {u}
    have hU' : U' = U ⊔ Submodule.span F {u} := rfl
    have huU' : u ∈ U' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    have hUU' : U ≤ U' := le_sup_left
    have hfU' : ∀ y ∈ U', f y = 0 := by
      intro y hy
      obtain ⟨z, hz, c, rfl⟩ := mem_span_sup.1 hy
      rw [map_add, map_smul, hfU z hz, h0, smul_zero, add_zero]
    have htop : ∃ w, w ∉ U' := by
      by_contra h
      push Not at h
      apply hrx
      have : r = 1 := by
        apply Subtype.ext
        ext y
        rw [hf, hfU' y (h y), zero_smul, add_zero]; rfl
      rw [this, one_smul]
    let ι : sfixer U' →* sfixer U := Subgroup.inclusion (sfixer_mono hUU')
    have hι : ∀ g : sfixer U', ((ι g : sfixer U) : W ≃ₗ[F] W) = g := fun g => rfl
    -- the subgroup `H` that fixes `u`
    have hH : ∀ g : sfixer U, g ∈ ι.range ↔ (g : W ≃ₗ[F] W) u = u := by
      intro g
      constructor
      · rintro ⟨h, rfl⟩; exact h.2.1 u huU'
      · intro h
        exact ⟨⟨g, mem_sfixer_sup g.2 h⟩, Subtype.ext rfl⟩
    have hHU' : ∀ g ∈ ι.range, ∀ y ∈ U', (g : W ≃ₗ[F] W) y = y := by
      rintro _ ⟨h, rfl⟩ y hy; exact h.2.1 y hy
    -- the subgroup `M` that maps `U'` to itself
    let M : Subgroup (sfixer U) :=
      { carrier := {g | (g : W ≃ₗ[F] W) u ∈ U'}
        one_mem' := huU'
        mul_mem' := by
          intro a b ha hb
          show (a : W ≃ₗ[F] W) ((b : W ≃ₗ[F] W) u) ∈ U'
          obtain ⟨y, hy, c, e⟩ := mem_span_sup.1 hb
          rw [e, map_add, map_smul, a.2.1 y hy]
          exact U'.add_mem (hUU' hy) (U'.smul_mem _ ha)
        inv_mem' := by
          intro a ha
          show (a : W ≃ₗ[F] W)⁻¹ u ∈ U'
          obtain ⟨y, hy, c, e⟩ := mem_span_sup.1 ha
          have h1 : ∀ z, (a : W ≃ₗ[F] W)⁻¹ ((a : W ≃ₗ[F] W) z) = z :=
            (a : W ≃ₗ[F] W).symm_apply_apply
          have h2 : (a : W ≃ₗ[F] W)⁻¹ y = y := by
            have := h1 y
            rwa [a.2.1 y hy] at this
          have h3 : u = y + c • (a : W ≃ₗ[F] W)⁻¹ u := by
            conv_lhs => rw [← h1 u, e, map_add, map_smul, h2]
          have hc : c ≠ 0 := by
            rintro rfl
            rw [zero_smul, add_zero] at h3
            exact huU (h3 ▸ hy)
          have h4 : (a : W ≃ₗ[F] W)⁻¹ u = c⁻¹ • (u - y) := by
            conv_rhs => rw [h3]
            rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
          rw [h4]
          exact U'.smul_mem _ (U'.sub_mem huU' (hUU' hy)) }
    have hMmem : ∀ g : sfixer U, g ∈ M ↔ (g : W ≃ₗ[F] W) u ∈ U' := fun g => Iff.rfl
    -- transvections move `u` to every vector outside `U'`
    have hmove : ∀ w, w ∉ U' → ∃ s ∈ transv U, (s : W ≃ₗ[F] W) u = w := by
      intro w hw
      obtain ⟨s, h1, h2, h3⟩ := exists_transvection huU hw
      exact ⟨⟨s, h2⟩, h1, h3⟩
    -- elements of `nil U` act trivially
    have hfull : EdgeFull (transv U) ι.range A := by
      refine edgeFull_range ι fun B _ _ _ i hinj hi => ?_
      refine tour_of_normal (transv_one U') (transv_inv U') (transv_conj U') (transv_gen U')
        (N := nil U') (fun n hn => ?_) (ih U' (lt_of_le_of_ne hUU' fun h => huU (h ▸ huU')))
      -- the part of `n` in the direction of `u`
      obtain ⟨g, g1, g2⟩ := Submodule.exists_le_ker_of_notMem huU
      have g2' : ∀ y ∈ U, g y = 0 := fun y hy => g2 hy
      let e : Module.Dual F W := (g u)⁻¹ • g.comp ((n : W ≃ₗ[F] W).toLinearMap - LinearMap.id)
      have he : ∀ y, e y = (g u)⁻¹ * g ((n : W ≃ₗ[F] W) y - y) := fun y => rfl
      have heU' : ∀ y ∈ U', e y = 0 := fun y hy => by
        rw [he, n.2.1 y hy, sub_self, map_zero, mul_zero]
      have hdec : ∀ y, (n : W ≃ₗ[F] W) y - y - e y • u ∈ U := by
        intro y
        obtain ⟨z, hz, c, h⟩ := mem_span_sup.1 (hn y)
        have h1 : e y = c := by
          rw [he, h, map_add, g2' z hz, zero_add, map_smul, smul_eq_mul, mul_comm c, ← mul_assoc,
            inv_mul_cancel₀ g1, one_mul]
        rw [h1, h, add_sub_cancel_right]; exact hz
      let t := transvect e u (heU' u huU')
      have ht : ∀ y, t y = y + e y • u := fun y => rfl
      have htm : t ∈ sfixer U' := ⟨fun y hy => by rw [ht, heU' y hy, zero_smul, add_zero],
        transvections_det (transvect_mem e u (heU' u huU'))⟩
      refine ⟨⟨t, htm⟩, transvect_mem e u (heU' u huU'), fun y => ?_, fun b => hinj ?_⟩
      · show t y - y ∈ U'
        rw [ht, add_sub_cancel_left]; exact U'.smul_mem _ huU'
      · -- `n` and `t` differ by an element of `nil U`
        rw [hi, hi]
        have hm : ι ((⟨t, htm⟩ : sfixer U')⁻¹ * n) ∈ nil U := by
          intro y
          show t⁻¹ ((n : W ≃ₗ[F] W) y) - y ∈ U
          have h1 : ∀ z, t⁻¹ (t z) = z := t.symm_apply_apply
          have h2 : (n : W ≃ₗ[F] W) y = t y + ((n : W ≃ₗ[F] W) y - y - e y • u) := by
            rw [ht]; abel
          have h3 : t⁻¹ ((n : W ≃ₗ[F] W) y - y - e y • u) = (n : W ≃ₗ[F] W) y - y - e y • u := by
            have := h1 ((n : W ≃ₗ[F] W) y - y - e y • u)
            rwa [htm.1 _ (hUU' (hdec y))] at this
          have h4 : t⁻¹ ((n : W ≃ₗ[F] W) y) = y + ((n : W ≃ₗ[F] W) y - y - e y • u) := by
            conv_lhs => rw [h2, map_add, h1, h3]
          rw [h4, add_sub_cancel_left]; exact hdec y
        have h5 := hnil _ hm (i b)
        rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at h5
        exact h5
    have hgenH : ι.range ≤ Subgroup.closure (transv U ∩ ι.range) := by
      rw [MonoidHom.range_eq_map, ← transv_gen U', MonoidHom.map_closure]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hs, Subgroup.subset_closure ⟨s, hs, rfl⟩⟩
    refine tour_of_parts (transv_one U) (transv_inv U) (transv_conj U) (H := ι.range) (M := M)
      ?_ ?_ ?_ ?_ hgenH hfull ?_ hr ?_ hrx
    · intro h hh
      rw [hMmem, (hH h).1 hh]; exact huU'
    · intro h
      obtain ⟨w, hw⟩ := htop
      obtain ⟨s, -, hs⟩ := hmove w hw
      have : s ∈ M := h ▸ Subgroup.mem_top s
      rw [hMmem, hs] at this
      exact hw this
    · intro m hm h hh
      rw [hH]
      have h1 : (m : W ≃ₗ[F] W)⁻¹ u ∈ U' := M.inv_mem hm
      show (m : W ≃ₗ[F] W) ((h : W ≃ₗ[F] W) ((m : W ≃ₗ[F] W)⁻¹ u)) = u
      rw [hHU' h hh _ h1]
      exact (m : W ≃ₗ[F] W).apply_symm_apply u
    · rintro s ⟨f', u', h0', hf'⟩ hsM
      by_cases h1 : f' u = 0
      · left
        rw [hH, hf', h1, zero_smul, add_zero]
      · right
        have h2 : u' ∈ U' := by
          have := U'.sub_mem ((hMmem s).1 hsM) huU'
          rw [hf', add_sub_cancel_left] at this
          have := U'.smul_mem (f' u)⁻¹ this
          rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
        obtain ⟨y, hy, c, e⟩ := mem_span_sup.1 h2
        have h3 : u' ∈ U := by
          by_cases hu' : u' = 0
          · rw [hu']; exact U.zero_mem
          have h4 : f' y = 0 := by
            have h5 := hf' y
            rw [s.2.1 y hy, left_eq_add, smul_eq_zero] at h5
            exact h5.resolve_right hu'
          have h6 : c * f' u = 0 := by
            have := h0'
            rwa [e, map_add, map_smul, h4, zero_add, smul_eq_mul] at this
          have h7 : c = 0 := (mul_eq_zero.1 h6).resolve_right h1
          rw [e, h7, zero_smul, add_zero]; exact hy
        exact hnil s fun y => by rw [hf', add_sub_cancel_left]; exact U.smul_mem _ h3
    · intro k hk
      have h1 : (k : W ≃ₗ[F] W)⁻¹ u ∉ U' := fun h => hk (by
        have := M.inv_mem (show k⁻¹ ∈ M from h)
        rwa [inv_inv] at this)
      obtain ⟨s, hs, hsu⟩ := hmove _ h1
      refine ⟨s⁻¹, transv_inv U s hs, s⁻¹ * k⁻¹, ?_, by rw [inv_mul_cancel_right]⟩
      rw [hH]
      show (s : W ≃ₗ[F] W)⁻¹ ((k : W ≃ₗ[F] W)⁻¹ u) = u
      rw [← hsu]; exact (s : W ≃ₗ[F] W).symm_apply_apply u
    · rw [hH, hf, h0, zero_smul, add_zero]

/-- From tours to Hamilton cycles, with a prescribed edge. -/
theorem AllEdges.cycle {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive G X] {S : Set G} (hfull : AllEdges S X) (h3 : 3 ≤ Fintype.card X)
    {Γ : SimpleGraph X} (hadj : ∀ s ∈ S, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) {r : G} (hr : r ∈ S)
    {x : X} (hrx : r • x ≠ x) : ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  refine EdgeFull.cycle (S := S) h3 (fun y t ht _ hty => ?_) hadj hr hrx
  have : MulAction.orbit (⊤ : Subgroup G) y = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y z
    exact ⟨⟨g, trivial⟩, rfl⟩
  rw [this]; exact hfull y t ht hty

section matrix
open Matrix

/-- The matrices `1 + u fᵀ` with `f ⬝ u = 0`, as elements of `SL(n, F)`. -/
def matrixTransvections (n F : Type*) [Fintype n] [DecidableEq n] [Field F] :
    Set (SpecialLinearGroup n F) :=
  {s | ∃ u f : n → F, f ⬝ᵥ u = 0 ∧ (s : Matrix n n F) = 1 + vecMulVec u f}

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `SL(n, F)` is the group of automorphisms of determinant 1. -/
lemma exists_equiv : ∃ e : SpecialLinearGroup n F ≃* sfixer (⊥ : Submodule F (n → F)),
    ∀ s, e s ∈ transv (⊥ : Submodule F (n → F)) ↔ s ∈ matrixTransvections n F := by
  have hdet : ∀ s : SpecialLinearGroup n F, LinearEquiv.det (SpecialLinearGroup.toLin' s) = 1 := by
    intro s
    apply Units.ext
    rw [LinearEquiv.coe_det, SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin', s.2]
    rfl
  let φ : SpecialLinearGroup n F →* sfixer (⊥ : Submodule F (n → F)) :=
    SpecialLinearGroup.toLin'.codRestrict _ fun s =>
      ⟨fun x hx => by rw [(Submodule.mem_bot F).1 hx, map_zero], hdet s⟩
  have hφ : ∀ s x, ((φ s : sfixer (⊥ : Submodule F (n → F))) : (n → F) ≃ₗ[F] (n → F)) x =
      (s : Matrix n n F) *ᵥ x := fun s x => rfl
  have hb : Function.Bijective φ := by
    constructor
    · intro a b h
      exact SpecialLinearGroup.toLin'_injective (congrArg Subtype.val h)
    · rintro ⟨g, hg, hd⟩
      have hd : LinearEquiv.det g = 1 := hd
      refine ⟨⟨LinearMap.toMatrix' (g : (n → F) →ₗ[F] (n → F)), ?_⟩, ?_⟩
      · rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det, hd]; rfl
      · apply Subtype.ext
        ext1 x
        exact LinearMap.toMatrix'_mulVec (g : (n → F) →ₗ[F] (n → F)) x
  refine ⟨MulEquiv.ofBijective φ hb, fun s => ?_⟩
  constructor
  · rintro ⟨f, u, h0, h⟩
    refine ⟨u, fun j => f (Pi.single j 1), ?_, ?_⟩
    · rw [← h0]
      conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ f u]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm]
      have : (Pi.single j 1 : n → F) = fun i => if j = i then 1 else 0 := by
        funext i; simp [Pi.single_apply, eq_comm]
      rw [← this]
    · ext i j
      have h1 : (s : Matrix n n F) *ᵥ Pi.single j 1 = Pi.single j 1 + f (Pi.single j 1) • u := h _
      have h2 := congrFun h1 i
      rw [mulVec_single_one] at h2
      rw [Matrix.add_apply, vecMulVec_apply, Matrix.one_apply, mul_comm]
      rw [show (s : Matrix n n F) i j = ((s : Matrix n n F).col j) i from rfl, h2]
      simp [Pi.single_apply]
  · rintro ⟨u, f, h0, h⟩
    refine ⟨{ toFun := fun x => f ⬝ᵥ x
              map_add' := dotProduct_add f
              map_smul' := fun c x => dotProduct_smul c f x }, u, h0, fun x => ?_⟩
    show (s : Matrix n n F) *ᵥ x = x + (f ⬝ᵥ x) • u
    rw [h, add_mulVec, one_mulVec, vecMulVec_mulVec]
    simp

/-- **Theorem 9.** `SL(n, F)` acts transitively on the vertices of a finite graph with at least three
vertices, and each transvection moves each vertex to a neighbour or fixes it. Every edge from `x` to
`r • x` with `r` a transvection is on a Hamilton cycle. -/
theorem special_linear_cycle_through_edge {X : Type*} [Fintype X] [DecidableEq X]
    [MulAction (SpecialLinearGroup n F) X] [MulAction.IsPretransitive (SpecialLinearGroup n F) X]
    (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ matrixTransvections n F, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x))
    {r : SpecialLinearGroup n F} (hr : r ∈ matrixTransvections n F) {x : X} (hrx : r • x ≠ x) :
    ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  obtain ⟨e, he⟩ := exists_equiv (n := n) (F := F)
  let _ : MulAction (sfixer (⊥ : Submodule F (n → F))) X :=
    MulAction.compHom X (e.symm : sfixer (⊥ : Submodule F (n → F)) →* SpecialLinearGroup n F)
  have hact : ∀ g (y : X), e g • y = g • y := fun g y => by
    show e.symm (e g) • y = g • y
    rw [e.symm_apply_apply]
  have : MulAction.IsPretransitive (sfixer (⊥ : Submodule F (n → F))) X := ⟨fun y z => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (SpecialLinearGroup n F) y z
    exact ⟨e g, by rw [hact, hg]⟩⟩
  have h := transv_full (⊥ : Submodule F (n → F)) X fun m hm a => by
    have : m = 1 := by
      apply Subtype.ext
      ext1 y
      exact sub_eq_zero.1 ((Submodule.mem_bot F).1 (hm y))
    rw [this, one_smul]
  have := h.cycle h3 (Γ := Γ) (fun s hs y => by
    obtain ⟨g, rfl⟩ := e.surjective s
    rw [hact]; exact hadj g ((he g).1 hs) y) ((he r).2 hr) (x := x) (by rw [hact]; exact hrx)
  rwa [hact] at this

/-- **Special linear groups.** The graph is Hamiltonian. -/
theorem isHamiltonian_of_special_linear {X : Type*} [Fintype X] [DecidableEq X]
    [MulAction (SpecialLinearGroup n F) X] [MulAction.IsPretransitive (SpecialLinearGroup n F) X]
    (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ matrixTransvections n F, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) :
    Γ.IsHamiltonian := by
  obtain ⟨e, he⟩ := exists_equiv (n := n) (F := F)
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card X)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (SpecialLinearGroup n F) x y
  have hgen : Subgroup.closure (matrixTransvections n F) = ⊤ := by
    have h1 := transv_gen (⊥ : Submodule F (n → F))
    have h2 : matrixTransvections n F = e.symm.toMonoidHom '' transv (⊥ : Submodule F (n → F)) := by
      ext s
      constructor
      · intro hs; exact ⟨e s, (he s).2 hs, e.symm_apply_apply s⟩
      · rintro ⟨t, ht, rfl⟩
        exact (he _).1 (by
          show e (e.symm t) ∈ _
          rw [e.apply_symm_apply]; exact ht)
    rw [h2, ← MonoidHom.map_closure, h1, Subgroup.map_top_of_surjective _ e.symm.surjective]
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ matrixTransvections n F, r • x ≠ x := by
    by_contra hc
    push Not at hc
    have hle : Subgroup.closure (matrixTransvections n F) ≤ MulAction.stabilizer _ x :=
      (Subgroup.closure_le _).2 hc
    exact hxy (hle (hgen ▸ Subgroup.mem_top g)).symm
  obtain ⟨p, hp, -⟩ := special_linear_cycle_through_edge h3 hadj hr hrx
  exact fun _ => ⟨x, p, hp⟩

end matrix

end Shifts

#print axioms Shifts.special_linear_cycle_through_edge
#print axioms Shifts.isHamiltonian_of_special_linear
