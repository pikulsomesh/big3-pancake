import Shifts.Ladder
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# General linear groups acting on any set

`W` is a finite-dimensional vector space, for example over a finite field. A *reflection* is a linear
automorphism of the form `x ↦ x + f x • u` with `f` a linear form, that is, one that fixes every
vector of some hyperplane. Transvections are included. Let the group of all linear automorphisms act
transitively on the vertices of a finite graph so that each reflection moves each vertex to a
neighbour or leaves it where it is. Then the graph has a Hamilton cycle, through any given edge from
`x` to `r • x` with `r` a reflection.
-/

open Equiv

namespace Shifts

section complete
variable {G V : Type*} [Group G] [MulAction G V] {S : Set G} {K : Subgroup G}

/-- If every element of `K` is in `S`, any two points of an orbit of `K` can follow each other. -/
theorem EdgeFull.of_subset [Finite V] (h1 : (1 : G) ∈ S) (hK : ∀ k ∈ K, k ∈ S) :
    EdgeFull S K V := by
  classical
  intro x r hr hrK hrx
  obtain ⟨σ, hσ, hσx⟩ := tour_zpowers hr x
  have hz : Subgroup.zpowers r ≤ K := by rw [Subgroup.zpowers_le]; exact hrK
  have hsub : MulAction.orbit (Subgroup.zpowers r) x ⊆ MulAction.orbit K x := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩; exact ⟨⟨g, hz hg⟩, rfl⟩
  have hto : ∀ y ∈ MulAction.orbit K x, ∀ z ∈ MulAction.orbit K x, ∃ s ∈ S, s ∈ K ∧ z = s • y := by
    intro y hy z hz
    rw [← MulAction.orbit_eq_iff.2 hy] at hz
    obtain ⟨k, hk, rfl⟩ := exists_of_mem_orbit hz
    exact ⟨k, hK k hk, hk, rfl⟩
  have hxU : x ∈ MulAction.orbit (Subgroup.zpowers r) x := MulAction.mem_orbit_self x
  have hwU : r • x ∈ MulAction.orbit (Subgroup.zpowers r) x :=
    ⟨⟨r, Subgroup.mem_zpowers r⟩, rfl⟩
  let F : Finset V :=
    (Set.toFinite (MulAction.orbit K x \ MulAction.orbit (Subgroup.zpowers r) x)).toFinset
  have hF : ∀ a, a ∈ F ↔ a ∈ MulAction.orbit K x ∧ a ∉ MulAction.orbit (Subgroup.zpowers r) x :=
    fun a => by simp only [F, Set.Finite.mem_toFinset, Set.mem_sdiff]
  obtain ⟨σ', t1, t2⟩ := insert_clique h1 (x := x) (w := r • x) F (hσ.mono hz) hwU hxU hrx
    (fun a ha => by
      obtain ⟨h2, h3⟩ := (hF a).1 ha
      exact ⟨h3, hto _ (hsub hwU) _ h2, hto _ h2 _ (hsub (hσ.mem hwU))⟩)
    (fun a ha b hb _ => hto _ ((hF b).1 hb).1 _ ((hF a).1 ha).1)
  refine ⟨σ', ?_, t2.trans hσx⟩
  have : MulAction.orbit (Subgroup.zpowers r) x ∪ (F : Set V) = MulAction.orbit K x := by
    ext y
    constructor
    · rintro (h | h)
      · exact hsub h
      · exact ((hF y).1 h).1
    · intro h
      by_cases h' : y ∈ MulAction.orbit (Subgroup.zpowers r) x
      · exact Or.inl h'
      · exact Or.inr ((hF y).2 ⟨h, h'⟩)
  rw [← this]; exact t1

end complete

section linear
variable {F W : Type*} [DivisionRing F] [AddCommGroup W] [Module F W]

variable (F W) in
/-- The linear automorphisms `x ↦ x + f x • u`. They fix all vectors with `f x = 0`. -/
def reflections : Set (W ≃ₗ[F] W) :=
  {g | ∃ (f : Module.Dual F W) (u : W), ∀ x, g x = x + f x • u}

lemma one_mem_reflections : (1 : W ≃ₗ[F] W) ∈ reflections F W := ⟨0, 0, fun x => by simp⟩

lemma reflections_inv : ∀ s ∈ reflections F W, s⁻¹ ∈ reflections F W := by
  rintro s ⟨f, u, h⟩
  refine ⟨f, -s⁻¹ u, fun x => ?_⟩
  apply s.injective
  have h1 : ∀ y, s (s⁻¹ y) = y := fun y => s.apply_symm_apply y
  rw [h1, map_add, map_smul, map_neg, h1, h x]
  simp

lemma reflections_conj : ∀ g : W ≃ₗ[F] W, ∀ s ∈ reflections F W, g * s * g⁻¹ ∈ reflections F W := by
  rintro g s ⟨f, u, h⟩
  refine ⟨f.comp (g⁻¹ : W ≃ₗ[F] W).toLinearMap, g u, fun x => ?_⟩
  have h1 : g (g⁻¹ x) = x := g.apply_symm_apply x
  show g (s (g⁻¹ x)) = x + f (g⁻¹ x) • g u
  rw [h, map_add, map_smul, h1]

/-- The automorphism `x ↦ x + f x • u`, which exists when `1 + f u ≠ 0`. -/
def reflect (f : Module.Dual F W) (u : W) (h : 1 + f u ≠ 0) : W ≃ₗ[F] W where
  toFun x := x + f x • u
  invFun x := x - f x • (1 + f u)⁻¹ • u
  map_add' x y := by rw [map_add, add_smul]; abel
  map_smul' c x := by
    rw [map_smul, smul_add, smul_smul]; rfl
  left_inv x := by
    have : f (x + f x • u) = f x * (1 + f u) := by
      rw [map_add, map_smul, smul_eq_mul, mul_add, mul_one]
    show x + f x • u - f (x + f x • u) • (1 + f u)⁻¹ • u = x
    rw [this, smul_smul, mul_assoc, mul_inv_cancel₀ h, mul_one, add_sub_cancel_right]
  right_inv x := by
    have h2 : f u * (1 + f u)⁻¹ = 1 - (1 + f u)⁻¹ := by
      rw [eq_sub_iff_add_eq, ← add_one_mul, add_comm (f u) 1, mul_inv_cancel₀ h]
    have h3 : (1 + f u)⁻¹ * f u = 1 - (1 + f u)⁻¹ := by
      rw [eq_sub_iff_add_eq, ← mul_add_one, add_comm (f u) 1, inv_mul_cancel₀ h]
    have : f (x - f x • (1 + f u)⁻¹ • u) = f x * (1 + f u)⁻¹ := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h3, mul_sub, mul_one,
        sub_sub_cancel]
    show x - f x • (1 + f u)⁻¹ • u + f (x - f x • (1 + f u)⁻¹ • u) • u = x
    rw [this, smul_smul, sub_add_cancel]

lemma reflect_mem (f : Module.Dual F W) (u : W) (h : 1 + f u ≠ 0) :
    reflect f u h ∈ reflections F W := ⟨f, u, fun _ => rfl⟩

/-- The automorphisms that fix every vector of `U`. -/
def fixer (U : Submodule F W) : Subgroup (W ≃ₗ[F] W) where
  carrier := {g | ∀ x ∈ U, g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x hx => by
    show f (g x) = x
    rw [hg x hx, hf x hx]
  inv_mem' := fun {g} hg x hx => by
    apply g.injective
    rw [hg x hx]; exact g.apply_symm_apply x

lemma mem_fixer {U : Submodule F W} {g : W ≃ₗ[F] W} : g ∈ fixer U ↔ ∀ x ∈ U, g x = x := Iff.rfl

lemma mem_fixer_sup {U : Submodule F W} {w : W} {g : W ≃ₗ[F] W} (h : g ∈ fixer U) (hw : g w = w) :
    g ∈ fixer (U ⊔ Submodule.span F {w}) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, map_smul, h y hy, hw]

lemma fixer_mono {U U' : Submodule F W} (h : U ≤ U') : fixer U' ≤ fixer U :=
  fun _ hg x hx => hg x (h hx)

/-- A linear form that vanishes on `U` and at neither of two vectors outside `U`. -/
lemma exists_form {U : Submodule F W} {v w : W} (hv : v ∉ U) (hw : w ∉ U) :
    ∃ f : Module.Dual F W, (∀ x ∈ U, f x = 0) ∧ f v ≠ 0 ∧ f w ≠ 0 := by
  obtain ⟨f, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨g, g1, g2⟩ := Submodule.exists_le_ker_of_notMem hw
  have hf : ∀ x ∈ U, f x = 0 := fun x hx => h2 hx
  have hg : ∀ x ∈ U, g x = 0 := fun x hx => g2 hx
  by_cases h3 : f w = 0
  · by_cases h4 : g v = 0
    · refine ⟨f + g, fun x hx => ?_, ?_, ?_⟩
      · rw [LinearMap.add_apply, hf x hx, hg x hx, add_zero]
      · rw [LinearMap.add_apply, h4, add_zero]; exact h1
      · rw [LinearMap.add_apply, h3, zero_add]; exact g1
    · exact ⟨g, hg, h4, g1⟩
  · exact ⟨f, hf, h1, h3⟩

/-- **Reflections move any vector outside `U` to any other.** -/
lemma exists_reflection {U : Submodule F W} {v w : W} (hv : v ∉ U) (hw : w ∉ U) :
    ∃ s ∈ reflections F W, s ∈ fixer U ∧ s v = w := by
  obtain ⟨f, h1, h2, h3⟩ := exists_form hv hw
  have hu : 1 + f ((f v)⁻¹ • (w - v)) ≠ 0 := by
    rw [map_smul, map_sub, smul_eq_mul, mul_sub, inv_mul_cancel₀ h2, add_sub_cancel]
    exact mul_ne_zero (inv_ne_zero h2) h3
  refine ⟨reflect f _ hu, reflect_mem _ _ _, fun x hx => ?_, ?_⟩
  · show x + f x • _ = x
    rw [h1 x hx, zero_smul, add_zero]
  · show v + f v • (f v)⁻¹ • (w - v) = w
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul, add_sub_cancel]

variable {X : Type*} [MulAction (W ≃ₗ[F] W) X]

/-- **The ladder.** For every proper subspace `U`, the group that fixes `U` pointwise is generated by
the reflections in it, and every edge of every orbit is on a tour. -/
theorem fixer_full [FiniteDimensional F W] [Finite X] (U : Submodule F W) (hU : U ≠ ⊤) :
    fixer U ≤ Subgroup.closure (reflections F W ∩ fixer U) ∧
      EdgeFull (reflections F W) (fixer U) X := by
  induction U using WellFoundedGT.induction with
  | ind U ih =>
    obtain ⟨w, hw⟩ : ∃ w, w ∉ U := by
      by_contra h
      push Not at h
      exact hU (top_unique fun x _ => h x)
    have hU' : U ≤ U ⊔ Submodule.span F {w} := le_sup_left
    have hwU' : w ∈ U ⊔ Submodule.span F {w} :=
      le_sup_right (a := U) (Submodule.mem_span_singleton_self w)
    by_cases htop : U ⊔ Submodule.span F {w} = ⊤
    · -- `U` is a hyperplane: every element of the group is a reflection
      have hall : ∀ g ∈ fixer U, g ∈ reflections F W := by
        intro g hg
        obtain ⟨f, h1, h2, -⟩ := exists_form hw hw
        refine ⟨f, (f w)⁻¹ • (g w - w), fun x => ?_⟩
        have hx : x ∈ U ⊔ Submodule.span F {w} := htop ▸ Submodule.mem_top
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [map_add, map_smul, hg y hy, map_add, map_smul, h1 y hy, zero_add, smul_eq_mul, smul_smul,
          mul_assoc, mul_inv_cancel₀ h2, mul_one, smul_sub]
        abel
      exact ⟨fun g hg => Subgroup.subset_closure ⟨hall g hg, hg⟩,
        .of_subset one_mem_reflections hall⟩
    · obtain ⟨g1, g2⟩ := ih _ (lt_of_le_of_ne hU' fun h => hw (h ▸ hwU')) htop
      have hcos : ∀ k ∈ fixer U, k ∉ fixer (U ⊔ Submodule.span F {w}) →
          ∃ s ∈ reflections F W, s ∈ fixer U ∧ ∃ h ∈ fixer (U ⊔ Submodule.span F {w}), s = h * k := by
        intro k hk _
        have h1 : k (k⁻¹ w) = w := k.apply_symm_apply w
        have h2 : k⁻¹ w ∉ U := fun h => hw (by rw [← h1, hk _ h]; exact h)
        obtain ⟨s, hs, hsU, hsw⟩ := exists_reflection h2 hw
        exact ⟨s, hs, hsU, s * k⁻¹, mem_fixer_sup (mul_mem hsU (inv_mem hk)) hsw,
          by rw [inv_mul_cancel_right]⟩
      refine ⟨gen_step (fixer_mono hU') g1 hcos,
        g2.step one_mem_reflections reflections_inv reflections_conj (fixer_mono hU') g1 hcos ?_⟩
      rintro s ⟨f, u, hs⟩ hsU
      obtain ⟨v, hv, hfv⟩ : ∃ v, v ∉ U ∧ f v = 0 := by
        by_contra hc
        push Not at hc
        apply htop
        refine top_unique fun x _ => ?_
        have h1 : x - (f x * (f w)⁻¹) • w ∈ U := by
          by_contra h
          apply hc _ h
          rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (hc w hw), mul_one, sub_self]
        have h2 := Submodule.add_mem _ (hU' h1) (Submodule.smul_mem _ (f x * (f w)⁻¹) hwU')
        rwa [sub_add_cancel] at h2
      obtain ⟨k, -, hkU, hkv⟩ := exists_reflection hv hw
      refine ⟨k, hkU, mem_fixer_sup (mul_mem (mul_mem hkU hsU) (inv_mem hkU)) ?_⟩
      have h1 : k⁻¹ w = v := by rw [← hkv]; exact k.symm_apply_apply v
      show k (s (k⁻¹ w)) = w
      rw [h1, hs v, hfv, zero_smul, add_zero, hkv]

lemma fixer_bot : fixer (⊥ : Submodule F W) = ⊤ :=
  top_unique fun g _ x hx => by rw [(Submodule.mem_bot F).1 hx, map_zero]

/-- **General linear groups.** The group of all linear automorphisms of `W` acts transitively on the
vertices of a finite graph with at least three vertices, and each reflection moves each vertex to a
neighbour or fixes it. Every edge from `x` to `r • x` with `r` a reflection is on a Hamilton cycle. -/
theorem linear_cycle_through_edge [FiniteDimensional F W] [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive (W ≃ₗ[F] W) X] (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ reflections F W, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x))
    {r : W ≃ₗ[F] W} (hr : r ∈ reflections F W) {x : X} (hrx : r • x ≠ x) :
    ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  have hW : (⊥ : Submodule F W) ≠ ⊤ := by
    intro h
    apply hrx
    have : r = 1 := by
      ext y
      have : y ∈ (⊥ : Submodule F W) := h ▸ Submodule.mem_top
      rw [(Submodule.mem_bot F).1 this, map_zero, map_zero]
    rw [this, one_smul]
  have h := (fixer_full (X := X) (⊥ : Submodule F W) hW).2
  rw [fixer_bot] at h
  exact h.cycle h3 hadj hr hrx

theorem isHamiltonian_of_linear [FiniteDimensional F W] [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive (W ≃ₗ[F] W) X] (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ reflections F W, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) : Γ.IsHamiltonian := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card X)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (W ≃ₗ[F] W) x y
  have hW : (⊥ : Submodule F W) ≠ ⊤ := by
    intro h
    apply hxy
    have : g = 1 := by
      ext y
      have : y ∈ (⊥ : Submodule F W) := h ▸ Submodule.mem_top
      rw [(Submodule.mem_bot F).1 this, map_zero, map_zero]
    rw [this, one_smul]
  obtain ⟨r, hr, -, hrx⟩ := exists_move (fixer_full (X := X) (⊥ : Submodule F W) hW).1 (y := x)
    ⟨g, by rw [fixer_bot]; trivial, hxy.symm⟩
  obtain ⟨p, hp, -⟩ := linear_cycle_through_edge h3 hadj hr hrx
  exact fun _ => ⟨x, p, hp⟩

end linear

end Shifts

#print axioms Shifts.linear_cycle_through_edge
#print axioms Shifts.isHamiltonian_of_linear
