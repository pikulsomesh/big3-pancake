import Shifts.Monomial
import Shifts.Linear

/-!
# The reflection groups `G(m, p, n)`

`F` is a field, and `C ≤ μ` are groups of nonzero elements of `F`. `monoLin μ C` is the group of all
linear automorphisms of `F ^ n` that take each basis vector `e i` to `a i • e (π i)` with a permutation
`π`, elements `a i` of `μ`, and `∏ a i ∈ C`. If `F` is the field of complex numbers, `μ` the group of
`m`-th roots of unity and `C` the group of `m / p`-th roots of unity, this is the reflection group
`G(m, p, n)`. Here the result of `Shifts.Monomial` is stated for these groups, with all reflections
they contain, that is, all elements that fix every vector of some hyperplane.
-/

open Equiv

namespace Shifts

universe v

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- The linear automorphisms that take `e i` to `a i • e (π i)` with `a i ∈ μ` and `∏ a i ∈ C`. -/
def monoLin (ι : Type*) [Fintype ι] [DecidableEq ι] (μ C : Subgroup Fˣ) :
    Subgroup ((ι → F) ≃ₗ[F] (ι → F)) where
  carrier := {g | ∃ (π : Perm ι) (a : ι → Fˣ), (∀ i, a i ∈ μ) ∧ ∏ i, a i ∈ C ∧
    ∀ i, g (Pi.single i 1) = (a i : F) • Pi.single (π i) 1}
  one_mem' := ⟨1, 1, fun _ => μ.one_mem, by
    rw [show ∏ i, (1 : ι → Fˣ) i = 1 from Finset.prod_const_one]; exact C.one_mem, fun i => by
    rw [Pi.one_apply, Units.val_one, one_smul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨π, a, h1, h2, h3⟩ ⟨ρ, b, k1, k2, k3⟩
    refine ⟨π * ρ, fun i => b i * a (ρ i), fun i => μ.mul_mem (k1 i) (h1 _), ?_, fun i => ?_⟩
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp ρ a]; exact C.mul_mem k2 h2
    · show g (h (Pi.single i 1)) = _
      rw [k3, map_smul, h3, smul_smul, Units.val_mul]; rfl
  inv_mem' := by
    rintro g ⟨π, a, h1, h2, h3⟩
    refine ⟨π⁻¹, fun i => (a (π⁻¹ i))⁻¹, fun i => μ.inv_mem (h1 _), ?_, fun i => ?_⟩
    · rw [Finset.prod_inv_distrib, Equiv.prod_comp π⁻¹ a]; exact C.inv_mem h2
    · apply g.injective
      have h4 : π (π⁻¹ i) = i := π.apply_symm_apply i
      rw [map_smul, h3, h4, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      exact g.apply_symm_apply _

/-- The linear automorphism of a monomial map. -/
def Mono.toLin {μ : Subgroup Fˣ} (g : Mono μ ι) : (ι → F) ≃ₗ[F] (ι → F) where
  toFun x := fun j => ((g.coef (g.perm.symm j) : Fˣ) : F) * x (g.perm.symm j)
  invFun x := fun i => (((g.coef i : Fˣ)⁻¹ : Fˣ) : F) * x (g.perm i)
  map_add' x y := funext fun j => mul_add _ _ _
  map_smul' c x := funext fun j => mul_left_comm _ _ _
  left_inv x := funext fun i => by
    show (((g.coef i : Fˣ)⁻¹ : Fˣ) : F) * (((g.coef (g.perm.symm (g.perm i)) : Fˣ) : F) *
      x (g.perm.symm (g.perm i))) = x i
    rw [symm_apply_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := funext fun j => by
    show ((g.coef (g.perm.symm j) : Fˣ) : F) * ((((g.coef (g.perm.symm j) : Fˣ)⁻¹ : Fˣ) : F) *
      x (g.perm (g.perm.symm j))) = x j
    rw [apply_symm_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma toLin_apply {μ : Subgroup Fˣ} (g : Mono μ ι) (x : ι → F) (i : ι) :
    g.toLin x (g.perm i) = ((g.coef i : Fˣ) : F) * x i := by
  show ((g.coef (g.perm.symm (g.perm i)) : Fˣ) : F) * x (g.perm.symm (g.perm i)) = _
  rw [symm_apply_apply]

omit [Fintype ι] in
lemma toLin_single {μ : Subgroup Fˣ} (g : Mono μ ι) (i : ι) :
    g.toLin (Pi.single i 1) = ((g.coef i : Fˣ) : F) • Pi.single (g.perm i) 1 := by
  ext j
  obtain ⟨k, rfl⟩ := g.perm.surjective j
  rw [toLin_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : k = i
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (g.perm.injective.ne h), mul_zero, mul_zero]

/-- The linear maps given by monomial maps. -/
def toLinHom (μ C : Subgroup Fˣ) : monoGroup (ι := ι) (C.subgroupOf μ) →* monoLin ι μ C where
  toFun g := ⟨(g : Mono μ ι).toLin, (g : Mono μ ι).perm, fun i => (g : Mono μ ι).coef i,
    fun i => ((g : Mono μ ι).coef i).2, by
      have h : ((Mono.det (g : Mono μ ι) : μ) : Fˣ) ∈ C := g.2
      rwa [Mono.det_apply, Subgroup.val_finsetProd] at h, fun i => toLin_single _ i⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x => funext fun j => one_mul _)
  map_mul' g h := Subtype.ext (LinearEquiv.ext fun x => funext fun j => by
    obtain ⟨i, rfl⟩ := ((g : Mono μ ι) * (h : Mono μ ι)).perm.surjective j
    show ((g : Mono μ ι) * (h : Mono μ ι)).toLin x _ = (g : Mono μ ι).toLin ((h : Mono μ ι).toLin x)
      ((g : Mono μ ι).perm ((h : Mono μ ι).perm i))
    rw [toLin_apply, toLin_apply, toLin_apply, Mono.mul_coef, Subgroup.coe_mul, Units.val_mul]
    ring)

lemma toLinHom_surjective (μ C : Subgroup Fˣ) :
    Function.Surjective (toLinHom (ι := ι) μ C) := by
  rintro ⟨g, π, a, h1, h2, h3⟩
  refine ⟨⟨⟨fun i => ⟨a i, h1 i⟩, π⟩, ?_⟩, Subtype.ext ?_⟩
  · show ((Mono.det (⟨fun i => ⟨a i, h1 i⟩, π⟩ : Mono μ ι) : μ) : Fˣ) ∈ C
    rw [Mono.det_apply, Subgroup.val_finsetProd]
    exact h2
  · apply LinearEquiv.toLinearMap_injective
    refine (Pi.basisFun F ι).ext fun i => ?_
    rw [Pi.basisFun_apply]
    exact (toLin_single _ i).trans (h3 i).symm

omit [Fintype ι] in
/-- The reflections of `Shifts.Monomial` fix a hyperplane. -/
lemma toLin_reflection {μ : Subgroup Fˣ} {C : Subgroup μ} {s : Mono μ ι} (hs : s ∈ monoRefl C) :
    s.toLin ∈ reflections F (ι → F) := by
  rcases hs with ⟨h1, i, -, h3⟩ | ⟨i, j, hij, h1, h2, h3⟩
  · refine ⟨LinearMap.proj i, (((s.coef i : Fˣ) : F) - 1) • Pi.single i 1, fun x => funext fun k => ?_⟩
    have h := toLin_apply s x k
    rw [h1, Perm.one_apply] at h
    rw [h, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, LinearMap.proj_apply, smul_eq_mul, smul_eq_mul]
    by_cases hk : k = i
    · rw [hk, Pi.single_eq_same]; ring
    · rw [h3 k hk, Pi.single_eq_of_ne hk, mul_zero, mul_zero, add_zero]
      exact one_mul _
  · have h4 : ((s.coef i : Fˣ) : F) * ((s.coef j : Fˣ) : F) = 1 := by
      have := congrArg (fun c : μ => ((c : Fˣ) : F)) h2
      simpa only [Subgroup.coe_mul, Units.val_mul, Subgroup.coe_one, Units.val_one] using this
    refine ⟨LinearMap.proj i - ((s.coef j : Fˣ) : F) • LinearMap.proj j,
      ((s.coef i : Fˣ) : F) • Pi.single j 1 - Pi.single i 1, fun x => funext fun k => ?_⟩
    obtain ⟨m, rfl⟩ := s.perm.surjective k
    rw [toLin_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.proj_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, h1]
    by_cases hi : m = i
    · rw [hi, swap_apply_left, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
      linear_combination (x j) * h4
    by_cases hj : m = j
    · rw [hj, swap_apply_right, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      ring
    · rw [swap_apply_of_ne_of_ne hi hj, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, h3 m hi hj]
      show 1 * x m = _
      ring

/-- A monomial map that fixes a hyperplane is one of the reflections of `Shifts.Monomial`. -/
lemma mem_monoRefl [Nonempty ι] {μ : Subgroup Fˣ} {C : Subgroup μ} {s : Mono μ ι}
    (hs : s.toLin ∈ reflections F (ι → F)) (hC : Mono.det s ∈ C) : s ∈ monoRefl C := by
  obtain ⟨f, u, hf⟩ := hs
  -- the equation at a basis vector
  have key : ∀ i j, ((s.coef i : Fˣ) : F) * (Pi.single (s.perm i) 1 : ι → F) j =
      (Pi.single i 1 : ι → F) j + f (Pi.single i 1) * u j := by
    intro i j
    have h := congrFun (hf (Pi.single i 1)) j
    rwa [toLin_single, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have hone : ∀ c : μ, ((c : Fˣ) : F) = 1 → c = 1 := fun c h => Subtype.ext (Units.ext h)
  by_cases hp : s.perm = 1
  · left
    refine ⟨hp, ?_⟩
    by_cases hall : ∀ i, s.coef i = 1
    · exact ⟨Classical.arbitrary ι, by rw [hall]; exact C.one_mem, fun k _ => hall k⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hoth : ∀ k, k ≠ i → s.coef k = 1 := by
      intro k hk
      have h1 := key i i
      have h2 := key i k
      have h3 := key k k
      rw [hp, Perm.one_apply, Pi.single_eq_same, mul_one] at h1 h3
      rw [hp, Perm.one_apply, Pi.single_eq_of_ne hk, mul_zero, zero_add] at h2
      rcases mul_eq_zero.1 h2.symm with h4 | h4
      · rw [h4, zero_mul, add_zero] at h1
        exact absurd (hone _ h1) hi
      · rw [h4, mul_zero, add_zero] at h3
        exact hone _ h3
    exact ⟨i, by rw [← Mono.det_single hoth]; exact hC, hoth⟩
  · right
    obtain ⟨i, hi⟩ : ∃ i, s.perm i ≠ i := by
      by_contra hc
      push Not at hc
      exact hp (Perm.ext hc)
    have h1 := key i i
    rw [Pi.single_eq_of_ne hi.symm, Pi.single_eq_same, mul_zero] at h1
    have hui : u i ≠ 0 := fun h => by rw [h, mul_zero, add_zero] at h1; exact zero_ne_one h1
    have hfi : f (Pi.single i 1) ≠ 0 := fun h => by
      rw [h, zero_mul, add_zero] at h1; exact zero_ne_one h1
    -- the other basis vectors are fixed
    have hoth : ∀ k, k ≠ i → k ≠ s.perm i → s.perm k = k ∧ s.coef k = 1 := by
      intro k hk hk'
      have h2 := key i k
      rw [Pi.single_eq_of_ne hk', Pi.single_eq_of_ne hk, mul_zero, zero_add] at h2
      have huk : u k = 0 := (mul_eq_zero.1 h2.symm).resolve_left hfi
      have h3 := key k k
      rw [Pi.single_eq_same, huk, mul_zero, add_zero] at h3
      have h4 : s.perm k = k := by
        by_contra h
        rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero] at h3
        exact zero_ne_one h3
      rw [h4, Pi.single_eq_same, mul_one] at h3
      exact ⟨h4, hone _ h3⟩
    have hj : s.perm (s.perm i) = i := by
      by_contra h
      by_cases h' : s.perm (s.perm i) = s.perm i
      · exact hi (s.perm.injective h')
      · exact h' (s.perm.injective (hoth _ h h').1)
    refine ⟨i, s.perm i, hi.symm, Perm.ext fun k => ?_, hone _ ?_, fun k hk hk' => (hoth k hk hk').2⟩
    · by_cases hk : k = i
      · rw [hk, swap_apply_left]
      by_cases hk' : k = s.perm i
      · rw [hk', hj, swap_apply_right]
      · rw [(hoth k hk hk').1, swap_apply_of_ne_of_ne hk hk']
    · have h2 := key i (s.perm i)
      have h3 := key (s.perm i) i
      have h4 := key (s.perm i) (s.perm i)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hi, mul_one, zero_add] at h2
      rw [hj, Pi.single_eq_same, Pi.single_eq_of_ne hi.symm, mul_one, zero_add] at h3
      rw [hj, Pi.single_eq_of_ne hi, Pi.single_eq_same, mul_zero] at h4
      rw [Subgroup.coe_mul, Units.val_mul, h2, h3]
      linear_combination (-(f (Pi.single i 1)) * u i) * h4 + h1

/-- **The reflection groups `G(m, p, n)`.** `monoLin ι μ C` acts transitively on the vertices of a finite
graph with at least three vertices, and each reflection in it moves each vertex to a neighbour or fixes
it. Every edge from `x` to `r • x` with `r` a reflection is on a Hamilton cycle. -/
theorem monoLin_cycle_through_edge [Nonempty ι] (μ C : Subgroup Fˣ) {X : Type v} [Fintype X]
    [DecidableEq X] [MulAction (monoLin ι μ C) X] [MulAction.IsPretransitive (monoLin ι μ C) X]
    (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s : monoLin ι μ C, (s : (ι → F) ≃ₗ[F] (ι → F)) ∈ reflections F (ι → F) →
      ∀ x : X, s • x = x ∨ Γ.Adj x (s • x))
    {r : monoLin ι μ C} (hr : (r : (ι → F) ≃ₗ[F] (ι → F)) ∈ reflections F (ι → F)) {x : X}
    (hrx : r • x ≠ x) : ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  let _ : MulAction (monoGroup (ι := ι) (C.subgroupOf μ)) X := MulAction.compHom X (toLinHom μ C)
  have : MulAction.IsPretransitive (monoGroup (ι := ι) (C.subgroupOf μ)) X := ⟨fun y z => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (monoLin ι μ C) y z
    obtain ⟨g', rfl⟩ := toLinHom_surjective μ C g
    exact ⟨g', hg⟩⟩
  obtain ⟨r, rfl⟩ := toLinHom_surjective μ C r
  exact monomial_cycle_through_edge (C.subgroupOf μ) h3
    (fun s hs y => hadj (toLinHom μ C s) (toLin_reflection hs) y) (mem_monoRefl hr r.2) hrx

/-- The graph is Hamiltonian. -/
theorem isHamiltonian_of_monoLin [Nonempty ι] (μ C : Subgroup Fˣ) {X : Type v} [Fintype X]
    [DecidableEq X] [MulAction (monoLin ι μ C) X] [MulAction.IsPretransitive (monoLin ι μ C) X]
    (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s : monoLin ι μ C, (s : (ι → F) ≃ₗ[F] (ι → F)) ∈ reflections F (ι → F) →
      ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) : Γ.IsHamiltonian := by
  let _ : MulAction (monoGroup (ι := ι) (C.subgroupOf μ)) X := MulAction.compHom X (toLinHom μ C)
  have : MulAction.IsPretransitive (monoGroup (ι := ι) (C.subgroupOf μ)) X := ⟨fun y z => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (monoLin ι μ C) y z
    obtain ⟨g', rfl⟩ := toLinHom_surjective μ C g
    exact ⟨g', hg⟩⟩
  exact isHamiltonian_of_monomial (C.subgroupOf μ) h3
    (fun s hs y => hadj (toLinHom μ C s) (toLin_reflection hs) y)

end Shifts

#print axioms Shifts.monoLin_cycle_through_edge
#print axioms Shifts.isHamiltonian_of_monoLin
