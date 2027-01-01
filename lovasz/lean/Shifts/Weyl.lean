import Shifts.Transpositions
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-!
# Weyl groups with all reflections

`P` is a finite crystallographic root pairing (for example a root system) and `W` its Weyl group. Two
reflections that are conjugate in `W` belong to roots of the same length, so the pairing of these roots is
`0`, `±1` or `±2`, and the reflections commute if and only if it is even. So every class of reflections
consists of 3-transpositions of symplectic type (`classwise_reflections`), and each edge of each transitive
action of `W` is on a tour (`allEdges_of_weylGroup`).
-/

namespace Shifts
open RootPairing Set

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- The reflections, as elements of the Weyl group. -/
def weylReflections : Set P.weylGroup := range (weylGroup.ofIdx P)

variable {P}

omit [IsDomain R] [CharZero R] in
/-- Elements of the Weyl group are determined by their action on `M`. -/
lemma weyl_ext {g h : P.weylGroup}
    (H : Equiv.weightHom P (g : Aut P) = Equiv.weightHom P (h : Aut P)) : g = h :=
  Subtype.ext (Equiv.weightHom_injective P H)

omit [IsDomain R] [CharZero R] in
lemma weight_ofIdx (i : ι) : Equiv.weightHom P (weylGroup.ofIdx P i : Aut P) = P.reflection i :=
  Equiv.reflection_weightEquiv P i

omit [IsDomain R] [CharZero R] in
lemma ofIdx_eq {i j : ι} (h : P.reflection i = P.reflection j) : weylGroup.ofIdx P i = weylGroup.ofIdx P j :=
  weyl_ext (by rw [weight_ofIdx, weight_ofIdx, h])

omit [IsDomain R] [CharZero R] in
lemma ofIdx_sq (i : ι) : weylGroup.ofIdx P i * weylGroup.ofIdx P i = 1 :=
  weyl_ext (by
    rw [Subgroup.coe_mul, map_mul, weight_ofIdx, Subgroup.coe_one, map_one, ← sq, P.reflection_sq])

omit [IsDomain R] [CharZero R] in
/-- `s_i s_j s_i` is the reflection in `s_i(j)`. -/
lemma ofIdx_conj (i j : ι) : weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i =
    weylGroup.ofIdx P (P.reflectionPerm i j) :=
  weyl_ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, weight_ofIdx, weight_ofIdx, weight_ofIdx,
      P.reflection_reflectionPerm])

omit [IsDomain R] [CharZero R] in
lemma conj_ofIdx (g : P.weylGroup) (i : ι) :
    g * weylGroup.ofIdx P i * g⁻¹ = weylGroup.ofIdx P ((g : Aut P).indexEquiv i) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine weyl_ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, weight_ofIdx, weight_ofIdx]
  ext x
  exact Equiv.weightEquiv_reflection (g : Aut P) i x

omit [IsDomain R] [CharZero R] in
lemma reflection_eq_of_neg {i j : ι} (h : P.root i = - P.root j) : P.reflection i = P.reflection j := by
  have h1 : P.root i = P.root (P.reflectionPerm j j) := by rw [h, root_reflectionPerm, reflection_apply_self]
  rw [P.root.injective h1, P.reflection_reflectionPerm, ← sq, P.reflection_sq, one_mul]

variable (P) in
/-- Roots of the same length, for every invariant form. -/
def SameLength (i j : ι) : Prop :=
  ∀ B : P.InvariantForm, B.form (P.root i) (P.root i) = B.form (P.root j) (P.root j)

omit [IsDomain R] [CharZero R] in
lemma SameLength.symm {i j : ι} (h : SameLength P i j) : SameLength P j i := fun B => (h B).symm

omit [IsDomain R] [CharZero R] in
lemma SameLength.trans {i j k : ι} (h : SameLength P i j) (h' : SameLength P j k) : SameLength P i k :=
  fun B => (h B).trans (h' B)

omit [IsDomain R] [CharZero R] in
/-- The Weyl group keeps the length. -/
lemma sameLength_index (g : P.weylGroup) (i : ι) : SameLength P i ((g : Aut P).indexEquiv i) := by
  intro B
  have h := InvariantForm.apply_weylGroup_smul P (B := B) g (P.root i) (P.root i)
  have h1 : g • P.root i = P.root ((g : Aut P).indexEquiv i) := by
    rw [weylGroup_apply_root]; rfl
  rw [h1] at h
  exact h.symm

variable [Finite ι] [P.IsCrystallographic]

lemma SameLength.cases {i j : ι} (h : SameLength P i j) :
    (P.pairingIn ℤ i j, P.pairingIn ℤ j i) ∈ ({(0, 0), (1, 1), (-1, -1), (2, 2), (-2, -2)} : Set (ℤ × ℤ)) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact P.pairingIn_pairingIn_mem_set_of_length_eq (h (P.posRootForm ℤ).toInvariantForm)

/-- Reflections in roots of the same length commute if the pairing of the roots is even. -/
lemma commute_of_even {i j : ι} (h : SameLength P i j) (he : Even (P.pairingIn ℤ i j)) :
    Commute (weylGroup.ofIdx P i) (weylGroup.ofIdx P j) := by
  have hr : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have h1 := h.cases
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1
  rcases h1 with h1 | h1 | h1 | h1 | h1
  · have h2 : P.IsOrthogonal i j := by
      constructor
      · rw [← P.algebraMap_pairingIn ℤ, h1.1, map_zero]
      · rw [← P.algebraMap_pairingIn ℤ, h1.2, map_zero]
    refine weyl_ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, weight_ofIdx, weight_ofIdx]
    exact (P.isOrthogonal_comm i j h2).eq
  · rw [h1.1] at he; exact absurd he (by decide)
  · rw [h1.1] at he; exact absurd he (by decide)
  · rw [P.pairingIn_two_two_iff ℤ] at h1
    rw [h1]
  · rw [P.pairingIn_neg_two_neg_two_iff ℤ] at h1
    rw [ofIdx_eq (reflection_eq_of_neg h1)]

/-- Otherwise they satisfy the braid relation. -/
lemma braid_of_odd {i j : ι} (h : SameLength P i j) (ho : ¬ Even (P.pairingIn ℤ i j)) :
    weylGroup.ofIdx P i * weylGroup.ofIdx P j * weylGroup.ofIdx P i =
      weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
  rw [ofIdx_conj, ofIdx_conj]
  refine ofIdx_eq ?_
  have h1 := h.cases
  have hij := P.algebraMap_pairingIn ℤ i j
  have hji := P.algebraMap_pairingIn ℤ j i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1
  rcases h1 with h1 | h1 | h1 | h1 | h1
  · rw [h1.1] at ho; exact absurd (by decide) ho
  · apply reflection_eq_of_neg
    rw [h1.1, map_one] at hij
    rw [h1.2, map_one] at hji
    rw [root_reflectionPerm, root_reflectionPerm, reflection_apply_root, reflection_apply_root, ← hij, ← hji,
      one_smul, one_smul, neg_sub]
  · have : P.root (P.reflectionPerm i j) = P.root (P.reflectionPerm j i) := by
      rw [h1.1, map_neg, map_one] at hij
      rw [h1.2, map_neg, map_one] at hji
      rw [root_reflectionPerm, root_reflectionPerm, reflection_apply_root, reflection_apply_root, ← hij, ← hji,
        neg_smul, neg_smul, one_smul, one_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
    rw [P.root.injective this]
  · rw [h1.1] at ho; exact absurd (by decide) ho
  · rw [h1.1] at ho; exact absurd (by decide) ho

omit [IsDomain R] [CharZero R] [Finite ι] [P.IsCrystallographic] in
/-- A reflection that is conjugate to `s_i` is the reflection in a root of the same length. -/
lemma exists_sameLength {i : ι} {g : P.weylGroup} (h : IsConj (weylGroup.ofIdx P i) g) :
    ∃ j, SameLength P i j ∧ weylGroup.ofIdx P j = g := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact ⟨_, sameLength_index c i, (conj_ofIdx c i).symm⟩

variable (P) in
/-- **Reflections are 3-transpositions of symplectic type**, class by class. -/
theorem classwise_reflections : Classwise (weylReflections P) where
  conj := by
    rintro g _ ⟨i, rfl⟩
    exact ⟨_, (conj_ofIdx g i).symm⟩
  sq := by
    rintro _ ⟨i, rfl⟩; exact ofIdx_sq i
  braid := by
    rintro _ ⟨i, rfl⟩ e - h1 h2
    obtain ⟨j, hij, rfl⟩ := exists_sameLength h1
    exact braid_of_odd hij fun h => h2 (commute_of_even hij h)
  third := by
    rintro _ ⟨i, rfl⟩ e - f - h1 h2 h3
    obtain ⟨j, hij, rfl⟩ := exists_sameLength h1
    obtain ⟨k, hik, rfl⟩ := exists_sameLength h2
    have ho : ¬ Even (P.pairingIn ℤ i j) := fun h => h3 (commute_of_even hij h)
    by_cases h4 : Even (P.pairingIn ℤ i k)
    · exact Or.inl (commute_of_even hik h4).symm
    by_cases h5 : Even (P.pairingIn ℤ j k)
    · exact Or.inr (Or.inl (commute_of_even (hij.symm.trans hik) h5).symm)
    refine Or.inr (Or.inr (Commute.symm ?_))
    rw [ofIdx_conj]
    have hl : SameLength P i (P.reflectionPerm i j) := hij.trans (sameLength_index (weylGroup.ofIdx P i) j)
    refine commute_of_even (hl.symm.trans hik) ?_
    have hp : P.pairingIn ℤ (P.reflectionPerm i j) k =
        P.pairingIn ℤ j k - P.pairingIn ℤ j i * P.pairingIn ℤ i k := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      rw [map_sub, map_mul]
      simp only [algebraMap_pairingIn]
      rw [← root_coroot_eq_pairing, root_reflectionPerm, reflection_apply_root, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, root_coroot_eq_pairing, root_coroot_eq_pairing, smul_eq_mul]
    have ho' : ¬ Even (P.pairingIn ℤ j i) := by
      have h := hij.cases
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with h | h | h | h | h <;> rw [h.1] at ho <;> rw [h.2] <;> exact ho
    rw [hp]
    rw [Int.not_even_iff_odd] at ho' h4 h5
    exact h5.sub_odd (ho'.mul h4)

omit [IsDomain R] [CharZero R] [Finite ι] [P.IsCrystallographic] in
variable (P) in
lemma closure_reflections : Subgroup.closure (weylReflections P) = ⊤ := by
  have h : weylReflections P = ((↑) : P.weylGroup → Aut P) ⁻¹' range (Equiv.reflection P) := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, h⟩; exact ⟨i, Subtype.ext h⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage

/-- **Weyl groups with all reflections.** The Weyl group of a finite crystallographic root pairing acts
transitively on a finite set `V`. Then each edge from `x` to `r • x`, with `r` a reflection, is on a tour of
all points whose steps are made by reflections. -/
theorem allEdges_of_weylGroup {V : Type*} [MulAction P.weylGroup V] [Finite V]
    [MulAction.IsPretransitive P.weylGroup V] : AllEdges (insert 1 (weylReflections P)) V :=
  allEdges_of_classwise (classwise_reflections P) (closure_reflections P)

/-- **Hamilton cycles.** The Weyl group acts transitively on the vertices of a graph with at least three
vertices, and every reflection moves each vertex to a neighbour or fixes it. Then the graph has a Hamilton
cycle. -/
theorem isHamiltonian_of_weylGroup {X : Type*} [MulAction P.weylGroup X] [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive P.weylGroup X] (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ (i : ι) (x : X), weylGroup.ofIdx P i • x = x ∨ Γ.Adj x (weylGroup.ofIdx P i • x)) :
    Γ.IsHamiltonian :=
  isHamiltonian_of_classwise (classwise_reflections P) (closure_reflections P) h3 (by
    rintro _ ⟨i, rfl⟩ x; exact hadj i x)

/-- The same with a prescribed edge. -/
theorem cycle_of_weylGroup {X : Type*} [MulAction P.weylGroup X] [Fintype X] [DecidableEq X]
    [MulAction.IsPretransitive P.weylGroup X] (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ (i : ι) (x : X), weylGroup.ofIdx P i • x = x ∨ Γ.Adj x (weylGroup.ofIdx P i • x)) {i : ι} {x : X}
    (hix : weylGroup.ofIdx P i • x ≠ x) :
    ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, weylGroup.ofIdx P i • x) ∈ p.edges :=
  cycle_of_classwise (classwise_reflections P) (closure_reflections P) h3 (by
    rintro _ ⟨i, rfl⟩ x; exact hadj i x) ⟨i, rfl⟩ hix

variable (P) in
/-- The points of the orbit of `v` under the Weyl group. Two different points are joined if a reflection
takes one to the other. -/
def mirrorGraph (v : M) : SimpleGraph (MulAction.orbit P.weylGroup v) where
  Adj x y := x ≠ y ∧ ∃ i, P.reflection i (x : M) = y
  symm := ⟨fun x y ⟨h, i, hi⟩ => ⟨h.symm, i, by rw [← hi, P.reflection_same]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- **Orbits of vectors.** If the orbit of `v` under the Weyl group has at least three points, the graph
that joins two points if a reflection exchanges them has a Hamilton cycle. -/
theorem isHamiltonian_mirrorGraph (v : M) [Fintype (MulAction.orbit P.weylGroup v)]
    [DecidableEq (MulAction.orbit P.weylGroup v)]
    (h3 : 3 ≤ Fintype.card (MulAction.orbit P.weylGroup v)) : (mirrorGraph P v).IsHamiltonian :=
  isHamiltonian_of_weylGroup h3 fun i x => by
    by_cases h : weylGroup.ofIdx P i • x = x
    · exact Or.inl h
    · exact Or.inr ⟨fun h' => h h'.symm, i, rfl⟩

end Shifts

#print axioms Shifts.allEdges_of_weylGroup
#print axioms Shifts.isHamiltonian_of_weylGroup
#print axioms Shifts.cycle_of_weylGroup
#print axioms Shifts.isHamiltonian_mirrorGraph
