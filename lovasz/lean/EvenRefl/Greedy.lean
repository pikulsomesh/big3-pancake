import Dense.AlgCount

/-! Two greedy choices of pairs of points. In both a slot `o` has a set of candidates `j`, and each of
them gives two points `z o j false`, `z o j true`. All chosen points must be different. -/

namespace EvenRefl

open Finset
open Classical

variable {P ι κ : Type*} [Fintype P]

/-- The points used by the slots of `A`. -/
noncomputable def used (z : ι → κ → Bool → P) (g : ι → κ) (A : Finset ι) : Finset P :=
  (A ×ˢ univ).image fun x : ι × Bool => z x.1 (g x.1) x.2

lemma mem_used {z : ι → κ → Bool → P} {g : ι → κ} {A : Finset ι} {q : P} :
    q ∈ used z g A ↔ ∃ o ∈ A, ∃ s, q = z o (g o) s := by
  simp only [used, mem_image, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨o, s, h, rfl⟩; exact ⟨o, h, s, rfl⟩
  · rintro ⟨o, h, s, rfl⟩; exact ⟨o, s, h, rfl⟩

lemma used_card (z : ι → κ → Bool → P) (g : ι → κ) (A : Finset ι) : (used z g A).card ≤ 2 * A.card := by
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_bool, mul_comm]

/-- The chosen points are different. -/
def Sep (z : ι → κ → Bool → P) (g : ι → κ) (A : Finset ι) : Prop :=
  ∀ o ∈ A, ∀ o' ∈ A, ∀ s s', z o (g o) s = z o' (g o') s' → o = o' ∧ s = s'

lemma sep_insert {z : ι → κ → Bool → P} {g : ι → κ} {A : Finset ι} {o : ι} {j : κ} (ho : o ∉ A)
    (h : Sep z g A) (hj : z o j false ≠ z o j true) (hU : ∀ s, z o j s ∉ used z g A) :
    Sep z (Function.update g o j) (insert o A) := by
  have e : ∀ o' ∈ A, Function.update g o j o' = g o' := fun o' h' =>
    Function.update_of_ne (ne_of_mem_of_not_mem h' ho) _ _
  intro o₁ h₁ o₂ h₂ s s' hz
  rcases mem_insert.1 h₁ with k₁ | k₁ <;> rcases mem_insert.1 h₂ with k₂ | k₂
  · subst k₁; subst k₂
    refine ⟨rfl, ?_⟩
    rw [Function.update_self] at hz
    cases s <;> cases s' <;> first | rfl | exact absurd hz hj | exact absurd hz.symm hj
  · subst k₁
    rw [Function.update_self, e _ k₂] at hz
    exact absurd (mem_used.2 ⟨o₂, k₂, s', hz⟩) (hU s)
  · subst k₂
    rw [Function.update_self, e _ k₁] at hz
    exact absurd (mem_used.2 ⟨o₁, k₁, s, hz.symm⟩) (hU s')
  · rw [e _ k₁, e _ k₂] at hz
    exact h _ k₁ _ k₂ s s' hz

lemma used_insert {z : ι → κ → Bool → P} {g : ι → κ} {A : Finset ι} {o : ι} {j : κ} (ho : o ∉ A) :
    used z (Function.update g o j) (insert o A) = used z g A ∪ univ.image (z o j) := by
  ext q
  have e : ∀ o' ∈ A, Function.update g o j o' = g o' := fun o' h' =>
    Function.update_of_ne (ne_of_mem_of_not_mem h' ho) _ _
  simp only [mem_union, mem_used, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨o', rfl | h, s, rfl⟩
    · exact Or.inr ⟨s, by rw [Function.update_self]⟩
    · exact Or.inl ⟨o', h, s, by rw [e _ h]⟩
  · rintro (⟨o', h, s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨o', Or.inr h, s, by rw [e _ h]⟩
    · exact ⟨o, Or.inl rfl, s, by rw [Function.update_self]⟩

/-- The first choice: a used point rules out at most `J` candidates of each slot. -/
lemma greedy_far {z : ι → κ → Bool → P} {C : ι → Finset κ} {J : ℕ} (A₀ : Finset ι) (g₀ : ι → κ)
    (hne : ∀ o ∈ A₀, ∀ j ∈ C o, z o j false ≠ z o j true)
    (hb : ∀ o ∈ A₀, ∀ o' ∈ A₀, ∀ j' ∈ C o', ∀ s',
      ((C o).filter fun j => ∃ s, z o j s = z o' j' s').card ≤ J)
    (hC : ∀ o ∈ A₀, 2 * A₀.card * J < (C o).card) :
    ∃ g, (∀ o ∈ A₀, g o ∈ C o) ∧ Sep z g A₀ := by
  suffices h : ∀ A ⊆ A₀, ∃ g, (∀ o ∈ A, g o ∈ C o) ∧ Sep z g A from h _ subset_rfl
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨g₀, by simp, by simp [Sep]⟩
  | insert o A ho ih =>
    intro hA
    obtain ⟨g, h1, h2⟩ := ih ((subset_insert _ _).trans hA)
    have hoA := hA (mem_insert_self _ _)
    have h3 : ((used z g A).biUnion fun u => (C o).filter fun j => ∃ s, z o j s = u).card <
        (C o).card := by
      refine lt_of_le_of_lt ?_ (hC o hoA)
      refine (card_biUnion_le_card_mul _ _ J fun u hu => ?_).trans (Nat.mul_le_mul_right _
        ((used_card _ _ _).trans (Nat.mul_le_mul_left _ (card_le_card ((subset_insert _ _).trans hA)))))
      obtain ⟨o', h', s', rfl⟩ := mem_used.1 hu
      exact hb o hoA o' (hA (mem_insert_of_mem h')) _ (h1 _ h') s'
    obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card h3
    refine ⟨Function.update g o j, fun o' h' => ?_, sep_insert ho h2 (hne o hoA j hj) fun s hs =>
      hj' (mem_biUnion.2 ⟨_, hs, mem_filter.2 ⟨hj, s, rfl⟩⟩)⟩
    rcases mem_insert.1 h' with rfl | h'
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem h' ho)]; exact h1 _ h'

section near
variable (R : P → P → Prop)

/-- The number of neighbours of `p` in `U`. -/
noncomputable def dg (U : Finset P) (p : P) : ℕ := (U.filter fun q => R p q).card

/-- Few points have many neighbours in a small set. -/
lemma full_bound {J τ u : ℕ} (hJ : ∀ p q, p ≠ q → (univ.filter fun x => R p x ∧ R q x).card ≤ J)
    {F U : Finset P} (hF : ∀ p ∈ F, τ ≤ dg R U p) (hU : U.card ≤ u) (hτ : 2 * u * J < τ ^ 2) :
    F.card * τ ≤ 2 * u := by
  set S := ∑ p ∈ F, dg R U p with hS
  have h1 : F.card * τ ≤ S := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hF
  have h2 : S = ∑ q ∈ U, (F.filter fun p => R p q).card := by
    simp only [hS, dg, card_filter]; exact sum_comm
  have h3 : S ^ 2 ≤ U.card * (F.card ^ 2 * J + S) := by
    nth_rw 1 [h2]
    refine (Dense.sq_sum_le_card _ _).trans (Nat.mul_le_mul_left _ ?_)
    have e : ∀ q ∈ U, (F.filter fun p => R p q).card ^ 2 =
        ∑ x ∈ F ×ˢ F, if R x.1 q ∧ R x.2 q then 1 else 0 := by
      intro q _
      rw [← card_filter, sq, ← card_product, ← filter_product]
    rw [sum_congr rfl e, sum_comm]
    have e2 : ∀ x ∈ F ×ˢ F, (∑ q ∈ U, if R x.1 q ∧ R x.2 q then 1 else 0) ≤
        J + if x.1 = x.2 then dg R U x.1 else 0 := by
      rintro ⟨p, p'⟩ _
      rw [← card_filter]
      by_cases h : p = p'
      · subst h
        simp only [and_self, ite_true, dg]; omega
      · simp only [h, ite_false, add_zero]
        exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hJ p p' h)
    refine (sum_le_sum e2).trans ?_
    rw [sum_add_distrib, sum_const, card_product, smul_eq_mul, sum_product]
    have e3 : ∀ p ∈ F, (∑ y ∈ F, if (p, y).1 = (p, y).2 then dg R U (p, y).1 else 0) = dg R U p :=
      fun p hp => by simp only [sum_ite_eq, hp, ite_true]
    rw [sum_congr rfl e3, sq]
  by_contra h
  push Not at h
  have h4 : S ^ 2 ≤ u * (F.card ^ 2 * J + S) := h3.trans (Nat.mul_le_mul_right _ hU)
  have h5 : (F.card * τ) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left h1 2
  have h6 : 2 * u * S ≤ S ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h7 : 0 < F.card := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega
  have h8 : F.card ^ 2 * (2 * u * J) < F.card ^ 2 * τ ^ 2 := Nat.mul_lt_mul_of_pos_left hτ (by positivity)
  nlinarith

/-- The second choice: the slot `o` has a base point `S o`, a neighbour of all its points, and no
point gets many used neighbours. -/
lemma greedy_near {z : ι → κ → Bool → P} {C : ι → Finset κ} {J τ k : ℕ} (A₀ : Finset ι) (g₀ : ι → κ)
    (S : ι → P) (hJ : ∀ p q, p ≠ q → (univ.filter fun x => R p x ∧ R q x).card ≤ J)
    (hne : ∀ o ∈ A₀, ∀ j ∈ C o, z o j false ≠ z o j true)
    (hS : ∀ o ∈ A₀, ∀ j ∈ C o, ∀ s, R (S o) (z o j s))
    (hi : ∀ o ∈ A₀, ∀ s, ∀ j ∈ C o, ∀ j' ∈ C o, z o j s = z o j' s → j = j')
    (h4 : ∀ p, (A₀.filter fun o => S o = p).card ≤ 4)
    (hτ : 2 * (2 * A₀.card) * J < τ ^ 2) (hk : 2 * (2 * A₀.card) ≤ k * τ)
    (hC : ∀ o ∈ A₀, 2 * (τ + 9) + k * (2 * J) < (C o).card) :
    ∃ g, (∀ o ∈ A₀, g o ∈ C o) ∧ Sep z g A₀ ∧ ∀ p, dg R (used z g A₀) p ≤ τ + 9 := by
  suffices h : ∀ A ⊆ A₀, ∃ g, (∀ o ∈ A, g o ∈ C o) ∧ Sep z g A ∧
      ∀ p, dg R (used z g A) p ≤ τ + 1 + 2 * (A.filter fun o => S o = p).card by
    obtain ⟨g, h1, h2, h3⟩ := h _ subset_rfl
    exact ⟨g, h1, h2, fun p => (h3 p).trans (by have := h4 p; omega)⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    refine fun _ => ⟨g₀, by simp, by simp [Sep], fun p => ?_⟩
    simp [dg, used]
  | insert o A ho ih =>
    intro hA
    have hA' := (subset_insert _ _).trans hA
    obtain ⟨g, h1, h2, h3⟩ := ih hA'
    have hoA := hA (mem_insert_self _ _)
    set U := used z g A with hU
    have hUc : U.card ≤ 2 * A₀.card :=
      (used_card _ _ _).trans (Nat.mul_le_mul_left _ (card_le_card hA'))
    set F := univ.filter fun p => τ ≤ dg R U p with hF
    have hFc : F.card ≤ k := by
      have := full_bound R hJ (F := F) (fun p hp => (mem_filter.1 hp).2) hUc hτ
      exact Nat.le_of_mul_le_mul_right (this.trans hk) (Nat.pos_of_ne_zero fun h => by
        rw [h] at hτ; omega)
    -- a set of points near `S o` rules out few candidates
    have cnt : ∀ T : Finset P, ((C o).filter fun j => ∃ s, z o j s ∈ T).card ≤ 2 * T.card := by
      intro T
      have e : ((C o).filter fun j => ∃ s, z o j s ∈ T) =
          ((C o).filter fun j => z o j false ∈ T) ∪ (C o).filter fun j => z o j true ∈ T := by
        rw [← filter_or]; exact filter_congr fun j _ => Bool.exists_bool
      have e2 : ∀ s, ((C o).filter fun j => z o j s ∈ T).card ≤ T.card := fun s =>
        card_le_card_of_injOn (fun j => z o j s) (fun j hj => (mem_filter.1 hj).2)
          fun j hj j' hj' h => hi o hoA s j (mem_filter.1 hj).1 j' (mem_filter.1 hj').1 h
      rw [e]
      refine (card_union_le _ _).trans ?_
      have := e2 false; have := e2 true; omega
    let B₁ := (C o).filter fun j => ∃ s, z o j s ∈ U.filter fun q => R (S o) q
    let B₂ := (F.erase (S o)).biUnion fun p =>
      (C o).filter fun j => ∃ s, z o j s ∈ univ.filter fun x => R p x ∧ R (S o) x
    have hB : (B₁ ∪ B₂).card < (C o).card := by
      refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) (hC o hoA)
      · refine (cnt _).trans (Nat.mul_le_mul_left _ ?_)
        refine (h3 (S o)).trans ?_
        have := (card_le_card (filter_subset_filter (fun o' => S o' = S o) hA')).trans (h4 (S o))
        omega
      · refine (card_biUnion_le_card_mul _ _ (2 * J) fun p hp => ?_).trans
          (Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans hFc))
        exact (cnt _).trans (Nat.mul_le_mul_left _ (hJ _ _ (ne_of_mem_erase hp)))
    obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card hB
    have h5 : ∀ s, z o j s ∉ U := fun s hs => hj' (mem_union_left _
      (mem_filter.2 ⟨hj, s, mem_filter.2 ⟨hs, hS o hoA j hj s⟩⟩))
    have h6 : ∀ p, p ≠ S o → τ ≤ dg R U p → ∀ s, ¬ R p (z o j s) := fun p hp h s hs => hj'
      (mem_union_right _ (mem_biUnion.2 ⟨p, mem_erase.2 ⟨hp, mem_filter.2 ⟨mem_univ _, h⟩⟩,
        mem_filter.2 ⟨hj, s, mem_filter.2 ⟨mem_univ _, hs, hS o hoA j hj s⟩⟩⟩))
    refine ⟨Function.update g o j, fun o' h' => ?_, sep_insert ho h2 (hne o hoA j hj) h5, fun p => ?_⟩
    · rcases mem_insert.1 h' with rfl | h'
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem h' ho)]; exact h1 _ h'
    rw [used_insert ho, ← hU]
    have h7 : dg R (U ∪ univ.image (z o j)) p ≤
        dg R U p + ((univ.image (z o j)).filter fun q => R p q).card := by
      unfold dg; rw [filter_union]; exact card_union_le _ _
    have h8 : ((univ.image (z o j)).filter fun q => R p q).card ≤ 2 :=
      (card_filter_le _ _).trans (card_image_le.trans (by rw [card_univ, Fintype.card_bool]))
    by_cases hp : S o = p
    · rw [filter_insert, if_pos hp, card_insert_of_notMem fun h => ho (mem_filter.1 h).1]
      have := h3 p
      omega
    · rw [filter_insert, if_neg hp]
      by_cases hf : τ ≤ dg R U p
      · have : ((univ.image (z o j)).filter fun q => R p q) = ∅ := by
          refine filter_eq_empty_iff.2 fun q hq => ?_
          obtain ⟨s, -, rfl⟩ := mem_image.1 hq
          exact h6 p (fun h => hp h.symm) hf s
        rw [this, card_empty] at h7
        have := h3 p
        omega
      · omega

end near

end EvenRefl
