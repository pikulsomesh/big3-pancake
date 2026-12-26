import PathTheorem.Core

/-! The rank of a set of triples of points modulo a subspace, bounded by the number of points. -/

open Module

namespace PathTheorem

open Parity

universe u v
variable {F : Type v} [Field F]

/-- A subspace of functions is determined by as many coordinates as its dimension. -/
lemma exists_pivots {P : Type*} [DecidableEq P] {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (ev : P → Dual F E) : ∀ (n : ℕ) (K : Submodule F E), finrank F K = n →
      (∀ m ∈ K, (∀ x, ev x m = 0) → m = 0) →
      ∃ Q : Finset P, Q.card ≤ n ∧ ∀ m ∈ K, (∀ x ∈ Q, ev x m = 0) → m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K hK h
    by_cases h0 : ∀ m ∈ K, ∀ x, ev x m = 0
    · exact ⟨∅, by simp, fun m hm _ => h m hm (h0 m hm)⟩
    push Not at h0
    obtain ⟨m, hm, x, hx⟩ := h0
    have hlt : K ⊓ LinearMap.ker (ev x) < K :=
      lt_of_le_of_ne inf_le_left fun h' => hx (by
        have : K ≤ LinearMap.ker (ev x) := inf_eq_left.1 h'
        exact this hm)
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨Q, hQ, hQ'⟩ := ih _ (hK ▸ hlt') (K ⊓ LinearMap.ker (ev x)) rfl
      (fun m hm => h m hm.1)
    refine ⟨insert x Q, (Finset.card_insert_le _ _).trans (by omega), fun m hm h1 => ?_⟩
    exact hQ' m ⟨hm, h1 x (Finset.mem_insert_self _ _)⟩ fun y hy =>
      h1 y (Finset.mem_insert_of_mem hy)

/-- The rank modulo `K` does not grow under a linear map. -/
lemma rank_map_le {U U' : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup U'] [Module F U'] [FiniteDimensional F U'] (R : U →ₗ[F] U') (K S : Submodule F U) :
    finrank F ↥(K.map R ⊔ S.map R) + finrank F K ≤ finrank F ↥(K ⊔ S) + finrank F (K.map R) := by
  have key : ∀ X : Submodule F U, finrank F (X.map R) + finrank F ↥(LinearMap.ker R ⊓ X)
      = finrank F X := by
    intro X
    have h1 := LinearMap.finrank_range_add_finrank_ker (R.domRestrict X)
    rw [LinearMap.range_domRestrict] at h1
    rw [← h1, LinearMap.ker_domRestrict]
    congr 1
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm]
  have h1 := key K
  have h2 := key (K ⊔ S)
  have h3 := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker R) (le_sup_left : K ≤ K ⊔ S))
  rw [Submodule.map_sup] at h2
  omega

variable {ι P : Type*} [Fintype P] [DecidableEq P]

/-- The differences `f y - f x` and `f z - f x` on functions on the points. -/
def dl (x y : ι → P) (i : ι) : Dual F (P → F) :=
  LinearMap.proj (R := F) (φ := fun _ : P => F) (y i) - LinearMap.proj (R := F) (φ := fun _ => F) (x i)

omit [Fintype P] [DecidableEq P] in
@[simp] lemma dl_apply (x y : ι → P) (i : ι) (f : P → F) : dl x y i f = f (y i) - f (x i) := rfl

open Classical in
/-- The points touched by the triples in `T`. -/
noncomputable def touched (x y z : ι → P) (T : Set ι) : Finset P :=
  Finset.univ.filter fun q => ∃ i ∈ T, q = x i ∨ q = y i ∨ q = z i

omit [DecidableEq P] in
lemma mem_touched {x y z : ι → P} {T : Set ι} {q : P} :
    q ∈ touched x y z T ↔ ∃ i ∈ T, q = x i ∨ q = y i ∨ q = z i := by simp [touched]

omit [DecidableEq P] in
/-- Triples touching `n` points have rank at least `n - c` with `3c ≤ n`. -/
lemma rank_triples (x y z : ι → P) (hxy : ∀ i, x i ≠ y i) (hxz : ∀ i, x i ≠ z i)
    (hyz : ∀ i, y i ≠ z i) (T : Set ι) :
    ∃ c, 3 * c ≤ (touched x y z T).card ∧
      (touched x y z T).card ≤ finrank F (pairSpan F (dl (F := F) x y) (dl x z) T) + c := by
  classical
  set S := pairSpan F (dl (F := F) x y) (dl x z) T with hS
  set N := touched x y z T with hN
  let Z := S.dualCoannihilator
  have hZ : ∀ f ∈ Z, ∀ i ∈ T, f (y i) = f (x i) ∧ f (z i) = f (x i) := by
    intro f hf i hi
    rw [Submodule.mem_dualCoannihilator] at hf
    exact ⟨sub_eq_zero.1 (hf _ (left_mem _ _ hi)), sub_eq_zero.1 (hf _ (right_mem _ _ hi))⟩
  let s : Setoid P := ⟨fun p q => ∀ f ∈ Z, f p = f q, fun _ _ _ => rfl,
    fun h f hf => (h f hf).symm, fun h h' f hf => (h f hf).trans (h' f hf)⟩
  let o : P → P := fun p => (Quotient.mk s p).out
  have ho : ∀ p, ∀ f ∈ Z, f (o p) = f p := fun p => Quotient.exact (Quotient.out_eq (Quotient.mk s p))
  have hoo : ∀ p q, (∀ f ∈ Z, f p = f q) → o p = o q := fun p q h => by
    show (Quotient.mk s p).out = _
    rw [Quotient.sound (s := s) h]
  let R := N.image o
  refine ⟨R.card, ?_, ?_⟩
  · refine Finset.mul_card_image_le_card N 3 fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨i, hi, hp'⟩ := mem_touched.1 hp
    have h1 : o p = o (x i) := by
      rcases hp' with rfl | rfl | rfl
      · rfl
      · exact hoo _ _ fun f hf => (hZ f hf i hi).1
      · exact hoo _ _ fun f hf => (hZ f hf i hi).2
    have h2 : ({x i, y i, z i} : Finset P) ⊆ N.filter (fun q => o q = o p) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      refine Finset.mem_filter.2 ⟨mem_touched.2 ⟨i, hi, hq⟩, ?_⟩
      rw [h1]
      rcases hq with rfl | rfl | rfl
      · rfl
      · exact hoo _ _ fun f hf => (hZ f hf i hi).1
      · exact hoo _ _ fun f hf => (hZ f hf i hi).2
    have h3 : ({x i, y i, z i} : Finset P).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, hxy i, hxz i, hyz i, rfl⟩
    exact h3 ▸ Finset.card_le_card h2
  · have h1 : finrank F Z ≤ (Nᶜ ∪ R).card := by
      let L : Z →ₗ[F] ((Nᶜ ∪ R : Finset P) → F) :=
        LinearMap.pi fun q => (LinearMap.proj (q : P)).comp Z.subtype
      have hL : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro f hf
        refine Subtype.ext (funext fun p => ?_)
        have hf' : ∀ q ∈ Nᶜ ∪ R, f.1 q = 0 := fun q hq => congrFun hf ⟨q, hq⟩
        by_cases hp : p ∈ N
        · show f.1 p = 0
          rw [← ho p f.1 f.2]
          exact hf' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
        · exact hf' _ (Finset.mem_union_left _ (Finset.mem_compl.2 hp))
      have := LinearMap.finrank_le_finrank_of_injective hL
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    have h2 : finrank F Z + finrank F S = Fintype.card P := by
      have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq, Module.finrank_fintype_fun_eq_card] at h3
      exact h3
    have h3 := Finset.card_union_le Nᶜ R
    have h4 := Finset.card_compl_add_card N
    omega

/-- The rank modulo `K`, when `Q` determines the elements of `K`. -/
lemma rank_mod (x y z : ι → P) (hxy : ∀ i, x i ≠ y i) (hxz : ∀ i, x i ≠ z i)
    (hyz : ∀ i, y i ≠ z i) (T : Set ι) (K : Submodule F (Dual F (P → F))) (Q : Finset P)
    (hQ : ∀ m ∈ K, (∀ q ∈ Q, m (Pi.single q 1) = 0) → m = 0) :
    ∃ c, 3 * c ≤ (touched x y z T).card ∧ (touched x y z T).card + finrank F K ≤
      finrank F ↥(K ⊔ pairSpan F (dl (F := F) x y) (dl x z) T) + c
        + (Q ∩ touched x y z T).card := by
  classical
  obtain ⟨c, hc, h⟩ := rank_triples (F := F) x y z hxy hxz hyz T
  refine ⟨c, hc, ?_⟩
  set S := pairSpan F (dl (F := F) x y) (dl x z) T with hS
  set N := touched x y z T with hN
  have hoff : ∀ m ∈ S, ∀ q, q ∉ N → m (Pi.single q 1) = 0 := by
    intro m hm q hq
    have : S ≤ LinearMap.ker (LinearMap.applyₗ (R := F) (Pi.single q 1 : P → F)) := by
      refine pairSpan_le fun i hi => ?_
      have h1 : q ≠ x i := fun h => hq (mem_touched.2 ⟨i, hi, by simp [h]⟩)
      have h2 : q ≠ y i := fun h => hq (mem_touched.2 ⟨i, hi, by simp [h]⟩)
      have h3 : q ≠ z i := fun h => hq (mem_touched.2 ⟨i, hi, by simp [h]⟩)
      constructor <;> simp [LinearMap.mem_ker, h1.symm, h2.symm, h3.symm]
    exact this hm
  have h1 : finrank F ↥(K ⊓ S) ≤ (Q ∩ N).card := by
    let L : ↥(K ⊓ S) →ₗ[F] ((Q ∩ N : Finset P) → F) :=
      LinearMap.pi fun q => (LinearMap.applyₗ (R := F) (Pi.single (q : P) 1 : P → F)).comp
        (K ⊓ S).subtype
    have hL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro m hm
      refine Subtype.ext (hQ _ m.2.1 fun q hq => ?_)
      by_cases hqN : q ∈ N
      · exact congrFun hm ⟨q, Finset.mem_inter.2 ⟨hq, hqN⟩⟩
      · exact hoff _ m.2.2 q hqN
    have := LinearMap.finrank_le_finrank_of_injective hL
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq K S
  omega

end PathTheorem
