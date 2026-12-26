import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Intervals

/-! A finite family of subspaces: the space spanned by its internal relations, and a lower bound
for its dimension. -/

open Module

set_option linter.unusedSectionVars false

namespace Graphic

variable {F E C : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [DecidableEq C] (W : C → Submodule F E)

/-- Sum over `a ∈ A` of the part of `W a` that lies in the span of the others in `T`. -/
def nn (A T : Finset C) : Submodule F E := A.sup fun a => W a ⊓ (T.erase a).sup W

/-- No splitting into two independent parts. -/
def Conn (T : Finset C) : Prop :=
  ∀ P ⊆ T, P.Nonempty → P ≠ T → P.sup W ⊓ (T \ P).sup W ≠ ⊥

variable {W}

lemma sup_le_sup {A B : Finset C} (h : A ⊆ B) : A.sup W ≤ B.sup W := Finset.sup_mono h

lemma le_sup' {A : Finset C} {a : C} (h : a ∈ A) : W a ≤ A.sup W := Finset.le_sup h

lemma sup_split {A T : Finset C} (h : A ⊆ T) : T.sup W = A.sup W ⊔ (T \ A).sup W := by
  rw [← Finset.sup_union, Finset.union_sdiff_of_subset h]

lemma nn_mono {A B T T' : Finset C} (h : A ⊆ B) (h' : T ⊆ T') : nn W A T ≤ nn W B T' :=
  Finset.sup_le fun a ha => le_trans
    (inf_le_inf_left _ (sup_le_sup (Finset.erase_subset_erase a h')))
    (Finset.le_sup (f := fun a => W a ⊓ (T'.erase a).sup W) (h ha))

lemma nn_le {A T : Finset C} : nn W A T ≤ A.sup W :=
  Finset.sup_le fun _ ha => le_trans inf_le_left (le_sup' ha)

lemma dim_sup (X Y : Submodule F E) :
    finrank F ↥(X ⊔ Y) + finrank F ↥(X ⊓ Y) = finrank F X + finrank F Y :=
  Submodule.finrank_sup_add_finrank_inf_eq X Y

/-- Dimension of the relation space. -/
lemma dim_nn {A T : Finset C} (hA : A ⊆ T) :
    finrank F ↥(A.sup W) + ∑ a ∈ A, finrank F ↥(W a ⊓ (T.erase a).sup W) =
      finrank F (nn W A T) + ∑ a ∈ A, finrank F (W a) := by
  have key : ∀ B ⊆ A, finrank F ↥(nn W A T ⊔ B.sup W) +
      ∑ a ∈ B, finrank F ↥(W a ⊓ (T.erase a).sup W) =
        finrank F (nn W A T) + ∑ a ∈ B, finrank F (W a) := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _; rw [Finset.sup_empty, sup_bot_eq]; rfl
    | insert i B hi ih =>
      intro hB
      have h1 := ih (Finset.Subset.trans (Finset.subset_insert _ _) hB)
      have hiA := hB (Finset.mem_insert_self i B)
      have h2 : (nn W A T ⊔ B.sup W) ⊓ W i = W i ⊓ (T.erase i).sup W := by
        apply le_antisymm
        · refine le_inf inf_le_right (inf_le_left.trans (_root_.sup_le ?_ ?_))
          · refine Finset.sup_le fun j hj => ?_
            by_cases hji : j = i
            · subst hji; exact inf_le_right
            · exact inf_le_left.trans (le_sup' (Finset.mem_erase.2 ⟨hji, hA hj⟩))
          · refine sup_le_sup fun j hj => Finset.mem_erase.2 ⟨fun e => hi (e ▸ hj), hA (hB ?_)⟩
            exact Finset.mem_insert_of_mem hj
        · exact le_inf (le_trans
            (Finset.le_sup (f := fun a => W a ⊓ (T.erase a).sup W) hiA) le_sup_left) inf_le_left
      have h3 := dim_sup (nn W A T ⊔ B.sup W) (W i)
      rw [h2] at h3
      rw [Finset.sup_insert, sup_comm (W i), ← sup_assoc, Finset.sum_insert hi,
        Finset.sum_insert hi]
      omega
  have := key A Finset.Subset.rfl
  rwa [sup_eq_right.2 nn_le] at this

lemma inf_le_nn {T : Finset C} : ∀ {A : Finset C}, A ⊆ T → A.sup W ⊓ (T \ A).sup W ≤ nn W A T := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro _; rw [Finset.sup_empty, bot_inf_eq]; exact bot_le
  | insert a A ha ih =>
    rintro hA x ⟨h1, h2⟩
    have hA' : A ⊆ T := Finset.Subset.trans (Finset.subset_insert _ _) hA
    rw [Finset.sup_insert] at h1
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1 h1
    have e1 : w ∈ (T.erase a).sup W := by
      have : w = (w + y) - y := by abel
      rw [this]
      refine Submodule.sub_mem _ (sup_le_sup (fun j hj => ?_) h2) (sup_le_sup (fun j hj => ?_) hy)
      · rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hj
        exact Finset.mem_erase.2 ⟨hj.2.1, hj.1⟩
      · exact Finset.mem_erase.2 ⟨fun e => ha (e ▸ hj), hA' hj⟩
    have e2 : y ∈ (T \ A).sup W := by
      have : y = (w + y) - w := by abel
      rw [this]
      refine Submodule.sub_mem _ (sup_le_sup (fun j hj => ?_) h2)
        (le_sup' (Finset.mem_sdiff.2 ⟨hA (Finset.mem_insert_self a A), ha⟩) hw)
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hj
      exact Finset.mem_sdiff.2 ⟨hj.1, hj.2.2⟩
    refine Submodule.add_mem _ ?_ (nn_mono (Finset.subset_insert _ _) Finset.Subset.rfl
      (ih hA' ⟨hy, e2⟩))
    exact Finset.le_sup (f := fun a => W a ⊓ (T.erase a).sup W) (Finset.mem_insert_self a A)
      ⟨hw, e1⟩

lemma shrink {T₁ R P Q : Finset C} (hP : T₁ ⊆ P) (hR : R \ P ⊆ Q)
    (h : P.sup W ⊓ Q.sup W = ⊥) : T₁.sup W ⊓ R.sup W ≤ T₁.sup W ⊓ (R ∩ P).sup W := by
  rintro x ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [sup_split (Finset.inter_subset_left : R ∩ P ⊆ R)] at h2
  obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.1 h2
  have : q ∈ P.sup W ⊓ Q.sup W := by
    constructor
    · have : q = (w + q) - w := by abel
      rw [this]
      exact Submodule.sub_mem _ (sup_le_sup hP h1) (sup_le_sup Finset.inter_subset_right hw)
    · refine sup_le_sup (fun j hj => hR ?_) hq
      rw [Finset.sdiff_inter_self_left] at hj; exact hj
  rw [h, Submodule.mem_bot] at this
  rw [this, add_zero]; exact hw

lemma peel {T : Finset C} (hT : Conn W T) (h2 : 2 ≤ T.card) :
    ∃ T₁ ⊆ T, T₁.Nonempty ∧ T₁ ≠ T ∧ Conn W T₁ ∧ T₁.sup W ⊓ (T \ T₁).sup W ≠ ⊥ ∧
      ∀ R, R ⊂ T \ T₁ → T₁.sup W ⊓ R.sup W = ⊥ := by
  classical
  obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  let G := T.powerset.filter fun A => A.Nonempty ∧ A ≠ T ∧ Conn W A
  have hG : G.Nonempty := ⟨{a}, by
    simp only [G, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    refine ⟨ha, Finset.singleton_nonempty a, fun h => ?_, fun P hP hne hP' => ?_⟩
    · rw [← h, Finset.card_singleton] at h2; omega
    · exact absurd ((Finset.subset_singleton_iff.1 hP).resolve_left hne.ne_empty) hP'⟩
  obtain ⟨T₁, hm, hmax⟩ := Finset.exists_max_image G Finset.card hG
  simp only [G, Finset.mem_filter, Finset.mem_powerset] at hm hmax
  obtain ⟨hs, hne, hnT, hc⟩ := hm
  refine ⟨T₁, hs, hne, hnT, hc, hT T₁ hs hne hnT, ?_⟩
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    intro hR
    by_contra hcon
    have hdis : ∀ x ∈ R, x ∉ T₁ := fun x hx => (Finset.mem_sdiff.1 (hR.1 hx)).2
    have hRne : R.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl
      exact hcon (by rw [Finset.sup_empty, inf_bot_eq])
    -- a splitting with `T₁` on one side is impossible
    have side : ∀ P Q, T₁ ⊆ P → P ∪ Q = T₁ ∪ R → Disjoint P Q → Q.Nonempty →
        P.sup W ⊓ Q.sup W ≠ ⊥ := by
      intro P Q hP hPQ hd hQ h0
      have h1 := shrink (R := R) hP (fun x hx => by
        have := Finset.mem_sdiff.1 hx
        have h3 : x ∈ P ∪ Q := hPQ ▸ Finset.mem_union_right _ this.1
        exact (Finset.mem_union.1 h3).resolve_left this.2) h0
      obtain ⟨q, hq⟩ := hQ
      have hqP : q ∉ P := fun h => Finset.disjoint_left.1 hd h hq
      have hqR : q ∈ R := (Finset.mem_union.1 (hPQ ▸ Finset.mem_union_right P hq :
        q ∈ T₁ ∪ R)).resolve_left fun h => hqP (hP h)
      have h3 : R ∩ P ⊂ R := ⟨Finset.inter_subset_left, fun h =>
        hqP (Finset.mem_inter.1 (h hqR)).2⟩
      rw [ih _ h3 (h3.trans hR)] at h1
      exact hcon (le_bot_iff.1 h1)
    have hconn : Conn W (T₁ ∪ R) := by
      intro P hP hPne hPT h0
      by_cases c1 : T₁ ⊆ P
      · refine side P _ c1 (Finset.union_sdiff_of_subset hP) Finset.disjoint_sdiff ?_ h0
        rw [Finset.sdiff_nonempty]
        exact fun h => hPT (Finset.Subset.antisymm hP h)
      by_cases c2 : (T₁ ∩ P).Nonempty
      · refine hc (T₁ ∩ P) Finset.inter_subset_left c2
          (fun h => c1 (Finset.inter_eq_left.1 h)) (le_bot_iff.1 (h0 ▸ inf_le_inf
          (sup_le_sup Finset.inter_subset_right) (sup_le_sup fun x hx => ?_)))
        rw [Finset.sdiff_inter_self_left, Finset.mem_sdiff] at hx
        exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hx.1, hx.2⟩
      · refine side ((T₁ ∪ R) \ P) P (fun x hx => Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hx,
          fun h => c2 ⟨x, Finset.mem_inter.2 ⟨hx, h⟩⟩⟩) (Finset.sdiff_union_of_subset hP)
          Finset.sdiff_disjoint hPne ?_
        rw [inf_comm]; exact h0
    obtain ⟨x, hx⟩ := hRne
    have h4 := hmax (T₁ ∪ R) ⟨Finset.union_subset hs fun y hy =>
      (Finset.mem_sdiff.1 (hR.1 hy)).1, hne.mono Finset.subset_union_left, fun h => hR.2 fun y hy => by
        have := Finset.mem_sdiff.1 hy
        exact (Finset.mem_union.1 (h.symm ▸ this.1 : y ∈ T₁ ∪ R)).resolve_left this.2, hconn⟩
    have h5 : T₁ ⊂ T₁ ∪ R := ⟨Finset.subset_union_left, fun h =>
      hdis x hx (h (Finset.mem_union_right _ hx))⟩
    have := Finset.card_lt_card h5
    omega

/-- The exact count when the largest connected part is taken off. -/
lemma count {T T₁ : Finset C} (hs : T₁ ⊆ T) (hR : (T \ T₁).Nonempty)
    (h0 : ∀ R, R ⊂ T \ T₁ → T₁.sup W ⊓ R.sup W = ⊥) :
    finrank F (nn W T T) + finrank F ↥(T₁.sup W ⊓ (T \ T₁).sup W) = finrank F (nn W T₁ T) +
      finrank F (nn W (T \ T₁) (T \ T₁)) +
        (T \ T₁).card * finrank F ↥(T₁.sup W ⊓ (T \ T₁).sup W) ∧
    ∀ d ∈ T \ T₁, finrank F ↥(W d ⊓ (T.erase d).sup W) =
      finrank F ↥(W d ⊓ ((T \ T₁).erase d).sup W) +
        finrank F ↥(T₁.sup W ⊓ (T \ T₁).sup W) := by
  have hu := dim_sup (T₁.sup W) ((T \ T₁).sup W)
  rw [← sup_split hs] at hu
  have hd : ∀ d ∈ T \ T₁, finrank F ↥(W d ⊓ (T.erase d).sup W) =
      finrank F ↥(W d ⊓ ((T \ T₁).erase d).sup W) +
        finrank F ↥(T₁.sup W ⊓ (T \ T₁).sup W) := by
    intro d hd
    have hdT := Finset.mem_sdiff.1 hd
    have e1 := dim_sup (W d) ((T.erase d).sup W)
    have e2 := dim_sup (W d) (((T \ T₁).erase d).sup W)
    have e3 := dim_sup (T₁.sup W) (((T \ T₁).erase d).sup W)
    rw [h0 _ (Finset.erase_ssubset hd), finrank_bot] at e3
    rw [← Finset.sup_insert, Finset.insert_erase hdT.1] at e1
    rw [← Finset.sup_insert, Finset.insert_erase hd] at e2
    have e4 : T₁ ∪ (T \ T₁).erase d = T.erase d := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact ⟨fun e => hdT.2 (e ▸ h), hs h⟩
        · exact ⟨h.1, h.2.1⟩
      · intro h
        by_cases hx : x ∈ T₁
        · exact Or.inl hx
        · exact Or.inr ⟨h.1, h.2, hx⟩
    rw [← Finset.sup_union, e4] at e3
    omega
  refine ⟨?_, hd⟩
  have g1 := dim_nn (W := W) (Finset.Subset.refl T)
  have g2 := dim_nn (W := W) hs
  have g3 := dim_nn (W := W) (Finset.Subset.refl (T \ T₁))
  rw [← Finset.sum_sdiff hs, ← Finset.sum_sdiff hs, Finset.sum_congr rfl hd,
    Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at g1
  omega

/-- A connected family of `n` subspaces has a relation space of dimension at least `n - 1`. -/
lemma dim_conn {S : Finset C} (hq : ∀ T ⊆ S, ∀ R ⊆ S, T.sup W ⊓ R.sup W ≠ ⊥ →
    ¬ T.sup W ⊓ R.sup W ≤ nn W T T) : ∀ T ⊆ S, Conn W T → T.card ≤ finrank F (nn W T T) + 1 := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTS hT
    by_cases h2 : T.card ≤ 1
    · omega
    obtain ⟨T₁, hs, hne, hnT, hc, hi, h0⟩ := peel hT (by omega)
    have hR : (T \ T₁).Nonempty := by
      rw [Finset.sdiff_nonempty]; exact fun h => hnT (Finset.Subset.antisymm hs h)
    have h1 := ih T₁ ⟨hs, fun h => hnT (Finset.Subset.antisymm hs h)⟩ (hs.trans hTS) hc
    have h3 : finrank F (nn W T₁ T₁) < finrank F (nn W T₁ T) := by
      refine Submodule.finrank_lt_finrank_of_lt ⟨nn_mono Finset.Subset.rfl hs, fun h => ?_⟩
      exact hq T₁ (hs.trans hTS) (T \ T₁) (Finset.sdiff_subset.trans hTS) hi
        ((inf_le_nn hs).trans h)
    have h4 := (count hs hR h0).1
    have h5 : 1 ≤ finrank F ↥(T₁.sup W ⊓ (T \ T₁).sup W) := Submodule.one_le_finrank_iff.2 hi
    have h6 := Finset.card_sdiff_add_card_eq_card hs
    have h7 := Finset.card_pos.2 hR
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h7
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h5
    rw [hk, hj] at h4
    have : (1 + k) * (1 + j) = 1 + k + j + k * j := by ring
    rw [this] at h4
    omega

end Graphic
