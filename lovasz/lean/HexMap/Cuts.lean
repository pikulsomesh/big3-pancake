import HexMap.Space

/-! Edge cuts. A set of vertices is a set `A` of darts closed under `τ`; the edges leaving it are the
`g ∈ A` with `α g ∉ A`. -/

set_option linter.unusedSectionVars false

namespace HexMap

universe u
variable {G : Type u} [DecidableEq G]

/-- The image under a permutation. -/
def tr (d : Equiv.Perm G) (A : Finset G) : Finset G := A.image d

lemma mem_tr {d : Equiv.Perm G} {g : G} {A : Finset G} : g ∈ tr d A ↔ d.symm g ∈ A := by
  simp only [tr, Finset.mem_image]
  exact ⟨by rintro ⟨h, hh, rfl⟩; simpa using hh, fun h => ⟨_, h, by simp⟩⟩

lemma card_tr (d : Equiv.Perm G) (A : Finset G) : (tr d A).card = A.card :=
  Finset.card_image_of_injective _ d.injective

/-- Automorphisms. -/
def Aut (H : Zig G) (d : Equiv.Perm G) : Prop :=
  (∀ h, d (H.α h) = H.α (d h)) ∧ ∀ h, d (H.τ h) = H.τ (d h)

variable {H : Zig G}

lemma Aut.symm {d : Equiv.Perm G} (h : Aut H d) : Aut H d.symm :=
  ⟨fun g => by rw [Equiv.symm_apply_eq, h.1, Equiv.apply_symm_apply],
    fun g => by rw [Equiv.symm_apply_eq, h.2, Equiv.apply_symm_apply]⟩

lemma tr_TC {d : Equiv.Perm G} (hd : Aut H d) {A : Finset G} (h : TC H A) : TC H (tr d A) := by
  intro g hg
  rw [mem_tr] at hg ⊢
  rw [hd.symm.2]; exact h _ hg

lemma cut_tr {d : Equiv.Perm G} (hd : Aut H d) (V A : Finset G) (hV : tr d V = V) :
    cut H V (tr d A) = tr d (cut H V A) := by
  ext g
  have : H.α g ∈ V ↔ d.symm (H.α g) ∈ V := by rw [← mem_tr, hV]
  simp only [mem_cut, mem_tr, hd.symm.1, this]

lemma cut_inter_union (V A B : Finset G) :
    (cut H V (A ∩ B)).card + (cut H V (A ∪ B)).card ≤ (cut H V A).card + (cut H V B).card := by
  have e : ∀ X, X ⊆ A ∪ B → (cut H V X).card
      = ∑ g ∈ A ∪ B, if g ∈ X ∧ (H.α g) ∈ V ∧ (H.α g) ∉ X then 1 else 0 := by
    intro X hX
    rw [← Finset.card_filter]
    congr 1
    ext g
    simp only [mem_cut, Finset.mem_filter]
    exact ⟨fun h => ⟨hX h.1, h⟩, fun h => h.2⟩
  rw [e _ (Finset.inter_subset_left.trans Finset.subset_union_left), e _ subset_rfl,
    e _ Finset.subset_union_left, e _ Finset.subset_union_right, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  simp only [Finset.mem_inter, Finset.mem_union]
  by_cases h1 : g ∈ A <;> by_cases h2 : g ∈ B <;> by_cases h3 : (H.α g) ∈ A <;>
    by_cases h4 : (H.α g) ∈ B <;> by_cases h5 : (H.α g) ∈ V <;> simp [h1, h2, h3, h4, h5]

namespace Zig
variable (H)
include H

variable [Fintype G]

lemma card_three {A : Finset G} (h : TC H A) : 3 ∣ A.card := ⟨_, (H.finrank_hexf h).symm⟩


/-- A set whose translates agree or are disjoint has many leaving edges. -/
lemma cut_block {A : Finset G} (h : TC H A) (hA : A ≠ Finset.univ)
    (hb : ∀ d, Aut H d → (A ∩ tr d A).Nonempty → tr d A = A) :
    (cut H Finset.univ A).card = A.card := by
  congr 1
  refine Finset.filter_true_of_mem fun g hg => ⟨Finset.mem_univ _, fun hga => hA ?_⟩
  have key : ∀ y ∈ A, H.α y ∈ A := by
    intro y hy
    obtain ⟨f, hf, h1⟩ := H.trans g y
    have hf : Aut H f := hf
    have h2 : tr f A = A := by
      rcases h1 with h1 | h1
      · exact hb f hf ⟨y, Finset.mem_inter.2 ⟨hy, by rw [mem_tr, ← h1]; simpa using hg⟩⟩
      · exact hb f hf ⟨y, Finset.mem_inter.2 ⟨hy, by rw [mem_tr, ← h1]; simpa using hga⟩⟩
    have h3 : ∀ z ∈ A, f z ∈ A := fun z hz => by rw [← h2, mem_tr]; simpa using hz
    rcases h1 with h1 | h1
    · rw [← h1, ← hf.1]; exact h3 _ hga
    · rw [← h1, ← hf.1, H.aa]; exact h3 _ hg
  rw [Finset.eq_univ_iff_forall]
  exact H.univ (A := (A : Set G)) ⟨g, hg⟩ key h

lemma cut_compl (A : Finset G) :
    (cut H Finset.univ Aᶜ).card = (cut H Finset.univ A).card := by
  refine Finset.card_bij (fun g _ => (H.α g)) ?_ (fun g _ g' _ h => H.a_inj h) ?_
  · intro g hg
    simp only [mem_cut, Finset.mem_compl, not_not, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨hg.2, by rw [H.aa]; exact hg.1⟩
  · intro g hg
    simp only [mem_cut, Finset.mem_univ, true_and] at hg
    exact ⟨(H.α g), by
      simp only [mem_cut, Finset.mem_compl, not_not, H.aa, Finset.mem_univ, true_and]
      exact ⟨hg.2, hg.1⟩, H.aa g⟩

/-- `|A|` and the number of leaving edges have the same parity. -/
lemma cut_parity (A : Finset G) : 2 ∣ A.card + (cut H Finset.univ A).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := A)
    (fun g => (H.α g) ∈ Finset.univ ∧ (H.α g) ∉ A)
  have h2 : 2 ∣ (A.filter (fun g => ¬ ((H.α g) ∈ Finset.univ ∧ (H.α g) ∉ A))).card := by
    refine even_of_invol _ (fun g => (H.α g)) ?_ (fun g _ => H.aa g) (fun g _ h => H.a1 g h)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, H.aa] at hg ⊢
      exact ⟨hg.2, hg.1⟩
  change (cut H Finset.univ A).card + _ = _ at h1
  omega

lemma cut_diff (A B : Finset G) :
    (cut H Finset.univ (A \ B)).card + (cut H Finset.univ (B \ A)).card
      ≤ (cut H Finset.univ A).card + (cut H Finset.univ B).card := by
  have h := cut_inter_union (H := H) Finset.univ A Bᶜ
  have e : A ∪ Bᶜ = (B \ A)ᶜ := by ext g; simp; tauto
  rw [e, H.cut_compl, H.cut_compl, ← Finset.sdiff_eq_inter_compl] at h
  exact h

omit H in
lemma tr_univ (d : Equiv.Perm G) : tr d (Finset.univ : Finset G) = Finset.univ := by
  ext g; simp [mem_tr]

omit H in
lemma union_ne {A : Finset G} {d : Equiv.Perm G} (h2 : 2 * A.card ≤ Fintype.card G)
    (hne : (A ∩ tr d A).Nonempty) : A ∪ tr d A ≠ Finset.univ := by
  intro h
  have h3 := Finset.card_union_add_card_inter A (tr d A)
  rw [h, card_tr, Finset.card_univ] at h3
  have := hne.card_pos
  omega

omit H [Fintype G] in
lemma inter_lt {A : Finset G} {d : Equiv.Perm G} (hne : tr d A ≠ A) : (A ∩ tr d A).card < A.card := by
  apply Finset.card_lt_card
  refine (Finset.inter_subset_left).ssubset_of_ne fun h => hne ?_
  have h1 : A ⊆ tr d A := Finset.inter_eq_left.1 h
  exact (Finset.eq_of_subset_of_card_le h1 (card_tr d A).le).symm

/-- A set of the given kind with the fewest leaving edges, and then of least size. -/
lemma exists_least (P : Finset G → Prop) {A₀ : Finset G} (h₀ : P A₀) : ∃ A, P A ∧
    (cut H Finset.univ A).card ≤ (cut H Finset.univ A₀).card ∧
    ∀ B, P B → (cut H Finset.univ A).card ≤ (cut H Finset.univ B).card ∧
      ((cut H Finset.univ B).card ≤ (cut H Finset.univ A).card → A.card ≤ B.card) := by
  classical
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P)
    (fun B => (cut H Finset.univ B).card * (Fintype.card G + 1) + B.card) ⟨A₀, by simpa using h₀⟩
  have hcard : ∀ B : Finset G, B.card ≤ Fintype.card G := fun B => Finset.card_le_univ B
  have key : ∀ B, P B → (cut H Finset.univ A).card ≤ (cut H Finset.univ B).card := by
    intro B hB
    have h1 := hmin B (by simpa using hB)
    by_contra hlt
    have h2 : ((cut H Finset.univ B).card + 1) * (Fintype.card G + 1)
        ≤ (cut H Finset.univ A).card * (Fintype.card G + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3 := hcard B
    rw [add_mul, one_mul] at h2
    omega
  refine ⟨A, by simpa using hA, key _ h₀, fun B hB => ⟨key B hB, fun h => ?_⟩⟩
  have h1 := hmin B (by simpa using hB)
  rw [le_antisymm (key B hB) h] at h1
  omega

lemma cut3 {A : Finset G} (h : TC H A) (hne : A.Nonempty) (hA : A ≠ Finset.univ) :
    3 ≤ (cut H Finset.univ A).card := by
  obtain ⟨A, ⟨h, hne, hA⟩, hle, hmin⟩ := exists_least (H := H)
    (fun A => TC H A ∧ A.Nonempty ∧ A ≠ Finset.univ) ⟨h, hne, hA⟩
  refine le_trans ?_ hle
  have hc : TC H Aᶜ := fun g hg => by
    rw [Finset.mem_compl] at hg ⊢; exact fun hh => hg ((H.TC_iff h).1 hh)
  have h2 : 2 * A.card ≤ Fintype.card G := by
    have h3 := (hmin Aᶜ ⟨hc, by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hA (by simpa using h), by
      intro h; exact hne.ne_empty (by simpa using h)⟩).2 (H.cut_compl A).le
    have := Finset.card_compl_add_card A
    omega
  have hb : ∀ d, Aut H d → (A ∩ tr d A).Nonempty → tr d A = A := by
    intro d hau hd
    by_contra hn
    have hu := union_ne h2 hd
    have hlt := inter_lt hn
    have hT := tr_TC hau h
    have h3 := cut_inter_union (H := H) Finset.univ A (tr d A)
    rw [cut_tr hau _ A (tr_univ d), card_tr] at h3
    have h4 := (hmin _ ⟨h.union hT, hne.mono Finset.subset_union_left, hu⟩).1
    have h5 := (hmin _ ⟨h.inter hT, hd, fun h => by
      rw [h, Finset.card_univ] at hlt
      exact absurd (Finset.card_le_univ A) (not_le.2 hlt)⟩).2
    omega
  rw [H.cut_block h hA hb]
  exact Nat.le_of_dvd hne.card_pos (H.card_three h)

lemma cut4 {A : Finset G} (h : TC H A) (h6 : 6 ≤ A.card) (h6' : A.card + 6 ≤ Fintype.card G) :
    4 ≤ (cut H Finset.univ A).card := by
  have big : ∀ B : Finset G, B.card < Fintype.card G → B ≠ Finset.univ := fun B hB h => by
    rw [h, Finset.card_univ] at hB; omega
  obtain ⟨A, ⟨h, h6, h6'⟩, hle, hmin⟩ := exists_least (H := H)
    (fun A => TC H A ∧ 6 ≤ A.card ∧ A.card + 6 ≤ Fintype.card G) ⟨h, h6, h6'⟩
  refine le_trans ?_ hle
  by_contra hlt
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hc3 := H.cut3 h hne (big A (by omega))
  have hc : TC H Aᶜ := fun g hg => by
    rw [Finset.mem_compl] at hg ⊢; exact fun hh => hg ((H.TC_iff h).1 hh)
  have h2 : 2 * A.card ≤ Fintype.card G := by
    have h4 := Finset.card_compl_add_card A
    have h3 := (hmin Aᶜ ⟨hc, by omega, by omega⟩).2 (H.cut_compl A).le
    omega
  have hb : ∀ d, Aut H d → (A ∩ tr d A).Nonempty → tr d A = A := by
    intro d hau hd
    by_contra hn
    have hu := union_ne h2 hd
    have hl := inter_lt hn
    have hT := tr_TC hau h
    have h3 := cut_inter_union (H := H) Finset.univ A (tr d A)
    rw [cut_tr hau _ A (tr_univ d), card_tr] at h3
    have h4 := H.cut3 (h.union hT) (hne.mono Finset.subset_union_left) hu
    have h5 := H.cut3 (h.inter hT) hd (big _ (by omega))
    have h7 : (A ∩ tr d A).card < 6 := by
      by_contra h8
      have := (hmin _ ⟨h.inter hT, by omega, by omega⟩).2 (by omega)
      omega
    have h8 := H.card_three (h.inter hT)
    have h9 := hd.card_pos
    have h10 : (A \ tr d A).card + (A ∩ tr d A).card = A.card := Finset.card_sdiff_add_card_inter _ _
    have h11 : (tr d A \ A).card + (tr d A ∩ A).card = (tr d A).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm, card_tr] at h11
    have p0 := H.cut_parity A
    have p1 := H.cut_parity (A \ tr d A)
    have p2 := H.cut_parity (tr d A \ A)
    have q1 := H.cut3 (TC.sdiff H h hT) (Finset.card_pos.1 (by omega)) (big _ (by omega))
    have q2 := H.cut3 (TC.sdiff H hT h) (Finset.card_pos.1 (by omega)) (big _ (by omega))
    have q3 := H.cut_diff A (tr d A)
    rw [cut_tr hau _ A (tr_univ d), card_tr] at q3
    omega
  have := H.cut_block h (big A (by omega)) hb
  omega

lemma cut_remove {A X : Finset G} (hA : A ⊆ H.V) (hX : X ⊆ A) (h0 : (cut H H.V X).card = 0) :
    cut H H.V (A \ X) = cut H H.V A := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
  ext g
  simp only [mem_cut, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h3, fun h5 => ?_⟩
    have h6 : (H.α g) ∈ X := by by_contra h6; exact h4 ⟨h5, h6⟩
    exact h0 (H.α g) (mem_cut.2 ⟨h6, by rw [H.aa]; exact hA h1, by rw [H.aa]; exact h2⟩)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun h4 => h0 g (mem_cut.2 ⟨h4, h2, fun h5 => h3 (hX h5)⟩)⟩, h2, fun h4 => h3 h4.1⟩

lemma cut_compl_V {A : Finset G} (hA : A ⊆ H.V) :
    (cut H H.V (H.V \ A)).card = (cut H H.V A).card := by
  refine Finset.card_bij (fun g _ => (H.α g)) ?_ (fun g _ g' _ h => H.a_inj h) ?_
  · intro g hg
    simp only [mem_cut, Finset.mem_sdiff, not_and, not_not] at hg ⊢
    exact ⟨hg.2.2 hg.2.1, by rw [H.aa]; exact hg.1⟩
  · intro g hg
    simp only [mem_cut] at hg
    exact ⟨(H.α g), by
      simp only [mem_cut, Finset.mem_sdiff, not_and, not_not, H.aa]
      exact ⟨hg.2, hA hg.1, fun _ => hg.1⟩, H.aa g⟩

lemma cut_diff_V {A B : Finset G} (hA : A ⊆ H.V) (hB : B ⊆ H.V) :
    (cut H H.V (A \ B)).card + (cut H H.V (B \ A)).card
      ≤ (cut H H.V A).card + (cut H H.V B).card := by
  have h := cut_inter_union (H := H) H.V A (H.V \ B)
  have e : A ∪ (H.V \ B) = H.V \ (B \ A) := by
    ext g
    have := @hA g
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have e' : A ∩ (H.V \ B) = A \ B := by
    ext g
    have := @hA g
    simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [e, e', H.cut_compl_V hB, H.cut_compl_V (Finset.sdiff_subset.trans hB)] at h
  exact h

end Zig
end HexMap
