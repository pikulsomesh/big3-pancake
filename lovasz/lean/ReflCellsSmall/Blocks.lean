import ReflCellsSmall.Parts

/-! The blocks with no, one or more big parts. -/

namespace ReflCellsSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ReflCells (cut star mt mem_star mem_mt)
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}
  {f : Q → Finset Q → ℕ}

/-- what a block gets from its small parts -/
noncomputable def lam (bag : P → V) (C : Finset P) (π : V → Q) (f : Q → Finset Q → ℕ) (B : Finset Q) : ℕ :=
  ∑ X ∈ B.filter (fun X => ¬ Big bag C π X), f X B
/-- the small parts with all their cells in `B` -/
noncomputable def LL (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : Finset Q :=
  (B.filter fun X => ¬ Big bag C π X).filter fun X => Li 𝓚 bag π X B
/-- the other small parts -/
noncomputable def RR (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : Finset Q :=
  (B.filter fun X => ¬ Big bag C π X).filter fun X => ¬ Li 𝓚 bag π X B
/-- the points of `LL` -/
noncomputable def AA (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : Finset P :=
  univ.filter fun p => π (bag p) ∈ LL 𝓚 bag C π B
/-- the other points of a block -/
noncomputable def SS (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : Finset P :=
  univ.filter fun p => π (bag p) ∈ B ∧ π (bag p) ∉ LL 𝓚 bag C π B
/-- incidences of a part with the cells in a block -/
noncomputable def Flg (𝓚 : Finset (Finset P)) (bag : P → V) (π : V → Q) (Y : Q) (B : Finset Q) : ℕ :=
  ∑ κ ∈ 𝓚.filter (fun κ => Cr bag π κ ∧ In bag π κ B), (κ ∩ pts bag π Y).card

lemma mem_LL {B : Finset Q} {X : Q} : X ∈ LL 𝓚 bag C π B ↔ (X ∈ B ∧ ¬ Big bag C π X) ∧ Li 𝓚 bag π X B := by
  rw [LL, mem_filter, mem_filter]
lemma mem_RR {B : Finset Q} {X : Q} : X ∈ RR 𝓚 bag C π B ↔ (X ∈ B ∧ ¬ Big bag C π X) ∧ ¬ Li 𝓚 bag π X B := by
  rw [RR, mem_filter, mem_filter]
lemma mem_AA {B : Finset Q} {p : P} : p ∈ AA 𝓚 bag C π B ↔ π (bag p) ∈ LL 𝓚 bag C π B := by simp [AA]
lemma mem_SS {B : Finset Q} {p : P} : p ∈ SS 𝓚 bag C π B ↔ π (bag p) ∈ B ∧ π (bag p) ∉ LL 𝓚 bag C π B := by simp [SS]

section
variable (H : Cx 𝓚 bag C M π 𝓒) (F : Load 𝓚 bag C π 𝓒 f)
include H

lemma Cx.card_block (B : Finset Q) : B.card = (B.filter fun X => Big bag C π X).card + (LL 𝓚 bag C π B).card +
    (RR 𝓚 bag C π B).card := by
  rw [LL, RR, add_assoc, card_filter_add_card_filter_not, card_filter_add_card_filter_not]

lemma Cx.closed {B : Finset Q} {κ : Finset P} (h : κ ∈ mt 𝓚 (AA 𝓚 bag C π B)) :
    κ ∈ 𝓚 ∧ Cr bag π κ ∧ In bag π κ B ∧ κ ⊆ AA 𝓚 bag C π B ∪ SS 𝓚 bag C π B := by
  obtain ⟨h1, p, h2, h3⟩ := mem_mt.1 h
  obtain ⟨⟨h4, h5⟩, h6⟩ := mem_LL.1 (mem_AA.1 h3)
  have h7 := h6.2 κ h1 p h2 rfl
  refine ⟨h1, H.cross h5 h1 h2 rfl, h7, fun q hq => ?_⟩
  by_cases h8 : π (bag q) ∈ LL 𝓚 bag C π B
  exacts [mem_union_left _ (mem_AA.2 h8), mem_union_right _ (mem_SS.2 ⟨h7 q hq, h8⟩)]

lemma Cx.dis (B : Finset Q) : Disjoint (AA 𝓚 bag C π B) (SS 𝓚 bag C π B) := by
  rw [disjoint_left]; intro p h1 h2
  exact (mem_SS.1 h2).2 (mem_AA.1 h1)

lemma Cx.AA_ne {B : Finset Q} (h : (LL 𝓚 bag C π B).Nonempty) : (AA 𝓚 bag C π B).Nonempty := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨p, rfl⟩ := H.pt_surj X
  exact ⟨p, mem_AA.2 hX⟩

lemma Cx.AA_card (B : Finset Q) : (LL 𝓚 bag C π B).card ≤ (AA 𝓚 bag C π B).card := by
  refine le_trans (card_le_card fun X hX => ?_) (card_image_le (f := fun p => π (bag p)))
  obtain ⟨p, rfl⟩ := H.pt_surj X
  exact mem_image.2 ⟨p, mem_AA.2 hX, rfl⟩

lemma Cx.C_AA (B : Finset Q) : ∀ c ∈ C, c ∉ AA 𝓚 bag C π B := fun c hc h =>
  (mem_LL.1 (mem_AA.1 h)).1.2 (Or.inr ⟨c, hc, rfl⟩)

/-- Three bags around a region. -/
lemma Cx.no_sep {B : Finset Q} (h0 : (LL 𝓚 bag C π B).Nonempty) (hC : ∀ c ∈ C, π (bag c) ∉ B)
    (h3 : ∑ Y ∈ B \ LL 𝓚 bag C π B, cc π Y ≤ 3) : False :=
  H.tet.sep H.bg (H.AA_ne h0) (H.dis B) (fun κ hκ => (H.closed hκ).2.2.2) (H.C_AA B)
    (fun c hc h => hC c hc (mem_SS.1 h).1)
    ((H.bags (𝓢 := B \ LL 𝓚 bag C π B) fun p hp => mem_sdiff.2 (mem_SS.1 hp)).trans h3)

include F

lemma Cx.f_le {B : Finset Q} (hB : B ∈ 𝓒) {X : Q} (hX : ¬ Big bag C π X) : f X B ≤ 2 ∧ (¬ Li 𝓚 bag π X B → f X B ≤ 1) := by
  rcases F.cs X hX B hB with h | ⟨h, h'⟩ | ⟨h, -⟩ <;> rw [h]
  · simp
  · exact ⟨le_rfl, fun h => absurd h' h⟩
  · simp

lemma Cx.lam_le {B : Finset Q} (hB : B ∈ 𝓒) : lam bag C π f B ≤ 2 * (LL 𝓚 bag C π B).card + ∑ X ∈ RR 𝓚 bag C π B, f X B ∧
    ∑ X ∈ RR 𝓚 bag C π B, f X B ≤ (RR 𝓚 bag C π B).card := by
  constructor
  · rw [lam, ← sum_filter_add_sum_filter_not _ fun X => Li 𝓚 bag π X B]
    refine Nat.add_le_add_right ?_ _
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun X hX => (H.f_le F hB (mem_LL.1 hX).1.2).1
  · rw [card_eq_sum_ones]
    exact sum_le_sum fun X hX => (H.f_le F hB (mem_RR.1 hX).1.2).2 (mem_RR.1 hX).2

/-- Two big parts. -/
lemma Cx.many {B : Finset Q} (hB : B ∈ 𝓒) (h : 2 ≤ (B.filter fun X => Big bag C π X).card) :
    lam bag C π f B ≤ 2 * wt B.card := by
  obtain ⟨h1, h2⟩ := H.lam_le F hB
  have h3 := H.card_block B
  unfold wt; omega

/-- No big part. -/
lemma Cx.none {B : Finset Q} (hB : B ∈ 𝓒) (h : B.filter (fun X => Big bag C π X) = ∅) :
    lam bag C π f B ≤ 2 * wt B.card := by
  obtain ⟨h1, h2⟩ := H.lam_le F hB
  have h3 := H.card_block B
  have h4 := H.two_le B hB
  rw [h, card_empty] at h3
  have sm : ∀ X ∈ B, ¬ Big bag C π X := fun X hX hb => by
    have : X ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨hX, hb⟩
    rw [h] at this; exact absurd this (notMem_empty _)
  have hC : ∀ c ∈ C, π (bag c) ∉ B := fun c hc h' => sm _ h' (Or.inr ⟨c, hc, rfl⟩)
  by_cases h5 : 4 ≤ (RR 𝓚 bag C π B).card
  · unfold wt; omega
  have e1 : ∀ 𝓢 ⊆ B, ∑ Y ∈ 𝓢, cc π Y = 𝓢.card := fun 𝓢 hs => by
    rw [card_eq_sum_ones]; exact sum_congr rfl fun X hX => (H.small (sm X (hs hX))).1
  rcases (LL 𝓚 bag C π B).eq_empty_or_nonempty with h6 | h6
  swap
  · exfalso
    refine H.no_sep h6 hC ?_
    rw [e1 _ sdiff_subset]
    have := card_sdiff_add_card_eq_card (fun X hX => (mem_LL.1 hX).1.1 : LL 𝓚 bag C π B ⊆ B)
    omega
  rw [h6, card_empty] at h1 h3
  by_cases h7 : B.card = 2
  swap
  · unfold wt; omega
  -- two parts: no cell
  have h8 : ∀ X ∈ RR 𝓚 bag C π B, f X B = 0 := by
    intro X hX
    obtain ⟨⟨h9, h10⟩, h11⟩ := mem_RR.1 hX
    rcases F.cs X h10 B hB with h | ⟨-, h⟩ | ⟨-, -, ⟨κ, k1, k2, k3, -⟩, -⟩
    · exact h
    · exact absurd h h11
    · exfalso
      have hκ : ∀ c ∈ C, c ∉ κ := fun c hc h => hC c hc (k3 c h)
      have h12 := H.bags (S := κ) (𝓢 := B) k3
      rw [e1 B Subset.rfl, card_image_of_injOn fun p hp q hq e => H.inj k1 hκ hp hq e, H.tet.c4 κ k1] at h12
      omega
  rw [sum_eq_zero h8] at h1
  omega

/-- One big part. -/
lemma Cx.single {B : Finset Q} (hB : B ∈ 𝓒) {Y : Q} (h : B.filter (fun X => Big bag C π X) = {Y}) :
    lam bag C π f B ≤ 2 * wt B.card ∨
    (RR 𝓚 bag C π B = ∅ ∧ (LL 𝓚 bag C π B).Nonempty ∧ lam bag C π f B ≤ 2 * wt B.card + 2) ∨
    (∃ X, RR 𝓚 bag C π B = {X} ∧ f X B = 1 ∧ (LL 𝓚 bag C π B).card ≠ 1 ∧ lam bag C π f B ≤ 2 * wt B.card + 1) := by
  obtain ⟨h1, h2⟩ := H.lam_le F hB
  have h3 := H.card_block B
  have h4 := H.two_le B hB
  rw [h, card_singleton] at h3
  by_cases h5 : lam bag C π f B ≤ 2 * wt B.card
  · exact Or.inl h5
  right
  by_cases h6 : (RR 𝓚 bag C π B).card = 0
  · left
    refine ⟨card_eq_zero.1 h6, card_pos.1 (by omega), ?_⟩
    unfold wt at *; omega
  · right
    have h7 : (RR 𝓚 bag C π B).card = 1 := by unfold wt at *; omega
    obtain ⟨X, hX⟩ := card_eq_one.1 h7
    rw [hX, sum_singleton] at h1 h2
    rw [card_singleton] at h2
    refine ⟨X, hX, ?_, ?_, ?_⟩ <;> unfold wt at * <;> omega

omit F

/-- The parts of a block with one big part. -/
lemma Cx.parts {B : Finset Q} {Y : Q} (h : B.filter (fun X => Big bag C π X) = {Y}) :
    Y ∈ B ∧ Big bag C π Y ∧ B \ LL 𝓚 bag C π B = insert Y (RR 𝓚 bag C π B) := by
  have hY : Y ∈ B.filter (fun X => Big bag C π X) := by rw [h]; simp
  refine ⟨(mem_filter.1 hY).1, (mem_filter.1 hY).2, ?_⟩
  ext X
  rw [mem_sdiff, mem_insert, mem_LL, mem_RR]
  by_cases hX : X ∈ B ∧ Big bag C π X
  · have : X ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 hX
    rw [h, mem_singleton] at this
    subst this
    simp [hX.1, hX.2]
  · constructor
    · rintro ⟨h1, h2⟩
      have h3 : ¬ Big bag C π X := fun h => hX ⟨h1, h⟩
      exact Or.inr ⟨⟨h1, h3⟩, fun h => h2 ⟨⟨h1, h3⟩, h⟩⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact absurd (mem_filter.1 hY) hX
      · exact ⟨h1.1, fun h => h2 h.2⟩

/-- The incidences of the boundary of a region. -/
lemma Cx.bdry {B : Finset Q} {𝓢 : Finset Q} (h : B \ LL 𝓚 bag C π B = 𝓢) :
    ∑ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), (κ ∩ SS 𝓚 bag C π B).card ≤
      ∑ Y ∈ 𝓢, ∑ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), (κ ∩ pts bag π Y).card := by
  rw [sum_comm]
  refine sum_le_sum fun κ _ => ?_
  refine le_trans (card_le_card fun p hp => ?_) card_biUnion_le
  obtain ⟨h1, h2⟩ := mem_inter.1 hp
  exact mem_biUnion.2 ⟨π (bag p), by rw [← h]; exact mem_sdiff.2 (mem_SS.1 h2), mem_inter.2 ⟨h1, mem_pts.2 rfl⟩⟩

lemma Cx.mt_Fl (B : Finset Q) (Y : Q) :
    ∑ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), (κ ∩ pts bag π Y).card ≤ Flg 𝓚 bag π Y B :=
  sum_le_sum_of_subset fun κ hκ => by
    obtain ⟨h1, h2, h3, -⟩ := H.closed hκ
    exact mem_filter.2 ⟨h1, h2, h3⟩

lemma Cx.Fl_ge {B : Finset Q} {κ : Finset P} (h : κ ∈ 𝓚) (h1 : Cr bag π κ) (h2 : In bag π κ B) (Y : Q) :
    (κ ∩ pts bag π Y).card ≤ Flg 𝓚 bag π Y B :=
  single_le_sum (f := fun κ : Finset P => (κ ∩ pts bag π Y).card) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨h, h1, h2⟩)

end

end ReflCellsSmall
