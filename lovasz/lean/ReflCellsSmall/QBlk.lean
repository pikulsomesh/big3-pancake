import ReflCellsSmall.QPts

/-! What a block loses, for points in `g ≥ 5` cells. -/

namespace ReflCellsSmall.Q

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- the cells in a block -/
noncomputable def KB (𝓚 : Finset (Finset P)) (bag : P → V) (π : V → Q) (B : Finset Q) : Finset (Finset P) :=
  𝓚.filter fun κ => Cr bag π κ ∧ In bag π κ B
/-- the small parts of a block -/
noncomputable def Sm (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : Finset Q := B.filter fun X => ¬ Big bag C π X
/-- the points of the small parts of a block -/
noncomputable def Wp (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : Finset P :=
  univ.filter fun p => π (bag p) ∈ Sm bag C π B
/-- what a block gets from its small parts -/
noncomputable def lag (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : ℕ :=
  ∑ X ∈ Sm bag C π B, (3 - (pts bag π X).card) * Flg 𝓚 bag π X B
/-- incidences of small parts with the cells in a block -/
noncomputable def Ph (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : ℕ :=
  ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card

lemma mem_KB {B : Finset Q} {κ : Finset P} : κ ∈ KB 𝓚 bag π B ↔ κ ∈ 𝓚 ∧ Cr bag π κ ∧ In bag π κ B := by simp [KB]
lemma KB_sub (B : Finset Q) : KB 𝓚 bag π B ⊆ 𝓚 := filter_subset _ _
lemma mem_Sm {B : Finset Q} {X : Q} : X ∈ Sm bag C π B ↔ X ∈ B ∧ ¬ Big bag C π X := by simp [Sm]
lemma mem_Wp {B : Finset Q} {p : P} : p ∈ Wp bag C π B ↔ π (bag p) ∈ B ∧ ¬ Big bag C π (π (bag p)) := by
  simp [Wp, mem_Sm]

section
variable (H : Cy g 𝓚 bag C M π 𝓒)
include H

lemma Cy.split (B : Finset Q) (T : Finset P) : (T ∩ Wp bag C π B).card = ∑ X ∈ Sm bag C π B, (T ∩ pts bag π X).card := by
  have h : ∀ p ∈ T ∩ Wp bag C π B, π (bag p) ∈ Sm bag C π B := fun p hp => (mem_filter.1 (mem_inter.1 hp).2).2
  rw [card_eq_sum_card_fiberwise (f := fun p => π (bag p)) (t := Sm bag C π B) fun p hp => mem_coe.2 (h p (mem_coe.1 hp))]
  refine sum_congr rfl fun X hX => ?_
  congr 1; ext p
  simp only [mem_filter, mem_inter, mem_pts, Wp, mem_univ, true_and]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hX⟩, h.2⟩⟩

lemma Cy.W_card (B : Finset Q) : (Wp bag C π B).card = ∑ X ∈ Sm bag C π B, (pts bag π X).card := by
  have := H.split B univ
  simpa using this

lemma Cy.pts_pos (X : Q) : 1 ≤ (pts bag π X).card := by
  obtain ⟨p, hp⟩ := H.pt_surj X
  exact card_pos.2 ⟨p, mem_pts.2 hp⟩

lemma Cy.W_ge (B : Finset Q) : (Sm bag C π B).card ≤ (Wp bag C π B).card := by
  rw [H.W_card, card_eq_sum_ones]
  exact sum_le_sum fun X _ => H.pts_pos X

lemma Cy.Ph_eq (B : Finset Q) : Ph 𝓚 bag C π B = ∑ X ∈ Sm bag C π B, Flg 𝓚 bag π X B := by
  unfold Ph Flg
  rw [sum_congr rfl fun κ _ => H.split B κ, sum_comm]
  rfl

lemma Cy.Fl_le (X : Q) (B : Finset Q) : Flg 𝓚 bag π X B ≤ g * (pts bag π X).card := by
  rw [← H.tet.sum_card]
  exact sum_le_sum_of_subset (filter_subset _ _)

lemma Cy.out (B : Finset Q) : ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card + Ph 𝓚 bag C π B = g * (Wp bag C π B).card := by
  rw [← H.tet.sum_card, Ph, sum_sdiff (KB_sub B)]

lemma Cy.lag_le (B : Finset Q) : lag 𝓚 bag C π B ≤ 2 * Ph 𝓚 bag C π B ∧
    lag 𝓚 bag C π B + g * (Wp bag C π B).card ≤ 2 * g * (Sm bag C π B).card + Ph 𝓚 bag C π B := by
  rw [H.Ph_eq, H.W_card, lag]
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun X _ => Nat.mul_le_mul_right _ ?_
    have := H.pts_pos X
    omega
  · rw [mul_sum, ← sum_add_distrib, mul_comm (2 * g), ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun X hX => ?_
    have h1 := H.pts_pos X
    have h2 := (H.small_pts (mem_Sm.1 hX).2).1
    have h3 := H.Fl_le X B
    generalize (pts bag π X).card = a at *
    obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
    all_goals omega

/-- Points with a cell that is not in the block. -/
lemma Cy.esc {B : Finset Q} {T : Finset P} (hT : ∀ p ∈ T, ∃ κ ∈ 𝓚, p ∈ κ ∧ κ ∉ KB 𝓚 bag π B) :
    (T ∩ Wp bag C π B).card + Ph 𝓚 bag C π B ≤ g * (Wp bag C π B).card := by
  rw [← H.out B]
  refine Nat.add_le_add_right ?_ _
  refine le_trans (card_le_card fun p hp => ?_) card_biUnion_le
  obtain ⟨h1, h2⟩ := mem_inter.1 hp
  obtain ⟨κ, h3, h4, h5⟩ := hT p h1
  exact mem_biUnion.2 ⟨κ, mem_sdiff.2 ⟨h3, h5⟩, mem_inter.2 ⟨h4, h2⟩⟩

/-- Many points have a cell with a point of `C`. -/
lemma Cy.stars {B : Finset Q} (hC : ∀ c ∈ C, π (bag c) ∉ B) :
    ∃ T : Finset P, 6 * g ≤ T.card + 2 ∧ ∀ p ∈ T, ∃ κ ∈ 𝓚, p ∈ κ ∧ κ ∉ KB 𝓚 bag π B := by
  obtain ⟨c, hc, c', hc', hne, κ, h1, h2, h3⟩ := H.bg.adj
  obtain ⟨T, h4, h5⟩ := H.tet.two_stars hne h1 h2 h3
  refine ⟨T, h4, fun p hp => ?_⟩
  obtain ⟨κ, a1, a2, a3⟩ := h5 p hp
  refine ⟨κ, a1, a2, fun h => ?_⟩
  obtain ⟨-, -, h⟩ := mem_KB.1 h
  rcases a3 with a3 | a3
  exacts [hC c hc (h c a3), hC c' hc' (h c' a3)]

lemma Cy.small_out {B : Finset Q} (hC : ∀ c ∈ C, π (bag c) ∉ B) (h : (Wp bag C π B)ᶜ.card ≤ 5) :
    6 * g + Ph 𝓚 bag C π B ≤ g * (Wp bag C π B).card + 7 := by
  obtain ⟨T, h1, h2⟩ := H.stars hC
  have h3 := H.esc (C := C) h2
  have h4 := card_sdiff_add_card_inter T (Wp bag C π B)
  have h6 : T \ Wp bag C π B ⊆ (Wp bag C π B)ᶜ := fun p hp => mem_compl.2 (mem_sdiff.1 hp).2
  have h5 := (card_le_card h6).trans h
  omega

/-- The cut of the points of the small parts. -/
lemma Cy.cutW (B : Finset Q) : cut 𝓚 (Wp bag C π B) ≤ 3 * ∑ κ ∈ KB 𝓚 bag π B, (4 - (κ ∩ Wp bag C π B).card) +
    3 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
  rw [cut, ← sum_sdiff (KB_sub (bag := bag) (π := π) B), add_comm, mul_sum, mul_sum]
  refine Nat.add_le_add (sum_le_sum fun κ hκ => ?_) (sum_le_sum fun κ hκ => ?_)
  · have := (card_le_card (inter_subset_left : κ ∩ Wp bag C π B ⊆ κ)).trans_eq (H.tet.c4 κ (KB_sub B hκ))
    generalize (κ ∩ Wp bag C π B).card = x at *
    interval_cases x <;> omega
  · have := (card_le_card (inter_subset_left : κ ∩ Wp bag C π B ⊆ κ)).trans_eq (H.tet.c4 κ (mem_sdiff.1 hκ).1)
    generalize (κ ∩ Wp bag C π B).card = x at *
    interval_cases x <;> omega

lemma Cy.many {B : Finset Q} (h : 2 ≤ (B.filter fun X => Big bag C π X).card) :
    lag 𝓚 bag C π B ≤ 2 * g * wt B.card := by
  have h1 := (H.lag_le B).2
  have h2 := H.out (C := C) B
  have h3 : (B.filter fun X => Big bag C π X).card + (Sm bag C π B).card = B.card := card_filter_add_card_filter_not _
  have h4 : 2 * g * (Sm bag C π B).card ≤ 2 * g * wt B.card := Nat.mul_le_mul_left _ (by unfold wt; omega)
  omega

/-- No big part. -/
lemma Cy.none {B : Finset Q} (hB : B ∈ 𝓒) (h : B.filter (fun X => Big bag C π X) = ∅) :
    lag 𝓚 bag C π B ≤ 2 * g * wt B.card := by
  have g5 := H.g5
  obtain ⟨h1, h2⟩ := H.lag_le B
  have h3 : (B.filter fun X => Big bag C π X).card + (Sm bag C π B).card = B.card := card_filter_add_card_filter_not _
  have h4 := H.two_le B hB
  rw [h, card_empty, zero_add] at h3
  have sm : ∀ X ∈ B, ¬ Big bag C π X := fun X hX hb => by
    have : X ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨hX, hb⟩
    rw [h] at this; exact absurd this (notMem_empty _)
  have hC : ∀ c ∈ C, π (bag c) ∉ B := fun c hc h' => sm _ h' (Or.inr ⟨c, hc, rfl⟩)
  have sub : ∀ κ ∈ KB 𝓚 bag π B, κ ∩ Wp bag C π B = κ := fun κ hκ => by
    refine inter_eq_left.2 fun p hp => ?_
    have := (mem_KB.1 hκ).2.2 p hp
    exact mem_Wp.2 ⟨this, sm _ this⟩
  have hPh : Ph 𝓚 bag C π B = 4 * (KB 𝓚 bag π B).card := by
    rw [Ph, sum_congr rfl fun κ hκ => by rw [sub κ hκ, H.tet.c4 κ (KB_sub B hκ)], sum_const, smul_eq_mul, mul_comm]
  by_contra hcon
  push Not at hcon
  have h5 : 2 * g * (Sm bag C π B).card ≤ 2 * g * wt B.card + 4 * g := by
    calc _ ≤ 2 * g * (wt B.card + 2) := Nat.mul_le_mul_left _ (by unfold wt; omega)
      _ = _ := by ring
  by_cases h6 : (Wp bag C π B).card ≤ 5
  · have h7 := H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)
    rw [sum_congr rfl fun κ hκ => by rw [sub κ hκ, H.tet.c4 κ (KB_sub B hκ)], sum_const, smul_eq_mul] at h7
    have h8 : (Wp bag C π B).card * ((Wp bag C π B).card - 1) ≤ 5 * 4 := Nat.mul_le_mul h6 (by omega)
    rcases (KB 𝓚 bag π B).eq_empty_or_nonempty with h9 | ⟨κ, hκ⟩
    · rw [h9, card_empty] at hPh; omega
    obtain ⟨k1, k2, k3⟩ := mem_KB.1 hκ
    have h10 : 4 ≤ (Sm bag C π B).card := by
      rw [← H.tet.c4 κ k1, ← sub κ hκ, H.split, card_eq_sum_ones]
      refine sum_le_sum fun X hX => ?_
      rw [← (H.small (mem_Sm.1 hX).2).1]
      exact H.inj_card k1 (fun c hc h => hC c hc (k3 c h)) X
    have h11 : 2 * g * 2 ≤ 2 * g * wt B.card := Nat.mul_le_mul_left _ (by unfold wt; omega)
    omega
  · have h7 := H.out (C := C) B
    by_cases h8 : (Wp bag C π B)ᶜ.card ≤ 5
    · have := H.small_out hC h8
      omega
    · have h9 := H.tet.cut6 (Wp bag C π B) (by omega) (by omega)
      have h10 := H.cutW (C := C) B
      rw [sum_congr rfl fun κ hκ => by rw [sub κ hκ, H.tet.c4 κ (KB_sub B hκ)], Nat.sub_self, sum_const_zero] at h10
      omega

end

/-! ### One big part -/

section
variable (H : Cy g 𝓚 bag C M π 𝓒) {Y : Q} {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y)
include H hB

lemma Cy.DDB : B ∈ 𝓒 ∧ Y ∈ B ∧ Big bag C π Y ∧ ∀ X ∈ B, X ∉ Sm bag C π B → X = Y := by
  obtain ⟨h1, h2⟩ := mem_DD.1 hB
  have hY : Y ∈ B.filter (fun X => Big bag C π X) := by rw [h2]; simp
  refine ⟨h1, (mem_filter.1 hY).1, (mem_filter.1 hY).2, fun X hX h => ?_⟩
  have : X ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨hX, by_contra fun h' => h (mem_Sm.2 ⟨hX, h'⟩)⟩
  rw [h2, mem_singleton] at this
  exact this

lemma Cy.sumY {κ : Finset P} (hκ : κ ∈ KB 𝓚 bag π B) : (κ ∩ Wp bag C π B).card + (κ ∩ pts bag π Y).card = 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := H.DDB hB
  obtain ⟨k1, k2, k3⟩ := mem_KB.1 hκ
  rw [← H.tet.c4 κ k1, ← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [mem_union, mem_inter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      by_cases h : π (bag p) ∈ Sm bag C π B
      · exact Or.inl ⟨hp, mem_filter.2 ⟨mem_univ _, h⟩⟩
      · exact Or.inr ⟨hp, mem_pts.2 (h4 _ (k3 p hp) h)⟩
  · rw [disjoint_left]
    intro p h h'
    have h5 := (mem_Wp.1 (mem_inter.1 h).2).2
    rw [mem_pts.1 (mem_inter.1 h').2] at h5
    exact h5 h3

lemma Cy.FlY : Flg 𝓚 bag π Y B = ∑ κ ∈ KB 𝓚 bag π B, (4 - (κ ∩ Wp bag C π B).card) ∧
    Flg 𝓚 bag π Y B + Ph 𝓚 bag C π B = 4 * (KB 𝓚 bag π B).card := by
  constructor
  · exact sum_congr rfl fun κ hκ => by have := H.sumY hB hκ; omega
  · rw [mul_comm, ← smul_eq_mul, ← sum_const, Ph, ← sum_congr rfl fun κ hκ => H.sumY hB hκ, sum_add_distrib, add_comm]
    rfl

/-- **The loss** of a block with one big part. -/
lemma Cy.loss {δ : ℕ} (hδ : δ = lag 𝓚 bag C π B - 2 * g * wt B.card) (h0 : 0 < δ) :
    δ ≤ 2 * g ∧ δ ≤ 2 * Ph 𝓚 bag C π B ∧ δ + g * (Wp bag C π B).card ≤ 2 * g + Ph 𝓚 bag C π B ∧
    ((Sm bag C π B).card = 1 ∧ δ = lag 𝓚 bag C π B ∨ 3 ≤ (Wp bag C π B).card) := by
  obtain ⟨h1, h2⟩ := H.lag_le B
  have h3 : (B.filter fun X => Big bag C π X).card + (Sm bag C π B).card = B.card := card_filter_add_card_filter_not _
  have h4 := H.two_le B (H.DDB hB).1
  rw [(mem_DD.1 hB).2, card_singleton] at h3
  have h6 := H.out (C := C) B
  have h7 : wt B.card + 1 = (Sm bag C π B).card := by
    by_contra h
    have : 2 * g * (Sm bag C π B).card ≤ 2 * g * wt B.card := Nat.mul_le_mul_left _ (by unfold wt at *; omega)
    omega
  have h8 : 2 * g * (Sm bag C π B).card = 2 * g * wt B.card + 2 * g := by rw [← h7]; ring
  have h9 := H.W_ge B
  refine ⟨by omega, by omega, by omega, ?_⟩
  by_cases h10 : (Sm bag C π B).card = 1
  · left
    have : wt B.card = 0 := by omega
    rw [this, mul_zero, Nat.sub_zero] at hδ
    exact ⟨h10, hδ⟩
  · right; unfold wt at h7; omega

/-- At least three points: what the big part pays. -/
lemma Cy.pays {δ : ℕ} (h2 : δ + g * (Wp bag C π B).card ≤ 2 * g + Ph 𝓚 bag C π B) (h0 : 0 < δ)
    (h3 : 3 ≤ (Wp bag C π B).card) :
    3 * g + 3 * δ ≤ Flg 𝓚 bag π Y B + 12 ∨ 4 * g + δ ≤ Flg 𝓚 bag π Y B + 8 ∨
    (6 ≤ (Wp bag C π B).card ∧ (Wp bag C π B)ᶜ.card ≤ 5) := by
  have g5 := H.g5
  obtain ⟨f1, f2⟩ := H.FlY hB
  by_cases h6 : (Wp bag C π B).card ≤ 5
  · left
    have h7 := H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)
    have h7' := H.tet.pairs5 (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)
    have h8 : 3 * Ph 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B +
        2 * ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card * ((κ ∩ Wp bag C π B).card - 1) := by
      rw [f1, Ph, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun κ hκ => ?_
      have := (card_le_card (inter_subset_left : κ ∩ Wp bag C π B ⊆ κ)).trans_eq (H.tet.c4 κ (KB_sub B hκ))
      generalize (κ ∩ Wp bag C π B).card = x at *
      interval_cases x <;> omega
    generalize (Wp bag C π B).card = s at *
    interval_cases s
    · clear h7'; omega
    · clear h7'; omega
    · have := h7' rfl; omega
  · right
    by_cases h7 : (Wp bag C π B)ᶜ.card ≤ 5
    · exact Or.inr ⟨by omega, h7⟩
    left
    have h9 := H.tet.cut6 (Wp bag C π B) (by omega) (by omega)
    have h10 := H.cutW (C := C) B
    have h11 := H.out (C := C) B
    rw [← f1] at h10
    omega

/-- One small part. -/
lemma Cy.one_part (h1 : (Sm bag C π B).card = 1) : ∃ X, X ≠ Y ∧ B = {Y, X} ∧ ¬ Big bag C π X ∧ Wp bag C π B = pts bag π X ∧
    lag 𝓚 bag C π B = (3 - (pts bag π X).card) * Ph 𝓚 bag C π B := by
  obtain ⟨d1, d2, d3, d4⟩ := H.DDB hB
  obtain ⟨X, hX⟩ := card_eq_one.1 h1
  have hXS : X ∈ Sm bag C π B := by rw [hX]; simp
  obtain ⟨x1, x2⟩ := mem_Sm.1 hXS
  refine ⟨X, fun h => x2 (h ▸ d3), ?_, x2, ?_, ?_⟩
  · ext Z
    rw [mem_insert, mem_singleton]
    constructor
    · intro hZ
      by_cases h : Z ∈ Sm bag C π B
      · rw [hX, mem_singleton] at h; exact Or.inr h
      · exact Or.inl (d4 Z hZ h)
    · rintro (rfl | rfl) <;> assumption
  · ext p; simp [Wp, hX, mem_pts]
  · rw [lag, H.Ph_eq, hX, sum_singleton, sum_singleton]

/-- The cells of a block with one small part. -/
lemma Cy.cross_one {X : Q} (hX : Wp bag C π B = pts bag π X) {κ : Finset P} (hκ : κ ∈ KB 𝓚 bag π B) :
    1 ≤ (κ ∩ Wp bag C π B).card := by
  have h1 := H.sumY hB hκ
  obtain ⟨k1, ⟨p, hp, q, hq, hne⟩, k3⟩ := mem_KB.1 hκ
  by_contra h
  have h2 : κ ∩ pts bag π Y = κ := eq_of_subset_of_card_le inter_subset_left (by rw [H.tet.c4 κ k1]; omega)
  have h3 : ∀ p ∈ κ, π (bag p) = Y := fun p hp => mem_pts.1 (inter_eq_left.1 h2 hp)
  exact hne ((h3 p hp).trans (h3 q hq).symm)

end

end ReflCellsSmall.Q
