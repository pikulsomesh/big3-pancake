import ReflCellsSmall.Blocks

/-! What a big part can lose. -/

namespace ReflCellsSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ReflCells (cut star mt mem_star mem_mt)
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}
  {f : Q → Finset Q → ℕ}

/-- the blocks with the only big part `Y` -/
noncomputable def DD (bag : P → V) (C : Finset P) (π : V → Q) (𝓒 : Finset (Finset Q)) (Y : Q) : Finset (Finset Q) :=
  𝓒.filter fun B => B.filter (fun X => Big bag C π X) = {Y}

/-- the cells with three points in `Y` and one outside -/
noncomputable def TT (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (Y : Q) : Finset (Finset P) :=
  𝓚.filter fun κ => Cr bag π κ ∧ (∀ c ∈ C, c ∉ κ) ∧ 3 ≤ (κ ∩ pts bag π Y).card

lemma mem_DD {B : Finset Q} {Y : Q} : B ∈ DD bag C π 𝓒 Y ↔ B ∈ 𝓒 ∧ B.filter (fun X => Big bag C π X) = {Y} := by simp [DD]
lemma mem_TT {κ : Finset P} {Y : Q} : κ ∈ TT 𝓚 bag C π Y ↔ κ ∈ 𝓚 ∧ Cr bag π κ ∧ (∀ c ∈ C, c ∉ κ) ∧
    3 ≤ (κ ∩ pts bag π Y).card := by simp [TT]

section
variable (H : Cx 𝓚 bag C M π 𝓒) (F : Load 𝓚 bag C π 𝓒 f)
include H

lemma Cx.sum_Fl (Y : Q) : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B ≤
    ∑ κ ∈ 𝓚.filter (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B), (κ ∩ pts bag π Y).card := by
  unfold Flg
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset fun κ hκ => ?_
    obtain ⟨B, hB, h⟩ := mem_biUnion.1 hκ
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨h1, h2, B, hB, h3⟩
  · intro B hB B' hB' hne
    rw [Function.onFun, disjoint_left]
    intro κ h h'
    obtain ⟨-, h2, h3⟩ := mem_filter.1 h
    obtain ⟨-, -, h4⟩ := mem_filter.1 h'
    exact hne (H.uniq h2 (mem_DD.1 (mem_coe.1 hB)).1 (mem_DD.1 (mem_coe.1 hB')).1 h3 h4)

/-! ### A big part without `C` -/

section
variable {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Cx.noC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) : ∀ c ∈ C, π (bag c) ∉ B := fun c hc h => by
  have : π (bag c) ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨h, Or.inr ⟨c, hc, rfl⟩⟩
  rw [(mem_DD.1 hB).2, mem_singleton] at this
  exact hY ⟨c, hc, this⟩

lemma Cx.sum_FlA : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B ≤ ww bag M π Y + 2 * uu bag C M π Y := by
  refine (H.sum_Fl Y).trans ?_
  have h1 := H.free (pts bag π Y)
  have h2 := (H.sizes Y).2
  rw [ite_eq_right hY] at h2
  have h3 : ∑ κ ∈ 𝓚.filter (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B), (κ ∩ pts bag π Y).card ≤
      ∑ κ ∈ 𝓚.filter (fun κ => ∀ c ∈ C, c ∉ κ), (κ ∩ pts bag π Y).card := by
    refine sum_le_sum_of_subset fun κ hκ => ?_
    obtain ⟨h1, -, B, hB, h3⟩ := mem_filter.1 hκ
    exact mem_filter.2 ⟨h1, fun c hc h => H.noC hY hB c hc (h3 c h)⟩
  change _ + ww bag M π Y ≤ _ at h1
  omega

include F in
lemma Cx.ptA {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) :
    3 * (lam bag C π f B - 2 * wt B.card) ≤ Flg 𝓚 bag π Y B ∧ (0 < lam bag C π f B - 2 * wt B.card → 3 ≤ cc π Y) := by
  obtain ⟨b1, b2⟩ := mem_DD.1 hB
  have nC := H.noC hY hB
  obtain ⟨y1, y2, y3⟩ := H.parts b2
  obtain ⟨c, hc⟩ := card_pos.1 (by have := H.bg.C2; omega : 0 < C.card)
  have hcl : ∀ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), κ ⊆ AA 𝓚 bag C π B ∪ SS 𝓚 bag C π B := fun κ hκ => (H.closed hκ).2.2.2
  have hout := H.tet.out_card hcl (H.C_AA B c hc) fun h => nC c hc (mem_SS.1 h).1
  rcases H.single F b1 b2 with h | ⟨h1, h2, h3⟩ | ⟨X, h1, h2, h3, h4⟩
  · exact ⟨by omega, fun _ => by omega⟩
  · have h4 := (H.tet.region (H.AA_ne h2) (H.dis B) hcl).1 hout
    rw [h1] at y3
    have h5 := H.bdry y3
    rw [insert_empty_eq, sum_singleton] at h5
    have h6 := H.mt_Fl B Y
    refine ⟨by omega, fun _ => ?_⟩
    by_contra h7
    refine H.no_sep h2 nC ?_
    rw [y3, insert_empty_eq, sum_singleton]
    omega
  · have hXR : X ∈ RR 𝓚 bag C π B := by rw [h1]; simp
    obtain ⟨⟨x1, x2⟩, x3⟩ := mem_RR.1 hXR
    have hXY : X ≠ Y := fun h => x2 (h ▸ y2)
    have cX := (H.small x2).1
    rw [h1] at y3
    by_cases h5 : LL 𝓚 bag C π B = ∅
    · rcases F.cs X x2 B b1 with h | ⟨h, -⟩ | ⟨-, -, ⟨κ, k1, k2, k3, -⟩, -⟩
      · omega
      · omega
      have kC : ∀ c ∈ C, c ∉ κ := fun c hc h => nC c hc (k3 c h)
      have h6 := H.inj_card k1 kC X
      have h7 : κ ⊆ (κ ∩ pts bag π Y) ∪ (κ ∩ pts bag π X) := fun p hp => by
        have h8 := k3 p hp
        rw [h5, sdiff_empty] at y3
        rw [y3, mem_insert, mem_singleton] at h8
        rcases h8 with h8 | h8
        exacts [mem_union_left _ (mem_inter.2 ⟨hp, mem_pts.2 h8⟩), mem_union_right _ (mem_inter.2 ⟨hp, mem_pts.2 h8⟩)]
      have h8 := (card_le_card h7).trans (card_union_le _ _)
      rw [H.tet.c4 κ k1] at h8
      have h9 := H.Fl_ge k1 k2 k3 Y
      have h10 := H.inj_card k1 kC Y
      exact ⟨by omega, fun _ => by omega⟩
    · have h6 := nonempty_iff_ne_empty.2 h5
      refine ⟨?_, fun _ => ?_⟩
      · have h9 := (H.tet.region (H.AA_ne h6) (H.dis B) hcl).1 hout
        have h10 := H.bdry y3
        rw [sum_pair hXY.symm] at h10
        have h11 := H.mt_Fl B Y
        have h12 : ∑ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), (κ ∩ pts bag π X).card ≤
            ∑ κ ∈ 𝓚.filter (fun κ => ∀ c ∈ C, c ∉ κ), (κ ∩ pts bag π X).card :=
          sum_le_sum_of_subset fun κ hκ => by
            obtain ⟨k1, -, k3, -⟩ := H.closed hκ
            exact mem_filter.2 ⟨k1, fun c hc h => nC c hc (k3 c h)⟩
        have h13 := H.free (pts bag π X)
        change _ + ww bag M π X ≤ _ at h13
        obtain ⟨-, h14, h15⟩ := H.small_pts x2
        omega
      · by_contra h7
        refine H.no_sep h6 nC ?_
        rw [y3, sum_pair hXY.symm, cX]
        omega

include F in
/-- **A big part without `C`** pays for its blocks. -/
lemma Cx.payA (hb : Big bag C π Y) : ∑ B ∈ DD bag C π 𝓒 Y, (lam bag C π f B - 2 * wt B.card) + 4 ≤ 2 * cc π Y := by
  have hcc : 2 ≤ cc π Y := hb.resolve_right hY
  by_cases h : 3 ≤ cc π Y
  · have h1 := sum_le_sum fun B hB => (H.ptA F hY hB).1
    rw [← mul_sum] at h1
    have h3 := H.sum_FlA hY
    obtain ⟨s1, s2⟩ := H.sizes Y
    rw [ite_eq_right hY] at s1 s2
    omega
  · rw [sum_eq_zero fun B hB => Nat.eq_zero_of_not_pos fun h' => h ((H.ptA F hY hB).2 h')]
    omega

end

/-! ### The part with `C` -/

section
variable {Y : Q} (hY : ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Cx.C_sub : C ⊆ pts bag π Y := by
  obtain ⟨c, hc, rfl⟩ := hY
  exact fun x hx => mem_pts.2 (by rw [(H.bg.Cb c hc x).2 hx])

include F in
lemma Cx.ptC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) :
    2 * (lam bag C π f B - 2 * wt B.card) ≤ Flg 𝓚 bag π Y B := by
  obtain ⟨b1, b2⟩ := mem_DD.1 hB
  obtain ⟨y1, y2, y3⟩ := H.parts b2
  have hcl : ∀ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), κ ⊆ AA 𝓚 bag C π B ∪ SS 𝓚 bag C π B := fun κ hκ => (H.closed hκ).2.2.2
  rcases H.single F b1 b2 with h | ⟨h1, h2, h3⟩ | ⟨X, h1, h2, h3, h4⟩
  · omega
  · have h4 := (H.tet.region (H.AA_ne h2) (H.dis B) hcl).2
      (H.bg.C2.trans (card_le_card fun c hc => mem_compl.2 (H.C_AA B c hc)))
    rw [h1] at y3
    have h5 := H.bdry y3
    rw [insert_empty_eq, sum_singleton] at h5
    have := H.mt_Fl B Y
    omega
  · have hXR : X ∈ RR 𝓚 bag C π B := by rw [h1]; simp
    obtain ⟨⟨x1, x2⟩, x3⟩ := mem_RR.1 hXR
    have hXY : X ≠ Y := fun h => x2 (h ▸ y2)
    rw [h1] at y3
    obtain ⟨x4, x5, x6⟩ := H.small_pts x2
    rcases F.cs X x2 B b1 with h | ⟨h, -⟩ | ⟨-, -, ⟨κ, k1, k2, k3, -⟩, B', b1', hne, κ', l1, l2, l3, -⟩
    · omega
    · omega
    by_cases h5 : LL 𝓚 bag C π B = ∅
    · rw [h5, sdiff_empty] at y3
      have h6 := H.Fl_ge k1 k2 k3 Y
      have h7 : κ ⊆ (κ ∩ pts bag π Y) ∪ (κ ∩ pts bag π X) := fun p hp => by
        have h8 := k3 p hp
        rw [y3, mem_insert, mem_singleton] at h8
        rcases h8 with h8 | h8
        exacts [mem_union_left _ (mem_inter.2 ⟨hp, mem_pts.2 h8⟩), mem_union_right _ (mem_inter.2 ⟨hp, mem_pts.2 h8⟩)]
      have h8 := (card_le_card h7).trans (card_union_le _ _)
      rw [H.tet.c4 κ k1] at h8
      have h9 : (κ ∩ pts bag π X).card ≤ (pts bag π X).card := card_le_card inter_subset_right
      omega
    · have h6 := nonempty_iff_ne_empty.2 h5
      -- a point outside the block
      obtain ⟨z, hz⟩ : ∃ z, π (bag z) ∉ B := by
        by_contra hno
        push Not at hno
        exact hne (H.uniq l2 b1' b1 l3 fun p _ => hno p)
      have hout := (H.tet.out_card hcl (z := z) (fun h => hz (mem_LL.1 (mem_AA.1 h)).1.1) fun h => hz (mem_SS.1 h).1)
      have h9 := (H.tet.region (H.AA_ne h6) (H.dis B) hcl).1 hout
      have h10 := H.bdry y3
      rw [sum_pair hXY.symm] at h10
      have h11 := H.mt_Fl B Y
      have h12 : ∑ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), (κ ∩ pts bag π X).card ≤ 2 * (pts bag π X).card := by
        rw [← H.tet.sum_card]
        exact sum_le_sum_of_subset (filter_subset _ _)
      omega

include F in
/-- **The part with `C`** pays for its blocks, up to 5. -/
lemma Cx.payC : ∑ B ∈ DD bag C π 𝓒 Y, (lam bag C π f B - 2 * wt B.card) + 4 ≤ 2 * cc π Y + 5 := by
  have h1 := sum_le_sum fun B (hB : B ∈ DD bag C π 𝓒 Y) => H.ptC F hY hB
  rw [← mul_sum] at h1
  have h3 := H.sum_Fl Y
  obtain ⟨s1, s2⟩ := H.sizes Y
  rw [ite_eq_left hY] at s1 s2
  have h5 := H.tet.sum_card (pts bag π Y)
  have hCY := H.C_sub hY
  rcases H.bg.C4 with h6 | ⟨h6, h7⟩
  · have h8 := h3.trans (sum_le_sum_of_subset (filter_subset _ _))
    omega
  · have hC : C ∉ 𝓚.filter fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B := fun h => by
      obtain ⟨-, ⟨p, hp, q, hq, hne⟩, -⟩ := mem_filter.1 h
      exact hne ((mem_pts.1 (hCY hp)).trans (mem_pts.1 (hCY hq)).symm)
    have h8 := sum_le_sum_of_subset (f := fun κ : Finset P => (κ ∩ pts bag π Y).card)
      (insert_subset h7 (filter_subset (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) 𝓚))
    rw [sum_insert hC, inter_eq_left.2 hCY, h6] at h8
    omega

end

end

end ReflCellsSmall
