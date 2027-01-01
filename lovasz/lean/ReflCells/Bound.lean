import ReflCells.Blocks

/-! What a big part can lose. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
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

lemma arith {w v t n1 n2 n3 x y s F : ℕ} (w8 : w ≤ 8) (hx : 2 * x = w + 2 * v) (hy : y = w + v) (x2 : 2 ≤ x)
    (t1 : t ≤ 3 * v) (t2 : y ≤ 4 → t ≤ 1) (t3 : y ≤ 5 → t ≤ 2) (t4 : 3 ≤ x ∨ t = 0) (h5 : 3 ≤ x ∨ n3 = 0) (h4 : n1 ≤ t)
    (h1 : s ≤ 2 * n2 + n1 + n3) (h2 : 9 * n2 + 3 * n1 + 6 * n3 ≤ F) (h3 : F ≤ 2 * w + 3 * v) : s + 4 ≤ 2 * x := by
  by_cases h : 12 ≤ w + 3 * v
  · omega
  have hv : v ≤ 3 := by omega
  interval_cases v <;> interval_cases w <;> omega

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

lemma Cx.sum_FlA : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B ≤ 2 * ww bag M π Y + 3 * uu bag C M π Y := by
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
    lam bag C π f B - 2 * wt B.card = 0 ∨
    (lam bag C π f B - 2 * wt B.card ≤ 2 ∧ 9 ≤ Flg 𝓚 bag π Y B) ∨
    (lam bag C π f B - 2 * wt B.card ≤ 1 ∧ ∃ κ ∈ TT 𝓚 bag C π Y, In bag π κ B) ∨
    (lam bag C π f B - 2 * wt B.card ≤ 1 ∧ 6 ≤ Flg 𝓚 bag π Y B ∧ 3 ≤ cc π Y) := by
  obtain ⟨b1, b2⟩ := mem_DD.1 hB
  have nC := H.noC hY hB
  obtain ⟨y1, y2, y3⟩ := H.parts b2
  obtain ⟨c, hc⟩ := card_pos.1 (by have := H.bg.C2; omega : 0 < C.card)
  have hcl : ∀ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), κ ⊆ AA 𝓚 bag C π B ∪ SS 𝓚 bag C π B := fun κ hκ => (H.closed hκ).2.2.2
  have hout := (H.tet.out_card hcl (H.C_AA B c hc) fun h => nC c hc (mem_SS.1 h).1).2
  rcases H.single F b1 b2 with h | ⟨h1, h2, h3⟩ | ⟨X, h1, h2, h3, h4⟩
  · left; omega
  · right; left
    refine ⟨by omega, ?_⟩
    have h4 := (H.tet.region (H.AA_ne h2) (H.dis B) hcl (Or.inr (by omega))).1
    rw [h1] at y3
    have h5 := H.bdry y3
    rw [insert_empty_eq, sum_singleton] at h5
    exact h4.trans (h5.trans (H.mt_Fl B Y))
  · right; right
    have hXR : X ∈ RR 𝓚 bag C π B := by rw [h1]; simp
    obtain ⟨⟨x1, x2⟩, x3⟩ := mem_RR.1 hXR
    have hXY : X ≠ Y := fun h => x2 (h ▸ y2)
    have cX := (H.small x2).1
    rw [h1] at y3
    by_cases h5 : LL 𝓚 bag C π B = ∅
    · left
      refine ⟨by omega, ?_⟩
      rcases F.cs X x2 B b1 with h | ⟨h, -⟩ | ⟨-, -, ⟨κ, k1, k2, k3, -⟩, -⟩
      · omega
      · omega
      have kC : ∀ c ∈ C, c ∉ κ := fun c hc h => nC c hc (k3 c h)
      refine ⟨κ, mem_TT.2 ⟨k1, k2, kC, ?_⟩, k3⟩
      have h6 := H.inj_card k1 kC X
      have h7 : κ ⊆ (κ ∩ pts bag π Y) ∪ (κ ∩ pts bag π X) := fun p hp => by
        have h8 := k3 p hp
        rw [h5, sdiff_empty] at y3
        rw [y3, mem_insert, mem_singleton] at h8
        rcases h8 with h8 | h8
        exacts [mem_union_left _ (mem_inter.2 ⟨hp, mem_pts.2 h8⟩), mem_union_right _ (mem_inter.2 ⟨hp, mem_pts.2 h8⟩)]
      have h8 := (card_le_card h7).trans (card_union_le _ _)
      rw [H.tet.c4 κ k1] at h8
      omega
    · right
      have h6 := nonempty_iff_ne_empty.2 h5
      refine ⟨by omega, ?_, ?_⟩
      · have h7 := h6.card_pos
        have h8 := H.AA_card B
        have h9 := (H.tet.region (H.AA_ne h6) (H.dis B) hcl (Or.inr (by omega))).2 (by omega)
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

/-- The number of cells with three points in `Y`. -/
lemma Cx.card_TT : (TT 𝓚 bag C π Y).card ≤ 3 * uu bag C M π Y ∧
    ((pts bag π Y).card ≤ 4 → (TT 𝓚 bag C π Y).card ≤ 1) ∧ ((pts bag π Y).card ≤ 5 → (TT 𝓚 bag C π Y).card ≤ 2) ∧
    ((TT 𝓚 bag C π Y).Nonempty → 3 ≤ cc π Y) := by
  have two : ∀ κ ∈ TT 𝓚 bag C π Y, ∀ κ' ∈ TT 𝓚 bag C π Y, κ ≠ κ' →
      ((κ ∩ pts bag π Y) ∩ (κ' ∩ pts bag π Y)).card ≤ 1 := by
    intro κ h1 κ' h2 hne
    by_contra h
    push Not at h
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 h
    simp only [mem_inter] at hp hq
    exact hne (H.tet.one κ (mem_TT.1 h1).1 κ' (mem_TT.1 h2).1 p q hpq hp.1.1 hq.1.1 hp.2.1 hq.2.1)
  refine ⟨?_, fun h => ?_, fun h => ?_, ?_⟩
  · have h1 : TT 𝓚 bag C π Y ⊆ ((pts bag π Y \ C) \ M).biUnion fun p => 𝓚.filter fun κ => p ∈ κ := by
      intro κ hκ
      obtain ⟨k1, -, k2, k3⟩ := mem_TT.1 hκ
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 k3
      rw [mem_inter] at hx hy hz
      have : ∃ p ∈ κ, p ∈ pts bag π Y ∧ p ∉ M := by
        by_contra hno
        push Not at hno
        obtain ⟨c, hc, h⟩ := H.bg.tr3 κ k1 x hx.1 y hy.1 z hz.1 hxy hxz hyz (hno x hx.1 hx.2) (hno y hy.1 hy.2)
          (hno z hz.1 hz.2)
        exact k2 c hc h
      obtain ⟨p, p1, p2, p3⟩ := this
      exact mem_biUnion.2 ⟨p, mem_sdiff.2 ⟨mem_sdiff.2 ⟨p2, fun h => k2 p h p1⟩, p3⟩, mem_filter.2 ⟨k1, p1⟩⟩
    refine (card_le_card h1).trans ?_
    refine (card_biUnion_le_card_mul _ _ 3 fun p _ => (H.tet.d3 p).le).trans ?_
    rw [uu, mul_comm]
  · rw [card_le_one]
    intro κ h1 κ' h2
    by_contra hne
    have h3 := two κ h1 κ' h2 hne
    have h4 := card_union_add_card_inter (κ ∩ pts bag π Y) (κ' ∩ pts bag π Y)
    have h5 := card_le_card (union_subset (inter_subset_right : κ ∩ pts bag π Y ⊆ _) (inter_subset_right : κ' ∩ pts bag π Y ⊆ _))
    have := (mem_TT.1 h1).2.2.2
    have := (mem_TT.1 h2).2.2.2
    omega
  · by_contra h1
    push Not at h1
    obtain ⟨κ, κ', κ'', h1, h2, h3, n1, n2, n3⟩ := two_lt_card_iff.1 h1
    have a1 := two κ h1 κ' h2 n1
    have a2 := two κ h1 κ'' h3 n2
    have a3 := two κ' h2 κ'' h3 n3
    have b1 := card_union_add_card_inter (κ ∩ pts bag π Y) (κ' ∩ pts bag π Y)
    have b2 := card_union_add_card_inter ((κ ∩ pts bag π Y) ∪ (κ' ∩ pts bag π Y)) (κ'' ∩ pts bag π Y)
    rw [union_inter_distrib_right] at b2
    have b3 := card_union_le ((κ ∩ pts bag π Y) ∩ (κ'' ∩ pts bag π Y)) ((κ' ∩ pts bag π Y) ∩ (κ'' ∩ pts bag π Y))
    have h5 := card_le_card (union_subset (union_subset (inter_subset_right : κ ∩ pts bag π Y ⊆ _)
      (inter_subset_right : κ' ∩ pts bag π Y ⊆ _)) (inter_subset_right : κ'' ∩ pts bag π Y ⊆ _))
    have := (mem_TT.1 h1).2.2.2
    have := (mem_TT.1 h2).2.2.2
    have := (mem_TT.1 h3).2.2.2
    omega
  · rintro ⟨κ, hκ⟩
    obtain ⟨k1, -, k2, k3⟩ := mem_TT.1 hκ
    exact k3.trans (H.inj_card k1 k2 Y)

include F in
/-- **A big part without `C`** pays for its blocks. -/
lemma Cx.payA (hb : Big bag C π Y) : ∑ B ∈ DD bag C π 𝓒 Y, (lam bag C π f B - 2 * wt B.card) + 4 ≤ 2 * cc π Y := by
  have hcc : 2 ≤ cc π Y := hb.resolve_right hY
  set 𝓓 := DD bag C π 𝓒 Y with h𝓓
  set n2 := (𝓓.filter fun B => 9 ≤ Flg 𝓚 bag π Y B).card with hn2
  set n1 := (𝓓.filter fun B => ¬ 9 ≤ Flg 𝓚 bag π Y B ∧ ∃ κ ∈ TT 𝓚 bag C π Y, In bag π κ B).card with hn1
  set n3 := (𝓓.filter fun B => ¬ 9 ≤ Flg 𝓚 bag π Y B ∧ (¬ ∃ κ ∈ TT 𝓚 bag C π Y, In bag π κ B) ∧
    6 ≤ Flg 𝓚 bag π Y B ∧ 3 ≤ cc π Y).card with hn3
  have h1 : ∑ B ∈ 𝓓, (lam bag C π f B - 2 * wt B.card) ≤ 2 * n2 + n1 + n3 := by
    rw [hn1, hn2, hn3, card_filter, card_filter, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun B hB => ?_
    by_cases c1 : 9 ≤ Flg 𝓚 bag π Y B
    · simp only [c1, not_true, false_and, ite_true, ite_false]
      rcases H.ptA F hY hB with h | h | h | h <;> omega
    by_cases c2 : ∃ κ ∈ TT 𝓚 bag C π Y, In bag π κ B
    · simp only [c1, c2, not_true, not_false_eq_true, true_and, false_and, ite_true, ite_false]
      rcases H.ptA F hY hB with h | h | h | h <;> omega
    rcases H.ptA F hY hB with h | h | h | h
    · omega
    · exact absurd h.2 c1
    · exact absurd h.2 c2
    · simp only [c1, c2, h.2.1, h.2.2, not_false_eq_true, true_and, ite_true, ite_false]
      omega
  have h2 : 9 * n2 + 3 * n1 + 6 * n3 ≤ ∑ B ∈ 𝓓, Flg 𝓚 bag π Y B := by
    rw [hn1, hn2, hn3, card_filter, card_filter, card_filter, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun B hB => ?_
    by_cases c1 : 9 ≤ Flg 𝓚 bag π Y B
    · simp only [c1, not_true, false_and, ite_true, ite_false]; omega
    by_cases c2 : ∃ κ ∈ TT 𝓚 bag C π Y, In bag π κ B
    · simp only [c1, c2, not_true, not_false_eq_true, true_and, false_and, ite_true, ite_false]
      obtain ⟨κ, k1, k2⟩ := c2
      obtain ⟨k3, k4, -, k5⟩ := mem_TT.1 k1
      have := H.Fl_ge k3 k4 k2 Y
      omega
    by_cases c3 : 6 ≤ Flg 𝓚 bag π Y B ∧ 3 ≤ cc π Y
    · simp only [c1, c2, c3.1, c3.2, not_false_eq_true, true_and, ite_true, ite_false]; omega
    · simp only [c1, c2, c3, ite_false, and_false]; omega
  have h3 := H.sum_FlA hY
  have h4 : n1 ≤ (TT 𝓚 bag C π Y).card := by
    rw [hn1]
    have : ∀ B ∈ 𝓓.filter (fun B => ¬ 9 ≤ Flg 𝓚 bag π Y B ∧ ∃ κ ∈ TT 𝓚 bag C π Y, In bag π κ B),
        ∃ κ, κ ∈ TT 𝓚 bag C π Y ∧ In bag π κ B := fun B hB => by
      obtain ⟨κ, h1, h2⟩ := (mem_filter.1 hB).2.2; exact ⟨κ, h1, h2⟩
    choose! φ hφ using this
    refine card_le_card_of_injOn φ (fun B hB => (hφ B hB).1) fun B hB B' hB' e => ?_
    have b1 := hφ B hB
    have b2 := hφ B' hB'
    rw [← e] at b2
    exact H.uniq (mem_TT.1 b1.1).2.1 (mem_DD.1 (mem_filter.1 (mem_coe.1 hB)).1).1
      (mem_DD.1 (mem_filter.1 (mem_coe.1 hB')).1).1 b1.2 b2.2
  have h5 : 3 ≤ cc π Y ∨ n3 = 0 := by
    by_cases h : 3 ≤ cc π Y
    · exact Or.inl h
    · right; rw [hn3, card_eq_zero]; simp [h]
  obtain ⟨t1, t2, t3, t4⟩ := H.card_TT hY
  have t4' : 3 ≤ cc π Y ∨ (TT 𝓚 bag C π Y).card = 0 := by
    rcases (TT 𝓚 bag C π Y).eq_empty_or_nonempty with h | h
    · exact Or.inr (by rw [h, card_empty])
    · exact Or.inl (t4 h)
  obtain ⟨s1, s2⟩ := H.sizes Y
  rw [ite_eq_right hY] at s1 s2
  have s3 : ww bag M π Y ≤ 8 := (card_le_card inter_subset_right).trans H.bg.few
  exact arith s3 (by omega) (by omega) hcc t1 t2 t3 t4' h5 h4 h1 h2 h3

end

/-! ### The part with `C` -/

section
variable {Y : Q} (hY : ∃ c ∈ C, π (bag c) = Y)
include hY

/-- blocks of two parts with a pair of `M` next to `C` -/
noncomputable def Sp (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) (π : V → Q) (𝓒 : Finset (Finset Q)) (Y : Q) :
    Finset (Finset Q) :=
  (DD bag C π 𝓒 Y).filter fun B => ∃ X, X ≠ Y ∧ B = {Y, X} ∧ ww bag M π X = 2 ∧ ∃ κ ∈ 𝓚, Cr bag π κ ∧ In bag π κ B ∧
    2 ≤ (κ ∩ pts bag π Y).card

lemma Cx.C_sub : C ⊆ pts bag π Y := by
  obtain ⟨c, hc, rfl⟩ := hY
  exact fun x hx => mem_pts.2 (by rw [(H.bg.Cb c hc x).2 hx])

include F in
lemma Cx.ptC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) :
    3 * (lam bag C π f B - 2 * wt B.card) ≤ Flg 𝓚 bag π Y B + if B ∈ Sp 𝓚 bag C M π 𝓒 Y then 1 else 0 := by
  obtain ⟨b1, b2⟩ := mem_DD.1 hB
  obtain ⟨y1, y2, y3⟩ := H.parts b2
  have hcl : ∀ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), κ ⊆ AA 𝓚 bag C π B ∪ SS 𝓚 bag C π B := fun κ hκ => (H.closed hκ).2.2.2
  rcases H.single F b1 b2 with h | ⟨h1, h2, h3⟩ | ⟨X, h1, h2, h3, h4⟩
  · omega
  · have h4 := H.tet.region2 (H.AA_ne h2) (H.dis B) hcl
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
      by_cases h10 : 3 ≤ (κ ∩ pts bag π Y).card
      · omega
      · have : B ∈ Sp 𝓚 bag C M π 𝓒 Y := mem_filter.2 ⟨hB, X, hXY, y3, by omega, κ, k1, k2, k3, by omega⟩
        rw [ite_eq_left this]
        omega
    · have h6 := nonempty_iff_ne_empty.2 h5
      -- a point outside the block
      obtain ⟨z, hz⟩ : ∃ z, π (bag z) ∉ B := by
        by_contra hno
        push Not at hno
        exact hne (H.uniq l2 b1' b1 l3 fun p _ => hno p)
      have hout := (H.tet.out_card hcl (z := z) (fun h => hz (mem_LL.1 (mem_AA.1 h)).1.1) fun h => hz (mem_SS.1 h).1).2
      have h9 := (H.tet.region (H.AA_ne h6) (H.dis B) hcl (Or.inr (by omega))).1
      have h10 := H.bdry y3
      rw [sum_pair hXY.symm] at h10
      have h11 := H.mt_Fl B Y
      have h12 : ∑ κ ∈ mt 𝓚 (AA 𝓚 bag C π B), (κ ∩ pts bag π X).card ≤ 3 * (pts bag π X).card := by
        rw [← H.tet.sum_card]
        exact sum_le_sum_of_subset (filter_subset _ _)
      omega

/-- Special blocks use up pairs of `M`. -/
lemma Cx.card_Sp : 2 * (Sp 𝓚 bag C M π 𝓒 Y).card + ww bag M π Y ≤ 8 := by
  refine le_trans ?_ H.bg.few
  have h1 : 2 * (Sp 𝓚 bag C M π 𝓒 Y).card ≤ ((Sp 𝓚 bag C M π 𝓒 Y).biUnion fun B =>
      M.filter fun p => π (bag p) ∈ B ∧ π (bag p) ≠ Y).card := by
    rw [card_biUnion, mul_comm, ← smul_eq_mul]
    · refine card_nsmul_le_sum _ _ _ fun B hB => ?_
      obtain ⟨-, X, h1, rfl, h2, -⟩ := mem_filter.1 hB
      rw [← h2, ww]
      refine card_le_card fun p hp => ?_
      obtain ⟨h3, h4⟩ := mem_inter.1 hp
      rw [mem_pts] at h3
      exact mem_filter.2 ⟨h4, by rw [h3]; simp, by rw [h3]; exact h1⟩
    · intro B hB B' hB' hne
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
      obtain ⟨-, h3, -⟩ := mem_filter.1 hp'
      obtain ⟨b1, b2⟩ := mem_DD.1 (mem_filter.1 (mem_coe.1 hB)).1
      obtain ⟨b1', b2'⟩ := mem_DD.1 (mem_filter.1 (mem_coe.1 hB')).1
      exact hne (H.inter B b1 B' b1' _ _ h2 h1 (H.parts b2).1 h3 (H.parts b2').1)
  refine (Nat.add_le_add_right h1 _).trans ?_
  rw [ww, ← card_union_of_disjoint]
  · refine card_le_card (union_subset (fun p hp => ?_) inter_subset_right)
    obtain ⟨B, -, h⟩ := mem_biUnion.1 hp
    exact (mem_filter.1 h).1
  · rw [disjoint_left]; intro p hp hp'
    obtain ⟨B, -, h⟩ := mem_biUnion.1 hp
    exact (mem_filter.1 h).2.2 (mem_pts.1 (mem_inter.1 hp').1)

include F in
/-- **The part with `C`** pays for its blocks, up to 5. -/
lemma Cx.payC : ∑ B ∈ DD bag C π 𝓒 Y, (lam bag C π f B - 2 * wt B.card) + 4 ≤ 2 * cc π Y + 5 := by
  have h1 := sum_le_sum fun B (hB : B ∈ DD bag C π 𝓒 Y) => H.ptC F hY hB
  rw [← mul_sum, sum_add_distrib, ← card_filter] at h1
  have h2 : (DD bag C π 𝓒 Y).filter (fun B => B ∈ Sp 𝓚 bag C M π 𝓒 Y) = Sp 𝓚 bag C M π 𝓒 Y := by
    ext B; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
  rw [h2] at h1
  have h3 := H.sum_Fl Y
  have h4 := H.card_Sp hY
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
    -- a special block needs a point of `Y` outside `C`
    have h9 : (Sp 𝓚 bag C M π 𝓒 Y).card = 0 ∨ 1 ≤ ww bag M π Y + uu bag C M π Y := by
      rcases (Sp 𝓚 bag C M π 𝓒 Y).eq_empty_or_nonempty with h | ⟨B, hB⟩
      · exact Or.inl (by rw [h, card_empty])
      right
      by_contra hno
      have h10 : pts bag π Y = C := (eq_of_subset_of_card_le hCY (by omega)).symm
      obtain ⟨-, X, -, -, -, κ, k1, k2, -, k3⟩ := mem_filter.1 hB
      rw [h10] at k3
      obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.1 k3
      rw [mem_inter] at hp hq
      obtain rfl := H.tet.one κ k1 C h7 p q hne hp.1 hq.1 hp.2 hq.2
      obtain ⟨p, hp, q, hq, hne⟩ := k2
      exact hne ((mem_pts.1 (hCY hp)).trans (mem_pts.1 (hCY hq)).symm)
    omega

end

end

end ReflCells
