import ReflCellsSmall.QBlk

/-! What a big part pays, for points in `g` cells, `g = 5` or `7`. -/

namespace ReflCellsSmall.Q

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- the loss of a block -/
noncomputable def ls (g : ℕ) (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : ℕ :=
  lag 𝓚 bag C π B - 2 * g * wt B.card

/-- blocks of two parts, one of them a pair of `M` -/
noncomputable def Sq (bag : P → V) (C M : Finset P) (π : V → Q) (𝓒 : Finset (Finset Q)) (Y : Q) :
    Finset (Finset Q) :=
  (DD bag C π 𝓒 Y).filter fun B => ∃ X, X ≠ Y ∧ B = {Y, X} ∧ ww bag M π X = 2


lemma arith5 {w v K τ D D1 D2 N1 N2 F : ℕ} (h1 : w ≤ 16) (h2 : 6 ≤ w + 2 * v) (t1 : τ ≤ 5 * v) (t2 : w + v + 0 ≤ 4 → τ ≤ 1)
    (t3 : w + v + 0 ≤ 5 → τ ≤ 2) (k : K ≤ τ) (hD : D ≤ 2 * K + D1 + D2) (d1 : D1 ≤ 10 * N1) (d2 : D2 ≤ 10 * N2)
    (hF : 3 * K + 3 * N1 + 3 * D1 + 12 * N2 + D2 ≤ F) (F1 : F + w ≤ 5 * w + 5 * v) :
    D + 4 * 5 ≤ 5 * (w + 2 * v) := by
  by_cases h : 60 ≤ 7 * w + 20 * v
  · omega
  have hv : v ≤ 2 := by omega
  interval_cases v <;> interval_cases w <;> omega

lemma arith7 {w v K τ D D1 D2 N1 N2 F : ℕ} (h1 : w ≤ 24) (h2 : 6 ≤ w + 2 * v) (t1 : τ ≤ 7 * v) (t2 : w + v + 0 ≤ 4 → τ ≤ 1)
    (t3 : w + v + 0 ≤ 5 → τ ≤ 2) (k : K ≤ τ) (hD : D ≤ 2 * K + D1 + D2) (d1 : D1 ≤ 14 * N1) (d2 : D2 ≤ 14 * N2)
    (hF : 3 * K + 9 * N1 + 3 * D1 + 20 * N2 + D2 ≤ F) (F1 : F + w ≤ 7 * w + 7 * v) :
    D + 4 * 7 ≤ 7 * (w + 2 * v) := by
  by_cases h : 84 ≤ 9 * w + 28 * v
  · omega
  have hv : v ≤ 2 := by omega
  interval_cases v <;> interval_cases w <;> omega

section
variable (H : Cy g 𝓚 bag C M π 𝓒)
include H

omit H in
lemma Cy.parts (_H : Cy g 𝓚 bag C M π 𝓒) {B : Finset Q} {Y : Q} (h : B.filter (fun X => Big bag C π X) = {Y}) : Y ∈ B ∧ True := by
  have hY : Y ∈ B.filter (fun X => Big bag C π X) := by rw [h]; simp
  exact ⟨(mem_filter.1 hY).1, trivial⟩

lemma Cy.sum_Fl (Y : Q) : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B ≤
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

section
variable {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Cy.noC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) : ∀ c ∈ C, π (bag c) ∉ B := fun c hc h => by
  have : π (bag c) ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨h, Or.inr ⟨c, hc, rfl⟩⟩
  rw [(mem_DD.1 hB).2, mem_singleton] at this
  exact hY ⟨c, hc, this⟩

lemma Cy.sum_FlA : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B + ww bag M π Y ≤ g * ww bag M π Y + g * uu bag C M π Y := by
  have h0 := H.sum_Fl Y
  have h1 := H.free (pts bag π Y)
  have h2 := (H.sizes Y).2
  rw [ite_eq_right hY] at h2
  have h3 : ∑ κ ∈ 𝓚.filter (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B), (κ ∩ pts bag π Y).card ≤
      ∑ κ ∈ 𝓚.filter (fun κ => ∀ c ∈ C, c ∉ κ), (κ ∩ pts bag π Y).card := by
    refine sum_le_sum_of_subset fun κ hκ => ?_
    obtain ⟨h1, -, B, hB, h3⟩ := mem_filter.1 hκ
    exact mem_filter.2 ⟨h1, fun c hc h => H.noC hY hB c hc (h3 c h)⟩
  change _ + ww bag M π Y ≤ _ at h1
  rw [h2, add_zero, mul_add] at h1
  omega

/-- The number of cells with three points in `Y`. -/
lemma Cy.card_TT : (TT 𝓚 bag C π Y).card ≤ g * uu bag C M π Y ∧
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
    refine (card_biUnion_le_card_mul _ _ g fun p _ => (H.tet.dg p).le).trans ?_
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


/-- **No loss at a part with two bags.** -/
lemma Cy.zero (h2 : cc π Y = 2) {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h3 : 3 ≤ (Wp bag C π B).card)
    (hE : g * (Wp bag C π B).card + 1 ≤ 2 * g + Ph 𝓚 bag C π B) (hg : g = 5 ∨ g = 7) : False := by
  have nC := H.noC hY hB
  have hY4 : (pts bag π Y).card ≤ 4 := by
    obtain ⟨s1, s2⟩ := H.sizes Y
    rw [ite_eq_right hY] at s1 s2
    omega
  -- a point with many cells in the block
  have cnt : Ph 𝓚 bag C π B = ∑ p ∈ Wp bag C π B, ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card := by
    have h1 : ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = ∑ p ∈ Wp bag C π B, if p ∈ κ then 1 else 0 := fun κ _ => by
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    rw [Ph, sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun p _ => by rw [card_filter]
  obtain ⟨p, hp, hmax⟩ := exists_max_image (Wp bag C π B) (fun p => ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card)
    (card_pos.1 (by omega))
  have h4 : Ph 𝓚 bag C π B ≤ (Wp bag C π B).card * ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card := by
    rw [cnt, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmax
  have h5 := H.tet.star_ge p (KB_sub (bag := bag) (π := π) B)
  set S := ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).biUnion fun κ => κ.erase p with hS
  have mS : ∀ {q}, q ∈ S ↔ q ≠ p ∧ ∃ κ ∈ KB 𝓚 bag π B, p ∈ κ ∧ q ∈ κ := fun {q} => by
    rw [hS]; simp only [mem_biUnion, mem_filter, mem_erase]
    exact ⟨fun ⟨κ, h, h'⟩ => ⟨h'.1, κ, h.1, h.2, h'.2⟩, fun ⟨h, κ, h1, h2, h3⟩ => ⟨κ, ⟨h1, h2⟩, h, h3⟩⟩
  have h6 : (S ∩ pts bag π Y).card ≤ 2 := by
    rw [← h2, ← card_image_of_injOn (s := S ∩ pts bag π Y) (f := bag)]
    · refine card_le_card fun v hv => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      exact mem_filter.2 ⟨mem_univ _, mem_pts.1 (mem_inter.1 hq).2⟩
    · intro q hq q' hq' e
      by_contra hne
      obtain ⟨q1, q2⟩ := mem_inter.1 (mem_coe.1 hq)
      obtain ⟨q3, q4⟩ := mem_inter.1 (mem_coe.1 hq')
      obtain ⟨q5, κ₁, a1, a2, a3⟩ := mS.1 q1
      obtain ⟨q6, κ₂, b1, b2, b3⟩ := mS.1 q3
      obtain ⟨-, κ, c1, c2, c3, c, hc, hc'⟩ := H.bg.pr q q' hne e fun h => hY ⟨q, h, mem_pts.1 q2⟩
      have h8 := H.tet.tri q q' p hne q5 q6 κ c1 κ₁ (KB_sub B a1) κ₂ (KB_sub B b1) c2 c3 a3 a2 b3 b2
      have h9 := H.tet.one κ c1 κ₁ (KB_sub B a1) p q q5.symm h8 c2 a2 a3
      rw [h9] at hc'
      exact nC c hc ((mem_KB.1 a1).2.2 c hc')
  have h7 : S ⊆ (Wp bag C π B).erase p ∪ (S ∩ pts bag π Y) := by
    intro q hq
    obtain ⟨q1, κ, k1, k2, k3⟩ := mS.1 hq
    have h8 := (mem_KB.1 k1).2.2 q k3
    by_cases h : π (bag q) ∈ Sm bag C π B
    · exact mem_union_left _ (mem_erase.2 ⟨q1, mem_filter.2 ⟨mem_univ _, h⟩⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hq, mem_pts.2 ((H.DDB hB).2.2.2 _ h8 h)⟩)
  have h8 := (card_le_card h7).trans (card_union_le _ _)
  rw [card_erase_of_mem hp, h5] at h8
  have h9 : ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card ≤ g := by
    rw [← H.tet.dg p]; exact card_le_card (filter_subset_filter _ (KB_sub B))
  have s6 : 6 ≤ (Wp bag C π B).card := by
    by_contra h
    generalize ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card = k at *
    generalize (Wp bag C π B).card = s at *
    have : s ≤ 5 := by omega
    rcases hg with rfl | rfl <;> interval_cases s <;> omega
  obtain ⟨T, t1, t2⟩ := H.stars nC
  have t3 := H.esc (C := C) t2
  set Z := (Wp bag C π B ∪ pts bag π Y)ᶜ with hZ
  have mZ : ∀ {z}, z ∈ Z ↔ z ∉ Wp bag C π B ∧ z ∉ pts bag π Y := fun {z} => by rw [hZ, mem_compl, mem_union, not_or]
  have z6 : 6 ≤ Z.card := by
    have h10 : T ⊆ (T ∩ Wp bag C π B) ∪ pts bag π Y ∪ Z := by
      intro t ht
      by_cases c1 : t ∈ Wp bag C π B
      · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨ht, c1⟩))
      by_cases c2 : t ∈ pts bag π Y
      · exact mem_union_left _ (mem_union_right _ c2)
      · exact mem_union_right _ (mZ.2 ⟨c1, c2⟩)
    have h11 := (card_le_card h10).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := H.g5
    omega
  have c1 := H.tet.cut6 (Wp bag C π B) s6 (z6.trans (card_le_card fun z hz => mem_compl.2 (mZ.1 hz).1))
  have c2 := H.tet.cut6 Z z6 (s6.trans (card_le_card fun z hz => mem_compl.2 fun h => (mZ.1 h).1 hz))
  have c3 : cut 𝓚 (Wp bag C π B) + cut 𝓚 Z ≤ 3 * ∑ κ ∈ 𝓚, (κ ∩ pts bag π Y).card +
      6 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
    have e1 : ∀ κ ∈ 𝓚, (κ ∩ Wp bag C π B).card + (κ ∩ pts bag π Y).card + (κ ∩ Z).card = 4 := by
      intro κ hκ
      have hd : Disjoint (Wp bag C π B) (pts bag π Y) := by
        rw [disjoint_left]; intro x h h'
        have h5 := (mem_Wp.1 h).2
        rw [mem_pts.1 h'] at h5
        exact h5 (H.DDB hB).2.2.1
      rw [← H.tet.c4 κ hκ, ← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left,
        ← card_union_of_disjoint, ← inter_union_distrib_left, hZ, union_compl, inter_univ]
      rw [disjoint_left]; intro z h6 h7
      exact mem_compl.1 (mem_inter.1 h7).2 (mem_inter.1 h6).2
    rw [cut, cut, ← sum_add_distrib, ← sum_sdiff (KB_sub (bag := bag) (π := π) B),
      ← sum_sdiff (f := fun κ : Finset P => (κ ∩ pts bag π Y).card) (KB_sub (bag := bag) (π := π) B), mul_add]
    have i1 : ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, ((κ ∩ Wp bag C π B).card * (4 - (κ ∩ Wp bag C π B).card) +
        (κ ∩ Z).card * (4 - (κ ∩ Z).card)) ≤ 3 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ pts bag π Y).card +
        6 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun κ hκ => ?_
      have := e1 κ (mem_sdiff.1 hκ).1
      generalize (κ ∩ Wp bag C π B).card = x at *
      generalize (κ ∩ Z).card = z at *
      have hx : x ≤ 4 := by omega
      have hz : z ≤ 4 := by omega
      interval_cases x <;> interval_cases z <;> omega
    have i2 : ∑ κ ∈ KB 𝓚 bag π B, ((κ ∩ Wp bag C π B).card * (4 - (κ ∩ Wp bag C π B).card) +
        (κ ∩ Z).card * (4 - (κ ∩ Z).card)) ≤ 3 * ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ pts bag π Y).card := by
      rw [mul_sum]
      refine sum_le_sum fun κ hκ => ?_
      have h1 := e1 κ (KB_sub B hκ)
      have h2 := H.sumY hB hκ
      have h3 : (κ ∩ Z).card = 0 := by omega
      rw [h3]
      generalize (κ ∩ Wp bag C π B).card = x at *
      have hx : x ≤ 4 := by omega
      interval_cases x <;> omega
    omega
  rw [H.tet.sum_card] at c3
  have c4 := H.out (C := C) B
  have := H.g5
  rcases hg with rfl | rfl <;> omega

/-- The types of losses. -/
lemma Cy.ptA (hg : g = 5 ∨ g = 7) {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h0 : 0 < ls g 𝓚 bag C π B) :
    ls g 𝓚 bag C π B ≤ 2 * g ∧
    ((KB 𝓚 bag π B ⊆ TT 𝓚 bag C π Y ∧ ls g 𝓚 bag C π B ≤ 2 * (KB 𝓚 bag π B).card ∧
      3 * (KB 𝓚 bag π B).card ≤ Flg 𝓚 bag π Y B) ∨
    3 ≤ cc π Y ∧ (3 * g + 3 * ls g 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B + 12 ∨
      4 * g + ls g 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B + 8)) := by
  have nC := H.noC hY hB
  obtain ⟨l1, l2, l3, l4⟩ := H.loss hB (δ := ls g 𝓚 bag C π B) rfl h0
  refine ⟨l1, ?_⟩
  by_cases h3 : 3 ≤ (Wp bag C π B).card
  · right
    have hcc : 2 ≤ cc π Y := ((H.DDB hB).2.2.1).resolve_right hY
    refine ⟨?_, ?_⟩
    · by_contra h
      exact H.zero hY (by omega) hB h3 (by omega) hg
    · rcases H.pays hB l3 h0 h3 with h | h | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · have h1 := H.small_out nC h
        have := H.g5
        omega
  · left
    obtain ⟨r1, r2⟩ := l4.resolve_right h3
    obtain ⟨X, x1, x2, x3, x4, x5⟩ := H.one_part hB r1
    have key : ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = 1 := by
      intro κ hκ
      refine le_antisymm ?_ (H.cross_one hB x4 hκ)
      rw [x4, ← (H.small x3).1]
      exact H.inj_card (KB_sub B hκ) (fun c hc h => nC c hc ((mem_KB.1 hκ).2.2 c h)) X
    have hP : Ph 𝓚 bag C π B = (KB 𝓚 bag π B).card := by
      rw [Ph, sum_congr rfl key, sum_const, smul_eq_mul, mul_one]
    have h4 := (H.FlY hB).2
    refine ⟨fun κ hκ => ?_, by omega, by omega⟩
    obtain ⟨k1, k2, k3⟩ := mem_KB.1 hκ
    have h5 := H.sumY hB hκ
    have h6 := key κ hκ
    exact mem_TT.2 ⟨k1, k2, fun c hc h => nC c hc (k3 c h), by omega⟩

/-- **A big part without `C`** pays for its blocks. -/
lemma Cy.payA (hg : g = 5 ∨ g = 7) (hb : Big bag C π Y) :
    ∑ B ∈ DD bag C π 𝓒 Y, ls g 𝓚 bag C π B + 4 * g ≤ 2 * g * cc π Y := by
  have hcc : 2 ≤ cc π Y := hb.resolve_right hY
  obtain ⟨t1, t2, t3, t4⟩ := H.card_TT hY
  set 𝓓 := DD bag C π 𝓒 Y with h𝓓
  let δ : Finset Q → ℕ := fun B => ls g 𝓚 bag C π B
  let T : Finset Q → Prop := fun B => KB 𝓚 bag π B ⊆ TT 𝓚 bag C π Y ∧ δ B ≤ 2 * (KB 𝓚 bag π B).card ∧
    3 * (KB 𝓚 bag π B).card ≤ Flg 𝓚 bag π Y B
  let N : Finset Q → Prop := fun B => 3 * g + 3 * δ B ≤ Flg 𝓚 bag π Y B + 12
  let kT : Finset Q → ℕ := fun B => if T B then (KB 𝓚 bag π B).card else 0
  let d1 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ N B then δ B else 0
  let d2 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ ¬ N B then δ B else 0
  let n1 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ N B then 1 else 0
  let n2 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ ¬ N B then 1 else 0
  have pt : ∀ B ∈ 𝓓, δ B ≤ 2 * kT B + d1 B + d2 B ∧ d1 B ≤ 2 * g * n1 B ∧ d2 B ≤ 2 * g * n2 B ∧
      3 * kT B + 3 * g * n1 B + 3 * d1 B + 4 * g * n2 B + d2 B ≤ Flg 𝓚 bag π Y B + 12 * n1 B + 8 * n2 B ∧
      (cc π Y = 2 → n1 B = 0 ∧ n2 B = 0) := by
    intro B hB
    by_cases h0 : 0 < δ B
    · obtain ⟨a1, a2⟩ := H.ptA hY hg hB h0
      by_cases hT : T B
      · simp only [kT, d1, d2, n1, n2, hT, not_true, false_and, and_false, ite_true, ite_false, mul_zero, add_zero]
        exact ⟨hT.2.1, by omega, by omega, hT.2.2, by simp⟩
      obtain ⟨a3, a4⟩ := a2.resolve_left hT
      by_cases hN : N B
      · simp only [kT, d1, d2, n1, n2, hT, hN, h0, not_true, not_false_eq_true, and_self, and_false, ite_true, ite_false, mul_zero, add_zero,
          mul_one, zero_add]
        change 3 * g + 3 * δ B ≤ _ at hN
        exact ⟨le_rfl, a1, by omega, by omega, by omega⟩
      · have h5 := a4.resolve_left hN
        simp only [kT, d1, d2, n1, n2, hT, hN, h0, not_false_eq_true, and_self, and_false, ite_true, ite_false, mul_zero, add_zero,
          mul_one, zero_add]
        exact ⟨le_rfl, by omega, a1, h5, by omega⟩
    · have h1 : δ B = 0 := by omega
      have h2 : 3 * kT B ≤ Flg 𝓚 bag π Y B := by
        by_cases hT : T B
        · simp only [kT, hT, ite_true]; exact hT.2.2
        · simp only [kT, hT, ite_false]; omega
      have e1 : d1 B = 0 := by simp [d1, h1]
      have e2 : d2 B = 0 := by simp [d2, h1]
      have e3 : n1 B = 0 := by simp [n1, h1]
      have e4 : n2 B = 0 := by simp [n2, h1]
      rw [h1, e1, e2, e3, e4]
      exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
  have s1 := sum_le_sum fun B hB => (pt B hB).1
  have s2 := sum_le_sum fun B hB => (pt B hB).2.1
  have s3 := sum_le_sum fun B hB => (pt B hB).2.2.1
  have s4 := sum_le_sum fun B hB => (pt B hB).2.2.2.1
  simp only [sum_add_distrib, ← mul_sum] at s1 s2 s3 s4
  have s5 : cc π Y = 2 → ∑ B ∈ 𝓓, n1 B = 0 ∧ ∑ B ∈ 𝓓, n2 B = 0 := fun h =>
    ⟨sum_eq_zero fun B hB => ((pt B hB).2.2.2.2 h).1, sum_eq_zero fun B hB => ((pt B hB).2.2.2.2 h).2⟩
  have s6 : ∑ B ∈ 𝓓, kT B ≤ (TT 𝓚 bag C π Y).card := by
    rw [← sum_filter, ← card_biUnion]
    · refine card_le_card fun κ hκ => ?_
      obtain ⟨B, hB, h⟩ := mem_biUnion.1 hκ
      exact (mem_filter.1 hB).2.1 h
    · intro B hB B' hB' hne
      rw [Function.onFun, disjoint_left]
      intro κ h h'
      exact hne (H.uniq (mem_KB.1 h).2.1 (mem_DD.1 (mem_filter.1 (mem_coe.1 hB)).1).1
        (mem_DD.1 (mem_filter.1 (mem_coe.1 hB')).1).1 (mem_KB.1 h).2.2 (mem_KB.1 h').2.2)
  have s7 := H.sum_FlA hY
  have t4' : 3 ≤ cc π Y ∨ (TT 𝓚 bag C π Y).card = 0 := by
    rcases (TT 𝓚 bag C π Y).eq_empty_or_nonempty with h | h
    · exact Or.inr (by rw [h, card_empty])
    · exact Or.inl (t4 h)
  obtain ⟨z1, z2⟩ := H.sizes Y
  rw [ite_eq_right hY] at z1 z2
  have s8 : ww bag M π Y + 4 ≤ 4 * g := (Nat.add_le_add_right (card_le_card inter_subset_right) 4).trans H.bg.few
  change ∑ B ∈ 𝓓, δ B + 4 * g ≤ _
  generalize ∑ B ∈ 𝓓, δ B = D at *
  generalize ∑ B ∈ 𝓓, kT B = K at *
  generalize ∑ B ∈ 𝓓, d1 B = D1 at *
  generalize ∑ B ∈ 𝓓, d2 B = D2 at *
  generalize ∑ B ∈ 𝓓, n1 B = N1 at *
  generalize ∑ B ∈ 𝓓, n2 B = N2 at *
  rw [z2] at t2 t3
  generalize ∑ B ∈ 𝓓, Flg 𝓚 bag π Y B = F at *
  generalize (TT 𝓚 bag C π Y).card = τ at *
  rw [show 2 * g * cc π Y = g * (ww bag M π Y + 2 * uu bag C M π Y) by rw [add_zero] at z1; rw [← z1]; ring]
  generalize ww bag M π Y = w at *
  generalize uu bag C M π Y = v at *
  generalize cc π Y = x at *
  rcases h : x with _ | _ | _ | x
  · omega
  · omega
  · obtain ⟨n1, n2⟩ := s5 h
    subst n1 n2
    rcases hg with rfl | rfl <;> omega
  · rcases hg with rfl | rfl
    · exact arith5 (by omega) (by omega) t1 t2 t3 s6 s1 (by omega) (by omega) (by omega) s7
    · exact arith7 (by omega) (by omega) t1 t2 t3 s6 s1 (by omega) (by omega) (by omega) s7

end

/-! ### The part with `C` -/

section
variable {Y : Q} (hY : ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Cy.C_sub : C ⊆ pts bag π Y := by
  obtain ⟨c, hc, rfl⟩ := hY
  exact fun x hx => mem_pts.2 (by rw [(H.bg.Cb c hc x).2 hx])

/-- Special blocks use up pairs of `M`. -/
lemma Cy.card_Sq : 2 * (Sq bag C M π 𝓒 Y).card + ww bag M π Y + 4 ≤ 4 * g := by
  refine le_trans (Nat.add_le_add_right ?_ 4) H.bg.few
  have h1 : 2 * (Sq bag C M π 𝓒 Y).card ≤ ((Sq bag C M π 𝓒 Y).biUnion fun B =>
      M.filter fun p => π (bag p) ∈ B ∧ π (bag p) ≠ Y).card := by
    rw [card_biUnion, mul_comm, ← smul_eq_mul]
    · refine card_nsmul_le_sum _ _ _ fun B hB => ?_
      obtain ⟨-, X, h1, rfl, h2⟩ := mem_filter.1 hB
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


lemma Cy.ptC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (hno : ¬ (6 ≤ (Wp bag C π B).card ∧ (Wp bag C π B)ᶜ.card ≤ 5)) :
    3 * ls g 𝓚 bag C π B ≤ 2 * Flg 𝓚 bag π Y B + 2 * if B ∈ Sq bag C M π 𝓒 Y then 1 else 0 := by
  have g5 := H.g5
  by_cases h0 : 0 < ls g 𝓚 bag C π B
  swap
  · omega
  obtain ⟨l1, l2, l3, l4⟩ := H.loss hB (δ := ls g 𝓚 bag C π B) rfl h0
  by_cases h3 : 3 ≤ (Wp bag C π B).card
  · rcases H.pays hB l3 h0 h3 with h | h | h
    · omega
    · omega
    · exact absurd h hno
  obtain ⟨r1, r2⟩ := l4.resolve_right h3
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := H.one_part hB r1
  have k1 : (KB 𝓚 bag π B).card ≤ Ph 𝓚 bag C π B := by
    rw [Ph, card_eq_sum_ones]; exact sum_le_sum fun κ hκ => H.cross_one hB x4 hκ
  have k2 : 2 * Ph 𝓚 bag C π B ≤ 2 * (KB 𝓚 bag π B).card + (pts bag π X).card * ((pts bag π X).card - 1) := by
    rw [← x4]
    refine le_trans ?_ (Nat.add_le_add_left (H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)) _)
    rw [Ph, mul_sum, mul_comm 2, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun κ hκ => ?_
    have := (card_le_card (inter_subset_left : κ ∩ Wp bag C π B ⊆ κ)).trans_eq (H.tet.c4 κ (KB_sub B hκ))
    generalize (κ ∩ Wp bag C π B).card = x at *
    interval_cases x <;> omega
  have k3 := (H.FlY hB).2
  obtain ⟨s1, s2, s3⟩ := H.small_pts x3
  have s4 := H.pts_pos X
  rcases (by omega : (pts bag π X).card = 1 ∨ (pts bag π X).card = 2) with h | h
  · rw [h] at k2 x5; omega
  · have : B ∈ Sq bag C M π 𝓒 Y := mem_filter.2 ⟨hB, X, x1, x2, by omega⟩
    rw [ite_eq_left this]
    rw [h] at k2 x5; omega

/-- **The part with `C`** pays for its blocks, up to `6g - 1`. -/
lemma Cy.payC : ∑ B ∈ DD bag C π 𝓒 Y, ls g 𝓚 bag C π B + 1 ≤ 2 * g * cc π Y + 2 * g := by
  have g5 := H.g5
  have hcc := H.cc_pos Y
  by_cases hex : ∃ B ∈ DD bag C π 𝓒 Y, 6 ≤ (Wp bag C π B).card ∧ (Wp bag C π B)ᶜ.card ≤ 5
  · obtain ⟨B, hB, h6, h5⟩ := hex
    have h1 : 2 * g * 1 ≤ 2 * g * cc π Y := Nat.mul_le_mul_left _ hcc
    have h2 : ls g 𝓚 bag C π B ≤ 2 * g := by
      rcases Nat.eq_zero_or_pos (ls g 𝓚 bag C π B) with h | h
      · omega
      · exact (H.loss hB rfl h).1
    rw [← add_sum_erase _ _ hB]
    have h3 : ∑ B' ∈ (DD bag C π 𝓒 Y).erase B, ls g 𝓚 bag C π B' ≤ 4 * ((DD bag C π 𝓒 Y).erase B).sum fun B' => (KB 𝓚 bag π B').card := by
      rw [mul_sum]
      refine sum_le_sum fun B' hB' => ?_
      have hB' := mem_of_mem_erase hB'
      have h7 : Ph 𝓚 bag C π B' ≤ 4 * (KB 𝓚 bag π B').card := by
        rw [Ph, mul_comm, ← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun κ hκ => (card_le_card inter_subset_left).trans_eq (H.tet.c4 κ (KB_sub B' hκ))
      rcases Nat.eq_zero_or_pos (ls g 𝓚 bag C π B') with h | h
      · omega
      obtain ⟨-, l2, l3, l4⟩ := H.loss hB' rfl h
      by_cases h9 : 3 ≤ (Wp bag C π B').card
      · have : g * 3 ≤ g * (Wp bag C π B').card := Nat.mul_le_mul_left _ h9
        change ls g 𝓚 bag C π B' + _ ≤ _ at l3
        omega
      · have h10 : Ph 𝓚 bag C π B' ≤ 2 * (KB 𝓚 bag π B').card := by
          rw [Ph, mul_comm, ← smul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun κ hκ => (card_le_card inter_subset_right).trans (by omega)
        change ls g 𝓚 bag C π B' ≤ _ at l2
        omega
    have h4 : ((DD bag C π 𝓒 Y).erase B).sum (fun B' => (KB 𝓚 bag π B').card) ≤ 1 := by
      rw [← card_biUnion]
      · set 𝓛 := ((DD bag C π 𝓒 Y).erase B).biUnion fun B' => KB 𝓚 bag π B' with h𝓛
        have hL : 𝓛 ⊆ 𝓚 := fun κ hκ => by
          obtain ⟨B', -, h⟩ := mem_biUnion.1 hκ; exact KB_sub B' h
        have h7 := H.tet.pairs (Wp bag C π B)ᶜ hL
        have h8 : ∀ κ ∈ 𝓛, κ ∩ (Wp bag C π B)ᶜ = κ := by
          intro κ hκ
          obtain ⟨B', hB', h⟩ := mem_biUnion.1 hκ
          obtain ⟨hne, hB'⟩ := mem_erase.1 hB'
          refine inter_eq_left.2 fun p hp => mem_compl.2 fun h9 => hne ?_
          obtain ⟨a1, a2, a3, -⟩ := H.DDB hB
          obtain ⟨b1, b2, -, -⟩ := H.DDB hB'
          obtain ⟨c1, c2⟩ := mem_Wp.1 h9
          exact H.inter B' b1 B a1 _ Y (fun h => c2 (by rw [h]; exact a3)) ((mem_KB.1 h).2.2 p hp) b2 c1 a2
        rw [sum_congr rfl fun κ hκ => by rw [h8 κ hκ, H.tet.c4 κ (hL hκ)], sum_const, smul_eq_mul] at h7
        have h8 : (Wp bag C π B)ᶜ.card * ((Wp bag C π B)ᶜ.card - 1) ≤ 5 * 4 := Nat.mul_le_mul h5 (by omega)
        omega
      · intro B₁ hB₁ B₂ hB₂ hne
        rw [Function.onFun, disjoint_left]
        intro κ h h'
        exact hne (H.uniq (mem_KB.1 h).2.1 (mem_DD.1 (mem_of_mem_erase (mem_coe.1 hB₁))).1
          (mem_DD.1 (mem_of_mem_erase (mem_coe.1 hB₂))).1 (mem_KB.1 h).2.2 (mem_KB.1 h').2.2)
    omega
  push Not at hex
  have h1 := sum_le_sum fun B (hB : B ∈ DD bag C π 𝓒 Y) => H.ptC hY hB fun h => absurd (hex B hB h.1) (by omega)
  simp only [sum_add_distrib, ← mul_sum] at h1
  rw [← card_filter] at h1
  have h2 : (DD bag C π 𝓒 Y).filter (fun B => B ∈ Sq bag C M π 𝓒 Y) = Sq bag C M π 𝓒 Y := by
    ext B; rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
  rw [h2] at h1
  have h3 := H.sum_Fl Y
  have h4 := H.card_Sq hY
  obtain ⟨s1, s2⟩ := H.sizes Y
  rw [ite_eq_left hY] at s1 s2
  have h5 := H.tet.sum_card (pts bag π Y)
  have hCY := H.C_sub hY
  have e1 : 2 * g * cc π Y = g * ww bag M π Y + 2 * (g * uu bag C M π Y) + 2 * g := by
    calc _ = g * (2 * cc π Y) := by ring
      _ = _ := by rw [s1]; ring
  rcases H.bg.C4 with h6 | ⟨h6, h7⟩
  · have h8 := h3.trans (sum_le_sum_of_subset (filter_subset _ _))
    rw [s2, h6, mul_add, mul_add] at h5
    omega
  · have hC : C ∉ 𝓚.filter fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B := fun h => by
      obtain ⟨-, ⟨p, hp, q, hq, hne⟩, -⟩ := mem_filter.1 h
      exact hne ((mem_pts.1 (hCY hp)).trans (mem_pts.1 (hCY hq)).symm)
    have h8 := sum_le_sum_of_subset (f := fun κ : Finset P => (κ ∩ pts bag π Y).card)
      (insert_subset h7 (filter_subset (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) 𝓚))
    rw [sum_insert hC, inter_eq_left.2 hCY, h6] at h8
    rw [s2, h6, mul_add, mul_add] at h5
    omega

end

end

end ReflCellsSmall.Q
