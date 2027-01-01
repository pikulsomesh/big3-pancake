import ReflCellsSmall.Reg

/-! Parts of bags and blocks of parts: how much the blocks lose. -/

namespace ReflCellsSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ReflCells (cut star mt mem_star mem_mt)
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- Points, cells, bags, parts and blocks. -/
structure Cx (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) (π : V → Q) (𝓒 : Finset (Finset Q)) : Prop where
  tet : Tet 𝓚
  bg : Bg 𝓚 bag C M
  surj : Function.Surjective π
  two_le : ∀ B ∈ 𝓒, 2 ≤ B.card
  pair : ∀ X Y, X ≠ Y → ∃ B ∈ 𝓒, X ∈ B ∧ Y ∈ B
  inter : ∀ B ∈ 𝓒, ∀ B' ∈ 𝓒, ∀ X Y, X ≠ Y → X ∈ B → Y ∈ B → X ∈ B' → Y ∈ B' → B = B'
  cell : ∀ κ ∈ 𝓚, ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, π (bag p) ≠ π (bag q) → ∀ B ∈ 𝓒, π (bag p) ∈ B → π (bag q) ∈ B →
    π (bag r) ∈ B

/-- the number of bags of a part -/
noncomputable def cc (π : V → Q) (Y : Q) : ℕ := (univ.filter fun v => π v = Y).card
/-- the points of a part -/
noncomputable def pts (bag : P → V) (π : V → Q) (Y : Q) : Finset P := univ.filter fun p => π (bag p) = Y
/-- parts with two bags, and the part with `C` -/
def Big (bag : P → V) (C : Finset P) (π : V → Q) (Y : Q) : Prop := 2 ≤ cc π Y ∨ ∃ c ∈ C, π (bag c) = Y
/-- a cell inside a block -/
def In (bag : P → V) (π : V → Q) (κ : Finset P) (B : Finset Q) : Prop := ∀ p ∈ κ, π (bag p) ∈ B
/-- a cell that meets two parts -/
def Cr (bag : P → V) (π : V → Q) (κ : Finset P) : Prop := ∃ p ∈ κ, ∃ q ∈ κ, π (bag p) ≠ π (bag q)
/-- all cells at `X` are in `B` -/
def Li (𝓚 : Finset (Finset P)) (bag : P → V) (π : V → Q) (X : Q) (B : Finset Q) : Prop :=
  X ∈ B ∧ ∀ κ ∈ 𝓚, ∀ p ∈ κ, π (bag p) = X → In bag π κ B
/-- a cell at `X` is in `B` -/
def Re (𝓚 : Finset (Finset P)) (bag : P → V) (π : V → Q) (X : Q) (B : Finset Q) : Prop :=
  ∃ κ ∈ 𝓚, Cr bag π κ ∧ In bag π κ B ∧ ∃ p ∈ κ, π (bag p) = X

/-- the points of `M` in a part, and the points outside `C ∪ M` -/
noncomputable def ww (bag : P → V) (M : Finset P) (π : V → Q) (Y : Q) : ℕ := (pts bag π Y ∩ M).card
noncomputable def uu (bag : P → V) (C M : Finset P) (π : V → Q) (Y : Q) : ℕ := ((pts bag π Y \ C) \ M).card

/-- Every small part gives 2 to its blocks. -/
structure Load (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (𝓒 : Finset (Finset Q))
    (f : Q → Finset Q → ℕ) : Prop where
  two : ∀ X, ¬ Big bag C π X → ∑ B ∈ 𝓒, f X B = 2
  cs : ∀ X, ¬ Big bag C π X → ∀ B ∈ 𝓒, f X B = 0 ∨ (f X B = 2 ∧ Li 𝓚 bag π X B) ∨
    (f X B = 1 ∧ ¬ Li 𝓚 bag π X B ∧ Re 𝓚 bag π X B ∧ ∃ B' ∈ 𝓒, B' ≠ B ∧ Re 𝓚 bag π X B')

lemma mem_pts {Y : Q} {p : P} : p ∈ pts bag π Y ↔ π (bag p) = Y := by simp [pts]

section
variable (H : Cx 𝓚 bag C M π 𝓒)
include H

lemma Cx.pt_surj (Y : Q) : ∃ p, π (bag p) = Y := by
  obtain ⟨v, rfl⟩ := H.surj Y
  obtain ⟨p, rfl⟩ := H.bg.surj v
  exact ⟨p, rfl⟩

lemma Cx.cc_pos (Y : Q) : 1 ≤ cc π Y := by
  obtain ⟨v, hv⟩ := H.surj Y
  exact card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩

lemma Cx.small {X : Q} (h : ¬ Big bag C π X) : cc π X = 1 ∧ ∀ c ∈ C, π (bag c) ≠ X := by
  rw [Big, not_or] at h
  refine ⟨by have := H.cc_pos X; omega, fun c hc e => h.2 ⟨c, hc, e⟩⟩

/-- The bags of points and parts. -/
lemma Cx.sizes (Y : Q) : 2 * cc π Y = ww bag M π Y + 2 * uu bag C M π Y + (if ∃ c ∈ C, π (bag c) = Y then 2 else 0) ∧
    (pts bag π Y).card = ww bag M π Y + uu bag C M π Y + if ∃ c ∈ C, π (bag c) = Y then C.card else 0 := by
  have K := H.bg
  let g : P → ℕ := fun p => if p ∈ C then 0 else if p ∈ M then 1 else 2
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by have := K.C2; omega : 0 < C.card)
  have hg : ∀ v, ∑ p ∈ univ.filter (fun p => bag p = v), g p = if v = bag c₀ then 0 else 2 := by
    intro v
    obtain ⟨p, rfl⟩ := K.surj v
    by_cases hp : p ∈ C
    · rw [ite_eq_left ((K.Cb c₀ hc₀ p).2 hp)]
      refine sum_eq_zero fun q hq => ?_
      have : q ∈ C := (K.Cb p hp q).1 (mem_filter.1 hq).2
      simp [g, this]
    · rw [ite_eq_right fun h => hp ((K.Cb c₀ hc₀ p).1 h)]
      by_cases h : ∃ q, q ≠ p ∧ bag q = bag p
      · obtain ⟨q, hqp, e⟩ := h
        have hq : q ∉ C := fun h => hp ((K.Cb q h p).1 e.symm)
        have h1 : univ.filter (fun x => bag x = bag p) = {p, q} := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · intro hx
            by_cases h : x = p
            · exact Or.inl h
            · exact Or.inr (K.le2 p hp x q h hqp hx e)
          · rintro (rfl | rfl); exacts [rfl, e]
        have m1 := (K.pr p q hqp.symm e.symm hp).1
        have m2 := (K.pr q p hqp e hq).1
        rw [h1, sum_pair hqp.symm]
        simp [g, hp, hq, m1, m2]
      · have h1 : univ.filter (fun x => bag x = bag p) = {p} := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          refine ⟨fun hx => by_contra fun h' => h ⟨x, h', hx⟩, fun h => by rw [h]⟩
        have m1 : p ∉ M := fun h' => h (K.mt p h').2
        rw [h1, sum_singleton]
        simp [g, hp, m1]
  have h1 : ∑ p ∈ pts bag π Y, g p = ∑ v ∈ univ.filter (fun v => π v = Y), if v = bag c₀ then 0 else 2 := by
    rw [← sum_fiberwise_of_maps_to (s := pts bag π Y) (t := univ.filter fun v => π v = Y) (g := bag)
      fun p hp => mem_filter.2 ⟨mem_univ _, mem_pts.1 hp⟩]
    refine sum_congr rfl fun v hv => ?_
    rw [← hg v]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_pts]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (mem_filter.1 hv).2, h⟩⟩
  have h2 : ∑ p ∈ pts bag π Y, g p = ww bag M π Y + 2 * uu bag C M π Y := by
    have : ∀ p, g p = (if p ∈ M then 1 else 0) + 2 * if p ∉ C ∧ p ∉ M then 1 else 0 := fun p => by
      by_cases h3 : p ∈ M
      · simp [g, h3, (K.mt p h3).1]
      · by_cases h4 : p ∈ C <;> simp [g, h3, h4]
    simp only [this]
    rw [sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter, filter_mem_eq_inter, ww, uu]
    congr 3
    ext p; simp [and_assoc]
  have hC : (∃ c ∈ C, π (bag c) = Y) → π (bag c₀) = Y ∧ C ⊆ pts bag π Y := by
    rintro ⟨c, hc, rfl⟩
    exact ⟨by rw [(K.Cb c hc c₀).2 hc₀], fun x hx => mem_pts.2 (by rw [(K.Cb c hc x).2 hx])⟩
  have h5 : (pts bag π Y).card = ww bag M π Y + uu bag C M π Y + (pts bag π Y ∩ C).card := by
    have e1 := card_sdiff_add_card_inter (pts bag π Y) C
    have e2 := card_sdiff_add_card_inter (pts bag π Y \ C) M
    have e3 : (pts bag π Y \ C) ∩ M = pts bag π Y ∩ M := by
      ext p; simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (K.mt p h.2).1⟩, h.2⟩⟩
    rw [e3] at e2
    unfold ww uu; omega
  rw [h1] at h2
  split_ifs with h
  · obtain ⟨h3, h4⟩ := hC h
    have h6 : bag c₀ ∈ univ.filter fun v => π v = Y := mem_filter.2 ⟨mem_univ _, h3⟩
    rw [← add_sum_erase _ _ h6, ite_eq_left rfl, sum_congr rfl fun v hv => ite_eq_right (ne_of_mem_erase hv),
      sum_const, card_erase_of_mem h6] at h2
    have := H.cc_pos Y
    rw [inter_eq_right.2 h4] at h5
    change 0 + (cc π Y - 1) • 2 = _ at h2
    rw [smul_eq_mul] at h2
    constructor <;> omega
  · have h6 : ∀ v ∈ univ.filter fun v => π v = Y, v ≠ bag c₀ := fun v hv e =>
      h ⟨c₀, hc₀, by rw [← e]; exact (mem_filter.1 hv).2⟩
    rw [sum_congr rfl fun v hv => ite_eq_right (h6 v hv), sum_const] at h2
    change (cc π Y) • 2 = _ at h2
    rw [smul_eq_mul] at h2
    have h7 : pts bag π Y ∩ C = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro p hp
      obtain ⟨h8, h9⟩ := mem_inter.1 hp
      exact h ⟨p, h9, mem_pts.1 h8⟩
    rw [h7, card_empty] at h5
    constructor <;> omega

lemma Cx.small_pts {X : Q} (h : ¬ Big bag C π X) : (pts bag π X).card ≤ 2 ∧
    ww bag M π X + 2 * uu bag C M π X = 2 ∧ (pts bag π X).card = ww bag M π X + uu bag C M π X := by
  obtain ⟨h1, h2⟩ := H.sizes X
  obtain ⟨h3, h4⟩ := H.small h
  have h5 : ¬ ∃ c ∈ C, π (bag c) = X := fun ⟨c, hc, e⟩ => h4 c hc e
  rw [ite_eq_right h5] at h1 h2
  omega

/-- A cell at a small part meets another part. -/
lemma Cx.cross {X : Q} (h : ¬ Big bag C π X) {κ : Finset P} (hκ : κ ∈ 𝓚) {p : P} (hp : p ∈ κ) (e : π (bag p) = X) :
    Cr bag π κ := by
  by_contra hno
  have : κ ⊆ pts bag π X := fun q hq => mem_pts.2 (by
    by_contra h1
    exact hno ⟨p, hp, q, hq, fun h2 => h1 (by rw [← h2, e])⟩)
  have h1 := card_le_card this
  rw [H.tet.c4 κ hκ] at h1
  have := (H.small_pts h).1
  omega

lemma Cx.block {κ : Finset P} (hκ : κ ∈ 𝓚) (h : Cr bag π κ) : ∃ B ∈ 𝓒, In bag π κ B := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  obtain ⟨B, hB, h1, h2⟩ := H.pair _ _ hne
  exact ⟨B, hB, fun r hr => H.cell κ hκ p hp q hq r hr hne B hB h1 h2⟩

lemma Cx.uniq {κ : Finset P} (h : Cr bag π κ) {B B' : Finset Q} (hB : B ∈ 𝓒) (hB' : B' ∈ 𝓒) (h1 : In bag π κ B)
    (h2 : In bag π κ B') : B = B' := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  exact H.inter B hB B' hB' _ _ hne (h1 p hp) (h1 q hq) (h2 p hp) (h2 q hq)

lemma Cx.exists_load : ∃ f, Load 𝓚 bag C π 𝓒 f := by
  have key : ∀ X, ∃ f : Finset Q → ℕ, ¬ Big bag C π X → ∑ B ∈ 𝓒, f B = 2 ∧
      ∀ B ∈ 𝓒, f B = 0 ∨ (f B = 2 ∧ Li 𝓚 bag π X B) ∨
        (f B = 1 ∧ ¬ Li 𝓚 bag π X B ∧ Re 𝓚 bag π X B ∧ ∃ B' ∈ 𝓒, B' ≠ B ∧ Re 𝓚 bag π X B') := by
    intro X
    by_cases h : Big bag C π X
    · exact ⟨fun _ => 0, fun h' => absurd h h'⟩
    by_cases hl : ∃ B ∈ 𝓒, Li 𝓚 bag π X B
    · obtain ⟨B₀, hB₀, h1⟩ := hl
      refine ⟨fun B => if B = B₀ then 2 else 0, fun _ => ⟨by rw [sum_ite_eq' 𝓒 B₀, ite_eq_left hB₀], fun B _ => ?_⟩⟩
      by_cases h2 : B = B₀
      · subst h2; right; left; simpa using h1
      · left; simp [h2]
    · push Not at hl
      obtain ⟨p, hp⟩ := H.pt_surj X
      obtain ⟨κ, hκ⟩ := card_pos.1 (by rw [H.tet.d3 p]; norm_num : 0 < (𝓚.filter fun κ => p ∈ κ).card)
      obtain ⟨k1, k2⟩ := mem_filter.1 hκ
      have k3 := H.cross h k1 k2 hp
      obtain ⟨B₁, b1, b2⟩ := H.block k1 k3
      have r1 : Re 𝓚 bag π X B₁ := ⟨κ, k1, k3, b2, p, k2, hp⟩
      have h3 := hl B₁ b1
      have h4 : ∃ κ' ∈ 𝓚, ∃ p ∈ κ', π (bag p) = X ∧ ¬ In bag π κ' B₁ := by
        by_contra hno
        push Not at hno
        exact h3 ⟨hp ▸ b2 p k2, fun κ hκ p hp e => hno κ hκ p hp e⟩
      obtain ⟨κ', l1, p', l2, l3, l4⟩ := h4
      have l5 := H.cross h l1 l2 l3
      obtain ⟨B₂, c1, c2⟩ := H.block l1 l5
      have r2 : Re 𝓚 bag π X B₂ := ⟨κ', l1, l5, c2, p', l2, l3⟩
      have hne : B₁ ≠ B₂ := fun h => l4 (h ▸ c2)
      refine ⟨fun B => (if B = B₁ then 1 else 0) + if B = B₂ then 1 else 0, fun _ => ⟨?_, fun B hB => ?_⟩⟩
      · rw [sum_add_distrib, sum_ite_eq' 𝓒 B₁, sum_ite_eq' 𝓒 B₂, ite_eq_left b1, ite_eq_left c1]
      · by_cases h5 : B = B₁
        · subst h5; right; right
          exact ⟨by simp [hne], hl _ hB, r1, B₂, c1, hne.symm, r2⟩
        · by_cases h6 : B = B₂
          · subst h6; right; right
            exact ⟨by simp [h5], hl _ hB, r2, B₁, b1, hne, r1⟩
          · left; simp [h5, h6]
  choose f hf using key
  exact ⟨f, fun X h => (hf X h).1, fun X h => (hf X h).2⟩

/-- In a cell without points of `C` every bag has at most one point. -/
lemma Cx.inj {κ : Finset P} (hκ : κ ∈ 𝓚) (hC : ∀ c ∈ C, c ∉ κ) {p q : P} (hp : p ∈ κ) (hq : q ∈ κ)
    (e : bag p = bag q) : p = q := by
  by_contra hne
  obtain ⟨-, κ', h1, h2, h3, c, hc, h4⟩ := H.bg.pr p q hne e fun h => hC p h hp
  exact hC c hc (H.tet.one κ' h1 κ hκ p q hne h2 h3 hp hq ▸ h4)

lemma Cx.inj_card {κ : Finset P} (hκ : κ ∈ 𝓚) (hC : ∀ c ∈ C, c ∉ κ) (Y : Q) : (κ ∩ pts bag π Y).card ≤ cc π Y := by
  rw [← card_image_of_injOn (s := κ ∩ pts bag π Y) (f := bag) fun p hp q hq e =>
    H.inj hκ hC (mem_inter.1 (mem_coe.1 hp)).1 (mem_inter.1 (mem_coe.1 hq)).1 e]
  refine card_le_card fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
  exact mem_filter.2 ⟨mem_univ _, mem_pts.1 (mem_inter.1 hp).2⟩

/-- The cells without points of `C` at a set. -/
lemma Cx.free (W : Finset P) : ∑ κ ∈ 𝓚.filter (fun κ => ∀ c ∈ C, c ∉ κ), (κ ∩ W).card + (W ∩ M).card ≤ 2 * W.card := by
  rw [← H.tet.sum_card W, ← sum_filter_add_sum_filter_not 𝓚 fun κ => ∀ c ∈ C, c ∉ κ]
  refine Nat.add_le_add_left ?_ _
  have : W ∩ M ⊆ (𝓚.filter fun κ => ¬ ∀ c ∈ C, c ∉ κ).biUnion fun κ => κ ∩ W := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_inter.1 hp
    obtain ⟨h3, q, h4, h5⟩ := H.bg.mt p h2
    obtain ⟨-, κ, h6, h7, h8, c, hc, h9⟩ := H.bg.pr p q h4.symm h5.symm h3
    exact mem_biUnion.2 ⟨κ, mem_filter.2 ⟨h6, fun h => h c hc h9⟩, mem_inter.2 ⟨h7, h1⟩⟩
  exact (card_le_card this).trans card_biUnion_le

/-- The bags of a set of parts. -/
lemma Cx.bags {S : Finset P} {𝓢 : Finset Q} (h : ∀ p ∈ S, π (bag p) ∈ 𝓢) : (S.image bag).card ≤ ∑ Y ∈ 𝓢, cc π Y := by
  have : S.image bag ⊆ 𝓢.biUnion fun Y => univ.filter fun v => π v = Y := fun v hv => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
    exact mem_biUnion.2 ⟨_, h p hp, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  exact (card_le_card this).trans card_biUnion_le

end

end ReflCellsSmall
