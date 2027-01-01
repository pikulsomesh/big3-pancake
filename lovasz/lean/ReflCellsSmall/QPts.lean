import ReflCells.Bound

/-! Points and cells, every point in `g ≥ 5` cells: a cell has four points, two points are in at most one cell, and three
points that are pairwise in a common cell are in one cell. -/

namespace ReflCellsSmall.Q

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]

/-- The conditions on points and cells. -/
structure Tg (g : ℕ) (𝓚 : Finset (Finset P)) : Prop where
  c4 : ∀ κ ∈ 𝓚, κ.card = 4
  dg : ∀ p, (𝓚.filter fun κ => p ∈ κ).card = g
  one : ∀ κ ∈ 𝓚, ∀ κ' ∈ 𝓚, ∀ p q, p ≠ q → p ∈ κ → q ∈ κ → p ∈ κ' → q ∈ κ' → κ = κ'
  tri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∀ κ ∈ 𝓚, ∀ κ₁ ∈ 𝓚, ∀ κ₂ ∈ 𝓚, x ∈ κ → y ∈ κ → x ∈ κ₁ → z ∈ κ₁ →
    y ∈ κ₂ → z ∈ κ₂ → z ∈ κ
  cut6 : ∀ A : Finset P, 6 ≤ A.card → 6 ≤ Aᶜ.card → 18 * g ≤ cut 𝓚 A + 24

/-- The conditions on the bags. -/
structure Bh (g : ℕ) (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) : Prop where
  surj : Function.Surjective bag
  C2 : 2 ≤ C.card
  C4 : C.card = 2 ∨ C.card = 4 ∧ C ∈ 𝓚
  Cb : ∀ p ∈ C, ∀ q, bag q = bag p ↔ q ∈ C
  pr : ∀ p q, p ≠ q → bag p = bag q → p ∉ C → p ∈ M ∧ ∃ κ ∈ 𝓚, p ∈ κ ∧ q ∈ κ ∧ ∃ c ∈ C, c ∈ κ
  le2 : ∀ p, p ∉ C → ∀ q q', q ≠ p → q' ≠ p → bag q = bag p → bag q' = bag p → q = q'
  mt : ∀ p ∈ M, p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p
  few : M.card + 4 ≤ 4 * g
  tr3 : ∀ κ ∈ 𝓚, ∀ x ∈ κ, ∀ y ∈ κ, ∀ z ∈ κ, x ≠ y → x ≠ z → y ≠ z → x ∈ M → y ∈ M → z ∈ M → ∃ c ∈ C, c ∈ κ
  adj : ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ ∃ κ ∈ 𝓚, c ∈ κ ∧ c' ∈ κ

variable {g : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- Points, cells, bags, parts and blocks. -/
structure Cy (g : ℕ) (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) (π : V → Q) (𝓒 : Finset (Finset Q)) : Prop where
  g5 : 4 ≤ g
  tet : Tg g 𝓚
  bg : Bh g 𝓚 bag C M
  surj : Function.Surjective π
  two_le : ∀ B ∈ 𝓒, 2 ≤ B.card
  pair : ∀ X Y, X ≠ Y → ∃ B ∈ 𝓒, X ∈ B ∧ Y ∈ B
  inter : ∀ B ∈ 𝓒, ∀ B' ∈ 𝓒, ∀ X Y, X ≠ Y → X ∈ B → Y ∈ B → X ∈ B' → Y ∈ B' → B = B'
  cell : ∀ κ ∈ 𝓚, ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, π (bag p) ≠ π (bag q) → ∀ B ∈ 𝓒, π (bag p) ∈ B → π (bag q) ∈ B →
    π (bag r) ∈ B

section
variable (H : Tg g 𝓚)
include H

lemma Tg.sum_card (W : Finset P) : ∑ κ ∈ 𝓚, (κ ∩ W).card = g * W.card := by
  have h1 : ∀ κ ∈ 𝓚, (κ ∩ W).card = ∑ p ∈ W, if p ∈ κ then 1 else 0 := fun κ _ => by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter, H.dg]

/-- The pairs of points of a set. -/
lemma Tg.pairs (A : Finset P) {𝓛 : Finset (Finset P)} (hL : 𝓛 ⊆ 𝓚) :
    ∑ κ ∈ 𝓛, (κ ∩ A).card * ((κ ∩ A).card - 1) ≤ A.card * (A.card - 1) := by
  have e : ∀ B : Finset P, B.card * (B.card - 1) = B.offDiag.card := fun B => by
    rw [offDiag_card, Nat.mul_sub_one]
  rw [e A, sum_congr rfl fun κ _ => e (κ ∩ A), ← card_biUnion]
  · refine card_le_card fun x hx => ?_
    obtain ⟨κ, -, h⟩ := mem_biUnion.1 hx
    simp only [mem_offDiag, mem_inter] at h ⊢
    exact ⟨h.1.2, h.2.1.2, h.2.2⟩
  · intro κ hκ κ' hκ' hne
    rw [Function.onFun, disjoint_left]
    intro x h h'
    simp only [mem_offDiag, mem_inter] at h h'
    exact hne (H.one κ (hL hκ) κ' (hL hκ') _ _ h.2.2 h.1.1 h.2.1.1 h'.1.1 h'.2.1.1)

/-- Five points are not pairwise in common cells. -/
lemma Tg.pairs5 (A : Finset P) {𝓛 : Finset (Finset P)} (hL : 𝓛 ⊆ 𝓚) (h5 : A.card = 5) :
    ∑ κ ∈ 𝓛, (κ ∩ A).card * ((κ ∩ A).card - 1) ≤ 18 := by
  have e : ∀ B : Finset P, B.card * (B.card - 1) = B.offDiag.card := fun B => by
    rw [offDiag_card, Nat.mul_sub_one]
  have h1 : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∀ κ ∈ 𝓚, ¬ (x ∈ κ ∧ y ∈ κ) := by
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < A.card)
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < A.card) x
    obtain ⟨κ, k1, k2, k3⟩ := hno x hx y hy hyx.symm
    have : A ⊆ κ := by
      intro z hz
      by_cases h1 : z = x
      · rw [h1]; exact k2
      by_cases h2 : z = y
      · rw [h2]; exact k3
      obtain ⟨κ₁, a1, a2, a3⟩ := hno x hx z hz (Ne.symm h1)
      obtain ⟨κ₂, b1, b2, b3⟩ := hno y hy z hz (Ne.symm h2)
      exact H.tri x y z hyx.symm (Ne.symm h1) (Ne.symm h2) κ k1 κ₁ a1 κ₂ b1 k2 k3 a2 a3 b2 b3
    have := card_le_card this
    rw [H.c4 κ k1] at this; omega
  obtain ⟨x, hx, y, hy, hxy, hno⟩ := h1
  have h2 : ∑ κ ∈ 𝓛, (κ ∩ A).card * ((κ ∩ A).card - 1) ≤ ((A.offDiag.erase (x, y)).erase (y, x)).card := by
    rw [sum_congr rfl fun κ _ => e (κ ∩ A), ← card_biUnion]
    · refine card_le_card fun z hz => ?_
      obtain ⟨κ, h0, h⟩ := mem_biUnion.1 hz
      simp only [mem_offDiag, mem_inter] at h
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, mem_offDiag.2 ⟨h.1.2, h.2.1.2, h.2.2⟩⟩⟩
      · rintro rfl; exact hno κ (hL h0) ⟨h.2.1.1, h.1.1⟩
      · rintro rfl; exact hno κ (hL h0) ⟨h.1.1, h.2.1.1⟩
    · intro κ hκ κ' hκ' hne
      rw [Function.onFun, disjoint_left]
      intro x h h'
      simp only [mem_offDiag, mem_inter] at h h'
      exact hne (H.one κ (hL hκ) κ' (hL hκ') _ _ h.2.2 h.1.1 h.2.1.1 h'.1.1 h'.2.1.1)
  have h3 : (x, y) ∈ A.offDiag := mem_offDiag.2 ⟨hx, hy, hxy⟩
  have h4 : (y, x) ∈ A.offDiag.erase (x, y) :=
    mem_erase.2 ⟨fun h => hxy (congrArg Prod.snd h), mem_offDiag.2 ⟨hy, hx, hxy.symm⟩⟩
  rw [card_erase_of_mem h4, card_erase_of_mem h3, ← e, h5] at h2
  exact h2

/-- The star of a point in some of the cells. -/
lemma Tg.star_ge (p : P) {𝓛 : Finset (Finset P)} (hL : 𝓛 ⊆ 𝓚) :
    ((𝓛.filter fun κ => p ∈ κ).biUnion fun κ => κ.erase p).card = 3 * (𝓛.filter fun κ => p ∈ κ).card := by
  rw [card_biUnion, sum_congr rfl fun κ hκ => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hκ
    rw [card_erase_of_mem h2, H.c4 κ (hL h1)], sum_const, smul_eq_mul, mul_comm]
  intro κ hκ κ' hκ' hne
  rw [Function.onFun, disjoint_left]
  intro q hq hq'
  obtain ⟨h1, h2⟩ := mem_filter.1 hκ
  obtain ⟨h3, h4⟩ := mem_filter.1 hκ'
  obtain ⟨h5, h6⟩ := mem_erase.1 hq
  exact hne (H.one κ (hL h1) κ' (hL h3) p q h5.symm h2 h6 h4 (mem_of_mem_erase hq'))

/-- The points in a cell with one of two points of a cell. -/
lemma Tg.two_stars {c c' : P} (hne : c ≠ c') {κ : Finset P} (hκ : κ ∈ 𝓚) (hc : c ∈ κ) (hc' : c' ∈ κ) :
    ∃ T : Finset P, 6 * g ≤ T.card + 2 ∧ ∀ p ∈ T, ∃ κ ∈ 𝓚, p ∈ κ ∧ (c ∈ κ ∨ c' ∈ κ) := by
  set S := (𝓚.filter fun κ => c ∈ κ).biUnion fun κ => κ.erase c with hS
  set S' := (𝓚.filter fun κ => c' ∈ κ).biUnion fun κ => κ.erase c' with hS'
  have h1 : S.card = 3 * g := by rw [hS, H.star_ge c Subset.rfl, H.dg]
  have h2 : S'.card = 3 * g := by rw [hS', H.star_ge c' Subset.rfl, H.dg]
  have h3 : S ∩ S' ⊆ (κ.erase c).erase c' := by
    intro q hq
    obtain ⟨h4, h5⟩ := mem_inter.1 hq
    obtain ⟨κ₁, a1, a2⟩ := mem_biUnion.1 h4
    obtain ⟨κ₂, b1, b2⟩ := mem_biUnion.1 h5
    rw [mem_filter] at a1 b1
    rw [mem_erase] at a2 b2
    exact mem_erase.2 ⟨b2.1, mem_erase.2 ⟨a2.1, H.tri c c' q hne a2.1.symm b2.1.symm κ hκ κ₁ a1.1 κ₂ b1.1 hc hc' a1.2 a2.2 b1.2 b2.2⟩⟩
  have h4 := card_le_card h3
  rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, hc'⟩), card_erase_of_mem hc, H.c4 κ hκ] at h4
  have h5 := card_union_add_card_inter S S'
  refine ⟨S ∪ S', by omega, fun p hp => ?_⟩
  rcases mem_union.1 hp with hp | hp
  all_goals
    obtain ⟨κ₁, a1, a2⟩ := mem_biUnion.1 hp
    rw [mem_filter] at a1
    rw [mem_erase] at a2
    first | exact ⟨κ₁, a1.1, a2.2, Or.inl a1.2⟩ | exact ⟨κ₁, a1.1, a2.2, Or.inr a1.2⟩

end

section
variable (H : Cy g 𝓚 bag C M π 𝓒)
include H

lemma Cy.pt_surj (Y : Q) : ∃ p, π (bag p) = Y := by
  obtain ⟨v, rfl⟩ := H.surj Y
  obtain ⟨p, rfl⟩ := H.bg.surj v
  exact ⟨p, rfl⟩

lemma Cy.cc_pos (Y : Q) : 1 ≤ cc π Y := by
  obtain ⟨v, hv⟩ := H.surj Y
  exact card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩

lemma Cy.small {X : Q} (h : ¬ Big bag C π X) : cc π X = 1 ∧ ∀ c ∈ C, π (bag c) ≠ X := by
  rw [Big, not_or] at h
  refine ⟨by have := H.cc_pos X; omega, fun c hc e => h.2 ⟨c, hc, e⟩⟩

/-- The bags of points and parts. -/
lemma Cy.sizes (Y : Q) : 2 * cc π Y = ww bag M π Y + 2 * uu bag C M π Y + (if ∃ c ∈ C, π (bag c) = Y then 2 else 0) ∧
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

lemma Cy.small_pts {X : Q} (h : ¬ Big bag C π X) : (pts bag π X).card ≤ 2 ∧
    ww bag M π X + 2 * uu bag C M π X = 2 ∧ (pts bag π X).card = ww bag M π X + uu bag C M π X := by
  obtain ⟨h1, h2⟩ := H.sizes X
  obtain ⟨h3, h4⟩ := H.small h
  have h5 : ¬ ∃ c ∈ C, π (bag c) = X := fun ⟨c, hc, e⟩ => h4 c hc e
  rw [ite_eq_right h5] at h1 h2
  omega

/-- A cell at a small part meets another part. -/
lemma Cy.cross {X : Q} (h : ¬ Big bag C π X) {κ : Finset P} (hκ : κ ∈ 𝓚) {p : P} (hp : p ∈ κ) (e : π (bag p) = X) :
    Cr bag π κ := by
  by_contra hno
  have : κ ⊆ pts bag π X := fun q hq => mem_pts.2 (by
    by_contra h1
    exact hno ⟨p, hp, q, hq, fun h2 => h1 (by rw [← h2, e])⟩)
  have h1 := card_le_card this
  rw [H.tet.c4 κ hκ] at h1
  have := (H.small_pts h).1
  omega

lemma Cy.block {κ : Finset P} (hκ : κ ∈ 𝓚) (h : Cr bag π κ) : ∃ B ∈ 𝓒, In bag π κ B := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  obtain ⟨B, hB, h1, h2⟩ := H.pair _ _ hne
  exact ⟨B, hB, fun r hr => H.cell κ hκ p hp q hq r hr hne B hB h1 h2⟩

lemma Cy.uniq {κ : Finset P} (h : Cr bag π κ) {B B' : Finset Q} (hB : B ∈ 𝓒) (hB' : B' ∈ 𝓒) (h1 : In bag π κ B)
    (h2 : In bag π κ B') : B = B' := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  exact H.inter B hB B' hB' _ _ hne (h1 p hp) (h1 q hq) (h2 p hp) (h2 q hq)

/-- In a cell without points of `C` every bag has at most one point. -/
lemma Cy.inj {κ : Finset P} (hκ : κ ∈ 𝓚) (hC : ∀ c ∈ C, c ∉ κ) {p q : P} (hp : p ∈ κ) (hq : q ∈ κ)
    (e : bag p = bag q) : p = q := by
  by_contra hne
  obtain ⟨-, κ', h1, h2, h3, c, hc, h4⟩ := H.bg.pr p q hne e fun h => hC p h hp
  exact hC c hc (H.tet.one κ' h1 κ hκ p q hne h2 h3 hp hq ▸ h4)

lemma Cy.inj_card {κ : Finset P} (hκ : κ ∈ 𝓚) (hC : ∀ c ∈ C, c ∉ κ) (Y : Q) : (κ ∩ pts bag π Y).card ≤ cc π Y := by
  rw [← card_image_of_injOn (s := κ ∩ pts bag π Y) (f := bag) fun p hp q hq e =>
    H.inj hκ hC (mem_inter.1 (mem_coe.1 hp)).1 (mem_inter.1 (mem_coe.1 hq)).1 e]
  refine card_le_card fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
  exact mem_filter.2 ⟨mem_univ _, mem_pts.1 (mem_inter.1 hp).2⟩

/-- The cells without points of `C` at a set. -/
lemma Cy.free (W : Finset P) : ∑ κ ∈ 𝓚.filter (fun κ => ∀ c ∈ C, c ∉ κ), (κ ∩ W).card + (W ∩ M).card ≤ g * W.card := by
  rw [← H.tet.sum_card W, ← sum_filter_add_sum_filter_not 𝓚 fun κ => ∀ c ∈ C, c ∉ κ]
  refine Nat.add_le_add_left ?_ _
  have : W ∩ M ⊆ (𝓚.filter fun κ => ¬ ∀ c ∈ C, c ∉ κ).biUnion fun κ => κ ∩ W := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_inter.1 hp
    obtain ⟨h3, q, h4, h5⟩ := H.bg.mt p h2
    obtain ⟨-, κ, h6, h7, h8, c, hc, h9⟩ := H.bg.pr p q h4.symm h5.symm h3
    exact mem_biUnion.2 ⟨κ, mem_filter.2 ⟨h6, fun h => h c hc h9⟩, mem_inter.2 ⟨h7, h1⟩⟩
  exact (card_le_card this).trans card_biUnion_le

end

end ReflCellsSmall.Q
