import ReflCells.LInst

/-! Points and lines of three points: the lines at a point form `g` closed chains of length `μ`. -/

namespace ReflCellsSmall.U

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]

/-- The conditions on points and lines: at every point `g` closed chains of length `μ`, together `m` lines. -/
structure Te (g μ m : ℕ) (𝓚 : Finset (Finset P)) : Prop where
  hm : m = g * μ
  c3 : ∀ κ ∈ 𝓚, κ.card = 3
  dg : ∀ p, (𝓚.filter fun κ => p ∈ κ).card = m
  two : ∀ κ ∈ 𝓚, ∀ p ∈ κ, ∀ q ∈ κ, p ≠ q → (𝓚.filter fun κ => p ∈ κ ∧ q ∈ κ).card = 2
  com : ∀ p, ∀ q ∈ nb3 𝓚 p, (nb3 𝓚 p ∩ nb3 𝓚 q).card ≤ 2
  cut6 : ∀ A : Finset P, 6 ≤ A.card → 6 ≤ Aᶜ.card → 6 * m ≤ (cr3 𝓚 A).card + 24
  cut8 : ∀ A : Finset P, 8 ≤ A.card → 8 ≤ Aᶜ.card → 6 * m ≤ (cr3 𝓚 A).card + 24
  lk : ∀ p, ∃ S : ℕ → ℕ → P, (∀ r j, S r (j + μ) = S r j) ∧
    (∀ r < g, ∀ r' < g, ∀ j < μ, ∀ j' < μ, S r j = S r' j' → r = r' ∧ j = j') ∧ (∀ r j, S r j ≠ p) ∧
    (∀ r j, ({p, S r j, S r (j + 1)} : Finset P) ∈ 𝓚) ∧ ∀ κ ∈ 𝓚, p ∈ κ → ∃ r < g, ∃ j < μ, κ = {p, S r j, S r (j + 1)}

/-- The conditions on the bags; `κ₀` is the turn of the curve. The turn is less than half of `m`. -/
structure Be (g μ m κ₀ : ℕ) (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) : Prop where
  g1 : 1 ≤ g
  m4 : 4 ≤ μ
  m18 : m = 10
  tq : κ₀ ≤ 4
  g2 : 2 ≤ g
  ev : Even m
  surj : Function.Surjective bag
  C2 : 2 ≤ C.card
  C4 : C.card = 2 ∨ C.card = 4 ∧ 2 ≤ (𝓚.filter fun κ => κ ⊆ C).card
  Cb : ∀ p ∈ C, ∀ q, bag q = bag p ↔ q ∈ C
  pr : ∀ p q, p ≠ q → bag p = bag q → p ∉ C → p ∈ M ∧ ∃ κ ∈ 𝓚, p ∈ κ ∧ q ∈ κ ∧ ∃ c ∈ C, c ∈ κ
  le2 : ∀ p, p ∉ C → ∀ q q', q ≠ p → q' ≠ p → bag q = bag p → bag q' = bag p → q = q'
  mt : ∀ p ∈ M, p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p
  few : M.card + 4 ≤ 4 * κ₀
  turn : 2 * κ₀ < m
  po : ∃ c₀ c₁, ∃ Pl : P → P → P → Prop, (∀ p q, p ≠ q → bag p = bag q → p ∉ C → ∃ c, Pl c p q) ∧
    (∀ c p q, Pl c p q → c ∈ C ∧ (c = c₀ ∨ c = c₁) ∧ ∃ κ ∈ 𝓚, p ∈ κ ∧ q ∈ κ ∧ c ∈ κ) ∧
    (μ = 4 → ∀ c q q' s s', Pl c q q' → Pl c s s' → ({c, q', s} : Finset P) ∈ 𝓚 → s = q ∨ s = q')
  adj : ∃ c ∈ C, ∃ c' ∈ C, c' ∈ nb3 𝓚 c
  col : ∀ p ∈ M, ∃ c ∈ C, c ∈ nb3 𝓚 p
  arc : M.card = 12 → ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ ∃ F ⊆ M, ∃ F' ⊆ M, F.card = 6 ∧ F'.card = 6 ∧
    (∀ q ∈ F, ∃ q' ∈ F, ({c, q, q'} : Finset P) ∈ 𝓚) ∧ ∀ q ∈ F', ∃ q' ∈ F', ({c', q, q'} : Finset P) ∈ 𝓚

variable {g μ m κ₀ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- Points, lines, bags, parts and blocks. -/
structure Ce (g μ m κ₀ : ℕ) (𝓚 : Finset (Finset P)) (bag : P → V) (C M : Finset P) (π : V → Q) (𝓒 : Finset (Finset Q)) : Prop where
  tet : Te g μ m 𝓚
  bg : Be g μ m κ₀ 𝓚 bag C M
  surj : Function.Surjective π
  two_le : ∀ B ∈ 𝓒, 2 ≤ B.card
  pair : ∀ X Y, X ≠ Y → ∃ B ∈ 𝓒, X ∈ B ∧ Y ∈ B
  inter : ∀ B ∈ 𝓒, ∀ B' ∈ 𝓒, ∀ X Y, X ≠ Y → X ∈ B → Y ∈ B → X ∈ B' → Y ∈ B' → B = B'
  cell : ∀ κ ∈ 𝓚, ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, π (bag p) ≠ π (bag q) → ∀ B ∈ 𝓒, π (bag p) ∈ B → π (bag q) ∈ B →
    π (bag r) ∈ B

lemma Te.sum_card (H : Te g μ m 𝓚) (W : Finset P) : ∑ κ ∈ 𝓚, (κ ∩ W).card = m * W.card := by
  have h1 : ∀ κ ∈ 𝓚, (κ ∩ W).card = ∑ p ∈ W, if p ∈ κ then 1 else 0 := fun κ _ => by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter, H.dg]

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒)
include H

lemma Ce.pt_surj (Y : Q) : ∃ p, π (bag p) = Y := by
  obtain ⟨v, rfl⟩ := H.surj Y
  obtain ⟨p, rfl⟩ := H.bg.surj v
  exact ⟨p, rfl⟩

lemma Ce.cc_pos (Y : Q) : 1 ≤ cc π Y := by
  obtain ⟨v, hv⟩ := H.surj Y
  exact card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩

lemma Ce.small {X : Q} (h : ¬ Big bag C π X) : cc π X = 1 ∧ ∀ c ∈ C, π (bag c) ≠ X := by
  rw [Big, not_or] at h
  refine ⟨by have := H.cc_pos X; omega, fun c hc e => h.2 ⟨c, hc, e⟩⟩

/-- The bags of points and parts. -/
lemma Ce.sizes (Y : Q) : 2 * cc π Y = ww bag M π Y + 2 * uu bag C M π Y + (if ∃ c ∈ C, π (bag c) = Y then 2 else 0) ∧
    (pts bag π Y).card = ww bag M π Y + uu bag C M π Y + if ∃ c ∈ C, π (bag c) = Y then C.card else 0 := by
  have K := H.bg
  let gg : P → ℕ := fun p => if p ∈ C then 0 else if p ∈ M then 1 else 2
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by have := K.C2; omega : 0 < C.card)
  have hg : ∀ v, ∑ p ∈ univ.filter (fun p => bag p = v), gg p = if v = bag c₀ then 0 else 2 := by
    intro v
    obtain ⟨p, rfl⟩ := K.surj v
    by_cases hp : p ∈ C
    · rw [ite_eq_left ((K.Cb c₀ hc₀ p).2 hp)]
      refine sum_eq_zero fun q hq => ?_
      have : q ∈ C := (K.Cb p hp q).1 (mem_filter.1 hq).2
      simp [gg, this]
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
        simp [gg, hp, hq, m1, m2]
      · have h1 : univ.filter (fun x => bag x = bag p) = {p} := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          refine ⟨fun hx => by_contra fun h' => h ⟨x, h', hx⟩, fun h => by rw [h]⟩
        have m1 : p ∉ M := fun h' => h (K.mt p h').2
        rw [h1, sum_singleton]
        simp [gg, hp, m1]
  have h1 : ∑ p ∈ pts bag π Y, gg p = ∑ v ∈ univ.filter (fun v => π v = Y), if v = bag c₀ then 0 else 2 := by
    rw [← sum_fiberwise_of_maps_to (s := pts bag π Y) (t := univ.filter fun v => π v = Y) (g := bag)
      fun p hp => mem_filter.2 ⟨mem_univ _, mem_pts.1 hp⟩]
    refine sum_congr rfl fun v hv => ?_
    rw [← hg v]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_pts]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (mem_filter.1 hv).2, h⟩⟩
  have h2 : ∑ p ∈ pts bag π Y, gg p = ww bag M π Y + 2 * uu bag C M π Y := by
    have : ∀ p, gg p = (if p ∈ M then 1 else 0) + 2 * if p ∉ C ∧ p ∉ M then 1 else 0 := fun p => by
      by_cases h3 : p ∈ M
      · simp [gg, h3, (K.mt p h3).1]
      · by_cases h4 : p ∈ C <;> simp [gg, h3, h4]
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

lemma Ce.small_pts {X : Q} (h : ¬ Big bag C π X) : (pts bag π X).card ≤ 2 ∧
    ww bag M π X + 2 * uu bag C M π X = 2 ∧ (pts bag π X).card = ww bag M π X + uu bag C M π X := by
  obtain ⟨h1, h2⟩ := H.sizes X
  obtain ⟨h3, h4⟩ := H.small h
  have h5 : ¬ ∃ c ∈ C, π (bag c) = X := fun ⟨c, hc, e⟩ => h4 c hc e
  rw [ite_eq_right h5] at h1 h2
  omega

/-- A cell at a small part meets another part. -/
lemma Ce.cross {X : Q} (h : ¬ Big bag C π X) {κ : Finset P} (hκ : κ ∈ 𝓚) {p : P} (hp : p ∈ κ) (e : π (bag p) = X) :
    Cr bag π κ := by
  by_contra hno
  have : κ ⊆ pts bag π X := fun q hq => mem_pts.2 (by
    by_contra h1
    exact hno ⟨p, hp, q, hq, fun h2 => h1 (by rw [← h2, e])⟩)
  have h1 := card_le_card this
  rw [H.tet.c3 κ hκ] at h1
  have := (H.small_pts h).1
  omega

lemma Ce.block {κ : Finset P} (hκ : κ ∈ 𝓚) (h : Cr bag π κ) : ∃ B ∈ 𝓒, In bag π κ B := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  obtain ⟨B, hB, h1, h2⟩ := H.pair _ _ hne
  exact ⟨B, hB, fun r hr => H.cell κ hκ p hp q hq r hr hne B hB h1 h2⟩

lemma Ce.uniq {κ : Finset P} (h : Cr bag π κ) {B B' : Finset Q} (hB : B ∈ 𝓒) (hB' : B' ∈ 𝓒) (h1 : In bag π κ B)
    (h2 : In bag π κ B') : B = B' := by
  obtain ⟨p, hp, q, hq, hne⟩ := h
  exact H.inter B hB B' hB' _ _ hne (h1 p hp) (h1 q hq) (h2 p hp) (h2 q hq)

lemma Ce.split (B : Finset Q) (T : Finset P) : (T ∩ Wp bag C π B).card = ∑ X ∈ Sm bag C π B, (T ∩ pts bag π X).card := by
  have h : ∀ p ∈ T ∩ Wp bag C π B, π (bag p) ∈ Sm bag C π B := fun p hp => (mem_filter.1 (mem_inter.1 hp).2).2
  rw [card_eq_sum_card_fiberwise (f := fun p => π (bag p)) (t := Sm bag C π B) fun p hp => mem_coe.2 (h p (mem_coe.1 hp))]
  refine sum_congr rfl fun X hX => ?_
  congr 1; ext p
  simp only [mem_filter, mem_inter, mem_pts, Wp, mem_univ, true_and]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hX⟩, h.2⟩⟩

lemma Ce.W_card (B : Finset Q) : (Wp bag C π B).card = ∑ X ∈ Sm bag C π B, (pts bag π X).card := by
  have := H.split B univ
  simpa using this

lemma Ce.pts_pos (X : Q) : 1 ≤ (pts bag π X).card := by
  obtain ⟨p, hp⟩ := H.pt_surj X
  exact card_pos.2 ⟨p, mem_pts.2 hp⟩

lemma Ce.W_ge (B : Finset Q) : (Sm bag C π B).card ≤ (Wp bag C π B).card := by
  rw [H.W_card, card_eq_sum_ones]
  exact sum_le_sum fun X _ => H.pts_pos X

lemma Ce.Ph_eq (B : Finset Q) : Ph 𝓚 bag C π B = ∑ X ∈ Sm bag C π B, Flg 𝓚 bag π X B := by
  unfold Ph Flg
  rw [sum_congr rfl fun κ _ => H.split B κ, sum_comm]
  rfl

lemma Ce.Fl_le (X : Q) (B : Finset Q) : Flg 𝓚 bag π X B ≤ m * (pts bag π X).card := by
  rw [← H.tet.sum_card]
  exact sum_le_sum_of_subset (filter_subset _ _)

lemma Ce.out (B : Finset Q) : ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card + Ph 𝓚 bag C π B = m * (Wp bag C π B).card := by
  rw [← H.tet.sum_card, Ph, sum_sdiff (KB_sub B)]

lemma Ce.lag_le (B : Finset Q) : lag 𝓚 bag C π B ≤ 2 * Ph 𝓚 bag C π B ∧
    lag 𝓚 bag C π B + m * (Wp bag C π B).card ≤ 2 * m * (Sm bag C π B).card + Ph 𝓚 bag C π B := by
  rw [H.Ph_eq, H.W_card, lag]
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun X _ => Nat.mul_le_mul_right _ ?_
    have := H.pts_pos X
    omega
  · rw [show 2 * m * (Sm bag C π B).card = ∑ X ∈ Sm bag C π B, 2 * m by rw [sum_const, smul_eq_mul, mul_comm],
      mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun X hX => ?_
    have h1 := H.pts_pos X
    have h2 := (H.small_pts (mem_Sm.1 hX).2).1
    have h3 := H.Fl_le X B
    generalize (pts bag π X).card = a at *
    obtain h | h : a = 1 ∨ a = 2 := by omega
    · subst h; omega
    · subst h; omega

lemma Ce.many {B : Finset Q} (h : 2 ≤ (B.filter fun X => Big bag C π X).card) :
    lag 𝓚 bag C π B ≤ 2 * m * wt B.card := by
  have h1 := (H.lag_le B).2
  have h2 := H.out (C := C) B
  have h3 : (B.filter fun X => Big bag C π X).card + (Sm bag C π B).card = B.card := card_filter_add_card_filter_not _
  have h4 : 2 * m * (Sm bag C π B).card ≤ 2 * m * wt B.card := Nat.mul_le_mul_left _ (by unfold wt; omega)
  omega

end

/-! ### One big part -/

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒) {Y : Q} {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y)
include H hB

lemma Ce.DDB : B ∈ 𝓒 ∧ Y ∈ B ∧ Big bag C π Y ∧ ∀ X ∈ B, X ∉ Sm bag C π B → X = Y := by
  obtain ⟨h1, h2⟩ := mem_DD.1 hB
  have hY : Y ∈ B.filter (fun X => Big bag C π X) := by rw [h2]; simp
  refine ⟨h1, (mem_filter.1 hY).1, (mem_filter.1 hY).2, fun X hX h => ?_⟩
  have : X ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨hX, by_contra fun h' => h (mem_Sm.2 ⟨hX, h'⟩)⟩
  rw [h2, mem_singleton] at this
  exact this

lemma Ce.sumY {κ : Finset P} (hκ : κ ∈ KB 𝓚 bag π B) : (κ ∩ Wp bag C π B).card + (κ ∩ pts bag π Y).card = 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := H.DDB hB
  obtain ⟨k1, k2, k3⟩ := mem_KB.1 hκ
  rw [← H.tet.c3 κ k1, ← card_union_of_disjoint]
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

lemma Ce.FlY : Flg 𝓚 bag π Y B = ∑ κ ∈ KB 𝓚 bag π B, (3 - (κ ∩ Wp bag C π B).card) ∧
    Flg 𝓚 bag π Y B + Ph 𝓚 bag C π B = 3 * (KB 𝓚 bag π B).card := by
  constructor
  · exact sum_congr rfl fun κ hκ => by have := H.sumY hB hκ; omega
  · rw [mul_comm, ← smul_eq_mul, ← sum_const, Ph, ← sum_congr rfl fun κ hκ => H.sumY hB hκ, sum_add_distrib, add_comm]
    rfl

/-- **The loss** of a block with one big part. -/
lemma Ce.loss {δ : ℕ} (hδ : δ = lag 𝓚 bag C π B - 2 * m * wt B.card) (h0 : 0 < δ) :
    δ ≤ 2 * m ∧ δ ≤ 2 * Ph 𝓚 bag C π B ∧ δ + m * (Wp bag C π B).card ≤ 2 * m + Ph 𝓚 bag C π B ∧
    ((Sm bag C π B).card = 1 ∧ δ = lag 𝓚 bag C π B ∨ 3 ≤ (Wp bag C π B).card) := by
  obtain ⟨h1, h2⟩ := H.lag_le B
  have h3 : (B.filter fun X => Big bag C π X).card + (Sm bag C π B).card = B.card := card_filter_add_card_filter_not _
  have h4 := H.two_le B (H.DDB hB).1
  rw [(mem_DD.1 hB).2, card_singleton] at h3
  have h6 := H.out (C := C) B
  have h7 : wt B.card + 1 = (Sm bag C π B).card := by
    by_contra h
    have : 2 * m * (Sm bag C π B).card ≤ 2 * m * wt B.card := Nat.mul_le_mul_left _ (by unfold wt at *; omega)
    omega
  have h8 : 2 * m * (Sm bag C π B).card = 2 * m * wt B.card + 2 * m := by rw [← h7]; ring
  have h9 := H.W_ge B
  refine ⟨by omega, by omega, by omega, ?_⟩
  by_cases h10 : (Sm bag C π B).card = 1
  · left
    have : wt B.card = 0 := by omega
    rw [this, mul_zero, Nat.sub_zero] at hδ
    exact ⟨h10, hδ⟩
  · right; unfold wt at h7; omega

/-- One small part. -/
lemma Ce.one_part (h1 : (Sm bag C π B).card = 1) : ∃ X, X ≠ Y ∧ B = {Y, X} ∧ ¬ Big bag C π X ∧ Wp bag C π B = pts bag π X ∧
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
lemma Ce.cross_one {X : Q} (hX : Wp bag C π B = pts bag π X) {κ : Finset P} (hκ : κ ∈ KB 𝓚 bag π B) :
    1 ≤ (κ ∩ Wp bag C π B).card := by
  have h1 := H.sumY hB hκ
  obtain ⟨k1, ⟨p, hp, q, hq, hne⟩, k3⟩ := mem_KB.1 hκ
  by_contra h
  have h2 : κ ∩ pts bag π Y = κ := eq_of_subset_of_card_le inter_subset_left (by rw [H.tet.c3 κ k1]; omega)
  have h3 : ∀ p ∈ κ, π (bag p) = Y := fun p hp => mem_pts.1 (inter_eq_left.1 h2 hp)
  exact hne ((h3 p hp).trans (h3 q hq).symm)

end

end ReflCellsSmall.U
