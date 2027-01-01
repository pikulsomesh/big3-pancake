import ReflCubic.Count
import Graphic.Main

/-! There is no normal form. -/

namespace ReflCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open ReflFine (fb mem_fb)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C : Finset P} {m : ℕ}

/-- the number of bags of a part -/
noncomputable def cc (N : Normal (ta tr bag)) (Y : N.P) : ℕ := (univ.filter fun v => N.π v = Y).card

/-- a part that is one bag and has all its neighbours in one block -/
def Lgt (N : Normal (ta tr bag)) (𝓒 : Finset (Finset N.P)) (Y : N.P) : Prop :=
  cc N Y = 1 ∧ ∃ B ∈ 𝓒, Att tr (pa N) Y B

/-- the block of a light part -/
noncomputable def bl (N : Normal (ta tr bag)) (𝓒 : Finset (Finset N.P)) (Y : N.P) : Finset N.P :=
  if h : ∃ B ∈ 𝓒, Att tr (pa N) Y B then h.choose else ∅

/-- the light parts of a block -/
noncomputable def li (N : Normal (ta tr bag)) (𝓒 : Finset (Finset N.P)) (B : Finset N.P) : Finset N.P :=
  univ.filter fun Y => Lgt N 𝓒 Y ∧ bl N 𝓒 Y = B

/-- the blocks in which `Y` is the only part that is not light -/
noncomputable def leaf (N : Normal (ta tr bag)) (𝓒 : Finset (Finset N.P)) (Y : N.P) : Finset (Finset N.P) :=
  𝓒.filter fun B => B \ li N 𝓒 B = {Y}

/-- the other points of a block -/
noncomputable def ar (N : Normal (ta tr bag)) (Y : N.P) (B : Finset N.P) : Finset P :=
  univ.filter fun p => pa N p ∈ B.erase Y

/-- the points outside `Y` and its leaf blocks -/
noncomputable def rst (N : Normal (ta tr bag)) (𝓒 : Finset (Finset N.P)) (Y : N.P) : Finset P :=
  univ.filter fun p => pa N p ≠ Y ∧ ∀ B ∈ leaf N 𝓒 Y, p ∉ ar N Y B

section
variable (H : Bag tr bag C m) (N : Normal (ta tr bag)) {𝓒 : Finset (Finset N.P)} (K : Lin tr (pa N) 𝓒)
include H K

lemma mem_li {B : Finset N.P} {Y : N.P} : Y ∈ li N 𝓒 B ↔ Lgt N 𝓒 Y ∧ bl N 𝓒 Y = B := by simp [li]

lemma bl_spec {Y : N.P} (h : Lgt N 𝓒 Y) : bl N 𝓒 Y ∈ 𝓒 ∧ Att tr (pa N) Y (bl N 𝓒 Y) := by
  have h1 := h.2
  rw [bl, dif_pos h1]; exact h1.choose_spec

lemma pa_surj (Y : N.P) : ∃ p, pa N p = Y := by
  obtain ⟨v, rfl⟩ := N.surj Y
  obtain ⟨p, rfl⟩ := H.surj v
  exact ⟨p, rfl⟩

lemma cc_pos (Y : N.P) : 1 ≤ cc N Y := by
  obtain ⟨v, hv⟩ := N.surj Y
  exact card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, hv⟩⟩

lemma li_sub (B : Finset N.P) : li N 𝓒 B ⊆ B := fun Y h => by
  obtain ⟨h1, rfl⟩ := (mem_li H N K).1 h
  exact (bl_spec H N K h1).2.1

lemma mem_leaf {Y : N.P} {B : Finset N.P} : B ∈ leaf N 𝓒 Y ↔ B ∈ 𝓒 ∧ B \ li N 𝓒 B = {Y} := by simp [leaf]

lemma leaf_att {Y Z : N.P} {B : Finset N.P} (h : B ∈ leaf N 𝓒 Y) (hZ : Z ∈ B.erase Y) :
    Lgt N 𝓒 Z ∧ Att tr (pa N) Z B := by
  obtain ⟨-, h1⟩ := (mem_leaf H N K).1 h
  obtain ⟨h2, h3⟩ := mem_erase.1 hZ
  have h4 : Z ∈ li N 𝓒 B := by
    by_contra h5
    have : Z ∈ B \ li N 𝓒 B := mem_sdiff.2 ⟨h3, h5⟩
    rw [h1, mem_singleton] at this; exact h2 this
  obtain ⟨h5, h6⟩ := (mem_li H N K).1 h4
  exact ⟨h5, h6 ▸ (bl_spec H N K h5).2⟩

lemma leaf_mem {Y : N.P} {B : Finset N.P} (h : B ∈ leaf N 𝓒 Y) : Y ∈ B := by
  have : Y ∈ B \ li N 𝓒 B := by rw [((mem_leaf H N K).1 h).2]; simp
  exact (mem_sdiff.1 this).1

lemma mem_ar {Y : N.P} {B : Finset N.P} {p : P} : p ∈ ar N Y B ↔ pa N p ∈ B.erase Y := by simp [ar]

lemma ar_reg {Y : N.P} {B : Finset N.P} (h : B ∈ leaf N 𝓒 Y) : Reg tr (pts N Y) (ar N Y B) := by
  rintro t ⟨p, hp, hpA⟩ q hq
  have h1 := (leaf_att H N K h ((mem_ar H N K).1 hpA)).2.2 t p hp q hq rfl
  rw [mem_union, mem_ar H N K, mem_erase, mem_pts]
  by_cases h2 : pa N q = Y
  exacts [Or.inr h2, Or.inl ⟨h2, h1⟩]

lemma ar_dis {Y : N.P} {B : Finset N.P} : Disjoint (ar N Y B) (pts N Y) := by
  rw [disjoint_left]
  intro p h1 h2
  exact (mem_erase.1 ((mem_ar H N K).1 h1)).1 ((mem_pts N).1 h2)

lemma ar_ne {Y : N.P} {B : Finset N.P} (h : B ∈ leaf N 𝓒 Y) : (ar N Y B).Nonempty := by
  obtain ⟨Z, hZ, h1⟩ := exists_mem_ne (K.two_le B ((mem_leaf H N K).1 h).1) Y
  obtain ⟨p, rfl⟩ := pa_surj H N K Z
  exact ⟨p, (mem_ar H N K).2 (mem_erase.2 ⟨h1, hZ⟩)⟩

lemma ar_dd {Y : N.P} {B B' : Finset N.P} (h : B ∈ leaf N 𝓒 Y) (h' : B' ∈ leaf N 𝓒 Y) (hne : B ≠ B') :
    Disjoint (ar N Y B) (ar N Y B') := by
  rw [disjoint_left]
  intro p h1 h2
  obtain ⟨h3, h4⟩ := mem_erase.1 ((mem_ar H N K).1 h1)
  obtain ⟨-, h5⟩ := mem_erase.1 ((mem_ar H N K).1 h2)
  exact hne (K.inter B ((mem_leaf H N K).1 h).1 B' ((mem_leaf H N K).1 h').1 _ _ h3 h4 (leaf_mem H N K h) h5
    (leaf_mem H N K h'))

/-- The number of points of a part. -/
lemma card_pts (Y : N.P) : ((pts N Y).card ≤ 2 * cc N Y ∨ ((pts N Y).card + 2 ≤ C.card + 2 * cc N Y ∧ C ⊆ pts N Y)) ∧
    (Disjoint C (pts N Y) → (pts N Y).card ≤ 2 * cc N Y ∧ ((pts N Y).card = 2 * cc N Y →
      ∀ p ∈ pts N Y, p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p)) := by
  have e : (pts N Y).card = ∑ v ∈ univ.filter fun v => N.π v = Y, (fb bag v).card := by
    rw [card_eq_sum_card_fiberwise (f := bag) (t := univ.filter fun v => N.π v = Y)]
    · refine sum_congr rfl fun v hv => ?_
      congr 1
      ext p
      rw [mem_filter, mem_pts, mem_fb, pa]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (mem_filter.1 hv).2, h⟩⟩
    · intro p hp
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_pts N).1 (mem_coe.1 hp)⟩)
  have ne : ∀ v, (fb bag v).Nonempty := fun v => by
    obtain ⟨p, hp⟩ := H.surj v; exact ⟨p, mem_fb.2 hp⟩
  have le2 : (∀ v, N.π v = Y → fb bag v ≠ C) → (pts N Y).card ≤ 2 * cc N Y := by
    intro h
    rw [e, cc, mul_comm]
    exact sum_le_card_nsmul _ _ 2 fun v hv => (H.sm v).resolve_left (h v (mem_filter.1 hv).2)
  have dis : Disjoint C (pts N Y) → ∀ v, N.π v = Y → fb bag v ≠ C := by
    intro h v hv hC
    obtain ⟨p, hp⟩ := ne v
    refine disjoint_left.1 h (hC ▸ hp) ((mem_pts N).2 ?_)
    rw [pa, mem_fb.1 hp, hv]
  refine ⟨?_, fun h => ⟨le2 (dis h), fun h2 p hp => ?_⟩⟩
  · by_cases h : ∀ v, N.π v = Y → fb bag v ≠ C
    · exact Or.inl (le2 h)
    push Not at h
    obtain ⟨v, hv, hC⟩ := h
    right
    constructor
    · have hv' : v ∈ univ.filter fun v => N.π v = Y := mem_filter.2 ⟨mem_univ _, hv⟩
      rw [e, ← add_sum_erase _ _ hv', hC]
      have h1 : ∑ w ∈ (univ.filter fun v => N.π v = Y).erase v, (fb bag w).card ≤
          ((univ.filter fun v => N.π v = Y).erase v).card * 2 := by
        refine sum_le_card_nsmul _ _ 2 fun w hw => (H.sm w).resolve_left fun h => ?_
        obtain ⟨p, hp⟩ := ne w
        have hp' : p ∈ fb bag v := by rw [hC, ← h]; exact hp
        exact (mem_erase.1 hw).1 ((mem_fb.1 hp).symm.trans (mem_fb.1 hp'))
      rw [card_erase_of_mem hv'] at h1
      have h3 := cc_pos H N K Y
      change _ ≤ (cc N Y - 1) * 2 at h1
      omega
    · intro p hp
      rw [← hC] at hp
      rw [mem_pts, pa, mem_fb.1 hp, hv]
  · refine ⟨fun hC => disjoint_left.1 h hC hp, ?_⟩
    have h3 : ∀ v ∈ univ.filter fun v => N.π v = Y, (fb bag v).card ≤ 2 := fun v hv =>
      (H.sm v).resolve_left (dis h v (mem_filter.1 hv).2)
    have h4 : bag p ∈ univ.filter fun v => N.π v = Y := mem_filter.2 ⟨mem_univ _, (mem_pts N).1 hp⟩
    have h5 : (fb bag (bag p)).card = 2 := by
      by_contra h6
      have h7 := sum_lt_sum h3 ⟨bag p, h4, lt_of_le_of_ne (h3 _ h4) h6⟩
      rw [← e, sum_const, smul_eq_mul, h2] at h7
      change _ < cc N Y * 2 at h7
      omega
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne (by rw [h5]; norm_num : 1 < (fb bag (bag p)).card) p
    exact ⟨q, hqp, mem_fb.1 hq⟩

/-- the regions of a part -/
noncomputable def rg (N : Normal (ta tr bag)) (𝓒 : Finset (Finset N.P)) (Y : N.P) : Finset (Option (Finset N.P)) :=
  (leaf N 𝓒 Y).image some ∪ if (rst N 𝓒 Y).Nonempty then {none} else ∅

lemma rg_card (Y : N.P) : (rg N 𝓒 Y).card = (leaf N 𝓒 Y).card + if (rst N 𝓒 Y).Nonempty then 1 else 0 := by
  rw [rg, card_union_of_disjoint, card_image_of_injective _ (Option.some_injective _)]
  · split_ifs <;> simp
  · rw [disjoint_left]; rintro x hx hx'
    obtain ⟨B, -, rfl⟩ := mem_image.1 hx
    split_ifs at hx' <;> simp at hx'

/-- The bound of `Map.tough` for a part. -/
lemma tough' (Y : N.P) (h2 : 2 ≤ (rg N 𝓒 Y).card) :
    2 * m * (rg N 𝓒 Y).card + ((leaf N 𝓒 Y).filter fun B => (ar N Y B).card ≠ 1).card +
      3 * (univ.filter fun t => tr t ⊆ pts N Y).card ≤ m * (pts N Y).card := by
  let A : Option (Finset N.P) → Finset P := fun o => o.elim (rst N 𝓒 Y) (ar N Y)
  have hcase : ∀ i ∈ rg N 𝓒 Y, (∃ B ∈ leaf N 𝓒 Y, i = some B) ∨ (i = none ∧ (rst N 𝓒 Y).Nonempty) := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 h; exact Or.inl ⟨B, hB, rfl⟩
    · split_ifs at h with h'
      · exact Or.inr ⟨mem_singleton.1 h, h'⟩
      · simp at h
  have mr : ∀ {p}, p ∈ rst N 𝓒 Y ↔ pa N p ≠ Y ∧ ∀ B ∈ leaf N 𝓒 Y, p ∉ ar N Y B := fun {p} => by simp [rst]
  have h := H.toMap.tough (Y := pts N Y) (rg N 𝓒 Y) A ?_ ?_ ?_ ?_ h2
  · refine le_trans ?_ h
    gcongr
    rw [← card_image_of_injective _ (Option.some_injective (Finset N.P))]
    refine card_le_card fun i hi => ?_
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hi
    obtain ⟨h1, h3⟩ := mem_filter.1 hB
    exact mem_filter.2 ⟨mem_union_left _ (mem_image_of_mem _ h1), h3⟩
  · intro i hi
    rcases hcase i hi with ⟨B, hB, rfl⟩ | ⟨rfl, -⟩
    · exact ar_reg H N K hB
    · rintro t ⟨p, hp, hpA⟩ q hq
      obtain ⟨h1, h3⟩ := mr.1 hpA
      rw [mem_union, mem_pts]
      by_cases h4 : pa N q = Y
      · exact Or.inr h4
      refine Or.inl (mr.2 ⟨h4, fun B hB hqB => ?_⟩)
      rcases mem_union.1 (ar_reg H N K hB t ⟨q, hq, hqB⟩ hp) with h5 | h5
      exacts [h3 B hB h5, h1 ((mem_pts N).1 h5)]
  · intro i hi
    rcases hcase i hi with ⟨B, hB, rfl⟩ | ⟨rfl, -⟩
    · exact ar_dis H N K
    · rw [disjoint_left]; intro p h1 h3; exact (mr.1 h1).1 ((mem_pts N).1 h3)
  · intro i hi
    rcases hcase i hi with ⟨B, hB, rfl⟩ | ⟨rfl, h⟩
    · exact ar_ne H N K hB
    · exact h
  · intro i hi j hj hij
    rcases hcase i hi with ⟨B, hB, rfl⟩ | ⟨rfl, -⟩ <;> rcases hcase j hj with ⟨B', hB', rfl⟩ | ⟨rfl, -⟩
    · exact ar_dd H N K hB hB' fun h => hij (by rw [h])
    · rw [disjoint_left]; intro p h1 h3; exact (mr.1 h3).2 B hB h1
    · rw [disjoint_left]; intro p h1 h3; exact (mr.1 h1).2 B' hB' h3
    · exact absurd rfl hij

/-- **At most as many regions as bags.** -/
lemma rg_le (Y : N.P) : (rg N 𝓒 Y).card ≤ cc N Y := by
  have h1 := cc_pos H N K Y
  by_cases h2 : 2 ≤ (rg N 𝓒 Y).card
  swap
  · omega
  have h3 := tough' H N K Y h2
  have hm := H.m0
  rcases (card_pts H N K Y).1 with h4 | ⟨h4, h5⟩
  · have h6 : m * (2 * (rg N 𝓒 Y).card) ≤ m * (2 * cc N Y) :=
      le_trans (by nlinarith) (Nat.mul_le_mul_left m h4)
    have := Nat.le_of_mul_le_mul_left h6 hm
    omega
  · have hC := H.C4
    by_contra hlt
    have h6 : m * (2 * cc N Y + 2) ≤ m * (2 * (rg N 𝓒 Y).card) := Nat.mul_le_mul_left _ (by omega)
    have h7 : m * (2 * (rg N 𝓒 Y).card) = 2 * m * (rg N 𝓒 Y).card := by ring
    have h8 : m * (2 * cc N Y + 2) ≤ m * (pts N Y).card := by omega
    have h9 := Nat.le_of_mul_le_mul_left h8 hm
    obtain ⟨t, ht⟩ := H.Ct (by omega)
    have h10 : 0 < (univ.filter fun t => tr t ⊆ pts N Y).card :=
      card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht.trans h5⟩⟩
    have h11 : m * (pts N Y).card ≤ m * (2 * cc N Y + 2) := Nat.mul_le_mul_left _ (by omega)
    omega

/-- **A tight part** without the bag `C`: at least `m` points, all in bags with two points. -/
lemma tight {Y : N.P} (hr : (rst N 𝓒 Y).Nonempty) (h0 : (leaf N 𝓒 Y).Nonempty)
    (hc : cc N Y ≤ (leaf N 𝓒 Y).card + 1) (hC : Disjoint C (pts N Y)) :
    m ≤ (pts N Y).card ∧ ∀ p ∈ pts N Y, p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p := by
  have h1 := rg_card H N K Y
  rw [if_pos hr] at h1
  have h2 := h0.card_pos
  have h3 := tough' H N K Y (by omega)
  obtain ⟨h4, h5⟩ := (card_pts H N K Y).2 hC
  have hm := H.m0
  have h6 : m * (pts N Y).card ≤ m * (2 * cc N Y) := Nat.mul_le_mul_left m h4
  have h7 : m * (2 * cc N Y) ≤ 2 * m * (rg N 𝓒 Y).card := by
    rw [show m * (2 * cc N Y) = 2 * m * cc N Y by ring]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_, h5 (le_antisymm h4 (Nat.le_of_mul_le_mul_left (by omega) hm))⟩
  obtain ⟨B, hB⟩ := h0
  have h8 : (ar N Y B).card = 1 := by
    by_contra h
    have : 0 < ((leaf N 𝓒 Y).filter fun B => (ar N Y B).card ≠ 1).card := card_pos.2 ⟨B, mem_filter.2 ⟨hB, h⟩⟩
    omega
  obtain ⟨x, hx⟩ := card_eq_one.1 h8
  have hxA : x ∈ ar N Y B := by rw [hx]; simp
  have hxY : x ∉ pts N Y := disjoint_left.1 (ar_dis H N K) hxA
  have h9 : ∀ t ∈ At tr x, (tr t ∩ pts N Y).card = 2 := by
    intro t ht
    have ht := mem_At.1 ht
    have : tr t ∩ pts N Y = (tr t).erase x := by
      ext y
      rw [mem_inter, mem_erase]
      refine ⟨fun h => ⟨fun h' => hxY (h' ▸ h.2), h.1⟩, fun h => ⟨h.2, ?_⟩⟩
      have := ar_reg H N K hB t ⟨x, ht, hxA⟩ h.2
      rw [hx, mem_union, mem_singleton] at this
      exact this.resolve_left h.1
    rw [this, card_erase_of_mem ht, H.card3]
  have h10 : ∑ t ∈ At tr x, (tr t ∩ pts N Y).card ≤ (pts N Y).card * 2 := by
    have : ∑ t ∈ At tr x, (tr t ∩ pts N Y).card = ∑ q ∈ pts N Y, ((At tr x).filter fun t => q ∈ tr t).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
    rw [this]
    refine sum_le_card_nsmul _ _ 2 fun q hq => ?_
    rcases ((At tr x).filter fun t => q ∈ tr t).eq_empty_or_nonempty with h | ⟨t, ht⟩
    · rw [h]; simp
    · obtain ⟨h1, h2⟩ := mem_filter.1 ht
      rw [← H.two x q t (fun h => hxY (h ▸ hq)) (mem_At.1 h1) h2]
      refine card_le_card fun s hs => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      exact mem_filter.2 ⟨mem_univ _, mem_At.1 h1, h2⟩
  rw [sum_congr rfl h9, sum_const, smul_eq_mul, H.deg] at h10
  omega

/-- A light part has no leaf block. -/
lemma leaf_light {Z : N.P} (hZ : Lgt N 𝓒 Z) : leaf N 𝓒 Z = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨hB1, hB2⟩ := (mem_leaf H N K).1 hB
  have hZB := leaf_mem H N K hB
  obtain ⟨z, hz⟩ := pa_surj H N K Z
  have h1 : ¬ ∀ t, (∃ p ∈ tr t, p ∈ ar N Z B) → tr t ⊆ ar N Z B := fun h => by
    have := H.conn (ar_ne H N K hB) h
    exact disjoint_left.1 (ar_dis H N K (Y := Z) (B := B)) (by rw [this]; exact mem_univ z) ((mem_pts N).2 hz)
  push Not at h1
  obtain ⟨t, ⟨p, hp, hpA⟩, hn⟩ := h1
  obtain ⟨q, hq, hqA⟩ := not_subset.1 hn
  have hqZ := (mem_pts N).1 ((mem_union.1 (ar_reg H N K hB t ⟨p, hp, hpA⟩ hq)).resolve_left hqA)
  obtain ⟨b1, b2, b3⟩ := bl_spec H N K hZ
  have h2 := b3 t q hq p hp hqZ
  obtain ⟨h3, h4⟩ := mem_erase.1 ((mem_ar H N K).1 hpA)
  have h5 : bl N 𝓒 Z = B := K.inter _ b1 _ hB1 _ _ h3 h2 b2 h4 hZB
  have h6 : Z ∈ B \ li N 𝓒 B := by rw [hB2]; simp
  exact (mem_sdiff.1 h6).2 ((mem_li H N K).2 ⟨hZ, h5⟩)

/-- **The sum over the blocks.** -/
lemma main_sum (hodd : Odd (Fintype.card V))
    (hc : Fintype.card V + 3 + ∑ B ∈ 𝓒, wt B.card ≤ 2 * Fintype.card N.P) :
    ∑ Y ∈ univ.filter (fun Y => ¬ Lgt N 𝓒 Y), cc N Y + 3 ≤ 2 * (univ.filter fun Y => ¬ Lgt N 𝓒 Y).card +
      ∑ Y ∈ univ.filter (fun Y => ¬ Lgt N 𝓒 Y), (leaf N 𝓒 Y).card := by
  have e1 : Fintype.card V = ∑ Y, cc N Y := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := N.π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    rfl
  have e2 : ∑ Y ∈ univ.filter (fun Y => Lgt N 𝓒 Y), cc N Y = (univ.filter fun Y => Lgt N 𝓒 Y).card := by
    rw [card_eq_sum_ones]; exact sum_congr rfl fun Y hY => (mem_filter.1 hY).2.1
  have e3 := sum_filter_add_sum_filter_not univ (fun Y => Lgt N 𝓒 Y) fun Y => cc N Y
  have e4 := card_filter_add_card_filter_not (s := univ) fun Y => Lgt N 𝓒 Y
  rw [card_univ] at e4
  have e5 : (univ.filter fun Y => Lgt N 𝓒 Y).card = ∑ B ∈ 𝓒, (li N 𝓒 B).card := by
    rw [card_eq_sum_card_fiberwise (f := bl N 𝓒) (t := 𝓒) fun Y hY =>
      mem_coe.2 (bl_spec H N K (mem_filter.1 (mem_coe.1 hY)).2).1]
    refine sum_congr rfl fun B _ => ?_
    congr 1; ext Y; rw [mem_filter, mem_filter, mem_li H N K]; simp
  -- no block consists of light parts
  have h1 : ∀ B ∈ 𝓒, B \ li N 𝓒 B ≠ ∅ := by
    intro B hB h
    have h2 : ∀ Y ∈ B, Lgt N 𝓒 Y ∧ Att tr (pa N) Y B := fun Y hY => by
      obtain ⟨h5, h6⟩ := (mem_li H N K).1 (sdiff_eq_empty_iff_subset.1 h hY)
      exact ⟨h5, h6 ▸ (bl_spec H N K h5).2⟩
    have h3 : (univ.filter fun p => pa N p ∈ B) = univ := by
      obtain ⟨Y, hY⟩ : B.Nonempty := card_pos.1 (by have := K.two_le B hB; omega)
      obtain ⟨p, rfl⟩ := pa_surj H N K Y
      refine H.conn ⟨p, mem_filter.2 ⟨mem_univ _, hY⟩⟩ ?_
      rintro t ⟨p, hp, hpB⟩ q hq
      exact mem_filter.2 ⟨mem_univ _, (h2 _ (mem_filter.1 hpB).2).2.2 t p hp q hq rfl⟩
    have h4 : B = univ := by
      rw [eq_univ_iff_forall]; intro Y
      obtain ⟨p, rfl⟩ := pa_surj H N K Y
      exact (mem_filter.1 (by rw [h3]; exact mem_univ _ : p ∈ univ.filter fun p => pa N p ∈ B)).2
    have h5 : ∀ Y, cc N Y = 1 := fun Y => (h2 Y (by rw [h4]; exact mem_univ _)).1.1
    have h6 : Fintype.card V = Fintype.card N.P := by
      rw [e1, sum_congr rfl fun Y _ => h5 Y]; simp
    have h7 := single_le_sum (f := fun B : Finset N.P => wt B.card) (fun _ _ => Nat.zero_le _) hB
    have h8 : B.card = Fintype.card N.P := by rw [h4, card_univ]
    obtain ⟨o, ho⟩ := hodd
    simp only [h8] at h7
    unfold wt at h7 hc
    omega
  have h2 : ∀ B ∈ 𝓒, (li N 𝓒 B).card ≤ wt B.card + ∑ Y, if B \ li N 𝓒 B = {Y} then 1 else 0 := by
    intro B hB
    have h3 := card_sdiff_add_card_eq_card (li_sub H N K B)
    have h4 := (nonempty_iff_ne_empty.2 (h1 B hB)).card_pos
    by_cases h5 : (B \ li N 𝓒 B).card = 1
    · obtain ⟨Y, hY⟩ := card_eq_one.1 h5
      have h6 := single_le_sum (f := fun Y => if B \ li N 𝓒 B = {Y} then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ Y)
      simp only [if_pos hY] at h6
      have := K.two_le B hB
      unfold wt; omega
    · unfold wt; omega
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, sum_comm] at h3
  have h4 : ∑ Y, ∑ B ∈ 𝓒, (if B \ li N 𝓒 B = {Y} then 1 else 0) = ∑ Y, (leaf N 𝓒 Y).card :=
    sum_congr rfl fun Y _ => by rw [leaf, card_filter]
  have h5 := sum_filter_add_sum_filter_not univ (fun Y => Lgt N 𝓒 Y) fun Y => (leaf N 𝓒 Y).card
  have h6 : ∑ Y ∈ univ.filter (fun Y => Lgt N 𝓒 Y), (leaf N 𝓒 Y).card = 0 := sum_eq_zero fun Y hY => by
    rw [leaf_light H N K (mem_filter.1 hY).2]; rfl
  omega

end

/-- **No normal form.** -/
theorem no_normal (H : Bag tr bag C m) (N : Normal (ta tr bag)) (hodd : Odd (Fintype.card V)) : False := by
  obtain ⟨𝓒, K, hc⟩ := exists_lin H.card3 N
  have h1 := main_sum H N K hodd hc
  set Hv := univ.filter fun Y => ¬ Lgt N 𝓒 Y with hHv
  have h2 : ∀ Y, (leaf N 𝓒 Y).card ≤ cc N Y := fun Y => by
    have := rg_le H N K Y
    rw [rg_card H N K] at this; omega
  have h3 : 2 ≤ Hv.card := by
    by_contra h
    have := sum_le_sum fun Y (_ : Y ∈ Hv) => h2 Y
    omega
  have hr : ∀ Y ∈ Hv, (rst N 𝓒 Y).Nonempty := by
    intro Y hY
    obtain ⟨Z, hZ, hne⟩ := exists_mem_ne h3 Y
    obtain ⟨p, rfl⟩ := pa_surj H N K Z
    refine ⟨p, mem_filter.2 ⟨mem_univ _, hne, fun B hB hp => ?_⟩⟩
    exact (mem_filter.1 hZ).2 (leaf_att H N K hB ((mem_ar H N K).1 hp)).1
  have h4 : ∀ Y ∈ Hv, (leaf N 𝓒 Y).card + 1 ≤ cc N Y := fun Y hY => by
    have := rg_le H N K Y
    rw [rg_card H N K, if_pos (hr Y hY)] at this; omega
  set E := Hv.filter fun Y => cc N Y ≤ (leaf N 𝓒 Y).card + 1 with hE
  have h5 : ∑ Y ∈ Hv, ((leaf N 𝓒 Y).card + 2) ≤ ∑ Y ∈ Hv, cc N Y + E.card := by
    rw [hE, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun Y hY => ?_
    have := h4 Y hY
    split_ifs <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h5
  have h6 : 3 ≤ E.card := by omega
  have hE1 : (E.filter fun Y => Disjoint C (pts N Y)).card ≤ 1 := by
    rw [card_le_one]
    intro Y hY Z hZ
    by_contra hne
    have key : ∀ Y ∈ E.filter fun Y => Disjoint C (pts N Y), m ≤ (pts N Y).card ∧
        ∀ p ∈ pts N Y, p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p := by
      intro Y hY
      obtain ⟨h7, h8⟩ := mem_filter.1 hY
      obtain ⟨h9, h10⟩ := mem_filter.1 h7
      refine tight H N K (hr Y h9) ?_ h10 h8
      by_contra h11
      rw [not_nonempty_iff_eq_empty] at h11
      rw [h11, card_empty] at h10
      have hc1 : cc N Y = 1 := le_antisymm h10 (cc_pos H N K Y)
      -- a small part is light
      refine (mem_filter.1 h9).2 ⟨hc1, ?_⟩
      obtain ⟨v, hv⟩ := card_eq_one.1 hc1
      have hv' : ∀ w, N.π w = Y ↔ w = v := fun w => by
        have : w ∈ univ.filter (fun v => N.π v = Y) ↔ w ∈ ({v} : Finset V) := by rw [hv]
        simpa using this
      obtain ⟨x, rfl⟩ := H.surj v
      have hxY : pa N x = Y := (hv' _).2 rfl
      have hpq : ∀ q, pa N q = pa N x ↔ q ∈ fb bag (bag x) := fun q => by
        rw [mem_fb, hxY]; exact hv' _
      have hxC : x ∉ C := fun h => disjoint_left.1 h8 h ((mem_pts N).2 hxY)
      have hcard : (fb bag (bag x)).card ≤ 2 := (H.sm _).resolve_left fun h => hxC (by rw [← h]; exact mem_fb.2 rfl)
      have hxx : x ∈ fb bag (bag x) := mem_fb.2 rfl
      have hne : ∃ q, pa N q ≠ pa N x := by
        obtain ⟨Z, hZ, hne⟩ := exists_mem_ne h3 Y
        obtain ⟨q, rfl⟩ := pa_surj H N K Z
        exact ⟨q, by rw [hxY]; exact hne⟩
      rw [← hxY]
      by_cases hs : ∃ x', x' ≠ x ∧ x' ∈ fb bag (bag x)
      · obtain ⟨x', h12, h13⟩ := hs
        refine small_att H.toMap K (x := x) (x' := x') (fun q => ?_) (H.pr x x' h12.symm (mem_fb.1 h13).symm hxC) hne
        rw [hpq]
        have : ({x, x'} : Finset P) = fb bag (bag x) := by
          refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_pair h12.symm]; exact hcard)
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [← this]; simp
      · push Not at hs
        obtain ⟨t, ht⟩ := H.ex_line x
        refine small_att H.toMap K (x := x) (x' := x) (fun q => ?_) ⟨t, ht, ht⟩ hne
        rw [hpq, or_self]
        exact ⟨fun h => by_contra fun h' => hs q h' h, fun h => h ▸ hxx⟩
    obtain ⟨a1, a2⟩ := key Y hY
    obtain ⟨b1, b2⟩ := key Z hZ
    have h7 : pts N Y ∪ pts N Z ⊆ univ.filter fun p => p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      exacts [mem_filter.2 ⟨mem_univ _, a2 p hp⟩, mem_filter.2 ⟨mem_univ _, b2 p hp⟩]
    have h8 := card_le_card h7
    rw [card_union_of_disjoint] at h8
    · have := H.few; omega
    · rw [disjoint_left]; intro p h9 h10
      exact hne (((mem_pts N).1 h9).symm.trans ((mem_pts N).1 h10))
  have hE2 : (E.filter fun Y => ¬ Disjoint C (pts N Y)).card ≤ 1 := by
    rw [card_le_one]
    intro Y hY Z hZ
    obtain ⟨p, p1, p2⟩ := not_disjoint_iff.1 (mem_filter.1 hY).2
    obtain ⟨q, q1, q2⟩ := not_disjoint_iff.1 (mem_filter.1 hZ).2
    have h7 : bag q = bag p := mem_fb.1 (by rw [H.Cb p p1]; exact q1)
    rw [← (mem_pts N).1 p2, ← (mem_pts N).1 q2, pa, pa, h7]
  have := card_filter_add_card_filter_not (s := E) fun Y => Disjoint C (pts N Y)
  omega

/-- **The tree**, for an odd number of bags. -/
theorem exists_forest (H : Bag tr bag C m) (hV : Odd (Fintype.card V)) :
    ∃ S : Finset (TU tr bag), IsForest (ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity (ta tr bag) (ta_card H.card3) hV).resolve_right fun ⟨N⟩ =>
    no_normal H N hV

end ReflCubic
