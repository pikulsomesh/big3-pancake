import ReflEvenCubic.Sys
import ReflCubic.Tree4

/-! The tree for bags with at most three points: `m ≥ 15`, even or odd, at least `3m - 12` points, at most two bags with three
points, and one bag `C` with at most four points. A version of `ReflCubic.Tree4` in which the number of points and the many
neighbours of the two points of the curve replace the parity of `m`. -/

namespace ReflEvenCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open ReflCubic
open ReflCubic.Four (t3 t1)
open ReflFine (fb mem_fb)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C : Finset P} {m κ : ℕ}

/-- The conditions. -/
structure Bag6 (tr : T → Finset P) (bag : P → V) (C : Finset P) (m κ : ℕ) : Prop extends Map tr m where
  hm : 15 ≤ m
  cut6 : ∀ A : Finset P, 6 ≤ A.card → 6 ≤ Aᶜ.card → 4 * m ≤ (crs tr A).card
  v3 : 3 * m ≤ Fintype.card P + 12
  surj : Function.Surjective bag
  Cb : ∀ p ∈ C, fb bag (bag p) = C
  C4 : C.card ≤ 4
  sm : ∀ v, fb bag v = C ∨ (fb bag v).card ≤ 3
  pr : ∀ p q, p ≠ q → bag p = bag q → p ∉ C → (fb bag (bag p)).card ≤ 2 → ∃ t, p ∈ tr t ∧ q ∈ tr t
  pr3 : ∀ v ∈ Tb bag C, ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ fb bag v = {x, y, z} ∧ (∃ t, x ∈ tr t ∧ y ∈ tr t) ∧
    (∃ t, x ∈ tr t ∧ z ∈ tr t) ∧ ((∃ t, tr t = {x, y, z}) ∨ ¬ ∃ t, y ∈ tr t ∧ z ∈ tr t)
  few : (Mt bag C).card + (Tb bag C).card + 4 ≤ 4 * κ
  T2 : (Tb bag C).card ≤ 2
  κ2 : 2 * κ + 2 ≤ m
  hub : ∃ p ∈ C, (nbs tr p \ (C ∪ Mt bag C)).card + 2 * κ + C.card ≤ m + 3

namespace Four

section
variable (H : Bag6 tr bag C m κ) (N : Normal (ta tr bag)) {𝓒 : Finset (Finset N.P)} (K : Lin tr (pa N) 𝓒)
include H K

lemma mem_li {B : Finset N.P} {Y : N.P} : Y ∈ li N 𝓒 B ↔ Lgt N 𝓒 Y ∧ bl N 𝓒 Y = B := by simp [li]

lemma bl_spec {Y : N.P} (h : Lgt N 𝓒 Y) : bl N 𝓒 Y ∈ 𝓒 ∧ Att tr (pa N) Y (bl N 𝓒 Y) := by
  have h1 := h.2
  rw [bl, dite_eq_left h1]; exact h1.choose_spec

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

lemma rg_card (Y : N.P) : (rg N 𝓒 Y).card = (leaf N 𝓒 Y).card + if (rst N 𝓒 Y).Nonempty then 1 else 0 := by
  rw [rg, card_union_of_disjoint, card_image_of_injective _ (Option.some_injective _)]
  · split_ifs <;> simp
  · rw [disjoint_left]; rintro x hx hx'
    obtain ⟨B, -, rfl⟩ := mem_image.1 hx
    split_ifs at hx' <;> simp at hx'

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

lemma t3_le (Y : N.P) : (t3 N C Y).card ≤ (Tb bag C).card :=
  card_le_card fun v hv => by
    obtain ⟨-, h⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_univ _, h⟩

lemma fb_ne (v : V) : 0 < (fb bag v).card := by
  obtain ⟨p, hp⟩ := H.surj v; exact card_pos.2 ⟨p, mem_fb.2 hp⟩

lemma sum_pts (Y : N.P) : (pts N Y).card = ∑ v ∈ univ.filter fun v => N.π v = Y, (fb bag v).card := by
  rw [card_eq_sum_card_fiberwise (f := bag) (t := univ.filter fun v => N.π v = Y)]
  · refine sum_congr rfl fun v hv => ?_
    congr 1
    ext p
    rw [mem_filter, mem_pts, mem_fb, pa]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact (mem_filter.1 hv).2, h⟩⟩
  · intro p hp
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_pts N).1 (mem_coe.1 hp)⟩)

lemma size (v : V) (h : fb bag v ≠ C) : (fb bag v).card + (if fb bag v ≠ C ∧ (fb bag v).card = 1 then 1 else 0) =
    2 + if fb bag v ≠ C ∧ (fb bag v).card = 3 then 1 else 0 := by
  have h1 := (H.sm v).resolve_left h
  have h2 := fb_ne H N K v
  simp only [h, ne_eq, not_false_eq_true, true_and]
  split_ifs <;> omega

/-- The number of points of a part without `C`. -/
lemma pts_off {Y : N.P} (hC : Disjoint C (pts N Y)) : (pts N Y).card + (t1 N C Y).card = 2 * cc N Y + (t3 N C Y).card := by
  have dis : ∀ v, N.π v = Y → fb bag v ≠ C := by
    intro v hv h
    obtain ⟨p, hp⟩ := card_pos.1 (fb_ne H N K v)
    refine disjoint_left.1 hC (h ▸ hp) ((mem_pts N).2 ?_)
    rw [pa, mem_fb.1 hp, hv]
  rw [sum_pts H N K, t1, t3, card_filter, card_filter _ (univ.filter fun v => N.π v = Y), ← sum_add_distrib, cc,
    mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun v hv => size H N K v (dis v (mem_filter.1 hv).2)

/-- The number of points of a part with `C`. -/
lemma pts_on {Y : N.P} {p : P} (hp : p ∈ C) (hpY : p ∈ pts N Y) :
    C ⊆ pts N Y ∧ (pts N Y).card + (t1 N C Y).card + 2 = 2 * cc N Y + (t3 N C Y).card + C.card := by
  have hb : N.π (bag p) = Y := (mem_pts N).1 hpY
  refine ⟨fun q hq => (mem_pts N).2 ?_, ?_⟩
  · have : bag q = bag p := mem_fb.1 (by rw [H.Cb p hp]; exact hq)
    rw [pa, this, hb]
  have hv : bag p ∈ univ.filter fun v => N.π v = Y := mem_filter.2 ⟨mem_univ _, hb⟩
  have hne : ∀ v ∈ (univ.filter fun v => N.π v = Y).erase (bag p), fb bag v ≠ C := by
    intro v hv h
    refine (mem_erase.1 hv).1 ?_
    have : p ∈ fb bag v := by rw [h]; exact hp
    exact (mem_fb.1 this).symm
  have e : ((univ.filter fun v => N.π v = Y).erase (bag p)).card + 1 = cc N Y := card_erase_add_one hv
  have h1 : ∑ v ∈ (univ.filter fun v => N.π v = Y).erase (bag p), ((fb bag v).card +
      (if fb bag v ≠ C ∧ (fb bag v).card = 1 then 1 else 0)) =
      ∑ v ∈ (univ.filter fun v => N.π v = Y).erase (bag p), (2 + if fb bag v ≠ C ∧ (fb bag v).card = 3 then 1 else 0) :=
    sum_congr rfl fun v hv => size H N K v (hne v hv)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h1
  rw [sum_pts H N K, t1, t3, card_filter, card_filter _ (univ.filter fun v => N.π v = Y), ← add_sum_erase _ _ hv,
    ← add_sum_erase _ (fun v => if fb bag v ≠ C ∧ (fb bag v).card = 1 then 1 else 0) hv,
    ← add_sum_erase _ (fun v => if fb bag v ≠ C ∧ (fb bag v).card = 3 then 1 else 0) hv, H.Cb p hp]
  simp only [ne_eq, not_true_eq_false, false_and, if_false]
  simp only [ne_eq] at h1
  omega

/-- Points of a part: in bags with one point, or not. -/
lemma pts_Mt {Y : N.P} : (pts N Y \ C).card ≤ (pts N Y ∩ Mt bag C).card + (t1 N C Y).card := by
  have h1 : pts N Y \ C ⊆ (pts N Y ∩ Mt bag C) ∪ (t1 N C Y).biUnion (fb bag) := by
    intro p hp
    obtain ⟨hp, hpC⟩ := mem_sdiff.1 hp
    by_cases h : ∃ q, q ≠ p ∧ bag q = bag p
    · exact mem_union_left _ (mem_inter.2 ⟨hp, mem_filter.2 ⟨mem_univ _, hpC, h⟩⟩)
    · push Not at h
      refine mem_union_right _ (mem_biUnion.2 ⟨bag p, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_pts N).1 hp⟩, ?_, ?_⟩,
        mem_fb.2 rfl⟩)
      · intro h'; exact hpC (by rw [← h']; exact mem_fb.2 rfl)
      · rw [card_eq_one]
        refine ⟨p, ?_⟩
        ext q
        rw [mem_fb, mem_singleton]
        exact ⟨fun h' => by_contra fun h3 => h q h3 h', fun h' => by rw [h']⟩
  have h2 : ((t1 N C Y).biUnion (fb bag)).card ≤ (t1 N C Y).card * 1 :=
    card_biUnion_le_card_mul _ _ _ fun v hv => (mem_filter.1 hv).2.2.le
  have := (card_le_card h1).trans (card_union_le _ _)
  omega

/-- The regions of a part. -/
lemma regs (Y : N.P) (h2 : 2 ≤ (rg N 𝓒 Y).card) (hY : (pts N Y).card ≤ 2 * (rg N 𝓒 Y).card + 2) :
    m ≤ (pts N Y).card ∧ 2 * m * (rg N 𝓒 Y).card + 3 * (ins tr (pts N Y)).card ≤ m * (pts N Y).card ∧
      ∃ (d : ℕ) (X : Finset P), X.card ≤ 2 * d ∧ (d = 0 ∨ d = 1 ∧ (pts N Y).card = 2 * (rg N 𝓒 Y).card + 2 ∧
        3 * (ins tr (pts N Y)).card ≤ 6) ∧
      Fintype.card P ≤ (pts N Y).card + (rg N 𝓒 Y).card + d ∧ Mt bag C ⊆ pts N Y ∪ C ∪ X := by
  let A : Option (Finset N.P) → Finset P := fun o => o.elim (rst N 𝓒 Y) (ar N Y)
  have hcase : ∀ i ∈ rg N 𝓒 Y, (∃ B ∈ leaf N 𝓒 Y, i = some B) ∨ (i = none ∧ (rst N 𝓒 Y).Nonempty) := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 h; exact Or.inl ⟨B, hB, rfl⟩
    · split_ifs at h with h'
      · exact Or.inr ⟨mem_singleton.1 h, h'⟩
      · simp at h
  have mr : ∀ {p}, p ∈ rst N 𝓒 Y ↔ pa N p ≠ Y ∧ ∀ B ∈ leaf N 𝓒 Y, p ∉ ar N Y B := fun {p} => by simp [rst]
  have hdis : ∀ i ∈ rg N 𝓒 Y, Disjoint (A i) (pts N Y) := by
    intro i hi
    rcases hcase i hi with ⟨B, hB, rfl⟩ | ⟨rfl, -⟩
    · exact ar_dis H N K
    · rw [disjoint_left]; intro p h1 h3; exact (mr.1 h1).1 ((mem_pts N).1 h3)
  have h := regions H.toMap H.hm H.cut6 (Y := pts N Y) (rg N 𝓒 Y) A ?_ hdis ?_ ?_ h2 hY
  · obtain ⟨h3, h4, h5⟩ := h
    refine ⟨h3, h4, ?_⟩
    have hcov : ∀ p, p ∉ pts N Y → ∃ i ∈ rg N 𝓒 Y, p ∈ A i := by
      intro p hp
      have hpY : pa N p ≠ Y := fun h => hp ((mem_pts N).2 h)
      by_cases hl : ∃ B ∈ leaf N 𝓒 Y, p ∈ ar N Y B
      · obtain ⟨B, hB, h6⟩ := hl
        exact ⟨some B, mem_union_left _ (mem_image_of_mem _ hB), h6⟩
      · push Not at hl
        have : p ∈ rst N 𝓒 Y := mr.2 ⟨hpY, hl⟩
        exact ⟨none, mem_union_right _ (by
          rw [ite_eq_left (show (rst N 𝓒 Y).Nonempty from ⟨p, this⟩)]; exact mem_singleton_self _), this⟩
    have h8 : (univ : Finset P) ⊆ pts N Y ∪ (rg N 𝓒 Y).biUnion A := fun p _ => by
      by_cases hp : p ∈ pts N Y
      · exact mem_union_left _ hp
      · obtain ⟨i, hi, h⟩ := hcov p hp
        exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, h⟩)
    have h10 := (card_le_card h8).trans (card_union_le _ _)
    rw [card_univ] at h10
    -- a bag with two points that is not in `Y` is in a region with two points
    have hbag : ∀ p ∈ Mt bag C, p ∉ pts N Y → ∃ i ∈ rg N 𝓒 Y, p ∈ A i ∧ (A i).card ≠ 1 := by
      intro p hp hno
      obtain ⟨-, hpC, q, hqp, hq⟩ := mem_filter.1 hp
      obtain ⟨i, hi, hpi⟩ := hcov p hno
      have hpa : pa N q = pa N p := by unfold pa; rw [hq]
      have hqi : q ∈ A i := by
        rcases hcase i hi with ⟨B, hB, rfl⟩ | ⟨rfl, -⟩
        · exact (mem_ar H N K).2 (hpa ▸ (mem_ar H N K).1 hpi)
        · obtain ⟨h8, h9⟩ := mr.1 hpi
          exact mr.2 ⟨hpa ▸ h8, fun B hB h => h9 B hB ((mem_ar H N K).2 (hpa ▸ (mem_ar H N K).1 h))⟩
      refine ⟨i, hi, hpi, fun h => ?_⟩
      obtain ⟨x, hx⟩ := card_eq_one.1 h
      rw [hx, mem_singleton] at hpi hqi
      exact hqp (hqi.trans hpi.symm)
    rcases h5 with h6 | ⟨h6, h7, i, hi, h11, h12⟩
    · refine ⟨0, ∅, by simp, Or.inl rfl, ?_, fun p hp => ?_⟩
      · have h9 : ((rg N 𝓒 Y).biUnion A).card ≤ (rg N 𝓒 Y).card * 1 := card_biUnion_le_card_mul _ _ _ fun i hi => (h6 i hi).le
        omega
      · by_cases hno : p ∈ pts N Y
        · simp [hno]
        · obtain ⟨i, hi, -, h⟩ := hbag p hp hno
          exact absurd (h6 i hi) h
    · refine ⟨1, A i, h11.le, Or.inr ⟨rfl, h6, h7⟩, ?_, fun p hp => ?_⟩
      · have h9 : ((rg N 𝓒 Y).biUnion A).card ≤ ∑ j ∈ rg N 𝓒 Y, (A j).card := card_biUnion_le
        rw [← add_sum_erase _ _ hi, h11, sum_congr rfl fun j hj => h12 j (mem_of_mem_erase hj) (ne_of_mem_erase hj),
          sum_const, smul_eq_mul, card_erase_of_mem hi] at h9
        have := card_pos.2 ⟨i, hi⟩
        omega
      · by_cases hno : p ∈ pts N Y
        · simp [hno]
        · obtain ⟨j, hj, h, h'⟩ := hbag p hp hno
          obtain rfl : j = i := by
            by_contra hji; exact h' (h12 j hj hji)
          exact mem_union_right _ h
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
  by_contra hlt
  have h1 := cc_pos H N K Y
  have h3 := t3_le H N K Y
  have hT := H.T2
  have hC4 := H.C4
  have k3 := pts_Mt H N K (Y := Y)
  have k5 : (pts N Y ∩ Mt bag C).card ≤ (Mt bag C).card := card_le_card inter_subset_right
  have k6 := H.few
  have hm := H.hm
  have hv := H.v3
  have hκ := H.κ2
  have hsz : (pts N Y).card + (t1 N C Y).card ≤ 2 * cc N Y + (t3 N C Y).card + 2 := by
    by_cases hC : Disjoint C (pts N Y)
    · have := pts_off H N K hC; omega
    · obtain ⟨p, hp, hpY⟩ := not_disjoint_iff.1 hC
      have := (pts_on H N K hp hpY).2; omega
  obtain ⟨g1, g2, d, X, hX, hd, g4, g5⟩ := regs H N K Y (by omega) (by omega)
  by_cases hC : Disjoint C (pts N Y)
  · have k1 := pts_off H N K hC
    rw [sdiff_eq_self_of_disjoint hC.symm] at k3
    have h4 : 2 * (rg N 𝓒 Y).card ≤ (pts N Y).card := by
      have h5 : m * (2 * (rg N 𝓒 Y).card) ≤ m * (pts N Y).card := by
        rw [show m * (2 * (rg N 𝓒 Y).card) = 2 * m * (rg N 𝓒 Y).card by ring]; omega
      exact Nat.le_of_mul_le_mul_left h5 (by omega)
    omega
  obtain ⟨p, hp, hpY⟩ := not_disjoint_iff.1 hC
  obtain ⟨k1, k2⟩ := pts_on H N K hp hpY
  have k4 := card_sdiff_add_card_eq_card k1
  obtain ⟨p₀, h0, u0⟩ := H.hub
  have hsub : nbs tr p₀ \ pts N Y ⊆ (nbs tr p₀ \ (C ∪ Mt bag C)) ∪ X := by
    intro q hq
    obtain ⟨q1, q2⟩ := mem_sdiff.1 hq
    by_cases hqX : q ∈ X
    · exact mem_union_right _ hqX
    refine mem_union_left _ (mem_sdiff.2 ⟨q1, fun h => ?_⟩)
    rcases mem_union.1 h with h | h
    · exact q2 (k1 h)
    · rcases mem_union.1 (g5 h) with h | h
      · rcases mem_union.1 h with h | h
        exacts [q2 h, q2 (k1 h)]
      · exact hqX h
  have h7 := (card_le_card hsub).trans (card_union_le _ _)
  exact numbers hm hv hκ (Nat.lt_of_not_le hlt) h3 hT hC4 k6 k5 k2 (by omega) g4 g2
    (x := (nbs tr p₀ \ pts N Y).card) (by omega) (ins_ge H.toMap (k1 h0)) hd

/-- **A part that is one bag**, not `C`, is light. -/
lemma small_light {Y : N.P} (hc : cc N Y = 1) (hC : Disjoint C (pts N Y)) (hne : ∃ Z, Z ≠ Y) : Lgt N 𝓒 Y := by
  refine ⟨hc, ?_⟩
  obtain ⟨v, hv⟩ := card_eq_one.1 hc
  have hv' : ∀ w, N.π w = Y ↔ w = v := fun w => by
    have : w ∈ univ.filter (fun v => N.π v = Y) ↔ w ∈ ({v} : Finset V) := by rw [hv]
    simpa using this
  obtain ⟨x, rfl⟩ := H.surj v
  have hpq : ∀ q, pa N q = Y ↔ q ∈ fb bag (bag x) := fun q => by rw [mem_fb]; exact hv' _
  have hoff : ∀ q, q ∈ fb bag (bag x) → q ∉ C := fun q hq h => disjoint_left.1 hC h ((mem_pts N).2 ((hpq q).2 hq))
  have hxx : x ∈ fb bag (bag x) := mem_fb.2 rfl
  have hnC : fb bag (bag x) ≠ C := fun h => hoff x hxx (by rw [← h]; exact hxx)
  have hne' : ∃ q, pa N q ≠ Y := by
    obtain ⟨Z, hZ⟩ := hne
    obtain ⟨q, rfl⟩ := pa_surj H N K Z
    exact ⟨q, hZ⟩
  by_cases h3 : (fb bag (bag x)).card = 3
  · obtain ⟨y, z, w, n1, n2, n3, e, ⟨s, s1, s2⟩, ⟨s', s1', s2'⟩, hl⟩ := H.pr3 (bag x) (mem_filter.2 ⟨mem_univ _, hnC, h3⟩)
    have hy : pa N y = Y := (hpq y).2 (by rw [e]; simp)
    have hY : ∀ q, pa N q = pa N y ↔ q = y ∨ q = z ∨ q = w := fun q => by rw [hy, hpq, e]; simp
    rw [← hy]
    rcases hl with ⟨l, hl⟩ | hl
    · exact triple_line H.toMap K (by have := H.hm; omega) n1 n2 n3 hY hl
    · exact triple_far H.toMap K n1 n2 n3 hY s1 s2 s1' s2' hl
  have hcard : (fb bag (bag x)).card ≤ 2 := by have := (H.sm _).resolve_left hnC; omega
  have hxY : pa N x = Y := (hpq x).2 hxx
  rw [← hxY]
  by_cases hs : ∃ x', x' ≠ x ∧ x' ∈ fb bag (bag x)
  · obtain ⟨x', h12, h13⟩ := hs
    refine small_att H.toMap K (x := x) (x' := x') (fun q => ?_)
      (H.pr x x' h12.symm (mem_fb.1 h13).symm (hoff x hxx) hcard) (by rwa [hxY])
    rw [hxY, hpq]
    have : ({x, x'} : Finset P) = fb bag (bag x) := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_pair h12.symm]; exact hcard)
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [← this]; simp
  · push Not at hs
    obtain ⟨t, ht⟩ := H.ex_line x
    refine small_att H.toMap K (x := x) (x' := x) (fun q => ?_) ⟨t, ht, ht⟩ (by rwa [hxY])
    rw [hxY, hpq, or_self]
    exact ⟨fun h => by_contra fun h' => hs q h' h, fun h => h ▸ hxx⟩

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
      simp only [ite_eq_left hY] at h6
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
theorem no_normal (H : Bag6 tr bag C m κ) (N : Normal (ta tr bag)) (hodd : Odd (Fintype.card V)) : False := by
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
    rw [rg_card H N K, ite_eq_left (hr Y hY)] at this; omega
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
    have key : ∀ Y ∈ E.filter fun Y => Disjoint C (pts N Y), m ≤ (pts N Y ∩ Mt bag C).card + (t3 N C Y).card := by
      intro Y hY
      obtain ⟨h7, h8⟩ := mem_filter.1 hY
      obtain ⟨h9, h10⟩ := mem_filter.1 h7
      have h11 : cc N Y ≠ 1 := fun h => (mem_filter.1 h9).2 (small_light H N K h h8 (by
        obtain ⟨Z, -, hne⟩ := exists_mem_ne h3 Y; exact ⟨Z, hne⟩))
      have h12 := cc_pos H N K Y
      have h13 := rg_card H N K Y
      rw [ite_eq_left (hr Y h9)] at h13
      have h14 := pts_off H N K h8
      have h15 := (t3_le H N K Y).trans H.T2
      obtain ⟨h16, h19, -⟩ := regs H N K Y (by omega) (by omega)
      have h20 : 2 * (rg N 𝓒 Y).card ≤ (pts N Y).card := by
        have h21 : m * (2 * (rg N 𝓒 Y).card) ≤ m * (pts N Y).card := by
          rw [show m * (2 * (rg N 𝓒 Y).card) = 2 * m * (rg N 𝓒 Y).card by ring]; omega
        exact Nat.le_of_mul_le_mul_left h21 H.m0
      have h17 := pts_Mt H N K (Y := Y)
      rw [sdiff_eq_self_of_disjoint h8.symm] at h17
      have h18 : (rg N 𝓒 Y).card ≤ cc N Y := rg_le H N K Y
      omega
    have a1 := key Y hY
    have a2 := key Z hZ
    have h7 : ((pts N Y ∩ Mt bag C) ∪ (pts N Z ∩ Mt bag C)).card ≤ (Mt bag C).card :=
      card_le_card (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint] at h7
    · have h8 : (t3 N C Y ∪ t3 N C Z).card ≤ (Tb bag C).card := by
        refine card_le_card (union_subset ?_ ?_) <;> intro v hv <;>
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩
      rw [card_union_of_disjoint] at h8
      · have := H.few; have := H.κ2; omega
      · rw [disjoint_left]; intro v h9 h10
        exact hne ((mem_filter.1 (mem_filter.1 h9).1).2.symm.trans (mem_filter.1 (mem_filter.1 h10).1).2)
    · rw [disjoint_left]; intro p h9 h10
      exact hne (((mem_pts N).1 (mem_inter.1 h9).1).symm.trans ((mem_pts N).1 (mem_inter.1 h10).1))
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
theorem exists_forest (H : Bag6 tr bag C m κ) (hV : Odd (Fintype.card V)) :
    ∃ S : Finset (TU tr bag), IsForest (ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity (ta tr bag) (ta_card H.card3) hV).resolve_right fun ⟨N⟩ =>
    no_normal H N hV

end Four

end ReflEvenCubic
