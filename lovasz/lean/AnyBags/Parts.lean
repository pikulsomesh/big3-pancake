import AnyBags.Basic

/-! Parts and blocks: the map `π` sends a point to its part, a block is a set of parts. The triples with points in
three parts lie in blocks, and two blocks share at most one part. -/

namespace AnyBags

universe u

open Finset HardCase
open Classical

variable {P Q T : Type u} [Fintype P] [Fintype Q] [Fintype T]

/-- the parts of a triple -/
noncomputable def im (tr : T → Finset P) (π : P → Q) (t : T) : Finset Q := (tr t).image π

/-- the points of a triple in the part `Y` -/
noncomputable def cn (tr : T → Finset P) (π : P → Q) (Y : Q) (t : T) : ℕ := ((tr t).filter fun p => π p = Y).card

/-- the points of a part -/
noncomputable def pt (π : P → Q) (Y : Q) : Finset P := univ.filter fun p => π p = Y

/-- the triples with three parts in `B` that meet `Y` -/
noncomputable def cI (tr : T → Finset P) (π : P → Q) (B : Finset Q) (Y : Q) : ℕ :=
  (univ.filter fun t => (im tr π t).card = 3 ∧ im tr π t ⊆ B ∧ Y ∈ im tr π t).card

/-- the triples with three parts that meet `Y` -/
noncomputable def c3 (tr : T → Finset P) (π : P → Q) (Y : Q) : ℕ :=
  (univ.filter fun t => (im tr π t).card = 3 ∧ Y ∈ im tr π t).card

/-- the triples with one point in `Y` and two points in another part -/
noncomputable def c1 (tr : T → Finset P) (π : P → Q) (Y : Q) : ℕ :=
  (univ.filter fun t => (im tr π t).card = 2 ∧ cn tr π Y t = 1).card

/-- the triples with two points in `Y` and one in another part -/
noncomputable def c2 (tr : T → Finset P) (π : P → Q) (Y : Q) : ℕ :=
  (univ.filter fun t => (im tr π t).card = 2 ∧ cn tr π Y t = 2).card

variable {tr : T → Finset P} {l d m : ℕ} {π : P → Q}

lemma mem_pt {Y : Q} {p : P} : p ∈ pt π Y ↔ π p = Y := by simp [pt]

lemma mem_im {Y : Q} {t : T} : Y ∈ im tr π t ↔ ∃ p ∈ tr t, π p = Y := by simp [im]

lemma cn_pos {Y : Q} {t : T} : 1 ≤ cn tr π Y t ↔ Y ∈ im tr π t := by
  rw [mem_im, cn, Nat.one_le_iff_ne_zero, Nat.ne_zero_iff_zero_lt, card_pos]
  simp [Finset.Nonempty]

lemma sum_cn (t : T) : ∑ Y ∈ im tr π t, cn tr π Y t = (tr t).card := by
  rw [card_eq_sum_card_image π]; rfl

lemma sum_cn' (t : T) : ∑ Y, cn tr π Y t = (tr t).card := by
  rw [← sum_cn (π := π)]
  refine (sum_subset (subset_univ _) fun Y _ h => ?_).symm
  have := mt cn_pos.1 h; omega

namespace Tri
variable (H : Tri tr l d m)
include H

/-- In a triple with three parts each part has one point, in one with two parts the numbers are 1 and 2. -/
lemma cn_three {Y : Q} {t : T} (h : (im tr π t).card = 3) : cn tr π Y t = if Y ∈ im tr π t then 1 else 0 := by
  by_cases hY : Y ∈ im tr π t
  · rw [if_pos hY]
    have h1 := sum_cn (π := π) (tr := tr) t
    rw [H.card3, ← add_sum_erase _ _ hY] at h1
    have h2 := card_nsmul_le_sum ((im tr π t).erase Y) (fun Z => cn tr π Z t) 1
      fun Z hZ => cn_pos.2 (mem_of_mem_erase hZ)
    rw [card_erase_of_mem hY, h, smul_eq_mul] at h2
    have := cn_pos.2 hY
    omega
  · rw [if_neg hY]; have := mt cn_pos.1 hY; omega

lemma cn_two {Y : Q} {t : T} (h : (im tr π t).card = 2) (hY : Y ∈ im tr π t) :
    ∃ Z ∈ im tr π t, Z ≠ Y ∧ im tr π t = {Y, Z} ∧ cn tr π Y t + cn tr π Z t = 3 ∧ 1 ≤ cn tr π Y t ∧
      1 ≤ cn tr π Z t := by
  obtain ⟨Z, hZ⟩ := card_eq_one.1 (by rw [card_erase_of_mem hY, h] : ((im tr π t).erase Y).card = 1)
  have h1 : Z ∈ (im tr π t).erase Y := by rw [hZ]; exact mem_singleton_self _
  obtain ⟨h2, h3⟩ := mem_erase.1 h1
  have e : im tr π t = {Y, Z} := by rw [← insert_erase hY, hZ]
  refine ⟨Z, h3, h2, e, ?_, cn_pos.2 hY, cn_pos.2 h3⟩
  have h4 := sum_cn (π := π) (tr := tr) t
  rw [e, H.card3, sum_pair h2.symm] at h4; exact h4

/-- The triples with two parts, counted at both parts. -/
lemma sum_one_two : ∑ Y : Q, c1 tr π Y = ∑ Y : Q, c2 tr π Y := by
  simp only [c1, c2, card_filter]
  rw [sum_comm, sum_comm (s := (univ : Finset Q))]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (im tr π t).card = 2
  · obtain ⟨Y, hY⟩ := card_pos.1 (by omega : 0 < (im tr π t).card)
    obtain ⟨Z, hZ, hne, e, h1, h2, h3⟩ := H.cn_two h hY
    have key : ∀ k, 1 ≤ k → ∑ X : Q, (if (im tr π t).card = 2 ∧ cn tr π X t = k then 1 else 0) =
        (if cn tr π Y t = k then 1 else 0) + if cn tr π Z t = k then 1 else 0 := by
      intro k hk
      rw [← sum_subset (subset_univ ({Y, Z} : Finset Q)), sum_pair hne.symm]
      · simp [h]
      · intro X _ hX
        rw [← e] at hX
        have := mt cn_pos.1 hX
        rw [if_neg]; rintro ⟨-, h5⟩; omega
    rw [key 1 le_rfl, key 2 (by omega)]
    split_ifs <;> omega
  · simp [h]

/-- All triples at the points of a part. -/
lemma sum_deg (Y : Q) : ∑ t, cn tr π Y t = m * (pt π Y).card := by
  have e : ∀ t, cn tr π Y t = ∑ p ∈ pt π Y, if p ∈ tr t then 1 else 0 := fun t => by
    rw [← card_filter]; exact congrArg card (Finset.ext fun p => by simp [mem_pt, and_comm])
  rw [sum_congr rfl fun t _ => e t, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter, ← H.deg p]; rfl

lemma part_deg (Y : Q) : 2 * c2 tr π Y + c1 tr π Y + c3 tr π Y ≤ m * (pt π Y).card := by
  rw [← H.sum_deg, c1, c2, c3]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h3 : (im tr π t).card = 3
  · rw [H.cn_three h3]; simp [h3]
  · by_cases h2 : (im tr π t).card = 2
    · simp only [h2]; split_ifs <;> omega
    · simp [h2, h3]

/-- At a single point every triple has two or three parts. -/
lemma single_deg {Y : Q} (hY : (pt π Y).card = 1) : c1 tr π Y + c3 tr π Y = m := by
  have h := H.sum_deg (π := π) Y
  rw [hY, mul_one] at h
  rw [← h, c1, c3]
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h1 : cn tr π Y t ≤ 1 := by
    rw [← hY]; exact card_le_card fun p hp => mem_pt.2 (mem_filter.1 hp).2
  by_cases h3 : (im tr π t).card = 3
  · rw [H.cn_three h3]; simp [h3]
  · by_cases hY' : Y ∈ im tr π t
    · have h2 := cn_pos.2 hY'
      have h4 : (im tr π t).card ≠ 1 := fun h5 => by
        have h6 := sum_cn (π := π) (tr := tr) t
        obtain ⟨Z, hZ⟩ := card_eq_one.1 h5
        rw [hZ, mem_singleton] at hY'
        rw [hZ, ← hY', sum_singleton, H.card3] at h6; omega
      have h5 : (im tr π t).card ≤ 3 := card_image_le.trans (H.card3 t).le
      have h6 := card_pos.2 ⟨Y, hY'⟩
      have h7 : (im tr π t).card = 2 := by omega
      have h8 : cn tr π Y t = 1 := by omega
      simp [h7, h8]
    · have h2 := mt cn_pos.1 hY'
      have h8 : cn tr π Y t = 0 := by omega
      simp [h8, hY']

lemma single_two {Y : Q} (hY : (pt π Y).card = 1) : c2 tr π Y = 0 := by
  have h1 := H.part_deg (π := π) Y
  have h2 := H.single_deg hY
  rw [hY] at h1; omega

/-- Ordered pairs of points of `Y` with a common triple. -/
lemma sum_pairs (Y : Q) : ∑ t, (pt π Y ∩ tr t).offDiag.card ≤ l * ((pt π Y).card * ((pt π Y).card - 1)) := by
  have e : ∀ t, (pt π Y ∩ tr t).offDiag.card = ∑ x ∈ (pt π Y).offDiag, if x.1 ∈ tr t ∧ x.2 ∈ tr t then 1 else 0 := by
    intro t
    rw [← card_filter]; refine congrArg card (Finset.ext fun x => ?_)
    simp only [mem_offDiag, mem_inter, mem_filter]; tauto
  rw [sum_congr rfl fun t _ => e t, sum_comm]
  have h1 : (pt π Y).offDiag.card = (pt π Y).card * ((pt π Y).card - 1) := by
    rw [offDiag_card, Nat.mul_sub_one]
  rw [← h1, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← card_filter]
  rcases H.pair x.1 x.2 (mem_offDiag.1 hx).2.2 with h | h
  · exact (le_of_eq h).trans (Nat.zero_le _)
  · exact le_of_eq h

lemma two_le (Y : Q) : 2 * c2 tr π Y ≤ l * ((pt π Y).card * ((pt π Y).card - 1)) := by
  refine le_trans ?_ (H.sum_pairs Y)
  rw [c2, card_filter, mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (im tr π t).card = 2 ∧ cn tr π Y t = 2
  · have h1 : (pt π Y ∩ tr t).card = 2 := by
      rw [← h.2]; exact congrArg card (Finset.ext fun p => by simp [mem_pt, and_comm])
    rw [if_pos h, offDiag_card, h1]; omega
  · simp [h]

/-- A part that meets no triple with three parts. -/
lemma one_ge {Y : Q} (h0 : c3 tr π Y = 0) :
    m * (pt π Y).card ≤ c1 tr π Y + l * ((pt π Y).card * ((pt π Y).card - 1)) := by
  refine le_trans ?_ (Nat.add_le_add_left (H.sum_pairs Y) _)
  rw [← H.sum_deg, c1, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h1 : (pt π Y ∩ tr t).card = cn tr π Y t :=
    congrArg card (Finset.ext fun p => by simp [mem_pt, and_comm])
  rw [offDiag_card, h1]
  have h2 : cn tr π Y t ≤ 3 := (card_filter_le _ _).trans (H.card3 t).le
  by_cases hY : Y ∈ im tr π t
  · have h3 : (im tr π t).card ≠ 3 := fun h =>
      (card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, h, hY⟩⟩).ne' h0
    have h5 : (im tr π t).card ≤ 3 := card_image_le.trans (H.card3 t).le
    have h6 := card_pos.2 ⟨Y, hY⟩
    have h7 := cn_pos.2 hY
    by_cases h8 : (im tr π t).card = 2
    · interval_cases hc : cn tr π Y t <;> simp [h8]
    · have h9 := sum_cn (π := π) (tr := tr) t
      obtain ⟨Z, hZ⟩ := card_eq_one.1 (by omega : (im tr π t).card = 1)
      rw [hZ, mem_singleton] at hY
      rw [hZ, ← hY, sum_singleton, H.card3] at h9
      rw [h9]; split_ifs <;> omega
  · have := mt cn_pos.1 hY
    have : cn tr π Y t = 0 := by omega
    simp [this]

end Tri

/-- The blocks. -/
structure Blk (tr : T → Finset P) (π : P → Q) (𝓑 : Finset (Finset Q)) : Prop where
  surj : Function.Surjective π
  three : ∀ B ∈ 𝓑, 3 ≤ B.card
  cover : ∀ t, (im tr π t).card = 3 → ∃ B ∈ 𝓑, im tr π t ⊆ B
  inter : ∀ B ∈ 𝓑, ∀ C ∈ 𝓑, B ≠ C → (B ∩ C).card ≤ 1

namespace Blk
variable {𝓑 : Finset (Finset Q)} (K : Blk tr π 𝓑)
include K

lemma uniq {B C : Finset Q} (hB : B ∈ 𝓑) (hC : C ∈ 𝓑) {Y Z : Q} (hne : Y ≠ Z) (h1 : Y ∈ B) (h2 : Z ∈ B)
    (h3 : Y ∈ C) (h4 : Z ∈ C) : B = C := by
  by_contra h
  have := K.inter B hB C hC h
  have h5 : ({Y, Z} : Finset Q) ⊆ B ∩ C := by
    intro X hX; simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl <;> simp [*]
  have := card_le_card h5
  rw [card_pair hne] at this; omega

lemma sum_cI (Y : Q) : ∑ B ∈ 𝓑.filter (Y ∈ ·), cI tr π B Y = c3 tr π Y := by
  simp only [cI, c3, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (im tr π t).card = 3 ∧ Y ∈ im tr π t
  · obtain ⟨B, hB, hs⟩ := K.cover t h.1
    obtain ⟨Z, hZ, hne⟩ := exists_mem_ne (by omega : 1 < (im tr π t).card) Y
    rw [if_pos h, sum_eq_single B]
    · simp [h, hs]
    · intro C hC hne'
      rw [if_neg]; rintro ⟨-, h1, h2⟩
      exact hne' (K.uniq (mem_filter.1 hC).1 hB hne (h1 hZ) (h1 h2) (hs hZ) (hs h2))
    · exact fun h1 => absurd (mem_filter.2 ⟨hB, hs h.2⟩) h1
  · rw [if_neg h]; refine sum_eq_zero fun B _ => if_neg ?_; tauto

lemma pt_pos (Y : Q) : 1 ≤ (pt π Y).card := by
  obtain ⟨p, hp⟩ := K.surj Y; exact card_pos.2 ⟨p, mem_pt.2 hp⟩

end Blk

end AnyBags
