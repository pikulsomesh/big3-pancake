import Face.Count

/-! Merging a set of points for small degree (`lovasz/FACE_SMALL.md`, section 1): counts for sets
of points in an abstract system of triples. `Z` is the set that is merged. -/

namespace FaceSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ FF zz n1 cr)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {M d w l : ℕ} {Z : Finset V}

/-- number of points of a triple in `B` -/
noncomputable def inc (τ : T → Finset V) (B : Finset V) (t : T) : ℕ :=
  ((τ t).filter fun x => x ∈ B).card

/-- triples that meet both sets -/
noncomputable def meet (τ : T → Finset V) (A B : Finset V) : ℕ :=
  (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∈ B).card

lemma inc_pos {B : Finset V} {t : T} : 0 < inc τ B t ↔ ∃ x ∈ τ t, x ∈ B := by
  rw [inc, card_pos]
  exact ⟨fun ⟨x, h⟩ => ⟨x, mem_filter.1 h⟩, fun ⟨x, h⟩ => ⟨x, mem_filter.2 h⟩⟩

lemma inc_sum (B : Finset V) (t : T) : inc τ B t = ∑ x ∈ B, if x ∈ τ t then 1 else 0 := by
  rw [← card_filter, inc]; congr 1; ext x; simp only [mem_filter]; tauto

lemma nZ_eq (t : T) : nZ τ Z t = inc τ Z t := rfl

section
variable (h3 : ∀ t, (τ t).card = 3)
include h3

lemma split3 (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) (t : T) :
    inc τ B t + nZ τ Z t + ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card = 3 := by
  rw [← h3 t, nZ, inc, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]
    have := hB x
    tauto
  · rw [disjoint_left]; intro x; simp only [mem_union, mem_filter]; tauto
  · rw [disjoint_left]; intro x; simp only [mem_filter]
    have := hB x
    tauto

lemma zz_inc (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) :
    zz τ Z B = ∑ t, if 2 ≤ nZ τ Z t then inc τ B t else 0 := by
  rw [zz, card_filter]
  refine sum_congr rfl fun t _ => ?_
  have h := split3 h3 B hB t
  have h1 := inc_pos (τ := τ) (B := B) (t := t)
  by_cases h2 : 2 ≤ nZ τ Z t
  · by_cases h4 : ∃ x ∈ τ t, x ∈ B
    · have := h1.2 h4
      rw [ite_eq_left (show 2 ≤ nZ τ Z t ∧ _ from ⟨h2, h4⟩), ite_eq_left h2]; omega
    · have : ¬ 0 < inc τ B t := fun h => h4 (h1.1 h)
      rw [ite_eq_right fun h => h4 h.2, ite_eq_left h2]; omega
  · rw [ite_eq_right fun h => h2 h.1, ite_eq_right h2]

omit h3 in
lemma FF_inc (B : Finset V) : FF τ Z B = ∑ t, if nZ τ Z t ≤ 1 ∧ 0 < inc τ B t ∧
    0 < ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card then 1 else 0 := by
  rw [FF, card_filter]
  refine sum_congr rfl fun t _ => ?_
  have h1 := inc_pos (τ := τ) (B := B) (t := t)
  have h2 : 0 < ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card ↔ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z := by
    rw [card_pos]
    exact ⟨fun ⟨x, h⟩ => ⟨x, mem_filter.1 h⟩, fun ⟨x, h⟩ => ⟨x, mem_filter.2 h⟩⟩
  exact if_congr (and_congr Iff.rfl (and_congr h1.symm h2.symm)) rfl rfl

/-- **(1.2)** of `FACE_SMALL.md`. -/
lemma small (hd : 2 * M = d * w) (hdeg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M)
    (hcod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ w)
    (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) :
    (B.card * (d + 1)) * w ≤ (B.card * B.card) * w + (2 * FF τ Z B + (n1 τ Z B + 2 * zz τ Z B)) := by
  have h0 : ∀ x ∈ B, (d + 1) * w ≤ B.card * w +
      ∑ t, if x ∈ τ t then ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card + nZ τ Z t else 0 := by
    intro x hx
    have h1 : ∑ y ∈ B.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
        (B.card - 1) * w := by
      rw [← card_erase_of_mem hx, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => hcod x y (ne_of_mem_erase hy).symm
    have h2 : (B.card - 1) * w + w = B.card * w := by
      rw [← Nat.succ_mul]; congr 1; have := card_pos.2 ⟨x, hx⟩; omega
    have h4 : 2 * M ≤ ∑ y ∈ B.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card +
        ∑ t, if x ∈ τ t then ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card + nZ τ Z t else 0 := by
      rw [← hdeg x]
      rw [card_filter, sum_congr rfl fun y _ => card_filter _ _]
      rw [sum_comm, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      by_cases hxt : x ∈ τ t
      swap
      · simp [hxt]
      simp only [hxt, true_and, ite_true]
      have h3 := split3 h3 B hB t
      try simp only [← card_filter]
      have h5 : ((B.erase x).filter fun y => y ∈ τ t).card + 1 = inc τ B t := by
        have : (B.erase x).filter (fun y => y ∈ τ t) = ((τ t).filter fun x => x ∈ B).erase x := by
          ext y; simp only [mem_filter, mem_erase]; tauto
        rw [this, card_erase_add_one (mem_filter.2 ⟨hxt, hx⟩)]; rfl
      omega
    rw [add_mul, one_mul]; omega
  have h1 := sum_le_sum h0
  rw [sum_const, sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul, sum_comm, ← mul_assoc,
    ← mul_assoc] at h1
  refine h1.trans (Nat.add_le_add_left ?_ _)
  rw [zz_inc h3 B hB, FF_inc, n1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, card_filter, ← inc_sum]
  have h := split3 h3 B hB t
  change _ ≤ _ + ((if nZ τ Z t = 1 then inc τ B t else 0) + _)
  generalize inc τ B t = p at *
  generalize nZ τ Z t = q at *
  generalize ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card = r at *
  have : p ≤ 3 := by omega
  have : q ≤ 3 := by omega
  obtain rfl : r = 3 - p - q := by omega
  interval_cases p <;> interval_cases q <;> simp_all

/-- **(1.1)**: a point has at most `l` neighbours in `Z`. -/
lemma zeta (hcod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ w)
    (hl : Z.card = l) (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) :
    n1 τ Z B + 2 * zz τ Z B ≤ (B.card * l) * w := by
  have h1 : ∑ x ∈ B, ∑ z ∈ Z, (univ.filter fun t => x ∈ τ t ∧ z ∈ τ t).card ≤
      (B.card * l) * w := by
    rw [mul_assoc, ← smul_eq_mul B.card]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← hl, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun z hz => hcod x z fun h => hB z hz (h ▸ hx)
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∑ x ∈ B, ∑ z ∈ Z, (univ.filter fun t => x ∈ τ t ∧ z ∈ τ t).card =
      ∑ t, inc τ B t * nZ τ Z t := by
    simp only [card_filter, nZ_eq, inc_sum, sum_mul_sum]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
    by_cases h1 : x ∈ τ t <;> by_cases h2 : z ∈ τ t <;> simp [h1, h2]
  rw [h2, zz_inc h3 B hB, n1, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h := split3 h3 B hB t
  change (if nZ τ Z t = 1 then inc τ B t else 0) + _ = _
  generalize inc τ B t = p at *
  generalize nZ τ Z t = q at *
  have : p ≤ 3 := by omega
  have : q ≤ 3 := by omega
  interval_cases q <;> interval_cases p <;> first | omega | simp

/-- **(1.3)**: the triples that cross `B`. -/
lemma cross (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) :
    2 * cr τ B ≤ 2 * FF τ Z B + 2 * zz τ Z B + n1 τ Z B := by
  rw [cr, FF_inc, zz_inc h3 B hB, n1, card_filter, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h' : (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B
  swap
  · rw [ite_eq_right h']; exact Nat.zero_le _
  rw [ite_eq_left h']
  have h1 := inc_pos.2 h'.1
  have h2 : inc τ B t < 3 := by
    obtain ⟨x, hx, hxB⟩ := h'.2
    rw [← h3 t]
    exact card_lt_card (filter_ssubset.2 ⟨x, hx, hxB⟩)
  have h := split3 h3 B hB t
  change _ ≤ _ + (if nZ τ Z t = 1 then inc τ B t else 0)
  generalize inc τ B t = p at *
  generalize nZ τ Z t = q at *
  generalize ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card = r at *
  split_ifs <;> omega

/-- All triples with a point in `Z`. -/
lemma total (hdeg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M) (hl : Z.card = l) :
    n1 τ Z Zᶜ + 4 * zz τ Z Zᶜ ≤ 2 * (l * M) := by
  have hB : ∀ z ∈ Z, z ∉ Zᶜ := fun z hz h => (mem_compl.1 h) hz
  have h1 : ∑ t, nZ τ Z t = l * M := by
    rw [← hl, ← smul_eq_mul, ← sum_const, ← sum_congr rfl fun z _ => hdeg z]
    simp only [nZ_eq, inc_sum, card_filter]
    exact sum_comm
  rw [zz_inc h3 _ hB, n1, ← h1, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h := split3 h3 _ hB t
  have h2 : ((τ t).filter fun x => x ∉ Zᶜ ∧ x ∉ Z).card = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => h.1 (mem_compl.2 h.2))
  change (if nZ τ Z t = 1 then inc τ Zᶜ t else 0) + _ ≤ _
  split_ifs <;> omega

end

/-! Disjoint sets and the rest -/

/-- the points outside `Z` and outside the sets `A i` -/
noncomputable def rest {ι : Type*} (I : Finset ι) (A : ι → Finset V) (Z : Finset V) : Finset V :=
  univ.filter fun x => x ∉ Z ∧ ∀ i ∈ I, x ∉ A i

section
variable {ι : Type*} (I : Finset ι) (A : ι → Finset V)

lemma rest_Z : ∀ z ∈ Z, z ∉ rest I A Z := fun _ hz h => (mem_filter.1 h).2.1 hz

variable (hA : ∀ i ∈ I, ∀ z ∈ Z, z ∉ A i)
  (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
include hA hdis

lemma inc_all (t : T) : ∑ i ∈ I, inc τ (A i) t + inc τ (rest I A Z) t = inc τ Zᶜ t := by
  simp only [inc]
  rw [← card_biUnion, ← card_union_of_disjoint]
  · congr 1; ext x
    simp only [mem_union, mem_biUnion, mem_filter, rest, mem_univ, true_and, mem_compl]
    constructor
    · rintro (⟨i, hi, h1, h2⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h1, fun hz => hA i hi x hz h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : ∃ i ∈ I, x ∈ A i
      · obtain ⟨i, hi, h⟩ := h; exact Or.inl ⟨i, hi, h1, h⟩
      · push Not at h; exact Or.inr ⟨h1, h2, h⟩
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    exact (mem_filter.1 (mem_filter.1 hx').2).2.2 i hi (mem_filter.1 hx).2
  · intro i hi j hj hij
    exact disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hdis i hi j hj hij) (mem_filter.1 hx).2 (mem_filter.1 hx').2

lemma n1_all : ∑ i ∈ I, n1 τ Z (A i) + n1 τ Z (rest I A Z) = n1 τ Z Zᶜ := by
  simp only [n1]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have := inc_all (τ := τ) I A hA hdis t
  simp only [inc] at this
  split_ifs
  · exact this
  · simp

lemma zz_all (h3 : ∀ t, (τ t).card = 3) :
    ∑ i ∈ I, zz τ Z (A i) + zz τ Z (rest I A Z) = zz τ Z Zᶜ := by
  rw [sum_congr rfl fun i hi => zz_inc h3 (A i) (hA i hi), zz_inc h3 _ (rest_Z I A),
    zz_inc h3 _ (fun z hz h => (mem_compl.1 h) hz), sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have := inc_all (τ := τ) I A hA hdis t
  split_ifs
  · exact this
  · simp

end

lemma nZ_meet (h3 : ∀ t, (τ t).card = 3) {A B : Finset V} (hA : ∀ z ∈ Z, z ∉ A)
    (hB : ∀ z ∈ Z, z ∉ B) (hAB : Disjoint A B) {t : T} (ha : ∃ x ∈ τ t, x ∈ A)
    (hb : ∃ x ∈ τ t, x ∈ B) : nZ τ Z t ≤ 1 := by
  have e1 := split3 h3 A hA t
  have e2 := inc_pos.2 ha
  obtain ⟨y, hy, hyB⟩ := hb
  have e3 : 0 < ((τ t).filter fun x => x ∉ A ∧ x ∉ Z).card := card_pos.2 ⟨y, mem_filter.2
    ⟨hy, disjoint_right.1 hAB hyB, fun hz => hB y hz hyB⟩⟩
  omega

/-- The triples at the rest `R` of two sets, and those that meet both sets. -/
lemma FF_two (h3 : ∀ t, (τ t).card = 3) (A B R : Finset V)
    (h : ∀ x, x ∉ Z → x ∈ A ∨ x ∈ B ∨ x ∈ R) (hA : ∀ z ∈ Z, z ∉ A) (hB : ∀ z ∈ Z, z ∉ B)
    (hR : ∀ z ∈ Z, z ∉ R) (hAB : Disjoint A B) (hAR : Disjoint A R) (hBR : Disjoint B R) :
    FF τ Z R + meet τ A B ≤ FF τ Z A + FF τ Z B := by
  rw [FF, FF, FF, meet, card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h1 : (∃ x ∈ τ t, x ∈ A) → (∃ x ∈ τ t, x ∈ B) → nZ τ Z t ≤ 1 := nZ_meet h3 hA hB hAB
  have a1 : (∃ x ∈ τ t, x ∈ A) → (∃ x ∈ τ t, x ∈ B) →
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z) ∧
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z) := by
    intro ha hb
    have hn := h1 ha hb
    obtain ⟨x, hx, hxA⟩ := ha
    obtain ⟨y, hy, hyB⟩ := hb
    exact ⟨⟨hn, ⟨x, hx, hxA⟩, y, hy, disjoint_right.1 hAB hyB, fun hz => hB y hz hyB⟩,
      hn, ⟨y, hy, hyB⟩, x, hx, disjoint_left.1 hAB hxA, fun hz => hA x hz hxA⟩
  have a2 : (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R ∧ x ∉ Z) →
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z) ∨
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z) := by
    rintro ⟨hn, ⟨x, hx, hxR⟩, y, hy, hyR, hyZ⟩
    rcases h y hyZ with h | h | h
    · exact Or.inl ⟨hn, ⟨y, hy, h⟩, x, hx, disjoint_right.1 hAR hxR, fun hz => hR x hz hxR⟩
    · exact Or.inr ⟨hn, ⟨y, hy, h⟩, x, hx, disjoint_right.1 hBR hxR, fun hz => hR x hz hxR⟩
    · exact absurd h hyR
  by_cases c : (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∈ B
  · obtain ⟨b1, b2⟩ := a1 c.1 c.2
    rw [ite_eq_left c, ite_eq_left b1, ite_eq_left b2]
    split_ifs <;> omega
  · rw [ite_eq_right c]
    by_cases c' : nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R ∧ x ∉ Z
    · rcases a2 c' with b | b
      · rw [ite_eq_left c', ite_eq_left b]; omega
      · rw [ite_eq_left c', ite_eq_left b]; omega
    · rw [ite_eq_right c']; omega

lemma meet_le (h3 : ∀ t, (τ t).card = 3) (A B : Finset V) (hA : ∀ z ∈ Z, z ∉ A)
    (hB : ∀ z ∈ Z, z ∉ B) (hAB : Disjoint A B) : meet τ A B ≤ FF τ Z A := by
  refine card_le_card fun t ht => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
  have h4 := nZ_meet h3 hA hB hAB h1 h2
  obtain ⟨y, hy, hyB⟩ := h2
  exact mem_filter.2 ⟨mem_univ _, h4, h1, y, hy, disjoint_right.1 hAB hyB, fun hz => hB y hz hyB⟩

lemma FF_le_meet (A R : Finset V) (h : ∀ x, x ∉ Z → x ∈ A ∨ x ∈ R) :
    FF τ Z R ≤ meet τ A R := by
  refine card_le_card fun t ht => ?_
  obtain ⟨-, -, h1, y, hy, hyR, hyZ⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨mem_univ _, ⟨y, hy, (h y hyZ).resolve_right hyR⟩, h1⟩

end FaceSmall
