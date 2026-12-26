import HardCase.Criterion

/-! Switching a face: the counting argument of `lovasz/FACE.md`, sections 3 to 5, for an abstract
system of triples. `Z` is the set of points of the face. A triple is counted `u` times (six times
for a group). The points of `Z` are not merged: they lie in one part of the normal form. -/

namespace Face

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m l w : ℕ}
  {Z : Finset V} {e o : ℕ}

/-- the number of points of a triple in `Z` -/
noncomputable def nZ (τ : T → Finset V) (Z : Finset V) (t : T) : ℕ :=
  ((τ t).filter fun x => x ∈ Z).card

/-- `F(B)`: triples that are not side triples and meet both `B` and the other points outside `Z`. -/
noncomputable def FF (τ : T → Finset V) (Z B : Finset V) : ℕ :=
  (univ.filter fun t => nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z).card

/-- side triples whose third point is in `B` -/
noncomputable def zz (τ : T → Finset V) (Z B : Finset V) : ℕ :=
  (univ.filter fun t => 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ B).card

/-- incidences of `B` with the triples that have one point in `Z` -/
noncomputable def n1 (τ : T → Finset V) (Z B : Finset V) : ℕ :=
  ∑ t, if nZ τ Z t = 1 then ((τ t).filter fun x => x ∈ B).card else 0

/-- the triples that meet `B` and its complement -/
noncomputable def cr (τ : T → Finset V) (B : Finset V) : ℕ :=
  (univ.filter fun t => (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B).card

/-- The conditions (P1) and (P2) for a face with `l` points, and `4 ≤ m`, `l ≤ m`. -/
structure Sys (τ : T → Finset V) (s : V) (m l w : ℕ) (Z : Finset V) : Prop
    extends SysC τ s (m * w) (2 * m) Z where
  wpos : 0 < w
  mem : s ∈ Z
  deg' : ∀ x, (univ.filter fun t => x ∈ τ t).card = m * w
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ w
  cod' : ∀ x y, x ≠ y → ∀ t, x ∈ τ t → y ∈ τ t →
    w ≤ (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card
  cardZ : Z.card = l
  le2 : ∀ t, nZ τ Z t ≤ 2
  side : (univ.filter fun t => 2 ≤ nZ τ Z t).card = l * w
  out : ∀ x, x ∉ Z → (univ.filter fun t => x ∈ τ t ∧ 1 ≤ nZ τ Z t).card ≤ w
  hm : 4 ≤ m
  hl : l ≤ m

section Sets
variable (H : Sys τ s m l w Z)
include H

/-- A triple with a point in `B`, outside `Z`, has at most three points in the three classes. -/
lemma split (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) (t : T) :
    ((τ t).filter fun x => x ∈ B).card + nZ τ Z t +
      ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card = 3 := by
  rw [← H.card3 t, nZ, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]
    have := hB x
    tauto
  · rw [disjoint_left]; intro x; simp only [mem_union, mem_filter]; tauto
  · rw [disjoint_left]; intro x; simp only [mem_filter]
    have := hB x
    tauto

/-- **(2)** of `FACE.md`: a set of `b` points outside `Z` has `2F(B) ≥ b(2m - 1 - b)`. -/
lemma small (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) :
    2 * m * w * B.card ≤ B.card * B.card * w + B.card * w + 2 * FF τ Z B := by
  have h0 : ∀ x ∈ B, 2 * (m * w) ≤ (B.card - 1) * w + 2 * w +
      ∑ t, if x ∈ τ t then ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card else 0 := by
    intro x hx
    have hxZ : x ∉ Z := fun h => hB x h hx
    rw [← H.deg' x, card_filter, mul_sum]
    have h1 : ∑ y ∈ B.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
        (B.card - 1) * w := by
      rw [← card_erase_of_mem hx, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => H.cod x y (ne_of_mem_erase hy).symm
    have h2 := H.out x hxZ
    refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add h1 (Nat.mul_le_mul_left 2 h2)) _)
    simp only [card_filter]
    rw [sum_comm, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases hxt : x ∈ τ t
    swap
    · simp [hxt]
    simp only [hxt, true_and, ite_true]
    have h3 := split H B hB t
    have h4 := H.le2 t
    simp only [← card_filter]
    have h5 : ((B.erase x).filter fun y => y ∈ τ t).card + 1 =
        ((τ t).filter fun x => x ∈ B).card := by
      have : (B.erase x).filter (fun y => y ∈ τ t) = ((τ t).filter fun x => x ∈ B).erase x := by
        ext y; simp only [mem_filter, mem_erase]; tauto
      rw [this, card_erase_add_one (mem_filter.2 ⟨hxt, hx⟩)]
    split_ifs with h6 <;> omega
  have h1 := sum_le_sum h0
  rw [sum_const, sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul, sum_comm] at h1
  have h2 : ∑ t, ∑ x ∈ B, (if x ∈ τ t then ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card else 0) ≤
      2 * FF τ Z B := by
    rw [FF, card_filter, mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    have h3 := split H B hB t
    have h4 : (B.filter fun x => x ∈ τ t).card = ((τ t).filter fun x => x ∈ B).card := by
      congr 1; ext x; simp only [mem_filter]; tauto
    rw [h4]
    set p := ((τ t).filter fun x => x ∈ B).card with hp
    set q := ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card with hq
    rcases Nat.eq_zero_or_pos p with h5 | h5
    · rw [h5, zero_mul]; exact Nat.zero_le _
    rcases Nat.eq_zero_or_pos q with h6 | h6
    · rw [h6, mul_zero]; exact Nat.zero_le _
    rw [ite_eq_left]
    · have : p = 1 ∧ q = 1 ∨ p = 1 ∧ q = 2 ∨ p = 2 ∧ q = 1 := by omega
      rcases this with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> rw [h7, h8] <;> norm_num
    · obtain ⟨x, hx⟩ := card_pos.1 h5
      obtain ⟨y, hy⟩ := card_pos.1 h6
      exact ⟨by omega, ⟨x, mem_filter.1 hx⟩, y, mem_filter.1 hy⟩
  rcases Nat.eq_zero_or_pos B.card with hb | hb
  · rw [hb]; simp
  obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_lt hb
  rw [zero_add] at hb'
  rw [hb'] at h1 ⊢
  rw [Nat.add_sub_cancel] at h1
  nlinarith

/-- The triples that cross `B`. -/
lemma cut4 (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) :
    2 * cr τ B ≤ 2 * FF τ Z B + 2 * zz τ Z B + n1 τ Z B := by
  rw [cr, FF, zz, n1, card_filter, card_filter, card_filter, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨h1, y, hy, hyB⟩ := h
  have h3 := split H B hB t
  have h4 := H.le2 t
  rcases (by omega : 2 ≤ nZ τ Z t ∨ nZ τ Z t = 1 ∨ nZ τ Z t = 0) with h5 | h5 | h5
  · rw [ite_eq_left (show 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ B from ⟨h5, h1⟩)]; omega
  · rw [ite_eq_left h5]
    by_cases h6 : ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z
    · rw [ite_eq_left (show nZ τ Z t ≤ 1 ∧ _ ∧ _ from ⟨by omega, h1, h6⟩)]; omega
    · have : ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => h6 ⟨x, hx, h⟩)
      omega
  · have h6 : y ∉ Z := fun h => by
      have : 0 < nZ τ Z t := card_pos.2 ⟨y, mem_filter.2 ⟨hy, h⟩⟩
      omega
    rw [ite_eq_left (show nZ τ Z t ≤ 1 ∧ _ ∧ _ from ⟨by omega, h1, y, hy, hyB, h6⟩)]
    omega

/-- The triples with one point in `Z`. -/
lemma card_one : (univ.filter fun t => nZ τ Z t = 1).card + 2 * (l * w) = l * (m * w) := by
  have h1 : ∑ z ∈ Z, (univ.filter fun t => z ∈ τ t).card = l * (m * w) := by
    rw [sum_congr rfl fun z _ => H.deg' z, sum_const, H.cardZ, smul_eq_mul]
  rw [← h1, ← H.side]
  simp only [card_filter]
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h2 : ∑ z ∈ Z, (if z ∈ τ t then 1 else 0) = nZ τ Z t := by
    rw [← card_filter, nZ]; congr 1; ext x; simp only [mem_filter]; tauto
  rw [h2]
  have := H.le2 t
  rcases (by omega : nZ τ Z t = 0 ∨ nZ τ Z t = 1 ∨ nZ τ Z t = 2) with h | h | h <;> simp [h]

/-- A triple with one point in `Z` has two points in disjoint sets that avoid `Z`. -/
lemma tri_n1 {ι : Type*} (R : Finset ι) (A : ι → Finset V) (hA : ∀ i ∈ R, ∀ z ∈ Z, z ∉ A i)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (A i) (A j)) (t : T) :
    ∑ i ∈ R, ((τ t).filter fun x => x ∈ A i).card + nZ τ Z t ≤ 3 := by
  have h0 : ∑ i ∈ R, ((τ t).filter fun x => x ∈ A i).card =
      (R.biUnion fun i => (τ t).filter fun x => x ∈ A i).card := by
    rw [card_biUnion]
    intro i hi j hj hij
    exact disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hdis i hi j hj hij) (mem_filter.1 hx).2 (mem_filter.1 hx').2
  have h1 : (R.biUnion fun i => (τ t).filter fun x => x ∈ A i) ⊆ (τ t).filter fun x => ¬ x ∈ Z := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, fun hz => hA i hi x hz (mem_filter.1 hx).2⟩
  have h2 := card_filter_add_card_filter_not (s := τ t) (fun x => x ∈ Z)
  have h3 := card_le_card h1
  rw [H.card3] at h2
  rw [h0]
  change (filter (fun x => x ∈ Z) (τ t)).card + _ = 3 at h2
  unfold nZ
  omega

/-- Disjoint sets together have at most two incidences with each triple that has a point in `Z`. -/
lemma sum_n1 {ι : Type*} (R : Finset ι) (A : ι → Finset V) (hA : ∀ i ∈ R, ∀ z ∈ Z, z ∉ A i)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (A i) (A j)) :
    ∑ i ∈ R, n1 τ Z (A i) + 4 * (l * w) ≤ 2 * (l * (m * w)) := by
  have h1 : ∑ i ∈ R, n1 τ Z (A i) ≤ 2 * (univ.filter fun t => nZ τ Z t = 1).card := by
    simp only [n1]
    rw [sum_comm, card_filter, mul_sum]
    refine sum_le_sum fun t _ => ?_
    have := tri_n1 H R A hA hdis t
    by_cases h : nZ τ Z t = 1
    · simp only [h, ite_true] at this ⊢; omega
    · simp [h]
  have h2 := card_one H
  omega

lemma zz_eq (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) :
    zz τ Z B = ∑ t, if 2 ≤ nZ τ Z t then ((τ t).filter fun x => x ∈ B).card else 0 := by
  rw [zz, card_filter]
  refine sum_congr rfl fun t _ => ?_
  have h3 := split H B hB t
  by_cases h : 2 ≤ nZ τ Z t
  · by_cases h1 : ∃ x ∈ τ t, x ∈ B
    · obtain ⟨x, hx, hxB⟩ := h1
      have h4 : 0 < ((τ t).filter fun x => x ∈ B).card := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxB⟩⟩
      rw [ite_eq_left (show 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ B from ⟨h, x, hx, hxB⟩), ite_eq_left h]
      omega
    · have h4 : ((τ t).filter fun x => x ∈ B).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => h1 ⟨x, hx, h⟩)
      rw [ite_eq_left h, h4, ite_eq_right fun h => h1 h.2]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]

/-- Each side triple has one point outside `Z`. -/
lemma sum_zz {ι : Type*} (R : Finset ι) (A : ι → Finset V) (hA : ∀ i ∈ R, ∀ z ∈ Z, z ∉ A i)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (A i) (A j)) :
    ∑ i ∈ R, zz τ Z (A i) ≤ l * w := by
  rw [← H.side, sum_congr rfl fun i hi => zz_eq H (A i) (hA i hi), sum_comm, card_filter]
  refine sum_le_sum fun t _ => ?_
  have := tri_n1 H R A hA hdis t
  by_cases h : 2 ≤ nZ τ Z t
  · simp only [h, ite_true]; omega
  · simp [h]

/-- Sets that cover the points outside `Z` meet all side triples. -/
lemma zz_cover (A B C : Finset V) (h : ∀ x, x ∉ Z → x ∈ A ∨ x ∈ B ∨ x ∈ C) :
    l * w ≤ zz τ Z A + zz τ Z B + zz τ Z C := by
  rw [← H.side, zz, zz, zz]
  refine (card_le_card fun t ht => ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 := (mem_filter.1 ht).2
  obtain ⟨x, hx, hxZ⟩ : ∃ x ∈ τ t, x ∉ Z := by
    by_contra hn
    push Not at hn
    have h2 := H.le2 t
    rw [nZ, filter_true_of_mem hn, H.card3] at h2
    omega
  simp only [mem_union, mem_filter, mem_univ, true_and]
  rcases h x hxZ with h | h | h
  exacts [Or.inl (Or.inl ⟨h1, x, hx, h⟩), Or.inl (Or.inr ⟨h1, x, hx, h⟩), Or.inr ⟨h1, x, hx, h⟩]

lemma zz_card (A : Finset V) (hA : ∀ z ∈ Z, z ∉ A) : zz τ Z A ≤ A.card * w := by
  rw [zz, ← smul_eq_mul]
  refine (card_le_card (t := A.biUnion fun x => univ.filter fun t => x ∈ τ t ∧ 1 ≤ nZ τ Z t)
    fun t ht => ?_).trans (card_biUnion_le.trans
      (sum_le_card_nsmul _ _ _ fun x hx => H.out x fun h => hA x h hx))
  obtain ⟨-, h1, x, hx, hxA⟩ := mem_filter.1 ht
  exact mem_biUnion.2 ⟨x, hxA, mem_filter.2 ⟨mem_univ _, hx, by omega⟩⟩

omit H in
/-- The rest of the points outside `Z`. -/
lemma FF_rest (A B C : Finset V) (h : ∀ x, x ∉ Z → x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hZ : ∀ z ∈ Z, z ∉ A) :
    FF τ Z A ≤ FF τ Z B + FF τ Z C := by
  rw [FF, FF, FF]
  refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
  obtain ⟨-, h1, ⟨x, hx, hxA⟩, y, hy, hyA, hyZ⟩ := mem_filter.1 ht
  simp only [mem_union, mem_filter, mem_univ, true_and]
  rcases h y hyZ with h | h | h
  · exact absurd h hyA
  · exact Or.inl ⟨h1, ⟨y, hy, h⟩, x, hx, disjoint_left.1 hAB hxA, fun h => hZ x h hxA⟩
  · exact Or.inr ⟨h1, ⟨y, hy, h⟩, x, hx, disjoint_left.1 hAC hxA, fun h => hZ x h hxA⟩

/-- If at most `w` side triples meet `B`, they are the copies of one triple. -/
lemma few_side (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) (h : zz τ Z B ≤ w) :
    (Z.filter fun s => ∃ t, 2 ≤ nZ τ Z t ∧ s ∈ τ t ∧ ∃ x ∈ τ t, x ∈ B).card ≤ 2 := by
  by_cases h0 : ∃ t, 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ B
  swap
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 ?_)]
    · omega
    · rintro s - ⟨t, h1, -, h2⟩; exact h0 ⟨t, h1, h2⟩
  obtain ⟨t, ht, x, hx, hxB⟩ := h0
  have hxZ : x ∉ Z := fun h => hB x h hxB
  -- all triples at `x` with a point in `Z` contain the points of `t` in `Z`
  have h1 : ∀ s ∈ Z, s ∈ τ t → ∀ t', x ∈ τ t' → 1 ≤ nZ τ Z t' → s ∈ τ t' := by
    intro s hs hst t' h2 h3
    have hne : x ≠ s := fun e => hxZ (e ▸ hs)
    have h4 : (univ.filter fun t => x ∈ τ t ∧ s ∈ τ t) =
        univ.filter fun t => x ∈ τ t ∧ 1 ≤ nZ τ Z t := by
      refine eq_of_subset_of_card_le (fun t ht => ?_)
        ((H.out x hxZ).trans (H.cod' x s hne t hx hst))
      obtain ⟨-, h5, h6⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, h5, card_pos.2 ⟨s, mem_filter.2 ⟨h6, hs⟩⟩⟩
    have : t' ∈ univ.filter fun t => x ∈ τ t ∧ 1 ≤ nZ τ Z t := mem_filter.2 ⟨mem_univ _, h2, h3⟩
    rw [← h4] at this
    exact (mem_filter.1 this).2.2
  obtain ⟨s, hs⟩ := card_pos.1 (show 0 < nZ τ Z t by omega)
  obtain ⟨hst, hsZ⟩ := mem_filter.1 hs
  -- so these are all side triples that meet `B`
  have h2 : (univ.filter fun t' => x ∈ τ t' ∧ s ∈ τ t') =
      univ.filter fun t => 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ B := by
    refine eq_of_subset_of_card_le (fun t' ht' => ?_)
      (h.trans (H.cod' x s (fun e => hxZ (e ▸ hsZ)) t hx hst))
    obtain ⟨-, h5, h6⟩ := mem_filter.1 ht'
    refine mem_filter.2 ⟨mem_univ _, ht.trans (card_le_card fun y hy => ?_), x, h5, hxB⟩
    obtain ⟨a1, a2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1 y a2 a1 t' h5 (card_pos.2 ⟨s, mem_filter.2 ⟨h6, hsZ⟩⟩), a2⟩
  refine (card_le_card (t := (τ t).filter fun y => y ∈ Z) fun y hy => ?_).trans (H.le2 t)
  obtain ⟨hyZ, t', h3, h4, h5⟩ := mem_filter.1 hy
  have h6 : t' ∈ univ.filter fun t => 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ B :=
    mem_filter.2 ⟨mem_univ _, h3, h5⟩
  rw [← h2] at h6
  obtain ⟨-, h7, -⟩ := mem_filter.1 h6
  -- the same argument with `t'`
  have h8 : (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t) =
      univ.filter fun t => x ∈ τ t ∧ 1 ≤ nZ τ Z t := by
    refine eq_of_subset_of_card_le (fun t ht => ?_)
      ((H.out x hxZ).trans (H.cod' x y (fun e => hxZ (e ▸ hyZ)) t' h7 h4))
    obtain ⟨-, h5, h6⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h5, card_pos.2 ⟨y, mem_filter.2 ⟨h6, hyZ⟩⟩⟩
  have h9 : t ∈ univ.filter fun t => x ∈ τ t ∧ 1 ≤ nZ τ Z t :=
    mem_filter.2 ⟨mem_univ _, hx, by omega⟩
  rw [← h8] at h9
  exact mem_filter.2 ⟨(mem_filter.1 h9).2.2, hyZ⟩

/-- Incidences with the triples at a few points of `Z`. -/
lemma n1_le (B K : Finset V) (hB : ∀ z ∈ Z, z ∉ B) (c : ℕ)
    (hc : ∀ s ∈ K, (univ.filter fun t => s ∈ τ t ∧ nZ τ Z t = 1).card ≤ c)
    (h : ∀ t, nZ τ Z t = 1 → (∃ x ∈ τ t, x ∈ B) → ∃ s ∈ K, s ∈ τ t) :
    n1 τ Z B ≤ 2 * (K.card * c) := by
  have h1 : n1 τ Z B ≤ 2 * (K.biUnion fun s =>
      univ.filter fun t => s ∈ τ t ∧ nZ τ Z t = 1).card := by
    rw [n1, card_eq_sum_ones, mul_sum, ← sum_filter]
    refine le_trans ?_ (sum_le_sum_of_subset (s := univ.filter fun t =>
      nZ τ Z t = 1 ∧ ∃ x ∈ τ t, x ∈ B) fun t ht => ?_)
    · rw [sum_filter, sum_filter]
      refine sum_le_sum fun t _ => ?_
      have h3 := split H B hB t
      by_cases h4 : nZ τ Z t = 1
      swap
      · simp [h4]
      by_cases h5 : ∃ x ∈ τ t, x ∈ B
      · rw [ite_eq_left h4, ite_eq_left ⟨h4, h5⟩]; omega
      · rw [ite_eq_left h4, card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => h5 ⟨x, hx, h⟩)]
        exact Nat.zero_le _
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      obtain ⟨s, hs, hst⟩ := h t h1 h2
      exact mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨mem_univ _, hst, h1⟩⟩
  refine h1.trans (Nat.mul_le_mul_left 2 (card_biUnion_le.trans ?_))
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hc

set_option maxHeartbeats 1600000 in
/-- **The two large-set cases.** Sets as in `kinds` that satisfy the inequality `hs` do not
exist. `k` and `φ` are the bounds for large cuts. For `9 l ≤ 8 m` this needs nothing else; if not,
the conditions `L1` and `L2` on walks around the face are used. -/
theorem no_bad {ι : Type*} (R₀ R₁ : Finset ι) (A : ι → Finset V) (hR : Disjoint R₀ R₁)
    (hA : ∀ i ∈ R₀ ∪ R₁, ∀ z ∈ Z, z ∉ A i)
    (hdis : ∀ i ∈ R₀ ∪ R₁, ∀ j ∈ R₀ ∪ R₁, i ≠ j → Disjoint (A i) (A j))
    (h0 : ∀ i ∈ R₀, 2 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < m * w)
    (h1 : ∀ i ∈ R₁, 2 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) + w < 2 * (m * w) ∧
      FF τ Z (A i) < 2 * ((A i).card * w) + w)
    (hs : 2 * (m * w) + ∑ i ∈ R₀, (FF τ Z (A i) + zz τ Z (A i)) ≤
      l * w + R₀.card * (m * w) + R₁.card * w)
    {k φ : ℕ} (hk : k + 5 ≤ 2 * m) (hφ : 8 * m * m + 6 * m ≤ 9 * φ) (hφ' : 6 * m ≤ φ + 6)
    (cut : ∀ B : Finset V, k ≤ B.card → k ≤ Bᶜ.card → φ * w ≤ 2 * cr τ B)
    (alt : 9 * l ≤ 8 * m ∨
      (∀ B : Finset V, (∀ z ∈ Z, z ∉ B) → B.Nonempty → (∃ x, x ∉ B ∧ x ∉ Z) → 0 < FF τ Z B) ∧
      ∀ B : Finset V, (∀ z ∈ Z, z ∉ B) → ∀ s ∈ Z,
        (∃ t, s ∈ τ t ∧ nZ τ Z t = 1 ∧ ∃ x ∈ τ t, x ∈ B) →
        (¬ ∃ t, 2 ≤ nZ τ Z t ∧ s ∈ τ t ∧ ∃ x ∈ τ t, x ∈ B) → 2 * w ≤ FF τ Z B) : False := by
  have hw := H.wpos
  have hm := H.hm
  have hl := H.hl
  -- sizes
  have b0 : ∀ B : Finset V, (∀ z ∈ Z, z ∉ B) → 2 ≤ B.card → FF τ Z B < m * w →
      2 * m ≤ B.card + 2 := by
    intro B hB h2 h3
    have h4 := small H B hB
    by_contra hn
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (show B.card + 2 < 2 * m by omega)
    have : (2 * m * B.card) * w < (B.card * B.card + B.card + 2 * m) * w := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right this
    rw [hc, hb] at this
    nlinarith
  have b1 : ∀ B : Finset V, (∀ z ∈ Z, z ∉ B) → 2 ≤ B.card → FF τ Z B < 2 * (B.card * w) + w →
      2 * m ≤ B.card + 5 := by
    intro B hB h2 h3
    have h4 := small H B hB
    by_contra hn
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (show B.card + 5 < 2 * m by omega)
    have : (2 * m * B.card) * w < (B.card * B.card + B.card + 4 * B.card + 2) * w := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right this
    rw [hc, hb] at this
    nlinarith
  have hbig : ∀ i ∈ R₀ ∪ R₁, k ≤ (A i).card := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · have := b0 _ (hA i hi) (h0 i h).1 (by have := (h0 i h).2; omega); omega
    · have := b1 _ (hA i hi) (h1 i h).1 (h1 i h).2.2; omega
  have hcut : ∀ i ∈ R₀ ∪ R₁, ∀ j ∈ R₀ ∪ R₁, i ≠ j →
      φ * w ≤ 2 * FF τ Z (A i) + 2 * zz τ Z (A i) + n1 τ Z (A i) := by
    intro i hi j hj hij
    refine (cut (A i) (hbig i hi) ((hbig j hj).trans (card_le_card fun x hx => ?_))).trans
      (cut4 H _ (hA i hi))
    exact mem_compl.2 (disjoint_left.1 (hdis j hj i hi hij.symm) hx)
  have hn1 := sum_n1 H _ A hA hdis
  have hlw : l * w ≤ m * w := Nat.mul_le_mul_right _ hl
  have hmw : 4 * w ≤ m * w := Nat.mul_le_mul_right _ hm
  -- the case of at least two sets
  have hsum : 2 ≤ R₀.card + R₁.card →
      (R₀.card + R₁.card) * φ + 4 * m + (if R₁.card = 0 then 0 else 1) + 2 * l ≤
        2 * (l * m) + 2 * (R₀.card * m) + 4 * (R₁.card * m) := by
    intro h2
    have e1 : (R₀.card + R₁.card) * (φ * w) ≤
        ∑ i ∈ R₀ ∪ R₁, (2 * FF τ Z (A i) + 2 * zz τ Z (A i) + n1 τ Z (A i)) := by
      rw [← card_union_of_disjoint hR, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun i hi => ?_
      obtain ⟨j, hj, hij⟩ := exists_mem_ne (s := R₀ ∪ R₁)
        (by rw [card_union_of_disjoint hR]; omega) i
      exact hcut i hi j hj hij.symm
    rw [sum_add_distrib] at e1
    have e2 : ∑ i ∈ R₀ ∪ R₁, (2 * FF τ Z (A i) + 2 * zz τ Z (A i)) =
        2 * ∑ i ∈ R₀, (FF τ Z (A i) + zz τ Z (A i)) +
          2 * ∑ i ∈ R₁, (FF τ Z (A i) + zz τ Z (A i)) := by
      rw [sum_union hR, mul_sum, mul_sum]
      simp only [mul_add]
    have e3 : ∑ i ∈ R₁, (FF τ Z (A i) + zz τ Z (A i)) + R₁.card * w +
        (if R₁.card = 0 then 0 else 1) ≤ R₁.card * (2 * (m * w)) := by
      have : ∑ i ∈ R₁, (FF τ Z (A i) + zz τ Z (A i) + (w + 1)) ≤ R₁.card * (2 * (m * w)) := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun i hi => by have := (h1 i hi).2.1; omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_add] at this
      split_ifs <;> omega
    have e4 : ((R₀.card + R₁.card) * φ + 4 * m + 2 * l) * w + (if R₁.card = 0 then 0 else 1) ≤
        (2 * (l * m) + 2 * (R₀.card * m) + 4 * (R₁.card * m)) * w := by
      rw [e2] at e1
      have : ∀ a : ℕ, a * (m * w) = a * m * w := fun a => (mul_assoc _ _ _).symm
      simp only [add_mul, mul_assoc] at *
      split_ifs at * <;> nlinarith
    split_ifs at * with hr
    · exact Nat.le_of_mul_le_mul_right e4 hw
    · have : ((R₀.card + R₁.card) * φ + 4 * m + 2 * l) * w <
          (2 * (l * m) + 2 * (R₀.card * m) + 4 * (R₁.card * m)) * w := by omega
      have := Nat.lt_of_mul_lt_mul_right this
      omega
  have hcov : ∀ B : Finset V, (∀ x, x ∉ Z → x ∈ B) → l * w ≤ 3 * zz τ Z B := by
    intro B h
    have := zz_cover H B B B fun x hx => Or.inl (h x hx)
    omega
  have hlw0 : 0 < l * w := Nat.mul_pos (by
    rw [← H.cardZ]; exact card_pos.2 ⟨s, H.mem⟩) hw
  have hms : ∀ a b : ℕ, a * w ≤ b * w → a ≤ b := fun a b h => Nat.le_of_mul_le_mul_right h hw
  have cases2 : 2 ≤ R₀.card + R₁.card →
      R₀.card = 1 ∧ R₁.card = 1 ∧ 8 * m < 9 * l ∨ R₀.card = 2 ∧ R₁.card = 0 ∧ 8 * m < 9 * l := by
    intro h2
    have h3 := hsum h2
    clear hsum hcut hbig hn1 b0 b1
    have h4 : R₀.card = 0 → 2 * m ≤ l + R₁.card := fun h => by
      rw [h, zero_mul, add_zero] at hs
      exact hms _ _ (by rw [add_mul, mul_assoc]; omega)
    generalize R₀.card = a at *
    generalize R₁.card = b at *
    have h5 : l * m ≤ m * m := Nat.mul_le_mul_right _ hl
    have h6 : 2 * (l * m) + 2 * m ≤ 2 * (m * m) + 2 * l := by nlinarith
    have h7 : 9 * l ≤ 8 * m → 9 * (l * m) + 8 * m ≤ 8 * (m * m) + 9 * l := fun h => by nlinarith
    have h8 : 8 * m * m = 8 * (m * m) := mul_assoc _ _ _
    have h9 : 4 * m ≤ m * m := Nat.mul_le_mul_right _ hm
    obtain ⟨ψ, hψ⟩ := Nat.exists_eq_add_of_le (show 4 * m ≤ φ by omega)
    have h10 : a * (2 * m + ψ) + b * ψ + 4 * m + (if b = 0 then 0 else 1) + 2 * l ≤
        2 * (l * m) := by rw [hψ] at h3; nlinarith
    rcases (by omega : a = 0 ∨ a = 1 ∧ b = 1 ∨ a = 1 ∧ 2 ≤ b ∨ a = 2 ∧ b = 0 ∨
      a = 2 ∧ 1 ≤ b ∨ 3 ≤ a) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · exfalso
      have h11 := h4 h
      have h12 : b ≠ 0 := by omega
      rw [ite_eq_right h12, h] at h10
      have : m * ψ ≤ b * ψ := Nat.mul_le_mul_right _ (by omega)
      have : m * (2 * m) ≤ m * (ψ + 6) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · left
      subst h h'
      refine ⟨rfl, rfl, ?_⟩
      by_contra hn
      have := h7 (by omega)
      simp only [one_ne_zero, ite_false] at h10
      omega
    · exfalso
      rw [ite_eq_right (show b ≠ 0 by omega), h] at h10
      have : 2 * ψ ≤ b * ψ := Nat.mul_le_mul_right _ h'
      omega
    · right
      subst h h'
      refine ⟨rfl, rfl, ?_⟩
      by_contra hn
      have := h7 (by omega)
      simp only [ite_true] at h10
      omega
    · exfalso
      rw [ite_eq_right (show b ≠ 0 by omega), h] at h10
      have : 1 * ψ ≤ b * ψ := Nat.mul_le_mul_right _ h'
      omega
    · exfalso
      have : 3 * (2 * m + ψ) ≤ a * (2 * m + ψ) := Nat.mul_le_mul_right _ h
      have : 0 ≤ b * ψ := Nat.zero_le _
      omega
  rcases (by omega : R₀.card = 0 ∧ R₁.card ≤ 1 ∨ R₀.card = 1 ∧ R₁.card = 0 ∨
    2 ≤ R₀.card + R₁.card) with ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · -- at most one set of the second kind
    have : R₁.card * w ≤ 1 * w := Nat.mul_le_mul_right _ h'
    rw [h, zero_mul] at hs
    omega
  · -- one set of the first kind
    obtain ⟨i, rfl⟩ := card_eq_one.1 h
    rw [h, h', sum_singleton] at hs
    have hi : i ∈ {i} ∪ R₁ := mem_union_left _ (mem_singleton_self i)
    have hlm : m ≤ l := hms _ _ (by omega)
    rcases alt with h2 | ⟨L1, -⟩
    · omega
    by_cases h3 : ∃ x, x ∉ A i ∧ x ∉ Z
    · have := L1 (A i) (hA i hi) (card_pos.1 (by
        have := (h0 i (mem_singleton_self i)).1; omega)) h3
      omega
    · push Not at h3
      have := hcov (A i) fun x hx => by by_contra h; exact hx (h3 x h)
      omega
  rcases cases2 h with ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
  · -- one of each kind
    obtain ⟨-, L2⟩ := alt.resolve_left (by omega)
    obtain ⟨i, rfl⟩ := card_eq_one.1 h2
    obtain ⟨j, rfl⟩ := card_eq_one.1 h3
    have hi : i ∈ ({i} ∪ {j} : Finset ι) := by simp
    have hj : j ∈ ({i} ∪ {j} : Finset ι) := by simp
    have hij : i ≠ j := by simpa using hR
    rw [h2, h3, sum_singleton] at hs
    have h5 : FF τ Z (A i) + zz τ Z (A i) ≤ w := by omega
    have h6 := few_side H (A i) (hA i hi) (by omega)
    have h7 := n1_le H (A i) (hA i hi) ((m - 1) * w) (fun s hs => ?_) (fun t ht hB => ?_)
      (K := Z.filter fun s => ∃ t, 2 ≤ nZ τ Z t ∧ s ∈ τ t ∧ ∃ x ∈ τ t, x ∈ A i)
    · have h8 := hcut i hi j hj hij
      have h9 := h7.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right ((m - 1) * w) h6))
      have : φ ≤ 2 + 2 * (2 * (m - 1)) := hms _ _ (by
        rw [add_mul, mul_assoc 2 (2 * (m - 1)), mul_assoc 2 (m - 1)]; omega)
      omega
    · -- a side triple at `s`
      obtain ⟨hsZ, t, h8, h9, -⟩ := mem_filter.1 hs
      obtain ⟨s', hs', hne⟩ := exists_mem_ne (show 1 < _ from h8) s
      obtain ⟨hst, hsZ'⟩ := mem_filter.1 hs'
      have h10 := H.cod' s s' hne.symm t h9 hst
      have h11 : (univ.filter fun t => s ∈ τ t ∧ nZ τ Z t = 1).card +
          (univ.filter fun t => s ∈ τ t ∧ s' ∈ τ t).card ≤ m * w := by
        rw [← H.deg' s, ← card_union_of_disjoint]
        · refine card_le_card fun t ht => ?_
          simp only [mem_union, mem_filter, mem_univ, true_and] at ht ⊢
          tauto
        · refine disjoint_left.2 fun t ht ht' => ?_
          obtain ⟨-, -, a1⟩ := mem_filter.1 ht
          obtain ⟨-, a2, a3⟩ := mem_filter.1 ht'
          have : 1 < nZ τ Z t := one_lt_card.2 ⟨s, mem_filter.2 ⟨a2, hsZ⟩, s',
            mem_filter.2 ⟨a3, hsZ'⟩, hne.symm⟩
          omega
      rw [Nat.sub_mul, one_mul]
      omega
    · obtain ⟨s, hs⟩ := card_pos.1 (show 0 < nZ τ Z t by omega)
      obtain ⟨hst, hsZ⟩ := mem_filter.1 hs
      refine ⟨s, mem_filter.2 ⟨hsZ, ?_⟩, hst⟩
      by_contra hn
      have := L2 (A i) (hA i hi) s hsZ ⟨t, hst, ht, hB⟩ hn
      omega
  · -- two sets of the first kind
    obtain ⟨L1, -⟩ := alt.resolve_left (by omega)
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 h2
    have hi : i ∈ ({i, j} ∪ R₁ : Finset ι) := by simp
    have hj : j ∈ ({i, j} ∪ R₁ : Finset ι) := by simp
    rw [h2, h3, sum_pair hij] at hs
    have hAi := hA i hi
    have hAj := hA j hj
    have hAij := hdis i hi j hj hij
    set C : Finset V := univ.filter fun x => x ∉ Z ∧ x ∉ A i ∧ x ∉ A j with hC
    have hCm : ∀ x, x ∈ C ↔ x ∉ Z ∧ x ∉ A i ∧ x ∉ A j := fun x => by simp [hC]
    have hCZ : ∀ z ∈ Z, z ∉ C := fun z hz h => ((hCm z).1 h).1 hz
    have hCi : Disjoint C (A i) := disjoint_left.2 fun x hx => ((hCm x).1 hx).2.1
    have hCj : Disjoint C (A j) := disjoint_left.2 fun x hx => ((hCm x).1 hx).2.2
    have hc : ∀ x, x ∉ Z → x ∈ C ∨ x ∈ A i ∨ x ∈ A j := fun x hx => by
      rw [hCm]; tauto
    have f1 := FF_rest (τ := τ) C (A i) (A j) hc hCi hCj hCZ
    have f2 := zz_cover H C (A i) (A j) hc
    have f3 := zz_card H C hCZ
    have f4 := small H C hCZ
    rcases (by omega : C.card = 0 ∨ C.card = 1 ∨ 2 ≤ C.card ∧ C.card + 3 ≤ 2 * m ∨
      2 * m ≤ C.card + 2) with h5 | h5 | ⟨h5, h6⟩ | h5
    · rw [h5] at f3
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (A j).card by
        have := (h0 j (by simp)).1; omega)
      have := L1 (A i) hAi (card_pos.1 (by have := (h0 i (by simp)).1; omega))
        ⟨x, fun h => disjoint_left.1 hAij h hx, fun h => hAj x h hx⟩
      omega
    · rw [h5] at f3 f4
      have : 2 * m * w * 1 = 2 * (m * w) := by ring
      omega
    · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h5
      obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le h6
      have h7 : 2 * m * C.card ≤ C.card * C.card + C.card + 2 * m := by
        refine hms _ _ ?_
        have e1 : 2 * m * C.card * w = 2 * m * w * C.card := mul_right_comm _ _ _
        have e2 : (C.card * C.card + C.card + 2 * m) * w =
          C.card * C.card * w + C.card * w + 2 * (m * w) := by rw [add_mul, add_mul, mul_assoc 2]
        rw [e1, e2]
        omega
      rw [hc', hb] at h7
      nlinarith
    · have f5 := (cut C (by omega) ((hbig i hi).trans (card_le_card fun x hx =>
        mem_compl.2 (disjoint_right.1 hCi hx)))).trans (cut4 H C hCZ)
      have f6 := hcut i hi j hj hij
      have f7 := hcut j hj i hi hij.symm
      let A' : Fin 3 → Finset V := ![A i, A j, C]
      have g1 : ∀ i ∈ (univ : Finset (Fin 3)), ∀ z ∈ Z, z ∉ A' i := by
        intro a _
        fin_cases a
        exacts [hAi, hAj, hCZ]
      have g2 : ∀ i ∈ (univ : Finset (Fin 3)), ∀ j ∈ (univ : Finset (Fin 3)), i ≠ j →
          Disjoint (A' i) (A' j) := by
        intro a _ b _ hab
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hab
          | exact hAij
          | exact hAij.symm
          | exact hCi
          | exact hCi.symm
          | exact hCj
          | exact hCj.symm
      have g3 := sum_n1 H univ A' g1 g2
      have g4 := sum_zz H univ A' g1 g2
      rw [Fin.sum_univ_three] at g3 g4
      change n1 τ Z (A i) + n1 τ Z (A j) + n1 τ Z C + _ ≤ _ at g3
      change zz τ Z (A i) + zz τ Z (A j) + zz τ Z C ≤ _ at g4
      have h6 : 3 * φ + 4 * l ≤ 2 * (l * m) + 6 * l := hms _ _ (by
        simp only [add_mul, mul_assoc]
        omega)
      have h7 : l * m ≤ m * m := Nat.mul_le_mul_right _ hl
      have h8 : 8 * m * m = 8 * (m * m) := mul_assoc _ _ _
      have h9 : 4 * m ≤ m * m := Nat.mul_le_mul_right _ hm
      omega

end Sets

section Normal
variable (H : Sys τ s m l w Z) (N : Normal τ e o) (same : ∀ z ∈ Z, N.π z = N.π s)

/-- the points of the parts of a block that have one point and are not the special part -/
noncomputable def sg (N : Normal τ e o) (s : V) (Q : Finset N.P) : Finset V :=
  univ.filter fun x => N.π x ∈ Q ∧ N.π x ≠ N.π s ∧ sz N (N.π x) = 1

/-- three-part triples of `Q` whose point in the special part is outside `Z` -/
noncomputable def tQ (N : Normal τ e o) (s : V) (Z : Finset V) (Q : Finset N.P) : ℕ :=
  (univ.filter fun t => In3 N Q t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z).card

lemma sg_disj {Q Q' : Finset N.P} (hQ : Q ∈ N.𝓑) (hQ' : Q' ∈ N.𝓑) (hne : Q ≠ Q')
    (h1 : N.π s ∈ Q) (h2 : N.π s ∈ Q') : Disjoint (sg N s Q) (sg N s Q') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨-, a1, a2, -⟩ := mem_filter.1 hx
  obtain ⟨-, a3, -, -⟩ := mem_filter.1 hx'
  have h3 := N.inter Q hQ Q' hQ' hne
  have h4 : 1 < (Q ∩ Q').card := one_lt_card.2
    ⟨_, mem_inter.2 ⟨a1, a3⟩, _, mem_inter.2 ⟨h1, h2⟩, a2⟩
  omega

include H same

lemma sg_Z (Q : Finset N.P) : ∀ z ∈ Z, z ∉ sg N s Q := fun z hz h =>
  (mem_filter.1 h).2.2.1 (same z hz)

/-- Triples at the singles of a block `Q`, against what they pay. `O` holds the other parts. -/
lemma FF_le {Q S O : Finset N.P} (hSO : S ∪ insert (N.π s) O = Q) (hS : ∀ Y ∈ S, sz N Y = 1)
    (hsS : N.π s ∉ S) (hO : ∀ Y ∈ O, sz N Y ≠ 1) :
    FF τ Z (sg N s Q) + zz τ Z (sg N s Q) ≤ cC N Q S + tQ N s Z Q +
      (univ.filter fun t => In3 N Q t ∧ (∃ x ∈ τ t, x ∈ sg N s Q) ∧ ∃ Y ∈ O, Y ∈ im N t).card := by
  have hsg : ∀ x, x ∈ sg N s Q → N.π x ∈ S := by
    intro x hx
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 hx
    rw [← hSO, mem_union, mem_insert] at a1
    rcases a1 with h | h | h
    exacts [h, absurd h a2, absurd a3 (hO _ h)]
  rw [FF, zz, cC, tQ, card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases hB : ∃ x ∈ τ t, x ∈ sg N s Q
  swap
  · simp [hB]
  have h0 : (if nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ sg N s Q) ∧ ∃ x ∈ τ t, x ∉ sg N s Q ∧ x ∉ Z then 1
      else 0) + (if 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ sg N s Q then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  by_cases h3 : In3 N Q t
  · rw [ite_eq_left h3]
    by_cases h4 : 2 ≤ nZ τ Z t
    · -- a side triple has two points in one part
      exfalso
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < nZ τ Z t from h4)
      rw [mem_filter] at hx hy
      have h5 : 1 < ct N (N.π s) t := one_lt_card.2 ⟨x, mem_filter.2 ⟨hx.1, same x hx.2⟩, y,
        mem_filter.2 ⟨hy.1, same y hy.2⟩, hxy⟩
      have := ct_one H.card3 N (Y := N.π s) ((ct_pos N).1 (by omega)) h3.1
      omega
    by_cases h5 : ∃ x ∈ τ t, x ∉ sg N s Q ∧ x ∉ Z
    swap
    · simp [h4, h5]
    obtain ⟨x, hx, hx1, hx2⟩ := h5
    have h6 := h3.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
    rw [← hSO, mem_union, mem_insert] at h6
    rcases h6 with h | h | h
    · refine absurd (mem_filter.2 ⟨mem_univ _, ?_, ?_, hS _ h⟩) hx1
      · rw [← hSO]; exact mem_union_left _ h
      · exact fun e => hsS (e ▸ h)
    · have : In3 N Q t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z := ⟨h3, x, hx, h, hx2⟩
      rw [ite_eq_left this]; omega
    · have : In3 N Q t ∧ (∃ x ∈ τ t, x ∈ sg N s Q) ∧ ∃ Y ∈ O, Y ∈ im N t :=
        ⟨h3, hB, _, h, (mem_im N).2 ⟨x, hx, rfl⟩⟩
      rw [ite_eq_left this]; omega
  · rw [ite_eq_right h3]
    obtain ⟨x, hx, hxB⟩ := hB
    have h4 : 1 ≤ ∑ Y ∈ S, ct N Y t :=
      ((ct_pos N).2 ((mem_im N).2 ⟨x, hx, rfl⟩)).trans_le
        (single_le_sum (f := fun Y => ct N Y t) (fun _ _ => Nat.zero_le _) (hsg x hxB))
    omega

/-- What a block with the special part adds. -/
noncomputable def val (N : Normal τ e o) (s : V) (Z : Finset V) (M : ℕ) (Q : Finset N.P)
    (x : N.P → ℚ) : ℚ :=
  (M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y + tQ N s Z Q

/-- **The two kinds of bad blocks.** -/
lemma kinds {Q : Finset N.P} (hQ : Q ∈ big N) (hs : N.π s ∈ Q) (x : N.P → ℚ)
    (hx : ∀ Y ∈ Q, Y ≠ N.π s → ShFact N (m * w) Q Y (x Y)) (hbad : val N s Z (m * w) Q x < 0) :
    ((FF τ Z (sg N s Q) + zz τ Z (sg N s Q) : ℚ) - m * w ≤ val N s Z (m * w) Q x ∧
      3 ≤ (sg N s Q).card) ∨
    (-(w : ℚ) ≤ val N s Z (m * w) Q x ∧ 2 ≤ (sg N s Q).card ∧
      FF τ Z (sg N s Q) + zz τ Z (sg N s Q) + w < 2 * (m * w) ∧
      FF τ Z (sg N s Q) < 2 * ((sg N s Q).card * w) + w) := by
  obtain ⟨hQ', hQ3⟩ := mem_filter.1 hQ
  obtain ⟨S, O, hSO', hdis, hS, hO⟩ := split_parts H.toSysC N (Q.erase (N.π s))
  have hSO : S ∪ insert (N.π s) O = Q := by
    rw [union_insert, hSO', insert_erase hs]
  have hSE : S ⊆ Q.erase (N.π s) := hSO' ▸ subset_union_left
  have hOE : O ⊆ Q.erase (N.π s) := hSO' ▸ subset_union_right
  have hSB : S ⊆ Q := hSE.trans (erase_subset _ _)
  have hOB : O ⊆ Q := hOE.trans (erase_subset _ _)
  have hneS : ∀ Y ∈ S, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hSE hY)
  have hneO : ∀ Y ∈ O, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hOE hY)
  have hsO : N.π s ∉ O := fun h => hneO _ h rfl
  have hsS : N.π s ∉ S := fun h => hneS _ h rfl
  have hcr := credit H.toSysC N hSB (fun Y hY => ⟨hneS Y hY, hS Y hY⟩) x hx
  have hcard : S.card + O.card + 1 = Q.card := by
    rw [← card_union_of_disjoint hdis, hSO', card_erase_add_one hs]
  have hsum : ∑ Y ∈ Q.erase (N.π s), x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
    rw [← hSO', sum_union hdis]
  have hO1 : ∀ Y ∈ O, sz N Y ≠ 1 := fun Y hY => by have := hO Y hY; omega
  have hkey := FF_le H N same hSO hS hsS hO1
  have hsgc : (sg N s Q).card = S.card := by
    have : sg N s Q = univ.filter fun x => N.π x ∈ S := by
      ext y
      simp only [sg, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a1, a2, a3⟩
        rw [← hSO, mem_union, mem_insert] at a1
        rcases a1 with h | h | h
        exacts [h, absurd h a2, absurd a3 (hO1 _ h)]
      · exact fun h => ⟨hSB h, hneS _ h, hS _ h⟩
    rw [this, card_fib, sum_congr rfl hS, card_eq_sum_ones]
  have hw : (0 : ℚ) < w := by exact_mod_cast H.wpos
  have hm4 : (4 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hmw : 4 * (w : ℚ) ≤ m * w := by nlinarith
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hC0 := p0 (cC N Q S)
  have hT0 := p0 (tQ N s Z Q)
  -- a pair hosts at most one triple
  have hq : ∀ Y ∈ O, sz N Y = 2 → cQ N Y ≤ w := fun Y hY h => by
    have := (q_two H.toSysC N (hneO Y hY) h).1
    have h1 : 2 * m * cQ N Y ≤ 2 * m * w := by rw [mul_assoc 2 m w]; exact this
    exact Nat.le_of_mul_le_mul_left h1 (by have := H.hm; omega)
  have hge1 : ∀ Y ∈ O, -(w : ℚ) ≤ x Y := fun Y hY => by
    have hf := hx Y (hOB hY) (hneO Y hY)
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h
    · have h1 := (hf.two h).1
      have h2 : (cQ N Y : ℚ) ≤ w := by exact_mod_cast hq Y hY h
      linarith
    · have := (hf.three h).1; linarith
    · have h1 := hf.four h
      have h2 := p0 (cT N Q Y)
      linarith
  have hge : -(w : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hge1
  have hval : val N s Z (m * w) Q x = (m * w : ℚ) * wt Q.card + (cC N Q S - m * w * S.card) +
      ∑ Y ∈ O, x Y + tQ N s Z Q := by
    rw [val, hsum, hcr]; push_cast; ring
  have hwt : wt Q.card + 1 = Q.card ∧ Q.card % 2 = 1 ∨ wt Q.card + 2 = Q.card ∧ Q.card % 2 = 0 := by
    unfold wt; omega
  rcases hwt with ⟨h, -⟩ | ⟨h, hev⟩
  · exfalso
    have h' : (wt Q.card : ℚ) = S.card + O.card := by exact_mod_cast (by omega)
    rw [hval, h'] at hbad
    have := p0 O.card
    nlinarith
  have h' : (wt Q.card : ℚ) = S.card + O.card - 1 := by
    have : (wt Q.card : ℚ) + 1 = S.card + O.card := by exact_mod_cast (by omega)
    linarith
  rw [h'] at hval
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ 2 ≤ O.card) with hj | hj | hj
  · left
    rw [card_eq_zero] at hj
    subst hj
    have h0 : (univ.filter fun t => In3 N Q t ∧ (∃ x ∈ τ t, x ∈ sg N s Q) ∧
        ∃ Y ∈ (∅ : Finset N.P), Y ∈ im N t).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun t _ h => by simp at h)
    rw [h0, add_zero] at hkey
    simp only [card_empty, Nat.cast_zero, add_zero, sum_empty] at *
    have hkey' : (FF τ Z (sg N s Q) + zz τ Z (sg N s Q) : ℚ) ≤ cC N Q S + tQ N s Z Q := by
      exact_mod_cast hkey
    refine ⟨by rw [hval]; linarith, by omega⟩
  · right
    obtain ⟨Y, rfl⟩ := card_eq_one.1 hj
    have hYO : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    have hYs := hneO Y hYO
    have hf := hx Y (hOB hYO) hYs
    have hx1 := hge1 Y hYO
    simp only [sum_singleton, card_singleton, Nat.cast_one] at *
    have hval' : val N s Z (m * w) Q x = cC N Q S + x Y + tQ N s Z Q := by rw [hval]; ring
    have hk2 : sz N Y = 2 := by
      have := hO Y hYO
      by_contra hne
      have h3 : 0 ≤ x Y := by
        rcases (by omega : sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h
        · exact (hf.three h).1
        · exact (div_nonneg (p0 _) (by norm_num)).trans (hf.four h)
      rw [hval'] at hbad
      linarith
    have hxq := (hf.two hk2).1
    have hCT : cC N Q S + tQ N s Z Q < cQ N Y := by
      have : (cC N Q S + tQ N s Z Q : ℚ) < cQ N Y := by rw [hval'] at hbad; linarith
      exact_mod_cast this
    have hqw := hq Y hYO hk2
    have hwN := H.wpos
    -- the pair hosts a triple, so it hosts `w` of them
    have hqw' : w ≤ cQ N Y := by
      have h1 : 0 < cQ N Y := by omega
      obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero h1.ne'
      have ht2 : ct N Y t = 2 := by by_contra h; exact ht (ite_eq_right h)
      obtain ⟨p, q, hpq, hpq'⟩ := card_eq_two.1 ht2
      have hp := mem_filter.1 (hpq' ▸ mem_insert_self p {q} : p ∈ (τ t).filter fun x => N.π x = Y)
      have hq' := mem_filter.1 (hpq' ▸ mem_insert_of_mem (mem_singleton_self q) :
        q ∈ (τ t).filter fun x => N.π x = Y)
      refine (H.cod' p q hpq t hp.1 hq'.1).trans ?_
      rw [cQ, ← card_filter]
      refine card_le_card fun t' ht' => mem_filter.2 ⟨mem_univ _, ?_⟩
      obtain ⟨-, a1, a2⟩ := mem_filter.1 ht'
      have h2 : 1 < ct N Y t' := one_lt_card.2
        ⟨p, mem_filter.2 ⟨a1, hp.2⟩, q, mem_filter.2 ⟨a2, hq'.2⟩, hpq⟩
      have h3 := ct_le_sz H.toSysC N Y t'
      omega
    set X := (univ.filter fun t => In3 N Q t ∧ (∃ x ∈ τ t, x ∈ sg N s Q) ∧
      ∃ Y' ∈ ({Y} : Finset N.P), Y' ∈ im N t).card with hX
    have hX1 : X + 2 * cQ N Y ≤ 2 * (m * w) := by
      have h1 := split_deg H.card3 N Y
      rw [deg_part H.toSysC N hYs, hk2] at h1
      have h2 : X ≤ cT N Q Y := by
        rw [hX, cT, card_filter]
        refine sum_le_sum fun t _ => ?_
        by_cases h3 : In3 N Q t ∧ (∃ x ∈ τ t, x ∈ sg N s Q) ∧
            ∃ Y' ∈ ({Y} : Finset N.P), Y' ∈ im N t
        · rw [ite_eq_left h3, ite_eq_left h3.1]
          obtain ⟨-, -, Y', hY', h4⟩ := h3
          rw [mem_singleton] at hY'; subst hY'
          exact (ct_pos N).2 h4
        · rw [ite_eq_right h3]; exact Nat.zero_le _
      have h3 := single_le_sum (f := fun B => cT N B Y) (fun _ _ => Nat.zero_le _) hQ
      omega
    have hX2 : X ≤ 2 * ((sg N s Q).card * w) := by
      have h1 : X ≤ ∑ p ∈ sg N s Q, ∑ q ∈ univ.filter (fun q => N.π q = Y),
          (univ.filter fun t => p ∈ τ t ∧ q ∈ τ t).card := by
        rw [hX]
        refine (card_le_card (t := (sg N s Q).biUnion fun p =>
          (univ.filter (fun q => N.π q = Y)).biUnion fun q =>
            univ.filter fun t => p ∈ τ t ∧ q ∈ τ t) fun t ht => ?_).trans
          (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
        obtain ⟨-, -, ⟨p, hp, hpB⟩, Y', hY', h4⟩ := mem_filter.1 ht
        rw [mem_singleton] at hY'; subst hY'
        obtain ⟨q, hq1, hq2⟩ := (mem_im N).1 h4
        exact mem_biUnion.2 ⟨p, hpB, mem_biUnion.2 ⟨q, by simp [hq2], by simp [hp, hq1]⟩⟩
      refine h1.trans ?_
      have h2 : ∀ p ∈ sg N s Q, ∑ q ∈ univ.filter (fun q => N.π q = Y),
          (univ.filter fun t => p ∈ τ t ∧ q ∈ τ t).card ≤ 2 * w := by
        intro p hp
        rw [← hk2, sz, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun q hq' => H.cod p q ?_
        rintro rfl
        have h3 := (mem_filter.1 hp).2.2.2
        rw [(mem_filter.1 hq').2, hk2] at h3
        omega
      refine (sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
      rw [smul_eq_mul]; ring
    refine ⟨?_, by rw [hsgc]; omega, by omega, by omega⟩
    rw [hval']; linarith
  · exfalso
    have : (2 : ℚ) ≤ O.card := by exact_mod_cast hj
    rw [hval] at hbad
    nlinarith

/-- The side triples with a point outside the special part. -/
noncomputable def pp (N : Normal τ e o) (s : V) (Z : Finset V) : ℕ :=
  (univ.filter fun t => 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, N.π x ≠ N.π s).card

omit H in
/-- The special part hosts few triples. This holds for any set `Z`. -/
lemma host' {M : ℕ} (h3' : ∀ t, (τ t).card = 3) (hdeg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M)
    (hl : Z.card = l) :
    cQ N (N.π s) + ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), tQ N s Z Q + M * l ≤
      M * sz N (N.π s) + pp N s Z := by
  have hsub : Z ⊆ univ.filter fun x => N.π x = N.π s := fun z hz => by simp [same z hz]
  have h1 : ∑ x ∈ (univ.filter fun x => N.π x = N.π s) \ Z, (univ.filter fun t => x ∈ τ t).card +
      M * l = M * sz N (N.π s) := by
    rw [sum_congr rfl fun x _ => hdeg x, sum_const, smul_eq_mul, mul_comm _ M, ← mul_add,
      card_sdiff_of_subset hsub, hl, sz]
    have := card_le_card hsub
    rw [hl] at this
    rw [Nat.sub_add_cancel this]
  suffices cQ N (N.π s) + ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), tQ N s Z Q ≤
      ∑ x ∈ (univ.filter fun x => N.π x = N.π s) \ Z, (univ.filter fun t => x ∈ τ t).card +
        pp N s Z by omega
  have h2 : ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), tQ N s Z Q ≤
      (univ.filter fun t => (im N t).card = 3 ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z).card := by
    simp only [tQ]
    rw [← card_biUnion]
    · refine card_le_card fun t ht => ?_
      obtain ⟨Q, -, ht⟩ := mem_biUnion.1 ht
      obtain ⟨-, h, h'⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, h.1, h'⟩
    · intro Q hQ Q' hQ' hne
      refine disjoint_left.2 fun t ht ht' => ?_
      obtain ⟨-, h, -⟩ := mem_filter.1 ht
      obtain ⟨-, h', -⟩ := mem_filter.1 ht'
      have h3 := N.inter Q (mem_filter.1 (mem_filter.1 hQ).1).1 Q'
        (mem_filter.1 (mem_filter.1 hQ').1).1 hne
      have h4 := card_le_card (subset_inter h.2 h'.2)
      have := h.1
      omega
  refine (Nat.add_le_add_left h2 _).trans ?_
  simp only [cQ, pp, card_filter]
  rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have e1 : ∑ x ∈ (univ.filter fun x => N.π x = N.π s) \ Z, (if x ∈ τ t then 1 else 0) =
      ((τ t).filter fun x => N.π x = N.π s ∧ x ∉ Z).card := by
    rw [← card_filter]; congr 1; ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto
  rw [e1]
  have e2 : ((τ t).filter fun x => N.π x = N.π s ∧ x ∉ Z).card + nZ τ Z t = ct N (N.π s) t := by
    rw [nZ, ct, ← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_filter, mem_union]
      have := same x
      tauto
    · rw [disjoint_left]; intro x; simp only [mem_filter]; tauto
  by_cases h3 : (im N t).card = 3 ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z
  · rw [ite_eq_left h3]
    obtain ⟨h4, x, hx, hx1, hx2⟩ := h3
    have h5 : 0 < ((τ t).filter fun x => N.π x = N.π s ∧ x ∉ Z).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, hx1, hx2⟩⟩
    have h6 := ct_one h3' N ((mem_im N).2 ⟨x, hx, hx1⟩) h4
    rw [ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right h3]
    by_cases h4 : ct N (N.π s) t = 2
    swap
    · rw [ite_eq_right h4]; omega
    rw [ite_eq_left h4]
    by_cases h5 : 2 ≤ nZ τ Z t
    · rw [ite_eq_left (show 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, N.π x ≠ N.π s from ⟨h5, by
        by_contra hn
        push Not at hn
        rw [ct, filter_true_of_mem hn, h3'] at h4
        omega⟩)]
      omega
    · omega

lemma host : cQ N (N.π s) + ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), tQ N s Z Q + m * w * l ≤
    m * w * sz N (N.π s) + pp N s Z :=
  host' N same H.card3 H.deg' H.cardZ

/-- **The account.** -/
lemma account (hcount : Fintype.card V + 4 + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card N.P + l) :
    ∃ x : N.P → Finset N.P → ℚ, (∀ Q ∈ big N, ∀ Y ∈ Q, Y ≠ N.π s → ShFact N (m * w) Q Y (x Y Q)) ∧
      (2 * (m * w) : ℚ) + ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q),
        val N s Z (m * w) Q (fun Y => x Y Q) ≤ pp N s Z := by
  set M := m * w with hM
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hsh : ∀ Y : N.P, ∃ x : Finset N.P → ℚ, Y ≠ N.π s →
      ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ fY N M Y ∧
      ∀ B ∈ big N, Y ∈ B → ShFact N M B Y (x B) := by
    intro Y
    by_cases hY : Y = N.π s
    · exact ⟨fun _ => 0, fun h => absurd hY h⟩
    · obtain ⟨x, hx⟩ := exists_share H.toSysC N hY; exact ⟨x, fun _ => hx⟩
  choose x hx using hsh
  refine ⟨x, fun Q hQ Y hY hne => (hx Y hne).2 Q hQ hY, ?_⟩
  have h1 : ∑ Y : N.P, fY N M Y ≤ M * Fintype.card V - 2 * M * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, fY N M Y = M * ∑ Y : N.P, (sz N Y : ℚ) - 2 * M * Fintype.card N.P +
        (∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ)) := by
      simp only [fY, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 4 + ∑ B ∈ big N, (wt B.card : ℚ) ≤
      2 * Fintype.card N.P + l := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (Nat.add_le_add_left this _).trans hcount
  have h4 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B ≤
      ∑ Y ∈ univ.erase (N.π s), fY N M Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B =
        ∑ Y ∈ univ.erase (N.π s), ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_erase, mem_filter, mem_univ, and_true]
      tauto
    rw [e1]
    exact sum_le_sum fun Y hY => (hx Y (ne_of_mem_erase hY)).1
  have h5 : ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q),
      ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) ≤
      ∑ Q ∈ big N, ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Q hQ hs => ?_
    have hs' : N.π s ∉ Q := fun h => hs (mem_filter.2 ⟨hQ, h⟩)
    rw [erase_eq_of_notMem hs']
    exact pay₁ H.toSysC N same hQ hs' (fun Y => x Y Q) fun Y hY hne => (hx Y hne).2 Q hQ hY
  have h6 : ∑ Q ∈ big N, ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) =
      M * ∑ Q ∈ big N, (wt Q.card : ℚ) + ∑ Q ∈ big N, ∑ Y ∈ Q.erase (N.π s), x Y Q := by
    rw [sum_add_distrib, mul_sum]
  have h7 : ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), val N s Z M Q (fun Y => x Y Q) =
      ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q),
        ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) +
      ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), (tQ N s Z Q : ℚ) := by
    rw [← sum_add_distrib]; rfl
  have h8 : (cQ N (N.π s) : ℚ) + ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), (tQ N s Z Q : ℚ) +
      M * l ≤ M * sz N (N.π s) + pp N s Z := by exact_mod_cast host H N same
  have h10 := add_sum_erase univ (fun Y => fY N M Y) (mem_univ (N.π s))
  have hfs : fY N M (N.π s) = M * ((sz N (N.π s) : ℚ) - 2) + cL N (N.π s) - cQ N (N.π s) := rfl
  have b2 := p0 (cL N (N.π s))
  have h11 : (M : ℚ) * ∑ B ∈ big N, (wt B.card : ℚ) ≤
      2 * M * Fintype.card N.P + M * l - M * Fintype.card V - 4 * M := by
    have := mul_le_mul_of_nonneg_left h2 (p0 M)
    linarith
  rw [h7]
  have hMc : (M : ℚ) = m * w := by rw [hM]; push_cast; ring
  rw [← hMc]
  linarith

/-- **The counting theorem** of `FACE.md`: there is no normal form. -/
theorem no_normal
    (hcount : Fintype.card V + 4 + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card N.P + l)
    {k φ : ℕ} (hk : k + 5 ≤ 2 * m) (hφ : 8 * m * m + 6 * m ≤ 9 * φ) (hφ' : 6 * m ≤ φ + 6)
    (cut : ∀ B : Finset V, k ≤ B.card → k ≤ Bᶜ.card → φ * w ≤ 2 * cr τ B)
    (alt : 9 * l ≤ 8 * m ∨
      (∀ B : Finset V, (∀ z ∈ Z, z ∉ B) → B.Nonempty → (∃ x, x ∉ B ∧ x ∉ Z) → 0 < FF τ Z B) ∧
      ∀ B : Finset V, (∀ z ∈ Z, z ∉ B) → ∀ s ∈ Z,
        (∃ t, s ∈ τ t ∧ nZ τ Z t = 1 ∧ ∃ x ∈ τ t, x ∈ B) →
        (¬ ∃ t, 2 ≤ nZ τ Z t ∧ s ∈ τ t ∧ ∃ x ∈ τ t, x ∈ B) → 2 * w ≤ FF τ Z B) : False := by
  obtain ⟨x, hx, hacc⟩ := account H N same hcount
  have hpp : pp N s Z ≤ l * w := by
    rw [← H.side]
    exact card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.1⟩
  let G := (big N).filter fun Q => N.π s ∈ Q
  let v : Finset N.P → ℚ := fun Q => val N s Z (m * w) Q fun Y => x Y Q
  let F1 : Finset N.P → Prop := fun Q =>
    ((FF τ Z (sg N s Q) + zz τ Z (sg N s Q) : ℚ) - m * w ≤ v Q ∧ 3 ≤ (sg N s Q).card)
  let R₀ := G.filter fun Q => v Q < 0 ∧ F1 Q
  let R₁ := G.filter fun Q => v Q < 0 ∧ ¬ F1 Q
  have hG : ∀ Q, Q ∈ R₀ ∨ Q ∈ R₁ → Q ∈ big N ∧ N.π s ∈ Q ∧ v Q < 0 := by
    intro Q hQ
    rcases hQ with h | h
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 h; exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h1).2, h2⟩
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 h; exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h1).2, h2⟩
  have hR : Disjoint R₀ R₁ := disjoint_left.2 fun Q h h' =>
    (mem_filter.1 h').2.2 (mem_filter.1 h).2.2
  have hk0 : ∀ Q ∈ R₀, F1 Q ∧ v Q < 0 := fun Q h => ⟨(mem_filter.1 h).2.2, (mem_filter.1 h).2.1⟩
  have hk1 : ∀ Q ∈ R₁, -(w : ℚ) ≤ v Q ∧ 2 ≤ (sg N s Q).card ∧
      FF τ Z (sg N s Q) + zz τ Z (sg N s Q) + w < 2 * (m * w) ∧
      FF τ Z (sg N s Q) < 2 * ((sg N s Q).card * w) + w := by
    intro Q h
    obtain ⟨h1, h2, h3⟩ := hG Q (Or.inr h)
    exact (kinds H N same h1 h2 (fun Y => x Y Q) (hx Q h1) h3).resolve_left (mem_filter.1 h).2.2
  refine no_bad H R₀ R₁ (sg N s) hR (fun Q _ => sg_Z H N same Q) (fun Q hQ Q' hQ' hne => ?_) (fun Q hQ => ?_) (fun Q hQ => (hk1 Q hQ).2) ?_ hk hφ hφ' cut alt
  · have h1 := hG Q ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hQ)
    have h2 := hG Q' ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hQ')
    exact sg_disj N (mem_filter.1 h1.1).1 (mem_filter.1 h2.1).1 hne h1.2.1 h2.2.1
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hk0 Q hQ
    refine ⟨by omega, ?_⟩
    have : (FF τ Z (sg N s Q) + zz τ Z (sg N s Q) : ℚ) < m * w := by linarith
    exact_mod_cast this
  · have h1 : ∑ Q ∈ R₀ ∪ R₁, v Q ≤ ∑ Q ∈ G, v Q := by
      refine sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
        fun Q hQ hn => ?_
      by_contra h
      push Not at h
      refine hn (mem_union.2 ?_)
      by_cases h' : F1 Q
      · exact Or.inl (mem_filter.2 ⟨hQ, h, h'⟩)
      · exact Or.inr (mem_filter.2 ⟨hQ, h, h'⟩)
    rw [sum_union hR] at h1
    have h2 : ∑ Q ∈ R₀, ((FF τ Z (sg N s Q) + zz τ Z (sg N s Q) : ℚ) - m * w) ≤ ∑ Q ∈ R₀, v Q :=
      sum_le_sum fun Q hQ => (hk0 Q hQ).1.1
    have h3 : ∑ Q ∈ R₁, (-(w : ℚ)) ≤ ∑ Q ∈ R₁, v Q := sum_le_sum fun Q hQ => (hk1 Q hQ).1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h2
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : (pp N s Z : ℚ) ≤ l * w := by exact_mod_cast hpp
    have h5 : (2 * (m * w) : ℚ) + ∑ Q ∈ G, v Q ≤ pp N s Z := hacc
    have : (2 * (m * w) : ℚ) + ∑ Q ∈ R₀, (FF τ Z (sg N s Q) + zz τ Z (sg N s Q) : ℚ) ≤
        l * w + R₀.card * (m * w) + R₁.card * w := by linarith
    exact_mod_cast this

end Normal

end Face
