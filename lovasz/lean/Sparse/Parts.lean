import HardCase.EvenCriterion

/-! The count of `SPARSE.md`, sections 5 and 6, for an abstract system of triples: what a part pays
(Lemma 4). All numbers are multiplied by `6 (m - 1)`; a hexagon is counted six times. -/

namespace Sparse

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

/-- The number of triples at `x`. -/
noncomputable def dg {V T : Type u} [Fintype T] (τ : T → Finset V) (x : V) : ℕ :=
  (univ.filter fun t => x ∈ τ t).card

/-- The pairs of points on one triple with one point in `B` and one in the rest of `V \ Z`. -/
noncomputable def phi {V T : Type u} [Fintype T] (τ : T → Finset V) (Z B : Finset V) : ℕ :=
  ∑ t, ((τ t).filter fun x => x ∈ B).card * ((τ t).filter fun x => x ∉ B ∧ x ∉ Z).card

/-- Triples at `x` with a vertex in `Z`. -/
noncomputable def cz {V T : Type u} [Fintype T] (τ : T → Finset V) (Z : Finset V) (x : V) : ℕ :=
  (univ.filter fun t => x ∈ τ t ∧ ∃ z ∈ τ t, z ∈ Z).card

/-- Triples at `x` with another vertex that stands for two points. -/
noncomputable def fw {V T : Type u} [Fintype T] (τ : T → Finset V) (w : V → ℕ) (Z : Finset V) (x : V) : ℕ :=
  (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ y ∉ Z ∧ w y = 2).card

/-- The bags (vertices) and free hexagons (triples). `Z` are the special bags, `w x` is the number of points
of a bag, `v` the number of all points. -/
structure SysS {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (Z : Finset V)
    (m v : ℕ) : Prop where
  card3 : ∀ t, (τ t).card = 3
  hm : 21 ≤ m
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg1 : ∀ x, x ∉ Z → w x = 1 → dg τ x ≤ 6 * m
  deg2 : ∀ x, x ∉ Z → w x = 2 → dg τ x ≤ 12 * (m - 1)
  deg_ge : ∀ x, x ∉ Z → 6 * (m - 1) ≤ dg τ x
  cod : ∀ x y, x ∉ Z → y ∉ Z → x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 6
  codZ1 : ∀ x, x ∉ Z → w x = 1 → cz τ Z x ≤ 24
  codZ2 : ∀ x, x ∉ Z → w x = 2 → cz τ Z x ≤ 36
  few : ∀ x, x ∉ Z → fw τ w Z x ≤ 54 * w x
  nb : ∀ x, x ∉ Z → 6 * (2 * m - 4) + cz τ Z x ≤ 2 * dg τ x
  Z1 : ∀ t, ∀ z ∈ τ t, ∀ z' ∈ τ t, z ∈ Z → z' ∈ Z → z = z'
  Zpos : ∀ z ∈ Z, ∃ t, z ∈ τ t
  ZU : ∃ u ∈ Z, ∀ B : Finset V, (∀ x ∈ B, x ∉ Z) → B.card ≤ 4 → ∃ t, u ∈ τ t ∧ ∀ x ∈ τ t, x ∉ B
  Z2 : Z.card ≤ 2
  key : ∀ B : Finset V, (∀ x ∈ B, x ∉ Z) → m - 4 ≤ ∑ x ∈ B, w x → 2 * ∑ x ∈ B, w x ≤ v →
    6 * (16 * m - 8) ≤ phi τ Z B
  tot : ∑ x ∈ univ.filter (fun x => x ∉ Z), w x ≤ v

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v : ℕ}

section Defs
variable (N : Normal τ) (w : V → ℕ) (Z : Finset V) (m : ℕ)

/-- the bags of a part that are not special -/
noncomputable def Fw (Y : N.P) : Finset V := univ.filter fun x => N.π x = Y ∧ x ∉ Z
/-- the special bags of a part -/
noncomputable def Fz (Y : N.P) : Finset V := univ.filter fun x => N.π x = Y ∧ x ∈ Z
/-- triples of the block `B` at a bag of `Y` that is not special -/
noncomputable def tw (B : Finset N.P) (Y : N.P) : ℕ :=
  (univ.filter fun t => In3 N B t ∧ ∃ x ∈ τ t, N.π x = Y ∧ x ∉ Z).card
/-- triples with exactly two bags in `Y`, one of them special -/
noncomputable def qz (Y : N.P) : ℕ :=
  (univ.filter fun t => ct N Y t = 2 ∧ ∃ z ∈ τ t, z ∈ Z ∧ N.π z = Y).card
/-- the number of blocks at a part -/
noncomputable def rr (Y : N.P) : ℕ := ((big N).filter fun B => Y ∈ B).card

/-- The payment of the part `Y` to a block, times `6 (m - 1)`. -/
noncomputable def pay (B : Finset N.P) (Y : N.P) : ℚ :=
  if ∃ z ∈ Z, N.π z = Y then 6 * (m - 1) + (tw N Z B Y : ℚ) / 4
  else if sz N Y = 1 then
    (if rr N Y = 1 then (cL N Y : ℚ) else 6 * (m - 1) * ((rr N Y - 1) / rr N Y))
  else if sz N Y = 2 then 6 * (m - 1) - (cQ N Y : ℚ)
  else if sz N Y ≤ 4 then 6 * (m - 1) + (tw N Z B Y : ℚ) / 8
  else 6 * (m - 1) + (tw N Z B Y : ℚ) / 4

end Defs

section
variable (H : SysS τ w Z m v) (N : Normal τ)

lemma sz_split (Y : N.P) : sz N Y = (Fw N Z Y).card + (Fz N Z Y).card := by
  rw [sz, Fw, Fz, ← card_filter_add_card_filter_not (s := univ.filter fun x => N.π x = Y) fun x => x ∉ Z,
    filter_filter, filter_filter]
  simp only [not_not]

lemma Fz_empty {Y : N.P} (h : ¬ ∃ z ∈ Z, N.π z = Y) : Fz N Z Y = ∅ := by
  refine filter_eq_empty_iff.2 fun x _ hx => h ⟨x, hx.2, hx.1⟩

/-- a triple with three parts lies in one block -/
lemma blocks_one (t : T) (P : Prop) [∀ B, Decidable (In3 N B t ∧ P)] [Decidable ((im N t).card = 3 ∧ P)] :
    ∑ B ∈ big N, (if In3 N B t ∧ P then 1 else 0) ≤ if (im N t).card = 3 ∧ P then 1 else 0 := by
  rw [← card_filter]
  by_cases hP : P
  swap
  · simp [hP]
  by_cases h3 : (im N t).card = 3
  swap
  · rw [filter_eq_empty_iff.2 fun B _ h => h3 h.1.1]; simp
  rw [ite_eq_left ⟨h3, hP⟩, card_le_one]
  intro B hB C hC
  obtain ⟨hB, hB', -⟩ := mem_filter.1 hB
  obtain ⟨hC, hC', -⟩ := mem_filter.1 hC
  by_contra hne
  have h1 := N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne
  have h2 := card_le_card (subset_inter hB'.2 hC'.2)
  omega

/-- double counting -/
lemma sum_dg (S : Finset V) (P : V → T → Prop) [∀ x, DecidablePred fun t => x ∈ τ t ∧ P x t]
    [∀ t, DecidablePred fun x => x ∈ τ t ∧ P x t] :
    ∑ x ∈ S, (univ.filter fun t => x ∈ τ t ∧ P x t).card =
      ∑ t, (S.filter fun x => x ∈ τ t ∧ P x t).card := by
  simp only [card_filter]; exact sum_comm

lemma sum_dg' (S : Finset V) : ∑ x ∈ S, dg τ x = ∑ t, (S.filter fun x => x ∈ τ t).card := by
  have := sum_dg (τ := τ) S fun _ _ => True
  simpa [dg] using this

include H

lemma ct_split (Y : N.P) (t : T) : ct N Y t ≤ ((Fw N Z Y).filter fun x => x ∈ τ t).card +
    (if ∃ z ∈ τ t, z ∈ Z ∧ N.π z = Y then 1 else 0) := by
  have h1 : (τ t).filter (fun x => N.π x = Y) ⊆ ((Fw N Z Y).filter fun x => x ∈ τ t) ∪
      (τ t).filter fun x => x ∈ Z ∧ N.π x = Y := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    by_cases hz : x ∈ Z
    · exact mem_union_right _ (mem_filter.2 ⟨h1, hz, h2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h2, hz⟩, h1⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  split_ifs with h
  · rw [card_le_one]
    intro x hx y hy
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hx
    obtain ⟨h1', h2', -⟩ := mem_filter.1 hy
    exact H.Z1 t x h1 y h1' h2 h2'
  · rw [filter_eq_empty_iff.2 fun x hx hh => h ⟨x, hx, hh⟩]; simp

/-- (Q1) -/
lemma q1 (Y : N.P) : 2 * cQ N Y + ∑ B ∈ big N, tw N Z B Y ≤ ∑ x ∈ Fw N Z Y, dg τ x + qz N Z Y := by
  rw [sum_dg', qz, cQ, mul_sum]
  simp only [tw, card_filter _ univ]
  rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  refine (Nat.add_le_add_left (blocks_one N t _) _).trans ?_
  have h2 := ct_split H N Y t
  by_cases h : ct N Y t = 2
  · have h3 := ct_two H.card3 N h
    rw [h] at h2
    simp only [h, h3, true_and, ite_true, Nat.reduceEqDiff, false_and, ite_false]
    omega
  · simp only [h, false_and, ite_false, mul_zero, zero_add, add_zero]
    split_ifs with h4
    · obtain ⟨-, x, hx, h5, h6⟩ := h4
      exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h5, h6⟩, hx⟩⟩
    · exact Nat.zero_le _

/-- (Q2) -/
lemma q2 (Y : N.P) : qz N Z Y ≤ ∑ x ∈ Fw N Z Y, cz τ Z x := by
  have := sum_dg (τ := τ) (Fw N Z Y) fun _ t => ∃ z ∈ τ t, z ∈ Z
  simp only [cz]
  rw [this, qz, card_filter]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h
  · obtain ⟨h1, z, hz, hz', h2⟩ := h
    have h3 := ct_split H N Y t
    rw [h1, ite_eq_left ⟨z, hz, hz', h2⟩] at h3
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < ((Fw N Z Y).filter fun x => x ∈ τ t).card)
    obtain ⟨h4, h5⟩ := mem_filter.1 hx
    exact card_pos.2 ⟨x, mem_filter.2 ⟨h4, h5, z, hz, hz'⟩⟩
  · exact Nat.zero_le _

/-- (Q3) -/
lemma q3 (Y : N.P) : 2 * cQ N Y ≤ 2 * qz N Z Y +
    (∑ x ∈ (Fw N Z Y).filter (fun x => w x = 1), dg τ x + ∑ x ∈ Fw N Z Y, fw τ w Z x) := by
  have := sum_dg (τ := τ) (Fw N Z Y) fun x t => ∃ y ∈ τ t, y ≠ x ∧ y ∉ Z ∧ w y = 2
  simp only [fw]
  rw [this, sum_dg', qz, cQ, card_filter _ univ, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : ct N Y t = 2
  swap
  · simp [h]
  by_cases hz : ∃ z ∈ τ t, z ∈ Z ∧ N.π z = Y
  · simp only [h, hz, and_self, ite_true]; omega
  simp only [h, hz, and_false, ite_true, ite_false, mul_zero, zero_add, mul_one]
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 (show ((τ t).filter fun x => N.π x = Y).card = 2 from h)
  have hx : x ∈ (τ t).filter fun x => N.π x = Y := by rw [he]; simp
  have hy : y ∈ (τ t).filter fun x => N.π x = Y := by rw [he]; simp
  obtain ⟨hx, hx'⟩ := mem_filter.1 hx
  obtain ⟨hy, hy'⟩ := mem_filter.1 hy
  have zx : x ∉ Z := fun h => hz ⟨x, hx, h, hx'⟩
  have zy : y ∉ Z := fun h => hz ⟨y, hy, h, hy'⟩
  have fx : x ∈ Fw N Z Y := mem_filter.2 ⟨mem_univ _, hx', zx⟩
  have fy : y ∈ Fw N Z Y := mem_filter.2 ⟨mem_univ _, hy', zy⟩
  set S1 := ((Fw N Z Y).filter fun x => w x = 1).filter fun x => x ∈ τ t with hS1
  set S2 := (Fw N Z Y).filter fun x => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ y ∉ Z ∧ w y = 2 with hS2
  have m1 : ∀ {x}, x ∈ Fw N Z Y → x ∈ τ t → w x = 1 → x ∈ S1 := fun h1 h2 h3 =>
    mem_filter.2 ⟨mem_filter.2 ⟨h1, h3⟩, h2⟩
  have m2 : ∀ {x y}, x ∈ Fw N Z Y → x ∈ τ t → y ∈ τ t → y ≠ x → y ∉ Z → w y = 2 → x ∈ S2 :=
    fun h1 h2 h3 h4 h5 h6 => mem_filter.2 ⟨h1, h2, _, h3, h4, h5, h6⟩
  have two : ∀ {S : Finset V}, x ∈ S → y ∈ S → 2 ≤ S.card := fun h1 h2 =>
    one_lt_card.2 ⟨x, h1, y, h2, hxy⟩
  rcases H.w12 x with h1 | h1 <;> rcases H.w12 y with h2 | h2
  · have := two (m1 fx hx h1) (m1 fy hy h2); omega
  · have a := card_pos.2 ⟨x, m1 fx hx h1⟩
    have b := card_pos.2 ⟨x, m2 fx hx hy hxy.symm zy h2⟩
    omega
  · have a := card_pos.2 ⟨y, m1 fy hy h2⟩
    have b := card_pos.2 ⟨y, m2 fy hy hx hxy zx h1⟩
    omega
  · have := two (m2 fx hx hy hxy.symm zy h2) (m2 fy hy hx hxy zx h1); omega

/-- (Q4) -/
lemma q4 {Y : N.P} (h : ¬ ∃ z ∈ Z, N.π z = Y) : 2 * cQ N Y ≤ sz N Y * ((sz N Y - 1) * 6) := by
  refine (two_q_le H.card3 N Y).trans ?_
  have hz : ∀ x ∈ univ.filter (fun x => N.π x = Y), x ∉ Z := fun x hx h' => h ⟨x, h', (mem_filter.1 hx).2⟩
  rw [sz, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← card_erase_of_mem hx, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun y hy =>
    H.cod x y (hz x hx) (hz y (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm

/-- the sizes -/
lemma sum_w (S : Finset V) (hS : ∀ x ∈ S, x ∉ Z) (f : V → ℕ) {α β : ℕ}
    (h1 : ∀ x, x ∉ Z → w x = 1 → f x ≤ α) (h2 : ∀ x, x ∉ Z → w x = 2 → f x ≤ β) :
    ∑ x ∈ S, f x ≤ α * (S.filter fun x => w x = 1).card + β * (S.filter fun x => ¬ w x = 1).card := by
  rw [← sum_filter_add_sum_filter_not S fun x => w x = 1, mul_comm α, mul_comm β, ← smul_eq_mul,
    ← smul_eq_mul]
  refine Nat.add_le_add (sum_le_card_nsmul _ _ _ fun x hx => ?_) (sum_le_card_nsmul _ _ _ fun x hx => ?_)
  · obtain ⟨h3, h4⟩ := mem_filter.1 hx; exact h1 x (hS x h3) h4
  · obtain ⟨h3, h4⟩ := mem_filter.1 hx; exact h2 x (hS x h3) ((H.w12 x).resolve_left h4)

/-- The numbers of a part: `s` bags with one point, `d` pairs. -/
lemma nums (Y : N.P) : ∃ s d : ℕ, (Fw N Z Y).card = s + d ∧
    ((∑ x ∈ Fw N Z Y, dg τ x : ℕ) : ℚ) ≤ 6 * m * s + 12 * (m - 1) * d ∧
    (2 * (cQ N Y : ℚ) + ((∑ B ∈ big N, tw N Z B Y : ℕ) : ℚ) ≤ 6 * m * s + 12 * (m - 1) * d + qz N Z Y) ∧
    (qz N Z Y : ℚ) ≤ 24 * s + 36 * d ∧
    2 * (cQ N Y : ℚ) ≤ 2 * qz N Z Y + (6 * m + 54) * s + 108 * d ∧
    ((¬ ∃ z ∈ Z, N.π z = Y) → qz N Z Y = 0) := by
  have hS : ∀ x ∈ Fw N Z Y, x ∉ Z := fun x hx => (mem_filter.1 hx).2.2
  have hm := H.hm
  have e : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have a1 := sum_w H (Fw N Z Y) hS (dg τ) H.deg1 H.deg2
  have a2 := sum_w H (Fw N Z Y) hS (cz τ Z) H.codZ1 H.codZ2
  have a3 := sum_w H (Fw N Z Y) hS (fw τ w Z) (α := 54) (β := 108) (fun x h h' => by
    have := H.few x h; rw [h'] at this; omega) (fun x h h' => by have := H.few x h; rw [h'] at this; omega)
  have a4 : ∑ x ∈ (Fw N Z Y).filter (fun x => w x = 1), dg τ x ≤
      6 * m * ((Fw N Z Y).filter fun x => w x = 1).card := by
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => H.deg1 x (hS x (mem_filter.1 hx).1) (mem_filter.1 hx).2
  have b1 := q1 H N Y
  have b2 := q2 H N Y
  have b3 := q3 H N Y
  refine ⟨_, _, (card_filter_add_card_filter_not (s := Fw N Z Y) fun x => w x = 1).symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e]; exact_mod_cast a1
  · rw [← e]; exact_mod_cast b1.trans (Nat.add_le_add_right a1 _)
  · exact_mod_cast b2.trans a2
  · have := b3.trans (Nat.add_le_add_left (Nat.add_le_add a4 a3) _)
    have h : (2 * (cQ N Y : ℚ)) ≤ 2 * qz N Z Y + (6 * m * ((Fw N Z Y).filter fun x => w x = 1).card +
      (54 * ((Fw N Z Y).filter fun x => w x = 1).card +
        108 * ((Fw N Z Y).filter fun x => ¬ w x = 1).card)) := by exact_mod_cast this
    linarith
  · intro h
    rw [qz, card_eq_zero, filter_eq_empty_iff]
    rintro t - ⟨-, z, -, h1, h2⟩
    exact h ⟨z, h1, h2⟩

end

end Sparse
