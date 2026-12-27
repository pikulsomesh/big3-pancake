import Sparse.Pay

/-! Bad blocks (`SPARSE.md`, section 6, Lemmas 5 and 6). -/

namespace Sparse

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v : ℕ}

section
variable (N : Normal τ) (Z : Finset V)

/-- A pure part: one bag that is not special, in one block. -/
def Pur (Y : N.P) : Prop := sz N Y = 1 ∧ (¬ ∃ z ∈ Z, N.π z = Y) ∧ rr N Y = 1

/-- The bags in pure parts of a block. -/
noncomputable def AA (B : Finset N.P) : Finset V := univ.filter fun x => N.π x ∈ B ∧ Pur N Z (N.π x)

end

section
variable (H : SysS τ w Z m v) (N : Normal τ)

lemma one_inj {x y : V} (h : sz N (N.π x) = 1) (hxy : N.π y = N.π x) : y = x := by
  obtain ⟨z, hz⟩ := card_eq_one.1 h
  have h1 : x ∈ univ.filter fun y => N.π y = N.π x := by simp
  have h2 : y ∈ univ.filter fun y => N.π y = N.π x := by simp [hxy]
  rw [hz, mem_singleton] at h1 h2
  rw [h1, h2]

lemma AA_Z {B : Finset N.P} {x : V} (h : x ∈ AA N Z B) : x ∉ Z := fun h' =>
  (mem_filter.1 h).2.2.2.1 ⟨x, h', rfl⟩

lemma rr_pos {B : Finset N.P} (hB : B ∈ big N) {Y : N.P} (hY : Y ∈ B) : 0 < rr N Y :=
  card_pos.2 ⟨B, mem_filter.2 ⟨hB, hY⟩⟩

/-- A triple with three parts, one of them pure and in `B`, belongs to `B`. -/
lemma in3 (h3 : ∀ t, (τ t).card = 3) {B : Finset N.P} (hB : B ∈ big N) {t : T} {x : V} (hx : x ∈ τ t) (hA : x ∈ AA N Z B)
    (h : (im N t).card = 3) : In3 N B t := by
  obtain ⟨C, hC, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
  have hC' : C ∈ big N := mem_filter.2 ⟨hC, h.symm.le.trans (card_le_card hs)⟩
  obtain ⟨-, h1, -, -, h2⟩ := mem_filter.1 hA
  have h4 : C = B := card_le_one.1 h2.le C (mem_filter.2 ⟨hC', hs (mem_image_of_mem _ hx)⟩) B (mem_filter.2 ⟨hB, h1⟩)
  exact ⟨h, by rw [← h4]; exact hs⟩

lemma fib_card (S : Finset N.P) : (univ.filter fun x => N.π x ∈ S).card = ∑ Y ∈ S, sz N Y := by
  rw [card_eq_sum_card_fiberwise (f := N.π) (t := S) fun x hx => by simpa using hx]
  refine sum_congr rfl fun Y hY => ?_
  rw [sz]; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩

lemma AA_card (B : Finset N.P) : (AA N Z B).card = (B.filter fun Y => Pur N Z Y).card := by
  have := fib_card N (B.filter fun Y => Pur N Z Y)
  rw [sum_congr rfl fun Y hY => (mem_filter.1 hY).2.1, ← card_eq_sum_ones] at this
  rw [← this, AA]; congr 1; ext x; simp

include H

lemma m1 : ((m - 1 : ℕ) : ℚ) = m - 1 ∧ (21 : ℚ) ≤ m := by
  refine ⟨by rw [Nat.cast_sub (by have := H.hm; omega)]; simp, by exact_mod_cast H.hm⟩

lemma q_two {Y : N.P} (hz : ¬ ∃ z ∈ Z, N.π z = Y) (h : sz N Y = 2) : (cQ N Y : ℚ) ≤ 6 := by
  have := q4 H N hz
  rw [h] at this
  exact_mod_cast (by omega : cQ N Y ≤ 6)

/-- Payments of large parts. -/
lemma pay_large {B : Finset N.P} {Y : N.P} (h : (∃ z ∈ Z, N.π z = Y) ∨ 3 ≤ sz N Y) :
    6 * ((m : ℚ) - 1) + (tw N Z B Y : ℚ) / 8 ≤ pay N Z m B Y := by
  have h0 : (0 : ℚ) ≤ tw N Z B Y := Nat.cast_nonneg _
  rw [pay]
  split_ifs with h1 h2 h2 h2 h2
  · linarith
  · rcases h with h | h
    · exact absurd h h1
    · omega
  · rcases h with h | h
    · exact absurd h h1
    · omega
  · rcases h with h | h
    · exact absurd h h1
    · omega
  · linarith
  · linarith

/-- Payments of small parts that are not pure. -/
lemma pay_small {B : Finset N.P} (hB : B ∈ big N) {Y : N.P} (hY : Y ∈ B) (hp : ¬ Pur N Z Y)
    (h : ¬ ((∃ z ∈ Z, N.π z = Y) ∨ 3 ≤ sz N Y)) :
    3 * ((m : ℚ) - 1) * sz N Y - 6 ≤ pay N Z m B Y ∧ 3 * ((m : ℚ) - 1) ≤ pay N Z m B Y := by
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have h1 : ¬ ∃ z ∈ Z, N.π z = Y := by push Not; exact h1
  have hm := (m1 H).2
  have hr := rr_pos N hB hY
  have hs := sz_pos N Y
  rw [pay, ite_eq_right h1]
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2) with h3 | h3
  · have h4 : rr N Y ≠ 1 := fun h4 => hp ⟨h3, h1, h4⟩
    have h5 : (2 : ℚ) ≤ rr N Y := by exact_mod_cast (by omega : 2 ≤ rr N Y)
    have h6 : (1 / 2 : ℚ) ≤ (rr N Y - 1) / rr N Y := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [ite_eq_left h3, ite_eq_right h4, h3]
    have : 6 * ((m : ℚ) - 1) * (1 / 2) ≤ 6 * ((m : ℚ) - 1) * ((rr N Y - 1) / rr N Y) :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    push_cast
    constructor <;> linarith
  · have := q_two H N h1 h3
    rw [ite_eq_right (by omega), ite_eq_left h3, h3]
    push_cast
    constructor <;> linarith

lemma pay_half {B : Finset N.P} (hB : B ∈ big N) {Y : N.P} (hY : Y ∈ B) (hp : ¬ Pur N Z Y) :
    3 * ((m : ℚ) - 1) ≤ pay N Z m B Y := by
  have hm := (m1 H).2
  by_cases h : (∃ z ∈ Z, N.π z = Y) ∨ 3 ≤ sz N Y
  · have := pay_large H N (B := B) h
    have : (0 : ℚ) ≤ tw N Z B Y := Nat.cast_nonneg _
    linarith
  · exact (pay_small H N hB hY hp h).2

omit H in
lemma pay_pur {B : Finset N.P} {Y : N.P} (hp : Pur N Z Y) : pay N Z m B Y = cL N Y := by
  rw [pay, ite_eq_right hp.2.1, ite_eq_left hp.1, ite_eq_left hp.2.2]

lemma pay_nonneg {B : Finset N.P} (hB : B ∈ big N) {Y : N.P} (hY : Y ∈ B) : 0 ≤ pay N Z m B Y := by
  have hm := (m1 H).2
  by_cases hp : Pur N Z Y
  · rw [pay_pur N hp]; exact Nat.cast_nonneg _
  · have := pay_half H N hB hY hp; linarith

/-! ### Lemma 5 -/

lemma phi_le {B : Finset N.P} (hB : B ∈ big N) : phi τ Z (AA N Z B) ≤
    ∑ Y ∈ B, if Pur N Z Y then 2 * cL N Y else 2 * tw N Z B Y := by
  have e : ∑ Y ∈ B, (if Pur N Z Y then 2 * cL N Y else 2 * tw N Z B Y) = ∑ t, ∑ Y ∈ B,
      if Pur N Z Y then (if ct N Y t = 1 ∧ (im N t).card = 2 then 2 else 0)
        else if In3 N B t ∧ ∃ x ∈ τ t, N.π x = Y ∧ x ∉ Z then 2 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    split_ifs
    · rw [cL, mul_sum]; refine sum_congr rfl fun t _ => ?_; split_ifs <;> rfl
    · rw [tw, card_filter, mul_sum]; refine sum_congr rfl fun t _ => ?_; split_ifs <;> rfl
  rw [e, phi]
  refine sum_le_sum fun t _ => ?_
  set A := (τ t).filter fun x => x ∈ AA N Z B with hA
  set R := (τ t).filter fun x => x ∉ AA N Z B ∧ x ∉ Z with hR
  rcases A.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, card_empty, zero_mul]; exact Nat.zero_le _
  rcases R.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
  · rw [h0, card_empty, mul_zero]; exact Nat.zero_le _
  have hAR : A.card + R.card ≤ 3 := by
    rw [← H.card3 t, ← card_union_of_disjoint (disjoint_left.2 fun z h h' => (mem_filter.1 h').2.1 (mem_filter.1 h).2)]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have a1 := card_pos.2 ⟨x, hx⟩
  have r1 := card_pos.2 ⟨y, hy⟩
  have h2 : A.card * R.card ≤ 2 := by
    rcases (by omega : A.card = 1 ∧ R.card = 1 ∨ A.card = 1 ∧ R.card = 2 ∨ A.card = 2 ∧ R.card = 1)
      with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> omega
  refine h2.trans ?_
  obtain ⟨hx, hxA⟩ := mem_filter.1 hx
  obtain ⟨hy, hyA, hyZ⟩ := mem_filter.1 hy
  obtain ⟨-, hxB, hxP⟩ := mem_filter.1 hxA
  have hne : N.π x ≠ N.π y := fun h => hyA (one_inj N hxP.1 h.symm ▸ hxA)
  have hxi : N.π x ∈ im N t := mem_image_of_mem _ hx
  have hyi : N.π y ∈ im N t := mem_image_of_mem _ hy
  have hc : 1 < (im N t).card := one_lt_card.2 ⟨_, hxi, _, hyi, hne⟩
  have hc3 : (im N t).card ≤ 3 := card_image_le.trans (H.card3 t).le
  rcases (by omega : (im N t).card = 2 ∨ (im N t).card = 3) with h | h
  · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hxB)
    have h4 : ct N (N.π x) t = 1 := by
      have h5 := ct_le_sz' N (N.π x) t
      have h6 := (ct_pos N).2 hxi
      have := hxP.1
      omega
    rw [ite_eq_left hxP, ite_eq_left ⟨h4, h⟩]
  · have h4 := in3 N H.card3 hB hx hxA h
    have hyB := h4.2 hyi
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hyB)
    rw [ite_eq_right fun hp => hyA (mem_filter.2 ⟨mem_univ _, hyB, hp⟩), ite_eq_left ⟨h4, y, hy, rfl, hyZ⟩]

lemma tw_le {B : Finset N.P} (hB : B ∈ big N) (Y : N.P) : tw N Z B Y ≤ ∑ B ∈ big N, tw N Z B Y :=
  single_le_sum (f := fun B => tw N Z B Y) (fun _ _ => Nat.zero_le _) hB

/-- **Lemma 5.** -/
lemma five {B : Finset N.P} (hB : B ∈ big N) : ∃ n : ℕ,
    (phi τ Z (AA N Z B) : ℚ) ≤ 8 * ∑ Y ∈ B, pay N Z m B Y + 24 * n ∧
    (n : ℚ) * (6 * ((m : ℚ) - 1) - 6) ≤ ∑ Y ∈ B, pay N Z m B Y := by
  have hm := (m1 H).2
  refine ⟨(B.filter fun Y => (¬ ∃ z ∈ Z, N.π z = Y) ∧ sz N Y = 2).card, ?_, ?_⟩
  swap
  · rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun Y => pay N Z m B Y) _ fun Y hY => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Y hY _ => pay_nonneg H N hB hY)
    obtain ⟨hY, h1, h2⟩ := mem_filter.1 hY
    have := q_two H N h1 h2
    rw [pay, ite_eq_right h1, ite_eq_right (by omega), ite_eq_left h2]; linarith
  have h1 : (phi τ Z (AA N Z B) : ℚ) ≤
      ∑ Y ∈ B, (((if Pur N Z Y then 2 * cL N Y else 2 * tw N Z B Y) : ℕ) : ℚ) := by
    exact_mod_cast phi_le H N hB
  refine h1.trans ?_
  rw [mul_sum, card_filter, Nat.cast_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun Y hY => ?_
  have hnn : (0 : ℚ) ≤ ((if (¬ ∃ z ∈ Z, N.π z = Y) ∧ sz N Y = 2 then 1 else 0 : ℕ) : ℚ) := Nat.cast_nonneg _
  have h22 : (¬ ∃ z ∈ Z, N.π z = Y) ∧ sz N Y = 2 →
      ((if (¬ ∃ z ∈ Z, N.π z = Y) ∧ sz N Y = 2 then 1 else 0 : ℕ) : ℚ) = 1 := fun h => by
    rw [ite_eq_left h, Nat.cast_one]
  generalize ((if (¬ ∃ z ∈ Z, N.π z = Y) ∧ sz N Y = 2 then 1 else 0 : ℕ) : ℚ) = κ at hnn h22 ⊢
  have hL : (0 : ℚ) ≤ cL N Y := Nat.cast_nonneg _
  have hT0 : (0 : ℚ) ≤ tw N Z B Y := Nat.cast_nonneg _
  by_cases hp : Pur N Z Y
  · rw [ite_eq_left hp, pay_pur N hp]; push_cast; linarith
  rw [ite_eq_right hp]
  push_cast
  obtain ⟨s, d, h0, -, h2, -, -, h5⟩ := nums H N Y
  have hsz := sz_split N (Z := Z) Y
  have hT : (tw N Z B Y : ℚ) ≤ ((∑ B ∈ big N, tw N Z B Y : ℕ) : ℚ) := by exact_mod_cast tw_le H N hB Y
  have hQ : (0 : ℚ) ≤ cQ N Y := Nat.cast_nonneg _
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have ms : 20 * (s : ℚ) ≤ (m - 1) * s := by nlinarith
  by_cases hz : ∃ z ∈ Z, N.π z = Y
  · rw [pay, ite_eq_left hz]; linarith
  have hzc : (Fz N Z Y).card = 0 := by rw [Fz_empty N hz, card_empty]
  rw [h5 hz, Nat.cast_zero] at h2
  have hk : (sz N Y : ℚ) = s + d := by exact_mod_cast (by omega)
  have h2' : 2 * (cQ N Y : ℚ) + tw N Z B Y ≤ 12 * (m - 1) * sz N Y := by rw [hk]; nlinarith
  have hpos := sz_pos N Y
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ (3 ≤ sz N Y ∧ sz N Y ≤ 4) ∨ 5 ≤ sz N Y) with h | h | h | h
  · have := pay_half H N hB hY hp
    rw [h] at h2'; push_cast at h2'
    linarith
  · have := q_two H N hz h
    rw [h22 ⟨hz, h⟩, pay, ite_eq_right hz, ite_eq_right (by omega), ite_eq_left h]
    rw [h] at h2'; push_cast at h2' ⊢
    linarith
  · have h6 : (sz N Y : ℚ) ≤ 4 := by exact_mod_cast h.2
    have : 12 * ((m : ℚ) - 1) * sz N Y ≤ 12 * (m - 1) * 4 := mul_le_mul_of_nonneg_left h6 (by linarith)
    rw [pay, ite_eq_right hz, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h.2]
    linarith
  · rw [pay, ite_eq_right hz, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith

end

end Sparse
