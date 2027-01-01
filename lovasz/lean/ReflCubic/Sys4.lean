import ReflCubic.Sys

/-! Regions for an odd number `m ≥ 15` of lines at a point: a region with at least three points is heavy, and a point of
the removed set `Y` is on a line inside `Y`, or on a line with two points of one region. -/

namespace ReflCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P} {m : ℕ}

/-- the neighbours of a point -/
noncomputable def nbs (tr : T → Finset P) (p : P) : Finset P := univ.filter fun q => q ≠ p ∧ ∃ t, p ∈ tr t ∧ q ∈ tr t

lemma mem_nbs {p q : P} : q ∈ nbs tr p ↔ q ≠ p ∧ ∃ t, p ∈ tr t ∧ q ∈ tr t := by simp [nbs]

/-- the lines inside `Y` -/
noncomputable def ins (tr : T → Finset P) (Y : Finset P) : Finset T := univ.filter fun t => tr t ⊆ Y

section
variable (H : Map tr m)
include H

/-- A point has `m` neighbours; more exactly, each neighbour is on two of its lines. -/
lemma Map.sum_nbs (p : P) (W : Finset P) (hp : p ∉ W) :
    ∑ t ∈ At tr p, (tr t ∩ W).card = 2 * (nbs tr p ∩ W).card := by
  have h1 : ∑ t ∈ At tr p, (tr t ∩ W).card = ∑ q ∈ W, ((At tr p).filter fun t => q ∈ tr t).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
  have h2 : ∀ q ∈ W, ((At tr p).filter fun t => q ∈ tr t).card = if q ∈ nbs tr p then 2 else 0 := by
    intro q hq
    have hqp : q ≠ p := fun h => hp (h ▸ hq)
    have e : ((At tr p).filter fun t => q ∈ tr t) = univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
      ext t; simp [mem_At]
    rw [e]
    split_ifs with h
    · obtain ⟨-, t, h1, h2⟩ := mem_nbs.1 h
      exact H.two p q t hqp.symm h1 h2
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro t - ⟨h1, h2⟩
      exact h (mem_nbs.2 ⟨hqp, t, h1, h2⟩)
  rw [h1, sum_congr rfl h2, ← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, inter_comm, mul_comm]

lemma Map.card_nbs (p : P) : (nbs tr p).card = m := by
  have h := H.sum_nbs p (univ.erase p) (by simp)
  have e : nbs tr p ∩ univ.erase p = nbs tr p := by
    refine inter_eq_left.2 fun q hq => mem_erase.2 ⟨(mem_nbs.1 hq).1, mem_univ _⟩
  have e1 : ∀ t ∈ At tr p, (tr t ∩ univ.erase p).card = 2 := by
    intro t ht
    have : tr t ∩ univ.erase p = (tr t).erase p := by ext q; simp [and_comm]
    rw [this, card_erase_of_mem (mem_At.1 ht), H.card3]
  rw [sum_congr rfl e1, sum_const, smul_eq_mul, H.deg, e] at h
  omega

/-- **The weight of a set**, from the pairs of its points. -/
lemma Map.weight_pairs (A : Finset P) :
    2 * m * A.card ≤ (crs tr A).card + (one tr A).card + 3 * (A.card * (A.card - 1)) := by
  have e1 : m * A.card = ∑ t, (tr t ∩ A).card := by
    have : ∀ t, (tr t ∩ A).card = ∑ y ∈ A, if y ∈ tr t then 1 else 0 := fun t => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, inter_comm]
    simp only [this]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y _ => ?_
    rw [← H.deg y, At, card_filter]
  have e2 : ∑ t, ((tr t ∩ A).offDiag).card ≤ 2 * (A.card * (A.card - 1)) := by
    have h1 : ∀ t, ((tr t ∩ A).offDiag).card = ∑ x ∈ A.offDiag, if x.1 ∈ tr t ∧ x.2 ∈ tr t then 1 else 0 := by
      intro t
      rw [← card_filter]
      congr 1; ext x; simp only [mem_offDiag, mem_inter, mem_filter]; tauto
    simp only [h1]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 2 fun x hx => ?_).trans (le_of_eq ?_)
    · rw [← card_filter]
      obtain ⟨-, -, hne⟩ := mem_offDiag.1 hx
      rcases (univ.filter fun t => x.1 ∈ tr t ∧ x.2 ∈ tr t).eq_empty_or_nonempty with h | ⟨t, ht⟩
      · rw [h]; simp
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
        exact (H.two _ _ t hne h1 h2).le
    · rw [offDiag_card, smul_eq_mul, Nat.mul_sub_one]; ring
  have e3 : ∀ t, 4 * (tr t ∩ A).card ≤ 2 * ((if t ∈ crs tr A then 1 else 0) + if t ∈ one tr A then 1 else 0) +
      3 * ((tr t ∩ A).offDiag).card := by
    intro t
    rw [offDiag_card]
    have h3 : (tr t ∩ A).card ≤ 3 := (card_le_card inter_subset_left).trans (H.card3 t).le
    have hc : 0 < (tr t ∩ A).card → (tr t ∩ A).card < 3 → t ∈ crs tr A := by
      intro h4 h5
      obtain ⟨x, hx⟩ := card_pos.1 h4
      refine mem_crs.2 ⟨⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩, ?_⟩
      by_contra h6
      push Not at h6
      rw [inter_eq_left.2 h6, H.card3] at h5
      omega
    have ho : (tr t ∩ A).card = 1 → t ∈ one tr A := mem_one.2
    generalize (tr t ∩ A).card = x at *
    interval_cases x
    · simp
    · rw [ite_eq_left (hc (by norm_num) (by norm_num)), ite_eq_left (ho rfl)]
    · rw [ite_eq_left (hc (by norm_num) (by norm_num))]; omega
    · omega
  have e4 := sum_le_sum fun t (_ : t ∈ univ) => e3 t
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← e1, sum_add_distrib, ← card_filter, ← card_filter] at e4
  have e5 : (univ.filter fun t => t ∈ crs tr A) = crs tr A := by ext; simp
  have e6 : (univ.filter fun t => t ∈ one tr A) = one tr A := by ext; simp
  rw [e5, e6] at e4
  have : 2 * m * A.card = 2 * (m * A.card) := by ring
  omega

/-- The sum over the regions. -/
theorem Map.tough_sum {ι : Type*} {Y : Finset P} (I : Finset ι) (A : ι → Finset P)
    (hA : ∀ i ∈ I, Reg tr Y (A i)) (hd : ∀ i ∈ I, Disjoint (A i) Y)
    (hdd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) :
    ∑ i ∈ I, ((crs tr (A i)).card + (one tr (A i)).card) + 3 * (ins tr Y).card ≤ m * Y.card := by
  have e1 : m * Y.card = ∑ t, (tr t ∩ Y).card := by
    have : ∀ t, (tr t ∩ Y).card = ∑ y ∈ Y, if y ∈ tr t then 1 else 0 := fun t => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, inter_comm]
    simp only [this]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y _ => ?_
    rw [← H.deg y, At, card_filter]
  rw [e1]
  have e3 : ∑ i ∈ I, ((crs tr (A i)).card + (one tr (A i)).card) = ∑ t, ∑ i ∈ I,
      ((if t ∈ crs tr (A i) then 1 else 0) + if t ∈ one tr (A i) then 1 else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib]
    congr 1 <;> rw [← card_filter] <;> congr 1 <;> ext t <;> simp
  rw [e3, ins, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases hm : ∃ i ∈ I, ∃ p ∈ tr t, p ∈ A i
  · obtain ⟨i, hi, p, hp, hpi⟩ := hm
    have h3 := hA i hi t ⟨p, hp, hpi⟩
    have h4 : ¬ tr t ⊆ Y := fun h => disjoint_left.1 (hd i hi) hpi (h hp)
    rw [ite_eq_right h4, sum_eq_single_of_mem i hi]
    · have h5 : (tr t ∩ A i).card + (tr t ∩ Y).card = 3 := by
        rw [← H.card3 t, ← card_union_of_disjoint, ← inter_union_distrib_left, inter_eq_left.2 h3]
        exact (hd i hi).mono inter_subset_right inter_subset_right
      have h6 : t ∈ crs tr (A i) → 0 < (tr t ∩ Y).card := by
        intro h
        obtain ⟨-, q, hq, hqA⟩ := mem_crs.1 h
        exact card_pos.2 ⟨q, mem_inter.2 ⟨hq, (mem_union.1 (h3 hq)).resolve_left hqA⟩⟩
      have h7 : t ∈ one tr (A i) → (tr t ∩ A i).card = 1 := mem_one.1
      split_ifs with h8 h9 h9
      · have := h6 h8; have := h7 h9; omega
      · have := h6 h8; omega
      · have := h7 h9; omega
      · omega
    · intro j hj hji
      have h5 : ¬ ∃ p ∈ tr t, p ∈ A j := by
        rintro ⟨q, hq, hqj⟩
        rcases mem_union.1 (h3 hq) with h | h
        · exact disjoint_left.1 (hdd i hi j hj hji.symm) h hqj
        · exact disjoint_left.1 (hd j hj) hqj h
      have h6 : t ∉ crs tr (A j) := fun h => h5 (mem_crs.1 h).1
      have h7 : t ∉ one tr (A j) := fun h => by
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [mem_one.1 h]; norm_num : 0 < (tr t ∩ A j).card)
        exact h5 ⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
      simp [h6, h7]
  · have h3 : ∑ i ∈ I, ((if t ∈ crs tr (A i) then 1 else 0) + if t ∈ one tr (A i) then 1 else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have h6 : t ∉ crs tr (A i) := fun h => hm ⟨i, hi, (mem_crs.1 h).1⟩
      have h7 : t ∉ one tr (A i) := fun h => by
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [mem_one.1 h]; norm_num : 0 < (tr t ∩ A i).card)
        exact hm ⟨i, hi, x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
      simp [h6, h7]
    rw [h3, zero_add]
    split_ifs with h
    · rw [inter_eq_left.2 h, H.card3]; norm_num
    · simp

/-- The neighbours of a point of no region are outside the region. -/
lemma Map.nbs_out {Y A : Finset P} (hA : Reg tr Y A) {z : P} (hz : z ∉ A) (hz' : z ∉ Y) : m + 1 ≤ Aᶜ.card := by
  have h1 : insert z (nbs tr z) ⊆ Aᶜ := by
    intro q hq
    rw [mem_compl]
    rcases mem_insert.1 hq with rfl | hq
    · exact hz
    · intro hqA
      obtain ⟨-, t, h1, h2⟩ := mem_nbs.1 hq
      rcases mem_union.1 (hA t ⟨q, h2, hqA⟩ h1) with h | h
      exacts [hz h, hz' h]
  have h2 := card_le_card h1
  rwa [card_insert_of_notMem (by simp [nbs]), H.card_nbs] at h2

/-- **Weights.** -/
lemma Map.weight4 (hm : 15 ≤ m) (cut6 : ∀ A : Finset P, 6 ≤ A.card → 6 ≤ Aᶜ.card → 4 * m ≤ (crs tr A).card)
    {Y A : Finset P} (hA : Reg tr Y A) (hd : Disjoint A Y) (h0 : A.Nonempty) {z : P} (hz : z ∉ A) (hz' : z ∉ Y) :
    A.card = 1 ∧ 2 * m ≤ (crs tr A).card + (one tr A).card ∨
    A.card = 2 ∧ 4 * m ≤ (crs tr A).card + (one tr A).card + 6 ∨
    4 * m + 1 ≤ (crs tr A).card + (one tr A).card := by
  have h1 := H.weight_pairs A
  have h2 := h0.card_pos
  rcases Nat.lt_or_ge A.card 6 with h | h
  · generalize A.card = x at *
    interval_cases x <;> omega
  · have := cut6 A h (by have := H.nbs_out hA hz hz'; omega)
    have := H.one_three hA hd h0 hz hz'
    omega

/-- All neighbours of a region with one point are in `Y`. -/
lemma Map.single_nbs {Y : Finset P} {x : P} (hA : Reg tr Y {x}) : m ≤ Y.card := by
  rw [← H.card_nbs x]
  refine card_le_card fun q hq => ?_
  obtain ⟨h1, t, h2, h3⟩ := mem_nbs.1 hq
  rcases mem_union.1 (hA t ⟨x, h2, by simp⟩ h3) with h | h
  exacts [absurd (mem_singleton.1 h) h1, h]

/-- **The parity at a point of `Y`.** -/
lemma Map.odd_line (ho : Odd m) {Y : Finset P} {y : P} (hy : y ∈ Y) :
    ∃ t, y ∈ tr t ∧ (tr t ⊆ Y ∨ ∃ p ∈ tr t, ∃ q ∈ tr t, p ≠ q ∧ p ∉ Y ∧ q ∉ Y) := by
  by_contra hno
  push Not at hno
  have h := H.sum_nbs y (Y.erase y) (by simp)
  have h1 : ∀ t ∈ At tr y, (tr t ∩ Y.erase y).card = 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hno t (mem_At.1 ht)
    obtain ⟨p, hp, hpY⟩ := not_subset.1 h1
    have hpy : p ≠ y := fun h => hpY (h ▸ hy)
    obtain ⟨w, w1, w2, e⟩ := H.third t (mem_At.1 ht) hp hpy.symm
    have hw : w ∈ Y := by
      by_contra hw
      exact hw (h2 p hp w (by rw [e]; simp) w2.symm hpY)
    rw [card_eq_one]
    refine ⟨w, ?_⟩
    ext x
    rw [e]
    simp only [mem_inter, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ⟨rfl | rfl | rfl, h3, h4⟩
      exacts [absurd rfl h3, absurd h4 hpY, rfl]
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), w1, hw⟩
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one, H.deg] at h
  obtain ⟨o, ho⟩ := ho
  omega

/-- **Regions, in general.** With at least half as many regions as points in `Y`, up to one: every region is a point. -/
theorem Map.regions (hm : 15 ≤ m) (ho : Odd m)
    (cut6 : ∀ A : Finset P, 6 ≤ A.card → 6 ≤ Aᶜ.card → 4 * m ≤ (crs tr A).card)
    {ι : Type*} {Y : Finset P} (I : Finset ι) (A : ι → Finset P)
    (hA : ∀ i ∈ I, Reg tr Y (A i)) (hd : ∀ i ∈ I, Disjoint (A i) Y) (h0 : ∀ i ∈ I, (A i).Nonempty)
    (hdd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) (h2 : 2 ≤ I.card) (hY : Y.card ≤ 2 * I.card + 2) :
    m ≤ Y.card ∧ 2 * m * I.card + 3 * (ins tr Y).card ≤ m * Y.card ∧
      ((∀ p, p ∉ Y → ∃ i ∈ I, p ∈ A i) → (∀ i ∈ I, (A i).card = 1) ∧ ∀ y ∈ Y, ∃ t ∈ ins tr Y, y ∈ tr t) := by
  have hT := H.tough_sum I A hA hd hdd
  have hw : ∀ i ∈ I, (A i).card = 1 ∧ 2 * m ≤ (crs tr (A i)).card + (one tr (A i)).card ∨
      (A i).card = 2 ∧ 4 * m ≤ (crs tr (A i)).card + (one tr (A i)).card + 6 ∨
      4 * m + 1 ≤ (crs tr (A i)).card + (one tr (A i)).card := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < I.card) i
    obtain ⟨z, hz⟩ := h0 j hj
    exact H.weight4 hm cut6 (hA i hi) (hd i hi) (h0 i hi) (disjoint_left.1 (hdd j hj i hi hji) hz)
      (disjoint_left.1 (hd j hj) hz)
  have hw2 : ∀ i ∈ I, 2 * m ≤ (crs tr (A i)).card + (one tr (A i)).card := fun i hi => by
    rcases hw i hi with h | h | h <;> omega
  have hs : 2 * m * I.card + 3 * (ins tr Y).card ≤ m * Y.card := by
    refine le_trans (Nat.add_le_add_right ?_ _) hT
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hw2
  have hY' : m * Y.card ≤ 2 * m * I.card + 2 * m := by
    calc _ ≤ m * (2 * I.card + 2) := Nat.mul_le_mul_left m hY
      _ = _ := by ring
  -- one region
  have one1 : ∀ i ∈ I, (crs tr (A i)).card + (one tr (A i)).card + 2 * m * (I.card - 1) + 3 * (ins tr Y).card ≤
      2 * m * I.card + 2 * m := by
    intro i hi
    rw [← add_sum_erase _ _ hi] at hT
    have : 2 * m * (I.card - 1) ≤ ∑ j ∈ I.erase i, ((crs tr (A j)).card + (one tr (A j)).card) := by
      rw [← card_erase_of_mem hi, mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun j hj => hw2 j (mem_of_mem_erase hj)
    omega
  have e1 : 2 * m * I.card = 2 * m * (I.card - 1) + 2 * m := by
    conv_lhs => rw [show I.card = (I.card - 1) + 1 by omega]
    ring
  have c12 : ∀ i ∈ I, (A i).card = 1 ∨ (A i).card = 2 ∧ 3 * (ins tr Y).card ≤ 6 := by
    intro i hi
    have := one1 i hi
    rcases hw i hi with h | h | h
    · exact Or.inl h.1
    · exact Or.inr ⟨h.1, by omega⟩
    · omega
  -- not two regions with two points
  have two2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (A i).card = 1 ∨ (A j).card = 1 := by
    intro i hi j hj hij
    by_contra hno
    push Not at hno
    have a1 : 4 * m ≤ (crs tr (A i)).card + (one tr (A i)).card + 6 := by
      rcases hw i hi with h | h | h
      exacts [absurd h.1 hno.1, h.2, by omega]
    have a2 : 4 * m ≤ (crs tr (A j)).card + (one tr (A j)).card + 6 := by
      rcases hw j hj with h | h | h
      exacts [absurd h.1 hno.2, h.2, by omega]
    have hj' : j ∈ I.erase i := mem_erase.2 ⟨hij.symm, hj⟩
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj'] at hT
    have h3 : 2 * m * (I.card - 2) ≤ ∑ j ∈ (I.erase i).erase j, ((crs tr (A j)).card + (one tr (A j)).card) := by
      have : ((I.erase i).erase j).card = I.card - 2 := by
        rw [card_erase_of_mem hj', card_erase_of_mem hi]; omega
      rw [← this, mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun j hj => hw2 j (mem_of_mem_erase (mem_of_mem_erase hj))
    have e2 : 2 * m * I.card = 2 * m * (I.card - 2) + 4 * m := by
      conv_lhs => rw [show I.card = (I.card - 2) + 2 by omega]
      ring
    omega
  have hmY : m ≤ Y.card := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < I.card)
    have : ∃ i ∈ I, (A i).card = 1 := by
      rcases two2 i hi j hj hij with h | h
      exacts [⟨i, hi, h⟩, ⟨j, hj, h⟩]
    obtain ⟨i, hi, h⟩ := this
    obtain ⟨x, hx⟩ := card_eq_one.1 h
    exact H.single_nbs (hx ▸ hA i hi)
  refine ⟨hmY, hs, fun hcov => ?_⟩
  -- two points of a line outside `Y` are in one region
  have same : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → p ∉ Y → q ∉ Y → ∃ i ∈ I, p ∈ A i ∧ q ∈ A i ∧ (A i).card ≠ 1 := by
    intro t p hp q hq hpq hpY hqY
    obtain ⟨i, hi, h⟩ := hcov p hpY
    have hq' := (mem_union.1 (hA i hi t ⟨p, hp, h⟩ hq)).resolve_right hqY
    refine ⟨i, hi, h, hq', fun h1 => hpq ?_⟩
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    rw [hx, mem_singleton] at h hq'
    rw [h, hq']
  have all1 : ∀ i ∈ I, (A i).card = 1 := by
    by_contra hno
    push Not at hno
    obtain ⟨i, hi, h1⟩ := hno
    obtain ⟨h3, h4⟩ := (c12 i hi).resolve_left h1
    obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 h3
    have h5 : Y ⊆ (ins tr Y).biUnion tr ∪ (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).biUnion tr := by
      intro y hy
      obtain ⟨t, ht, h | ⟨p', hp', q', hq', hne, h5, h6⟩⟩ := H.odd_line ho hy
      · exact mem_union_left _ (mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, h⟩, ht⟩)
      · obtain ⟨j, hj, h7, h8, h9⟩ := same t p' hp' q' hq' hne h5 h6
        obtain rfl : i = j := by
          by_contra hij
          rcases two2 i hi j hj hij with h | h
          exacts [h1 h, h9 h]
        rw [e] at h7 h8
        simp only [mem_insert, mem_singleton] at h7 h8
        refine mem_union_right _ (mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, ?_⟩, ht⟩)
        rcases h7 with rfl | rfl <;> rcases h8 with rfl | rfl
        exacts [absurd rfl hne, ⟨hp', hq'⟩, ⟨hq', hp'⟩, absurd rfl hne]
    have h6 : (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2 := by
      rcases (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).eq_empty_or_nonempty with h | ⟨t, ht⟩
      · rw [h]; simp
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
        exact (H.two _ _ t hpq h1 h2).le
    have h7 := (card_le_card h5).trans (card_union_le _ _)
    have h8 : ((ins tr Y).biUnion tr).card ≤ (ins tr Y).card * 3 := card_biUnion_le_card_mul _ _ _ fun t _ => (H.card3 t).le
    have h9 : ((univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).biUnion tr).card ≤
        (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card * 3 := card_biUnion_le_card_mul _ _ _ fun t _ => (H.card3 t).le
    omega
  refine ⟨all1, fun y hy => ?_⟩
  obtain ⟨t, ht, h | ⟨p', hp', q', hq', hne, h5, h6⟩⟩ := H.odd_line ho hy
  · exact ⟨t, mem_filter.2 ⟨mem_univ _, h⟩, ht⟩
  · obtain ⟨j, hj, -, -, h9⟩ := same t p' hp' q' hq' hne h5 h6
    exact absurd (all1 j hj) h9

/-- **Too few points for that.** All regions are points, `C ∪ M ⊆ Y`, and two points of `Y` have most of their neighbours
in `Y`. -/
theorem Map.no_regions (hm : 15 ≤ m) {Y : Finset P} {i κ : ℕ} (hv : 2 * m ≤ Y.card + i + 4) (hmY : m ≤ Y.card)
    (hs : 2 * m * i + 3 * (ins tr Y).card ≤ m * Y.card) (hl : ∀ y ∈ Y, ∃ t ∈ ins tr Y, y ∈ tr t)
    (hY : Y.card = 2 * i + 1 ∨ Y.card = 2 * i + 2 ∧ Y.card + 2 ≤ 4 * κ ∧ 3 * κ ≠ m ∧
      ∃ p₀ ∈ Y, ∃ p₁ ∈ Y, p₀ ≠ p₁ ∧ (nbs tr p₀ \ Y).card + 2 * κ + 1 ≤ m ∧ (nbs tr p₁ \ Y).card + 2 * κ + 1 ≤ m) :
    False := by
  have e1 : 3 * (ins tr Y).card = ∑ y ∈ Y, ((ins tr Y).filter fun t => y ∈ tr t).card := by
    have : ∑ y ∈ Y, ((ins tr Y).filter fun t => y ∈ tr t).card = ∑ t ∈ ins tr Y, (tr t).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, inter_eq_right.2 (mem_filter.1 ht).2]
    rw [this, sum_congr rfl fun t _ => H.card3 t, sum_const, smul_eq_mul, mul_comm]
  have e2 : ∀ y ∈ Y, 1 ≤ ((ins tr Y).filter fun t => y ∈ tr t).card := fun y hy => by
    obtain ⟨t, h1, h2⟩ := hl y hy
    exact card_pos.2 ⟨t, mem_filter.2 ⟨h1, h2⟩⟩
  rcases hY with hY | ⟨hY, hκ, hκ3, p₀, h0, p₁, h1, hne, u0, u1⟩
  · have h3 := card_nsmul_le_sum _ _ _ e2
    rw [← e1, smul_eq_mul, mul_one] at h3
    have h4 : m * Y.card = 2 * m * i + m := by rw [hY]; ring
    omega
  · have hub : ∀ p ∈ Y, m ≤ ((ins tr Y).filter fun t => p ∈ tr t).card + 2 * (nbs tr p \ Y).card := by
      intro p hp
      have h2 := H.sum_nbs p Yᶜ (by simpa using hp)
      have h3 : nbs tr p ∩ Yᶜ = nbs tr p \ Y := by ext; simp
      rw [h3] at h2
      rw [← h2, ← H.deg p]
      have h4 : ((At tr p).filter fun t => ¬ tr t ⊆ Y).card ≤ ∑ t ∈ At tr p, (tr t ∩ Yᶜ).card := by
        rw [card_filter]
        refine sum_le_sum fun t _ => ?_
        split_ifs with h
        · exact Nat.zero_le _
        · obtain ⟨q, hq, hq'⟩ := not_subset.1 h
          exact card_pos.2 ⟨q, mem_inter.2 ⟨hq, mem_compl.2 hq'⟩⟩
      have h5 := card_filter_add_card_filter_not (s := At tr p) fun t => tr t ⊆ Y
      have h6 : ((At tr p).filter fun t => tr t ⊆ Y) = (ins tr Y).filter fun t => p ∈ tr t := by
        ext t; simp [ins, mem_At, and_comm]
      rw [h6] at h5
      omega
    have h3 : ((Y.erase p₀).erase p₁).card ≤
        ∑ y ∈ (Y.erase p₀).erase p₁, ((ins tr Y).filter fun t => y ∈ tr t).card := by
      have := card_nsmul_le_sum ((Y.erase p₀).erase p₁) _ 1 fun y hy => e2 y (mem_of_mem_erase (mem_of_mem_erase hy))
      rwa [smul_eq_mul, mul_one] at this
    have h1' : p₁ ∈ Y.erase p₀ := mem_erase.2 ⟨hne.symm, h1⟩
    rw [← add_sum_erase _ _ h0, ← add_sum_erase _ _ h1'] at e1
    rw [card_erase_of_mem h1', card_erase_of_mem h0] at h3
    have := hub p₀ h0
    have := hub p₁ h1
    have h4 : m * Y.card = 2 * m * i + 2 * m := by rw [hY]; ring
    omega

end

end ReflCubic
