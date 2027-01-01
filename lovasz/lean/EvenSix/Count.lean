import Explode.Count

/-! The count for the tree when a point has six neighbours (`EVEN_OVERLAP_SMALL.md`). The triples and the
vertices are then the two sides of a cubic bipartite graph. One triple `f` may be out of place. -/

namespace EvenSix

universe u

open Finset HardCase Explode
open Classical

set_option linter.unusedSectionVars false

/-- A system of triples of degree three, with the cuts of a cubic graph. For sets of triples with `f` the cut
may be smaller by two. -/
structure Sys6 {V T : Type u} [Fintype V] [Fintype T] (σ : T → Finset V) (f : T) : Prop where
  card3 : ∀ t, (σ t).card = 3
  deg : ∀ x, (univ.filter fun t => x ∈ σ t).card ≤ 3
  two : ∀ x y, x ≠ y → (univ.filter fun t => t ≠ f ∧ x ∈ σ t ∧ y ∈ σ t).card ≤ 1
  cut : ∀ (A : Finset V) (R : Finset T), 3 ≤ A.card →
    6 + 2 * ∑ t ∈ R, ((σ t).filter fun x => x ∈ A).card ≤ 3 * A.card + 3 * R.card + if f ∈ R then 2 else 0
  tot : Fintype.card V ≤ Fintype.card T + 2

/-- a sum that grows slowly -/
lemma sum_trunc {ι : Type*} (s : Finset ι) (g : ι → ℕ) (κ : ℕ) :
    (∑ i ∈ s, (min κ (2 * g i) - 3) ≤ min κ (2 * ∑ i ∈ s, g i) - 3) ∨
      ∑ i ∈ s, (min κ (2 * g i) - 3) + 6 ≤ 2 * ∑ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    generalize ∑ i ∈ s, (min κ (2 * g i) - 3) = A at *
    generalize ∑ i ∈ s, g i = B at *
    generalize g i = x
    omega

variable {V T : Type u} [Fintype V] [Fintype T] {σ : T → Finset V} {f : T}

section
variable (S : Sys6 σ f) (N : Normal σ)

/-- the effect of `f` on a part -/
noncomputable def dl (f : T) (Y : N.P) : ℕ := if ct N Y f = 2 then 1 else if ct N Y f = 3 then 3 else 0

noncomputable def kp (f : T) (Y : N.P) : ℕ := 3 * sz N Y + dl N f Y - cQ N Y - 3 * cE N Y

/-- What a part gives to a block. -/
noncomputable def rr (f : T) (B : Finset N.P) (Y : N.P) : ℕ :=
  if sz N Y = 1 then 0 else min (kp N f Y) (2 * cT N B Y) - 3

/-- the triples with two or three vertices in a part -/
noncomputable def NY (f : T) (Y : N.P) : Finset T := univ.filter fun t => 2 ≤ ct N Y t ∧ t ≠ f

noncomputable def I3 (B : Finset N.P) : Finset T := univ.filter fun t => In3 N B t

include S

lemma part6 (Y : N.P) : 2 * cQ N Y + 3 * cE N Y + cL N Y + tt N Y ≤ 3 * sz N Y := by
  have h1 := split_deg S.card3 N Y
  have h2 : ∑ t, ct N Y t ≤ 3 * sz N Y := by
    rw [← sum_deg N Y, sz, card_eq_sum_ones, mul_sum]
    exact sum_le_sum fun x _ => by have := S.deg x; omega
  have h3 : ∑ B ∈ big N, cT N B Y = tt N Y := rfl
  omega

lemma card_NY (Y : N.P) : 3 * (NY N f Y).card + cQ N Y + 3 * cE N Y =
    2 * ∑ t ∈ NY N f Y, ct N Y t + dl N f Y := by
  have h : dl N f Y = ∑ t, if t = f then dl N f Y else 0 := by simp
  rw [h, NY, card_filter, sum_filter, cQ, cE, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have := ct_le S.card3 N Y t
  by_cases ht : t = f
  · subst ht
    simp only [dl, ne_eq, not_true_eq_false, and_false, ite_false, ite_true]
    split_ifs <;> omega
  · simp only [ht, ne_eq, not_false_eq_true, and_true, ite_false]
    split_ifs <;> omega

lemma small_part (Y : N.P) : (sz N Y = 1 → cQ N Y = 0 ∧ cE N Y = 0) ∧
    (sz N Y = 2 → cE N Y = 0 ∧ cQ N Y ≤ 1 + if 2 ≤ ct N Y f then 1 else 0) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · exact sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
  · exact sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
  · exact sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
  · obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 h
    have hm : ∀ t, ct N Y t = 2 → x ∈ σ t ∧ y ∈ σ t := fun t ht => by
      have h1 : ((σ t).filter fun x => N.π x = Y) = {x, y} := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [card_pair hxy]; exact ht.ge)
        rw [← he]; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩
      have hx : x ∈ ((σ t).filter fun x => N.π x = Y) := by rw [h1]; simp
      have hy : y ∈ ((σ t).filter fun x => N.π x = Y) := by rw [h1]; simp
      exact ⟨(mem_filter.1 hx).1, (mem_filter.1 hy).1⟩
    have h2 := S.two x y hxy
    have h3 : cQ N Y ≤ ∑ t, ((if t ≠ f ∧ x ∈ σ t ∧ y ∈ σ t then 1 else 0) +
        if t = f then (if 2 ≤ ct N Y f then 1 else 0) else 0) := by
      refine sum_le_sum fun t _ => ?_
      by_cases h4 : ct N Y t = 2
      · rw [ite_eq_left h4]
        by_cases ht : t = f
        · subst ht; simp [h4]
        · simp [ht, hm t h4]
      · rw [ite_eq_right h4]; exact Nat.zero_le _
    rw [sum_add_distrib, ← card_filter] at h3
    simp only [sum_ite_eq', mem_univ, ite_true] at h3
    omega

/-- **No part gives too much.** -/
lemma give (Y : N.P) : ∑ B ∈ big N, rr N f B Y + 3 * (cQ N Y + cE N Y) + 6 ≤
    6 * sz N Y + if 2 ≤ ct N Y f then 2 else 0 := by
  have h1 := part6 S N Y
  obtain ⟨h2, h3⟩ := small_part S N Y
  have h4 := sz_pos N Y
  by_cases h : sz N Y = 1
  · have h5 : ∑ B ∈ big N, rr N f B Y = 0 := sum_eq_zero fun B _ => by simp [rr, h]
    have := h2 h; omega
  have h5 : ∑ B ∈ big N, rr N f B Y = ∑ B ∈ big N, (min (kp N f Y) (2 * cT N B Y) - 3) :=
    sum_congr rfl fun B _ => by simp [rr, h]
  have h6 := sum_trunc (big N) (fun B => cT N B Y) (kp N f Y)
  have h7 : ∑ B ∈ big N, cT N B Y = tt N Y := rfl
  have h8 := ct_le S.card3 N Y f
  rw [h5]
  rw [h7] at h6
  generalize ∑ B ∈ big N, (min (kp N f Y) (2 * cT N B Y) - 3) = A at *
  have h9 : 2 ≤ ct N Y f → 1 ≤ cQ N Y + cE N Y := fun h => by
    rcases (by omega : ct N Y f = 2 ∨ ct N Y f = 3) with h' | h'
    · have : (if ct N Y f = 2 then 1 else 0) ≤ cQ N Y :=
        single_le_sum (f := fun t => if ct N Y t = 2 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ f)
      rw [ite_eq_left h'] at this; omega
    · have : (if ct N Y f = 3 then 1 else 0) ≤ cE N Y :=
        single_le_sum (f := fun t => if ct N Y t = 3 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ f)
      rw [ite_eq_left h'] at this; omega
  have h10 : ct N Y f = 3 → 1 ≤ cE N Y := fun h' => by
    have : (if ct N Y f = 3 then 1 else 0) ≤ cE N Y :=
      single_le_sum (f := fun t => if ct N Y t = 3 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ f)
    rw [ite_eq_left h'] at this; omega
  unfold kp dl at h6
  split_ifs at h6 h3 ⊢ <;> omega

lemma card_I3 (B : Finset N.P) : 3 * (I3 N B).card = ∑ Y ∈ B, cT N B Y := by
  simp only [cT]
  rw [sum_comm, I3, card_filter, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : In3 N B t
  · simp only [ite_eq_left h]
    exact (sum_ct S.card3 N t).symm.trans (sum_subset h.2 fun Y _ hY => ct_zero N hY)
  · simp [h]

/-- The cut of the vertices of some parts of a block. -/
lemma cut_parts (B I : Finset N.P) (h3 : 3 ≤ ∑ Y ∈ I, sz N Y) :
    6 + 2 * ∑ Y ∈ I, cT N B Y ≤ ∑ Y ∈ I, kp N f Y + 3 * (I3 N B).card + if In3 N B f then 2 else 0 := by
  set A := univ.filter fun x => N.π x ∈ I with hA
  have hcA : A.card = ∑ Y ∈ I, sz N Y := by
    have hm : Set.MapsTo N.π (A : Set V) (I : Set N.P) := fun x hx => (mem_filter.1 (mem_coe.1 hx)).2
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl fun Y hY => ?_
    unfold sz; congr 1; ext x
    simp only [hA, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩
  have hinc : ∀ t, ((σ t).filter fun x => x ∈ A).card = ∑ Y ∈ I, ct N Y t := fun t => by
    have hm : Set.MapsTo N.π (((σ t).filter fun x => x ∈ A : Finset V) : Set V) (I : Set N.P) := fun x hx =>
      (mem_filter.1 (mem_filter.1 (mem_coe.1 hx)).2).2
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl fun Y hY => ?_
    unfold ct; congr 1; ext x
    simp only [hA, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hY⟩, h.2⟩⟩
  have hY1 : ∀ {Y t}, t ∈ NY N f Y → 2 ≤ ct N Y t := fun h => (mem_filter.1 h).2.1
  have hdis : ∀ {Y t}, 2 ≤ ct N Y t → (im N t).card ≤ 2 := fun {Y t} h => by
    have hY : Y ∈ im N t := (ct_pos N).1 (by omega)
    have := ct_add S.card3 N hY; omega
  have hpd : Set.PairwiseDisjoint (I : Set N.P) (NY N f) := by
    intro Y _ Y' _ hne
    rw [Function.onFun, disjoint_left]
    intro t h h'
    have h := hY1 h
    have h' := hY1 h'
    have h1 := sum_ct S.card3 N t
    have hY : Y ∈ im N t := (ct_pos N).1 (by omega)
    have hY' : Y' ∈ im N t := (ct_pos N).1 (by omega)
    have h2 : ∑ Z ∈ ({Y, Y'} : Finset N.P), ct N Z t ≤ ∑ Z ∈ im N t, ct N Z t :=
      sum_le_sum_of_subset (by
        intro Z hZ; simp only [mem_insert, mem_singleton] at hZ; rcases hZ with rfl | rfl <;> assumption)
    rw [sum_pair hne] at h2; omega
  have hd2 : Disjoint (I3 N B) (I.biUnion (NY N f)) := by
    rw [disjoint_left]
    intro t h h'
    obtain ⟨Y, -, h'⟩ := mem_biUnion.1 h'
    have := hdis (hY1 h')
    have := (mem_filter.1 h).2.1
    omega
  have hc := S.cut A (I3 N B ∪ I.biUnion (NY N f)) (by rw [hcA]; exact h3)
  have hf : (if f ∈ I3 N B ∪ I.biUnion (NY N f) then 2 else 0) = if In3 N B f then 2 else 0 := by
    refine if_congr ?_ rfl rfl
    rw [mem_union]
    constructor
    · rintro (h | h)
      · exact (mem_filter.1 h).2
      · obtain ⟨Y, -, h⟩ := mem_biUnion.1 h
        exact absurd rfl (mem_filter.1 h).2.2
    · exact fun h => Or.inl (mem_filter.2 ⟨mem_univ _, h⟩)
  rw [hf, hcA, sum_union hd2, card_union_of_disjoint hd2, card_biUnion fun a ha b hb h => hpd ha hb h,
    sum_biUnion hpd] at hc
  have e1 : ∑ t ∈ I3 N B, ((σ t).filter fun x => x ∈ A).card = ∑ Y ∈ I, cT N B Y := by
    simp only [hinc, cT]
    rw [sum_comm]
    exact sum_congr rfl fun Y _ => by rw [I3, sum_filter]
  have e2 : ∑ Y ∈ I, ∑ t ∈ NY N f Y, ct N Y t ≤
      ∑ Y ∈ I, ∑ t ∈ NY N f Y, ((σ t).filter fun x => x ∈ A).card := by
    refine sum_le_sum fun Y hY => sum_le_sum fun t _ => ?_
    rw [hinc]
    exact single_le_sum (f := fun Y => ct N Y t) (fun _ _ => Nat.zero_le _) hY
  have e3 : 3 * ∑ Y ∈ I, sz N Y + 3 * ∑ Y ∈ I, (NY N f Y).card =
      ∑ Y ∈ I, kp N f Y + 2 * ∑ Y ∈ I, ∑ t ∈ NY N f Y, ct N Y t := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    have h1 := card_NY S N Y
    have h2 := part6 S N Y
    unfold kp; omega
  rw [e1] at hc
  omega

/-- two vertices in the triples of a block -/
lemma two_single (B : Finset N.P) {Y Z : N.P} (hYZ : Y ≠ Z) (hY : sz N Y = 1) (hZ : sz N Z = 1) :
    cT N B Y + cT N B Z ≤ (I3 N B).card + 1 + if In3 N B f then 1 else 0 := by
  obtain ⟨y, hy⟩ := card_eq_one.1 hY
  obtain ⟨z, hz⟩ := card_eq_one.1 hZ
  have py : N.π y = Y := by have : y ∈ univ.filter fun x => N.π x = Y := by rw [hy]; simp
                            simpa using this
  have pz : N.π z = Z := by have : z ∈ univ.filter fun x => N.π x = Z := by rw [hz]; simp
                            simpa using this
  have hyz : y ≠ z := fun h => hYZ (by rw [← py, ← pz, h])
  have hm : ∀ {W w}, (univ.filter fun x => N.π x = W) = {w} → ∀ t, ct N W t ≤ if w ∈ σ t then 1 else 0 := by
    intro W w hW t
    have h1 : ((σ t).filter fun x => N.π x = W) ⊆ {w} := fun x hx => by
      rw [← hW]; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    by_cases hw : w ∈ σ t
    · rw [ite_eq_left hw]; exact (card_le_card h1).trans (by simp)
    · rw [ite_eq_right hw, Nat.le_zero, ct, card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      have := mem_singleton.1 (h1 hx)
      exact hw (this ▸ (mem_filter.1 hx).1)
  have h2 := S.two y z hyz
  have h3 : cT N B Y + cT N B Z ≤ ∑ t, ((if In3 N B t then 1 else 0) +
      (if t ≠ f ∧ y ∈ σ t ∧ z ∈ σ t then 1 else 0) + if t = f then (if In3 N B f then 1 else 0) else 0) := by
    rw [cT, cT, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    · have h4 := hm hy t
      have h5 := hm hz t
      simp only [h, ite_true]
      by_cases ht : t = f
      · subst ht
        simp only [h, ite_true]
        split_ifs at h4 h5 ⊢ <;> omega
      · simp only [ht, ne_eq, not_false_eq_true, true_and, ite_false]
        split_ifs at h4 h5 ⊢ <;> first | omega | tauto
    · simp [h]
  rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter] at h3
  simp only [sum_ite_eq', mem_univ, ite_true] at h3
  have : (univ.filter fun t => In3 N B t) = I3 N B := rfl
  rw [this] at h3
  omega

/-- **Every block is paid.** -/
lemma pay6 {B : Finset N.P} (hB : B ∈ big N) :
    3 * (I3 N B).card ≤ ∑ Y ∈ B, rr N f B Y + 3 * wt B.card + if In3 N B f then 2 else 0 := by
  have hB3 := (mem_filter.1 hB).2
  have h0 := card_I3 S N B
  set I := B.filter fun Y => sz N Y = 1 ∨ kp N f Y ≤ 2 * cT N B Y with hI
  set J := B.filter fun Y => ¬ (sz N Y = 1 ∨ kp N f Y ≤ 2 * cT N B Y) with hJ
  have hsplit : ∀ g : N.P → ℕ, ∑ Y ∈ B, g Y = ∑ Y ∈ I, g Y + ∑ Y ∈ J, g Y := fun g =>
    (sum_filter_add_sum_filter_not B _ g).symm
  have hcard : I.card + J.card = B.card := card_filter_add_card_filter_not _
  have hT : ∀ Y, cT N B Y ≤ tt N Y := fun Y =>
    single_le_sum (f := fun B => cT N B Y) (fun _ _ => Nat.zero_le _) hB
  have hk : ∀ Y, kp N f Y + cQ N Y + 3 * cE N Y = 3 * sz N Y + dl N f Y := fun Y => by
    have := part6 S N Y; unfold kp; omega
  have hk1 : ∀ Y, sz N Y = 1 → kp N f Y = 3 ∧ cT N B Y ≤ 3 := fun Y h => by
    have h1 := hk Y
    have h2 := part6 S N Y
    have h3 := (small_part S N Y).1 h
    have h4 : dl N f Y = 0 := by
      have := ct_le_sz' N Y f
      unfold dl; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have := hT Y
    omega
  have hIin : ∀ Y ∈ I, cT N B Y + kp N f Y ≤ rr N f B Y + 3 + cT N B Y := fun Y hY => by
    rcases (mem_filter.1 hY).2 with h | h
    · rw [(hk1 Y h).1]; omega
    · by_cases h1 : sz N Y = 1
      · rw [(hk1 Y h1).1]; omega
      · rw [rr, ite_eq_right h1]; omega
  have hJin : ∀ Y ∈ J, 2 * cT N B Y ≤ rr N f B Y + 3 := fun Y hY => by
    have h := (mem_filter.1 hY).2
    push Not at h
    rw [rr, ite_eq_right h.1]; omega
  have sI := sum_le_sum hIin
  have sJ := sum_le_sum hJin
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at sI sJ
  rw [hsplit] at h0 ⊢
  have hwt : B.card ≤ wt B.card + 2 := by unfold wt; omega
  by_cases h3 : 3 ≤ ∑ Y ∈ I, sz N Y
  · have h4 := cut_parts S N B I h3
    split_ifs at h4 ⊢ <;> omega
  · -- few vertices
    have hIc : I.card ≤ ∑ Y ∈ I, sz N Y := by
      rw [card_eq_sum_ones]; exact sum_le_sum fun Y _ => sz_pos N Y
    have hJ1 : ∑ Y ∈ J, cT N B Y ≤ ∑ Y ∈ J, rr N f B Y + J.card := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      refine sum_le_sum fun Y hY => ?_
      have := hJin Y hY; omega
    have hI3 : ∀ Y ∈ I, cT N B Y ≤ rr N f B Y + 3 := fun Y hY => by
      have h1 := hIin Y hY
      by_cases h2 : sz N Y = 1
      · have := (hk1 Y h2).2; omega
      · have h4 := part6 S N Y
        have h5 := hk Y
        have := hT Y
        omega
    have sI3 := sum_le_sum hI3
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at sI3
    have hwt' : wt B.card = 2 * ((B.card - 1) / 2) := rfl
    by_cases hc : I.card ≤ 1
    · split_ifs <;> omega
    · have hc2 : I.card = 2 := by omega
      obtain ⟨Y, Z, hYZ, hIe⟩ := card_eq_two.1 hc2
      rw [hIe, sum_pair hYZ] at h3
      have h4 := sz_pos N Y
      have h5 := sz_pos N Z
      have h6 := two_single S N B hYZ (by omega) (by omega)
      rw [hIe, sum_pair hYZ, sum_pair hYZ] at sI3
      rw [hIe, sum_pair hYZ] at h0
      rw [hIe, sum_pair hYZ]
      have h7 := (hk1 Y (by omega)).2
      have h8 := (hk1 Z (by omega)).2
      split_ifs at h6 ⊢ <;> omega

/-- A triple has three parts and lies in one block, or it has two vertices in one part. -/
lemma one_place (t : T) : 1 = ((big N).filter fun B => In3 N B t).card +
    (univ.filter fun Y => 2 ≤ ct N Y t).card := by
  have h0 := sum_ct S.card3 N t
  have hle : (im N t).card ≤ 3 := card_image_le.trans (S.card3 t).le
  by_cases h3 : (im N t).card = 3
  · have e1 : (univ.filter fun Y => 2 ≤ ct N Y t) = ∅ := filter_eq_empty_iff.2 fun Y _ h => by
      have hY : Y ∈ im N t := (ct_pos N).1 (by omega)
      have := ct_add S.card3 N hY; omega
    obtain ⟨B, hB, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
    have hs : im N t ⊆ B := hs
    have e2 : ((big N).filter fun B => In3 N B t) = {B} := by
      ext C
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hC, -, h2⟩
        by_contra hne
        have h4 := N.inter C (mem_filter.1 hC).1 B hB hne
        have h5 := card_le_card (subset_inter h2 hs)
        omega
      · rintro rfl
        exact ⟨mem_filter.2 ⟨hB, h3.symm.le.trans (card_le_card hs)⟩, h3, hs⟩
    rw [e1, e2]; simp
  · have e1 : ((big N).filter fun B => In3 N B t) = ∅ := filter_eq_empty_iff.2 fun B _ h => h3 h.1
    have h4 : ∃ Y, 2 ≤ ct N Y t := by
      by_contra hcon
      push Not at hcon
      have : ∑ Y ∈ im N t, ct N Y t ≤ ∑ _Y ∈ im N t, 1 := sum_le_sum fun Y _ => by have := hcon Y; omega
      rw [← card_eq_sum_ones] at this; omega
    obtain ⟨Y, hY⟩ := h4
    have e2 : (univ.filter fun Y => 2 ≤ ct N Y t) = {Y} := by
      ext Z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hZ => ?_, fun h => h ▸ hY⟩
      by_contra hne
      have h2 : ∑ W ∈ ({Z, Y} : Finset N.P), ct N W t ≤ ∑ W ∈ im N t, ct N W t :=
        sum_le_sum_of_subset (by
          intro W hW; simp only [mem_insert, mem_singleton] at hW
          rcases hW with rfl | rfl <;> exact (ct_pos N).1 (by omega))
      rw [sum_pair hne] at h2; omega
    rw [e1, e2]; simp

include N in
lemma no_normal6 : False := by
  have h1 := sum_le_sum fun B hB => pay6 S N (B := B) hB
  have h2 := sum_le_sum fun Y (_ : Y ∈ (univ : Finset N.P)) => give S N Y
  -- each triple with three parts is in one block
  have h3 : Fintype.card T = ∑ B ∈ big N, (I3 N B).card + ∑ Y, (cQ N Y + cE N Y) := by
    have e1 : ∑ B ∈ big N, (I3 N B).card = ∑ t, ((big N).filter fun B => In3 N B t).card := by
      simp only [I3, card_filter]; exact sum_comm
    have e2 : ∑ Y, (cQ N Y + cE N Y) = ∑ t, (univ.filter fun Y => 2 ≤ ct N Y t).card := by
      simp only [cQ, cE, ← sum_add_distrib, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun Y _ => ?_
      have := ct_le S.card3 N Y t
      split_ifs <;> omega
    rw [e1, e2, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun t _ => ?_
    exact one_place S N t
  have h4 : ∑ B ∈ big N, (if In3 N B f then 2 else 0) + ∑ Y, (if 2 ≤ ct N Y f then 2 else 0) = 2 := by
    have := one_place S N f
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    omega
  have h5 : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card := sum_le_sum_of_subset (filter_subset _ _)
  have h6 := N.count
  have h7 := sum_sz N
  have h8 := S.tot
  have h9 : ∑ B ∈ big N, ∑ Y ∈ B, rr N f B Y ≤ ∑ Y, ∑ B ∈ big N, rr N f B Y := by
    rw [sum_comm (s := (univ : Finset N.P))]
    exact sum_le_sum fun B _ => sum_le_sum_of_subset (subset_univ _)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, card_univ] at h1 h2 h3
  omega

omit N in
/-- **The tree.** -/
theorem Sys6.exists_forest (hodd : Odd (Fintype.card V)) :
    ∃ R : Finset T, IsForest σ R ∧ 2 * R.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity σ S.card3 hodd).resolve_right fun ⟨N⟩ => no_normal6 S N

end

end EvenSix
