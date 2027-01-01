import Explode.Count

/-! The count for the tree when a point has four neighbours (`EVEN_OVERLAP_SMALL.md`). The triples are then
the corners of a cubic graph and the vertices are its edges, some of them merged. -/

namespace EvenFour

universe u

open Finset HardCase Explode
open Classical

set_option linter.unusedSectionVars false

/-- vertices of `M` all of whose triples are in `R`, counted twice -/
noncomputable def ll {V T : Type u} [Fintype T] (σ : T → Finset V) (M : Finset V) (R : Finset T) : ℕ :=
  2 * (M.filter fun m => ∀ t, m ∈ σ t → t ∈ R).card

/-- A system of triples of degree two. The vertices of `M` stand for two points. -/
structure Sys4 {V T : Type u} [Fintype V] [Fintype T] (σ : T → Finset V) (M : Finset V) : Prop where
  card3 : ∀ t, (σ t).card = 3
  deg : ∀ x, (univ.filter fun t => x ∈ σ t).card ≤ 2
  ex : ∀ m ∈ M, ∃ t, m ∈ σ t
  cut : ∀ R : Finset T, 2 ≤ R.card → 3 * R.card + 4 ≤ 2 * (R.biUnion σ).card + ll σ M R
  tot : 2 * Fintype.card V + 2 * M.card ≤ 3 * Fintype.card T + 4

variable {V T : Type u} [Fintype V] [Fintype T] {σ : T → Finset V} {M : Finset V}

section
variable (S : Sys4 σ M) (N : Normal σ)

/-- missing degrees in a part -/
noncomputable def dY (Y : N.P) : ℕ :=
  ∑ x ∈ univ.filter (fun x => N.π x = Y), (2 - (univ.filter fun t => x ∈ σ t).card)

/-- triples with two vertices in a part -/
noncomputable def qs (Y : N.P) : Finset T := univ.filter fun t => ct N Y t = 2

/-- the same for special parts -/
noncomputable def QY (Y : N.P) : Finset T :=
  if sz N Y = 2 ∧ cQ N Y = 2 ∨ sz N Y = 3 ∧ cQ N Y = 3 then qs N Y else ∅

/-- a part that brings its triple with two vertices to the block -/
def Oq (B : Finset N.P) (Y : N.P) : Prop := Y ∈ B ∧ sz N Y = 2 ∧ cQ N Y = 1 ∧ cT N B Y = 2

/-- the triples for a block -/
noncomputable def I3 (B : Finset N.P) : Finset T := univ.filter fun t => In3 N B t
noncomputable def Qt (B : Finset N.P) : Finset T := (univ.filter fun Y => Oq N B Y).biUnion fun Y => qs N Y
noncomputable def RB (B : Finset N.P) : Finset T := I3 N B ∪ Qt N B

lemma card_qs (Y : N.P) : (qs N Y).card = cQ N Y := by rw [qs, card_filter, cQ]

omit [Fintype T] in
lemma card_fb (Y : N.P) : (univ.filter fun x => N.π x = Y).card = sz N Y := rfl

include S

lemma part4 (Y : N.P) : 2 * cQ N Y + 3 * cE N Y + cL N Y + tt N Y + dY N Y = 2 * sz N Y := by
  have h1 := split_deg S.card3 N Y
  have h2 : ∑ t, ct N Y t + dY N Y = 2 * sz N Y := by
    rw [← sum_deg N Y, dY, ← sum_add_distrib, sz, card_eq_sum_ones, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have := S.deg x; omega
  rw [← h2, h1]; rfl

lemma sum_dY : ∑ Y, dY N Y + 3 * Fintype.card T = 2 * Fintype.card V := by
  have h1 : ∑ Y, ∑ t, ct N Y t = 3 * Fintype.card T := by
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← card_univ (α := T), ← sum_const]
    refine sum_congr rfl fun t _ => ?_
    exact (sum_subset (subset_univ _) fun Y _ h => ct_zero N h).symm.trans (sum_ct S.card3 N t)
  rw [← h1, ← sum_sz N, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  have h2 := part4 S N Y
  have h3 := split_deg S.card3 N Y
  have h4 : ∑ B ∈ big N, cT N B Y = tt N Y := rfl
  omega

lemma small_part (Y : N.P) : (sz N Y = 1 → cQ N Y = 0 ∧ cE N Y = 0) ∧ (sz N Y = 2 → cE N Y = 0) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩ <;>
  exact sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)

/-- Triples with two vertices in `Y` have only one vertex each outside. -/
lemma card_out {Y : N.P} {t : T} (h : ct N Y t = 2) : ((σ t).filter fun x => N.π x ≠ Y).card = 1 := by
  have := card_filter_add_card_filter_not (s := σ t) fun x => N.π x = Y
  rw [S.card3] at this
  unfold ct at h
  simp only [ne_eq]; omega

lemma card_un (Y : N.P) : ((qs N Y).biUnion σ).card ≤ sz N Y + cQ N Y := by
  have h : (qs N Y).biUnion σ ⊆ (univ.filter fun x => N.π x = Y) ∪
      (qs N Y).biUnion fun t => (σ t).filter fun x => N.π x ≠ Y := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := mem_biUnion.1 hx
    by_cases hxY : N.π x = Y
    · exact mem_union_left _ (by simp [hxY])
    · exact mem_union_right _ (mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hx, hxY⟩⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  have e : ∀ t ∈ qs N Y, ((σ t).filter fun x => N.π x ≠ Y).card = 1 := fun t ht =>
    card_out S N (mem_filter.1 ht).2
  rw [sum_congr rfl e, ← card_eq_sum_ones, card_qs]

lemma ll_Q (Y : N.P) : (sz N Y = 2 → cQ N Y = 2 → 2 ≤ ll σ M (QY N Y)) ∧
    (sz N Y = 3 → cQ N Y = 3 → 1 ≤ ll σ M (QY N Y)) := by
  have h1 := card_un S N Y
  have h2 := S.cut (qs N Y)
  rw [card_qs] at h2
  constructor <;> intro h h' <;> rw [QY, ite_eq_left (by simp [h, h'])] <;>
  · have := h2 (by omega); omega

/-- The share of a part, without the constant two. -/
noncomputable def gm (B : Finset N.P) (Y : N.P) : ℚ :=
  if sz N Y = 1 then -cT N B Y else if sz N Y = 2 then (if cQ N Y = 1 then -cT N B Y / 2 else 0) else
    if sz N Y = 3 then (if cT N B Y = 3 then 1 else 0) else cT N B Y / 2

lemma sum_gm (Y : N.P) : ∑ B ∈ (big N).filter (fun B => Y ∈ B), gm N B Y ≤
    2 * (sz N Y - 2 : ℚ) + cL N Y - cQ N Y + dY N Y + ll σ M (QY N Y) := by
  have h1 := part4 S N Y
  have h2 := small_part S N Y
  have h3 := ll_Q S N Y
  have h4 := sz_pos N Y
  have hT := tt_eq N Y
  have h1' : (2 * cQ N Y + 3 * cE N Y + cL N Y + tt N Y + dY N Y : ℚ) = 2 * sz N Y := by exact_mod_cast h1
  have hT' : (tt N Y : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y : ℚ) := by exact_mod_cast hT
  have p1 : (0 : ℚ) ≤ cL N Y := by positivity
  have p2 : (0 : ℚ) ≤ dY N Y := by positivity
  have p3 : (0 : ℚ) ≤ ll σ M (QY N Y) := by positivity
  have p4 : (0 : ℚ) ≤ cE N Y := by positivity
  have p5 : (0 : ℚ) ≤ tt N Y := by positivity
  simp only [gm]
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h | h
  · obtain ⟨hq, he⟩ := h2.1 h
    simp only [h, hq, he, ite_true, sum_neg_distrib, ← hT'] at h1' ⊢
    push_cast at *; linarith
  · have he := h2.2 h
    have hq : cQ N Y ≤ 2 := by omega
    simp only [h, he, ite_true, show ¬ (2 : ℕ) = 1 by norm_num, ite_false] at h1' ⊢
    rcases (by omega : cQ N Y = 0 ∨ cQ N Y = 1 ∨ cQ N Y = 2) with hq | hq | hq
    · simp only [hq, show ¬ (0 : ℕ) = 1 by norm_num, ite_false, sum_const_zero] at h1' ⊢
      push_cast at *; linarith
    · simp only [hq, ite_true, neg_div, sum_neg_distrib, ← sum_div, ← hT'] at h1' ⊢
      push_cast at *; linarith
    · have h5 : (2 : ℚ) ≤ ll σ M (QY N Y) := by exact_mod_cast h3.1 h hq
      simp only [hq, show ¬ (2 : ℕ) = 1 by norm_num, ite_false, sum_const_zero] at h1' ⊢
      push_cast at *; linarith
  · simp only [h, show ¬ (3 : ℕ) = 1 by norm_num, show ¬ (3 : ℕ) = 2 by norm_num, ite_false, ite_true]
    have h5 : 3 * (((big N).filter fun B => Y ∈ B).filter fun B => cT N B Y = 3).card ≤ tt N Y := by
      rw [hT, mul_comm, ← smul_eq_mul]
      refine (card_nsmul_le_sum _ (fun B => cT N B Y) 3 fun B hB => (mem_filter.1 hB).2.ge).trans ?_
      exact sum_le_sum_of_subset (filter_subset _ _)
    have e : ∑ B ∈ (big N).filter (fun B => Y ∈ B), (if cT N B Y = 3 then (1 : ℚ) else 0) =
        (((big N).filter fun B => Y ∈ B).filter fun B => cT N B Y = 3).card := by
      rw [card_filter]; push_cast; rfl
    rw [e]
    set k := (((big N).filter fun B => Y ∈ B).filter fun B => cT N B Y = 3).card
    have h6 : cQ N Y = 3 → 1 ≤ ll σ M (QY N Y) := h3.2 h
    have : k + cQ N Y ≤ 2 + cL N Y + dY N Y + ll σ M (QY N Y) := by omega
    have : (k + cQ N Y : ℚ) ≤ 2 + cL N Y + dY N Y + ll σ M (QY N Y) := by exact_mod_cast this
    push_cast; linarith
  · have h' : (4 : ℚ) ≤ sz N Y := by exact_mod_cast h
    simp only [show ¬ sz N Y = 1 by omega, show ¬ sz N Y = 2 by omega, show ¬ sz N Y = 3 by omega, ite_false,
      ← sum_div, ← hT']
    linarith

omit S in
lemma im_two {Y : N.P} {t : T} (h3 : ∀ t, (σ t).card = 3) (h : ct N Y t = 2) : (im N t).card ≤ 2 := by
  have hY : Y ∈ im N t := (ct_pos N).1 (by omega)
  have := ct_add h3 N hY
  omega

/-- Every triple is used only once. -/
lemma once (t : T) : ((big N).filter fun B => t ∈ RB N B).card +
    (univ.filter fun Y => t ∈ QY N Y).card ≤ 1 := by
  have hQY : ∀ Y, t ∈ QY N Y → ct N Y t = 2 ∧ cQ N Y ≠ 1 := fun Y h => by
    unfold QY at h
    split_ifs at h with h'
    · exact ⟨(mem_filter.1 h).2, by omega⟩
    · exact absurd h (notMem_empty _)
  have hQt : ∀ B, t ∈ Qt N B → ∃ Y, Oq N B Y ∧ ct N Y t = 2 := fun B h => by
    obtain ⟨Y, hY, h⟩ := mem_biUnion.1 h
    exact ⟨Y, (mem_filter.1 hY).2, (mem_filter.1 h).2⟩
  have huniq : ∀ Y Y', ct N Y t = 2 → ct N Y' t = 2 → Y = Y' := fun Y Y' h h' => by
    by_contra hne
    have h1 := sum_ct S.card3 N t
    have hY : Y ∈ im N t := (ct_pos N).1 (by omega)
    have hY' : Y' ∈ im N t := (ct_pos N).1 (by omega)
    have h2 : ∑ Z ∈ ({Y, Y'} : Finset N.P), ct N Z t ≤ ∑ Z ∈ im N t, ct N Z t :=
      sum_le_sum_of_subset (by intro Z hZ; simp only [mem_insert, mem_singleton] at hZ; rcases hZ with rfl | rfl <;> assumption)
    rw [sum_pair hne] at h2; omega
  by_cases h3 : (im N t).card = 3
  · have e1 : (univ.filter fun Y => t ∈ QY N Y) = ∅ := filter_eq_empty_iff.2 fun Y _ h => by
      have := im_two N S.card3 (hQY Y h).1; omega
    rw [e1, card_empty, add_zero, card_le_one]
    intro B hB C hC
    obtain ⟨hB, h1⟩ := mem_filter.1 hB
    obtain ⟨hC, h2⟩ := mem_filter.1 hC
    have key : ∀ B, t ∈ RB N B → im N t ⊆ B := fun B h => by
      rcases mem_union.1 h with h | h
      · exact (mem_filter.1 h).2.2
      · obtain ⟨Y, -, h⟩ := hQt B h
        have := im_two N S.card3 h; omega
    by_contra hne
    have h4 := N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne
    have h5 := card_le_card (subset_inter (key B h1) (key C h2))
    omega
  have key : ∀ B, t ∈ RB N B → ∃ Y, Oq N B Y ∧ ct N Y t = 2 := fun B h => by
    rcases mem_union.1 h with h | h
    · exact absurd (mem_filter.1 h).2.1 h3
    · exact hQt B h
  by_cases h4 : ∃ Y, t ∈ QY N Y
  · obtain ⟨Y, hY⟩ := h4
    have h5 := hQY Y hY
    have e1 : ((big N).filter fun B => t ∈ RB N B) = ∅ := filter_eq_empty_iff.2 fun B _ h => by
      obtain ⟨Y', h6, h7⟩ := key B h
      obtain rfl := huniq _ _ h5.1 h7
      exact h5.2 h6.2.2.1
    rw [e1, card_empty, zero_add, card_le_one]
    intro Z hZ Z' hZ'
    exact huniq _ _ (hQY Z (mem_filter.1 hZ).2).1 (hQY Z' (mem_filter.1 hZ').2).1
  · push Not at h4
    rw [filter_eq_empty_iff.2 fun Y _ => h4 Y, card_empty, add_zero, card_le_one]
    intro B hB C hC
    obtain ⟨hB, h1⟩ := mem_filter.1 hB
    obtain ⟨hC, h2⟩ := mem_filter.1 hC
    obtain ⟨Y, h5, h6⟩ := key B h1
    obtain ⟨Y', h7, h8⟩ := key C h2
    obtain rfl := huniq _ _ h6 h8
    by_contra hne
    have h9 : ∑ A ∈ ({B, C} : Finset (Finset N.P)), cT N A Y ≤ tt N Y :=
      sum_le_sum_of_subset (by intro Z hZ; simp only [mem_insert, mem_singleton] at hZ; rcases hZ with rfl | rfl <;> assumption)
    rw [sum_pair hne, h5.2.2.2, h7.2.2.2] at h9
    have h10 := part4 S N Y
    rw [h5.2.1, h5.2.2.1] at h10
    omega

lemma sum_ll : ∑ B ∈ big N, ll σ M (RB N B) + ∑ Y, ll σ M (QY N Y) ≤ 2 * M.card := by
  simp only [ll, ← mul_sum, ← mul_add]
  refine Nat.mul_le_mul_left 2 ?_
  simp only [card_filter]
  rw [sum_comm, sum_comm (s := (univ : Finset N.P)), ← sum_add_distrib, card_eq_sum_ones]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨t, ht⟩ := S.ex m hm
  refine le_trans ?_ (once S N t)
  rw [card_filter, card_filter]
  refine Nat.add_le_add (sum_le_sum fun B _ => ?_) (sum_le_sum fun Y _ => ?_)
  · by_cases h : ∀ t, m ∈ σ t → t ∈ RB N B
    · rw [ite_eq_left h, ite_eq_left (h t ht)]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  · by_cases h : ∀ t, m ∈ σ t → t ∈ QY N Y
    · rw [ite_eq_left h, ite_eq_left (h t ht)]
    · rw [ite_eq_right h]; exact Nat.zero_le _

lemma card_I3 (B : Finset N.P) : 3 * (I3 N B).card = ∑ Y ∈ B, cT N B Y := by
  simp only [cT]
  rw [sum_comm, I3, card_filter, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : In3 N B t
  · simp only [ite_eq_left h]
    exact (sum_ct S.card3 N t).symm.trans (sum_subset h.2 fun Y _ hY => ct_zero N hY)
  · simp [h]

lemma card_Qt (B : Finset N.P) : (Qt N B).card = (univ.filter fun Y => Oq N B Y).card := by
  rw [Qt, card_biUnion]
  · rw [card_eq_sum_ones]
    exact sum_congr rfl fun Y hY => by rw [card_qs, (mem_filter.1 hY).2.2.2.1]
  · intro Y _ Y' _ hne
    rw [Function.onFun, disjoint_left]
    intro t h h'
    have h := (mem_filter.1 h).2
    have h' := (mem_filter.1 h').2
    have h1 := sum_ct S.card3 N t
    have hY : Y ∈ im N t := (ct_pos N).1 (by omega)
    have hY' : Y' ∈ im N t := (ct_pos N).1 (by omega)
    have h2 : ∑ Z ∈ ({Y, Y'} : Finset N.P), ct N Z t ≤ ∑ Z ∈ im N t, ct N Z t :=
      sum_le_sum_of_subset (by
        intro Z hZ; simp only [mem_insert, mem_singleton] at hZ; rcases hZ with rfl | rfl <;> assumption)
    rw [sum_pair hne] at h2; omega

lemma card_RB (B : Finset N.P) : (RB N B).card = (I3 N B).card + (Qt N B).card := by
  refine card_union_of_disjoint (disjoint_left.2 fun t h h' => ?_)
  obtain ⟨Y, hY, h'⟩ := mem_biUnion.1 h'
  have := im_two N S.card3 (mem_filter.1 h').2
  have := (mem_filter.1 h).2.1
  omega

/-- the number of vertices of a part that are counted for a block -/
noncomputable def aa (B : Finset N.P) (Y : N.P) : ℕ := min (sz N Y) (cT N B Y)

lemma card_W (B : Finset N.P) : ((RB N B).biUnion σ).card ≤
    ∑ Y ∈ B, (if sz N Y = 1 then 1 else aa N B Y) + (Qt N B).card := by
  let A : N.P → Finset V := fun Y => if sz N Y = 1 ∨ Oq N B Y then univ.filter fun x => N.π x = Y else
    univ.filter fun x => N.π x = Y ∧ ∃ t, In3 N B t ∧ x ∈ σ t
  have hA : ∀ Y, (A Y).card ≤ if sz N Y = 1 then 1 else aa N B Y := fun Y => by
    by_cases h1 : sz N Y = 1
    · simp only [A, h1, true_or, ite_true]; exact (card_fb N Y).trans h1 |>.le
    · rw [ite_eq_right h1]
      by_cases h2 : Oq N B Y
      · simp only [A, h2, or_true, ite_true]
        rw [card_fb, aa, h2.2.2.2, h2.2.1]; rfl
      · simp only [A, h1, h2, or_self, ite_false]
        refine le_min (card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩) ?_
        have h3 : (univ.filter fun x => N.π x = Y ∧ ∃ t, In3 N B t ∧ x ∈ σ t) ⊆
            (I3 N B).biUnion fun t => (σ t).filter fun x => N.π x = Y := by
          intro x hx
          obtain ⟨-, hx, t, ht, hxt⟩ := mem_filter.1 hx
          exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩, mem_filter.2 ⟨hxt, hx⟩⟩
        refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
        rw [I3, sum_filter]; exact le_rfl
  have hsub : (RB N B).biUnion σ ⊆ B.biUnion A ∪
      (univ.filter fun Y => Oq N B Y).biUnion fun Y => (qs N Y).biUnion fun t => (σ t).filter fun x => N.π x ≠ Y := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := mem_biUnion.1 hx
    rcases mem_union.1 ht with ht | ht
    · have ht := (mem_filter.1 ht).2
      refine mem_union_left _ (mem_biUnion.2 ⟨N.π x, ht.2 ((mem_im N).2 ⟨x, hx, rfl⟩), ?_⟩)
      simp only [A]
      split_ifs
      · simp
      · exact mem_filter.2 ⟨mem_univ _, rfl, t, ht, hx⟩
    · obtain ⟨Y, hY, ht⟩ := mem_biUnion.1 ht
      by_cases hxY : N.π x = Y
      · refine mem_union_left _ (mem_biUnion.2 ⟨Y, (mem_filter.1 hY).2.1, ?_⟩)
        simp only [A, ite_eq_left (Or.inr (mem_filter.1 hY).2 : sz N Y = 1 ∨ Oq N B Y)]
        simp [hxY]
      · exact mem_union_right _ (mem_biUnion.2 ⟨Y, hY, mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hx, hxY⟩⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_biUnion_le.trans (sum_le_sum fun Y _ => hA Y)) (card_biUnion_le.trans ?_)))
  rw [card_Qt S N, card_eq_sum_ones]
  refine sum_le_sum fun Y hY => card_biUnion_le.trans ?_
  have e : ∀ t ∈ qs N Y, ((σ t).filter fun x => N.π x ≠ Y).card = 1 := fun t ht =>
    card_out S N (mem_filter.1 ht).2
  rw [sum_congr rfl e, ← card_eq_sum_ones, card_qs, (mem_filter.1 hY).2.2.2.1]

/-- What a part does for a block, compared with the bound for the cut. -/
lemma kappa {B : Finset N.P} (hB : B ∈ big N) (Y : N.P) :
    (sz N Y = 1 → gm N B Y = -cT N B Y ∧ cT N B Y ≤ 2) ∧
    (0 : ℚ) ≤ 2 + gm N B Y ∧ (cT N B Y ≤ 1 → (2 : ℚ) - cT N B Y ≤ 2 + gm N B Y) ∧
    (sz N Y ≠ 1 → ((2 : ℚ) * aa N B Y ≤ 2 + gm N B Y + cT N B Y + if Oq N B Y then 1 else 0) ∨
      (4 : ℚ) ≤ 2 + gm N B Y) := by
  have h1 := part4 S N Y
  have h0 : cT N B Y ≤ tt N Y := single_le_sum (f := fun B => cT N B Y) (fun _ _ => Nat.zero_le _) hB
  have h4 := sz_pos N Y
  have hc : (0 : ℚ) ≤ cT N B Y := by positivity
  by_cases hY : Y ∈ B
  swap
  · have hz : cT N B Y = 0 := cT_zero N hY
    have hg : gm N B Y = 0 := by simp [gm, hz]
    have ha : aa N B Y = 0 := by simp [aa, hz]
    rw [hg, ha, hz]
    exact ⟨fun _ => by simp, by norm_num, fun _ => by norm_num, fun _ => Or.inl (by split_ifs <;> norm_num)⟩
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h | h
  · have hT : cT N B Y ≤ 2 := by omega
    have hT' : (cT N B Y : ℚ) ≤ 2 := by exact_mod_cast hT
    have hg : gm N B Y = -cT N B Y := by simp [gm, h]
    rw [hg]
    exact ⟨fun _ => ⟨rfl, hT⟩, by linarith, fun _ => by linarith, fun h' => absurd h h'⟩
  · refine ⟨by omega, ?_⟩
    by_cases hq : cQ N Y = 1
    · have hg : gm N B Y = -cT N B Y / 2 := by simp [gm, h, hq]
      have hT : cT N B Y ≤ 2 := by omega
      rw [hg]
      rcases (by omega : cT N B Y = 0 ∨ cT N B Y = 1 ∨ cT N B Y = 2) with h5 | h5 | h5
      · simp [aa, h5]; split_ifs <;> norm_num
      · have : ¬ Oq N B Y := fun h => by have := h.2.2.2; omega
        simp [aa, h, h5, this]; norm_num
      · have : Oq N B Y := ⟨hY, h, hq, h5⟩
        simp [aa, h, h5, this]; norm_num
    · have hg : gm N B Y = 0 := by simp [gm, h, hq]
      have : ¬ Oq N B Y := fun h => hq h.2.2.1
      have h6 : 2 * aa N B Y ≤ 2 + cT N B Y := by unfold aa; omega
      have h6' : (2 * aa N B Y : ℚ) ≤ 2 + cT N B Y := by exact_mod_cast h6
      rw [hg, ite_eq_right this]
      exact ⟨by norm_num, fun _ => by linarith, fun _ => Or.inl (by linarith)⟩
  · refine ⟨by omega, ?_⟩
    have : ¬ Oq N B Y := fun h' => by have := h'.2.1; omega
    by_cases h5 : cT N B Y = 3
    · have hg : gm N B Y = 1 := by simp [gm, h, h5]
      rw [hg, h5]
      simp [aa, h, h5, this]; norm_num
    · have hg : gm N B Y = 0 := by simp [gm, h, h5]
      have h6 : 2 * aa N B Y ≤ 2 + cT N B Y := by unfold aa; omega
      have h6' : (2 * aa N B Y : ℚ) ≤ 2 + cT N B Y := by exact_mod_cast h6
      rw [hg, ite_eq_right this]
      exact ⟨by norm_num, fun _ => by linarith, fun _ => Or.inl (by linarith)⟩
  · refine ⟨by omega, ?_⟩
    have : ¬ Oq N B Y := fun h' => by have := h'.2.1; omega
    have hg : gm N B Y = cT N B Y / 2 := by
      simp [gm, show sz N Y ≠ 1 by omega, show sz N Y ≠ 2 by omega, show sz N Y ≠ 3 by omega]
    rw [hg, ite_eq_right this]
    refine ⟨by linarith, fun _ => by linarith, fun _ => ?_⟩
    rcases (by omega : cT N B Y ≤ 4 ∨ 4 ≤ cT N B Y) with h5 | h5
    · have h5' : (cT N B Y : ℚ) ≤ 4 := by exact_mod_cast h5
      have h6 : (aa N B Y : ℚ) ≤ cT N B Y := by exact_mod_cast Nat.min_le_right _ _
      left; linarith
    · have h5' : (4 : ℚ) ≤ cT N B Y := by exact_mod_cast h5
      right; linarith

/-- **Every block is paid.** -/
lemma pay4 {B : Finset N.P} (hB : B ∈ big N) :
    (2 : ℚ) * (B.card - wt B.card) ≤ ll σ M (RB N B) + ∑ Y ∈ B, (2 + gm N B Y) := by
  have hB3 := (mem_filter.1 hB).2
  have hk := kappa S N hB
  have hwt : (B.card : ℚ) - wt B.card ≤ 2 ∧ (B.card = 3 → (B.card : ℚ) - wt B.card ≤ 1) := by
    have h1 : B.card ≤ wt B.card + 2 := by unfold wt; omega
    have h1' : (B.card : ℚ) ≤ wt B.card + 2 := by exact_mod_cast h1
    refine ⟨by linarith, fun h => ?_⟩
    have h2 : B.card ≤ wt B.card + 1 := by rw [h]; decide
    have h2' : (B.card : ℚ) ≤ wt B.card + 1 := by exact_mod_cast h2
    linarith
  have hl : (0 : ℚ) ≤ ll σ M (RB N B) := by positivity
  have h3 := card_I3 S N B
  by_cases hbig : ∃ Y ∈ B, (4 : ℚ) ≤ 2 + gm N B Y
  · obtain ⟨Y, hY, h4⟩ := hbig
    have := single_le_sum (f := fun Y => 2 + gm N B Y) (fun Y _ => (hk Y).2.1) hY
    linarith
  push Not at hbig
  by_cases hR : 2 ≤ (RB N B).card
  · have h5 := S.cut _ hR
    have h6 := card_W S N B
    rw [card_RB S N] at h5
    have h7 : (Qt N B).card = ∑ Y ∈ B, if Oq N B Y then 1 else 0 := by
      rw [card_Qt S N, ← card_filter]
      congr 1; ext Y; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    have h8 : ∑ Y ∈ B, cT N B Y + 4 + ∑ Y ∈ B, (if Oq N B Y then 1 else 0) ≤
        2 * ∑ Y ∈ B, (if sz N Y = 1 then 1 else aa N B Y) + ll σ M (RB N B) := by omega
    have h8' : (∑ Y ∈ B, (cT N B Y : ℚ) + 4 + ∑ Y ∈ B, (if Oq N B Y then (1 : ℚ) else 0)) ≤
        2 * ∑ Y ∈ B, (if sz N Y = 1 then (1 : ℚ) else aa N B Y) + ll σ M (RB N B) := by exact_mod_cast h8
    have h9 : 2 * ∑ Y ∈ B, (if sz N Y = 1 then (1 : ℚ) else aa N B Y) ≤
        ∑ Y ∈ B, (2 + gm N B Y) + ∑ Y ∈ B, (cT N B Y : ℚ) + ∑ Y ∈ B, (if Oq N B Y then (1 : ℚ) else 0) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun Y hY => ?_
      by_cases h : sz N Y = 1
      · rw [ite_eq_left h, ((hk Y).1 h).1]
        split_ifs <;> linarith
      · rw [ite_eq_right h]
        rcases (hk Y).2.2.2 h with h' | h'
        · exact h'
        · exact absurd h' (not_le.2 (hbig Y hY))
    linarith [hwt.1]
  · have h5 : (I3 N B).card ≤ 1 := by have := card_RB S N B; omega
    have h6 : ∑ Y ∈ B, cT N B Y ≤ 3 := by omega
    have h7 : ∀ Y, cT N B Y ≤ 1 := fun Y => by
      refine le_trans ?_ h5
      rw [I3, card_filter, cT]
      refine sum_le_sum fun t _ => ?_
      split_ifs with h
      · by_cases hY : Y ∈ im N t
        · exact (ct_one S.card3 N hY h.1).le
        · rw [ct_zero N hY]; exact Nat.zero_le _
      · exact le_rfl
    have h8 : ∑ Y ∈ B, ((2 : ℚ) - cT N B Y) ≤ ∑ Y ∈ B, (2 + gm N B Y) :=
      sum_le_sum fun Y _ => (hk Y).2.2.1 (h7 Y)
    have h6' : ∑ Y ∈ B, (cT N B Y : ℚ) ≤ 3 := by exact_mod_cast h6
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h8
    rcases (by omega : B.card = 3 ∨ 4 ≤ B.card) with h9 | h9
    · have := hwt.2 h9
      have h9' : (B.card : ℚ) = 3 := by exact_mod_cast h9
      rw [h9'] at h8; linarith
    · have h9' : (4 : ℚ) ≤ B.card := by exact_mod_cast h9
      linarith [hwt.1]

include N in
lemma no_normal4 : False := by
  have h1 : ∑ B ∈ big N, ∑ Y ∈ B, (2 + gm N B Y) ≤ 2 * ∑ B ∈ big N, (B.card : ℚ) +
      ∑ Y, (2 * (sz N Y - 2 : ℚ) + cL N Y - cQ N Y + dY N Y + ll σ M (QY N Y)) := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, gm N B Y =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), gm N B Y := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    simp only [sum_add_distrib (f := fun _ => (2 : ℚ)), sum_const, nsmul_eq_mul]
    rw [sum_add_distrib, e1, ← sum_mul, mul_comm]
    exact add_le_add le_rfl (sum_le_sum fun Y _ => sum_gm S N Y)
  have h2 := sum_le_sum fun B hB => pay4 S N hB
  have h3 : ((∑ B ∈ big N, ll σ M (RB N B) + ∑ Y, ll σ M (QY N Y) : ℕ) : ℚ) ≤ (2 * M.card : ℕ) := by
    exact_mod_cast sum_ll S N
  have h4 : ((∑ Y, dY N Y + 3 * Fintype.card T : ℕ) : ℚ) = (2 * Fintype.card V : ℕ) := by
    exact_mod_cast sum_dY S N
  have h5 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by exact_mod_cast sum_l_le S.card3 N
  have h6 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
  have h7 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h8 : (2 * Fintype.card V + 2 * M.card : ℚ) ≤ 3 * Fintype.card T + 4 := by exact_mod_cast S.tot
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h2
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, h6] at h1
  push_cast at h3 h4
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at h1 h2
  linarith

omit N in
/-- **The tree.** -/
theorem Sys4.exists_forest (hodd : Odd (Fintype.card V)) :
    ∃ R : Finset T, IsForest σ R ∧ 2 * R.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity σ S.card3 hodd).resolve_right fun ⟨N⟩ => no_normal4 S N

end

end EvenFour
