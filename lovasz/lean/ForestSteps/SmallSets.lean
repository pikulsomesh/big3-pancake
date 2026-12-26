import HardCase.CorollaryL
import HardCase.Cuts

/-! Lemmas M and N of `lovasz/FOREST_STEPS.md`: sets with few crossing triples, for a set `Z` that is
invariant under a group `E` with at least `|Z|` elements. As in `HardCase`, a triple is counted once
for each of the six elements of its hexagon, so `m` is `3|D|` here. -/

open Finset HardCase HardCase.Pts
open Classical

namespace ForestSteps

universe u
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- `f(B)`: the triples that meet both `B` and the rest of the points outside `Z`. -/
noncomputable def cut (a b : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z).card

lemma z2_iff {Z B : Finset (G ⧸ D)} : Z2 a b D Z B ↔ 3 * Nat.card D ≤ cut a b D Z B := Iff.rfl

section
variable (H : Pts a b c D) {Z : Finset (G ⧸ D)} (h1 : Z1 a b D Z)
include H h1

/-- **Lemma M.** `f(B) ≥ m` if `1 ≤ |B| ≤ d/2`. -/
theorem lemma_M {B : Finset (G ⧸ D)} (hBZ : Disjoint B Z) (hB : B.Nonempty)
    (hd : 2 * B.card ≤ (nbrs a D).ncard) : 3 * Nat.card D ≤ cut a b D Z B := by
  set M := 3 * Nat.card D with hM
  set d := (nbrs a D).ncard
  have hn : 0 < B.card := card_pos.2 hB
  -- triples at the points of `B`
  have e1 : B.card * M = ∑ g : G, ((tri a b D g).filter fun p => p ∈ B).card := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun p _ => H.deg_eq p]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, ← card_filter]
    congr 1; ext p; simp [and_comm]
  have e2 : ∑ p ∈ B, ∑ q ∈ B.erase p, cod a b D p q =
      ∑ g : G, ((tri a b D g).filter fun p => p ∈ B).offDiag.card := by
    have : ∑ p ∈ B, ∑ q ∈ B.erase p, cod a b D p q = ∑ x ∈ B.offDiag, cod a b D x.1 x.2 := by
      rw [← sum_finset_product' B.offDiag B (fun p => B.erase p)]
      rintro ⟨p, q⟩
      simp only [mem_offDiag, mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.2.symm, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1.symm⟩⟩
    rw [this]
    simp only [cod, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter]
    congr 1; ext ⟨p, q⟩
    simp only [mem_filter, mem_offDiag]; tauto
  -- a triple that is not counted in `f(B)` has at least two points in `B`
  have e3 : B.card * M ≤ cut a b D Z B + ∑ p ∈ B, ∑ q ∈ B.erase p, cod a b D p q := by
    rw [e1, e2, cut, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [offDiag_card]
    have h3 := H.tri_card g
    have h4 := h1 g
    have h5 : ∃ i, i = ((tri a b D g).filter fun p => p ∈ B).card := ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := h5
    rw [← hi]
    have hi3 : i ≤ 3 := by rw [hi, ← h3]; exact card_filter_le _ _
    split_ifs with hc
    · interval_cases i <;> norm_num
    · have : i ≠ 1 := by
        rintro rfl
        have hsub : ∀ p ∈ tri a b D g, p ∉ B → p ∈ Z := fun p hp hpB => by
          by_contra hpZ
          obtain ⟨q, hq⟩ := card_pos.1 (hi ▸ Nat.one_pos)
          exact hc ⟨⟨q, (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩, p, hp, hpB, hpZ⟩
        have e : (tri a b D g).filter (fun p => p ∈ Z) = (tri a b D g).filter fun p => ¬ p ∈ B :=
          filter_congr fun p hp => ⟨fun h h' => disjoint_left.1 hBZ h' h, hsub p hp⟩
        have := card_filter_add_card_filter_not (s := tri a b D g) (fun p => p ∈ B)
        rw [e] at h4; omega
      clear hi hc e1 e2
      interval_cases i
      · norm_num
      · exact absurd rfl this
      · norm_num
      · norm_num
  have e4 : d * ∑ p ∈ B, ∑ q ∈ B.erase p, cod a b D p q ≤ B.card * ((B.card - 1) * (2 * M)) := by
    rw [mul_sum, ← smul_eq_mul (a := B.card), ← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [mul_sum, ← card_erase_of_mem hp, ← smul_eq_mul (a := (B.erase p).card), ← sum_const]
    exact sum_le_sum fun q hq => H.codeg_le p q (ne_of_mem_erase hq).symm
  obtain ⟨n, hn'⟩ : ∃ n, B.card = n + 1 := ⟨B.card - 1, by omega⟩
  rw [hn'] at e3 e4 hd
  rw [Nat.add_sub_cancel] at e4
  have hd0 : 0 < d := by omega
  refine Nat.le_of_mul_le_mul_left (?_ : d * M ≤ d * cut a b D Z B) hd0
  have e5 := Nat.mul_le_mul_left d e3
  rw [mul_add] at e5
  obtain ⟨r, hr⟩ : ∃ r, d = 2 * (n + 1) + r := ⟨d - 2 * (n + 1), by omega⟩
  have e6 : d * M + (n + 1) * (n * (2 * M)) ≤ d * ((n + 1) * M) := by
    rw [hr]; nlinarith [Nat.zero_le (n * r * M)]
  omega

omit h1 in
/-- A point is on `6m` flags, so a set is met by at most `6m` flags for each point. -/
lemma meet_le (S : Finset (G ⧸ D)) :
    (univ.filter fun g => ∃ p ∈ tri a b D g, p ∈ S).card ≤ S.card * (3 * Nat.card D) := by
  have : (univ.filter fun g => ∃ p ∈ tri a b D g, p ∈ S) ⊆
      S.biUnion fun p => univ.filter fun g => p ∈ tri a b D g := by
    intro g hg
    obtain ⟨p, hp, hpS⟩ := (mem_filter.1 hg).2
    exact mem_biUnion.2 ⟨p, hpS, mem_filter.2 ⟨mem_univ _, hp⟩⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun p _ => H.deg_eq p, sum_const, smul_eq_mul]

end

/-! ### The function `f` is symmetric, submodular and invariant -/

lemma cut_compl (Z B : Finset (G ⧸ D)) (hBZ : Disjoint B Z) :
    cut a b D Z (univ \ (B ∪ Z)) = cut a b D Z B := by
  unfold cut
  congr 1; ext g
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_union, not_or, not_and_or, not_not]
  constructor
  · rintro ⟨h, p, hp, h1 | h1, h2⟩
    · exact ⟨⟨p, hp, h1⟩, h⟩
    · exact absurd h1 h2
  · rintro ⟨⟨p, hp, h1⟩, h⟩
    exact ⟨h, p, hp, Or.inl h1, disjoint_left.1 hBZ h1⟩

lemma cut_union (Z A B : Finset (G ⧸ D)) :
    cut a b D Z (A ∩ B) + cut a b D Z (A ∪ B) ≤ cut a b D Z A + cut a b D Z B := by
  unfold cut
  simp only [card_filter, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  generalize tri a b D g = s
  have le1 : ∀ {p q r t : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable t],
      (p → r ∨ t) → (q → r ∨ t) → (p → q → r ∧ t) →
      (if p then 1 else 0) + (if q then 1 else 0) ≤ (if r then 1 else 0) + if t then 1 else 0 := by
    intro p q r t _ _ _ _ h1 h2 h3
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases ht : t <;> simp_all
  refine le1 ?_ ?_ ?_
  · rintro ⟨⟨p, hp, hpA⟩, q, hq, hqA, hqZ⟩
    rw [mem_inter] at hpA hqA
    by_cases h : q ∈ A
    · exact Or.inr ⟨⟨p, hp, hpA.2⟩, q, hq, fun h' => hqA ⟨h, h'⟩, hqZ⟩
    · exact Or.inl ⟨⟨p, hp, hpA.1⟩, q, hq, h, hqZ⟩
  · rintro ⟨⟨p, hp, hpA⟩, q, hq, hqA, hqZ⟩
    rw [mem_union, not_or] at hqA
    rcases mem_union.1 hpA with h | h
    · exact Or.inl ⟨⟨p, hp, h⟩, q, hq, hqA.1, hqZ⟩
    · exact Or.inr ⟨⟨p, hp, h⟩, q, hq, hqA.2, hqZ⟩
  · rintro ⟨⟨p, hp, hpA⟩, -⟩ ⟨-, q, hq, hqA, hqZ⟩
    rw [mem_inter] at hpA
    rw [mem_union, not_or] at hqA
    exact ⟨⟨⟨p, hp, hpA.1⟩, q, hq, hqA.1, hqZ⟩, ⟨p, hp, hpA.2⟩, q, hq, hqA.2, hqZ⟩

/-- The translate of a set of points. -/
noncomputable def tr (x : G) (B : Finset (G ⧸ D)) : Finset (G ⧸ D) := B.image fun p => x • p

lemma mem_tr {x : G} {B : Finset (G ⧸ D)} {p : G ⧸ D} : x • p ∈ tr x B ↔ p ∈ B := by
  unfold tr
  rw [mem_image]
  exact ⟨fun ⟨q, hq, h⟩ => smul_left_cancel x h ▸ hq, fun h => ⟨p, h, rfl⟩⟩

lemma tr_card (x : G) (B : Finset (G ⧸ D)) : (tr x B).card = B.card :=
  card_image_of_injective _ (MulAction.injective x)

lemma tr_mul (x y : G) (B : Finset (G ⧸ D)) : tr x (tr y B) = tr (x * y) B := by
  unfold tr; rw [image_image]; congr 1; funext p; exact (mul_smul x y p).symm

lemma tr_one (B : Finset (G ⧸ D)) : tr 1 B = B := by
  unfold tr; simp

/-- Counting triples is invariant. -/
lemma count_tr (x : G) (Q Q' : G ⧸ D → Prop) (h : ∀ p, Q' (x • p) ↔ Q p) (R R' : G ⧸ D → Prop)
    (h' : ∀ p, R' (x • p) ↔ R p) (S S' : G ⧸ D → Prop) (h'' : ∀ p, S' (x • p) ↔ S p) :
    (univ.filter fun g => (∃ p ∈ tri a b D g, Q' p) ∧ (∃ p ∈ tri a b D g, R' p) ∧
      ∀ p ∈ tri a b D g, S' p).card =
    (univ.filter fun g => (∃ p ∈ tri a b D g, Q p) ∧ (∃ p ∈ tri a b D g, R p) ∧
      ∀ p ∈ tri a b D g, S p).card := by
  have ex : ∀ (g : G) (T T' : G ⧸ D → Prop), (∀ p, T' (x • p) ↔ T p) →
      ((∃ p ∈ tri a b D (x * g), T' p) ↔ ∃ p ∈ tri a b D g, T p) := by
    intro g T T' hT
    constructor
    · rintro ⟨p, hp, h⟩
      refine ⟨x⁻¹ • p, ?_, ?_⟩
      · rw [← Pts.mem_tri_smul x, smul_inv_smul]; exact hp
      · rw [← hT, smul_inv_smul]; exact h
    · rintro ⟨p, hp, h⟩
      exact ⟨x • p, (Pts.mem_tri_smul x g p).2 hp, (hT p).2 h⟩
  symm
  refine card_bij (fun g _ => x * g) (fun g hg => ?_) (fun _ _ _ _ h => mul_left_cancel h)
    (fun g hg => ⟨x⁻¹ * g, ?_, by simp⟩)
  · simp only [mem_filter, mem_univ, true_and] at hg ⊢
    refine ⟨(ex g Q Q' h).2 hg.1, (ex g R R' h').2 hg.2.1, fun p hp => ?_⟩
    by_contra hc
    obtain ⟨q, hq, hq'⟩ := (ex g (fun p => ¬ S p) (fun p => ¬ S' p) fun p => not_congr (h'' p)).1
      ⟨p, hp, hc⟩
    exact hq' (hg.2.2 q hq)
  · simp only [mem_filter, mem_univ, true_and] at hg ⊢
    have e : g = x * (x⁻¹ * g) := by simp
    rw [e] at hg
    refine ⟨(ex _ Q Q' h).1 hg.1, (ex _ R R' h').1 hg.2.1, fun p hp => ?_⟩
    exact (h'' p).1 (hg.2.2 _ ((Pts.mem_tri_smul x _ p).2 hp))

lemma cut_tr {Z : Finset (G ⧸ D)} {x : G} (hx : tr x Z = Z) (B : Finset (G ⧸ D)) :
    cut a b D Z (tr x B) = cut a b D Z B := by
  have hZ : ∀ p, x • p ∈ Z ↔ p ∈ Z := fun p => by
    conv_lhs => rw [← hx]
    exact mem_tr
  have := count_tr (a := a) (b := b) x (fun p => p ∈ B) (fun p => p ∈ tr x B) (fun p => mem_tr)
    (fun p => p ∉ B ∧ p ∉ Z) (fun p => p ∉ tr x B ∧ p ∉ Z)
    (fun p => and_congr (not_congr mem_tr) (not_congr (hZ p))) (fun _ => True) (fun _ => True)
    (fun _ => Iff.rfl)
  simpa only [cut, implies_true, and_true] using this

/-- The triples with all points in `B ∪ Z`, some in `B` and some in `Z`. -/
noncomputable def side (a b : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ B) ∧ (∃ p ∈ tri a b D g, p ∈ Z) ∧
    ∀ p ∈ tri a b D g, p ∈ B ∨ p ∈ Z

lemma side_tr {Z : Finset (G ⧸ D)} {x : G} (hx : tr x Z = Z) (B : Finset (G ⧸ D)) :
    (side a b D Z (tr x B)).card = (side a b D Z B).card := by
  have hZ : ∀ p, x • p ∈ Z ↔ p ∈ Z := fun p => by
    conv_lhs => rw [← hx]
    exact mem_tr
  have := count_tr (a := a) (b := b) (D := D) x (fun p => p ∈ B) (fun p => p ∈ tr x B) (fun p => mem_tr)
    (fun p => p ∈ Z) (fun p => p ∈ Z) hZ (fun p => p ∈ B ∨ p ∈ Z) (fun p => p ∈ tr x B ∨ p ∈ Z)
    (fun p => or_congr mem_tr (hZ p))
  unfold side
  convert this

lemma cr_le {Z B : Finset (G ⧸ D)} (hBZ : Disjoint B Z) :
    cr a b D B ≤ cut a b D Z B + (side a b D Z B).card := by
  unfold cr cut side
  rw [← card_union_add_card_inter]
  refine le_trans (card_le_card fun g hg => ?_) (Nat.le_add_right _ _)
  simp only [mem_union, mem_filter, mem_univ, true_and] at hg ⊢
  obtain ⟨h1, p, hp, hpB⟩ := hg
  by_cases h : ∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z
  · exact Or.inl ⟨h1, h⟩
  · push Not at h
    exact Or.inr ⟨h1, ⟨p, hp, h p hp hpB⟩, fun q hq => or_iff_not_imp_left.2 (h q hq)⟩

/-- The elements of `E` that map `B` to itself. -/
def stab (E : Subgroup G) (B : Finset (G ⧸ D)) : Subgroup G where
  carrier := {x | x ∈ E ∧ tr x B = B}
  mul_mem' := fun {x y} hx hy => ⟨E.mul_mem hx.1 hy.1, by rw [← tr_mul, hy.2, hx.2]⟩
  one_mem' := ⟨E.one_mem, tr_one B⟩
  inv_mem' := fun {x} hx => ⟨E.inv_mem hx.1, by
    conv_lhs => rw [← hx.2]
    rw [tr_mul, inv_mul_cancel, tr_one]⟩

section
variable (H : Pts a b c D) {Z : Finset (G ⧸ D)} (h1 : Z1 a b D Z) (E : Subgroup G)
  (hE : ∀ x ∈ E, tr x Z = Z) (hZE : Z.card ≤ Nat.card E)

/-- Sets that are candidates for (Z2). -/
def Cand (Z B : Finset (G ⧸ D)) : Prop := Disjoint B Z ∧ B.Nonempty ∧ ∃ p, p ∉ B ∧ p ∉ Z

/-- A smallest set among those where `f` is least. -/
structure Least (a b : G) (Z B : Finset (G ⧸ D)) : Prop where
  cand : Cand Z B
  min : ∀ C, Cand Z C → cut a b D Z B ≤ cut a b D Z C
  small : ∀ C, Cand Z C → cut a b D Z C = cut a b D Z B → B.card ≤ C.card

lemma exists_least {C : Finset (G ⧸ D)} (hC : Cand Z C) : ∃ B, Least a b Z B := by
  let 𝓕 : Finset (Finset (G ⧸ D)) := univ.filter fun B => Cand Z B
  obtain ⟨B₀, hB₀, h0⟩ := exists_min_image 𝓕 (fun B => cut a b D Z B) ⟨C, by simp [𝓕, hC]⟩
  let 𝓖 := 𝓕.filter fun B => cut a b D Z B = cut a b D Z B₀
  obtain ⟨B, hB, h2⟩ := exists_min_image 𝓖 (fun B => B.card) ⟨B₀, by simp [𝓖, hB₀]⟩
  have hB' := mem_filter.1 hB
  have m : ∀ C, C ∈ 𝓕 ↔ Cand Z C := fun C => by simp [𝓕]
  refine ⟨B, (m _).1 hB'.1, fun C hC => by rw [hB'.2]; exact h0 C ((m _).2 hC), fun C hC h => ?_⟩
  exact h2 C (mem_filter.2 ⟨(m _).2 hC, by rw [h, hB'.2]⟩)

lemma Least.half {B : Finset (G ⧸ D)} (hB : Least a b Z B) : 2 * B.card + Z.card ≤ Fintype.card (G ⧸ D) := by
  obtain ⟨⟨d, ⟨p, hp⟩, q, hq, hqZ⟩, -, h3⟩ := hB
  have hc : Cand Z (univ \ (B ∪ Z)) := by
    refine ⟨disjoint_left.2 fun x hx hxZ => ?_, ⟨q, ?_⟩, p, ?_, disjoint_left.1 d hp⟩
    · simp only [mem_sdiff, mem_union, not_or] at hx; exact hx.2.2 hxZ
    · simp [hq, hqZ]
    · simp [hp]
  have := h3 _ hc (cut_compl Z B d)
  rw [card_univ_diff, card_union_of_disjoint d] at this
  have h5 : (B ∪ Z).card ≤ Fintype.card (G ⧸ D) := card_le_univ _
  rw [card_union_of_disjoint d] at h5
  have : 0 < B.card := card_pos.2 ⟨p, hp⟩
  omega

include hE in
/-- **Lemma N, first part**: the translates of `B` under `E` are equal or disjoint. -/
theorem lemma_N1 {B : Finset (G ⧸ D)} (hB : Least a b Z B) {x : G} (hx : x ∈ E) :
    tr x B = B ∨ Disjoint (tr x B) B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hnd⟩ := hcon
  have hhalf := hB.half
  obtain ⟨⟨d, hBne, -⟩, h2, h3⟩ := hB
  have hdx : Disjoint (tr x B) Z := by
    rw [← hE x hx]
    exact (disjoint_image (MulAction.injective x)).2 d
  obtain ⟨p, hp, hpB⟩ := not_disjoint_iff.1 hnd
  have hcard := card_union_add_card_inter (tr x B) B
  have hi : 0 < (tr x B ∩ B).card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hpB⟩⟩
  have hlt : (tr x B ∩ B).card < B.card := by
    refine lt_of_le_of_ne (card_le_card inter_subset_right) fun h => hne ?_
    have e : tr x B ∩ B = B := eq_of_subset_of_card_le inter_subset_right h.ge
    exact (eq_of_subset_of_card_le (fun q hq => (mem_inter.1 (e.symm ▸ hq)).1) (tr_card x B).le).symm
  rw [tr_card] at hcard
  have hdu : Disjoint (tr x B ∪ B) Z := disjoint_union_left.2 ⟨hdx, d⟩
  -- the union is not everything
  obtain ⟨q, hq⟩ : ∃ q, q ∉ (tr x B ∪ B) ∪ Z := by
    by_contra h; push Not at h
    have : ((tr x B ∪ B) ∪ Z).card = Fintype.card (G ⧸ D) := by
      rw [eq_univ_iff_forall.2 h, card_univ]
    rw [card_union_of_disjoint hdu] at this
    omega
  rw [mem_union, not_or] at hq
  have c1 : Cand Z (tr x B ∪ B) := ⟨hdu, ⟨p, mem_union_right _ hpB⟩, q, hq.1, hq.2⟩
  have c2 : Cand Z (tr x B ∩ B) := ⟨disjoint_of_subset_left inter_subset_right d,
    ⟨p, mem_inter.2 ⟨hp, hpB⟩⟩, q, fun h => hq.1 (mem_union_right _ (mem_inter.1 h).2), hq.2⟩
  have h4 := cut_union (a := a) (b := b) Z (tr x B) B
  rw [cut_tr (hE x hx)] at h4
  have h5 := h2 _ c1
  have h6 := h2 _ c2
  have := h3 _ c2 (by omega)
  omega

include H hE hZE in
/-- The triples of `side` are shared among the translates. -/
lemma side_le {B : Finset (G ⧸ D)} (hB : Least a b Z B) :
    (side a b D Z B).card ≤ Nat.card (stab E B) * (3 * Nat.card D) := by
  let O : Finset (Finset (G ⧸ D)) := (univ : Finset E).image fun x : E => tr (x : G) B
  -- `|O| · s = |E|`
  have hO : Nat.card E = O.card * Nat.card (stab E B) := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    rw [card_eq_sum_card_image (fun x : E => tr (x : G) B) univ]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨y, -, rfl⟩ := mem_image.1 hC
    rw [Nat.card_eq_fintype_card, ← card_univ]
    refine (card_bij (fun (s : stab E B) _ => (⟨y * s, E.mul_mem y.2 s.2.1⟩ : E)) ?_ ?_ ?_).symm
    · intro s _
      simp only [mem_filter, mem_univ, true_and]
      rw [← tr_mul, s.2.2]
    · intro s _ t _ h
      exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
    · intro z hz
      have hz := (mem_filter.1 hz).2
      refine ⟨⟨(y : G)⁻¹ * z, E.mul_mem (E.inv_mem y.2) z.2, ?_⟩, mem_univ _, Subtype.ext (by simp)⟩
      rw [← tr_mul, hz, tr_mul, inv_mul_cancel, tr_one]
  have hsum : O.card * (side a b D Z B).card ≤ Z.card * (3 * Nat.card D) := by
    refine le_trans ?_ (meet_le H Z)
    have hdisj : ∀ C ∈ O, ∀ C' ∈ O, C ≠ C' → Disjoint (side a b D Z C) (side a b D Z C') := by
      intro C hC C' hC' hne
      obtain ⟨y, -, rfl⟩ := mem_image.1 hC
      obtain ⟨z, -, rfl⟩ := mem_image.1 hC'
      -- the two translates are disjoint
      have hd : Disjoint (tr (y : G) B) (tr (z : G) B) := by
        rcases lemma_N1 E hE hB (E.mul_mem (E.inv_mem z.2) y.2) with h | h
        · exfalso; apply hne
          have := congrArg (tr (z : G)) h
          rwa [tr_mul, mul_inv_cancel_left] at this
        · have := (disjoint_image (MulAction.injective (z : G))).2 h
          change Disjoint (tr (z : G) (tr _ B)) (tr (z : G) B) at this
          rwa [tr_mul, mul_inv_cancel_left] at this
      have hdZ : Disjoint (tr (y : G) B) Z := by
        rw [← hE y y.2]; exact (disjoint_image (MulAction.injective (y : G))).2 hB.cand.1
      refine disjoint_left.2 fun g hg hg' => ?_
      obtain ⟨-, ⟨p, hp, hpC⟩, -, -⟩ := mem_filter.1 hg
      obtain ⟨-, -, -, h⟩ := mem_filter.1 hg'
      rcases h p hp with h | h
      · exact disjoint_left.1 hd hpC h
      · exact disjoint_left.1 hdZ hpC h
    have : ∑ C ∈ O, (side a b D Z C).card = O.card * (side a b D Z B).card := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun C hC => ?_
      obtain ⟨y, -, rfl⟩ := mem_image.1 hC
      exact side_tr (hE y y.2) B
    rw [← this, ← card_biUnion hdisj]
    refine card_le_card fun g hg => ?_
    obtain ⟨C, -, hg⟩ := mem_biUnion.1 hg
    obtain ⟨-, -, h, -⟩ := mem_filter.1 hg
    exact mem_filter.2 ⟨mem_univ _, h⟩
  have hO0 : 0 < O.card := by
    have : 0 < Nat.card E := Nat.card_pos
    rw [hO] at this; exact Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at this; omega
  refine Nat.le_of_mul_le_mul_left (hsum.trans ?_) hO0
  rw [← mul_assoc O.card, ← hO]
  exact Nat.mul_le_mul_right _ hZE

include H h1 hE hZE in
/-- **Lemma N, second part**: if (Z2) fails, the stabiliser of `B` in `E` has order
`s > 2d/9 - 1`. -/
theorem lemma_N2 {B : Finset (G ⧸ D)} (hB : Least a b Z B)
    (hf : cut a b D Z B < 3 * Nat.card D) :
    2 * (nbrs a D).ncard < 9 * (Nat.card (stab E B) + 1) := by
  have hbig : (nbrs a D).ncard < 2 * B.card := by
    by_contra h
    exact absurd (lemma_M H h1 hB.cand.1 hB.cand.2.1 (not_lt.1 h)) (not_le.2 hf)
  have hhalf := hB.half
  have hc : B.card + Bᶜ.card = Fintype.card (G ⧸ D) := card_add_card_compl B
  rcases Nat.eq_zero_or_pos (nbrs a D).ncard with h0 | h0
  · omega
  have h2 := H.cut_ninth h0 B (by omega) (by omega)
  have h3 := cr_le (a := a) (b := b) hB.cand.1
  have h4 := side_le H E hE hZE hB
  set M := 3 * Nat.card D
  have hM : 0 < M := by have : 0 < Nat.card D := Nat.card_pos; omega
  refine Nat.lt_of_mul_lt_mul_right (a := M) ?_
  calc 2 * (nbrs a D).ncard * M ≤ 9 * cr a b D B := h2
    _ < 9 * (Nat.card (stab E B) + 1) * M := by
      rw [mul_assoc, add_mul, one_mul]; omega

include H h1 hE hZE in
/-- The Corollary of section 2 for a set `Z` that is invariant under `E`: (Z2) holds if
`|E| ≤ 2d/9 - 1`. -/
theorem z2_of_small (hd : 9 * (Nat.card E + 1) ≤ 2 * (nbrs a D).ncard) (C : Finset (G ⧸ D))
    (hC : Cand Z C) : Z2 a b D Z C := by
  obtain ⟨B, hB⟩ := exists_least (a := a) (b := b) hC
  rw [z2_iff]
  by_contra hcon
  have h2 := lemma_N2 H h1 E hE hZE hB (lt_of_le_of_lt (hB.min C hC) (not_le.1 hcon))
  have h3 : Nat.card (stab E B) ≤ Nat.card E :=
    Nat.card_le_card_of_injective (fun x : stab E B => (⟨x.1, x.2.1⟩ : E)) fun x y h =>
      Subtype.ext (Subtype.mk.inj h)
  omega

end

end ForestSteps
