import HardCase.Account

/-! Counting lemmas for the Contraction Lemma of `lovasz/CYCLES.md`: an abstract system of triples
in which two points lie on at most one common triple and one point `s` stands for the contracted
set. Every triple is counted six times, once for each element of its hexagon. -/

namespace PathTheorem

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

/-- the number of triples through `x` and `s` -/
noncomputable def zc {V T : Type u} [Fintype T] (τ : T → Finset V) (s x : V) : ℕ :=
  (univ.filter fun t => x ∈ τ t ∧ s ∈ τ t).card

/-- the number of triples that cross `A` -/
noncomputable def kcr {V T : Type u} [Fintype T] (τ : T → Finset V) (A : Finset V) : ℕ :=
  (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

/-- The contracted system. `m = |bc|`, `l` is the number of contracted points, `bl x` counts the
triples lost at `x` because they had two contracted points. Counts of triples are six times too
large throughout. -/
structure CSys {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (s : V) (m l : ℕ)
    (bl : V → ℕ) : Prop where
  card3 : ∀ t, (τ t).card = 3
  odd : Odd (Fintype.card V)
  hm : 18 ≤ m
  hl : 2 ≤ l
  hlm : 2 * l ≤ m
  hv : 2 * m + 2 ≤ Fintype.card V + l
  deg : ∀ x, x ≠ s → (univ.filter fun t => x ∈ τ t).card + bl x = 6 * m
  codeg : ∀ x y, x ≠ s → y ≠ s → x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 6
  zx : ∀ x, x ≠ s → zc τ s x + 2 * bl x ≤ 6 * l
  zsum : ∀ A : Finset V, s ∉ A → ∑ x ∈ A, (zc τ s x + 2 * bl x) ≤ 12 * (m * l)
  blsum : ∀ A : Finset V, s ∉ A → ∑ x ∈ A, bl x + 3 * l ≤ 3 * (l * l)
  c1 : ∀ A : Finset V, s ∉ A →
    6 * (m * A.card) + 3 * A.card ≤ kcr τ A + ∑ x ∈ A, bl x + 3 * (A.card * A.card)
  c2 : ∀ A : Finset V, s ∉ A → 2 * m ≤ 3 * A.card → 2 * m + 3 * A.card + 3 ≤ 3 * (Fintype.card V + l) →
    8 * (m * m) ≤ 3 * (kcr τ A + ∑ x ∈ A, bl x)
  c3 : ∀ A : Finset V, s ∉ A → 12 * (l * m) + 6 * l + 6 * (l * A.card) + 6 * l ≤
    ∑ x ∈ A, (zc τ s x + 2 * bl x) + 6 * (l * (Fintype.card V + l))

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V}
  (h3 : ∀ t, (τ t).card = 3) (N : Normal τ)

/-- the points of the parts in `S` -/
noncomputable def pts (S : Finset N.P) : Finset V := univ.filter fun x => N.π x ∈ S

lemma mem_pts {S : Finset N.P} {x : V} : x ∈ pts N S ↔ N.π x ∈ S := by simp [pts]

lemma sum_ct_pts (S : Finset N.P) (t : T) :
    ∑ Y ∈ S, ct N Y t = ((τ t).filter fun x => x ∈ pts N S).card := by
  rw [card_eq_sum_card_fiberwise (f := N.π) (t := S)
    (fun x hx => (mem_pts N).1 (mem_filter.1 (mem_coe.1 hx)).2)]
  refine sum_congr rfl fun Y hY => ?_
  rw [ct, filter_filter]
  congr 1; ext x
  simp only [mem_filter, mem_pts]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hY, h2⟩
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

lemma card_pts (S : Finset N.P) : (pts N S).card = ∑ Y ∈ S, sz N Y := by
  rw [card_eq_sum_card_fiberwise (f := N.π) (t := S)
    (fun x hx => (mem_pts N).1 (mem_coe.1 hx))]
  refine sum_congr rfl fun Y hY => ?_
  rw [sz, pts, filter_filter]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h2⟩; exact h2
  · rintro h2; exact ⟨h2 ▸ hY, h2⟩

lemma sum_zc (A : Finset V) :
    ∑ x ∈ A, zc τ s x = ∑ t, if s ∈ τ t then ((τ t).filter fun x => x ∈ A).card else 0 := by
  simp only [zc, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : s ∈ τ t
  · simp only [h, and_true, ite_true]
    rw [← sum_filter, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x; simp [and_comm]
  · simp [h]

include h3 in
/-- The cut around the parts `S` of a block. -/
lemma cutS {B S : Finset N.P} (hs : N.π s ∉ S) :
    2 * kcr τ (pts N S) ≤ 2 * cC N B S + 2 * ∑ Y ∈ (B \ S).erase (N.π s), cT N B Y +
      2 * cS N s B + ∑ x ∈ pts N S, zc τ s x := by
  have h1 : ∑ Y ∈ (B \ S).erase (N.π s), cT N B Y =
    ∑ t, ∑ Y ∈ (B \ S).erase (N.π s), if In3 N B t then ct N Y t else 0 := sum_comm
  rw [h1, sum_zc, kcr, cC, cS, card_filter, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ pts N S) ∧ ∃ x ∈ τ t, x ∉ pts N S
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS⟩ := h
  rw [mem_pts] at hxS hyS
  by_cases h2 : In3 N B t
  swap
  · have := one_le_sum N hx hxS
    simp only [ite_eq_right h2]; omega
  have hin : ∀ w ∈ τ t, N.π w ∈ B := fun w hw => h2.2 ((mem_im N).2 ⟨w, hw, rfl⟩)
  by_cases h4 : ∃ w ∈ τ t, N.π w ∈ (B \ S).erase (N.π s)
  · obtain ⟨w, hw, hw'⟩ := h4
    have := one_le_sum N hw hw'
    simp only [ite_eq_left h2]; omega
  push Not at h4
  have h5 : ∀ w ∈ τ t, N.π w ∈ S ∨ N.π w = N.π s := by
    intro w hw
    by_contra hcon
    push Not at hcon
    exact h4 w hw (mem_erase.2 ⟨hcon.2, mem_sdiff.2 ⟨hin w hw, hcon.1⟩⟩)
  by_cases hys : y = s
  · subst hys
    have h6 : (τ t).erase y ⊆ (τ t).filter fun x => x ∈ pts N S := by
      intro w hw
      obtain ⟨hne, hw⟩ := mem_erase.1 hw
      refine mem_filter.2 ⟨hw, (mem_pts N).2 ((h5 w hw).resolve_right fun h7 => ?_)⟩
      have h8 := ct_one h3 N ((mem_im N).2 ⟨y, hy, rfl⟩) h2.1
      have h9 : 1 < ct N (N.π y) t :=
        one_lt_card.2 ⟨w, mem_filter.2 ⟨hw, h7⟩, y, mem_filter.2 ⟨hy, rfl⟩, hne⟩
      omega
    have h7 := card_le_card h6
    rw [card_erase_of_mem hy, h3] at h7
    rw [ite_eq_left hy]; omega
  · have : In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s :=
      ⟨h2, y, hy, (h5 y hy).resolve_left hyS, hys⟩
    rw [ite_eq_left this]; omega

/-- In a block without the special part, no triple through `s` is a triple of the block. -/
lemma z_le_C {B S : Finset N.P} (hs : N.π s ∉ B) :
    ∑ x ∈ pts N S, zc τ s x ≤ cC N B S := by
  rw [sum_zc, cC]
  refine sum_le_sum fun t _ => ?_
  by_cases h : s ∈ τ t
  · have : ¬ In3 N B t := fun h' => hs (h'.2 ((mem_im N).2 ⟨s, h, rfl⟩))
    rw [ite_eq_left h, ite_eq_right this, sum_ct_pts]
  · rw [ite_eq_right h]; exact Nat.zero_le _

lemma cS_zero {B : Finset N.P} (hs : N.π s ∉ B) : cS N s B = 0 :=
  sum_eq_zero fun t _ => ite_eq_right fun ⟨h, x, hx, h1, _⟩ =>
    hs (h1 ▸ h.2 ((mem_im N).2 ⟨x, hx, rfl⟩))

/-- Triples with two points in `A`. -/
lemma pairs_le_of {A : Finset V} (hco : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 6) :
    (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ A).card).card + 3 * A.card
      ≤ 3 * (A.card * A.card) := by
  have h1 : 2 * (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ A).card).card ≤
      ∑ p ∈ A.offDiag, (univ.filter fun t => p.1 ∈ τ t ∧ p.2 ∈ τ t).card := by
    simp only [card_filter _ (univ : Finset T)]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun t _ => ?_
    by_cases h : 2 ≤ ((τ t).filter fun x => x ∈ A).card
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.1 h
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    rw [ite_eq_left h, ← card_filter]
    exact one_lt_card.2 ⟨(x, y), mem_filter.2 ⟨mem_offDiag.2 ⟨hx2, hy2, hne⟩, hx1, hy1⟩, (y, x),
      mem_filter.2 ⟨mem_offDiag.2 ⟨hy2, hx2, hne.symm⟩, hy1, hx1⟩, fun h => hne (congrArg Prod.fst h)⟩
  have h2 : ∑ p ∈ A.offDiag, (univ.filter fun t => p.1 ∈ τ t ∧ p.2 ∈ τ t).card ≤ A.offDiag.card * 6 :=
    sum_le_card_nsmul _ _ _ fun p hp => by
      obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp
      exact hco _ h1 _ h2 h3
  rw [offDiag_card] at h2
  have h4 : A.card ≤ A.card * A.card := Nat.le_mul_self _
  omega

lemma pairs_le (hco : ∀ x y, x ≠ s → y ≠ s → x ≠ y →
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 6) {A : Finset V} (hA : s ∉ A) :
    (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ A).card).card + 3 * A.card
      ≤ 3 * (A.card * A.card) :=
  pairs_le_of fun x hx y hy hne => hco x y (fun h => hA (h ▸ hx)) (fun h => hA (h ▸ hy)) hne

include h3 in
/-- Triples of a block between a part `Y` and the parts `S`, if the block has at most one more
part. -/
lemma T_le (hco : ∀ x y, x ≠ s → y ≠ s → x ≠ y →
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 6) {B S : Finset N.P} (hs : N.π s ∉ S)
    {Y : N.P} (hY : Y ≠ N.π s) (hYS : Y ∉ S) {Y' : N.P} (hB : ∀ X ∈ B, X ∈ S ∨ X = Y ∨ X = Y') :
    cT N B Y ≤ 6 * (sz N Y * (pts N S).card) := by
  have h1 : cT N B Y ≤ ∑ p ∈ (univ.filter fun x => N.π x = Y) ×ˢ pts N S,
      (univ.filter fun t => p.1 ∈ τ t ∧ p.2 ∈ τ t).card := by
    simp only [card_filter _ (univ : Finset T)]
    rw [sum_comm, cT]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [ite_eq_left h]
    by_cases hYi : Y ∈ im N t
    swap
    · rw [ct_zero N hYi]; exact Nat.zero_le _
    rw [ct_one h3 N hYi h.1, ← card_filter]
    obtain ⟨y, hy, hyY⟩ := (mem_im N).1 hYi
    obtain ⟨X, hX, hXS⟩ : ∃ X ∈ im N t, X ∈ S := by
      by_contra hcon
      push Not at hcon
      have : im N t ⊆ {Y, Y'} := fun X hX => by
        simpa using (hB X (h.2 hX)).resolve_left (hcon X hX)
      have h5 := card_le_card this
      have h6 := card_le_two (a := Y) (b := Y')
      have := h.1
      omega
    obtain ⟨x, hx, rfl⟩ := (mem_im N).1 hX
    exact card_pos.2 ⟨(y, x), mem_filter.2 ⟨mem_product.2 ⟨by simpa using hyY, (mem_pts N).2 hXS⟩,
      hy, hx⟩⟩
  refine h1.trans ((sum_le_card_nsmul _ _ 6 fun p hp => ?_).trans (le_of_eq ?_))
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    simp only [mem_filter, mem_univ, true_and] at h1
    rw [mem_pts] at h2
    exact hco _ _ (fun h => hY (by rw [← h1, h])) (fun h => hs (by rwa [← h]))
      (fun h => hYS (by rw [← h1, h]; exact h2))
  · rw [card_product, smul_eq_mul, mul_comm]; rfl

include h3 in
/-- The same if there is no further part: each triple has two points in `S`. -/
lemma T_le' {B S : Finset N.P} {Y : N.P} (hB : ∀ X ∈ B, X ∈ S ∨ X = Y) :
    cT N B Y ≤ (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ pts N S).card).card := by
  rw [cT, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : In3 N B t
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  by_cases hYi : Y ∈ im N t
  swap
  · rw [ct_zero N hYi]; exact Nat.zero_le _
  have h1 := ct_one h3 N hYi h.1
  have h2 : 2 ≤ ((τ t).filter fun x => x ∈ pts N S).card := by
    have h4 := card_filter_add_card_filter_not (s := τ t) (fun x => N.π x = Y)
    have h5 : ((τ t).filter fun x => ¬ N.π x = Y) ⊆ (τ t).filter fun x => x ∈ pts N S := by
      intro x hx
      obtain ⟨hx, hne⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hx, (mem_pts N).2
        ((hB _ (h.2 ((mem_im N).2 ⟨x, hx, rfl⟩))).resolve_right hne)⟩
    have h6 := card_le_card h5
    have h7 : ((τ t).filter fun x => N.π x = Y).card = 1 := h1
    rw [h3] at h4
    omega
  rw [h1, ite_eq_left h2]

/-- `cQ` counts pairs of points. -/
lemma cQ_le (hco : ∀ x y, x ≠ s → y ≠ s → x ≠ y →
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 6) {Y : N.P} (hY : Y ≠ N.π s) :
    cQ N Y + 3 * sz N Y ≤ 3 * (sz N Y * sz N Y) := by
  have h1 := pairs_le (τ := τ) hco (A := pts N {Y}) (by
    rw [mem_pts, mem_singleton]; exact fun h => hY h.symm)
  have h2 : (pts N {Y}).card = sz N Y := by rw [card_pts, sum_singleton]
  rw [h2] at h1
  refine le_trans (Nat.add_le_add_right ?_ _) h1
  rw [cQ, ← card_filter]
  refine card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [← sum_ct_pts, sum_singleton]
  exact (mem_filter.1 ht).2.ge

include h3 in
/-- The special part. -/
lemma star' (s : V) : 2 * cQ N (N.π s) + ∑ B ∈ big N, cS N s B ≤
    ∑ x ∈ (univ.filter fun x => N.π x = N.π s).erase s,
      ((univ.filter fun t => x ∈ τ t).card + zc τ s x) := by
  have h1 : ∑ B ∈ big N, cS N s B = ∑ t, ∑ B ∈ big N,
      if In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0 := sum_comm
  have h2 : ∑ x ∈ (univ.filter fun x => N.π x = N.π s).erase s,
      (univ.filter fun t => x ∈ τ t).card = ∑ t, ((τ t).filter fun x =>
        N.π x = N.π s ∧ x ≠ s).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, ← card_filter]
    congr 1; ext x; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
  rw [sum_add_distrib, h1, h2, sum_zc, cQ, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h10 : ((τ t).filter fun x => x ∈ (univ.filter fun x => N.π x = N.π s).erase s) =
      (τ t).filter fun x => N.π x = N.π s ∧ x ≠ s := by
    ext x; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
  rw [h10]
  by_cases h : ∃ B ∈ big N, In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s
  · obtain ⟨B, hB, h4, x, hx, h5, h6⟩ := h
    have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0) ≤ 1 := by
      rw [sum_eq_single_of_mem B hB]
      · split_ifs <;> omega
      intro C hC hne
      rw [ite_eq_right]
      rintro ⟨hC', -⟩
      have h8 := N.inter C (mem_filter.1 hC).1 B (mem_filter.1 hB).1 hne
      have h9 := card_le_card (subset_inter hC'.2 h4.2)
      have := h4.1
      omega
    have h8 : ct N (N.π s) t ≠ 2 := by
      intro h9
      have := ct_two h3 N h9
      have := h4.1
      omega
    have h9 : 0 < ((τ t).filter fun x => N.π x = N.π s ∧ x ≠ s).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, h5, h6⟩⟩
    rw [ite_eq_right h8]; omega
  · have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0) = 0 :=
      sum_eq_zero fun C hC => ite_eq_right fun h' => h ⟨C, hC, h'⟩
    rw [h7, add_zero]
    split_ifs with h8 h9
    · have e : ((τ t).filter fun x => N.π x = N.π s ∧ x ≠ s) =
          ((τ t).filter fun x => N.π x = N.π s).erase s := by
        ext x; simp only [mem_filter, mem_erase]; tauto
      have h11 : ((τ t).filter fun x => N.π x = N.π s ∧ x ≠ s).card = ct N (N.π s) t - 1 := by
        rw [e, card_erase_of_mem (show s ∈ (τ t).filter fun x => N.π x = N.π s from
          mem_filter.2 ⟨h9, rfl⟩)]; rfl
      rw [h11]
      omega
    · have e : ((τ t).filter fun x => N.π x = N.π s ∧ x ≠ s) =
          (τ t).filter fun x => N.π x = N.π s := by
        refine filter_congr fun x hx => ⟨fun h => h.1, fun h => ⟨h, fun h' => h9 (h' ▸ hx)⟩⟩
      rw [e]
      change 2 * 1 ≤ ct N (N.π s) t + 0
      omega
    all_goals exact Nat.zero_le _

end PathTheorem
