import EvenEight.Few
import Explode.Points
import HardCase.Cuts

/-! Small sets of points when a point has 8 neighbours and neighbours have at most two common
neighbours. -/

namespace EvenEight

universe u

open Finset HardCase TheoremD Explode
open HardCase.Pts (cod cr)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- Two different points on a common triple. -/
def Adj (a b : G) (D : Subgroup G) (p q : G ⧸ D) : Prop :=
  p ≠ q ∧ ∃ g, p ∈ tri a b D g ∧ q ∈ tri a b D g

lemma Adj.symm {p q : G ⧸ D} (h : Adj a b D p q) : Adj a b D q p :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.2, h.1⟩⟩

/-- Neighbours have at most two common neighbours. -/
def Two [Fintype G] (a b : G) (D : Subgroup G) : Prop :=
  ∀ p q : G ⧸ D, Adj a b D p q → (univ.filter fun s => Adj a b D p s ∧ Adj a b D q s).card ≤ 2

variable [Fintype G] (H : Pts a b c D) (hK : BNorm a b D)
include H

local notation "un" => FaceSmall.unit a D

/-- The common flags of the pairs in `A`. -/
lemma sum_cod (A : Finset (G ⧸ D)) :
    ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = un * ed (Adj a b D) A := by
  rw [ed, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h1 : ∀ q ∈ A.erase p, cod a b D p q = if Adj a b D p q then un else 0 := by
    intro q hq
    split_ifs with h
    · obtain ⟨h1, g, h2, h3⟩ := h
      exact cod_tri H h1 h2 h3
    · exact cod_zero fun g h2 h3 => h ⟨(ne_of_mem_erase hq).symm, g, h2, h3⟩
  rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul, mul_comm, dg]
  congr 2
  ext q
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2⟩⟩

include hK in
/-- The third point of the triple of two neighbours. -/
lemma third {p q : G ⧸ D} (h : Adj a b D p q) : ∃ r, Adj a b D p r ∧ Adj a b D q r ∧
    ∀ g, p ∈ tri a b D g → q ∈ tri a b D g → tri a b D g = {p, q, r} := by
  obtain ⟨hne, g, h1, h2⟩ := h
  obtain ⟨e, rfl, rfl, h3⟩ := flag2 H h1 h2 hne
  have m1 : ((e : G) : G ⧸ D) ∈ tri a b D e := by simp [tri]
  have m2 : ((e * a : G) : G ⧸ D) ∈ tri a b D e := by simp [tri]
  have m3 : ((e * b * a : G) : G ⧸ D) ∈ tri a b D e := by simp [tri]
  refine ⟨(e * b * a : G), ⟨H.ne2 e, e, m1, m3⟩, ⟨H.ne3 e, e, m2, m3⟩, fun g' h1' h2' => ?_⟩
  rw [tri_unique H hK hne h1' h2' m1 m2]; ext r; simp only [tri, mem_insert, mem_singleton]

include hK in
/-- Without a triple in `A`, neighbours have at most one common neighbour in `A`. -/
lemma one_common (hT : Two a b D) {A : Finset (G ⧸ D)} (hA : ∀ g, ¬ tri a b D g ⊆ A) :
    ∀ p ∈ A, ∀ q ∈ A, Adj a b D p q → (A.filter fun s => Adj a b D p s ∧ Adj a b D q s).card ≤ 1 := by
  intro p hp q hq h
  obtain ⟨r, h1, h2, h3⟩ := third H hK h
  have hr : r ∉ A := fun hr => by
    obtain ⟨g, h4, h5⟩ := h.2
    refine hA g ?_
    rw [h3 g h4 h5]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h4 := hT p q h
  have h5 : insert r (A.filter fun s => Adj a b D p s ∧ Adj a b D q s) ⊆
      univ.filter fun s => Adj a b D p s ∧ Adj a b D q s := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨mem_univ _, h1, h2⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  have h6 := card_le_card h5
  rw [card_insert_of_notMem fun h => hr (mem_filter.1 h).1] at h6
  omega

omit H in
lemma two_common (hT : Two a b D) (A : Finset (G ⧸ D)) :
    ∀ p ∈ A, ∀ q ∈ A, Adj a b D p q → (A.filter fun s => Adj a b D p s ∧ Adj a b D q s).card ≤ 2 :=
  fun p _ q _ h => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hT p q h)

include hK in
/-- Four points are not pairwise neighbours. -/
lemma ed_four (hT : Two a b D) {A : Finset (G ⧸ D)} (hA : A.card = 4) : ed (Adj a b D) A ≤ 10 := by
  by_cases h : ∃ g, tri a b D g ⊆ A
  swap
  · push Not at h
    have := (ed_one (r := Adj a b D) (fun _ _ => Adj.symm) (fun _ h => h.1 rfl) A (one_common H hK hT h)).1 hA
    omega
  obtain ⟨g, hg⟩ := h
  have h1 := (ed_two (r := Adj a b D) (fun _ _ => Adj.symm) (fun _ h => h.1 rfl) A (two_common hT A)).1 hA
  obtain ⟨e, he⟩ := ed_even (r := Adj a b D) (fun _ _ => Adj.symm) (fun _ h => h.1 rfl) A
  by_contra hcon
  have h2 : ed (Adj a b D) A = 12 := by omega
  -- every point has degree three
  have h3 : ∀ p ∈ A, (A.filter fun q => Adj a b D p q) ⊆ A.erase p := fun p _ q hq =>
    mem_erase.2 ⟨(mem_filter.1 hq).2.1.symm, (mem_filter.1 hq).1⟩
  have h4 : ∀ p ∈ A, dg (Adj a b D) A p ≤ 3 := fun p hp => by
    have := card_le_card (h3 p hp)
    rwa [card_erase_of_mem hp, hA] at this
  have h5 : ∀ p ∈ A, dg (Adj a b D) A p = 3 := by
    refine (sum_eq_sum_iff_of_le h4).1 ?_
    rw [sum_const, hA]; exact h2
  have h6 : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Adj a b D p q := by
    intro p hp q hq hpq
    have h7 := eq_of_subset_of_card_le (h3 p hp) (by rw [card_erase_of_mem hp, hA]; exact (h5 p hp).ge)
    have h8 : q ∈ A.erase p := mem_erase.2 ⟨hpq.symm, hq⟩
    rw [← h7] at h8
    exact (mem_filter.1 h8).2
  obtain ⟨s, hs, hsg⟩ := exists_mem_notMem_of_card_lt_card (s := tri a b D g) (t := A)
    (by rw [H.tri_card, hA]; norm_num)
  obtain ⟨p, q, r, hpq, hpr, hqr, hpqr⟩ := card_eq_three.1 (H.tri_card g)
  have mp : p ∈ tri a b D g := by simp [hpqr]
  have mq : q ∈ tri a b D g := by simp [hpqr]
  have mr : r ∈ tri a b D g := by simp [hpqr]
  have sp : Adj a b D s p := h6 s hs p (hg mp) fun h => hsg (h ▸ mp)
  have sq : Adj a b D s q := h6 s hs q (hg mq) fun h => hsg (h ▸ mq)
  have sr : Adj a b D s r := h6 s hs r (hg mr) fun h => hsg (h ▸ mr)
  obtain ⟨x, x1, x2, x3⟩ := third H hK sp
  obtain ⟨g', g1, g2⟩ := sp.2
  have g3 := x3 g' g1 g2
  have key : ∀ y ∈ tri a b D g, p ≠ y → x ≠ y := by
    rintro y hy hpy rfl
    have := tri_unique H hK (g' := g') hpy mp hy g2 (by rw [g3]; simp)
    exact hsg (this ▸ g1)
  have h7 := hT s p sp
  have h8 : ({x, q, r} : Finset (G ⧸ D)) ⊆ univ.filter fun y => Adj a b D s y ∧ Adj a b D p y := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hy with rfl | rfl | rfl
    · exact ⟨x1, x2⟩
    · exact ⟨sq, hpq, g, mp, mq⟩
    · exact ⟨sr, hpr, g, mp, mr⟩
  have h9 := card_le_card h8
  rw [card_eq_three.2 ⟨x, q, r, key q mq hpq, key r mr hpr, hqr, rfl⟩] at h9
  omega

variable (hd : (nbrs a D).ncard = 2 * 4)

include hd in
/-- Cuts and edges. -/
lemma key_cr (A : Finset (G ⧸ D)) : 2 * cr a b D A + un * ed (Adj a b D) A = 8 * (un * A.card) := by
  have hdeg := deg_un H hd
  have h1 := H.cr_pairs A
  have h2 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = un * ed (Adj a b D) A := sum_cod H A
  rw [hdeg] at h1
  rw [← h2, show 8 * (un * A.card) = 2 * (A.card * (4 * un)) by ring, ← h1]
  congr!

include hK hd in
/-- **Cuts of points.** -/
lemma cr_points (hT : Two a b D) (A : Finset (G ⧸ D)) : (A.card = 4 → un * 11 ≤ cr a b D A) ∧
    (5 ≤ A.card → 5 ≤ Aᶜ.card → un * 12 ≤ cr a b D A) := by
  have hdeg := deg_un H hd
  have key := key_cr H hd
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · have h1 := key A
    have h2 := Nat.mul_le_mul_left un (ed_four H hK hT h)
    rw [h] at h1
    omega
  · refine H.cut_general (k := 5) (by omega) (by rw [hdeg]; omega) (fun B hB _ hB2 => ?_) A h
      (le_trans h' (le_of_eq (by congr!)))
    have h1 := key B
    obtain ⟨-, e5, e6, e7, e8⟩ :=
      ed_two (r := Adj a b D) (fun _ _ => Adj.symm) (fun _ h => h.1 rfl) B (two_common hT B)
    rcases (by omega : B.card = 5 ∨ B.card = 6 ∨ B.card = 7 ∨ B.card = 8) with h2 | h2 | h2 | h2
    · have := Nat.mul_le_mul_left un (e5 h2); rw [h2] at h1; omega
    · have := Nat.mul_le_mul_left un (e6 h2); rw [h2] at h1; omega
    · have := Nat.mul_le_mul_left un (e7 h2); rw [h2] at h1; omega
    · have := Nat.mul_le_mul_left un (e8 h2); rw [h2] at h1; omega

include hK in
/-- **Triples with two points in a small set.** -/
lemma two_in (hT : Two a b D) (A : Finset (G ⧸ D)) :
    (A.card = 4 → (univ.filter fun g => (tri a b D g ∩ A).card = 2).card ≤ un * 4) ∧
    (A.card = 5 → (univ.filter fun g => (tri a b D g ∩ A).card = 2).card ≤ un * 7) := by
  -- pairs of points
  have h0 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q =
      ∑ g : G, (tri a b D g ∩ A).card * ((tri a b D g ∩ A).card - 1) := by
    have : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = ∑ x ∈ A.offDiag, cod a b D x.1 x.2 := by
      rw [← sum_finset_product' A.offDiag A (fun p => A.erase p)]
      rintro ⟨p, q⟩
      simp only [mem_offDiag, mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.2.symm, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1.symm⟩⟩
    rw [this]
    simp only [cod_def, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, Nat.mul_sub_one, ← offDiag_card]
    congr 1; ext ⟨p, q⟩
    simp only [mem_filter, mem_offDiag, mem_inter]; tauto
  have h1 : 2 * (univ.filter fun g => (tri a b D g ∩ A).card = 2).card +
      6 * (univ.filter fun g => tri a b D g ⊆ A).card = un * ed (Adj a b D) A := by
    rw [← sum_cod H, h0, card_filter, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    have h2 : tri a b D g ⊆ A ↔ (tri a b D g ∩ A).card = 3 := by
      rw [← H.tri_card g]
      constructor
      · intro h; rw [inter_eq_left.2 h]
      · intro h; exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left h.ge)
    have h3 : (tri a b D g ∩ A).card ≤ 3 := H.tri_card g ▸ card_le_card inter_subset_left
    simp only [h2]
    generalize (tri a b D g ∩ A).card = i at *
    interval_cases i <;> simp
  by_cases h : ∃ g, tri a b D g ⊆ A
  · obtain ⟨g, hg⟩ := h
    have h2 : un ≤ (univ.filter fun g => tri a b D g ⊆ A).card := by
      have m1 : ((g : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]
      have m2 : ((g * a : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]
      rw [← FaceSmall.cod_eq H g, cod_def]
      refine card_le_card fun e he => ?_
      obtain ⟨-, h1, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨mem_univ _, tri_unique H hK (H.ne1 g) h1 h2 m1 m2 ▸ hg⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := Nat.mul_le_mul_left un (ed_four H hK hT h); omega
    · have := Nat.mul_le_mul_left un
        ((ed_two (r := Adj a b D) (fun _ _ => Adj.symm) (fun _ h => h.1 rfl) A (two_common hT A)).2.1 h)
      omega
  · push Not at h
    obtain ⟨e4, e5⟩ := ed_one (r := Adj a b D) (fun _ _ => Adj.symm) (fun _ h => h.1 rfl) A (one_common H hK hT h)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := Nat.mul_le_mul_left un (e4 h); omega
    · have := Nat.mul_le_mul_left un (e5 h); omega

end EvenEight
