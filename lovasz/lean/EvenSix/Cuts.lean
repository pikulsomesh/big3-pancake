import EvenFour.System

/-! Cuts when a point has six neighbours, counted in hexagons modulo `D ∩ aDa`: every point is on three hexagons. -/

namespace EvenSix

universe u

open Finset HardCase TheoremD Explode
open HardCase.Pts (cod cr)
open EvenFour (Fc fc fc_eq fc_surj T0 T0.pr T0.pr_inj)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}
variable (H : Pts a b c D) (hK : BNorm a b D) (h6 : (nbrs a D).ncard = 6)
include H hK h6

local notation "un" => FaceSmall.unit a D

omit H hK in
lemma unit6 : Nat.card D = un := by
  have := FaceSmall.unit_mul (a := a) (D := D); rw [h6] at this; omega

omit H hK h6 in
lemma unit_pos (h6 : (nbrs a D).ncard = 6) : 0 < un := by
  rw [← unit6 h6]; exact Nat.card_pos

omit h6 in
/-- The flags of a hexagon. -/
lemma fib (f : Fc a b D) : (univ.filter fun g => fc a b D g = f).card = un := by
  obtain ⟨g, rfl⟩ := fc_surj f
  have h1 : ((g : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]
  have h2 : ((g * a : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]
  rw [← cod_tri H (H.ne1 g) h1 h2, cod_def]
  congr 1; ext g'
  simp only [mem_filter, mem_univ, true_and, fc_eq]
  exact ⟨fun h => by rw [h]; exact ⟨h1, h2⟩, fun h => tri_unique H hK (H.ne1 g) h.1 h.2 h1 h2⟩

omit h6 in
/-- Hexagons with a property, and their flags. -/
lemma card_fl (Q : Finset (G ⧸ D) → Prop) :
    (univ.filter fun g => Q (tri a b D g)).card = (univ.filter fun f : Fc a b D => Q f.1).card * un := by
  have hm : Set.MapsTo (fc a b D) ((univ.filter fun g => Q (tri a b D g) : Finset G) : Set G)
      ((univ.filter fun f : Fc a b D => Q f.1 : Finset _) : Set (Fc a b D)) := fun g hg => by
    have h := (mem_filter.1 (mem_coe.1 hg)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h⟩)
  rw [card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun f hf => ?_
  rw [← fib H hK f, filter_filter]
  congr 1; ext g
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨by have := (mem_filter.1 hf).2; rw [← h] at this; exact this, h⟩⟩

/-- Every point is on three hexagons. -/
lemma three (p : G ⧸ D) : (univ.filter fun f : Fc a b D => p ∈ f.1).card = 3 := by
  have h1 := card_fl H hK (fun s => p ∈ s)
  have h2 := H.deg_eq p
  have h3 : 3 * Nat.card D = (univ.filter fun f : Fc a b D => p ∈ f.1).card * un := by rw [← h2]; convert h1
  rw [unit6 h6] at h3
  exact (Nat.eq_of_mul_eq_mul_right (unit_pos h6) h3).symm

omit hK h6 in
lemma fc_card (f : Fc a b D) : f.1.card = 3 := by
  obtain ⟨f, g, rfl⟩ := f; exact H.tri_card g

lemma sum_deg (A : Finset (G ⧸ D)) : ∑ f : Fc a b D, (f.1.filter fun p => p ∈ A).card = 3 * A.card := by
  simp only [card_filter]
  have h1 : ∀ f : Fc a b D, ∑ p ∈ f.1, (if p ∈ A then 1 else 0) = ∑ p ∈ A, if p ∈ f.1 then 1 else 0 := fun f => by
    rw [← card_filter, ← card_filter]
    congr 1; ext p; simp [and_comm]
  rw [sum_congr rfl fun f _ => h1 f, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter]; exact three H hK h6 p

/-- There are as many hexagons as points. -/
lemma card_Fc : Fintype.card (Fc a b D) = Nat.card (G ⧸ D) := by
  have h1 := sum_deg H hK h6 univ
  have h2 : ∀ f : Fc a b D, (f.1.filter fun p => p ∈ (univ : Finset (G ⧸ D))).card = 3 := fun f => by
    rw [filter_true_of_mem fun _ _ => mem_univ _, fc_card H]
  rw [sum_congr rfl fun f _ => h2 f, sum_const, card_univ, card_univ, smul_eq_mul] at h1
  rw [Nat.card_eq_fintype_card]; omega

lemma card_T6 : Fintype.card (T0 a b D) + 3 = Nat.card (G ⧸ D) := by
  rw [← card_Fc H hK h6, ← three H hK h6 ((1 : G) : G ⧸ D), ← card_univ (α := Fc a b D),
    ← card_filter_add_card_filter_not (s := (univ : Finset (Fc a b D))) (fun f => ((1 : G) : G ⧸ D) ∈ f.1),
    add_comm]
  congr 1
  rw [← card_univ]
  exact card_bij (fun t _ => t.1) (fun t _ => mem_filter.2 ⟨mem_univ _, t.2⟩)
    (fun _ _ _ _ h => Subtype.ext h) fun f hf => ⟨⟨f, (mem_filter.1 hf).2⟩, mem_univ _, rfl⟩

omit h6 in
/-- Two points are on at most one hexagon. -/
lemma one_face {p q : G ⧸ D} (h : p ≠ q) : (univ.filter fun f : Fc a b D => p ∈ f.1 ∧ q ∈ f.1).card ≤ 1 := by
  refine card_le_one.2 fun f hf f' hf' => ?_
  obtain ⟨g, rfl⟩ := fc_surj f
  obtain ⟨g', rfl⟩ := fc_surj f'
  have h1 := (mem_filter.1 hf).2
  have h2 := (mem_filter.1 hf').2
  exact fc_eq.2 (tri_unique H hK h h1.1 h1.2 h2.1 h2.2)

/-- a hexagon that meets `A` and its complement -/
def Xs (A : Finset (G ⧸ D)) (s : Finset (G ⧸ D)) : Prop := (∃ p ∈ s, p ∈ A) ∧ ∃ p ∈ s, p ∉ A

omit h6 in
lemma cr_eq (A : Finset (G ⧸ D)) : cr a b D A = (univ.filter fun f : Fc a b D => Xs A f.1).card * un := by
  rw [cr_def, ← card_fl H hK (Xs A)]; congr!

/-- The bound for small sets. -/
lemma xs_small (A : Finset (G ⧸ D)) :
    A.card * 7 ≤ 2 * (univ.filter fun f : Fc a b D => Xs A f.1).card + A.card * A.card := by
  have h1 := H.cr_ge A
  rw [cr_eq H hK, h6, unit6 h6] at h1
  have hu := unit_pos (a := a) (D := D) h6
  generalize (univ.filter fun f : Fc a b D => Xs A f.1).card = x at *
  generalize A.card = k at *
  rcases k with _ | k
  · simp
  rw [Nat.add_sub_cancel] at h1
  have h2 : un * (3 * ((k + 1) * 6)) ≤ un * (3 * (x * 2 + (k + 1) * k)) := by nlinarith
  have := Nat.le_of_mul_le_mul_left h2 hu
  nlinarith

/-- **Six hexagons** meet a set and its complement, if both have at least three points. -/
lemma xs_six (A : Finset (G ⧸ D)) (h1 : 3 ≤ A.card) (h2 : 3 ≤ Aᶜ.card) :
    6 ≤ (univ.filter fun f : Fc a b D => Xs A f.1).card := by
  have hu := unit_pos (a := a) (D := D) h6
  refine Nat.le_of_mul_le_mul_right ?_ hu
  rw [← cr_eq H hK]
  refine H.cut_general (k := 3) (by omega) (by rw [unit6 h6]; omega) (fun B k1 _ k3 => ?_) A h1 (by convert h2)
  have h3 := xs_small H hK h6 B
  rw [cr_eq H hK]
  refine Nat.mul_le_mul_right _ ?_
  rcases (by omega : B.card = 3 ∨ B.card = 4) with h | h <;> rw [h] at h3 <;> omega

omit H hK h6 in
lemma xs_compl (A : Finset (G ⧸ D)) (s : Finset (G ⧸ D)) : Xs Aᶜ s ↔ Xs A s := by
  simp only [Xs, mem_compl, not_not]; exact and_comm

/-- **The cut bound** in hexagons. -/
theorem cut_pts (A : Finset (G ⧸ D)) (hP : ((1 : G) : G ⧸ D) ∉ A) (h3 : 3 ≤ A.card) (R : Finset (Fc a b D))
    (hR : ∀ f ∈ R, ((1 : G) : G ⧸ D) ∉ f.1) :
    6 + 2 * ∑ f ∈ R, (f.1.filter fun p => p ∈ A).card ≤ 3 * A.card + 3 * R.card := by
  let P : G ⧸ D := ((1 : G) : G ⧸ D)
  let E : Finset (Fc a b D) := univ.filter fun f => P ∈ f.1 ∧ (f.1.filter fun p => p ∈ A).card = 2
  have split : ∀ f : Fc a b D, (f.1.filter fun p => p ∈ A).card + (f.1.filter fun p => ¬ p ∈ A).card = 3 := fun f => by
    rw [card_filter_add_card_filter_not, fc_card H]
  have key : (univ.filter fun f : Fc a b D => Xs A f.1).card + E.card +
      2 * ∑ f ∈ R, (f.1.filter fun p => p ∈ A).card ≤ 3 * A.card + 3 * R.card := by
    have e1 : ∑ f ∈ R, (f.1.filter fun p => p ∈ A).card =
        ∑ f : Fc a b D, if f ∈ R then (f.1.filter fun p => p ∈ A).card else 0 := by
      rw [← sum_filter]; congr 1; ext f; simp
    have e2 : 3 * R.card = ∑ f : Fc a b D, if f ∈ R then 3 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; congr 2; ext f; simp
    rw [← sum_deg H hK h6 A, e1, e2, card_filter, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    have h1 := split f
    have hx : Xs A f.1 ↔ 0 < (f.1.filter fun p => p ∈ A).card ∧ 0 < (f.1.filter fun p => ¬ p ∈ A).card := by
      rw [card_pos, card_pos, filter_nonempty_iff, filter_nonempty_iff]; rfl
    have hr : f ∈ R → ¬ P ∈ f.1 := hR f
    simp only [hx]
    by_cases r : f ∈ R
    · simp only [r, hr r, if_true, false_and, if_false]; split_ifs <;> omega
    · simp only [r, if_false]; split_ifs <;> omega
  have hco := card_add_card_compl A
  have hPc : P ∈ Aᶜ := mem_compl.2 hP
  have hc1 : 0 < Aᶜ.card := card_pos.2 ⟨P, hPc⟩
  by_cases h4 : 3 ≤ Aᶜ.card
  · have := xs_six H hK h6 A h3 h4; omega
  · -- the complement is small
    have h5 := xs_small H hK h6 Aᶜ
    simp only [xs_compl] at h5
    have h7 := three H hK h6 P
    have h8 : (univ.filter fun f : Fc a b D => P ∈ f.1).card ≤ E.card + (Aᶜ.erase P).card := by
      have hs : (univ.filter fun f : Fc a b D => P ∈ f.1) ⊆ E ∪ (Aᶜ.erase P).biUnion fun q =>
          univ.filter fun f : Fc a b D => P ∈ f.1 ∧ q ∈ f.1 := by
        intro f hf
        have hf := (mem_filter.1 hf).2
        by_cases he : f ∈ E
        · exact mem_union_left _ he
        refine mem_union_right _ ?_
        have h9 : (f.1.filter fun p => ¬ p ∈ A).card ≠ 1 := fun h => he (mem_filter.2 ⟨mem_univ _, hf, by
          have := split f; omega⟩)
        have h10 : 0 < (f.1.filter fun p => ¬ p ∈ A).card := card_pos.2 ⟨P, mem_filter.2 ⟨hf, hP⟩⟩
        obtain ⟨q, hq, hqP⟩ := exists_mem_ne (show 1 < (f.1.filter fun p => ¬ p ∈ A).card by omega) P
        obtain ⟨q1, q2⟩ := mem_filter.1 hq
        exact mem_biUnion.2 ⟨q, mem_erase.2 ⟨hqP, mem_compl.2 q2⟩, mem_filter.2 ⟨mem_univ _, hf, q1⟩⟩
      refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      refine (card_biUnion_le_card_mul _ _ 1 fun q hq => one_face H hK (mem_erase.1 hq).1.symm).trans (by rw [mul_one])
    rw [card_erase_of_mem hPc] at h8
    rcases (by omega : Aᶜ.card = 1 ∨ Aᶜ.card = 2) with h | h <;> rw [h] at h5 h8 <;> omega

end EvenSix
