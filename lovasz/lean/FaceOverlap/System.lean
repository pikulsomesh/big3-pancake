import FaceAny.Blocks

/-! Theorems 3 and 4 of `lovasz/FACE_OVERLAP.md`: an abstract system of triples. The points of the face
are merged to the points of a set `P` (one point, or one for each cycle that is left on the face). The
blocked triples are left out, so a point `x` outside `P` has less than the weight `n` of triples. -/

namespace FaceOverlap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open FaceAny (np μ K μ_add μ_mul μ_sum μ_le μ_nonneg μ_congr μ_card μ_pos np_pos np_add np_mono np_sum
  np_biUnion inc pairs)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m : ℚ} {P : Finset V}

/-- the weight of the triples at `x` -/
noncomputable def dg (τ : T → Finset V) (w : ℚ) (x : V) : ℚ := μ w fun t => if x ∈ τ t then 1 else 0

/-- the weight of the triples at `x` with a point in `P` -/
noncomputable def zt (τ : T → Finset V) (w : ℚ) (P : Finset V) (x : V) : ℚ :=
  μ w fun t => if x ∈ τ t ∧ 0 < np τ P t then 1 else 0

/-- The conditions. `n - dg x` is the weight of the blocked triples at `x`, and `m` is a bound for the
number of neighbours of `x` on the face. -/
structure Sys (τ : T → Finset V) (w n m : ℚ) (P : Finset V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  wpos : 0 < w
  hn : 20 ≤ n
  m0 : 0 ≤ m
  hm : m ≤ n - 4
  one : ∀ t, np τ P t ≤ 1
  cod : ∀ x ∉ P, ∀ y ∉ P, x ≠ y → w * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 1
  deg_le : ∀ x ∉ P, dg τ w x ≤ n
  deg_ge : ∀ x ∉ P, 2 * n + zt τ w P x ≤ 2 * dg τ w x + m
  /-- (H2) -/
  cut : ∀ W : Finset V, Disjoint W P → 2 * n ≤ 3 * W.card → 2 * n ≤ 3 * (W ∪ P)ᶜ.card →
    11 / 5 * n ≤ K τ w W Wᶜ
  /-- (H3) -/
  ex : ∃ t, 0 < np τ P t

namespace Sys
variable (H : Sys τ w n m P)
include H

lemma np_le (A : Finset V) (t : T) : np τ A t ≤ 3 := (card_filter_le _ _).trans (H.card3 t).le

lemma np_compl (A : Finset V) (t : T) : np τ A t + np τ Aᶜ t = 3 := by
  rw [← np_add disjoint_compl_right, union_compl, np, filter_true_of_mem fun x _ => mem_univ x, H.card3]

lemma np_split {A : Finset V} (hA : Disjoint A P) (t : T) :
    np τ A t + np τ P t + np τ (A ∪ P)ᶜ t = 3 := by rw [← np_add hA, H.np_compl]

omit H in
lemma sum_dg (A : Finset V) : ∑ x ∈ A, dg τ w x = μ w (np τ A) := by
  simp only [dg]; rw [← μ_sum]; exact μ_congr fun t => (np_sum A t).symm

lemma dg_ge {x : V} (hx : x ∉ P) : n + 4 ≤ 2 * dg τ w x := by
  have h1 := H.deg_ge x hx
  have h2 : 0 ≤ zt τ w P x := μ_nonneg H.wpos
  linarith [H.hm]

lemma zt_le {x : V} (hx : x ∉ P) : zt τ w P x ≤ m := by
  linarith [H.deg_ge x hx, H.deg_le x hx]

lemma pairs_le {A B : Finset V} (h : Disjoint A B) (hA : Disjoint A P) (hB : Disjoint B P) :
    μ w (fun t => np τ A t * np τ B t) ≤ A.card * B.card := by
  rw [pairs, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← nsmul_one, ← Finset.sum_const]
  exact sum_le_sum fun y hy => H.cod x (disjoint_left.1 hA hx) y (disjoint_left.1 hB hy) fun e =>
    disjoint_left.1 h hx (e ▸ hy)

/-- pairs inside a set -/
lemma pairs_self {A : Finset V} (hA : Disjoint A P) :
    μ w (fun t => np τ A t * (np τ A t - 1)) ≤ A.card * (A.card - 1) := by
  have h1 := pairs (τ := τ) (w := w) A A
  have h2 : μ w (fun t => np τ A t * np τ A t) = μ w (fun t => np τ A t * (np τ A t - 1)) +
      ∑ x ∈ A, dg τ w x := by
    rw [sum_dg, ← μ_add]
    refine μ_congr fun t => ?_
    rcases Nat.eq_zero_or_pos (np τ A t) with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [hk]; simp; ring
  have h3 : ∑ x ∈ A, ∑ y ∈ A, w * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
      ∑ x ∈ A, ((A.card - 1) + dg τ w x) := by
    refine sum_le_sum fun x hx => ?_
    rw [← sum_erase_add _ _ hx]
    simp only [and_self]
    rw [dg, μ_card]
    have := sum_le_card_nsmul (A.erase x) (fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)) 1
      fun y hy => H.cod x (disjoint_left.1 hA hx) y (disjoint_left.1 hA (mem_of_mem_erase hy))
        (ne_of_mem_erase hy).symm
    rw [nsmul_one, card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)] at this
    push_cast at this
    exact add_le_add_left this _
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h3
  rw [h1] at h2
  linarith

/-- neighbours of a point of `R` outside `R` and `P` -/
lemma rest_ge {R : Finset V} (hR : Disjoint R P) {x : V} (hx : x ∈ R) :
    n + 5 - R.card ≤ ∑ y ∈ (R ∪ P)ᶜ, w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ) := by
  have hxP := disjoint_left.1 hR hx
  have h2 : ∑ y, w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ) = 3 * dg τ w x := by
    have := pairs (τ := τ) (w := w) {x} univ
    rw [sum_singleton] at this
    rw [← this, dg, show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_congr fun t => ?_
    have e1 : np τ univ t = 3 := by rw [np]; simp [H.card3]
    rw [e1, FaceAny.np_single, mul_comm]
  have h3 := sum_add_sum_compl (R ∪ P) fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)
  rw [h2, sum_union hR, ← sum_erase_add _ _ hx] at h3
  simp only [and_self] at h3
  have h4 := sum_le_card_nsmul (R.erase x) (fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)) 1
    fun y hy => H.cod x hxP y (disjoint_left.1 hR (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm
  rw [nsmul_one, card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)] at h4
  push_cast at h4
  have h5 : ∑ y ∈ P, w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ) = zt τ w P x := by
    have := pairs (τ := τ) (w := w) {x} P
    rw [sum_singleton] at this
    rw [← this, zt]
    refine μ_congr fun t => ?_
    rw [FaceAny.np_single]
    rcases (by have := H.one t; omega : np τ P t = 0 ∨ np τ P t = 1) with h | h <;> simp [h]
  have h6 : w * ((univ.filter fun t => x ∈ τ t).card : ℚ) = dg τ w x := by rw [dg, μ_card]
  rw [h5, h6] at h3
  have := H.deg_ge x hxP
  linarith [H.hm]

/-- Degree bound: the points of `A` have many neighbours outside `R ∪ P`. -/
lemma K_ge {A R : Finset V} (hAR : A ⊆ R) (hR : Disjoint R P) :
    A.card * (n + 5 - R.card) ≤ 2 * K τ w A (R ∪ P)ᶜ := by
  have h1 : μ w (fun t => np τ A t * np τ (R ∪ P)ᶜ t) ≤ 2 * K τ w A (R ∪ P)ᶜ := by
    rw [K, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_le H.wpos fun t => ?_
    have h := H.np_split hR t
    have h' := np_mono (τ := τ) hAR t
    generalize np τ (R ∪ P)ᶜ t = b at *
    generalize np τ A t = a at *
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> simp at * <;> omega
  refine le_trans ?_ h1
  rw [pairs, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun x hx => H.rest_ge hR (hAR hx)

/-- there are many points -/
lemma card_out : n + 5 ≤ (Pᶜ.card : ℚ) := by
  obtain ⟨t, ht⟩ := H.ex
  obtain ⟨x, -, hxP⟩ : ∃ x ∈ τ t, x ∈ Pᶜ := np_pos.1 (by
    have := H.np_compl P t; have := H.one t; omega : 0 < np τ Pᶜ t)
  have hx : x ∉ P := mem_compl.1 hxP
  have hR : Disjoint {x} P := disjoint_singleton_left.2 hx
  have h1 := H.rest_ge hR (mem_singleton_self x)
  have h2 := sum_le_card_nsmul (({x} : Finset V) ∪ P)ᶜ
    (fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)) 1 fun y hy => by
      simp only [mem_compl, mem_union, mem_singleton, not_or] at hy
      exact H.cod x hx y hy.2 (Ne.symm hy.1)
  rw [nsmul_one] at h2
  have h3 : (({x} : Finset V) ∪ P)ᶜ = Pᶜ.erase x := by
    ext y; simp only [mem_compl, mem_union, mem_singleton, mem_erase]; tauto
  rw [h3, card_erase_of_mem hxP, Nat.cast_sub (card_pos.2 ⟨x, hxP⟩)] at h2
  rw [h3, card_singleton] at h1
  push_cast at h1 h2
  linarith

end Sys

lemma K_mono (hw : 0 < w) {A A' B B' : Finset V} (h : A ⊆ A') (h' : B ⊆ B') : K τ w A B ≤ K τ w A' B' :=
  μ_le hw fun t => by
    have := np_mono (τ := τ) h t; have := np_mono (τ := τ) h' t
    split_ifs <;> omega

end FaceOverlap
