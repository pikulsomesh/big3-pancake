import StraightOdd.System
import Straight.CountNormal

/-! What the parts of a normal form pay to the blocks (`SHORT_ABAC.md`, section 4). The first lemmas
are those of `Straight/CountParts.lean` and `Straight/CountNormal.lean` for the system `SysO`. -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Straight.Count (two_q_le ct_le_sz' split_parts' kk pp tt gX pp_le cT_zero tt_eq sing sz_one_inj
  pair_sum erase_sum)
open ExplodeSharp (pw)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

section
variable (H : SysO τ w n u) {e : ℕ} (N : Normal τ e)
include H

lemma kk_eq (Y : N.P) : kk N w Y = sz N Y + pp N w Y := by
  rw [kk, sz, pp, card_eq_sum_ones, ← filter_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

lemma deg_X (Y : N.P) : ∑ t, ct N Y t + 2 * u * pp N w Y = u * (n * kk N w Y) := by
  rw [← sum_deg N Y, kk, pp, ← filter_filter, card_filter, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← H.deg x]
  rcases H.w12 x with h | h <;> simp [h]

lemma q_X (Y : N.P) : 2 * cQ N Y + u * ∑ x ∈ univ.filter (fun x => N.π x = Y), w x * w x ≤
    u * (kk N w Y * kk N w Y) := by
  refine (Nat.add_le_add_right (two_q_le H.card3 N Y) _).trans ?_
  rw [kk, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← add_sum_erase _ w hx]
  calc _ ≤ ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x, u * (w x * w y) + u * (w x * w x) :=
        Nat.add_le_add_right (sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm) _
    _ = _ := by rw [← mul_sum, ← mul_sum]; ring

lemma sq_X (Y : N.P) : ∑ x ∈ univ.filter (fun x => N.π x = Y), w x * w x =
    sz N Y + 3 * pp N w Y := by
  rw [sz, pp, card_eq_sum_ones, ← filter_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

/-- The numbers of a part, in units. -/
lemma part_X (Y : N.P) :
    (2 * (cQ N Y / u) + 3 * (cE N Y / u) + cL N Y / u + tt N Y / u : ℚ) =
      n * (sz N Y + pp N w Y) - 2 * pp N w Y ∧
    ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * (sz N Y + pp N w Y) - 2 * pp N w Y ∧
    (2 * (cQ N Y / u) : ℚ) ≤ (sz N Y + pp N w Y) * (sz N Y + pp N w Y) - sz N Y - 3 * pp N w Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h1 := deg_X H N Y
  have h2 := split_deg H.card3 N Y
  have h3 := q_X H N Y
  have h4 := sz_pos N Y
  rw [kk_eq H] at h1
  have h1' : ((∑ t, ct N Y t : ℕ) : ℚ) + 2 * u * pp N w Y = u * (n * (sz N Y + pp N w Y)) := by
    exact_mod_cast h1
  have e2 : ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * (sz N Y + pp N w Y) - 2 * pp N w Y := by
    rw [div_eq_iff hu.ne']; linarith
  refine ⟨?_, e2, ?_⟩
  · rw [← e2, h2]
    simp only [tt]
    push_cast
    ring
  · rw [sq_X H, kk_eq H] at h3
    have h3' : (2 * cQ N Y + u * (sz N Y + 3 * pp N w Y) : ℚ) ≤
        u * ((sz N Y + pp N w Y) * (sz N Y + pp N w Y)) := by exact_mod_cast h3
    rw [← mul_div_assoc, div_le_iff₀ hu]; linarith

/-- The block triples at a single vertex `y` of a block with few points in single vertices. -/
lemma T_le {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 2)
    {y : V} (hy : N.π y ∈ S) :
    (cT N B (N.π y) : ℚ) / u + w y * w y ≤
      w y * ((∑ x ∈ univ.filter fun x => N.π x ∈ S, w x : ℕ) : ℚ) +
      ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set A := univ.filter fun x => N.π x ∈ S with hA
  have h1 : cT N B (N.π y) ≤ ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
    simp only [cT, card_filter]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [ite_eq_left h]
    by_cases hyt : N.π y ∈ im N t
    swap
    · rw [ct_zero N hyt]; exact Nat.zero_le _
    rw [ct_one H.card3 N hyt h.1]
    obtain ⟨y', hy', hyy⟩ := (mem_im N).1 hyt
    obtain rfl := sz_one_inj N (hS _ hy) hyy
    by_cases h2 : ∃ x ∈ A.erase y', x ∈ τ t
    · obtain ⟨x, hx, hxt⟩ := h2
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (single_le_sum (f := fun x => if y' ∈ τ t ∧ x ∈ τ t then 1 else 0)
        (fun _ _ => Nat.zero_le _) hx)
      simp [hy', hxt]
    · push Not at h2
      have h3 : (im N t).erase (N.π y') ⊆ O := by
        intro Z hZ
        obtain ⟨hne, hZ⟩ := mem_erase.1 hZ
        obtain ⟨z, hz, rfl⟩ := (mem_im N).1 hZ
        have := h.2 hZ
        rw [← hSO, mem_union] at this
        refine this.resolve_left fun hzS => h2 z (mem_erase.2 ⟨fun h => hne (by rw [h]), ?_⟩) hz
        exact mem_filter.2 ⟨mem_univ _, hzS⟩
      have h4 : ((im N t).erase (N.π y')).card = 2 := by rw [card_erase_of_mem hyt, h.1]
      have h5 := card_le_card h3
      have h6 := eq_of_subset_of_card_le h3 (by omega)
      have : In3 N B t ∧ y' ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t :=
        ⟨h, hy', by omega, h6 ▸ erase_subset _ _⟩
      rw [ite_eq_left this]; omega
  have h2 : ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card + u * (w y * w y) ≤
      u * (w y * ∑ x ∈ A, w x) := by
    rw [← add_sum_erase A w (show y ∈ A from mem_filter.2 ⟨mem_univ _, hy⟩), mul_add, mul_add,
      add_comm, mul_sum, mul_sum]
    exact Nat.add_le_add_left (sum_le_sum fun x hx => H.cod y x (ne_of_mem_erase hx).symm) _
  have h3 : (cT N B (N.π y) : ℚ) + u * (w y * w y) ≤ u * (w y * (∑ x ∈ A, w x : ℕ)) +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
    exact_mod_cast (by omega : cT N B (N.π y) + u * (w y * w y) ≤ _)
  rw [← sub_nonneg] at h3 ⊢
  have := div_nonneg h3 hu.le
  refine this.trans (le_of_eq ?_)
  field_simp

end

section
variable (H : SysO τ w n u) (N : Normal τ 2)
include H

/-- Twice-covered pairs of weight two in a part. -/
lemma pairs_ge (Y : N.P) :
    (2 * (cQ N Y / u) + 6 * (cE N Y / u) - (4 * ((sz N Y : ℚ) - pp N w Y) * pp N w Y +
      ((sz N Y : ℚ) - pp N w Y) * ((sz N Y : ℚ) - pp N w Y) - ((sz N Y : ℚ) - pp N w Y)) -
      2 * (pp N w Y * pp N w Y - pp N w Y) : ℚ) * u ≤
    ((∑ x ∈ (univ.filter fun x => N.π x = Y ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) : ℕ) : ℚ) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set A := univ.filter fun x => N.π x = Y with hA
  set P := univ.filter fun x => N.π x = Y ∧ w x = 2 with hP
  have PA : P ⊆ A := fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
  let c : V × V → ℚ := fun x => (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card
  -- all pairs in the part
  have h1 : ∑ x ∈ A.offDiag, c x = 2 * cQ N Y + 6 * cE N Y := by
    have h2 := pair_sum τ A
    have h3 : ∑ t, (((τ t).filter fun x => x ∈ A).card * ((τ t).filter fun x => x ∈ A).card -
        ((τ t).filter fun x => x ∈ A).card) = 2 * cQ N Y + 6 * cE N Y := by
      rw [cQ, cE, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have e1 : ((τ t).filter fun x => x ∈ A).card = ct N Y t := by simp [ct, hA]
      have e2 := ct_le H.card3 N Y t
      rw [e1]
      generalize ct N Y t = k at *
      interval_cases k <;> rfl
    rw [h3] at h2
    simp only [c]; exact_mod_cast h2
  have h2 : ∑ x ∈ A.offDiag, (u * (w x.1 * w x.2) : ℚ) = u * (((sz N Y + pp N w Y) * (sz N Y + pp N w Y) : ℚ) -
      (sz N Y + 3 * pp N w Y)) := by
    have e1 := sum_mul_sum A A (fun x => (w x : ℚ)) (fun x => (w x : ℚ))
    rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag] at e1
    have e2 : ∑ x ∈ A, (w x : ℚ) = sz N Y + pp N w Y := by
      have := kk_eq H N Y; rw [kk] at this; exact_mod_cast this
    have e3 : ∑ x ∈ A, (w x * w x : ℚ) = sz N Y + 3 * pp N w Y := by exact_mod_cast sq_X H N Y
    rw [e2, e3] at e1
    rw [← mul_sum, e1]; ring
  have h3 : ∑ x ∈ P.offDiag, (u * (w x.1 * w x.2) : ℚ) = 4 * u * (pp N w Y * pp N w Y - pp N w Y) := by
    have : ∀ x ∈ P.offDiag, (u * (w x.1 * w x.2) : ℚ) = 4 * u := fun x hx => by
      obtain ⟨a, b, -⟩ := mem_offDiag.1 hx
      rw [(mem_filter.1 a).2.2, (mem_filter.1 b).2.2]; push_cast; ring
    rw [sum_congr rfl this, sum_const, offDiag_card, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _)]
    have e : P.card = pp N w Y := rfl
    rw [e]; push_cast; ring
  have h4 : ∑ x ∈ P.offDiag, (u * (w x.1 * w x.2) - c x : ℚ) ≤ ∑ x ∈ A.offDiag, (u * (w x.1 * w x.2) - c x : ℚ) := by
    refine sum_le_sum_of_subset_of_nonneg (offDiag_mono PA) fun x hx _ => ?_
    have := H.cod x.1 x.2 (mem_offDiag.1 hx).2.2
    have : c x ≤ u * (w x.1 * w x.2) := by simp only [c]; exact_mod_cast this
    linarith
  rw [sum_sub_distrib, sum_sub_distrib, h1, h2, h3] at h4
  have h5 : ∑ x ∈ P.offDiag, (c x - 2 * u) ≤ ((∑ x ∈ P.offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sub_le_iff_le_add]
    simp only [c]
    exact_mod_cast (by omega : (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card ≤
      (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u + 2 * u)
  refine le_trans ?_ h5
  rw [sum_sub_distrib, sum_const, offDiag_card, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _)]
  have e : P.card = pp N w Y := rfl
  rw [e]
  have e1 : (cQ N Y / u : ℚ) * u = cQ N Y := div_mul_cancel₀ _ hu.ne'
  have e2 : (cE N Y / u : ℚ) * u = cE N Y := div_mul_cancel₀ _ hu.ne'
  push_cast
  nlinarith

/-- Triples with three vertices of weight two. -/
lemma heavy_le {Y₁ Y₂ : N.P} (hne : Y₁ ≠ Y₂) {f : ℕ}
    (hf : pp N w Y₁ + pp N w Y₂ + f = (univ.filter fun x => w x = 2).card) :
    ((univ.filter fun t => ∀ x ∈ τ t, w x = 2).card : ℚ) / u ≤
      cE N Y₁ / u + cE N Y₂ / u + cL N Y₁ / u + cL N Y₂ / u + f * (2 * n - 2) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set F := univ.filter fun x => w x = 2 ∧ N.π x ≠ Y₁ ∧ N.π x ≠ Y₂ with hF
  have hFc : F.card = f := by
    have e : (univ.filter fun x => w x = 2) = ((univ.filter fun x => N.π x = Y₁ ∧ w x = 2) ∪
        (univ.filter fun x => N.π x = Y₂ ∧ w x = 2)) ∪ F := by
      ext x; simp only [hF, mem_union, mem_filter, mem_univ, true_and]; tauto
    rw [e, card_union_of_disjoint, card_union_of_disjoint] at hf
    · simp only [pp] at hf; omega
    · rw [disjoint_left]; intro x h1 h2
      exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
    · rw [disjoint_left]; intro x h1 h2
      simp only [hF, mem_union, mem_filter, mem_univ, true_and] at h1 h2; tauto
  have h1 : (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card ≤
      cE N Y₁ + cE N Y₂ + cL N Y₁ + cL N Y₂ + ∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card := by
    simp only [card_filter]
    rw [sum_comm (s := F), cE, cE, cL, cL, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases ht : ∀ x ∈ τ t, w x = 2
    swap
    · rw [ite_eq_right ht]; exact Nat.zero_le _
    rw [ite_eq_left ht]
    by_cases hx : ∃ x ∈ τ t, x ∈ F
    · obtain ⟨x, hx, hxF⟩ := hx
      have := single_le_sum (f := fun x => if x ∈ τ t then 1 else 0) (fun _ _ => Nat.zero_le _) hxF
      simp only [hx, ite_true] at this
      omega
    push Not at hx
    have h2 : ∀ x ∈ τ t, N.π x = Y₁ ∨ N.π x = Y₂ := fun x h => by
      have := hx x h
      simp only [hF, mem_filter, mem_univ, true_and, ht x h] at this; tauto
    have h3 : ct N Y₁ t + ct N Y₂ t = 3 := by
      rw [← H.card3 t, ct, ct, ← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (h2 x h).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
      · rw [disjoint_left]; intro x h1 h2
        exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    have h4 : 0 < ct N Y₁ t → 0 < ct N Y₂ t → (im N t).card = 2 := by
      intro a b
      have : im N t = {Y₁, Y₂} := by
        apply Subset.antisymm
        · intro Z hZ
          obtain ⟨x, hx, rfl⟩ := (mem_im N).1 hZ
          simpa using h2 x hx
        · intro Z hZ
          rcases mem_insert.1 hZ with rfl | hZ
          · exact (ct_pos N).1 a
          · rw [mem_singleton.1 hZ]; exact (ct_pos N).1 b
      rw [this, card_pair hne]
    have : ct N Y₁ t ≤ 3 := by omega
    have h5 : ct N Y₂ t = 3 - ct N Y₁ t := by omega
    rw [h5] at h4 ⊢
    generalize ct N Y₁ t = k at *
    interval_cases k
    · simp
    · simp [h4 (by norm_num) (by norm_num)]
    · simp [h4 (by norm_num) (by norm_num)]
    · simp
  have h2 : (∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card : ℕ) + 2 * u * f = f * (u * (n * 2)) := by
    rw [← hFc, mul_comm (2 * u), ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← smul_eq_mul F.card, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have := H.deg x
    rw [(mem_filter.1 hx).2.1] at this
    simpa using this
  have h1' : ((univ.filter fun t => ∀ x ∈ τ t, w x = 2).card : ℚ) ≤
      cE N Y₁ + cE N Y₂ + cL N Y₁ + cL N Y₂ + (∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card : ℕ) := by
    exact_mod_cast h1
  have h2' : ((∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card : ℕ) : ℚ) + 2 * u * f = f * (u * (n * 2)) := by
    exact_mod_cast h2
  rw [div_le_iff₀ hu]
  have e : ∀ k : ℕ, (k / u : ℚ) * u = k := fun k => div_mul_cancel₀ _ hu.ne'
  simp only [add_mul, e]
  nlinarith

end

end StraightOdd
