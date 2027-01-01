import StraightThree.Block

/-! Three hexagons at every point: a partition and blocks with a large deficit are trivial
(`STRAIGHT_THREE.md`, section 2). -/

namespace StraightThree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open StraightOdd (cf Wt cf_compl Wt_compl)
open ExplodeSharp (pw)
open Classical

section
variable {V T P I : Type u} [Fintype V] [Fintype T] [Fintype P] [Fintype I] {τ : T → Finset V}
  {π : V → P} {b : T → I} {w : V → ℕ}

/-- The partition `π` and the blocks show that there are not `|V|/2` independent triples. -/
def Ineq (τ : T → Finset V) (π : V → P) (b : T → I) : Prop :=
  Fintype.card V + 2 + ∑ i, wt (PB τ π b i).card ≤ 2 * Fintype.card P

lemma PB_empty {i : I} (h : TB τ π b i = ∅) : PB τ π b i = ∅ := by rw [PB, h, biUnion_empty]

lemma PB_three {i : I} (h : (TB τ π b i).Nonempty) : 3 ≤ (PB τ π b i).card := by
  obtain ⟨t, ht⟩ := h
  have h1 : ((τ t).image π).card = 3 := (mem_TB.1 ht).1
  rw [← h1]
  exact card_le_card fun Y hY => mem_PB.2 ⟨t, ht, hY⟩

lemma sum_rY : ∑ Y, rY τ π b Y = ∑ i, (PB τ π b i).card := by
  simp only [rY, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]; congr 1; ext Y; simp

/-- **The count**, if all blocks have an even number of parts. -/
theorem discharge (H : Sys3 τ w) (hs : Function.Surjective π) (h : Ineq τ π b)
    (hg : ∀ i, (TB τ π b i).Nonempty → Even (PB τ π b i).card ∧ 2 ≤ (TB τ π b i).card ∧
      ∀ Y, (∀ t ∈ TB τ π b i, Y ∈ (τ t).image π) → 3 ≤ (TB τ π b i).card) :
    Function.Injective π ∧ ∃ i, PB τ π b i = univ := by
  set J := univ.filter fun i => (TB τ π b i).Nonempty with hJ
  have hJm : ∀ i, i ∈ J ↔ (TB τ π b i).Nonempty := fun i => by simp [hJ]
  have hwt : ∀ i, wt (PB τ π b i).card + 2 * (if i ∈ J then 1 else 0) = (PB τ π b i).card := by
    intro i
    by_cases hi : i ∈ J
    · have h1 := PB_three ((hJm i).1 hi)
      have h2 := Nat.even_iff.1 (hg i ((hJm i).1 hi)).1
      rw [ite_eq_left hi]; unfold wt; omega
    · rw [ite_eq_right hi, PB_empty (not_nonempty_iff_eq_empty.1 fun h => hi ((hJm i).2 h)),
        card_empty]; simp [wt]
  have h1 : ∑ i, wt (PB τ π b i).card + 2 * J.card = ∑ i, (PB τ π b i).card := by
    have e : J.card = ∑ i, if i ∈ J then 1 else 0 := by rw [← card_filter]; congr 1; ext i; simp
    rw [e, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hwt i
  -- all payments
  have h2 : ∑ i, ∑ Y, mY τ π b w i Y + 6 * Fintype.card P ≤
      3 * ∑ i, (PB τ π b i).card + 3 * Fintype.card T := by
    rw [sum_comm, ← sum_rY, ← sum_units (π := π) H.card3, mul_sum, ← sum_add_distrib, ← card_univ,
      card_eq_sum_ones, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => part_pays H hs Y
  have h3 := card_T H
  unfold Ineq at h
  have h4 : ∑ i, ∑ Y, mY τ π b w i Y + 3 ≤ 6 * J.card := by omega
  have h5 : ∑ i ∈ J, ∑ Y, mY τ π b w i Y ≤ ∑ i, ∑ Y, mY τ π b w i Y := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hpay := fun i hi => block_pays (b := b) H hs i (hg i ((hJm i).1 hi)).2.1 (hg i ((hJm i).1 hi)).2.2
  obtain ⟨j, hj, hj6⟩ : ∃ j ∈ J, ¬ 6 ≤ ∑ Y, mY τ π b w j Y := by
    by_contra hcon
    push Not at hcon
    have := card_nsmul_le_sum J _ 6 hcon
    rw [smul_eq_mul] at this
    omega
  have hall := (hpay j hj).resolve_left hj6
  have hsT := fun Y => sum_tY (b := b) (π := π) H.card3 Y
  have htwo : ∀ i, i ≠ j → ∀ Y, tY τ π b i Y + tY τ π b j Y ≤ sY τ π Y := by
    intro i hij Y
    rw [← hsT Y, ← sum_pair (f := fun i => tY τ π b i Y) hij]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hone : ∀ Y, tY τ π b j Y ≤ sY τ π Y := fun Y => by
    rw [← hsT Y]; exact single_le_sum (f := fun i => tY τ π b i Y) (fun _ _ => Nat.zero_le _) (mem_univ j)
  -- the other blocks get enough
  have hother : ∀ i ∈ J.erase j, 6 ≤ ∑ Y, mY τ π b w i Y := by
    intro i hi
    obtain ⟨hij, hiJ⟩ := mem_erase.1 hi
    refine (hpay i hiJ).resolve_right fun h6 => ?_
    obtain ⟨t, ht⟩ := (hJm i).1 hiJ
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [H.card3 t]; decide : 0 < (τ t).card)
    have k1 := h6 (π x)
    have k2 := hall (π x)
    have k3 := htwo i hij (π x)
    unfold Inn at k1 k2
    omega
  have h6 : ∑ Y, mY τ π b w j Y ≤ 3 := by
    have k1 := card_nsmul_le_sum (J.erase j) _ 6 hother
    rw [smul_eq_mul, card_erase_of_mem hj] at k1
    rw [← add_sum_erase _ _ hj] at h5
    have := card_pos.2 ⟨j, hj⟩
    omega
  have h7 : ∀ Y, lY τ π Y + iY τ π Y + sY τ π Y = tY τ π b j Y := by
    have k1 : ∑ Y, mY τ π b w j Y = ∑ Y, (lY τ π Y + iY τ π Y + sY τ π Y - tY τ π b j Y) + ∑ Y, pY π w Y := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun Y _ => ?_
      have k2 := hall Y
      have k3 := hone Y
      unfold Inn at k2
      rw [mY, min_eq_right k2.le]; omega
    have k2 : ∑ Y, pY π w Y = 3 := by
      rw [← H.two, pw, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      refine sum_congr rfl fun Y _ => ?_
      rw [pY]; congr 1; ext x; simp [and_comm]
    have k3 : ∑ Y, (lY τ π Y + iY τ π Y + sY τ π Y - tY τ π b j Y) = 0 := by omega
    intro Y
    have k4 := (sum_eq_zero_iff.1 k3) Y (mem_univ Y)
    have k5 := hone Y
    omega
  have hPB : PB τ π b j = univ := by
    refine eq_univ_of_forall fun Y => tY_pos.1 ?_
    have := hall Y
    unfold Inn at this
    omega
  have hJ1 : J = {j} := by
    refine eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => ?_⟩
    by_contra hij
    obtain ⟨t, ht⟩ := (hJm i).1 hi
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [H.card3 t]; decide : 0 < (τ t).card)
    have k1 : 0 < tY τ π b i (π x) := tY_pos.2 (mem_PB.2 ⟨t, ht, mem_image_of_mem _ hx⟩)
    have k2 := htwo i hij (π x)
    have k3 := h7 (π x)
    omega
  have h8 : ∑ i, (PB τ π b i).card = Fintype.card P := by
    rw [← card_univ, ← hPB]
    refine sum_eq_single j (fun i _ hij => ?_) (by simp)
    have : i ∉ J := by rw [hJ1, mem_singleton]; exact hij
    rw [PB_empty (not_nonempty_iff_eq_empty.1 fun h => this ((hJm i).2 h)), card_empty]
  rw [hJ1, card_singleton] at h1
  exact ⟨((Fintype.bijective_iff_surjective_and_card π).2
    ⟨hs, le_antisymm (by omega) (Fintype.card_le_of_surjective π hs)⟩).1, j, hPB⟩

end

end StraightThree
