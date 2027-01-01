import StraightRot.Rainbow

/-! Disjoint pairs, one from each of several pairings, if each pairing has `4 m - 4` points: they exist,
or all pairings live on the same points (`STRAIGHT_THREE.md`, section 5). -/

open Finset

set_option linter.unusedSectionVars false

namespace Straight

section
variable {J U : Type*} [Fintype J] [DecidableEq J] [DecidableEq U]
variable {N : J → Finset U} {μ : J → U → U}

/-- **Disjoint pairs, or one set of points.** -/
theorem rainbow_or (h1 : ∀ j, ∀ x ∈ N j, μ j x ∈ N j) (h2 : ∀ j, ∀ x ∈ N j, μ j (μ j x) = x)
    (h3 : ∀ j, ∀ x ∈ N j, μ j x ≠ x) (hc4 : ∀ j, (N j).card + 4 = 4 * Fintype.card J)
    (h4 : 2 ≤ Fintype.card J) :
    (∃ x : J → U, (∀ j, x j ∈ N j) ∧ ∀ i j, i ≠ j →
      Disjoint ({x i, μ i (x i)} : Finset U) {x j, μ j (x j)}) ∨ ∀ i j, N i = N j := by
  classical
  have hcard : ∀ j, 4 * Fintype.card J ≤ (N j).card + 4 := fun j => (hc4 j).ge
  obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u₀, -⟩ : (N j₀).Nonempty := card_pos.1 (by have := hcard j₀; omega)
  -- a largest choice
  let Q : ℕ → Prop := fun k => ∃ I x, Sel N μ I x ∧ I.card = k
  have hQ0 : Q 0 := ⟨∅, fun _ => u₀, ⟨fun i hi => absurd hi (notMem_empty i),
    fun i hi => absurd hi (notMem_empty i)⟩, rfl⟩
  have hQ : ∀ I x, Sel N μ I x → I.card ≤ Nat.findGreatest Q (Fintype.card J) := fun I x h =>
    Nat.le_findGreatest (card_le_univ _) ⟨I, x, h, rfl⟩
  obtain ⟨I, x, hS, hk⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le (Fintype.card J)) hQ0
  rw [← hk] at hQ
  by_cases hI : I = univ
  · subst hI
    exact Or.inl ⟨x, fun j => hS.1 j (mem_univ j), fun i j => hS.2 i (mem_univ i) j (mem_univ j)⟩
  refine Or.inr ?_
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_univ_iff_forall.2 hcon)
  obtain ⟨hc, s1, s2⟩ := hS.star h1 h2 h3 hcard hQ hj
  have hsub : ∀ l, usedPts μ (I.erase l) x ⊆ usedPts μ I x := fun l y hy => by
    obtain ⟨i, hi, hy⟩ := mem_used.1 hy
    exact mem_used.2 ⟨i, mem_of_mem_erase hi, hy⟩
  -- the partners in the class `j` of chosen points belong to every class
  have hpart : ∀ i ∈ I, ∀ l ∈ I, ∀ v, v = x i ∨ v = μ i (x i) → μ j v ∈ N l := by
    intro i hi l hl v hv
    by_cases hil : l = i
    · subst hil
      exact ((hS.exch h1 h2 h3 hcard hQ hj hi hv).1 _ (mem_union_left _ (by simp))).1
    set u := x i with hu
    have huN : u ∈ N i := hS.1 i hi
    have hu1 : u ∈ usedPts μ I x := mem_used.2 ⟨i, hi, Or.inl rfl⟩
    have hu2 : μ i u ∈ usedPts μ I x := mem_used.2 ⟨i, hi, Or.inr rfl⟩
    set y := μ j u with hy
    set y' := μ j (μ i u) with hy'
    have hyu : y ∉ usedPts μ I x := (s1 u hu1).2
    have hyu' : y' ∉ usedPts μ I x := (s1 _ hu2).2
    have hyy : y ≠ y' := fun h => h3 i u huN (by
      have := congrArg (μ j) h
      rw [hy, hy', h2 j u (s1 u hu1).1, h2 j _ (s1 _ hu2).1] at this
      exact this.symm)
    -- the pairings `i` and `j` commute at `u`
    obtain ⟨p1, -⟩ := hS.exch h1 h2 h3 hcard hQ hj hi (Or.inl rfl)
    obtain ⟨-, p2⟩ := hS.exch h1 h2 h3 hcard hQ hj hi (Or.inr rfl)
    obtain ⟨hyN, hyi⟩ := p1 y (mem_union_left _ (by simp [hy, hu]))
    have hcomm : μ i y = y' := by
      have k := p2 y hyN (by
        rw [mem_union, mem_insert, mem_singleton]
        rintro ((h | h) | h)
        · exact hyu (by rw [h]; exact hu2)
        · exact hyy h
        · exact hyu (hsub i h))
      rw [mem_union, mem_insert, mem_singleton] at k hyi
      rcases k with (h | h) | h
      · exfalso
        have := congrArg (μ i) h
        rw [h2 i y hyN, h2 i _ huN] at this
        exact hyu (by rw [this]; exact hu1)
      · exact h
      · exact absurd (Or.inr h) hyi
    -- the pair of `i` can be replaced by `{y, y'}`
    have hS' : Sel N μ I (Function.update x i y) := by
      have k := ((hS.mono (erase_subset i I)).add (notMem_erase i I) hyN (fun h => hyu (hsub i h))
        (by rw [hcomm]; exact fun h => hyu' (hsub i h))).1
      rwa [insert_erase hi] at k
    obtain ⟨q1, -⟩ := hS'.exch h1 h2 h3 hcard hQ hj hl (Or.inl rfl)
    have hil' : i ∈ I.erase l := mem_erase.2 ⟨fun h => hil h.symm, hi⟩
    rcases hv with rfl | rfl
    · exact (q1 y (mem_union_right _ (mem_used.2 ⟨i, hil', Or.inl (by rw [Function.update_self])⟩))).1
    · exact (q1 y' (mem_union_right _ (mem_used.2 ⟨i, hil', Or.inr (by
        rw [Function.update_self, hcomm])⟩))).1
  have huse : ∀ l ∈ I, ∀ w ∈ usedPts μ I x, w ∈ N l := by
    intro l hl w hw
    obtain ⟨i, hi, hw⟩ := mem_used.1 hw
    by_cases hil : i = l
    · subst hil
      rcases hw with rfl | rfl
      exacts [hS.1 _ hi, h1 _ _ (hS.1 _ hi)]
    · exact ((hS.exch h1 h2 h3 hcard hQ hj hl (Or.inl rfl)).1 w (mem_union_right _
        (mem_used.2 ⟨i, mem_erase.2 ⟨hil, hi⟩, hw⟩))).1
  have key : ∀ l, N l = N j := by
    intro l
    by_cases hl : l ∈ I
    · refine (eq_of_subset_of_card_le (fun w hw => ?_) (by have := hc4 l; have := hc4 j; omega)).symm
      by_cases hwV : w ∈ usedPts μ I x
      · exact huse l hl w hwV
      · obtain ⟨i, hi, h⟩ := mem_used.1 (s2 w hw hwV)
        rw [← h2 j w hw]
        exact hpart i hi l hl _ h
    · by_cases hlj : l = j
      · rw [hlj]
      · have h5 : (insert l (insert j I)).card ≤ Fintype.card J := card_le_univ _
        rw [card_insert_of_notMem (by rw [mem_insert]; tauto), card_insert_of_notMem hj] at h5
        omega
  exact fun i l => (key i).trans (key l).symm

end

end Straight
