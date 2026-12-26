import Sorting.SweepOrder

/-!
# A bound for the number of carries

This is the first item of section 5 of `sorting/computer-tests/README.md`. `n + 1` pancakes `0, …, n` start in
order at the places `0, …, n` and are rearranged by `k` left sweeps without wasted swaps. A pancake is
*carried* in a sweep if it moves left at least once in it.

Main result: `carries_le`. Pancake `x` is carried in at most `min(L, k - R)` sweeps, where `L` and `R` are
the numbers of left and right moves that it needs.
-/

namespace Big3Sort
open Finset

/-! ## Definitions -/

/-- Swap at the gaps `I`, one after the other. -/
def doSwaps : List ℕ → Row → Row
  | [], σ => σ
  | i :: I, σ => doSwaps I (swapAt i σ)

/-- No swap is wasted: each one moves the larger pancake to the left. -/
def Unwasted : List ℕ → Row → Prop
  | [], _ => True
  | i :: I, σ => σ i < σ (i + 1) ∧ Unwasted I (swapAt i σ)

/-- How often pancake `x` moves left. -/
def lefts (x : ℕ) : List ℕ → Row → ℕ
  | [], _ => 0
  | i :: I, σ => (if σ (i + 1) = x then 1 else 0) + lefts x I (swapAt i σ)

/-- How often pancake `x` moves right. -/
def rights (x : ℕ) : List ℕ → Row → ℕ
  | [], _ => 0
  | i :: I, σ => (if σ i = x then 1 else 0) + rights x I (swapAt i σ)

/-- A left sweep over `n + 1` places without wasted swaps: some gaps in decreasing order. -/
def IsLeftSweep (n : ℕ) (I : List ℕ) (σ : Row) : Prop := I.Pairwise (· > ·) ∧ (∀ i ∈ I, i < n) ∧ Unwasted I σ

/-- All sweeps `Is`, done one after the other, are left sweeps without wasted swaps. -/
def LeftSweeps (n : ℕ) : List (List ℕ) → Row → Prop
  | [], _ => True
  | I :: Is, σ => IsLeftSweep n I σ ∧ LeftSweeps n Is (doSwaps I σ)

/-- The row after the sweeps. -/
def result : List (List ℕ) → Row → Row
  | [], σ => σ
  | I :: Is, σ => result Is (doSwaps I σ)

/-- In how many of the sweeps pancake `x` is carried. -/
def carries (x : ℕ) : List (List ℕ) → Row → ℕ
  | [], _ => 0
  | I :: Is, σ => (if 0 < lefts x I σ then 1 else 0) + carries x Is (doSwaps I σ)

/-- `L`: the number of smaller pancakes behind `x` in the row `τ`. -/
def needLeft (n : ℕ) (τ : Row) (x : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter fun ab => ab.1 < ab.2 ∧ τ ab.1 = x ∧ τ ab.2 < x).card

/-- `R`: the number of larger pancakes in front of `x` in the row `τ`. -/
def needRight (n : ℕ) (τ : Row) (x : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter fun ab => ab.2 < ab.1 ∧ τ ab.1 = x ∧ x < τ ab.2).card

/-! ## One swap -/

theorem swap_lt {i a b : ℕ} : Equiv.swap i (i + 1) a < Equiv.swap i (i + 1) b ↔
    (a < b ∧ ¬ (a = i ∧ b = i + 1)) ∨ (a = i + 1 ∧ b = i) := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> omega

theorem swap_mem {n i a : ℕ} (hi : i < n) : Equiv.swap i (i + 1) a < n + 1 ↔ a < n + 1 := by
  simp only [Equiv.swap_apply_def]; split_ifs <;> omega

/-- Count pairs after a swap by moving the pairs along. -/
theorem card_swap {n i : ℕ} (hi : i < n) (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    ((range (n + 1) ×ˢ range (n + 1)).filter fun ab => P ab.1 ab.2).card =
      ((range (n + 1) ×ˢ range (n + 1)).filter fun ab =>
        P (Equiv.swap i (i + 1) ab.1) (Equiv.swap i (i + 1) ab.2)).card := by
  refine card_bij' (fun ab _ => (Equiv.swap i (i + 1) ab.1, Equiv.swap i (i + 1) ab.2))
    (fun ab _ => (Equiv.swap i (i + 1) ab.1, Equiv.swap i (i + 1) ab.2)) ?_ ?_ ?_ ?_
  · intro ab h
    simp only [mem_filter, mem_product, mem_range, swap_mem hi, Equiv.swap_apply_self] at h ⊢
    exact h
  · intro ab h
    simp only [mem_filter, mem_product, mem_range, swap_mem hi] at h ⊢
    exact h
  · intro ab _; simp
  · intro ab _; simp

theorem needLeft_swap {n i : ℕ} (hi : i < n) {σ : Row} (h : σ i < σ (i + 1)) (x : ℕ) :
    needLeft n (swapAt i σ) x = (if σ (i + 1) = x then 1 else 0) + needLeft n σ x := by
  unfold needLeft
  rw [card_swap hi fun a b => a < b ∧ swapAt i σ a = x ∧ swapAt i σ b < x]
  simp only [swapAt, Equiv.swap_apply_self, swap_lt]
  split_ifs with q
  · rw [Nat.add_comm 1, ← card_insert_of_notMem (a := (i + 1, i))]
    · congr 1
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_range, mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨m, h1 | h1, h2⟩
        · exact .inr ⟨m, h1.1, h2⟩
        · exact .inl h1
      · rintro (⟨rfl, rfl⟩ | ⟨m, h1, h2⟩)
        · exact ⟨by omega, .inr ⟨rfl, rfl⟩, q, by omega⟩
        · refine ⟨m, .inl ⟨h1, ?_⟩, h2⟩
          rintro ⟨rfl, rfl⟩; omega
    · simp
  · rw [zero_add]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_range]
    constructor
    · rintro ⟨m, h1 | h1, h2⟩
      · exact ⟨m, h1.1, h2⟩
      · exact absurd (h1.1 ▸ h2.1) q
    · rintro ⟨m, h1, h2⟩
      refine ⟨m, .inl ⟨h1, ?_⟩, h2⟩
      rintro ⟨rfl, rfl⟩; omega

theorem needRight_swap {n i : ℕ} (hi : i < n) {σ : Row} (h : σ i < σ (i + 1)) (x : ℕ) :
    needRight n (swapAt i σ) x = (if σ i = x then 1 else 0) + needRight n σ x := by
  unfold needRight
  rw [card_swap hi fun a b => b < a ∧ swapAt i σ a = x ∧ x < swapAt i σ b]
  simp only [swapAt, Equiv.swap_apply_self, swap_lt]
  split_ifs with q
  · rw [Nat.add_comm 1, ← card_insert_of_notMem (a := (i, i + 1))]
    · congr 1
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_range, mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨m, h1 | h1, h2⟩
        · exact .inr ⟨m, h1.1, h2⟩
        · exact .inl ⟨h1.2, h1.1⟩
      · rintro (⟨rfl, rfl⟩ | ⟨m, h1, h2⟩)
        · exact ⟨by omega, .inr ⟨rfl, rfl⟩, q, by omega⟩
        · refine ⟨m, .inl ⟨h1, ?_⟩, h2⟩
          rintro ⟨rfl, rfl⟩; omega
    · simp
  · rw [zero_add]
    congr 1
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_range]
    constructor
    · rintro ⟨m, h1 | h1, h2⟩
      · exact ⟨m, h1.1, h2⟩
      · exact absurd (h1.2 ▸ h2.1) q
    · rintro ⟨m, h1, h2⟩
      refine ⟨m, .inl ⟨h1, ?_⟩, h2⟩
      rintro ⟨rfl, rfl⟩; omega

theorem swapAt_inj {i : ℕ} {σ : Row} (h : Function.Injective σ) : Function.Injective (swapAt i σ) :=
  h.comp (Equiv.injective _)

/-! ## One sweep -/

theorem sweep_needs {n : ℕ} (x : ℕ) : ∀ (I : List ℕ) {σ : Row}, (∀ i ∈ I, i < n) → Unwasted I σ →
    needLeft n (doSwaps I σ) x = lefts x I σ + needLeft n σ x ∧
    needRight n (doSwaps I σ) x = rights x I σ + needRight n σ x
  | [], σ, _, _ => by simp [doSwaps, lefts, rights]
  | i :: I, σ, h, ⟨h1, h2⟩ => by
    have hi := h i List.mem_cons_self
    obtain ⟨a, b⟩ := sweep_needs x I (fun j hj => h j (List.mem_cons_of_mem _ hj)) h2
    simp only [doSwaps, lefts, rights]
    rw [a, b, needLeft_swap hi h1, needRight_swap hi h1]
    omega

theorem doSwaps_inj : ∀ (I : List ℕ) {σ : Row}, Function.Injective σ → Function.Injective (doSwaps I σ)
  | [], _, h => h
  | _ :: I, _, h => doSwaps_inj I (swapAt_inj h)

/-- A pancake behind all remaining gaps does not move any more. -/
theorem untouched {x q : ℕ} : ∀ (I : List ℕ) {σ : Row}, Function.Injective σ → σ q = x → (∀ g ∈ I, g + 1 < q) →
    lefts x I σ = 0 ∧ rights x I σ = 0
  | [], _, _, _, _ => by simp [lefts, rights]
  | i :: I, σ, hσ, hq, h => by
    have hi := h i List.mem_cons_self
    have a1 : σ (i + 1) ≠ x := fun e => by have := hσ (e.trans hq.symm); omega
    have a2 : σ i ≠ x := fun e => by have := hσ (e.trans hq.symm); omega
    have := untouched I (swapAt_inj (i := i) hσ) ((swapAt_other σ (by omega) (by omega)).trans hq)
      (fun g hg => h g (List.mem_cons_of_mem _ hg))
    simp [lefts, rights, a1, a2, this]

/-- A pancake that is being carried is not passed any more. -/
theorem not_passed {x : ℕ} : ∀ (I : List ℕ) {σ : Row} {q : ℕ}, Function.Injective σ → σ q = x → I.Pairwise (· > ·) →
    (∀ g ∈ I, g + 1 ≤ q) → rights x I σ = 0
  | [], _, _, _, _, _, _ => rfl
  | i :: I, σ, q, hσ, hq, hp, h => by
    have hi := h i List.mem_cons_self
    rw [List.pairwise_cons] at hp
    have a2 : σ i ≠ x := fun e => by have := hσ (e.trans hq.symm); omega
    simp only [rights, a2, ite_false, zero_add]
    by_cases c : i + 1 = q
    · refine not_passed I (q := i) (swapAt_inj hσ) (by rw [swapAt_left, c, hq]) hp.2 fun g hg => ?_
      have := hp.1 g hg; omega
    · exact not_passed I (swapAt_inj hσ) ((swapAt_other σ (by omega) (by omega)).trans hq) hp.2
        fun g hg => h g (List.mem_cons_of_mem _ hg)

/-- In one sweep a pancake is passed at most once, and not at all if it is carried. -/
theorem pass_or_carry {x : ℕ} : ∀ (I : List ℕ) {σ : Row} {q : ℕ}, Function.Injective σ → σ q = x →
    I.Pairwise (· > ·) → (if 0 < lefts x I σ then 1 else 0) + rights x I σ ≤ 1
  | [], _, _, _, _, _ => by simp [lefts, rights]
  | i :: I, σ, q, hσ, hq, hp => by
    rw [List.pairwise_cons] at hp
    by_cases c1 : q = i
    · subst c1
      have a : σ (q + 1) ≠ x := fun e => by have := hσ (e.trans hq.symm); omega
      obtain ⟨b1, b2⟩ := untouched I (q := q + 1) (x := x) (swapAt_inj (i := q) hσ) (by rw [swapAt_right, hq])
        fun g hg => by have := hp.1 g hg; omega
      simp [lefts, rights, a, hq, b1, b2]
    by_cases c2 : q = i + 1
    · subst c2
      have a : σ i ≠ x := fun e => by have := hσ (e.trans hq.symm); omega
      have := not_passed I (q := i) (x := x) (swapAt_inj (i := i) hσ) (by rw [swapAt_left, hq]) hp.2
        fun g hg => by have := hp.1 g hg; omega
      simp [lefts, rights, a, hq, this]
    · have a1 : σ (i + 1) ≠ x := fun e => c2 (hσ (e.trans hq.symm)).symm
      have a2 : σ i ≠ x := fun e => c1 (hσ (e.trans hq.symm)).symm
      have := pass_or_carry I (swapAt_inj (i := i) hσ) ((swapAt_other σ c1 c2).trans hq) hp.2
      simpa [lefts, rights, a1, a2] using this

/-! ## All sweeps -/

theorem result_inj : ∀ (Is : List (List ℕ)) {σ : Row}, Function.Injective σ → Function.Injective (result Is σ)
  | [], _, h => h
  | I :: Is, _, h => result_inj Is (doSwaps_inj I h)

theorem doSwaps_surj : ∀ (I : List ℕ) {σ : Row}, Function.Surjective σ → Function.Surjective (doSwaps I σ)
  | [], _, h => h
  | _ :: I, _, h => doSwaps_surj I (h.comp (Equiv.surjective _))

theorem carries_core {n : ℕ} (x : ℕ) : ∀ (Is : List (List ℕ)) {σ : Row}, Function.Bijective σ → LeftSweeps n Is σ →
    carries x Is σ + needLeft n σ x ≤ needLeft n (result Is σ) x ∧
    carries x Is σ + needRight n (result Is σ) x ≤ Is.length + needRight n σ x
  | [], _, _, _ => by simp [carries, result]
  | I :: Is, σ, hσ, ⟨⟨h1, h2, h3⟩, h4⟩ => by
    obtain ⟨a, b⟩ := carries_core x Is ⟨doSwaps_inj I hσ.1, doSwaps_surj I hσ.2⟩ h4
    obtain ⟨c, d⟩ := sweep_needs x I h2 h3
    obtain ⟨q, hq⟩ := hσ.2 x
    have e := pass_or_carry I hσ.1 hq h1
    simp only [carries, result, List.length_cons]
    constructor
    · split_ifs <;> omega
    · omega

/-- **Bound for the carries.** After `k = Is.length` left sweeps without wasted swaps, starting from the
sorted row, pancake `x` has been carried in at most `min(L, k - R)` of them. Here `L` and `R` are the numbers
of left and right moves that `x` needs to get to its place in the final row. -/
theorem carries_le {n : ℕ} (x : ℕ) (Is : List (List ℕ)) (h : LeftSweeps n Is id) :
    let τ := result Is id
    needRight n τ x ≤ Is.length ∧ carries x Is id ≤ min (needLeft n τ x) (Is.length - needRight n τ x) := by
  obtain ⟨a, b⟩ := carries_core x Is Function.bijective_id h
  have e : needRight n id x = 0 := by
    unfold needRight
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨u, v⟩ _ ⟨h1, h2, h3⟩
    simp only [id] at h1 h2 h3; omega
  rw [e] at b
  exact ⟨by omega, le_min (by omega) (by omega)⟩

end Big3Sort

#print axioms Big3Sort.carries_le
