import PancakeBounds.AttachCount

/-!
# Offsets inside the slots

Agent `i` starts at tick `o i` of its slot and runs its row `k` at tick `o i + k`. `w i k` is the surplus of outputs over inputs in this row. The
offsets can be chosen (after everything else) such that the surplus of the single ticks is not much more than the surplus of the slots.
-/

namespace Pancake.FT.Att
open Finset Restart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem offsets_tick {M B b T : ℕ} (hT : 0 < T) (slot : ι → Fin M) (w : ι → Fin B → ℤ) (hw : ∀ i k, |w i k| ≤ b) :
    ∃ o : ι → Fin T, ∀ (s : Fin M) (u : ℕ),
      |(∑ i, ∑ k : Fin B, (w i k : ℚ) * ind (slot i = s ∧ (o i).val + k = u)) -
        ∑ k : Fin B, ind (k.val ≤ u ∧ u < T + k) * ((∑ i, (w i k : ℚ) * ind (slot i = s)) / T)| ≤
        B * ((2 * b + 1) ^ B * b : ℕ) := by
  classical
  let code : ι → Fin B → Fin (2 * b + 1) := fun i k => ⟨(w i k + b).toNat, by have := abs_le.1 (hw i k); omega⟩
  have hcode : ∀ i k, (w i k : ℚ) = ((code i k).val : ℚ) - b := by
    intro i k
    have h1 := abs_le.1 (hw i k)
    have h2 : ((w i k + b).toNat : ℤ) = w i k + b := Int.toNat_of_nonneg (by omega)
    have h3 : (((w i k + b).toNat : ℤ) : ℚ) = ((w i k + b : ℤ) : ℚ) := by rw [h2]
    push_cast at h3
    simp only [code]; linarith
  obtain ⟨o, ho⟩ := balanced (fun i => (slot i, code i)) hT
  refine ⟨o, fun s u => ?_⟩
  -- one row number
  have split : ∀ (k : Fin B) (p : ι → Prop), ∑ i, (w i k : ℚ) * ind (slot i = s ∧ p i) =
      ∑ τ : Fin B → Fin (2 * b + 1), ((τ k).val - b : ℚ) * ∑ i, ind ((slot i, code i) = (s, τ) ∧ p i) := by
    intro k p
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem (code i) (mem_univ _)]
    · rw [hcode]; congr 2; simp
    · intro τ _ hτ
      rw [ind_neg, mul_zero]
      rintro ⟨h, -⟩; exact hτ (Prod.ext_iff.1 h).2.symm
  have one : ∀ k : Fin B, |(∑ i, (w i k : ℚ) * ind (slot i = s ∧ (o i).val + k = u)) -
      ind (k.val ≤ u ∧ u < T + k) * ((∑ i, (w i k : ℚ) * ind (slot i = s)) / T)| ≤ ((2 * b + 1) ^ B * b : ℕ) := by
    intro k
    by_cases hk : k.val ≤ u ∧ u < T + k
    · have e1 : ∀ i, ((slot i = s ∧ (o i).val + k = u) ↔ (slot i = s ∧ o i = ⟨u - k, by omega⟩)) := by
        intro i; rw [Fin.ext_iff (a := o i)]; change _ ↔ _ ∧ (o i).val = u - k.val; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [sum_congr rfl fun i _ => by rw [propext (e1 i)]]
      have e2 : ∑ i, (w i k : ℚ) * ind (slot i = s) = ∑ i, (w i k : ℚ) * ind (slot i = s ∧ True) := by simp
      rw [ind_pos hk, one_mul, e2, split k, split k, sum_div, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ τ : Fin B → Fin (2 * b + 1), |((τ k).val - b : ℚ) * ∑ i, ind ((slot i, code i) = (s, τ) ∧ o i = ⟨u - k, by omega⟩) -
          ((τ k).val - b : ℚ) * (∑ i, ind ((slot i, code i) = (s, τ) ∧ True)) / T| ≤ b := by
        intro τ
        have h1 := ho (s, τ) ⟨u - k, by omega⟩
        simp only [and_true]
        rw [mul_div_assoc, ← mul_sub, abs_mul]
        have h2 : |((τ k).val - b : ℚ)| ≤ b := by
          have : ((τ k).val : ℚ) ≤ 2 * b := by exact_mod_cast Nat.lt_succ_iff.1 (τ k).2
          have h0 : (0 : ℚ) ≤ (τ k).val := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith
        calc _ ≤ (b : ℚ) * 1 := mul_le_mul h2 h1 (abs_nonneg _) (Nat.cast_nonneg _)
          _ = _ := mul_one _
      refine (sum_le_sum fun τ _ => this τ).trans ?_
      simp
    · rw [ind_neg hk, zero_mul, sub_zero, sum_congr rfl fun i _ => by
        rw [ind_neg fun h => hk ⟨by omega, by have := (o i).2; omega⟩, mul_zero]]
      simp only [sum_const_zero, abs_zero]; positivity
  rw [sum_comm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => one k).trans ?_)
  simp

/-- **Good offsets.** -/
theorem offsets {M B b T : ℕ} (hT : 0 < T) (slot : ι → Fin M) (w : ι → Fin B → ℤ) (hw : ∀ i k, |w i k| ≤ b) :
    ∃ o : ι → Fin T, ∑ s : Fin M, ∑ u ∈ range (T + B), |∑ i, ∑ k : Fin B, (w i k : ℚ) * ind (slot i = s ∧ (o i).val + k = u)| ≤
      ∑ s : Fin M, |∑ i, (∑ k, (w i k : ℚ)) * ind (slot i = s)| + 2 * B * (Fintype.card ι * (B * b)) / T +
        M * ((T + B) * (B * ((2 * b + 1) ^ B * b : ℕ))) := by
  classical
  obtain ⟨o, ho⟩ := offsets_tick hT slot w hw
  refine ⟨o, ?_⟩
  have hT0 : (0 : ℚ) < T := by exact_mod_cast hT
  set c : ℚ := B * ((2 * b + 1) ^ B * b : ℕ)
  let W : Fin M → Fin B → ℚ := fun s k => ∑ i, (w i k : ℚ) * ind (slot i = s)
  let D : Fin M → ℚ := fun s => ∑ i, (∑ k, (w i k : ℚ)) * ind (slot i = s)
  let V : Fin M → ℚ := fun s => ∑ k, |W s k|
  have hD : ∀ s, D s = ∑ k, W s k := fun s => by
    simp only [D, W, sum_mul]; exact sum_comm
  have tick : ∀ s u, |∑ i, ∑ k : Fin B, (w i k : ℚ) * ind (slot i = s ∧ (o i).val + k = u)| ≤
      |D s| / T * ind (u < T) + V s / T * ind (u < B ∨ T ≤ u) + c := by
    intro s u
    have h1 := ho s u
    have h2 : |∑ k : Fin B, ind (k.val ≤ u ∧ u < T + k) * (W s k / T)| ≤ |D s| / T * ind (u < T) + V s / T * ind (u < B ∨ T ≤ u) := by
      by_cases hu : u < B ∨ T ≤ u
      · rw [ind_pos hu, mul_one]
        have h3 : |∑ k : Fin B, ind (k.val ≤ u ∧ u < T + k) * (W s k / T)| ≤ V s / T := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          simp only [V, sum_div]
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_div, abs_of_pos hT0, abs_of_nonneg (ind_nonneg _)]
          exact mul_le_of_le_one_left (by positivity) (ind_le_one _)
        have h4 : 0 ≤ |D s| / T * ind (u < T) := mul_nonneg (by positivity) (ind_nonneg _)
        linarith
      · rw [not_or, not_lt, not_le] at hu
        rw [ind_pos hu.2, ind_neg (by omega : ¬ (u < B ∨ T ≤ u)), mul_one, mul_zero, add_zero]
        rw [sum_congr rfl fun (k : Fin B) _ => by rw [ind_pos ⟨by omega, by omega⟩, one_mul]]
        rw [← sum_div, ← hD, abs_div, abs_of_pos hT0]
    have h5 := abs_sub_abs_le_abs_sub (∑ i, ∑ k : Fin B, (w i k : ℚ) * ind (slot i = s ∧ (o i).val + k = u))
      (∑ k : Fin B, ind (k.val ≤ u ∧ u < T + k) * (W s k / T))
    have h6 := h5.trans h1
    linarith
  have hV : ∑ s, V s ≤ Fintype.card ι * (B * b) := by
    calc ∑ s, V s ≤ ∑ s, ∑ k, ∑ i, |(w i k : ℚ)| * ind (slot i = s) := by
          refine sum_le_sum fun s _ => sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (ind_nonneg _)]
      _ = ∑ i, ∑ k, ∑ s, |(w i k : ℚ)| * ind (slot i = s) := by
          rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ ≤ ∑ _i : ι, ∑ _k : Fin B, (b : ℚ) := by
          refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
          rw [← mul_sum, sum_eq_single_of_mem (slot i) (mem_univ _) fun s _ hs => ind_neg fun h => hs h.symm, ind_pos rfl, mul_one]
          exact_mod_cast hw i k
      _ = _ := by simp
  have u1 : ∑ u ∈ range (T + B), ind (u < T) ≤ T := by
    rw [sum_ind]
    have : ((range (T + B)).filter fun u => u < T) ⊆ range T := fun u hu => mem_range.2 (mem_filter.1 hu).2
    exact_mod_cast (card_le_card this).trans (card_range T).le
  have u2 : ∑ u ∈ range (T + B), ind (u < B ∨ T ≤ u) ≤ 2 * B := by
    rw [sum_ind]
    have : ((range (T + B)).filter fun u => u < B ∨ T ≤ u) ⊆ range B ∪ Ico T (T + B) := by
      intro u hu
      simp only [mem_filter, mem_range, mem_union, mem_Ico] at hu ⊢; omega
    have h := (card_le_card this).trans (card_union_le _ _)
    rw [card_range, Nat.card_Ico] at h
    have h : ((range (T + B)).filter fun u => u < B ∨ T ≤ u).card ≤ 2 * B := by omega
    exact_mod_cast h
  have hV0 : ∀ s, 0 ≤ V s := fun s => sum_nonneg fun _ _ => abs_nonneg _
  have slotsum : ∀ s, ∑ u ∈ range (T + B), |∑ i, ∑ k : Fin B, (w i k : ℚ) * ind (slot i = s ∧ (o i).val + k = u)| ≤
      |D s| + 2 * B / T * V s + (T + B) * c := by
    intro s
    refine (sum_le_sum fun u _ => tick s u).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have a1 : |D s| / T * ∑ u ∈ range (T + B), ind (u < T) ≤ |D s| := by
      calc _ ≤ |D s| / T * T := mul_le_mul_of_nonneg_left u1 (by positivity)
        _ = _ := div_mul_cancel₀ _ hT0.ne'
    have a2 : V s / T * ∑ u ∈ range (T + B), ind (u < B ∨ T ≤ u) ≤ 2 * B / T * V s := by
      calc _ ≤ V s / T * (2 * B) := mul_le_mul_of_nonneg_left u2 (div_nonneg (hV0 s) hT0.le)
        _ = _ := by ring
    push_cast; linarith
  refine (sum_le_sum fun s _ => slotsum s).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have a3 : 2 * B / T * ∑ s, V s ≤ 2 * B * (Fintype.card ι * (B * b)) / T := by
    calc _ ≤ 2 * (B : ℚ) / T * (Fintype.card ι * (B * b)) := mul_le_mul_of_nonneg_left hV (by positivity)
      _ = _ := by ring
  linarith

end Pancake.FT.Att
