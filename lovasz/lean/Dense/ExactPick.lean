import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Iterated pigeonhole: among many objects there are pairs `(a k, b k)` such that the differences
`a k - b k` have almost inner product zero, for a bounded "inner product" `φ`. -/

namespace Dense

/-- the number of objects needed for `S` pairs -/
def cnt : ℕ → ℕ
  | 0 => 0
  | S + 1 => 34 * cnt S + 2

lemma cnt_15 : cnt 15 = 5684598700113554176062 := by norm_num [cnt]

theorem exists_pairs {α : Type*} [DecidableEq α] (φ : α → α → ℚ) {M : ℚ} (hM : 0 < M) :
    ∀ (S : ℕ) (T : Finset α), (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 0 ≤ φ x y ∧ φ x y ≤ 202 / 100 * M) →
      cnt S ≤ T.card → ∃ a b : Fin S → α, (∀ k, a k ∈ T ∧ b k ∈ T ∧ a k ≠ b k) ∧
        ∀ k l, k < l → |φ (a k) (a l) - φ (b k) (a l) - φ (a k) (b l) + φ (b k) (b l)| ≤ M / 8
  | 0, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | S + 1, T, hφ, hT => by
    simp only [cnt] at hT
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
    set R := (T.erase x).erase y with hR
    have hRc : 34 * cnt S ≤ R.card := by
      rw [hR, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx]
      omega
    have hRT : ∀ z ∈ R, z ∈ T ∧ x ≠ z ∧ y ≠ z := fun z hz => by
      simp only [hR, Finset.mem_erase] at hz
      exact ⟨hz.2.2, Ne.symm hz.2.1, Ne.symm hz.1⟩
    let key : α → ℤ := fun z => ⌊8 * (φ x z - φ y z) / M⌋
    have hkey : ∀ z ∈ R, key z ∈ Finset.Icc (-17 : ℤ) 16 := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hRT z hz
      have h4 := hφ x hx z h1 h2
      have h5 := hφ y hy z h1 h3
      rw [Finset.mem_Icc]
      constructor
      · refine Int.le_floor.2 ?_
        rw [le_div_iff₀ hM]; push_cast; linarith [h4.1, h5.2]
      · refine Int.lt_add_one_iff.1 (Int.floor_lt.2 ?_)
        rw [div_lt_iff₀ hM]; push_cast; linarith [h4.2, h5.1]
    obtain ⟨n, hn⟩ : ∃ n, cnt S ≤ (R.filter fun z => key z = n).card := by
      by_contra! h
      rcases Nat.eq_zero_or_pos (cnt S) with h0 | h0
      · exact absurd (h 0) (by omega)
      have h1 := Finset.card_eq_sum_card_fiberwise hkey
      have h2 := Finset.sum_lt_sum_of_nonempty (s := Finset.Icc (-17 : ℤ) 16) ⟨0, by simp⟩
        fun n _ => h n
      rw [Finset.sum_const, Int.card_Icc, smul_eq_mul] at h2
      norm_num at h2
      omega
    obtain ⟨a, b, h1, h2⟩ := exists_pairs φ hM S (R.filter fun z => key z = n)
      (fun u hu v hv => hφ u (hRT u (Finset.mem_filter.1 hu).1).1 v
        (hRT v (Finset.mem_filter.1 hv).1).1) hn
    refine ⟨Fin.cons x a, Fin.cons y b, fun k => ?_, fun k l hkl => ?_⟩
    · refine Fin.cases ⟨hx, hy, hxy⟩ (fun k => ?_) k
      simp only [Fin.cons_succ]
      exact ⟨(hRT _ (Finset.mem_filter.1 (h1 k).1).1).1,
        (hRT _ (Finset.mem_filter.1 (h1 k).2.1).1).1, (h1 k).2.2⟩
    · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hkl)
      refine Fin.cases (fun _ => ?_) (fun k hkl => ?_) k hkl
      · simp only [Fin.cons_succ, Fin.cons_zero]
        have e : key (a l) = key (b l) :=
          (Finset.mem_filter.1 (h1 l).1).2.trans (Finset.mem_filter.1 (h1 l).2.1).2.symm
        have h3 := (Int.abs_sub_lt_one_of_floor_eq_floor e).le
        rw [← sub_div, abs_div, abs_of_pos hM, div_le_one hM, ← mul_sub, abs_mul] at h3
        rw [show φ x (a l) - φ y (a l) - φ x (b l) + φ y (b l) =
          φ x (a l) - φ y (a l) - (φ x (b l) - φ y (b l)) by ring]
        norm_num at h3
        linarith
      · simp only [Fin.cons_succ]
        exact h2 k l (Fin.succ_lt_succ_iff.1 hkl)

end Dense
