import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-! The hard direction of the discrete Cheeger inequality, for finitely many permutations of a
finite set: edge expansion gives a spectral gap. -/

namespace HardCase.Cheeger

open Finset
open Classical

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- Every set of at most half of the points has at least `ε|X|` moves that leave it. -/
def Expands (p : ι → Equiv.Perm V) (ε : ℝ) : Prop :=
  ∀ X : Finset V, 2 * X.card ≤ Fintype.card V →
    ε * X.card ≤ ((X ×ˢ (univ : Finset ι)).filter fun y => p y.2 y.1 ∉ X).card

/-- The Dirichlet form. -/
noncomputable def dir (p : ι → Equiv.Perm V) (f : V → ℝ) : ℝ := ∑ i, ∑ x, (f x - f (p i x)) ^ 2

variable {p : ι → Equiv.Perm V} {ε : ℝ}

/-- the layer-cake step -/
lemma coarea (h : Expands p ε) (F : V → ℝ) (h0 : ∀ x, 0 ≤ F x)
    (hs : 2 * (univ.filter fun x => 0 < F x).card ≤ Fintype.card V) :
    ε * ∑ x, F x ≤ ∑ i, ∑ x, max (F x - F (p i x)) 0 := by
  induction hn : (univ.filter fun x => 0 < F x).card using Nat.strong_induction_on
    generalizing F with
  | _ n ih =>
  set X := univ.filter fun x => 0 < F x with hX
  have hmX : ∀ x, x ∈ X ↔ 0 < F x := fun x => by simp [hX]
  rcases X.eq_empty_or_nonempty with he | hne
  · have h1 : ∀ x, F x = 0 := fun x => le_antisymm (not_lt.1 fun h2 => by
      have := (hmX x).2 h2; rw [he] at this; simp at this) (h0 x)
    simp [h1]
  obtain ⟨x₀, hx₀, hmin⟩ := X.exists_min_image F hne
  set μ := F x₀ with hμ
  have hμ0 : 0 < μ := (hmX _).1 hx₀
  let F' : V → ℝ := fun x => if x ∈ X then F x - μ else 0
  have h1 : ∀ x, 0 ≤ F' x := fun x => by
    simp only [F']; split_ifs with h2
    · linarith [hmin x h2]
    · exact le_rfl
  have hF : ∀ x, F x = F' x + if x ∈ X then μ else 0 := fun x => by
    simp only [F']; split_ifs with h2
    · ring
    · rw [add_zero]; exact le_antisymm (not_lt.1 fun h3 => h2 ((hmX x).2 h3)) (h0 x)
  have hsub : (univ.filter fun x => 0 < F' x) ⊂ X := by
    refine (ssubset_iff_of_subset fun x hx => ?_).2 ⟨x₀, hx₀, ?_⟩
    · by_contra h2
      have := (mem_filter.1 hx).2
      simp only [F', h2, ite_false, lt_irrefl] at this
    · simp [F', hx₀, hμ]
  have hlt := card_lt_card hsub
  have h2 := ih _ (hn ▸ hlt) F' h1 (by omega) rfl
  have h3 := h X hs
  have h4 : ∑ x, F x = ∑ x, F' x + μ * X.card := by
    have h6 : ∑ x, (if x ∈ X then μ else 0) = μ * X.card := by
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
    rw [← h6, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => hF x
  have h5 : ∑ i, ∑ x, max (F x - F (p i x)) 0 = ∑ i, ∑ x, max (F' x - F' (p i x)) 0 +
      μ * ((X ×ˢ (univ : Finset ι)).filter fun y => p y.2 y.1 ∉ X).card := by
    have e : ∀ i x, max (F x - F (p i x)) 0 = max (F' x - F' (p i x)) 0 +
        if x ∈ X ∧ p i x ∉ X then μ else 0 := by
      intro i x
      have hx := h1 x
      have hy := h1 (p i x)
      rw [hF x, hF (p i x)]
      by_cases c1 : x ∈ X <;> by_cases c2 : p i x ∈ X
      · simp [c1, c2]
      · have : F' (p i x) = 0 := by simp [F', c2]
        simp only [c1, c2, this, ite_true, ite_false, not_false_eq_true, and_self, add_zero,
          sub_zero]
        rw [max_eq_left (by linarith), max_eq_left hx]
      · have : F' x = 0 := by simp [F', c1]
        simp only [c1, c2, this, ite_true, ite_false, false_and, add_zero]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      · simp [c1, c2]
    simp only [e, sum_add_distrib]
    congr 1
    rw [card_filter, sum_product_right, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum, mul_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ X)]
    have e2 : ∑ x ∈ univ.filter (fun x => ¬ x ∈ X), (if x ∈ X ∧ p i x ∉ X then μ else 0) = 0 :=
      sum_eq_zero fun x hx => ite_eq_right fun h => (mem_filter.1 hx).2 h.1
    rw [e2, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    simp only [hx, true_and]
    split_ifs <;> simp
  rw [h4, h5, mul_add]
  have := mul_le_mul_of_nonneg_left h3 hμ0.le
  linarith

/-- The inequality for a nonnegative function with small support. -/
lemma half (hε : 0 ≤ ε) (h : Expands p ε) (g : V → ℝ) (h0 : ∀ x, 0 ≤ g x)
    (hs : 2 * (univ.filter fun x => 0 < g x).card ≤ Fintype.card V) :
    ε ^ 2 * ∑ x, g x ^ 2 ≤ 4 * Fintype.card ι * dir p g := by
  have h1 := coarea h (fun x => g x ^ 2) (fun x => sq_nonneg _) (by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card fun x hx => ?_)) hs
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_le_of_ne (h0 x) fun h => by simp [← h] at hx⟩)
  set A := ∑ x, g x ^ 2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ dir p g := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i, ∑ x, max (g x ^ 2 - g (p i x) ^ 2) 0 ≤
      ∑ y : ι × V, |g y.2 - g (p y.1 y.2)| * (g y.2 + g (p y.1 y.2)) := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => sum_le_sum fun x _ => max_le ?_ ?_
    · rw [sq_sub_sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (h0 _) (h0 _))
    · exact mul_nonneg (abs_nonneg _) (add_nonneg (h0 _) (h0 _))
  have h3 := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × V))
    (fun y => |g y.2 - g (p y.1 y.2)|) (fun y => g y.2 + g (p y.1 y.2))
  have h4 : ∑ y : ι × V, |g y.2 - g (p y.1 y.2)| ^ 2 = dir p g := by
    simp only [sq_abs]; rw [Fintype.sum_prod_type]; rfl
  have h5 : ∑ y : ι × V, (g y.2 + g (p y.1 y.2)) ^ 2 ≤ 4 * Fintype.card ι * A := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ i : ι, ∑ x, (2 * g x ^ 2 + 2 * g (p i x) ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun x _ => by nlinarith [sq_nonneg (g x - g (p i x))]
      _ = ∑ i : ι, 4 * A := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, Equiv.sum_comp (p i) fun x => g x ^ 2]
          ring
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [h4] at h3
  have h6 : (ε * A) ^ 2 ≤ dir p g * (4 * Fintype.card ι * A) :=
    calc _ ≤ (∑ y : ι × V, |g y.2 - g (p y.1 y.2)| * (g y.2 + g (p y.1 y.2))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hε hA0) (h1.trans h2) 2
      _ ≤ _ := h3.trans (mul_le_mul_of_nonneg_left h5 hD0)
  rcases hA0.eq_or_lt with h7 | h7
  · rw [← h7, mul_zero]; positivity
  · refine le_of_mul_le_mul_right ?_ h7
    calc ε ^ 2 * A * A = (ε * A) ^ 2 := by ring
      _ ≤ _ := h6
      _ = _ := by ring

/-- a median -/
lemma exists_median [Nonempty V] (f : V → ℝ) : ∃ m,
    2 * (univ.filter fun x => m < f x).card ≤ Fintype.card V ∧
    2 * (univ.filter fun x => f x < m).card ≤ Fintype.card V := by
  let S : Finset V := univ.filter fun y => 2 * (univ.filter fun x => f y < f x).card ≤ Fintype.card V
  have hS : S.Nonempty := by
    obtain ⟨y, -, hy⟩ := (univ : Finset V).exists_max_image f univ_nonempty
    refine ⟨y, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [filter_eq_empty_iff.2 fun x _ => not_lt.2 (hy x (mem_univ _))]; simp
  obtain ⟨y, hy, hmin⟩ := S.exists_min_image f hS
  refine ⟨f y, (mem_filter.1 hy).2, ?_⟩
  rcases (univ.filter fun x => f x < f y).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  obtain ⟨z, hz, hmax⟩ := (univ.filter fun x => f x < f y).exists_max_image f h
  have h1 : z ∉ S := fun h2 => absurd (hmin z h2) (not_le.2 (mem_filter.1 hz).2)
  have h2 : Fintype.card V < 2 * (univ.filter fun x => f z < f x).card := by
    by_contra h3; exact h1 (mem_filter.2 ⟨mem_univ _, not_lt.1 h3⟩)
  have h3 : Disjoint (univ.filter fun x => f z < f x) (univ.filter fun x => f x < f y) := by
    rw [disjoint_left]
    intro x hx hx'
    exact absurd (hmax x hx') (not_le.2 (mem_filter.1 hx).2)
  have h4 := card_le_univ ((univ.filter fun x => f z < f x) ∪ (univ.filter fun x => f x < f y))
  rw [card_union_of_disjoint h3] at h4
  omega

/-- **Cheeger's inequality**, hard direction. -/
theorem cheeger [Nonempty V] (hε : 0 ≤ ε) (h : Expands p ε) (f : V → ℝ) (hf : ∑ x, f x = 0) :
    ε ^ 2 * ∑ x, f x ^ 2 ≤ 4 * Fintype.card ι * dir p f := by
  obtain ⟨m, h1, h2⟩ := exists_median f
  have a1 := half hε h (fun x => max (f x - m) 0) (fun x => le_max_right _ _) (by
    simpa only [lt_max_iff, lt_irrefl, or_false, sub_pos] using h1)
  have a2 := half hε h (fun x => max (m - f x) 0) (fun x => le_max_right _ _) (by
    simpa only [lt_max_iff, lt_irrefl, or_false, sub_pos] using h2)
  have h3 : ∑ x, f x ^ 2 ≤ ∑ x, max (f x - m) 0 ^ 2 + ∑ x, max (m - f x) 0 ^ 2 := by
    have e : ∀ x, max (f x - m) 0 ^ 2 + max (m - f x) 0 ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := by
      intro x
      rcases le_total (f x) m with h4 | h4
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [← sum_add_distrib, sum_congr rfl fun x _ => e x, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, hf, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : dir p (fun x => max (f x - m) 0) + dir p (fun x => max (m - f x) 0) ≤ dir p f := by
    unfold dir
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    dsimp only
    generalize f x = s
    generalize f (p i x) = t
    rcases le_total s m with c1 | c1 <;> rcases le_total t m with c2 | c2
    · rw [max_eq_right (by linarith : s - m ≤ 0), max_eq_left (by linarith : 0 ≤ m - s),
        max_eq_right (by linarith : t - m ≤ 0), max_eq_left (by linarith : 0 ≤ m - t)]
      nlinarith
    · rw [max_eq_right (by linarith : s - m ≤ 0), max_eq_left (by linarith : 0 ≤ m - s),
        max_eq_left (by linarith : 0 ≤ t - m), max_eq_right (by linarith : m - t ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 c2)]
    · rw [max_eq_left (by linarith : 0 ≤ s - m), max_eq_right (by linarith : m - s ≤ 0),
        max_eq_right (by linarith : t - m ≤ 0), max_eq_left (by linarith : 0 ≤ m - t)]
      nlinarith [mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 c2)]
    · rw [max_eq_left (by linarith : 0 ≤ s - m), max_eq_right (by linarith : m - s ≤ 0),
        max_eq_left (by linarith : 0 ≤ t - m), max_eq_right (by linarith : m - t ≤ 0)]
      nlinarith
  calc _ ≤ ε ^ 2 * (∑ x, max (f x - m) 0 ^ 2 + ∑ x, max (m - f x) 0 ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ ≤ 4 * Fintype.card ι * (dir p (fun x => max (f x - m) 0) + dir p fun x => max (m - f x) 0) := by
        rw [mul_add, mul_add]; exact add_le_add a1 a2
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

end HardCase.Cheeger
