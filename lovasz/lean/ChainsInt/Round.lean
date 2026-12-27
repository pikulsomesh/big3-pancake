import ChainsInt.Local

/-! **Lemma F**: a set with a small error on the lines is close to an integer function with sum exactly
1 on every line. -/

namespace ChainsInt

set_option linter.unusedSectionVars false

open Finset Dense DenseSharp

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ}

/-- the indicator function of a set, with integer values -/
def ind (Z : Finset P) (p : P) : ℤ := if p ∈ Z then 1 else 0

/-- the error of a set: the sum over the lines of `(|l ∩ Z| - 1)²` -/
def err (pts : L → Finset P) (Z : Finset P) : ℤ := ∑ l, (∑ p ∈ pts l, ind Z p - 1) ^ 2

omit [Fintype P] in
lemma ind_cases (Z : Finset P) (p : P) : ind Z p = 0 ∨ ind Z p = 1 := by
  unfold ind; split_ifs <;> simp

omit [Fintype P] in
lemma sum_ind (Z s : Finset P) : ∑ p ∈ s, ind Z p = (s.filter fun p => p ∈ Z).card := by
  simp only [ind, sum_boole]

omit [Fintype P] in
lemma err_nonneg (Z : Finset P) : 0 ≤ err pts Z := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype P] in
/-- The number of bad lines is at most the error. -/
lemma bad_le_err (Z : Finset P) : ((bad pts Z).card : ℤ) ≤ err pts Z := by
  unfold err
  rw [bad, card_filter]; push_cast
  refine sum_le_sum fun l _ => ?_
  rw [sum_ind]
  split_ifs with h
  · have : ((((pts l).filter fun p => p ∈ Z).card : ℤ) - 1) ≠ 0 := by omega
    have := Int.one_le_abs this
    rw [← sq_abs]; nlinarith
  · exact sq_nonneg _

/-- The error is at most 4 times the number of bad lines. -/
lemma err_le_bad (A : Lines pts m) (Z : Finset P) : err pts Z ≤ 4 * (bad pts Z).card := by
  unfold err
  rw [bad, card_filter]; push_cast
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [sum_ind]
  have h1 : ((pts l).filter fun p => p ∈ Z).card ≤ 3 := (card_filter_le _ _).trans (A.three l).le
  split_ifs with h
  · interval_cases ((pts l).filter fun p => p ∈ Z).card <;> norm_num
  · rw [not_not] at h; rw [h]; norm_num

/-- `F` has sum 1 on every line. -/
def Exact1 (pts : L → Finset P) (F : P → ℤ) : Prop := ∀ l, ∑ p ∈ pts l, F p = 1

/-- the points at which `F` is not the indicator function of `Z` -/
def exc (F : P → ℤ) (Z : Finset P) : Finset P := univ.filter fun p => F p ≠ ind Z p

/-- The exceptional points number at most about `3 err / m`, or there are many of them. -/
lemma exc_card (A : Lines pts m) {F : P → ℤ} (hF : Exact1 pts F) (Z : Finset P) :
    ((exc F Z).card : ℤ) * (m - (exc F Z).card) ≤ 3 * err pts Z := by
  have key : ∀ p ∈ exc F Z, m ≤ ((bad pts Z).filter fun l => p ∈ pts l).card + (exc F Z).card := by
    intro p hp
    rw [← A.deg p, ← card_filter_add_card_filter_not (s := univ.filter fun l => p ∈ pts l)
      (fun l => l ∈ bad pts Z)]
    refine Nat.add_le_add (card_le_card fun l hl => ?_) ?_
    · simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact hl.symm
    have hq : ∀ l ∈ (univ.filter fun l => p ∈ pts l).filter (fun l => l ∉ bad pts Z),
        ∃ q, q ∈ pts l ∧ q ≠ p ∧ q ∈ exc F Z := by
      intro l hl
      simp only [mem_filter, mem_univ, true_and, Lines.mem_bad, not_not] at hl
      by_contra! hcon
      have h1 : ∑ q ∈ pts l, (F q - ind Z q) = F p - ind Z p :=
        sum_eq_single_of_mem p hl.1 fun q hq hqp => by
          have := hcon q hq hqp
          simp only [exc, mem_filter, mem_univ, true_and, not_not] at this
          rw [this, sub_self]
      rw [sum_sub_distrib, hF l, sum_ind, hl.2] at h1
      have := (mem_filter.1 hp).2
      push_cast at h1; omega
    have : Nonempty P := ⟨p⟩
    choose! f hf1 hf2 hf3 using hq
    refine card_le_card_of_injOn f (fun l hl => hf3 l hl) fun l hl l' hl' he => ?_
    exact A.two (hf2 l hl).symm (mem_filter.1 (mem_filter.1 hl).1).2 (hf1 l hl)
      (mem_filter.1 (mem_filter.1 hl').1).2 (he ▸ hf1 l' hl')
  have h1 := sum_le_sum key
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul] at h1
  have h2 := A.inc (exc F Z) (bad pts Z)
  have h3 := bad_le_err (pts := pts) Z
  have h4 : ((exc F Z).card : ℤ) * m ≤ 3 * (bad pts Z).card + (exc F Z).card * (exc F Z).card := by
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  linarith

variable {G : Type*} [Group G] [MulAction G P] [MulAction G L]
  (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)
include hG

/-- the corrected function with integer values: every line sum is near `m`, and the function is near
`m 1_Z` in the mean -/
lemma corr_int [MulAction.IsPretransitive G L] (A : Lines pts m) (Z : Finset P) :
    ∃ g : P → ℤ, (∀ l, (∑ p ∈ pts l, g p - m) ^ 2 ≤ 6 * err pts Z) ∧
      ∑ p, (g p - m * ind Z p) ^ 2 ≤ 3 * m * err pts Z := by
  set u : P → ℝ := fun p => ind Z p - 1 / 3
  have hls : ∀ l, ls pts u l = ((∑ p ∈ pts l, ind Z p - 1 : ℤ) : ℝ) := fun l => by
    simp only [ls, u, sum_sub_distrib, sum_const, A.three]; push_cast; norm_num
  have herr : ∑ l, (ls pts u l) ^ 2 = ((err pts Z : ℤ) : ℝ) := by
    simp only [hls, err]; push_cast; rfl
  set g : P → ℤ := fun p =>
    m * ind Z p - ∑ l ∈ univ.filter (fun l => p ∈ pts l), (∑ p ∈ pts l, ind Z p - 1)
  have hg : ∀ p, corr pts m u p = g p - m / 3 := fun p => by
    simp only [corr, hls, g, u]; push_cast; ring
  refine ⟨g, fun l => ?_, ?_⟩
  · have h := corr_line hG A u l
    rw [herr, ls, sum_congr rfl fun p _ => hg p, sum_sub_distrib, sum_const, A.three,
      nsmul_eq_mul] at h
    have e : (∑ p ∈ pts l, (g p : ℝ) - (3 : ℕ) * (m / 3)) = ((∑ p ∈ pts l, g p - m : ℤ) : ℝ) := by
      push_cast; ring
    rw [e] at h
    exact_mod_cast h
  · have h := corr_sum A u
    have e : ∀ p, corr pts m u p - m * u p = ((g p - m * ind Z p : ℤ) : ℝ) := fun p => by
      rw [hg]; simp only [u]; push_cast; ring
    simp only [herr, e] at h
    exact_mod_cast h

/-- **Lemma F.** If the error of `Z` is at most `m² / 450`, then there is a function `F` with values
`-1, 0, 1` and sum exactly 1 on every line which is the indicator function of `Z` at all but at most
`(231/76) err / m ≤ m / 77` points. -/
theorem lemmaF [MulAction.IsPretransitive G L] (A : Lines pts m) (hm : 0 < m) (Z : Finset P)
    (hZ : 450 * err pts Z ≤ m * m) :
    ∃ F : P → ℤ, (∀ p, F p = -1 ∨ F p = 0 ∨ F p = 1) ∧ Exact1 pts F ∧
      76 * (m * ((exc F Z).card : ℤ)) ≤ 231 * err pts Z := by
  obtain ⟨g, h1, h2⟩ := corr_int hG A Z
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  set d : P → ℤ := fun p => |g p - m * ind Z p|
  -- points with a large difference
  have hcount : ∀ (s : Finset P) (k t : ℤ), 0 < t → 0 ≤ k →
      (∀ p ∈ s, k * m ≤ t * d p) → (s.card : ℤ) * (450 * k ^ 2) ≤ 3 * t ^ 2 * m := by
    intro s k t ht hk hs
    have h3 : ∑ _p ∈ s, (k * m) ^ 2 ≤ t ^ 2 * ∑ p, (g p - m * ind Z p) ^ 2 := by
      rw [mul_sum]
      refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ s)
        fun p _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [← sq_abs (g p - _), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hs p hp) 2
    rw [sum_const, nsmul_eq_mul] at h3
    have h4 : (s.card : ℤ) * (k * m) ^ 2 ≤ t ^ 2 * (3 * m * err pts Z) :=
      h3.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg t))
    have h5 : t ^ 2 * (3 * m * (450 * err pts Z)) ≤ t ^ 2 * (3 * m * (m * m)) := by gcongr
    refine le_of_mul_le_mul_right (a := (m : ℤ) ^ 2) ?_ (by positivity)
    nlinarith
  have hline : ∀ l, 1000 * |∑ p ∈ pts l, g p - m| ≤ 116 * m := fun l => by
    have h3 := h1 l
    rw [← sq_abs] at h3
    have h4 := abs_nonneg (∑ p ∈ pts l, g p - m)
    by_contra! h5
    nlinarith
  -- the typical points
  set B : Finset P := univ.filter fun p => m < 12 * d p
  have hB : B.card < m := by
    have := hcount B 1 12 (by norm_num) (by norm_num) fun p hp => by
      rw [one_mul]; exact (mem_filter.1 hp).2.le
    omega
  have hex : ∀ p, ∃ f : ℤ, (f = -1 ∨ f = 0 ∨ f = 1) ∧ 3000 * |g p - m * f| ≤ 848 * m := by
    intro p
    obtain ⟨l, hpl, hl⟩ : ∃ l, p ∈ pts l ∧ ∀ q ∈ pts l, q ≠ p → q ∉ B := by
      by_contra! hcon
      have h3 : ∀ l ∈ univ.filter fun l => p ∈ pts l, ∃ q, q ∈ pts l ∧ q ≠ p ∧ q ∈ B := fun l hl =>
        hcon l (mem_filter.1 hl).2
      have : Nonempty P := ⟨p⟩
      choose! f hf1 hf2 hf3 using h3
      have h4 := card_le_card_of_injOn (s := univ.filter fun l => p ∈ pts l) (t := B) f
        (fun l hl => hf3 l hl) fun l hl l' hl' he =>
          A.two (hf2 l hl).symm (mem_filter.1 hl).2 (hf1 l hl) (mem_filter.1 hl').2 (he ▸ hf1 l' hl')
      rw [A.deg p] at h4; omega
    obtain ⟨y, z, hyz, he⟩ : ∃ y z, y ≠ z ∧ (pts l).erase p = {y, z} := by
      refine card_eq_two.1 ?_
      rw [card_erase_of_mem hpl, A.three]
    have hy : y ∈ (pts l).erase p := by rw [he]; simp
    have hz : z ∈ (pts l).erase p := by rw [he]; simp
    have hs : ∑ q ∈ pts l, g q = g p + (g y + g z) := by
      rw [← add_sum_erase _ _ hpl, he, sum_pair hyz]
    have h3 := hline l
    have h4 := hl y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
    have h5 := hl z (mem_of_mem_erase hz) (ne_of_mem_erase hz)
    simp only [B, mem_filter, mem_univ, true_and, not_lt, d] at h4 h5
    rw [hs] at h3
    refine ⟨1 - ind Z y - ind Z z, ?_, ?_⟩
    · rcases ind_cases Z y with h | h <;> rcases ind_cases Z z with h' | h' <;> simp [h, h']
    · have e : g p - m * (1 - ind Z y - ind Z z) =
          (g p + (g y + g z) - m) - (g y - m * ind Z y) - (g z - m * ind Z z) := by ring
      rw [e]
      have h6 := abs_sub (g p + (g y + g z) - m - (g y - m * ind Z y)) (g z - m * ind Z z)
      have h7 := abs_sub (g p + (g y + g z) - m) (g y - m * ind Z y)
      omega
  choose F hF1 hF2 using hex
  have hF : Exact1 pts F := by
    intro l
    have h3 := hline l
    have h4 : 1000 * |∑ p ∈ pts l, (g p - m * F p)| ≤ 848 * m := by
      have h5 := abs_sum_le_sum_abs (fun p => g p - m * F p) (pts l)
      have h6 := sum_le_sum fun p (_ : p ∈ pts l) => hF2 p
      rw [← mul_sum, sum_const, A.three, nsmul_eq_mul] at h6
      push_cast at h6; linarith
    rw [sum_sub_distrib, ← mul_sum] at h4
    generalize ∑ p ∈ pts l, F p = x at *
    generalize ∑ p ∈ pts l, g p = y at *
    have h5 : |(m : ℤ) * (x - 1)| < m := by
      have e : (m : ℤ) * (x - 1) = (y - m) - (y - m * x) := by ring
      rw [e]
      have := abs_sub (y - (m : ℤ)) (y - m * x)
      omega
    rw [abs_mul, abs_of_pos hm'] at h5
    have h6 : |x - 1| < 1 := by by_contra! h; nlinarith
    have := Int.abs_lt_one_iff.1 h6
    omega
  refine ⟨F, hF1, hF, ?_⟩
  -- the exceptional points
  have h3 : ((exc F Z).card : ℤ) * (450 * 2152 ^ 2) ≤ 3 * 3000 ^ 2 * m := by
    refine hcount _ 2152 3000 (by norm_num) (by norm_num) fun p hp => ?_
    have h4 := (mem_filter.1 hp).2
    have h5 := hF2 p
    have h6 : (m : ℤ) ≤ |(m : ℤ) * (F p - ind Z p)| := by
      rw [abs_mul, abs_of_pos hm']
      have := Int.one_le_abs (sub_ne_zero.2 h4)
      nlinarith
    have e : (m : ℤ) * (F p - ind Z p) = (g p - m * ind Z p) - (g p - m * F p) := by ring
    have h7 := abs_sub (g p - m * ind Z p) (g p - m * F p)
    rw [e] at h6
    simp only [d]
    omega
  have h4 := exc_card A hF Z
  have h5 : (0 : ℤ) ≤ (exc F Z).card := by positivity
  generalize ((exc F Z).card : ℤ) = n at *
  have h6 : 77 * n ≤ m := by omega
  nlinarith

end ChainsInt
