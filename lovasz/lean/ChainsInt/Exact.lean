import ChainsInt.Round

/-! Integer functions with sum exactly 1 on every line: their total, the distance of two of them, and a
bound for the number of functions of equal length (spherical codes in `ℝ^14`). -/

namespace ChainsInt

set_option linter.unusedSectionVars false

open Finset Matrix Dense DenseSharp

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ}

/-- `F` has only the values `-1, 0, 1` -/
def Three (F : P → ℤ) : Prop := ∀ p, F p = -1 ∨ F p = 0 ∨ F p = 1

/-- the points with value `-1` -/
def neg (F : P → ℤ) : Finset P := univ.filter fun p => F p = -1

section
variable (A : Lines pts m)
include A

lemma line_total_int (f : P → ℤ) : ∑ l, ∑ p ∈ pts l, f p = m * ∑ p, f p := by
  have h : ∀ l, ∑ p ∈ pts l, f p = ∑ p, if p ∈ pts l then f p else 0 := fun l => by
    rw [sum_ite_mem, univ_inter]
  simp only [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, sum_const, A.deg p, nsmul_eq_mul]

/-- **(F1)**: the total of `F` is a third of the number of points. -/
theorem total (hm : 0 < m) {F : P → ℤ} (hF : Exact1 pts F) : 3 * ∑ p, F p = Fintype.card P := by
  have h := line_total_int A F
  rw [sum_congr rfl fun l _ => hF l, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have h2 : (3 * Fintype.card L : ℤ) = m * Fintype.card P := by exact_mod_cast A.count
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine mul_left_cancel₀ hm'.ne' ?_
  rw [← h2, h]; ring

/-- A function with sum 0 on the lines and a negative value has at least `m` positive values. -/
lemma pos_many {f : P → ℤ} (hf : ∀ l, ∑ p ∈ pts l, f p = 0) {p : P} (hp : f p < 0) :
    m ≤ (univ.filter fun q => 0 < f q).card := by
  have hq : ∀ l ∈ univ.filter fun l => p ∈ pts l, ∃ q, q ∈ pts l ∧ 0 < f q := by
    intro l hl
    by_contra! hcon
    have h1 := sum_lt_sum hcon ⟨p, (mem_filter.1 hl).2, hp⟩
    rw [hf l] at h1; simp at h1
  have : Nonempty P := ⟨p⟩
  choose! g hg1 hg2 using hq
  rw [← A.deg p]
  refine card_le_card_of_injOn g (fun l hl => mem_filter.2 ⟨mem_univ _, hg2 l hl⟩)
    fun l hl l' hl' he => ?_
  have h6 : p ≠ g l := fun h => by have := hg2 l hl; rw [← h] at this; omega
  exact A.two h6 (mem_filter.1 hl).2 (hg1 l hl) (mem_filter.1 hl').2 (he ▸ hg1 l' hl')

/-- **(F2)**: if `F ≠ F'` have sum 1 on every line, then `F > F'` at `m` points at least, and
`F < F'` as well. -/
theorem far {F F' : P → ℤ} (hF : Exact1 pts F) (hF' : Exact1 pts F') (hne : F ≠ F') :
    m ≤ (univ.filter fun p => F' p < F p).card ∧ m ≤ (univ.filter fun p => F p < F' p).card := by
  have h1 : ∀ l, ∑ p ∈ pts l, (F p - F' p) = 0 := fun l => by
    rw [sum_sub_distrib, hF l, hF' l, sub_self]
  have h2 : ∀ l, ∑ p ∈ pts l, (F' p - F p) = 0 := fun l => by
    rw [sum_sub_distrib, hF l, hF' l, sub_self]
  have key : ∀ {f f' : P → ℤ}, (∀ l, ∑ p ∈ pts l, (f p - f' p) = 0) →
      (∀ l, ∑ p ∈ pts l, (f' p - f p) = 0) → (∃ p, f p < f' p) →
      m ≤ (univ.filter fun p => f' p < f p).card ∧ m ≤ (univ.filter fun p => f p < f' p).card := by
    rintro f f' a1 a2 ⟨p, hp⟩
    have b1 := pos_many A a1 (p := p) (by omega)
    simp only [sub_pos] at b1
    refine ⟨b1, ?_⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    obtain ⟨q, hq⟩ := card_pos.1 (h0.trans_le b1)
    have b2 := pos_many A a2 (p := q) (by have := (mem_filter.1 hq).2; omega)
    simpa only [sub_pos] using b2
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  rcases lt_or_gt_of_ne hp with h | h
  · exact key h1 h2 ⟨p, h⟩
  · exact (key h2 h1 ⟨p, h⟩).symm

/-- the squared distance of two such functions is at least `2m` -/
lemma dist_ge {F F' : P → ℤ} (hF : Exact1 pts F) (hF' : Exact1 pts F') (hne : F ≠ F') :
    (2 * m : ℤ) ≤ ∑ p, (F p - F' p) ^ 2 := by
  obtain ⟨h1, h2⟩ := far A hF hF' hne
  have h3 : ∀ p, (if F' p < F p then 1 else 0) + (if F p < F' p then 1 else 0) ≤
      (F p - F' p) ^ 2 := fun p => by
    split_ifs with a b b
    · omega
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg (F p - F' p)]
  have h4 := sum_le_sum fun p (_ : p ∈ univ) => h3 p
  rw [sum_add_distrib, sum_boole, sum_boole] at h4
  zify at h1 h2; linarith

omit A in
lemma sq_sum {F : P → ℤ} (h3 : Three F) : ∑ p, F p ^ 2 = ∑ p, F p + 2 * (neg F).card := by
  rw [neg, card_filter]; push_cast
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases h3 p with h | h | h <;> simp [h]

/-- A point with value `-1` gives `2m` points with value 1; so there are many values `-1`, or many
points. -/
theorem neg_many (hm : 0 < m) {F : P → ℤ} (h3 : Three F) (hF : Exact1 pts F)
    (hne : (neg F).Nonempty) : 6 * m ≤ Fintype.card P + 3 * (neg F).card := by
  obtain ⟨p, hp⟩ := hne
  have hp' := (mem_filter.1 hp).2
  set S := (univ.filter fun l => p ∈ pts l).biUnion fun l => (pts l).erase p
  have h1 : S.card = m * 2 := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun l hl => by
        rw [card_erase_of_mem (mem_filter.1 hl).2, A.three], sum_const, A.deg, smul_eq_mul]
    · intro l hl l' hl' hll
      rw [Function.onFun, disjoint_left]
      intro q hq hq'
      exact hll (A.two (ne_of_mem_erase hq) (mem_of_mem_erase hq) (mem_filter.1 hl).2
        (mem_of_mem_erase hq') (mem_filter.1 hl').2)
  have h2 : S ⊆ univ.filter fun q => F q = 1 := by
    intro q hq
    obtain ⟨l, hl, hq⟩ := mem_biUnion.1 hq
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h4 := hF l
    rw [← add_sum_erase _ _ (mem_filter.1 hl).2, ← add_sum_erase _ _ hq, hp'] at h4
    have h5 : (((pts l).erase p).erase q).card = 1 := by
      rw [card_erase_of_mem hq, card_erase_of_mem (mem_filter.1 hl).2, A.three]
    obtain ⟨z, hz⟩ := card_eq_one.1 h5
    rw [hz, sum_singleton] at h4
    rcases h3 q with h | h | h <;> rcases h3 z with h' | h' | h' <;> omega
  have h4 := card_le_card h2
  have h5 := total A hm hF
  have h6 : ∑ p, F p = (univ.filter fun q => F q = 1).card - (neg F).card := by
    rw [neg, card_filter, card_filter]; push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases h3 p with h | h | h <;> simp [h]
  omega

/-- **Few functions.** At most 3649 functions with values `-1, 0, 1`, sum 1 on every line and the same
small number of values `-1`. -/
theorem few_fun {n e : ℕ} (hm : 0 < m) (hv0 : 2 * m ≤ Fintype.card P)
    (hv : 1000 * Fintype.card P ≤ 9005 * m) (he : 300 * e ≤ m) (F : Fin n → P → ℤ)
    (h3 : ∀ i, Three (F i)) (hF : ∀ i, Exact1 pts (F i)) (hn : ∀ i, (neg (F i)).card = e)
    (hinj : Function.Injective F) : n ≤ 3649 := by
  have hvpos : 0 < Fintype.card P := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hvpos
  have hvR : (1000 : ℝ) * Fintype.card P ≤ 9005 * m := by exact_mod_cast hv
  have hv0R : (2 : ℝ) * m ≤ Fintype.card P := by exact_mod_cast hv0
  have heR : (300 : ℝ) * e ≤ m := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := by positivity
  set φ : Fin n → P → ℝ := fun i p => F i p - 1 / 3
  have hT : ∀ i, ∑ p, (F i p : ℝ) = Fintype.card P / 3 := fun i => by
    have : (3 : ℝ) * ∑ p, (F i p : ℝ) = Fintype.card P := by exact_mod_cast total A hm (hF i)
    linarith
  have hS : ∀ i, ∑ p, (F i p : ℝ) ^ 2 = Fintype.card P / 3 + 2 * e := fun i => by
    have : ∑ p, (F i p : ℝ) ^ 2 = ∑ p, (F i p : ℝ) + 2 * (neg (F i)).card := by
      exact_mod_cast sq_sum (h3 i)
    rw [this, hT, hn]
  set v : ℝ := (Fintype.card P : ℝ)
  set K : ℝ := 2 * v / 9 + 2 * e
  have hdot : ∀ i j, φ i ⬝ᵥ φ j = ∑ p, (F i p : ℝ) * F j p - v / 9 := fun i j => by
    have : ∀ p, φ i p * φ j p = (F i p : ℝ) * F j p - F i p / 3 - F j p / 3 + 1 / 9 := fun p => by
      simp only [φ]; ring
    simp only [dotProduct, this, sum_add_distrib, sum_sub_distrib, ← sum_div, hT, sum_const,
      card_univ, nsmul_eq_mul]
    simp only [v]; ring
  have hself : ∀ i, φ i ⬝ᵥ φ i = K := fun i => by
    have := hS i
    simp only [sq] at this
    rw [hdot, this]; simp only [K]; ring
  have hK : 0 < K := by positivity
  have hfar : ∀ i j, i ≠ j → φ i ⬝ᵥ φ j ≤ K - m := fun i j hij => by
    have h1 : (2 * m : ℝ) ≤ ∑ p, ((F i p : ℝ) - F j p) ^ 2 := by
      exact_mod_cast dist_ge A (hF i) (hF j) fun h => hij (hinj h)
    have h2 : ∑ p, ((F i p : ℝ) - F j p) ^ 2 = ∑ p, (F i p : ℝ) ^ 2 + ∑ p, (F j p : ℝ) ^ 2 -
        2 * ∑ p, (F i p : ℝ) * F j p := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [h2, hS, hS] at h1
    rw [hdot]; simp only [K]; linarith
  -- the few eigenvectors
  have hsv : 2 * m / v * v ≤ 3 * m := by rw [div_mul_cancel₀ _ hv'.ne']; linarith
  obtain ⟨r, hr, w, hw, hcut⟩ := spectral_cut (Bm_symm (pts := pts) (2 * m / v))
    (Bm_psd A hm hvpos hsv) (θ := m / 30) (l := m) (F := 2 * m * v - 4 * m ^ 2) (by linarith)
    (le_of_eq (Bm_frob A hvpos))
  have hr14 : r ≤ 14 := by
    by_contra h
    have h15 : (15 : ℝ) ≤ r := by exact_mod_cast (not_le.1 h)
    nlinarith [mul_le_mul_of_nonneg_right h15 (sq_nonneg ((m : ℝ) - m / 30))]
  have hE : ∀ i, φ i - sproj w (φ i) = 0 := fun i => by
    have h1 := hcut (φ i)
    rw [Bm_form] at h1
    have h2 : ∀ l, ∑ p ∈ pts l, φ i p = 0 := fun l => by
      have h4 : ∑ p ∈ pts l, (F i p : ℝ) = 1 := by exact_mod_cast hF i l
      simp only [φ, sum_sub_distrib, sum_const, A.three, h4]; norm_num
    simp only [h2] at h1
    have h5 : 0 ≤ 2 * m / v * (∑ p, φ i p) ^ 2 := by positivity
    have h6 := dot_self_nonneg (φ i - sproj w (φ i))
    have h7 : (m : ℝ) / 30 * ((φ i - sproj w (φ i)) ⬝ᵥ (φ i - sproj w (φ i))) ≤ 0 := by
      refine h1.trans ?_
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      linarith
    refine dot_self_zero (le_antisymm ?_ h6)
    by_contra! h8
    have : 0 < (m : ℝ) / 30 * ((φ i - sproj w (φ i)) ⬝ᵥ (φ i - sproj w (φ i))) := by positivity
    linarith
  set z : Fin n → Fin 14 → ℝ := fun k => pad fun a => (φ k ⬝ᵥ w a) / √K
  have hz : ∀ i j, gdot (z i) (z j) = φ i ⬝ᵥ φ j / K := fun i j => by
    simp only [z]
    rw [pad_dot hr14]
    have h1 := proj_dot hw (φ i) (φ j)
    rw [hE, zero_dotProduct, sub_zero] at h1
    rw [← h1, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt hK.le]
  refine code_bound n z (fun i => ?_) fun i j hij => ?_
  · rw [hz, hself, div_self hK.ne']
  · rw [hz, div_le_iff₀ hK]
    have := hfar i j hij
    simp only [K] at this ⊢
    linarith

end

end ChainsInt
