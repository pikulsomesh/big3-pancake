import HardCase.Mirrors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! Words in two fixed reflections `a`, `b` and a variable reflection `c`, evaluated at a nilpotent
matrix `c`. This replaces Lemma W8 of `lovasz/WIDER.md`: a condition on `c` that fails at the nilpotent
matrix holds only for few `c`. -/

namespace HardCase

open Matrix MatrixGroups Finset
open Classical

/-! ### Words -/

section Words
variable {M M' : Type*} [Monoid M] [Monoid M']

/-- the six elements of `⟨a, b⟩` -/
def sy (a b : M) : Fin 6 → M := ![1, a, b, a * b, b * a, a * b * a]

/-- the word `s₀ c s₁ c s₂ ⋯ c s_r` -/
def nfv (a b c : M) (w : Fin 6 × List (Fin 6)) : M := sy a b w.1 * (w.2.map fun i => c * sy a b i).prod

/-- the product `a x₁ a x₂ ⋯ a x_n` with `xᵢ = b` where `x` is true and `c` elsewhere -/
def gw (a b c : M) (x : ℕ → Bool) : ℕ → M
  | 0 => 1
  | n + 1 => gw a b c x n * (a * if x n then b else c)

lemma sy_map (φ : M →* M') (a b : M) (i : Fin 6) : φ (sy a b i) = sy (φ a) (φ b) i := by
  fin_cases i <;> simp [sy]

lemma nfv_map (φ : M →* M') (a b c : M) (w : Fin 6 × List (Fin 6)) :
    φ (nfv a b c w) = nfv (φ a) (φ b) (φ c) w := by
  simp only [nfv, map_mul, sy_map, map_list_prod, List.map_map]
  congr 3
  funext i
  simp [sy_map]

lemma gw_map (φ : M →* M') (a b c : M) (x : ℕ → Bool) (n : ℕ) :
    φ (gw a b c x n) = gw (φ a) (φ b) (φ c) x n := by
  induction n with
  | zero => simp [gw]
  | succ n ih => rw [gw, gw, map_mul, map_mul, ih]; split_ifs <;> rfl

end Words

/-! ### The nilpotent matrix -/

section Nil
variable {F : Type} [Field F]

/-- a matrix of trace 0 with given coordinates -/
def cm {R : Type*} [CommRing R] (x : Fin 3 → R) : Matrix (Fin 2) (Fin 2) R := !![x 0, x 1; x 2, -x 0]

/-- two reflections `a`, `b` with `ab` of order 3 -/
structure Two (a b : Matrix (Fin 2) (Fin 2) F) : Prop where
  ta : a.trace = 0
  tb : b.trace = 0
  da : a.det ≠ 0
  db : b.det ≠ 0
  tab : (a * b).trace ^ 2 = a.det * b.det
  c2 : (2 : F) ≠ 0
  c3 : (3 : F) ≠ 0

/-- the point of the nilpotent matrix with kernel spanned by `(1, t)` -/
def nu (t : F) : Fin 3 → F := ![-t, 1, -t ^ 2]

/-- the form `M ↦ w M v` that belongs to the nilpotent matrix `v w` -/
def fo (t : F) (M : Matrix (Fin 2) (Fin 2) F) : F := M 1 0 + M 1 1 * t - t * (M 0 0 + M 0 1 * t)

lemma mid (t : F) (M : Matrix (Fin 2) (Fin 2) F) : cm (nu t) * M * cm (nu t) = fo t M • cm (nu t) := by
  rw [Matrix.eta_fin_two M]
  simp only [cm, nu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_fin_two, fo,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.smul_of]
  apply mat_ext <;> simp <;> ring

lemma cm_ne (t : F) : cm (nu t) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [cm, nu] at this

lemma cm_sq (t : F) : cm (nu t) * cm (nu t) = 0 := by
  have := mid t 1
  rw [mul_one] at this
  rw [this]; simp [fo]

variable {a b : Matrix (Fin 2) (Fin 2) F}

lemma sq_scalar {Y : Matrix (Fin 2) (Fin 2) F} (h : Y.trace = 0) : Y * Y = (-Y.det) • 1 := by
  rw [trace_fin_two] at h
  rw [det_fin_two]
  apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Y 0 0 * h
  · linear_combination Y 0 1 * h
  · linear_combination Y 1 0 * h
  · linear_combination Y 1 1 * h

lemma cayley (Y : Matrix (Fin 2) (Fin 2) F) : Y * Y = Y.trace • Y + (-Y.det) • 1 := by
  rw [det_fin_two, trace_fin_two]
  apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Two.tr_ne (h : Two a b) : (a * b).trace ≠ 0 := by
  intro h0
  have := h.tab
  rw [h0] at this
  exact mul_ne_zero h.da h.db (by rw [← this]; ring)

lemma Two.braid (h : Two a b) : (a * b).trace • (a * b * a) = a.det • (b * (a * b)) := by
  have h1 := h.ta
  have h2 := h.tb
  have h3 := h.tab
  rw [trace_fin_two] at h1 h2
  have e1 : a 1 1 = -a 0 0 := by linear_combination h1
  have e2 : b 1 1 = -b 0 0 := by linear_combination h2
  have k1 : a * b * a = (a * b).trace • a + a.det • b := by
    rw [trace_fin_two, det_fin_two]
    apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e1, e2] <;> ring
  have k2 : b * (a * b) = (a * b).trace • b + b.det • a := by
    rw [trace_fin_two, det_fin_two]
    apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e1, e2] <;> ring
  rw [k1, k2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← pow_two, h3, add_comm,
    mul_comm (a.det) (a * b).trace]

/-- a value `t` for which all words with letters in `⟨a, b⟩` are nonzero -/
def Ok (a b : Matrix (Fin 2) (Fin 2) F) (t : F) : Prop := ∀ i, i ≠ 0 → fo t (sy a b i) ≠ 0

lemma few_zero [Fintype F] {M : Matrix (Fin 2) (Fin 2) F} (h : ¬ ∃ s : F, M = s • 1) :
    (univ.filter fun t => fo t M = 0).card ≤ 2 := by
  let p : Polynomial F := Polynomial.C (-M 0 1) * Polynomial.X ^ 2 + Polynomial.C (M 1 1 - M 0 0) * Polynomial.X +
    Polynomial.C (M 1 0)
  have hp : p ≠ 0 := by
    intro h0
    apply h
    have e : ∀ n, p.coeff n = 0 := by intro n; rw [h0]; simp
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp [p, Polynomial.coeff_X, Polynomial.coeff_C] at e0 e1 e2
    exact ⟨M 0 0, by apply mat_ext <;> simp [e0, e2, sub_eq_zero.1 e1]⟩
  have h1 : (univ.filter fun t => fo t M = 0) ⊆ p.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    have := (mem_filter.1 ht).2
    simp only [fo] at this
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    linear_combination this
  refine (card_le_card h1).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans ?_))
  exact Polynomial.natDegree_quadratic_le

lemma fo_smul (t s : F) (M : Matrix (Fin 2) (Fin 2) F) : fo t (s • M) = s * fo t M := by
  simp [fo]; ring

lemma Two.ba (h : Two a b) (t : F) : fo t (b * a) = -fo t (a * b) := by
  have h1 := h.ta
  have h2 := h.tb
  rw [trace_fin_two] at h1 h2
  have e1 : a 1 1 = -a 0 0 := by linear_combination h1
  have e2 : b 1 1 = -b 0 0 := by linear_combination h2
  simp only [fo, Matrix.mul_apply, Fin.sum_univ_two, e1, e2]; ring

lemma Two.exists_ok [Fintype F] (h : Two a b) (hq : 8 < Fintype.card F) : ∃ t, Ok a b t := by
  have dab : (a * b).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero h.da h.db
  have n1 : ∀ M : Matrix (Fin 2) (Fin 2) F, M.trace = 0 → M.det ≠ 0 → ¬ ∃ s : F, M = s • 1 := by
    rintro M h1 h2 ⟨s, rfl⟩
    have h3 : 2 * s = 0 := by rw [← h1, trace_fin_two]; simp; ring
    have h4 := (mul_eq_zero.1 h3).resolve_left h.c2
    apply h2; rw [h4]; simp
  have n2 : ¬ ∃ s : F, a * b = s • 1 := by
    rintro ⟨s, hs⟩
    have h1 := h.tab
    rw [← det_mul, hs, trace_fin_two, det_fin_two] at h1
    simp at h1
    have h3 : 3 * (s * s) = 0 := by linear_combination h1
    have h4 := (mul_eq_zero.1 h3).resolve_left h.c3
    apply dab; rw [hs, det_fin_two]; simp [h4]
  have t3 : (a * b * a).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, sq_scalar h.ta, smul_mul_assoc, one_mul, trace_smul, h.tb,
      smul_zero]
  have d3 : (a * b * a).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero dab h.da
  set Z := (univ.filter fun t => fo t a = 0) ∪ (univ.filter fun t => fo t b = 0) ∪
    (univ.filter fun t => fo t (a * b) = 0) ∪ (univ.filter fun t => fo t (a * b * a) = 0) with hZ
  have hc : Z.card ≤ 8 := by
    have h1 := few_zero (n1 a h.ta h.da)
    have h2 := few_zero (n1 b h.tb h.db)
    have h3 := few_zero n2
    have h4 := few_zero (n1 _ t3 d3)
    have h5 := card_union_le ((univ.filter fun t => fo t a = 0) ∪ (univ.filter fun t => fo t b = 0) ∪
      (univ.filter fun t => fo t (a * b) = 0)) (univ.filter fun t => fo t (a * b * a) = 0)
    have h6 := card_union_le ((univ.filter fun t => fo t a = 0) ∪ (univ.filter fun t => fo t b = 0))
      (univ.filter fun t => fo t (a * b) = 0)
    have h7 := card_union_le (univ.filter fun t => fo t a = 0) (univ.filter fun t => fo t b = 0)
    rw [hZ]; omega
  obtain ⟨t, -, ht⟩ : ∃ t ∈ (univ : Finset F), t ∉ Z := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (fun x hx => hcon x hx)
    rw [card_univ] at this
    omega
  simp only [hZ, mem_union, mem_filter, mem_univ, true_and, not_or] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
  refine ⟨t, fun i hi => ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · exact h1
  · exact h2
  · exact h3
  · change fo t (b * a) ≠ 0
    rw [h.ba]; exact neg_ne_zero.2 h3
  · exact h4

lemma Two.sy_det (h : Two a b) (i : Fin 6) : (sy a b i).det ≠ 0 := by
  have h1 := h.da
  have h2 := h.db
  fin_cases i <;> simp [sy, h1, h2]

/-- the rank one matrix `s c s'` is not scalar -/
lemma Two.nonscalar (h : Two a b) (t : F) (i j : Fin 6) {μ s : F} (hμ : μ ≠ 0) :
    μ • (sy a b i * cm (nu t) * sy a b j) ≠ s • 1 := by
  intro e
  have hn : (cm (nu t)).det = 0 := by rw [cm, det_fin_two_of]; simp [nu]; ring
  have h1 := congrArg Matrix.det e
  rw [det_smul, det_mul, det_mul, hn] at h1
  simp only [Fintype.card_fin, mul_zero, zero_mul, det_smul, det_one, mul_one] at h1
  have hs : s = 0 := by simpa using h1.symm
  rw [hs, zero_smul, smul_eq_zero] at e
  have e1 := e.resolve_left hμ
  have u1 := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (h.sy_det i))
  have u2 := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (h.sy_det j))
  rw [u2.mul_left_eq_zero, u1.mul_right_eq_zero] at e1
  exact cm_ne t e1

lemma run_nil {t : F} (ht : Ok a b t) (L : List (Fin 6)) (hL : L ≠ []) (hi : ∀ i ∈ L.dropLast, i ≠ 0) :
    ∃ μ : F, μ ≠ 0 ∧ ∃ r, (L.map fun i => cm (nu t) * sy a b i).prod = μ • (cm (nu t) * sy a b r) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons s L ih =>
    by_cases h0 : L = []
    · subst h0; exact ⟨1, one_ne_zero, s, by simp⟩
    · rw [List.dropLast_cons_of_ne_nil h0] at hi
      obtain ⟨μ, h1, r, h2⟩ := ih h0 fun i hi' => hi i (List.mem_cons_of_mem _ hi')
      refine ⟨μ * fo t (sy a b s), mul_ne_zero h1 (ht s (hi s List.mem_cons_self)), r, ?_⟩
      rw [List.map_cons, List.prod_cons, h2, mul_smul_comm, ← mul_assoc, mid, smul_mul_assoc, smul_smul]

/-- a reduced word that contains `c` is not scalar at the nilpotent matrix -/
lemma Two.nfv_nil (h : Two a b) {t : F} (ht : Ok a b t) (w : Fin 6 × List (Fin 6)) (hL : w.2 ≠ [])
    (hi : ∀ i ∈ w.2.dropLast, i ≠ 0) (s : F) : nfv a b (cm (nu t)) w ≠ s • 1 := by
  obtain ⟨μ, h1, r, h2⟩ := run_nil ht w.2 hL hi
  rw [nfv, h2, mul_smul_comm, ← mul_assoc]
  exact h.nonscalar t _ _ h1

/-! ### Good words -/

/-- the commutator `bc - cb` -/
def co {R : Type*} [CommRing R] (b c : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := b * c - c * b

lemma gw_shape {t : F} (ht : Ok a b t) {x : ℕ → Bool} (n : ℕ) (hn : 1 ≤ n)
    (hx : ∀ i, i + 1 < n → x i = true → x (i + 1) = false) :
    (n = 1 ∧ x 0 = true) ∨ ∃ μ : F, μ ≠ 0 ∧ ∃ p : Fin 6, (p = 1 ∨ p = 5) ∧
      gw a b (cm (nu t)) x n = μ • (sy a b p * cm (nu t) * sy a b (if x (n - 1) then 3 else 0)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · cases hx0 : x 0 with
      | true => left; exact ⟨rfl, rfl⟩
      | false =>
        right
        exact ⟨1, one_ne_zero, 1, Or.inl rfl, by simp [gw, hx0, sy]⟩
    right
    rcases ih hn0 fun i hi => hx i (by omega) with ⟨rfl, h1⟩ | ⟨μ, h1, p, hp, h2⟩
    · have h2 : x 1 = false := hx 0 (by omega) h1
      exact ⟨1, one_ne_zero, 5, Or.inr rfl, by simp [gw, h1, h2, sy, mul_assoc]⟩
    · rw [gw, h2, Nat.add_sub_cancel]
      cases h3 : x (n - 1) with
      | true =>
        have h4 : x n = false := by
          have := hx (n - 1) (by omega) h3
          rwa [Nat.sub_add_cancel hn0] at this
        refine ⟨μ * fo t (sy a b 5), mul_ne_zero h1 (ht 5 (by decide)), p, hp, ?_⟩
        rw [h4]
        calc _ = μ • (sy a b p * (cm (nu t) * sy a b 5 * cm (nu t))) := by simp [sy, mul_assoc]
          _ = _ := by rw [mid]; simp [sy, smul_smul]
      | false =>
        cases h4 : x n with
        | true => exact ⟨μ, h1, p, hp, by simp [sy, mul_assoc]⟩
        | false =>
          refine ⟨μ * fo t (sy a b 1), mul_ne_zero h1 (ht 1 (by decide)), p, hp, ?_⟩
          calc _ = μ • (sy a b p * (cm (nu t) * sy a b 1 * cm (nu t))) := by simp [sy, mul_assoc]
            _ = _ := by rw [mid]; simp [sy, smul_smul]

lemma Two.gw_nil (h : Two a b) {t : F} (ht : Ok a b t) {x : ℕ → Bool} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ i, i + 1 < n → x i = true → x (i + 1) = false) {ε : F} (hε : ε = 1 ∨ ε = -1) :
    gw a b (cm (nu t)) x n * co b (cm (nu t)) ≠ ε • (co b (cm (nu t)) * gw a b (cm (nu t)) x n) := by
  set c := cm (nu t) with hc
  have hcc : c * c = 0 := cm_sq t
  have hb : b * b = (-b.det) • 1 := sq_scalar h.tb
  have ha : a * a = (-a.det) • 1 := sq_scalar h.ta
  have fa : fo t a ≠ 0 := ht 1 (by decide)
  have fb : fo t b ≠ 0 := ht 2 (by decide)
  have fab : fo t (a * b) ≠ 0 := ht 3 (by decide)
  have fba : fo t (b * a) ≠ 0 := ht 4 (by decide)
  have m := mid t
  rw [← hc] at m
  have can : ∀ r s : F, r • c = s • c → r = s := by
    intro r s e
    by_contra hrs
    have : (r - s) • c = 0 := by rw [sub_smul, e, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hrs (sub_eq_zero.1 h1)
    · exact cm_ne t h1
  rcases gw_shape ht n hn hx with ⟨rfl, hx0⟩ | ⟨μ, hμ, p, hp, e⟩
  · intro e
    have e0 : gw a b c x 1 = a * b := by simp [gw, hx0]
    rw [e0] at e
    -- multiply by `c` on both sides
    have e1 : c * (a * b * co b c) * c = c * (ε • (co b c * (a * b))) * c := by rw [e]
    have e2 : c * b * (a * b * co b c) * c = c * b * (ε • (co b c * (a * b))) * c := by rw [e]
    have l1 : c * (a * b * co b c) * c = (-(fo t (a * b) * fo t b)) • c := by
      have : c * (a * b * co b c) * c = c * (a * b * b) * (c * c) - c * (a * b) * c * b * c := by
        simp only [co]; noncomm_ring
      rw [this, hcc, mul_zero, m, smul_mul_assoc, smul_mul_assoc, m, smul_smul, zero_sub, neg_smul]
    have r1 : c * (ε • (co b c * (a * b))) * c = (ε * (fo t b * fo t (a * b))) • c := by
      have : c * (ε • (co b c * (a * b))) * c = ε • (c * b * c * (a * b) * c - c * c * (b * (a * b) * c)) := by
        rw [mul_smul_comm, smul_mul_assoc]; congr 1; simp only [co]; noncomm_ring
      rw [this, hcc, zero_mul, sub_zero, m, smul_mul_assoc, smul_mul_assoc, m, smul_smul, smul_smul,
        mul_assoc]
    have l2 : c * b * (a * b * co b c) * c = (-(fo t (b * (a * b)) * fo t b)) • c := by
      have : c * b * (a * b * co b c) * c = c * (b * a * b * b) * (c * c) - c * (b * (a * b)) * c * b * c := by
        simp only [co]; noncomm_ring
      rw [this, hcc, mul_zero, m, smul_mul_assoc, smul_mul_assoc, m, smul_smul, zero_sub, neg_smul]
    have r2 : c * b * (ε • (co b c * (a * b))) * c = (-(ε * (fo t b * fo t (b * (a * b))))) • c := by
      have : c * b * (ε • (co b c * (a * b))) * c =
          ε • (c * (b * b) * c * (a * b * c) - c * b * c * (b * (a * b)) * c) := by
        rw [mul_smul_comm, smul_mul_assoc]; congr 1; simp only [co]; noncomm_ring
      rw [this, hb, mul_smul_comm, mul_one, smul_mul_assoc, hcc, smul_zero, zero_mul, zero_sub, m,
        smul_mul_assoc, smul_mul_assoc, m, smul_smul, smul_neg, smul_smul, neg_smul]
    rw [l1, r1] at e1
    rw [l2, r2] at e2
    have g1 := can _ _ e1
    have g2 := can _ _ e2
    have fbab : fo t (b * (a * b)) ≠ 0 := by
      intro h0
      have h5 : fo t (a * b * a) ≠ 0 := ht 5 (by decide)
      have h6 : (a * b).trace • (a * b * a) = a.det • (b * (a * b)) := h.braid
      have h7 := congrArg (fo t) h6
      rw [fo_smul, fo_smul, h0, mul_zero] at h7
      exact mul_ne_zero h.tr_ne h5 h7
    have g3 : ε = -1 := mul_right_cancel₀ (mul_ne_zero fb fab) (by linear_combination -g1)
    have g4 : ε = 1 := mul_right_cancel₀ (mul_ne_zero fb fbab) (by linear_combination g2)
    apply h.c2
    linear_combination g3 - g4
  · intro e'
    set q := sy a b (if x (n - 1) then 3 else 0) with hq
    set P := sy a b p with hP
    have fp : fo t P ≠ 0 := ht p (by rcases hp with rfl | rfl <;> decide)
    have fbp : fo t (b * P) ≠ 0 := by
      rcases hp with rfl | rfl
      · exact fba
      · have h1 : b * P = (a * b).trace • (b * a) + (-(b * a).det) • 1 := by
          have h2 := cayley (b * a)
          rw [Matrix.trace_mul_comm b a] at h2
          rw [← h2, hP]; simp [sy, mul_assoc]
        have h3 : fo t (b * P) = (a * b).trace * fo t (b * a) := by
          rw [h1]; simp [fo]; ring
        rw [h3]; exact mul_ne_zero h.tr_ne fba
    rw [e] at e'
    have e1 : c * (μ • (P * c * q) * co b c) = c * (ε • (co b c * (μ • (P * c * q)))) := by rw [e']
    have e2 : c * b * (μ • (P * c * q) * co b c) = c * b * (ε • (co b c * (μ • (P * c * q)))) := by rw [e']
    have l1 : c * (μ • (P * c * q) * co b c) = (μ * fo t P) • (c * q * co b c) := by
      rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, m, smul_mul_assoc,
        smul_mul_assoc, smul_smul]
    have l2 : c * b * (μ • (P * c * q) * co b c) = (μ * fo t (b * P)) • (c * q * co b c) := by
      have : c * b * (P * c * q * co b c) = c * (b * P) * c * q * co b c := by simp only [mul_assoc]
      rw [smul_mul_assoc, mul_smul_comm, this, m, smul_mul_assoc, smul_mul_assoc, smul_smul]
    have r1 : c * (ε • (co b c * (μ • (P * c * q)))) = (ε * μ * (fo t b * fo t P)) • (c * q) := by
      have : c * (co b c * (P * c * q)) = c * b * c * P * c * q - c * c * (b * P * c * q) := by
        simp only [co]; noncomm_ring
      rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, this, hcc, zero_mul, sub_zero]
      simp only [m, smul_mul_assoc, smul_smul]
      congr 1; ring
    have r2 : c * b * (ε • (co b c * (μ • (P * c * q)))) = (-(ε * μ * (fo t b * fo t (b * P)))) • (c * q) := by
      have : c * b * (co b c * (P * c * q)) = c * (b * b) * c * (P * c * q) - c * b * c * (b * P) * c * q := by
        simp only [co]; noncomm_ring
      rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, this, hb, mul_smul_comm, mul_one, smul_mul_assoc,
        hcc, smul_zero, zero_mul, zero_sub]
      simp only [m, smul_mul_assoc, smul_smul, smul_neg, neg_smul]
      congr 2; ring
    rw [l1, r1] at e1
    rw [l2, r2] at e2
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
    have g1 : c * q * co b c = (ε * fo t b) • (c * q) := by
      refine smul_right_injective _ (mul_ne_zero hμ fp) ?_
      simp only
      rw [e1, smul_smul]; congr 1; ring
    have g2 : c * q * co b c = (-(ε * fo t b)) • (c * q) := by
      refine smul_right_injective _ (mul_ne_zero hμ fbp) ?_
      simp only
      rw [e2, smul_smul]; congr 1; ring
    have g3 : (2 * (ε * fo t b)) • (c * q) = 0 := by
      have := g1.symm.trans g2
      rw [← sub_eq_zero, ← sub_smul] at this
      rw [← this]; congr 1; ring
    rcases smul_eq_zero.1 g3 with h1 | h1
    · exact mul_ne_zero h.c2 (mul_ne_zero hε0 fb) h1
    · have u2 : IsUnit q := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (h.sy_det _))
      rw [u2.mul_left_eq_zero] at h1
      exact cm_ne t h1

/-- the commutators `bc - cb` and its conjugate by `a` do not commute at the nilpotent matrix -/
lemma Two.co_nil (h : Two a b) {t : F} (ht : Ok a b t) :
    co b (cm (nu t)) * (a * co b (cm (nu t)) * a) ≠ a * co b (cm (nu t)) * a * co b (cm (nu t)) := by
  set c := cm (nu t) with hc
  have hcc : c * c = 0 := cm_sq t
  have fa : fo t a ≠ 0 := ht 1 (by decide)
  have fb : fo t b ≠ 0 := ht 2 (by decide)
  have fab : fo t (a * b) ≠ 0 := ht 3 (by decide)
  have m := mid t
  rw [← hc] at m
  intro e
  have e1 : c * (co b c * (a * co b c * a)) * c = c * (a * co b c * a * co b c) * c := by rw [e]
  have l1 : c * (co b c * (a * co b c * a)) * c =
      c * b * c * (a * b) * c * a * c - c * b * c * a * c * (b * a) * c -
        c * c * (b * (a * co b c * a)) * c := by simp only [co]; noncomm_ring
  have l2 : c * (a * co b c * a * co b c) * c =
      c * a * co b c * a * b * (c * c) - (c * (a * b) * c * a * c * b * c - c * a * c * (b * a) * c * b * c) := by
    simp only [co]; noncomm_ring
  rw [l1, l2, hcc] at e1
  simp only [zero_mul, mul_zero, sub_zero, zero_sub, m, smul_mul_assoc, smul_smul, ← sub_smul, ← neg_smul,
    h.ba] at e1
  have h0 : (4 * (fo t b * fo t (a * b) * fo t a)) • c = 0 := by
    rw [← sub_eq_zero, ← sub_smul] at e1
    rw [← e1]; congr 1; ring
  rcases smul_eq_zero.1 h0 with h1 | h1
  · have : (4 : F) ≠ 0 := by
      have e4 : (4 : F) = 2 * 2 := by norm_num
      rw [e4]; exact mul_ne_zero h.c2 h.c2
    exact mul_ne_zero this (mul_ne_zero (mul_ne_zero fb fab) fa) h1
  · exact cm_ne t h1

end Nil

end HardCase
