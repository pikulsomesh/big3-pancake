import HardCase.Mirrors
import HardCase.HypDense
import Mathlib.NumberTheory.NumberField.Basic

/-! The published expansion theorem of Salehi Golsefidy and Varjú as a statement, expansion in a
quotient, and Zariski density for three reflections (`lovasz/UNIFORM.md`, section 4). -/

namespace HardCase

open Matrix MatrixGroups Finset
open Classical

/-- **Published theorem, assumed where it is used** (A. Salehi Golsefidy and P. P. Varjú, *Expansion in
perfect groups*, arXiv 1108.4900, Corollary 6, in the case of a Zariski dense subgroup of `SL_d` and
primes of degree one). Let `S` be a finite symmetric set of matrices in `SL_d` over a subring `R` of a
number field that generates a Zariski dense subgroup. For all large prime numbers `p` and all ring
homomorphisms `ψ : R → ℤ/p` the images of `S` give expanders, with one constant. -/
def SalehiVarju : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (τ : K →+* ℂ) (R : Subring K) (d : ℕ), 2 ≤ d →
    ∀ S : Finset (SpecialLinearGroup (Fin d) R), (∀ x ∈ S, x⁻¹ ∈ S) →
    ZDense (τ.comp R.subtype) (Subgroup.closure (S : Set (SpecialLinearGroup (Fin d) R))) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p → ∀ ψ : R →+* ZMod p,
      CayExpands (S.image (SpecialLinearGroup.map (n := Fin d) ψ)) ε

/-! ### Expansion in a quotient -/

lemma CayExpands.quot {Q Q' : Type*} [Group Q] [Finite Q] [Group Q'] {S : Finset Q} {ε : ℝ}
    (h : CayExpands S ε) (φ : Q →* Q') {k : ℕ} (hk : S.card ≤ k) (hk0 : 0 < k) :
    CayExpands (S.image φ) (ε / k) := by
  intro X hX hc
  set H := Subgroup.closure (S : Set Q) with hH
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype H := Fintype.ofFinite H
  let ρ : H →* Q' := φ.comp H.subtype
  have e : Subgroup.closure ((S.image φ : Finset Q') : Set Q') = H.map φ := by
    rw [coe_image, MonoidHom.map_closure]
  have er : ρ.range = H.map φ := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [e, ← er] at hX hc
  set κ := (univ.filter fun x : H => ρ x = 1).card with hκ
  have hκ0 : 0 < κ := card_pos.2 ⟨1, by simp⟩
  have fib : ∀ Z : Finset Q', (Z : Set Q') ⊆ ρ.range →
      (univ.filter fun x : H => ρ x ∈ Z).card = Z.card * κ := by
    intro Z hZ
    rw [card_eq_sum_card_fiberwise (f := ρ) (t := Z) (fun x hx => by simpa using hx)]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [hκ, ← MonoidHom.card_fiber_eq_of_mem_range ρ (hZ hy) ρ.range.one_mem]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h; rw [h]; exact hy
  have hcH : Nat.card H = Nat.card ρ.range * κ := by
    have h1 := ρ.ker.card_mul_index
    rw [Subgroup.index_ker] at h1
    have h2 : Nat.card ρ.ker = κ := by
      rw [hκ, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
    rw [← h1, h2, mul_comm]
  -- the preimage of `X`
  set X₁ := univ.filter fun x : H => ρ x ∈ X with hX₁
  set Y : Finset Q := X₁.image Subtype.val with hY
  have hYc : Y.card = X.card * κ := by
    rw [hY, card_image_of_injective _ Subtype.val_injective, fib X hX]
  have hYH : (Y : Set Q) ⊆ H := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    exact z.2
  have h1 := h Y hYH (by rw [hYc, hcH]; nlinarith)
  have h2 : ((Y ×ˢ S).filter fun y => y.1 * y.2 ∉ Y).card ≤
      k * (κ * ((X ×ˢ S.image φ).filter fun y => y.1 * y.2 ∉ X).card) := by
    have h3 : ((Y ×ˢ S).filter fun y => y.1 * y.2 ∉ Y) ⊆
        (S ×ˢ ((univ.filter fun x : H => ρ x ∈
          ((X ×ˢ S.image φ).filter fun y => y.1 * y.2 ∉ X).image Prod.fst))).image
            fun y => (y.2.1, y.1) := by
      rintro ⟨y, s⟩ hy
      simp only [mem_filter, mem_product] at hy
      obtain ⟨⟨hy1, hs⟩, hy2⟩ := hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy1
      have hz1 : ρ z ∈ X := by simpa [hX₁] using hz
      refine mem_image.2 ⟨(s, z), mem_product.2 ⟨hs, mem_filter.2 ⟨mem_univ _, ?_⟩⟩, rfl⟩
      refine mem_image.2 ⟨(ρ z, φ s), mem_filter.2 ⟨mem_product.2 ⟨hz1, mem_image_of_mem _ hs⟩, ?_⟩, rfl⟩
      intro hc'
      apply hy2
      refine mem_image.2 ⟨z * ⟨s, Subgroup.subset_closure hs⟩, ?_, rfl⟩
      rw [hX₁, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [map_mul]; exact hc'
    refine (card_le_card h3).trans (card_image_le.trans ?_)
    rw [card_product, fib _ (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      exact hX (mem_product.1 (mem_filter.1 hz).1).1)]
    refine Nat.mul_le_mul hk ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ card_image_le
  have h3 : ε * (X.card * κ) ≤ k * (κ * ((X ×ˢ S.image φ).filter fun y => y.1 * y.2 ∉ X).card) := by
    have : ((Y ×ˢ S).filter fun y => y.1 * y.2 ∉ Y).card ≤ ((k * (κ *
      ((X ×ˢ S.image φ).filter fun y => y.1 * y.2 ∉ X).card) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [hYc] at h1
    push_cast at h1 this
    exact h1.trans this
  have hκr : (0 : ℝ) < κ := by exact_mod_cast hκ0
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  rw [div_mul_eq_mul_div, div_le_iff₀ hkr]
  refine le_of_mul_le_mul_right ?_ hκr
  linarith

lemma wset_card {Q : Type*} [Group Q] (w C : Q) : (wset w C).card ≤ 6 :=
  card_image_le.trans (by simp)

/-! ### Density -/

section Dense
variable {R : Type*} [CommRing R] {a b c : GL (Fin 2) R} {β γ : R}

/-- `ab` as an element of `SL₂` -/
def Mir.w (h : Mir a b c β γ) : SpecialLinearGroup (Fin 2) R :=
  ⟨a.1 * b.1, by rw [det_mul, h.dA, h.dB]; norm_num⟩
/-- `ac` as an element of `SL₂` -/
def Mir.v (h : Mir a b c β γ) : SpecialLinearGroup (Fin 2) R :=
  ⟨a.1 * c.1, by rw [det_mul, h.dA, h.dC]; norm_num⟩

lemma Mir.w3 (h : Mir a b c β γ) : h.w ^ 3 = 1 := by
  have h2 := h.w.2
  have h1 : h.w.1.trace = -1 := h.ab
  rw [trace_fin_two] at h1
  rw [det_fin_two] at h2
  have e : h.w.1 1 1 = -1 - h.w.1 0 0 := by linear_combination h1
  rw [e] at h2
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, pow_succ, pow_two, SpecialLinearGroup.coe_one]
  have h3 : h.w.1 0 1 * h.w.1 1 0 = -1 - h.w.1 0 0 - h.w.1 0 0 * h.w.1 0 0 := by linear_combination -h2
  apply mat_ext <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, e, one_apply_eq,
    Matrix.one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
    Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
  · linear_combination (h.w.1 0 0 - 1) * h3
  · linear_combination h.w.1 0 1 * h3
  · linear_combination h.w.1 1 0 * h3
  · linear_combination (-h.w.1 0 0 - 2) * h3

lemma Mir.wv (h : Mir a b c β γ) : (h.w⁻¹ * h.v).1 = b.1 * c.1 ∧
    (h.w * h.v⁻¹).1 = a.1 * (b.1 * c.1) * a.1 := by
  have hAA := sq_one h.tA h.dA
  have hBB := sq_one h.tB h.dB
  have hCC := sq_one h.tC h.dC
  have h1 : h.w⁻¹ = ⟨b.1 * a.1, by rw [det_mul, h.dA, h.dB]; norm_num⟩ :=
    inv_eq_of_mul_eq_one_right (Subtype.ext (by
      change a.1 * b.1 * (b.1 * a.1) = 1
      rw [mul_assoc, ← mul_assoc b.1, hBB, one_mul, hAA]))
  have h2 : h.v⁻¹ = ⟨c.1 * a.1, by rw [det_mul, h.dA, h.dC]; norm_num⟩ :=
    inv_eq_of_mul_eq_one_right (Subtype.ext (by
      change a.1 * c.1 * (c.1 * a.1) = 1
      rw [mul_assoc, ← mul_assoc c.1, hCC, one_mul, hAA]))
  constructor
  · rw [h1]
    change b.1 * a.1 * (a.1 * c.1) = _
    rw [mul_assoc, ← mul_assoc a.1, hAA, one_mul]
  · rw [h2]
    change a.1 * b.1 * (c.1 * a.1) = _
    simp only [mul_assoc]

/-- The group that the `tⱼ` generate is Zariski dense in `SL₂`. -/
lemma Mir.dense (h : Mir a b c β γ) (φ : R →+* ℂ) {β' γ' : ℝ} (hβ : φ β = β') (hγ : φ γ = γ')
    (hβ2 : 2 < β') (hγ2 : 0 < γ') :
    ZDense φ (Subgroup.closure (wset h.w h.v : Set (SpecialLinearGroup (Fin 2) R))) := by
  obtain ⟨m1, m2, -⟩ := wset_core (w := h.w) (C := h.v) h.w3
  set Γ := Subgroup.closure (wset h.w h.v : Set (SpecialLinearGroup (Fin 2) R)) with hΓ
  have hAA := sq_one h.tA h.dA
  have hBB := sq_one h.tB h.dB
  have hCC := sq_one h.tC h.dC
  -- the eigenvalues of `bc`
  set r := √(β' ^ 2 - 4) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  have hr2 : r ^ 2 = β' ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set l : ℝ := (-β' - r) / 2 with hl
  set m : ℝ := (-β' + r) / 2 with hm
  have hlm : l * m = 1 := by rw [hl, hm]; linear_combination (-1 / 4 : ℝ) * hr2
  have hl1 : l < -1 := by rw [hl]; linarith
  have hlm' : (l : ℂ) * m = 1 := by exact_mod_cast hlm
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast (by linarith : l ≠ 0)
  have hmi : (m : ℂ) = (l : ℂ)⁻¹ := (eq_inv_of_mul_eq_one_right hlm')
  have hne : (l : ℂ) ≠ m := by
    have : l ≠ m := by rw [hl, hm]; intro h; linarith
    exact_mod_cast this
  have hd2 : ((l : ℂ) - m) ^ 2 = φ β ^ 2 - 4 := by
    rw [hβ]
    have : (l - m) ^ 2 = β' ^ 2 - 4 := by rw [← hr2, hl, hm]; ring
    exact_mod_cast this
  set M := (b.1 * c.1).map φ with hM
  set M' := (c.1 * b.1).map φ with hM'
  set A := a.1.map φ with hA
  have hMM : M' * M = 1 := by
    rw [hM, hM', ← Matrix.map_mul, mul_assoc, ← mul_assoc b.1, hBB, one_mul, hCC]; simp
  have hA2 : A * A = 1 := by rw [hA, ← Matrix.map_mul, hAA]; simp
  have tM : M 0 0 + M 1 1 = l + m := by
    have h1 := congrArg φ h.bc
    rw [trace_fin_two, map_add, map_neg, hβ] at h1
    have : ((l + m : ℝ) : ℂ) = -(β' : ℂ) := by rw [hl, hm]; push_cast; ring
    push_cast at this
    rw [this]; exact h1
  have dM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = l * m := by
    have h1 : (b.1 * c.1).det = 1 := by rw [det_mul, h.dB, h.dC]; norm_num
    rw [det_fin_two] at h1
    have h2 := congrArg φ h1
    simp only [map_sub, map_mul, map_one] at h2
    rw [hlm']; exact h2
  obtain ⟨P, Q, hPQ, hQP, hD⟩ := eigen hne tM dM
  set X := Q * A * P with hX
  have hXX : X * X = 1 := by
    calc X * X = Q * A * (P * Q) * A * P := by rw [hX]; simp only [mul_assoc]
      _ = 1 := by rw [hPQ, mul_one, mul_assoc Q, hA2, mul_one, hQP]
  have tX : X.trace = 0 := by
    rw [hX, Matrix.trace_mul_comm, ← mul_assoc, hPQ, one_mul, hA]
    have h1 := congrArg φ h.tA
    rw [trace_fin_two] at h1 ⊢
    simpa using h1
  have eX : X 1 1 = -X 0 0 := by rw [trace_fin_two] at tX; linear_combination tX
  have dX : X 0 0 * X 0 0 + X 0 1 * X 1 0 = 1 := by
    have := congrFun (congrFun hXX 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hD' : Q * M' * P = !![(m : ℂ), 0; 0, l] := by
    have h1 : Q * M' * P * !![(l : ℂ), 0; 0, m] = 1 := by
      rw [← hD]
      calc _ = Q * M' * (P * Q) * M * P := by simp only [mul_assoc]
        _ = 1 := by rw [hPQ, mul_one, mul_assoc Q, hMM, mul_one, hQP]
    have h2 : !![(l : ℂ), 0; 0, m] * !![(m : ℂ), 0; 0, l] = 1 := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      simp [hlm', mul_comm (m : ℂ)]
    rw [← mul_one (Q * M' * P), ← h2, ← mul_assoc, h1, one_mul]
  -- the trace of `NA`
  have hκ : φ (nn b c * a.1).trace = 2 * X 0 0 * (l - m) := by
    have h1 : φ (nn b c * a.1).trace = ((M - M') * A).trace := by
      have : (nn b c * a.1).map φ = (M - M') * A := by
        rw [Matrix.map_mul, nn, Matrix.map_sub]
        exact fun x y => map_sub φ x y
      rw [← this, trace_fin_two, trace_fin_two, map_add]; rfl
    have h2 : ((M - M') * A).trace = (Q * (M - M') * P * X).trace := by
      calc _ = (P * Q * ((M - M') * A)).trace := by rw [hPQ, one_mul]
        _ = (P * (Q * (M - M') * A)).trace := by simp only [mul_assoc]
        _ = (Q * (M - M') * A * P).trace := Matrix.trace_mul_comm _ _
        _ = (Q * (M - M') * (P * Q) * A * P).trace := by rw [hPQ, mul_one]
        _ = _ := by rw [hX]; simp only [mul_assoc]
    rw [h1, h2, mul_sub, sub_mul, hD, hD', trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, eX]
    ring
  have hκ2 := congrArg φ h.kappa
  rw [map_pow, hκ] at hκ2
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat] at hκ2
  have hpos : φ β ^ 2 + φ γ ^ 2 + φ β * φ γ - 3 ≠ 0 := by
    rw [hβ, hγ]
    have : β' ^ 2 + γ' ^ 2 + β' * γ' - 3 ≠ 0 := by nlinarith [mul_pos (by linarith : 0 < β') hγ2]
    exact_mod_cast this
  have hpos' : φ γ ^ 2 + φ β * φ γ + 1 ≠ 0 := by
    rw [hβ, hγ]
    have : γ' ^ 2 + β' * γ' + 1 ≠ 0 := by nlinarith [mul_pos (by linarith : 0 < β') hγ2]
    exact_mod_cast this
  have x0 : X 0 0 ≠ 0 := by
    intro h0
    rw [h0] at hκ2
    exact hpos (by linear_combination (-1 / 4 : ℂ) * hκ2)
  have yz : X 0 1 * X 1 0 ≠ 0 := by
    intro h0
    rw [h0, add_zero, ← pow_two] at dX
    refine hpos' ?_
    linear_combination (-1 / 4 : ℂ) * hκ2 + (l - m) ^ 2 * dX + hd2
  -- the closed set
  have hinj : Function.Injective fun n : ℕ => (l : ℂ) ^ n := by
    intro i j hij
    have h0 : (l : ℂ) ^ i = (l : ℂ) ^ j := hij
    have h1 : l ^ i = l ^ j := by exact_mod_cast h0
    have h2 : |l| ^ i = |l| ^ j := by rw [← abs_pow, ← abs_pow, h1]
    exact pow_right_injective₀ (abs_pos.2 (by linarith)) (by
      rw [abs_of_neg (by linarith)]; linarith) h2
  have diag : ∀ z : ℂ, !![z, 0; 0, z⁻¹] = z • !![(1 : ℂ), 0; 0, 0] + z⁻¹ • !![(0 : ℂ), 0; 0, 1] := by
    intro z; apply mat_ext <;> simp
  have dp : ∀ n : ℕ, !![(l : ℂ), 0; 0, m] ^ n = !![(l : ℂ) ^ n, 0; 0, ((l : ℂ) ^ n)⁻¹] := by
    intro n
    induction n with
    | zero => simp [Matrix.one_fin_two]
    | succ n ih =>
      rw [pow_succ, ih, Matrix.mul_fin_two, hmi]
      apply mat_ext <;> simp [pow_succ, mul_comm]
  have hMn : ∀ n : ℕ, M ^ n = P * !![(l : ℂ) ^ n, 0; 0, ((l : ℂ) ^ n)⁻¹] * Q := by
    intro n
    rw [← dp, ← hD]
    induction n with
    | zero => simp [hPQ]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = P * (Q * M * P) ^ n * Q * M * (P * Q) := by rw [hPQ, mul_one]
        _ = _ := by simp only [mul_assoc]
  have tor1 : ∀ z : ℂ, z ≠ 0 → Mt φ Γ (P * !![z, 0; 0, z⁻¹] * Q) := by
    intro z hz
    have := Mt.torus (φ := φ) (Γ := Γ) (E := P * !![(1 : ℂ), 0; 0, 0] * Q)
      (F := P * !![(0 : ℂ), 0; 0, 1] * Q) hl0 hinj (fun n => by
        have h1 := Mt.of_mem (φ := φ) (Γ.pow_mem m1 n)
        convert h1 using 1
        have h2 : ((h.w⁻¹ * h.v) ^ n).1.map φ = M ^ n := by
          rw [SpecialLinearGroup.coe_pow, h.wv.1, Matrix.map_pow]
        rw [h2, hMn, diag]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]) z hz
    convert this using 1
    rw [diag]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hPX : P * X = A * P := by rw [hX, ← mul_assoc, ← mul_assoc, hPQ, one_mul]
  have hXQ : X * Q = Q * A := by rw [hX, mul_assoc, hPQ, mul_one]
  have tor2 : ∀ z : ℂ, z ≠ 0 → Mt φ Γ (P * (X * !![z, 0; 0, z⁻¹] * X) * Q) := by
    intro z hz
    have := Mt.torus (φ := φ) (Γ := Γ) (E := P * (X * !![(1 : ℂ), 0; 0, 0] * X) * Q)
      (F := P * (X * !![(0 : ℂ), 0; 0, 1] * X) * Q) hl0 hinj (fun n => by
        have h1 := Mt.of_mem (φ := φ) (Γ.pow_mem m2 n)
        convert h1 using 1
        have h2 : ((h.w * h.v⁻¹) ^ n).1.map φ = A * M ^ n * A := by
          have h3 : (A * M * A) ^ n = A * M ^ n * A := by
            clear h1
            induction n with
            | zero => simp [hA2]
            | succ n ih =>
              rw [pow_succ, ih, pow_succ]
              calc _ = A * M ^ n * (A * A) * M * A := by simp only [mul_assoc]
                _ = _ := by rw [hA2, mul_one]; simp only [mul_assoc]
          rw [SpecialLinearGroup.coe_pow, h.wv.2, Matrix.map_pow, Matrix.map_mul, Matrix.map_mul, ← h3]
        rw [h2, hMn, diag]
        have h4 : ∀ Z, P * (X * Z * X) * Q = A * (P * Z * Q) * A := by
          intro Z
          calc _ = P * X * Z * (X * Q) := by simp only [mul_assoc]
            _ = _ := by rw [hPX, hXQ]; simp only [mul_assoc]
        rw [h4, h4]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]) z hz
    convert this using 1
    rw [diag]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have main := two_tori (fun Z => Mt φ Γ (P * Z * Q))
    (Mt.isClosed.preimage ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
    (fun Z Z' h1 h2 => by
      have := h1.mul h2
      convert this using 1
      calc _ = P * Z * 1 * Z' * Q := by rw [mul_one]; simp only [mul_assoc]
        _ = _ := by rw [← hQP]; simp only [mul_assoc])
    tor1 (e := X 0 0 ^ 2) (f := X 0 0 * X 0 1) (g := X 1 0 * X 0 0)
    (mul_ne_zero x0 (left_ne_zero_of_mul yz)) (mul_ne_zero (right_ne_zero_of_mul yz) x0)
    (fun z hz => by
      convert tor2 z hz using 3
      apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, eX]
      · linear_combination (-z⁻¹) * dX
      · ring
      · ring
      · linear_combination (-z) * dX)
  intro F hF g
  have h1 := main (Q * g.1 * P) (by
    rw [det_mul, det_mul, g.2, mul_one, ← det_mul, hQP, det_one])
  have h2 : P * (Q * g.1 * P) * Q = g.1 := by
    calc _ = P * Q * g.1 * (P * Q) := by simp only [mul_assoc]
      _ = _ := by rw [hPQ, one_mul, mul_one]
  rw [h2] at h1
  have h3 := h1 1 Cl.one
  rw [one_mul] at h3
  exact h3 F hF

end Dense

end HardCase
