import DenseSharp.ExactSpec

/-! A real symmetric matrix has an orthonormal basis of eigenvectors, in coordinates. The vectors are
minimisers of the quadratic form, found one at a time. -/

namespace ChainsInt

open Matrix Finset DenseSharp

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- An orthonormal family of eigenvectors. -/
structure Eig (B : Matrix P P ℝ) (r : ℕ) (w : Fin r → P → ℝ) (μ : Fin r → ℝ) : Prop where
  on : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0
  ev : ∀ a, B *ᵥ w a = μ a • w a

lemma dot_self_nonneg (x : P → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _

lemma dot_self_zero {x : P → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 := by
  ext p
  exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun p _ => mul_self_nonneg (x p)).1 h p
    (mem_univ p))

lemma eig_card {B : Matrix P P ℝ} {r : ℕ} {w : Fin r → P → ℝ} {μ : Fin r → ℝ} (E : Eig B r w μ) :
    r ≤ Fintype.card P := by
  have h1 : ∀ p, ∑ a, w a p ^ 2 ≤ 1 := fun p => by
    have := bessel E.on (Pi.single p 1)
    simpa only [single_dotProduct, one_mul, Pi.single_eq_same] using this
  have h2 := sum_le_sum fun p (_ : p ∈ univ) => h1 p
  rw [sum_comm] at h2
  have h3 : ∀ a, ∑ p, w a p ^ 2 = 1 := fun a => by
    have := E.on a a; simp only [ite_true, dotProduct] at this; simpa [sq] using this
  simp only [h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
  exact_mod_cast h2

/-- One more eigenvector, or the family spans. -/
lemma eig_step {B : Matrix P P ℝ} (hB : Bᵀ = B) {r : ℕ} {w : Fin r → P → ℝ} {μ : Fin r → ℝ}
    (E : Eig B r w μ) :
    (∀ x, (∀ b, w b ⬝ᵥ x = 0) → x = 0) ∨ ∃ w' μ', Eig B (r + 1) w' μ' := by
  by_cases hA : ∀ x, (∀ b, w b ⬝ᵥ x = 0) → x = 0
  · exact Or.inl hA
  right
  push Not at hA
  obtain ⟨x0, hx0, hne⟩ := hA
  set g : (P → ℝ) → ℝ := fun x => x ⬝ᵥ (B *ᵥ x)
  set S : Set (P → ℝ) := {x | (∀ b, w b ⬝ᵥ x = 0) ∧ x ⬝ᵥ x = 1}
  have hcd : ∀ v : P → ℝ, Continuous fun x : P → ℝ => v ⬝ᵥ x := fun v => by
    simp only [dotProduct]; fun_prop
  have hcg : Continuous g := by simp only [g, dotProduct, mulVec]; fun_prop
  have hScl : IsClosed S := by
    have : S = (⋂ b, {x | w b ⬝ᵥ x = 0}) ∩ {x | x ⬝ᵥ x = 1} := by
      ext x; simp [S]
    rw [this]
    refine (isClosed_iInter fun b => isClosed_eq (hcd _) continuous_const).inter
      (isClosed_eq ?_ continuous_const)
    simp only [dotProduct]; fun_prop
  have hsub : S ⊆ Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro x hx p _
    have h1 : x p ^ 2 ≤ x ⬝ᵥ x := by
      rw [dotProduct, sq]
      exact single_le_sum (f := fun q => x q * x q) (fun q _ => mul_self_nonneg _) (mem_univ p)
    rw [hx.2] at h1
    exact ⟨by nlinarith, by nlinarith⟩
  have hSc : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hScl hsub
  have hscale : ∀ z : P → ℝ, (∀ b, w b ⬝ᵥ z = 0) → 0 < z ⬝ᵥ z →
      (√(z ⬝ᵥ z))⁻¹ • z ∈ S ∧ g ((√(z ⬝ᵥ z))⁻¹ • z) = g z / (z ⬝ᵥ z) := by
    intro z hz hpos
    have hs := Real.sq_sqrt hpos.le
    have hs0 := Real.sqrt_pos.2 hpos
    refine ⟨⟨fun b => by rw [dotProduct_smul, hz, smul_zero], ?_⟩, ?_⟩
    · simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp; rw [hs]
    · simp only [g, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp; rw [hs]; ring
  have hx0p : 0 < x0 ⬝ᵥ x0 := (dot_self_nonneg x0).lt_of_ne fun h => hne (dot_self_zero h.symm)
  obtain ⟨hx1, -⟩ := hscale x0 hx0 hx0p
  obtain ⟨v, hv, hmin⟩ := hSc.exists_isMinOn ⟨_, hx1⟩ hcg.continuousOn
  set lam := g v
  have hmin' : ∀ z, (∀ b, w b ⬝ᵥ z = 0) → lam * (z ⬝ᵥ z) ≤ g z := by
    intro z hz
    rcases (dot_self_nonneg z).lt_or_eq with h | h
    · obtain ⟨h1, h2⟩ := hscale z hz h
      have h3 : g v ≤ g _ := hmin h1
      rw [h2] at h3
      exact (le_div_iff₀ h).1 h3
    · rw [dot_self_zero h.symm]; simp [g]
  have hfirst : ∀ y, (∀ b, w b ⬝ᵥ y = 0) → v ⬝ᵥ y = 0 → v ⬝ᵥ (B *ᵥ y) = 0 := by
    intro y hy hvy
    have key : ∀ t : ℝ, 0 ≤ 2 * t * (v ⬝ᵥ (B *ᵥ y)) + t ^ 2 * (g y - lam * (y ⬝ᵥ y)) := by
      intro t
      have h1 := hmin' (v + t • y) fun b => by
        rw [dotProduct_add, dotProduct_smul, hv.1 b, hy b, smul_zero, add_zero]
      have h2 : (v + t • y) ⬝ᵥ (v + t • y) = 1 + t ^ 2 * (y ⬝ᵥ y) := by
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          hv.2, dotProduct_comm y v, hvy]
        ring
      rw [h2] at h1
      have h3 := expandB hB v y t
      simp only [g] at h1 h3 ⊢
      rw [h3] at h1
      simp only [lam, g] at h1 ⊢
      nlinarith
    set b := v ⬝ᵥ (B *ᵥ y)
    set C := g y - lam * (y ⬝ᵥ y)
    by_contra hb
    have hD : 0 < |C| + 1 := by positivity
    have h1 := key (-b / (|C| + 1))
    have h2 : -b / (|C| + 1) * (|C| + 1) = -b := div_mul_cancel₀ _ hD.ne'
    have h3 := mul_nonneg (sq_nonneg (|C| + 1)) h1
    have h4 : (|C| + 1) ^ 2 * (2 * (-b / (|C| + 1)) * b + (-b / (|C| + 1)) ^ 2 * C) =
        -2 * b ^ 2 * (|C| + 1) + b ^ 2 * C := by
      rw [show (|C| + 1) ^ 2 * (2 * (-b / (|C| + 1)) * b + (-b / (|C| + 1)) ^ 2 * C) =
        2 * (-b / (|C| + 1) * (|C| + 1)) * b * (|C| + 1) + (-b / (|C| + 1) * (|C| + 1)) ^ 2 * C
        by ring, h2]
      ring
    rw [h4] at h3
    have h5 := le_abs_self C
    have h6 : 0 < b ^ 2 := by positivity
    nlinarith
  have hev : B *ᵥ v = lam • v := by
    refine sub_eq_zero.1 (dot_self_zero (x := B *ᵥ v - lam • v) ?_)
    set z := B *ᵥ v - lam • v with hz
    have hz1 : ∀ b, w b ⬝ᵥ z = 0 := fun b => by
      rw [hz, dotProduct_sub, dotProduct_smul, hv.1 b, symmB hB, E.ev, dotProduct_smul,
        dotProduct_comm, hv.1 b]; simp
    have hz2 : v ⬝ᵥ z = 0 := by
      rw [hz, dotProduct_sub, dotProduct_smul, hv.2]; simp [lam, g]
    have h1 := hfirst z hz1 hz2
    rw [symmB hB] at h1
    calc z ⬝ᵥ z = z ⬝ᵥ (B *ᵥ v) - lam * (z ⬝ᵥ v) := by
          conv_lhs => rw [hz, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      _ = 0 := by rw [h1, dotProduct_comm z v, hz2]; ring
  refine ⟨Fin.snoc (α := fun _ => P → ℝ) w v, Fin.snoc (α := fun _ => ℝ) μ lam,
    ⟨fun a b => ?_, fun a => ?_⟩⟩
  · induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.snoc_castSucc, Fin.snoc_last, E.on, hv.2, hv.1, dotProduct_comm v,
        Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', ite_true,
        ite_false]
  · induction a using Fin.lastCases
    · simp only [Fin.snoc_last]; exact hev
    · simp only [Fin.snoc_castSucc]; exact E.ev _

/-- **An orthonormal basis of eigenvectors.** -/
theorem eigen {B : Matrix P P ℝ} (hB : Bᵀ = B) : ∃ (r : ℕ) (w : Fin r → P → ℝ) (μ : Fin r → ℝ),
    (∀ i, w i ⬝ᵥ w i = 1) ∧ (∀ i, B *ᵥ w i = μ i • w i) ∧
      ∀ x y : P → ℝ, x ⬝ᵥ y = ∑ i, (w i ⬝ᵥ x) * (w i ⬝ᵥ y) := by
  have hex : ∃ (r : ℕ) (w : Fin r → P → ℝ) (μ : Fin r → ℝ), Eig B r w μ ∧
      ∀ x, (∀ b, w b ⬝ᵥ x = 0) → x = 0 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ r, ∃ (w : Fin r → P → ℝ) (μ : Fin r → ℝ), Eig B r w μ := by
      intro r
      induction r with
      | zero => exact ⟨Fin.elim0, Fin.elim0, ⟨fun a => a.elim0, fun a => a.elim0⟩⟩
      | succ r ih =>
        obtain ⟨w, μ, E⟩ := ih
        rcases eig_step hB E with h | h
        · obtain ⟨x, hx, hx0⟩ := hcon r w μ E
          exact absurd (h x hx) hx0
        · exact h
    obtain ⟨w, μ, E⟩ := hall (Fintype.card P + 1)
    have := eig_card E
    omega
  obtain ⟨r, w, μ, E, hs⟩ := hex
  refine ⟨r, w, μ, fun i => by simp [E.on], E.ev, fun x y => ?_⟩
  have h1 : x = sproj w x := sub_eq_zero.1 (hs _ (perp E.on x))
  conv_lhs => rw [h1, sproj_dot]
  exact sum_congr rfl fun i _ => by rw [dotProduct_comm x]

end ChainsInt
