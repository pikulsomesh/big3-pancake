import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul

/-! A spectral cut for a symmetric positive semidefinite matrix `B`: a few orthonormal vectors
such that every vector is close to their span when its `B`-energy is small. The vectors are
minimisers of the energy, found one at a time; their number is bounded by the Frobenius norm of
`B - λ₀ I`. -/

namespace DenseSharp

open Matrix Finset

variable {P : Type*} [Fintype P] [DecidableEq P]

lemma sum_dotP {ι : Type*} (s : Finset ι) (f : ι → P → ℝ) (v : P → ℝ) :
    (∑ a ∈ s, f a) ⬝ᵥ v = ∑ a ∈ s, f a ⬝ᵥ v := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

lemma dot_sumP {ι : Type*} (s : Finset ι) (f : ι → P → ℝ) (v : P → ℝ) :
    v ⬝ᵥ (∑ a ∈ s, f a) = ∑ a ∈ s, v ⬝ᵥ f a := by
  rw [dotProduct_comm, sum_dotP]; simp only [dotProduct_comm]

/-- the orthogonal projection to the span of an orthonormal family -/
def sproj {r : ℕ} (w : Fin r → P → ℝ) (x : P → ℝ) : P → ℝ := ∑ a, (x ⬝ᵥ w a) • w a

lemma sproj_dot {r : ℕ} (w : Fin r → P → ℝ) (x y : P → ℝ) :
    sproj w x ⬝ᵥ y = ∑ a, (x ⬝ᵥ w a) * (w a ⬝ᵥ y) := by
  simp only [sproj, sum_dotP, smul_dotProduct, smul_eq_mul]

/-- An orthonormal family of vectors of small energy, `B`-orthogonal to their complement. -/
structure Good (B : Matrix P P ℝ) (θ : ℝ) (r : ℕ) (w : Fin r → P → ℝ) : Prop where
  on : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0
  small : ∀ a, w a ⬝ᵥ (B *ᵥ w a) ≤ θ
  orth : ∀ x, (∀ b, w b ⬝ᵥ x = 0) → ∀ a, w a ⬝ᵥ (B *ᵥ x) = 0

section
variable {B : Matrix P P ℝ} (hB : Bᵀ = B)
include hB

lemma symmB (x y : P → ℝ) : x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hB, dotProduct_comm]

lemma expandB (x y : P → ℝ) (t : ℝ) :
    (x + t • y) ⬝ᵥ (B *ᵥ (x + t • y)) =
      x ⬝ᵥ (B *ᵥ x) + 2 * t * (x ⬝ᵥ (B *ᵥ y)) + t ^ 2 * (y ⬝ᵥ (B *ᵥ y)) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, symmB hB y x]
  ring

omit hB in
lemma perp {r : ℕ} {w : Fin r → P → ℝ} (hw : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0)
    (x : P → ℝ) (b : Fin r) : w b ⬝ᵥ (x - sproj w x) = 0 := by
  rw [dotProduct_sub, sproj, dot_sumP]
  simp only [dotProduct_smul, smul_eq_mul, hw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, dotProduct_comm x]
  ring

/-- The energy of the part orthogonal to a good family is at most the energy. -/
lemma energy_perp (hP : ∀ x, 0 ≤ x ⬝ᵥ (B *ᵥ x)) {θ : ℝ} {r : ℕ} {w : Fin r → P → ℝ}
    (G : Good B θ r w) (x : P → ℝ) :
    (x - sproj w x) ⬝ᵥ (B *ᵥ (x - sproj w x)) ≤ x ⬝ᵥ (B *ᵥ x) := by
  set e := x - sproj w x
  set p := sproj w x
  have hx : x = p + (1 : ℝ) • e := by simp [e, p]
  have h1 : p ⬝ᵥ (B *ᵥ e) = 0 := by
    simp only [p, sproj, sum_dotP, smul_dotProduct, G.orth e (perp G.on x), smul_eq_mul, mul_zero,
      Finset.sum_const_zero]
  have h2 := expandB hB p e 1
  rw [← hx, h1] at h2
  linarith [hP p]

end

/-- **Bessel's inequality.** -/
lemma bessel {r : ℕ} {w : Fin r → P → ℝ} (hw : ∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0)
    (v : P → ℝ) : ∑ a, (v ⬝ᵥ w a) ^ 2 ≤ v ⬝ᵥ v := by
  have h := perp hw v
  have h1 : (v - sproj w v) ⬝ᵥ (v - sproj w v) = v ⬝ᵥ v - ∑ a, (v ⬝ᵥ w a) ^ 2 := by
    have h2 : sproj w v ⬝ᵥ (v - sproj w v) = 0 := by
      simp only [sproj_dot, h, mul_zero, Finset.sum_const_zero]
    have h3 : v ⬝ᵥ sproj w v = ∑ a, (v ⬝ᵥ w a) ^ 2 := by
      simp only [sproj, dot_sumP, dotProduct_smul, smul_eq_mul, sq]
    rw [sub_dotProduct, h2, sub_zero, dotProduct_sub, h3]
  have h6 : 0 ≤ (v - sproj w v) ⬝ᵥ (v - sproj w v) :=
    Finset.sum_nonneg fun p _ => mul_self_nonneg _
  linarith

/-- **The number of good vectors.** -/
lemma good_card {B : Matrix P P ℝ} {θ l F : ℝ} (hθ : θ < l)
    (hF : ∑ p, ∑ q, (B p q - if p = q then l else 0) ^ 2 ≤ F)
    {r : ℕ} {w : Fin r → P → ℝ} (G : Good B θ r w) : r * (l - θ) ^ 2 ≤ F := by
  set ρ : P → P → ℝ := fun p q => B p q - if p = q then l else 0
  have hrow : ∀ (v : P → ℝ) p, (B *ᵥ v) p - l * v p = (ρ p) ⬝ᵥ v := fun v p => by
    simp only [mulVec, dotProduct, ρ, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h1 : ∀ a, (l - θ) ^ 2 ≤ ∑ p, ((ρ p) ⬝ᵥ w a) ^ 2 := fun a => by
    have e1 : w a ⬝ᵥ (B *ᵥ w a) - l = ∑ p, w a p * ((ρ p) ⬝ᵥ w a) := by
      have := G.on a a
      simp only [ite_true] at this
      calc _ = w a ⬝ᵥ (B *ᵥ w a) - l * (w a ⬝ᵥ w a) := by rw [this, mul_one]
        _ = ∑ p, w a p * ((B *ᵥ w a) p - l * w a p) := by
          simp only [dotProduct]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        _ = _ := by simp only [hrow]
    have e2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w a) fun p => (ρ p) ⬝ᵥ w a
    have e3 : ∑ p, w a p ^ 2 = 1 := by
      have := G.on a a; simp only [ite_true, dotProduct] at this; simpa [sq] using this
    rw [← e1, e3, one_mul] at e2
    have e4 := G.small a
    nlinarith
  have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at h2
  refine h2.trans ((Finset.sum_le_sum fun p _ => bessel G.on (ρ p)).trans (le_of_eq_of_le ?_ hF))
  simp only [dotProduct, sq, ρ]

/-- **One more good vector**, or every vector is close to the span. -/
lemma good_step {B : Matrix P P ℝ} (hB : Bᵀ = B) (hP : ∀ x, 0 ≤ x ⬝ᵥ (B *ᵥ x)) {θ : ℝ}
    {r : ℕ} {w : Fin r → P → ℝ} (G : Good B θ r w) :
    (∀ x, θ * ((x - sproj w x) ⬝ᵥ (x - sproj w x)) ≤ x ⬝ᵥ (B *ᵥ x)) ∨
      ∃ w' : Fin (r + 1) → P → ℝ, Good B θ (r + 1) w' := by
  by_cases hA : ∀ x, (∀ b, w b ⬝ᵥ x = 0) → θ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)
  · exact Or.inl fun x => (hA _ (perp G.on x)).trans (energy_perp hB hP G x)
  right
  push Not at hA
  obtain ⟨x0, hx0, hlt⟩ := hA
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
      exact Finset.single_le_sum (f := fun q => x q * x q) (fun q _ => mul_self_nonneg _)
        (Finset.mem_univ p)
    rw [hx.2] at h1
    exact ⟨by nlinarith, by nlinarith⟩
  have hSc : IsCompact S := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hScl hsub
  -- the scaled vectors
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
  have hx0p : 0 < x0 ⬝ᵥ x0 := by
    rcases (show 0 ≤ x0 ⬝ᵥ x0 from Finset.sum_nonneg fun p _ => mul_self_nonneg _).lt_or_eq with
      h | h
    · exact h
    · rw [← h] at hlt; linarith [hP x0]
  obtain ⟨hx1, -⟩ := hscale x0 hx0 hx0p
  obtain ⟨v, hv, hmin⟩ := hSc.exists_isMinOn ⟨_, hx1⟩ hcg.continuousOn
  set lam := g v
  have hmin' : ∀ z, (∀ b, w b ⬝ᵥ z = 0) → lam * (z ⬝ᵥ z) ≤ g z := by
    intro z hz
    rcases (show 0 ≤ z ⬝ᵥ z from Finset.sum_nonneg fun p _ => mul_self_nonneg _).lt_or_eq with
      h | h
    · obtain ⟨h1, h2⟩ := hscale z hz h
      have h3 : g v ≤ g _ := hmin h1
      rw [h2] at h3
      exact (le_div_iff₀ h).1 h3
    · rw [← h, mul_zero]; exact hP z
  have hlam : lam < θ := by
    obtain ⟨h1, h2⟩ := hscale x0 hx0 hx0p
    have h3 : g v ≤ g _ := hmin h1
    rw [h2] at h3
    exact h3.trans_lt ((div_lt_iff₀ hx0p).2 hlt)
  -- the first order condition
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
  refine ⟨Fin.snoc (α := fun _ => P → ℝ) w v, ⟨fun a b => ?_, fun a => ?_, fun x hx a => ?_⟩⟩
  · induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp only [Fin.snoc_castSucc, Fin.snoc_last, G.on, hv.2, hv.1, dotProduct_comm v,
        Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', ite_true,
        ite_false]
  · induction a using Fin.lastCases
    · simp only [Fin.snoc_last]; exact hlam.le
    · simp only [Fin.snoc_castSucc]; exact G.small _
  · have hx' : ∀ b, w b ⬝ᵥ x = 0 := fun b => by
      have := hx (Fin.castSucc b); simpa only [Fin.snoc_castSucc] using this
    have hvx : v ⬝ᵥ x = 0 := by have := hx (Fin.last r); simpa only [Fin.snoc_last] using this
    induction a using Fin.lastCases
    · simp only [Fin.snoc_last]; exact hfirst x hx' hvx
    · simp only [Fin.snoc_castSucc]; exact G.orth x hx' _

/-- **The spectral cut.** -/
theorem spectral_cut {B : Matrix P P ℝ} (hB : Bᵀ = B) (hP : ∀ x, 0 ≤ x ⬝ᵥ (B *ᵥ x))
    {θ l F : ℝ} (hθ : θ < l) (hF : ∑ p, ∑ q, (B p q - if p = q then l else 0) ^ 2 ≤ F) :
    ∃ r : ℕ, r * (l - θ) ^ 2 ≤ F ∧ ∃ w : Fin r → P → ℝ,
      (∀ a b, w a ⬝ᵥ w b = if a = b then 1 else 0) ∧
      ∀ x, θ * ((x - sproj w x) ⬝ᵥ (x - sproj w x)) ≤ x ⬝ᵥ (B *ᵥ x) := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ r, ∃ w : Fin r → P → ℝ, Good B θ r w := by
    intro r
    induction r with
    | zero => exact ⟨Fin.elim0, ⟨fun a => a.elim0, fun a => a.elim0, fun _ _ a => a.elim0⟩⟩
    | succ r ih =>
      obtain ⟨w, G⟩ := ih
      rcases good_step hB hP G with h | h
      · obtain ⟨x, hx⟩ := hcon r (good_card hθ hF G) w G.on
        exact absurd (h x) (not_le.2 hx)
      · exact h
  obtain ⟨r, hr⟩ := exists_nat_gt (F / (l - θ) ^ 2)
  obtain ⟨w, G⟩ := hall r
  have h1 := good_card hθ hF G
  have h2 : 0 < (l - θ) ^ 2 := by have := sub_pos.2 hθ; positivity
  rw [div_lt_iff₀ h2] at hr
  linarith

end DenseSharp
