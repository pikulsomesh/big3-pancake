import RandomSL2.Walk
import RandomSL2.Rep
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Eigenvalues of the Cayley graph of `SL(2,p)`. -/

set_option linter.unusedSectionVars false

namespace RandGen
open Finset Matrix SimpleGraph

section General
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {k : ℕ} {x : Fin k → G}

lemma gen_inj {M : ℕ} (hM : Girth x M) (h2 : 2 ≤ M) : Function.Injective (gen x) := by
  intro a b hab
  by_contra hne
  refine hM ((ltr a)⁻¹ * ltr b) ?_ ?_ ?_
  · intro h
    apply hne
    have h1 : ltr a = ltr b := inv_mul_eq_one.1 h
    have h3 := congrArg FreeGroup.toWord h1
    simpa [ltr] using h3
  · have := FreeGroup.norm_mul_le (ltr a)⁻¹ (ltr b)
    rw [FreeGroup.norm_inv_eq] at this
    have := norm_ltr a; have := norm_ltr b
    omega
  · rw [map_mul, map_inv, lift_ltr, lift_ltr, hab, inv_mul_cancel]

lemma gen_ne_one {M : ℕ} (hM : Girth x M) (h2 : 2 ≤ M) (a : Lt k) : gen x a ≠ 1 := by
  rw [← lift_ltr]
  refine hM _ ?_ ((norm_ltr a).trans (by omega))
  intro h
  have := congrArg FreeGroup.toWord h
  simp [ltr] at this

/-- The Cayley graph with generators `x₁^{±1}, …, x_k^{±1}`. -/
abbrev Cay (x : Fin k → G) : SimpleGraph G := mulCayley (Set.range x)

lemma cay_adj {M : ℕ} (hM : Girth x M) (h2 : 2 ≤ M) (u v : G) :
    (Cay x).Adj u v ↔ ∃ a : Lt k, u * gen x a = v := by
  rw [mulCayley_adj']
  constructor
  · rintro ⟨_, _, ⟨i, rfl⟩, h | h⟩
    · exact ⟨(i, true), by simpa [gen] using h⟩
    · exact ⟨(i, false), by simp [gen, h]⟩
  · rintro ⟨⟨i, b⟩, h⟩
    refine ⟨?_, x i, ⟨i, rfl⟩, ?_⟩
    · intro huv
      apply gen_ne_one hM h2 (i, b)
      rw [← huv] at h
      simpa using h
    · cases b
      · right; simp [← h, gen]
      · left; simpa [gen] using h

lemma nbr {M : ℕ} (hM : Girth x M) (h2 : 2 ≤ M) (u : G) [DecidableRel (Cay x).Adj] :
    (univ.filter fun v => (Cay x).Adj u v) = univ.image fun a : Lt k => u * gen x a := by
  ext v; simp [cay_adj hM h2]

lemma adj_sum {M : ℕ} (hM : Girth x M) (h2 : 2 ≤ M) [DecidableRel (Cay x).Adj] (f : G → ℝ)
    (u : G) : (∑ v, if (Cay x).Adj u v then f v else 0) = ∑ a : Lt k, f (u * gen x a) := by
  rw [← sum_filter, nbr hM h2, sum_image]
  intro a _ b _ h
  exact gen_inj hM h2 (mul_left_cancel h)

lemma cay_regular {M : ℕ} (hM : Girth x M) (h2 : 2 ≤ M) [DecidableRel (Cay x).Adj] :
    (Cay x).IsRegularOfDegree (2 * k) := by
  intro u
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, nbr hM h2, card_image_of_injective]
  · simp [mul_comm]
  · intro a b h
    exact gen_inj hM h2 (mul_left_cancel h)

/-- `G` acts on the space of eigenfunctions by left translation. -/
def trans (x : Fin k → G) (t : ℂ) : G →* Module.End ℂ (eig x t) where
  toFun h :=
    { toFun := fun f => ⟨WithLp.toLp 2 fun u => f.1 (h⁻¹ * u), fun u => by
        simpa [mul_assoc] using f.2 (h⁻¹ * u)⟩
      map_add' := fun f g => by ext u; simp
      map_smul' := fun c f => by ext u; simp }
  map_one' := by ext f u; simp
  map_mul' g h := by ext f u; simp [mul_assoc]

end General

section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ} {x : Fin k → SL2 p}

/-- Every nonconstant eigenvalue has multiplicity at least `(p-1)/2`. -/
lemma finrank_eig (t : ℝ) (f : SL2 p → ℝ) (hf0 : f ≠ 0) (hs : ∑ u, f u = 0)
    (hf : ∀ u, ∑ a : Lt k, f (u * gen x a) = t * f u) :
    (p - 1) / 2 ≤ Module.finrank ℂ (eig x (t : ℂ)) := by
  let F : eig x (t : ℂ) := ⟨WithLp.toLp 2 fun u => (f u : ℂ), fun u => by
    simpa using congrArg (fun r : ℝ => (r : ℂ)) (hf u)⟩
  refine frobenius (trans x (t : ℂ)) ?_
  by_contra hcon
  push Not at hcon
  apply hf0
  have hc : ∀ u, f u = f 1 := by
    intro u
    have h1 := congrArg (fun F : eig x (t : ℂ) => F.1 u) (hcon u F)
    have h2 : ((f (u⁻¹ * u) : ℝ) : ℂ) = f u := h1
    rw [inv_mul_cancel] at h2
    exact_mod_cast h2.symm
  simp only [hc, sum_const, nsmul_eq_mul] at hs
  have : f 1 = 0 := (mul_eq_zero.1 hs).resolve_left (by simp)
  funext u
  rw [hc u, this]; rfl

lemma card_SL2_le : Fintype.card (SL2 p) ≤ 2 * p ^ 3 := by
  classical
  let φ : SL2 p → Bool × (ZMod p × ZMod p × ZMod p) := fun g =>
    if g 0 0 = 0 then (false, g 0 1, g 1 1, 0) else (true, g 0 0, g 0 1, g 1 0)
  have hinj : Function.Injective φ := by
    intro g h hgh
    have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.2; rw [det_fin_two] at this; exact this
    have hh : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
      have := h.2; rw [det_fin_two] at this; exact this
    have key : g 0 0 = h 0 0 ∧ g 0 1 = h 0 1 ∧ g 1 0 = h 1 0 ∧ g 1 1 = h 1 1 := by
      by_cases h1 : g 0 0 = 0 <;> by_cases h2 : h 0 0 = 0 <;> simp [φ, h1, h2] at hgh
      · obtain ⟨e1, e2⟩ := hgh
        rw [h1] at hg; rw [h2] at hh
        have h3 : h 0 1 ≠ 0 := by intro h0; rw [h0] at hh; simp at hh
        refine ⟨by rw [h1, h2], e1, ?_, e2⟩
        rw [e1] at hg
        apply mul_left_cancel₀ h3
        linear_combination hh - hg
      · obtain ⟨e1, e2, e3⟩ := hgh
        refine ⟨e1, e2, e3, ?_⟩
        rw [e1, e2, e3] at hg
        apply mul_left_cancel₀ h2
        linear_combination hg - hh
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact key.1
    · exact key.2.1
    · exact key.2.2.1
    · exact key.2.2.2
  have := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card] at this
  calc _ ≤ _ := this
    _ = _ := by ring

lemma three_le_card : 3 ≤ Fintype.card (SL2 p) := by
  have h1 : Fintype.card (ZMod p) + 1 ≤ Fintype.card (SL2 p) := by
    have hinj : Function.Injective (fun o : Option (ZMod p) => o.elim (lo 1 : SL2 p) up) := by
      intro a b h
      have e : ∀ i j, (a.elim (lo 1 : SL2 p) up) i j = (b.elim (lo 1 : SL2 p) up) i j :=
        fun i j => by rw [show a.elim (lo 1 : SL2 p) up = b.elim (lo 1 : SL2 p) up from h]
      cases a <;> cases b
      · rfl
      · have := e 1 0; simp [up_val, lo_val] at this
      · have := e 1 0; simp [up_val, lo_val] at this
      · have := e 0 1; simp [up_val] at this; rw [this]
    simpa using Fintype.card_le_of_injective _ hinj
  rw [ZMod.card] at h1
  have := hp.1.two_le
  omega

/-- The eigenvalue bound in terms of the `ℓ²` norm of the walk. -/
lemma eig_le (hk : 0 < k) (hp5 : 5 ≤ p) (t : ℝ) (f : SL2 p → ℝ) (hf0 : f ≠ 0)
    (hs : ∑ u, f u = 0) (hf : ∀ u, ∑ a : Lt k, f (u * gen x a) = t * f u) (m : ℕ) :
    ((|t| / (2 * k)) ^ m) ^ 2 ≤ 8 * (p : ℝ) ^ 2 * ∑ g, nu x m g ^ 2 := by
  have h1 := trace_bound (x := x) (t : ℂ) m
  have h2 := finrank_eig t f hf0 hs hf
  have h3 : (p : ℝ) / 4 ≤ Module.finrank ℂ (eig x (t : ℂ)) := by
    have h4 : p ≤ 4 * ((p - 1) / 2) := by
      have := hp.1.eq_two_or_odd; omega
    have h5 : p ≤ 4 * Module.finrank ℂ (eig x (t : ℂ)) := h4.trans (by omega)
    have h6 : (p : ℝ) ≤ 4 * Module.finrank ℂ (eig x (t : ℂ)) := by exact_mod_cast h5
    linarith
  have h4 : (Fintype.card (SL2 p) : ℝ) ≤ 2 * p ^ 3 := by exact_mod_cast card_SL2_le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.1.pos
  have hk0 : (0:ℝ) < 2 * k := by have : (0:ℝ) < k := by exact_mod_cast hk
                                 positivity
  have hS : 0 ≤ ∑ g, (W x m g : ℝ) ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  have h5 : (p : ℝ) / 4 * (|t| ^ m) ^ 2 ≤ 2 * p ^ 3 * ∑ g, (W x m g : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right h3 (by positivity)).trans
      (h1.trans (mul_le_mul_of_nonneg_right h4 hS))
  rw [nu_sq_sum, div_pow, div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h6 : (p : ℝ) * (|t| ^ m) ^ 2 ≤ p * (8 * p ^ 2 * ∑ g, (W x m g : ℝ) ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left h6 hp0

end
end RandGen
