import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Frobenius: a nontrivial complex representation of `SL(2,p)` has dimension at least `(p-1)/2`. -/

namespace RandGen
open Matrix Module

abbrev SL2 (p : ℕ) := SpecialLinearGroup (Fin 2) (ZMod p)

section
variable {p : ℕ} [hp : Fact p.Prime]

def up (b : ZMod p) : SL2 p := ⟨!![1, b; 0, 1], by simp [det_fin_two]⟩
def lo (c : ZMod p) : SL2 p := ⟨!![1, 0; c, 1], by simp [det_fin_two]⟩
def wey : SL2 p := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩
def dia (a : (ZMod p)ˣ) : SL2 p := ⟨!![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)], by
  rw [det_fin_two_of, mul_zero, sub_zero, Units.mul_inv]⟩

lemma up_val (b : ZMod p) : ((up b : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, b; 0, 1] := rfl
lemma lo_val (b : ZMod p) : ((lo b : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; b, 1] := rfl
lemma wey_val : ((wey : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, 1; -1, 0] := rfl
lemma dia_val (a : (ZMod p)ˣ) : ((dia a : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
    !![(a : ZMod p), 0; 0, ((a⁻¹ : (ZMod p)ˣ) : ZMod p)] := rfl

lemma up_mul (b c : ZMod p) : up b * up c = up (b + c) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, up_val, up_val, up_val]
  simp [add_comm]

lemma up_zero : (up 0 : SL2 p) = 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_one, up_val, one_fin_two]

lemma up_pow (n : ℕ) : (up 1 : SL2 p) ^ n = up (n : ZMod p) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, up_zero]
  | succ n ih => rw [pow_succ, ih, up_mul]; push_cast; rfl

lemma wey_conj (b : ZMod p) : wey * up b = lo (-b) * wey := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, up_val, wey_val, lo_val]
  simp

lemma dia_conj (a : (ZMod p)ˣ) : dia a * up 1 = up ((a : ZMod p) ^ 2) * dia a := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, up_val, up_val, dia_val,
    mul_fin_two, mul_fin_two]
  have h : (a : ZMod p) ^ 2 * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) = a := by
    rw [pow_two, mul_assoc, Units.mul_inv, mul_one]
  rw [h]; simp only [mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add]

lemma decomp (g : SL2 p) (h : g 1 0 ≠ 0) :
    g = up ((g 0 0 - 1) / g 1 0) * lo (g 1 0) * up ((g 1 1 - 1) / g 1 0) := by
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2; rw [det_fin_two] at this; exact this
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, up_val, up_val, lo_val,
    mul_fin_two, mul_fin_two]
  conv_lhs => rw [eta_fin_two (g : Matrix (Fin 2) (Fin 2) (ZMod p))]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j
  · simp; field_simp; ring
  · simp; field_simp; linear_combination -hd
  · simp
  · simp; field_simp; ring

/-- `SL(2,p)` is the normal closure of one transvection. -/
lemma normal_eq_top (N : Subgroup (SL2 p)) [N.Normal] (h : up 1 ∈ N) : N = ⊤ := by
  have hu : ∀ b, up b ∈ N := fun b => by
    have := pow_mem h b.val
    rwa [up_pow, ZMod.natCast_zmod_val] at this
  have hl : ∀ c, lo c ∈ N := fun c => by
    have h1 := Subgroup.Normal.conj_mem ‹N.Normal› _ (hu (-c)) wey
    rwa [wey_conj, neg_neg, mul_assoc, mul_inv_cancel, mul_one] at h1
  have hc : ∀ g : SL2 p, g 1 0 ≠ 0 → g ∈ N := fun g hg => by
    rw [decomp g hg]; exact mul_mem (mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  by_cases hg : g 1 0 = 0
  · have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.2; rw [det_fin_two] at this; exact this
    have h1 : (g * lo 1 : SL2 p) 1 0 ≠ 0 := by
      have : (g * lo 1 : SL2 p) 1 0 = g 1 0 + g 1 1 := by
        rw [SpecialLinearGroup.coe_mul, lo_val]
        simp [mul_apply]
      rw [this, hg, zero_add]
      intro h0
      rw [h0, hg] at hd; simp at hd
    exact (Subgroup.mul_mem_cancel_right N (hl 1)).1 (hc _ h1)
  · exact hc g hg

lemma exists_eigen_aux {V : Type*} [AddCommGroup V] [Module ℂ V] (U : End ℂ V)
    (W : Submodule ℂ V) (hW : ∀ x ∈ W, U x ∈ W) (s : Finset ℂ) :
    ∀ w ∈ W, w ≠ 0 → Polynomial.aeval U (∏ ζ ∈ s, (Polynomial.X - Polynomial.C ζ)) w = 0 →
      ∃ ζ : ℂ, ∃ v ∈ W, v ≠ 0 ∧ U v = ζ • v := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w _ h0 h; simp at h; exact absurd h h0
  | insert a s ha ih =>
    intro w hw h0 h
    by_cases h1 : U w - a • w = 0
    · exact ⟨a, w, hw, h0, sub_eq_zero.1 h1⟩
    · refine ih _ (W.sub_mem (hW w hw) (W.smul_mem a hw)) h1 ?_
      rw [Finset.prod_insert ha, mul_comm, map_mul, Module.End.mul_apply] at h
      simpa using h

/-- An operator of finite order has an eigenvector in every nonzero invariant subspace. -/
lemma exists_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] (U : End ℂ V) {n : ℕ} (hn : 0 < n)
    (hU : U ^ n = 1) (W : Submodule ℂ V) (hW : ∀ x ∈ W, U x ∈ W) (w : V) (hw : w ∈ W)
    (h0 : w ≠ 0) : ∃ ζ : ℂ, ∃ v ∈ W, v ≠ 0 ∧ U v = ζ • v := by
  refine exists_eigen_aux U W hW (Polynomial.nthRootsFinset n (1 : ℂ)) w hw h0 ?_
  rw [← Polynomial.X_pow_sub_one_eq_prod hn (Complex.isPrimitiveRoot_exp n hn.ne')]
  simp [hU]

theorem frobenius {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL2 p →* End ℂ V) (hρ : ∃ g v, ρ g v ≠ v) : (p - 1) / 2 ≤ finrank ℂ V := by
  classical
  have hU : ρ (up 1) ≠ 1 := by
    intro h
    have : (ρ.ker) = ⊤ := normal_eq_top _ (MonoidHom.mem_ker.2 h)
    obtain ⟨g, v, hv⟩ := hρ
    have hg : g ∈ ρ.ker := this ▸ Subgroup.mem_top g
    rw [MonoidHom.mem_ker] at hg
    exact hv (by rw [hg]; rfl)
  set U := ρ (up 1) with hUdef
  have hUp : U ^ p = 1 := by
    rw [hUdef, ← map_pow, up_pow, CharP.cast_eq_zero, ← map_one ρ]
    rw [up_zero]
  -- an eigenvector in the range of `U - 1`
  let W := LinearMap.range (U - 1)
  have hW : ∀ x ∈ W, U x ∈ W := by
    rintro _ ⟨y, rfl⟩
    exact ⟨U y, by simp⟩
  obtain ⟨x, hx⟩ : ∃ x, (U - 1) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hU (sub_eq_zero.1 (LinearMap.ext hcon))
  obtain ⟨ζ, v, ⟨y, hy⟩, hv0, hUv⟩ := exists_eigen U hp.1.pos hUp W hW _ ⟨x, rfl⟩ hx
  have hpow : ∀ n : ℕ, (U ^ n) v = ζ ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hUv, smul_smul, pow_succ]
  have hζp : ζ ^ p = 1 := by
    have := hpow p
    rw [hUp] at this
    have h2 : (ζ ^ p - 1) • v = 0 := by rw [sub_smul, ← this]; simp
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv0)
  have hζ1 : ζ ≠ 1 := by
    intro h1
    have h2 : (∑ i ∈ Finset.range p, U ^ i) v = (p : ℂ) • v := by
      rw [LinearMap.sum_apply]
      simp [hpow, h1, Nat.cast_smul_eq_nsmul]
    have h3 : (∑ i ∈ Finset.range p, U ^ i) * (U - 1) = 0 := by
      rw [geom_sum_mul, hUp, sub_self]
    have h4 : (∑ i ∈ Finset.range p, U ^ i) v = 0 := by
      rw [← hy, ← Module.End.mul_apply, h3]; rfl
    rw [h4] at h2
    exact hv0 ((smul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hp.1.ne_zero))
  have hprim : IsPrimitiveRoot ζ p := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime hζp hζ1] at this
  -- the family of eigenvectors
  have hun : ∀ i : Fin ((p - 1) / 2), ((i.1 + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro i h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    have := i.2; omega
  let d : Fin ((p - 1) / 2) → SL2 p := fun i => dia (Units.mk0 _ (hun i))
  let μ : Fin ((p - 1) / 2) → ℂ := fun i => ζ ^ ((((i.1 + 1 : ℕ) : ZMod p) ^ 2).val)
  let w : Fin ((p - 1) / 2) → V := fun i => ρ (d i)⁻¹ v
  have hinj : Function.Injective μ := by
    intro i j hij
    have h1 := hprim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hij
    have h2 := ZMod.val_injective p h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h3
      rw [Nat.mod_eq_of_lt (by have := i.2; omega), Nat.mod_eq_of_lt (by have := j.2; omega)] at this
      exact Fin.ext (by omega)
    · exfalso
      have h4 : ((i.1 + 1 + (j.1 + 1) : ℕ) : ZMod p) = 0 := by
        push_cast at h3 ⊢; rw [h3]; ring
      rw [ZMod.natCast_eq_zero_iff] at h4
      have := Nat.le_of_dvd (by omega) h4
      have := i.2; have := j.2; omega
  have heig : ∀ i, U.HasEigenvector (μ i) (w i) := by
    intro i
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · have h1 : up 1 * (d i)⁻¹ = (d i)⁻¹ * up (((i.1 + 1 : ℕ) : ZMod p) ^ 2) := by
        have := dia_conj (Units.mk0 _ (hun i))
        rw [Units.val_mk0] at this
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
        exact this
      have h2 : up (((i.1 + 1 : ℕ) : ZMod p) ^ 2) =
          (up 1 : SL2 p) ^ ((((i.1 + 1 : ℕ) : ZMod p) ^ 2).val) := by
        rw [up_pow, ZMod.natCast_zmod_val]
      change (ρ (up 1)) (ρ (d i)⁻¹ v) = _
      rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, h2, map_pow,
        ← hUdef, hpow, map_smul]
    · intro h0
      apply hv0
      have : ρ (d i) (w i) = v := by
        change ρ (d i) (ρ (d i)⁻¹ v) = v
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [← this, h0, map_zero]
  have := (Module.End.eigenvectors_linearIndependent' U μ hinj w heig).fintype_card_le_finrank
  simpa using this
end
end RandGen
