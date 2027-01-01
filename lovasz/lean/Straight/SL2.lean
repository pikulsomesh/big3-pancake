import Straight.ProductOdd
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.Finite.Basic

/-! An example for Theorem 11 of `STRAIGHT.md`: two generators of the group `SL(2, q)`, where `q` is a
power of 2. -/

namespace Straight

universe u

open Matrix SimpleGraph
open Classical

namespace SL2

variable {F : Type u} [Field F]

lemma ext4 {x y : SpecialLinearGroup (Fin 2) F} (h1 : x.1 0 0 = y.1 0 0) (h2 : x.1 0 1 = y.1 0 1)
    (h3 : x.1 1 0 = y.1 1 0) (h4 : x.1 1 1 = y.1 1 1) : x = y := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  exacts [h1, h2, h3, h4]

/-- The entries of a product. -/
lemma mul_entry (x y : SpecialLinearGroup (Fin 2) F) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j := by
  change (x.1 * y.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The diagonal matrix with entries `s` and `s⁻¹`. -/
def dm (s : Fˣ) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![(s : F), 0; 0, ((s⁻¹ : Fˣ) : F)], by simp [det_fin_two_of]⟩

@[simp] lemma dg00 (s : Fˣ) : (dm s).1 0 0 = s := rfl
@[simp] lemma dg01 (s : Fˣ) : (dm s).1 0 1 = 0 := rfl
@[simp] lemma dg10 (s : Fˣ) : (dm s).1 1 0 = 0 := rfl
@[simp] lemma dg11 (s : Fˣ) : (dm s).1 1 1 = (s : F)⁻¹ := by
  change ((s⁻¹ : Fˣ) : F) = _
  exact Units.val_inv_eq_inv_val s

/-- The diagonal matrices as a homomorphism. -/
def dg : Fˣ →* SpecialLinearGroup (Fin 2) F :=
  MonoidHom.mk' dm fun s t => by apply ext4 <;> simp only [mul_entry] <;> simp [mul_comm]

/-- The matrix `(1 x; 0 1)`. -/
def up (x : F) : SpecialLinearGroup (Fin 2) F := ⟨!![1, x; 0, 1], by simp [det_fin_two_of]⟩

@[simp] lemma up00 (x : F) : (up x).1 0 0 = 1 := rfl
@[simp] lemma up01 (x : F) : (up x).1 0 1 = x := rfl
@[simp] lemma up10 (x : F) : (up x).1 1 0 = 0 := rfl
@[simp] lemma up11 (x : F) : (up x).1 1 1 = 1 := rfl

lemma dg_eq (s : Fˣ) : dg s = dm s := rfl

lemma dg_inj : Function.Injective (dg : Fˣ → SpecialLinearGroup (Fin 2) F) := fun s t h =>
  Units.ext (by rw [← dg00 s, ← dg00 t, ← dg_eq, ← dg_eq, h])

lemma up_mul (x y : F) : up x * up y = up (x + y) := by
  apply ext4 <;> simp only [mul_entry] <;> simp [add_comm]

/-- A conjugate of `up x` by a diagonal matrix. -/
lemma dg_up (s : Fˣ) (x : F) : dg s * up x = up (s * s * x) * dg s := by
  rw [dg_eq]
  apply ext4 <;> simp only [mul_entry] <;> simp
  field_simp

lemma up_zero : up (0 : F) = 1 := by apply ext4 <;> simp

variable [CharP F 2]

/-- The matrix `(x 1; 1 0)`. -/
def ma (x : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![x, 1; 1, 0], by rw [det_fin_two_of, mul_zero, zero_sub, mul_one, CharTwo.neg_eq]⟩

@[simp] lemma ma00 (x : F) : (ma x).1 0 0 = x := rfl
@[simp] lemma ma01 (x : F) : (ma x).1 0 1 = 1 := rfl
@[simp] lemma ma10 (x : F) : (ma x).1 1 0 = 1 := rfl
@[simp] lemma ma11 (x : F) : (ma x).1 1 1 = 0 := rfl

lemma two0 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1

lemma aba (t : Fˣ) : ma (t : F) * ma (t : F)⁻¹ * ma (t : F) = dg t := by
  rw [dg_eq]
  apply ext4 <;> simp only [mul_entry] <;> simp [two0]

lemma ab_inv (t : Fˣ) : ma (t : F) = up ((t : F) + (t : F)⁻¹) * ma (t : F)⁻¹ := by
  apply ext4 <;> simp only [mul_entry] <;> simp
  rw [add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma ab3 (t : Fˣ) : (ma (t : F) * ma (t : F)⁻¹) ^ 3 = 1 := by
  have h : ∀ x y : SpecialLinearGroup (Fin 2) F, (x * y) ^ 3 = (x * y * x) * (y * x * y) := fun x y => by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h2 := aba (t⁻¹ : Fˣ)
  rw [Units.val_inv_eq_inv_val, inv_inv] at h2
  rw [h, aba, h2, ← map_mul, mul_inv_cancel, map_one]

lemma ab2 (t : Fˣ) : (ma (t : F) * (ma (t : F)⁻¹)⁻¹) ^ 2 = 1 := by
  have h : ma (t : F) * (ma (t : F)⁻¹)⁻¹ = up ((t : F) + (t : F)⁻¹) := by
    conv_lhs => rw [ab_inv t]
    rw [mul_inv_cancel_right]
  rw [h, pow_two, up_mul, CharTwo.add_self_eq_zero]
  apply ext4 <;> simp

/-- In a finite field of characteristic 2 a unit with `s⁻¹ = s` is 1. -/
lemma unit_one {s : Fˣ} (h : (s : F)⁻¹ = s) : s = 1 := by
  have h1 : (s : F) * s = 1 := (congrArg (· * (s : F)) h).symm.trans (inv_mul_cancel₀ s.ne_zero)
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · exact Units.ext h2
  · rw [CharTwo.neg_eq] at h2
    exact Units.ext h2

/-- The two matrices generate `SL(2, q)`. -/
lemma gen [Finite F] (t : Fˣ) (ht : ∀ x : Fˣ, x ∈ Subgroup.zpowers t) (h1 : t ≠ 1) :
    Subgroup.closure {ma (t : F), ma (t : F)⁻¹} = (⊤ : Subgroup (SpecialLinearGroup (Fin 2) F)) := by
  set H := Subgroup.closure {ma (t : F), ma (t : F)⁻¹} with hH
  have ha : ma (t : F) ∈ H := Subgroup.subset_closure (by simp)
  have hb : ma (t : F)⁻¹ ∈ H := Subgroup.subset_closure (by simp)
  have hd : ∀ s : Fˣ, dg s ∈ H := fun s => by
    obtain ⟨k, rfl⟩ := ht s
    change dg (t ^ k) ∈ H
    rw [map_zpow, ← aba]
    exact H.zpow_mem (H.mul_mem (H.mul_mem ha hb) ha) k
  have hx : (t : F) + (t : F)⁻¹ ≠ 0 := fun h =>
    h1 (unit_one ((neg_eq_of_add_eq_zero_right h).symm.trans (CharTwo.neg_eq _)))
  have hu0 : up ((t : F) + (t : F)⁻¹) ∈ H := by
    have h2 := H.mul_mem ha (H.inv_mem hb)
    rwa [show ma (t : F) * (ma (t : F)⁻¹)⁻¹ = up ((t : F) + (t : F)⁻¹) by
      conv_lhs => rw [ab_inv t]
      rw [mul_inv_cancel_right]] at h2
  have hu : ∀ y : F, up y ∈ H := fun y => by
    by_cases hy : y = 0
    · rw [hy, up_zero]; exact H.one_mem
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) (y / ((t : F) + (t : F)⁻¹))
    have hr0 : r ≠ 0 := fun h => by
      rw [h, mul_zero, div_eq_zero_iff] at hr
      exact hr.elim hy hx
    have h2 := H.mul_mem (H.mul_mem (hd (Units.mk0 r hr0)) hu0) (H.inv_mem (hd (Units.mk0 r hr0)))
    rw [dg_up, mul_inv_cancel_right, Units.val_mk0, ← hr, div_mul_cancel₀ _ hx] at h2
    exact h2
  have hs : ma (0 : F) ∈ H := by
    have h2 := H.mul_mem (hu t) ha
    rwa [show up (t : F) * ma (t : F) = ma 0 by
      apply ext4 <;> simp only [mul_entry] <;> simp [CharTwo.add_self_eq_zero]] at h2
  refine eq_top_iff.2 fun M _ => ?_
  have hM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
  by_cases h10 : M.1 1 0 = 0
  · rw [h10, mul_zero, sub_zero] at hM
    have h00 : M.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hM
    have h2 : M = up (M.1 0 1 * M.1 0 0) * dg (Units.mk0 _ h00) := by
      rw [dg_eq]
      apply ext4 <;> simp only [mul_entry] <;> simp [h10]
      · field_simp
      · exact eq_inv_of_mul_eq_one_right hM
    rw [h2]
    exact H.mul_mem (hu _) (hd _)
  · have h2 : M = up (M.1 0 0 / M.1 1 0) * ma 0 * dg (Units.mk0 _ h10) * up (M.1 1 1 / M.1 1 0) := by
      rw [dg_eq]
      apply ext4 <;> simp only [mul_entry] <;> simp
      · field_simp
      · field_simp
        linear_combination (-1 : F) * hM - two0 (F := F)
      · field_simp
    rw [h2]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hu _) hs) (hd _)) (hu _)

end SL2

open SL2 in
/-- **An example for Theorem 11 (a)** of `STRAIGHT.md`. Let `F` be a finite field of characteristic 2
with at least 32 elements, and let `t` generate its multiplicative group. The matrices `(t 1; 1 0)` and
`(t⁻¹ 1; 1 0)` generate `SL(2, F)`, and the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_sl2 {F : Type u} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (t : Fˣ)
    (ht : ∀ x : Fˣ, x ∈ Subgroup.zpowers t) (hF : 32 ≤ Fintype.card F)
    (a b : SpecialLinearGroup (Fin 2) F) (ha : a.1 = !![(t : F), 1; 1, 0])
    (hb : b.1 = !![(t : F)⁻¹, 1; 1, 0]) :
    Subgroup.closure {a, b} = ⊤ ∧
      ∀ v, ∃ p : (mulCayley ({a, b} : Set (SpecialLinearGroup (Fin 2) F))).Walk v v,
        p.IsHamiltonianCycle := by
  obtain rfl : a = ma (t : F) := Subtype.ext ha
  obtain rfl : b = ma (t : F)⁻¹ := Subtype.ext hb
  have ho : orderOf t = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ht, Nat.card_eq_fintype_card, Fintype.card_units]
  have h1 : t ≠ 1 := fun h => by rw [h, orderOf_one] at ho; omega
  have hR : ∀ d ∈ Subgroup.zpowers (ma (t : F) * ma (t : F)⁻¹ * ma (t : F)), ∃ s : Fˣ, d = dg s :=
    fun d hd => by
      obtain ⟨k, rfl⟩ := hd
      exact ⟨t ^ k, by rw [map_zpow, ← aba]⟩
  refine ⟨gen t ht h1, fun v => hamilton_cycle_product_three_involution _ _ (gen t ht h1) (ab3 t)
    (Or.inr (Or.inr (ab2 t))) (fun N hN hle => (Subgroup.eq_bot_iff_forall N).2 fun n hn => ?_)
    (fun d hd h2 => ?_) ?_ v⟩
  · obtain ⟨s, rfl⟩ := hR n (hle hn)
    obtain ⟨s', h3⟩ := hR _ (hle (hN.conj_mem _ hn (up 1)))
    have h4 := mul_inv_eq_iff_eq_mul.1 h3
    have h5 := congrArg (fun x : SpecialLinearGroup (Fin 2) F => x.1 0 0) h4
    have h6 := congrArg (fun x : SpecialLinearGroup (Fin 2) F => x.1 0 1) h4
    simp only [mul_entry, dg_eq] at h5 h6
    simp at h5 h6
    rw [unit_one (s := s) (by rw [h6, h5]), map_one]
  · obtain ⟨s, rfl⟩ := hR d hd
    have h5 := congrArg (fun x : SpecialLinearGroup (Fin 2) F => x.1 1 0) h2
    simp only [pow_two, mul_entry, dg_eq] at h5
    simp at h5
  · rw [aba, orderOf_injective dg dg_inj, ho]
    omega

end Straight
