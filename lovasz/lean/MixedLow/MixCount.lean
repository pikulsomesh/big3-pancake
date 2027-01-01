import DenseSharp.AlgIneq

/-! Two lemmas for the number of mixed values: residues with differences that have a large gcd with `m`,
and the coset of mixed values from a commuting difference. -/

namespace MixedLow

open Finset Dense DenseSharp
open scoped Classical

variable {m : ℕ} [NeZero m]

/-- Residues of one class modulo `g` whose differences `t` satisfy `W gcd(t, m) ≥ m`: at most `W` of
them. So a set of residues with this property for each class has at most `g W` elements. -/
lemma card_le_classes (B : Finset (ZMod m)) {g W : ℕ} (g0 : 0 < g) (hW : 0 < W)
    (h : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → (g : ℤ) ∣ (x'.val : ℤ) - x.val →
      m ≤ Int.gcd ((x'.val : ℤ) - x.val) m * W) : B.card ≤ g * W := by
  have m0 := NeZero.pos m
  have hc : (range g ×ˢ range W).card = g * W := by rw [card_product, card_range, card_range]
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun x => (x.val % g, x.val * W / m)) (fun x _ => ?_) ?_
  · refine mem_coe.2 (mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ g0), mem_range.2 ?_⟩)
    rw [Nat.div_lt_iff_lt_mul m0, mul_comm W]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hW
  · intro x hx x' hx' he
    simp only [Prod.mk.injEq] at he
    by_contra hne
    have h1 := h x hx x' hx' hne ((Nat.modEq_iff_dvd).1 he.1)
    set t : ℤ := (x'.val : ℤ) - x.val with ht
    have t0 : t ≠ 0 := fun h0 => hne (ZMod.val_injective m (by omega))
    have h2 : Int.gcd t m ≤ t.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.gcd_dvd_natAbs_left _ _)
    have h3 : m ≤ t.natAbs * W := h1.trans (Nat.mul_le_mul_right _ h2)
    have e1 := Nat.div_add_mod (x.val * W) m
    have e2 := Nat.div_add_mod (x'.val * W) m
    have l1 := Nat.mod_lt (x.val * W) m0
    have l2 := Nat.mod_lt (x'.val * W) m0
    rw [he.2] at e1
    generalize m * (x'.val * W / m) = q at *
    have h4 : (m : ℤ) ≤ |t| * W := by rw [Int.abs_eq_natAbs]; exact_mod_cast h3
    have h5 : |t| * W = |(x'.val * W : ℕ) - ((x.val * W : ℕ) : ℤ)| := by
      have hW0 : |(W : ℤ)| = W := abs_of_nonneg (by positivity)
      rw [← hW0, ← abs_mul, ht]
      congr 1; push_cast; ring
    rw [h5, le_abs] at h4
    omega

variable {G : Type*} [Group G] {a b r s u w : G}

/-- Mixed values `x`, `x + t` with a commuting `t` give a whole coset. -/
lemma mixed_coset (H : Sys a b r s u w) {x t y y' : ℤ} (C : Commute (r ^ t) (s ^ t))
    (h : r ^ x * s ^ x * (r ^ y * w) = 1)
    (h' : r ^ (x + t) * s ^ (x + t) * (r ^ y' * w) = 1) (j : ℤ) :
    r ^ (x + t * j) * s ^ (x + t * j) * (r ^ (y - (y - y') * j) * w) = 1 := by
  have e1 := congrArg (· ^ j) (H.m1 h h')
  simp only [conj_zpow, ← zpow_mul] at e1
  rw [C.mul_zpow, ← zpow_mul, ← zpow_mul] at e1
  have e2 : r ^ x * s ^ x = (r ^ y * w)⁻¹ := eq_inv_of_mul_eq_one_left h
  calc r ^ (x + t * j) * s ^ (x + t * j) * (r ^ (y - (y - y') * j) * w)
      = r ^ x * (r ^ (t * j) * s ^ (t * j)) * s ^ x * (r ^ (y - (y - y') * j) * w) := by
        rw [zpow_add r, add_comm x, zpow_add s]; simp only [mul_assoc]
    _ = (r ^ x * s ^ x) * r ^ ((y - y') * j) * (r ^ (y - (y - y') * j) * w) := by
        rw [e1]; simp only [mul_assoc, inv_mul_cancel_left]
    _ = 1 := by
        rw [e2, mul_assoc, ← mul_assoc (r ^ ((y - y') * j)), ← zpow_add,
          add_sub_cancel, inv_mul_cancel]

end MixedLow
