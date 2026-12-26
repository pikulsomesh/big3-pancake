import FlipsK.Rewire
import Mathlib.Data.ZMod.Basic

/-!
# Circles, gaps and blocks

A stack is a permutation of `ZMod n`, from positions to pancakes. It is read from a circle `y`, starting at a gap `g`,
to the right (`e = true`) or to the left (`e = false`). The third flip `c` moves only the first `k` positions.
-/

namespace FlipsK
open Equiv

abbrev P (n : ℕ) := Perm (ZMod n)

section
variable {n : ℕ} [NeZero n]

/-- reading from the gap `g` in the direction `e` -/
def d (g : ZMod n) (e : Bool) : P n := if e then Equiv.addLeft g else Equiv.subLeft (g - 1)
@[simp] theorem d_true (g i : ZMod n) : d g true i = g + i := rfl
@[simp] theorem d_false (g i : ZMod n) : d g false i = g - 1 - i := rfl
@[simp] theorem d_true_symm (g i : ZMod n) : (d g true)⁻¹ i = i - g := by
  rw [Perm.inv_eq_iff_eq]; simp
@[simp] theorem d_false_symm (g i : ZMod n) : (d g false)⁻¹ i = g - 1 - i := by
  rw [Perm.inv_eq_iff_eq]; simp

/-- the stack read from the circle `y` -/
def st (y : P n) (g : ZMod n) (e : Bool) : P n := y * d g e

/-- turn over all pancakes -/
def rn : P n := Equiv.subLeft (-1)
/-- turn over all pancakes but the last -/
def rm : P n := Equiv.subLeft (-2)
@[simp] theorem rn_apply (i : ZMod n) : (rn : P n) i = -1 - i := rfl
@[simp] theorem rm_apply (i : ZMod n) : (rm : P n) i = -2 - i := rfl

theorem rn_rn : (rn : P n) * rn = 1 := by ext i; simp
theorem rm_rm : (rm : P n) * rm = 1 := by ext i; simp
theorem st_rn (y : P n) (g e) : st y g e * rn = st y g (!e) := by
  rw [st, st, mul_assoc]; congr 1; ext i; cases e <;> simp <;> ring_nf
theorem st_rm_true (y : P n) (g) : st y g true * rm = st y (g - 1) false := by
  rw [st, st, mul_assoc]; congr 1; ext i; simp; ring_nf
theorem st_rm_false (y : P n) (g) : st y g false * rm = st y (g + 1) true := by
  rw [st, st, mul_assoc]; congr 1; ext i; simp; ring_nf

/-- what `c` does to the circle, at the gap `g` on the side `e` -/
def mv (c : P n) (g : ZMod n) (e : Bool) : P n := d g e * c * (d g e)⁻¹
theorem st_c (c y : P n) (g e) : st y g e * c = st (y * mv c g e) g e := by simp [st, mv, mul_assoc]

/-! ## The standard reading of a circle -/

/-- pancake `0` at position `0`, and its neighbours in increasing order -/
def Cn (y : P n) : Prop := y 0 = 0 ∧ (y 1).val < (y (-1)).val

theorem exists_st (hn : 3 ≤ n) (v : P n) : ∃ y g e, Cn y ∧ v = st y g e := by
  set p := v⁻¹ 0 with hp
  have hv : v p = 0 := by simp [hp]
  have hne : v (p + 1) ≠ v (p - 1) := by
    intro h
    have h := v.injective h
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
  have hne' : (v (p + 1)).val ≠ (v (p - 1)).val := fun h => hne (ZMod.val_injective n h)
  rcases Nat.lt_or_gt_of_ne hne' with h | h
  · refine ⟨v * (d (-p) true)⁻¹, -p, true, ⟨?_, ?_⟩, by simp [st]⟩
    · rw [Perm.mul_apply, d_true_symm, zero_sub, neg_neg, hv]
    · simp only [Perm.mul_apply, d_true_symm]
      rwa [show 1 - -p = p + 1 by ring, show -1 - -p = p - 1 by ring]
  · refine ⟨v * (d (p + 1) false)⁻¹, p + 1, false, ⟨?_, ?_⟩, by simp [st]⟩
    · rw [Perm.mul_apply, d_false_symm, add_sub_cancel_right, sub_zero, hv]
    · simp only [Perm.mul_apply, d_false_symm]
      rwa [show p + 1 - 1 - 1 = p - 1 by ring, show p + 1 - 1 - -1 = p + 1 by ring]

theorem st_inj {y y' : P n} (h : Cn y) (h' : Cn y') {g g' e e'} (E : st y g e = st y' g' e') :
    y = y' ∧ g = g' ∧ e = e' := by
  have key : ∀ i, y (d g e i) = y' (d g' e' i) := fun i => by
    have := congrArg (fun f : P n => f i) E; simpa [st] using this
  have inj0 : ∀ {z : P n}, Cn z → ∀ i, z i = 0 → i = 0 := fun hz i h => _root_.Equiv.injective _ (h.trans hz.1.symm)
  cases e <;> cases e'
  · have h0 := key (g - 1)
    simp only [d_false, sub_self, h.1] at h0
    have h1 := inj0 h' _ h0.symm
    have hg : g = g' := by linear_combination -h1
    subst hg
    exact ⟨by ext i; have := key (g - 1 - i); simp at this; rw [this], rfl, rfl⟩
  · exfalso
    have h0 := key (g - 1)
    simp only [d_false, d_true, sub_self, h.1] at h0
    have h1 := inj0 h' _ h0.symm
    have k1 := key (g - 2)
    have k2 := key g
    simp only [d_false, d_true] at k1 k2
    rw [show g - 1 - (g - 2) = 1 by ring, show g' + (g - 2) = -1 by linear_combination h1] at k1
    rw [show g - 1 - g = -1 by ring, show g' + g = 1 by linear_combination h1] at k2
    have a1 := h.2; have a2 := h'.2
    rw [k1, k2] at a1; omega
  · exfalso
    have h0 := key (-g)
    simp only [d_false, d_true, add_neg_cancel, h.1] at h0
    have h1 := inj0 h' _ h0.symm
    have k1 := key (1 - g)
    have k2 := key (-1 - g)
    simp only [d_false, d_true] at k1 k2
    rw [show g + (1 - g) = 1 by ring, show g' - 1 - (1 - g) = -1 by linear_combination h1] at k1
    rw [show g + (-1 - g) = -1 by ring, show g' - 1 - (-1 - g) = 1 by linear_combination h1] at k2
    have a1 := h.2; have a2 := h'.2
    rw [k1, k2] at a1; omega
  · have h0 := key (-g)
    simp only [d_true, add_neg_cancel, h.1] at h0
    have h1 := inj0 h' _ h0.symm
    have hg : g = g' := by linear_combination -h1
    subst hg
    exact ⟨by ext i; have := key (i - g); simp at this; rw [this], rfl, rfl⟩

/-! ## Positions as numbers -/

theorem val_nat {G : ℕ} (h : G < n) : ((G : ℕ) : ZMod n).val = G := ZMod.val_natCast_of_lt h

theorem val_right {g i : ZMod n} (h : g.val + i.val < n) : (g + i).val = g.val + i.val := ZMod.val_add_of_lt h

theorem val_left {g i : ZMod n} (h : i.val + 1 ≤ g.val) : (g - 1 - i).val = g.val - 1 - i.val := by
  have : g - 1 - i = ((g.val - 1 - i.val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this, val_nat]
  have := ZMod.val_lt g; omega

end
end FlipsK
