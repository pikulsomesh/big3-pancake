import Flips2.Glue
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Words, windows and the gadgets

A word is a permutation `x` of `ℕ`: the letter at position `j` is `x j`. Multiplying on the right moves
positions, multiplying on the left renames letters. A window of width `m + 2` occupies the positions
`1, …, m + 2`. Gap `g` lies between the positions `g` and `g + 1`, and has a left and a right side.
-/

namespace Flips2
open List

abbrev W := Equiv.Perm ℕ
/-- word, gap, side (`false` is the left side of the gap, `true` the right side) -/
abbrev Vx := W × ℕ × Bool

/-- exchange the positions `j` and `j + 1` -/
def s (j : ℕ) : W := Equiv.swap j (j + 1)

@[simp] theorem s_sq (j : ℕ) : s j * s j = 1 := Equiv.swap_mul_self _ _
theorem s_comm {i j : ℕ} (h : i + 2 ≤ j) : s i * s j = s j * s i := by
  unfold s
  refine (Equiv.Perm.Disjoint.commute fun x => ?_).eq
  by_cases h1 : x = i ∨ x = i + 1
  · right; exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · left; exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- the words that only use positions `1, …, w` -/
def G (w : ℕ) : Subgroup W where
  carrier := {x | ∀ i, i = 0 ∨ w < i → x i = i}
  mul_mem' := by intro a b ha hb i hi; rw [Equiv.Perm.mul_apply, hb i hi, ha i hi]
  one_mem' := by intro i _; rfl
  inv_mem' := by intro a ha i hi; rw [Equiv.Perm.inv_eq_iff_eq]; exact (ha i hi).symm

theorem mem_G {w x} : x ∈ G w ↔ ∀ i, i = 0 ∨ w < i → x i = i := Iff.rfl
theorem G_mono {w w' : ℕ} (h : w ≤ w') : G w ≤ G w' := fun _ hx i hi => hx i (by omega)
theorem s_mem {w j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 ≤ w) : s j ∈ G w := fun i hi =>
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-! ## Six-sets -/

/-- the word number `p` of a six-set; `p / 4` counts the 3-cycle and `p / 2 % 2` the exchange -/
def wd (z t x : W) (p : ℕ) : W := x * z ^ (p / 4) * t ^ (p / 2 % 2)

def InSet (z t x y : W) : Prop := ∃ p < 12, y = wd z t x p

/-- the two exchanges and the 3-cycle of a joint -/
structure Trip (z t o : W) : Prop where
  z3 : z ^ 3 = 1
  t2 : t * t = 1
  o2 : o * o = 1
  zt : z * t = t * z
  zo : z * o = o * z
  t_o : t * o = o * t

theorem s_l (j : ℕ) : s j j = j + 1 := Equiv.swap_apply_left _ _
theorem s_r (j : ℕ) : s j (j + 1) = j := Equiv.swap_apply_right _ _
theorem s_ne {j i : ℕ} (h : i ≠ j) (h' : i ≠ j + 1) : s j i = i := Equiv.swap_apply_of_ne_of_ne h h'

theorem cyc3 (j : ℕ) : (s j * s (j + 1)) ^ 3 = 1 := by
  have e0 : s (j + 1) j = j := s_ne (by omega) (by omega)
  have e1 : s j (j + 2) = j + 2 := s_ne (by omega) (by omega)
  have e2 : s (j + 1) (j + 1) = j + 2 := s_l _
  have e3 : s (j + 1) (j + 2) = j + 1 := s_r _
  ext x
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases h1 : x = j
  · subst h1; simp only [e0, e1, e2, e3, s_l, s_r]
  by_cases h2 : x = j + 1
  · subst h2; simp only [e0, e1, e2, e3, s_l, s_r]
  by_cases h3 : x = j + 2
  · subst h3; simp only [e0, e1, e2, e3, s_l, s_r]
  · rw [s_ne (j := j + 1) (i := x) (by omega) (by omega), s_ne (j := j) (i := x) (by omega) (by omega),
      s_ne (j := j + 1) (i := x) (by omega) (by omega), s_ne (j := j) (i := x) (by omega) (by omega),
      s_ne (j := j + 1) (i := x) (by omega) (by omega), s_ne (j := j) (i := x) (by omega) (by omega)]

theorem trip_end {j k : ℕ} (hj : 4 ≤ j) (hk : j + 2 ≤ k) : Trip (s 1 * s 2) (s j) (s k) where
  z3 := cyc3 1
  t2 := s_sq _
  o2 := s_sq _
  zt := by rw [mul_assoc, s_comm (i := 2) (j := j) (by omega), ← mul_assoc, s_comm (i := 1) (j := j) (by omega), mul_assoc]
  zo := by rw [mul_assoc, s_comm (i := 2) (j := k) (by omega), ← mul_assoc, s_comm (i := 1) (j := k) (by omega), mul_assoc]
  t_o := s_comm hk

theorem trip_start : Trip (s 4 * s 5) (s 2) (s 0) where
  z3 := cyc3 4
  t2 := s_sq _
  o2 := s_sq _
  zt := by rw [mul_assoc, ← s_comm (i := 2) (j := 5) (by omega), ← mul_assoc, ← s_comm (i := 2) (j := 4) (by omega), mul_assoc]
  zo := by rw [mul_assoc, ← s_comm (i := 0) (j := 5) (by omega), ← mul_assoc, ← s_comm (i := 0) (j := 4) (by omega), mul_assoc]
  t_o := (s_comm (by omega)).symm

/-! ## The four types and the gadgets -/

def T0 : List (ℕ × ℕ) := [(0, 5), (1, 3), (2, 11), (4, 9), (6, 8), (7, 10)]
def T1 : List (ℕ × ℕ) := [(0, 9), (1, 7), (2, 4), (3, 10), (5, 8), (6, 11)]
def T2 : List (ℕ × ℕ) := [(0, 5), (1, 11), (2, 4), (3, 9), (6, 8), (7, 10)]
def TL : List (ℕ × ℕ) := [(0, 5), (1, 7), (2, 8), (3, 10), (4, 9), (6, 11)]
def TS : List (ℕ × ℕ) := [(0, 2), (1, 4), (3, 9), (5, 7), (6, 11), (8, 10)]

/-- number in the second six-set of the word that is the partner of number `(i, a)` in the first -/
def pB (i a : ℕ) : ℕ := 12 + 4 * ((i + 2) % 3) + 2 * (1 - a)

/-- end joint: `c` says which of the two exchanged words goes to the new six-set -/
def endG (c : ℕ) : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun i =>
    [(4 * i + 1, pB i 0 + 1), (4 * i + 3, pB i 1 + 1),
     (24 + 4 * i, 4 * i + 2 * c), (24 + 4 * i + 2, pB i c),
     (24 + 4 * i + 1, 4 * i + 2 * (1 - c)), (24 + 4 * i + 3, pB i (1 - c))]

def startG : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun i =>
    [(4 * i, pB i 0), (4 * i + 2, pB i 1),
     (24 + 4 * i + 1, 4 * i + 1), (24 + 4 * i + 3, pB i 0 + 1),
     (24 + 4 * i, 4 * i + 3), (24 + 4 * i + 2, pB i 1 + 1)]

theorem gad0 : gadget T0 T0 T1 (endG 0) = true := by decide +kernel
theorem gad1 : gadget T1 T1 T2 (endG 1) = true := by decide +kernel
theorem gad2 : gadget T2 T2 T0 (endG 1) = true := by decide +kernel
theorem gadL : gadget TL TL TS startG = true := by decide +kernel

/-- a type that is closed by `nu` -/
def nuTest (t : List (ℕ × ℕ)) : Bool :=
  t.all fun e =>
    let l := t.erase e ++ [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)]
    small 12 l && (List.range 12).all fun p => (labs 12 l).getD p 0 == (labs 12 l).getD 0 0

theorem nuTest_sound {t} (h : nuTest t = true) : Good t nu := by
  intro e he p hp q hq
  simp only [nuTest, all_eq_true, Bool.and_eq_true, mem_range, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h e he
  refine (labs_sound h1 hp hq ((h2 p hp).trans (h2 q hq).symm)).mono fun a b h => ?_
  rcases mem_append.1 h with h | h
  · exact .inl h
  · right; simp at h; unfold nu; omega

theorem nu0 : Good T0 nu := nuTest_sound (by decide +kernel)
theorem nu1 : Good T1 nu := nuTest_sound (by decide +kernel)
theorem nu2 : Good T2 nu := nuTest_sound (by decide +kernel)
theorem nuL : Good TL nu := nuTest_sound (by decide +kernel)
theorem nuS : Good TS nu := nuTest_sound (by decide +kernel)

end Flips2
