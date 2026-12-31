import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Pairs of lines. `a, b, c` are involutions with `(a * b) ^ 4 = 1`, `z = (a * b) ^ 2`, and `z`
maps the powers of `b * c` to powers of `b * c`. A *block* is a left coset of `E = ⟨b, c, z⟩`; it
consists of two lines, and an octagon (left coset of `⟨a, b⟩`) meets exactly two blocks, each in one
edge of both lines.

This file has the counting-free core: for a rooted tree of octagons on the blocks in which every
block has exactly one *special* neighbour, all functions that are constant along the 2-factor are
constant. Blocks in `Z` are *exploded*: there the 2-factor uses all `a`- and `b`-edges. -/

namespace PairLine

universe u
variable {G : Type u} [Group G]

/-- The four-group `⟨b, z⟩`. -/
def V4 (b z t : G) : Prop := t = 1 ∨ t = b ∨ t = z ∨ t = z * b

structure Pre (a b c z : G) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  cc : c * c = 1
  zz : z * z = 1
  hz : z = a * b * a * b
  pow : ∀ i : ℤ, ∃ j : ℤ, z * (b * c) ^ i * z = (b * c) ^ j

structure Base (a b c z : G) (E : Subgroup G) : Prop extends Pre a b c z where
  bE : b ∈ E
  zE : z ∈ E
  rE : b * c ∈ E
  ind : ∀ i : ℤ, V4 b z ((b * c) ^ i) → (b * c) ^ i = 1
  form : ∀ x ∈ E, ∃ i : ℤ, ∃ t, V4 b z t ∧ x = (b * c) ^ i * t
  aE : a ∉ E

namespace Pre
variable {a b c z : G} (H : Pre a b c z)
include H

lemma ra (x : G) : x * a * a = x := by rw [mul_assoc, H.aa, mul_one]
lemma rb (x : G) : x * b * b = x := by rw [mul_assoc, H.bb, mul_one]
lemma rc (x : G) : x * c * c = x := by rw [mul_assoc, H.cc, mul_one]
lemma rz (x : G) : x * z * z = x := by rw [mul_assoc, H.zz, mul_one]
lemma aba (x : G) : x * a * b * a = x * z * b := by
  rw [H.hz]; simp only [← mul_assoc]; rw [H.rb]
lemma bz : z * b = b * z := by
  have h : (z * b) * (z * b) = 1 := by
    have : z * b = a * b * a := by have := H.aba 1; simpa using this.symm
    rw [this]; simp only [← mul_assoc]; rw [H.ra, H.rb, H.aa]
  have h2 : z * b = (z * b)⁻¹ := (inv_eq_of_mul_eq_one_left h).symm
  rw [h2, mul_inv_rev, inv_eq_of_mul_eq_one_left H.bb, inv_eq_of_mul_eq_one_left H.zz]
lemma zb (x : G) : x * z * b = x * b * z := by rw [mul_assoc, H.bz, mul_assoc]
lemma bab (x : G) : x * b * a * b = x * z * a := by
  have h := H.aba (x * z * a)
  rw [H.ra] at h
  -- x z b a = x z a z b
  have h1 : z * a = b * a * b := by
    have e : z * z = 1 := H.zz
    have : z * (b * a * b * a) = 1 := by
      rw [H.hz]; simp only [← mul_assoc]; rw [H.rb, H.ra, H.rb, H.aa]
    have h3 : z = b * a * b * a := by
      have := congrArg (z * ·) this
      simp only [← mul_assoc] at this
      rw [H.zz] at this; simpa [mul_assoc] using this.symm
    nth_rewrite 1 [h3]; rw [H.ra]
  rw [mul_assoc x z a, h1]; simp only [mul_assoc]
lemma za (x : G) : x * z * a = x * a * z := by
  have h := H.aba (x * a)
  rw [H.ra] at h
  have : x * a * z = x * b * a * b := by rw [h, H.rb]
  rw [this, H.bab]

lemma abab (x t : G) : x * a * b * a * b * t = x * (z * t) := by
  rw [H.hz]; simp only [mul_assoc]

lemma zbz : z * b * z = b := by rw [H.bz, H.rz]

lemma v4_mul {s t : G} (h : V4 b z s) (k : V4 b z t) : V4 b z (s * t) := by
  have h1 := H.bz
  have h2 := H.rb z
  have h4 := H.zz
  have h5 := H.bb
  have h6 := H.zbz
  rcases h with h | h | h | h <;> rcases k with k | k | k | k <;>
    simp only [V4, h, k, ← mul_assoc, one_mul, mul_one, h5, h4, h2, h6, ← h1, true_or, or_true]

lemma v4_inv {s : G} (h : V4 b z s) : V4 b z s⁻¹ := by
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have zi := inv_eq_of_mul_eq_one_left H.zz
  rcases h with h | h | h | h <;> simp [V4, h, bi, zi, H.bz]

/-- `a * b` normalizes the four-group. -/
lemma v4_ab {t : G} (h : V4 b z t) : ∃ s, V4 b z s ∧ ∀ x : G, x * t * a * b = x * a * b * s := by
  rcases h with h | h | h | h
  · exact ⟨1, Or.inl rfl, by simp [h]⟩
  · refine ⟨z * b, by simp [V4], fun x => ?_⟩
    rw [h, ← mul_assoc, H.zb, H.rb, H.bab, H.za]
  · exact ⟨z, by simp [V4], fun x => by rw [h, H.za, H.zb]⟩
  · refine ⟨b, by simp [V4], fun x => ?_⟩
    rw [h, H.rb, ← mul_assoc, H.bab, H.rz]

end Pre

namespace Base
variable {a b c z : G} {E : Subgroup G} (H : Base a b c z E)
include H

lemma v4_mem {t : G} (h : V4 b z t) : t ∈ E := by
  rcases h with rfl | rfl | rfl | rfl
  exacts [E.one_mem, H.bE, H.zE, E.mul_mem H.zE H.bE]

lemma mk_aba (x : G) : ((x * b * a : G) : G ⧸ E) = (x * a : G) := by
  rw [QuotientGroup.eq]
  have : (x * b * a)⁻¹ * (x * a) = (z * b)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq]
    have h := H.aba (x * a)
    rw [H.ra] at h
    rw [h, ← mul_assoc]
  rw [this]; exact E.inv_mem (E.mul_mem H.zE H.bE)

lemma mk_mul {t : G} (ht : t ∈ E) (x : G) : ((x * t : G) : G ⧸ E) = x := by
  rw [QuotientGroup.eq]; simpa using ht

lemma mk_ab (x : G) : ((x * a * b : G) : G ⧸ E) = (x * a : G) := H.mk_mul H.bE _

lemma mk_aba' (x : G) : ((x * a * b * a : G) : G ⧸ E) = x := by
  rw [H.aba, H.mk_mul H.bE, H.mk_mul H.zE]

/-- Members of the same block. -/
lemma form' {x y : G} (h : (x : G ⧸ E) = y) :
    ∃ i : ℤ, ∃ t, V4 b z t ∧ y = x * (b * c) ^ i * t := by
  obtain ⟨i, t, ht, e⟩ := H.form _ (QuotientGroup.eq.1 h)
  exact ⟨i, t, ht, by rw [mul_assoc, ← e]; group⟩

lemma ne_a (x : G) : ((x * a : G) : G ⧸ E) ≠ x := by
  rw [Ne, eq_comm, QuotientGroup.eq]; simpa using H.aE

end Base

section Line
variable {α : Type*} {b c : G} (f : G → α)

/-- Walking along a line whose strands are constant in between. -/
lemma walk (P : G → Prop) (hP : ∀ x, P x → P (x * b)) (hc : ∀ x, P x → f (x * c) = f x)
    (hP' : ∀ x, P x → P (x * c)) (g : G) (hg : P g) :
    ∀ n : ℕ, (∀ i : ℕ, 0 < i → i < n → f (g * (b * c) ^ i * b) = f (g * (b * c) ^ i)) → 0 < n →
      f (g * (b * c) ^ n) = f (g * b) ∧ P (g * (b * c) ^ n) := by
  have hall : ∀ n : ℕ, P (g * (b * c) ^ n) := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      have := hP' _ (hP _ ih)
      rwa [pow_succ, ← mul_assoc, ← mul_assoc]
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro h _
    refine ⟨?_, hall _⟩
    have e : f (g * (b * c) ^ (n + 1)) = f (g * (b * c) ^ n * b) := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc]; exact hc _ (hP _ (hall n))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using e
    · rw [e, h n hn (by omega)]
      exact (ih (fun i h1 h2 => h i h1 (by omega)) hn).1
end Line

end PairLine
