import ShortRel.Many
import ShortRel.Main

/-! The words of `lovasz/SIX_POINTS.md`, sections 1 to 3: the walk `(cabaca)²` passes six different points. -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected

universe u

variable {H : Type u} [Group H] {a b c : H}

/-- If `c(aba)c` commutes with `b`, then `bcbcb` commutes with `a`. -/
lemma comm_r (I : Invs a b c) (braid : a * b * a = b * a * b)
    (h : c * (a * b * a) * c * b = b * (c * (a * b * a) * c)) :
    b * c * b * c * b * a = a * (b * c * b * c * b) := by
  have aa : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, I.a2, one_mul]
  have bb : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, I.b2, one_mul]
  have cc : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
  rw [braid] at h
  have h1 := congrArg (fun x => b * c * x * (c * b)) h
  simp only [mul_assoc, bb, cc, I.b2, mul_one] at h1 ⊢
  exact h1.symm

/-- The letters `c, b, c, c, b, c` of the walk. -/
def six (b c : H) (k : ℕ) : H := if k = 1 ∨ k = 4 then b else c

/-- `aba` commutes with `c(ab)c`, and `(abac)⁴ = 1`: then `S = c(aba)c` commutes with `a` and `b`. -/
structure Rel (a b c : H) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  braid : a * b * a = b * a * b
  sa : c * (a * b * a) * c * a = a * (c * (a * b * a) * c)
  sb : c * (a * b * a) * c * b = b * (c * (a * b * a) * c)

namespace Rel
variable (R : Rel a b c)
include R

lemma aa (x : H) : a * (a * x) = x := by rw [← mul_assoc, R.a2, one_mul]
lemma bb (x : H) : b * (b * x) = x := by rw [← mul_assoc, R.b2, one_mul]
lemma cc (x : H) : c * (c * x) = x := by rw [← mul_assoc, R.c2, one_mul]
lemma ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left R.a2
lemma ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left R.b2
lemma ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left R.c2

lemma br (x : H) : a * (b * (a * x)) = b * (a * (b * x)) := by
  simpa only [mul_assoc] using congrArg (· * x) R.braid

/-- `(ac)² = 1` forces `a = b`. -/
lemma eq_of_two (h : a * c * a * c = 1) : a = b := by
  have h1 : c * a = a * c := by
    have := congrArg (fun x => c * a * x) h
    simpa [mul_assoc, R.aa, R.cc] using this.symm
  have h1' : ∀ x, c * (a * x) = a * (c * x) := fun x => by rw [← mul_assoc, h1, mul_assoc]
  -- `S = a (cbc) a`
  have hS : c * (a * b * a) * c = a * (c * b * c) * a := by
    simp only [mul_assoc, h1', h1]
  have h2 : a * (c * b * c) = c * b * c * a := by
    have := R.sa
    rw [hS] at this
    simpa only [mul_assoc, R.a2, mul_one, R.aa] using this
  have hS' : c * (a * b * a) * c = c * b * c := by
    rw [hS, h2, mul_assoc, R.a2, mul_one]
  have h3 : a * b * a = b := by
    have := congrArg (fun x => c * x * c) hS'
    simpa only [mul_assoc, R.cc, R.c2, mul_one] using this
  have h4 : b * a * b = b := by rw [← R.braid, h3]
  have h5 : a * b = 1 := by
    have := congrArg (fun x => b * x) h4
    simpa only [mul_assoc, R.bb, R.b2] using this
  rw [← R.ib]; exact eq_inv_of_mul_eq_one_left h5

/-- `(ac)³ = 1` forces `a = b`. -/
lemma eq_of_three (h : a * c * a * c * a * c = 1) : a = b := by
  have hy : a * c * a = c * a * c := by
    have := congrArg (fun x => x * (c * a * c)) h
    simpa only [mul_assoc, R.aa, R.cc, R.c2, R.a2, mul_one, one_mul] using this
  have h1 : (a * b * a) * (c * a * c) = (c * a * c) * (a * b * a) := by
    have := congrArg (fun x => c * x * c) R.sa
    simpa only [mul_assoc, R.cc, R.c2, mul_one] using this
  rw [← hy] at h1
  have h2 : b * c = c * b := by
    have := congrArg (fun x => a * x * a) h1
    simp only [mul_assoc, R.aa, R.a2, mul_one] at this
    -- `b a a c = c a a b`
    simpa only [mul_assoc, R.aa, R.a2, mul_one] using this
  have hx : c * b * c = b := by rw [← h2, mul_assoc, R.c2, mul_one]
  have h3 : (a * b * a) * b = b * (a * b * a) := by
    have h := congrArg (fun x => c * x * c) R.sb
    have e1 : c * (c * (a * b * a) * c * b) * c = (a * b * a) * (c * b * c) := by
      simp only [mul_assoc, R.cc]
    have e2 : c * (b * (c * (a * b * a) * c)) * c = (c * b * c) * (a * b * a) := by
      simp only [mul_assoc, R.c2, mul_one]
    simp only [e1, e2, hx] at h
    exact h
  have h4 : b * a = a * b := by
    rw [R.braid] at h3
    simpa only [mul_assoc, R.bb, R.b2, mul_one] using h3
  have h5 : b = b * a * b := by
    rw [← R.braid, ← h4, mul_assoc, R.a2, mul_one]
  have h6 : a * b = 1 := by
    have := congrArg (fun x => b * x) h5
    simpa only [mul_assoc, R.bb, R.b2] using this.symm
  rw [← R.ib]; exact eq_inv_of_mul_eq_one_left h6

section Points
variable {D : Subgroup H} (hb : b ∈ D) (hc : c ∈ D) (ha : a ∉ D)
include hb hc ha

omit hc in
lemma not_sa : c * (a * b * a) * c * a ∉ D := by
  intro h
  apply ha
  set S := c * (a * b * a) * c with hS
  have hSS : ∀ x, S * (S * x) = x := fun x => by
    simp only [hS, mul_assoc, R.cc, R.aa, R.bb]
  have hsa : ∀ x, S * (a * x) = a * (S * x) := fun x => by
    rw [← mul_assoc, ← mul_assoc, hS, R.sa]
  have hsb : ∀ x, S * (b * x) = b * (S * x) := fun x => by
    rw [← mul_assoc, ← mul_assoc, hS, R.sb]
  clear_value S
  have e : S * a * (b * (S * a) * b) = b * a := by
    simp only [mul_assoc, hsa, hsb, hSS]
    rw [R.br, R.b2, mul_one]
  have h1 := D.mul_mem h (D.mul_mem (D.mul_mem hb h) hb)
  rw [e] at h1
  exact (D.mul_mem_cancel_left hb).1 h1

/-- The six points are different, unless `aca ∈ D` or `acaca ∈ D`. -/
lemma distinct (h2 : a * c * a ∉ D) (h3 : a * c * a * c * a ∉ D) : ∀ k < 6, ∀ l < 6,
    (start a (six b c) k)⁻¹ * start a (six b c) l ∈ D → k = l := by
  have h1 := R.not_sa hb ha
  have sa' : ∀ x, c * (a * (b * (a * (c * (a * x))))) = a * (c * (a * (b * (a * (c * x))))) :=
    fun x => by simpa only [mul_assoc] using congrArg (· * x) R.sa
  have sa'' : c * (a * (b * (a * (c * a)))) = a * (c * (a * (b * (a * c)))) := by
    simpa only [mul_assoc] using R.sa
  have use : ∀ x y l r : H, l ∈ D → r ∈ D → y ∉ D → l * x * r = y → x ∉ D := by
    intro x y l r hl hr hy e hx
    exact hy (e ▸ D.mul_mem (D.mul_mem hl hx) hr)
  have o := D.one_mem
  have bcm := D.mul_mem hb hc
  have key : ∀ k < 6, ∀ l < 6, k < l →
      (start a (six b c) k)⁻¹ * start a (six b c) l ∉ D := by
    intro k hk l hl hkl
    have hP : ∀ k, start a (six b c) (k + 1) = start a (six b c) k * six b c k * a := fun _ => rfl
    have p0 : start a (six b c) 0 = 1 := rfl
    have p1 : start a (six b c) 1 = c * a := by simp [hP, p0, six]
    have p2 : start a (six b c) 2 = c * a * b * a := by rw [hP, p1]; simp [six]
    have p3 : start a (six b c) 3 = c * a * b * a * c * a := by rw [hP, p2]; simp [six]
    have p4 : start a (six b c) 4 = c * a * b * a * c * a * c * a := by rw [hP, p3]; simp [six]
    have p5 : start a (six b c) 5 = c * a * b * a * c * a * c * a * b * a := by
      rw [hP, p4]; simp [six]
    interval_cases k <;> interval_cases l <;> first | omega | skip
    · rw [p0, p1]; refine use _ a c 1 hc o ha ?_
      simp only [mul_assoc, inv_one, one_mul, mul_one, R.cc]
    · rw [p0, p2]; refine use _ a (b * c) b bcm hb ha ?_
      simp only [mul_assoc, inv_one, one_mul, mul_one, R.cc, R.br, R.bb, R.b2]
    · rw [p0, p3]; refine use _ _ 1 1 o o h1 ?_
      simp only [mul_assoc, inv_one, one_mul, mul_one]
    · rw [p0, p4]; refine use _ _ 1 b o hb h2 ?_
      simp only [mul_assoc, inv_one, one_mul, sa', R.cc, R.aa, R.b2, mul_one]
    · rw [p0, p5]; refine use _ a 1 c o hc ha ?_
      simp only [mul_assoc, inv_one, one_mul, sa', R.cc, R.aa, R.bb, R.c2, mul_one]
    · rw [p1, p2]; refine use _ a b 1 hb o ha ?_
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ic, R.aa, R.bb, R.cc, mul_one]
    · rw [p1, p3]; refine use _ _ b 1 hb o h2 ?_
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ic, R.aa, R.bb, R.cc, mul_one]
    · rw [p1, p4]; refine use _ _ b 1 hb o h3 ?_
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ic, R.aa, R.bb, R.cc, mul_one]
    · rw [p1, p5]; refine use _ _ 1 c o hc h2 ?_
      have e : c * a * b * a * c * a * c * a * b * a = a * c := by
        simp only [mul_assoc, sa', R.cc, R.aa, R.bb, R.a2, mul_one]
      rw [e]; simp only [mul_assoc, mul_inv_rev, R.ia, R.ic, R.c2, mul_one, one_mul]
    · rw [p2, p3]; refine use _ a c 1 hc o ha ?_
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.aa, R.bb, R.cc, mul_one]
    · rw [p2, p4]; refine use _ _ c 1 hc o h2 ?_
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.aa, R.bb, R.cc, mul_one]
    · rw [p2, p5]; refine use _ _ c c hc hc h1 ?_
      rw [R.sa]
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.aa, R.bb, R.cc]
    · rw [p3, p4]; refine use _ a c 1 hc o ha ?_
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.aa, R.bb, R.cc, mul_one]
    · rw [p3, p5]; refine use _ a (b * c) b bcm hb ha ?_
      have e : ∀ y : H, c * a * b * a * c * a * c * a * b * a = c * a * b * a * c * a * (c * (a * b * a)) :=
        fun _ => by simp only [mul_assoc]
      rw [e 1, inv_mul_cancel_left, R.braid]
      simp only [mul_assoc, R.cc, R.bb, R.b2, mul_one]
    · rw [p4, p5]; refine use _ a b 1 hb o ha ?_
      simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.aa, R.bb, R.cc, mul_one]
  intro k hk l hl h
  rcases lt_trichotomy k l with h' | h' | h'
  · exact absurd h (key k hk l hl h')
  · exact h'
  · refine absurd ?_ (key l hl k hk h')
    have := D.inv_mem h
    rwa [mul_inv_rev, inv_inv] at this

end Points
end Rel
end ShortRel
