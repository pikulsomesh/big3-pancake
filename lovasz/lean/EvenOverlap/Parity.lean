import EvenOverlap.Central
import Reflection.Odd

/-! If `|bc|` and the number of points are even, exploding the point `D` gives an odd number of cycles.
There is no condition on `D ∩ aDa`. -/

namespace EvenOverlap

universe u

open Finset HardCase TheoremD Explode Reflection SimpleGraph
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- the hexagon of `x` meets the point `D` -/
def Meets (a b : G) (D : Subgroup G) (x : G) : Prop := ((1 : G) : G ⧸ D) ∈ tri a b D x

/-- one of the two matchings of the exploded 2-factor -/
noncomputable def m1 (b c : G) (D : Subgroup G) (x : G) : G := if x ∈ D then x * b else x * c

/-- the other matching -/
noncomputable def m2 (a b : G) (D : Subgroup G) (x : G) : G := if Meets a b D x then x * a else x * b

section
variable (H : Pts a b c D) (I : Invs a b c)
include H

lemma meets_b {x : G} : Meets a b D (x * b) ↔ Meets a b D x := by
  unfold Meets
  rw [one_mem_tri H, one_mem_tri H, mul_assoc x b b, H.b2, mul_one, D.mul_mem_cancel_right H.b_mem]
  tauto

lemma meets_a {x : G} : Meets a b D (x * a) ↔ Meets a b D x := by
  unfold Meets
  have e : x * a * b * a = x * b * a * b := by
    rw [show x * a * b * a = x * (a * b * a) by simp only [mul_assoc], H.braid]
    simp only [mul_assoc]
  rw [one_mem_tri H, one_mem_tri H, mul_assoc x a a, H.a2, mul_one, e,
    D.mul_mem_cancel_right H.b_mem]
  tauto

lemma meets_D {x : G} (hx : x ∈ D) : Meets a b D x := (one_mem_tri H).2 (Or.inl hx)

variable (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)

include xb xc in
lemma mat_m1 : Mat χ (m1 b c D) := by
  constructor
  · intro x
    by_cases h : x ∈ D
    · simp only [m1, h, D.mul_mem h H.b_mem, ite_true]; rw [mul_assoc, H.b2, mul_one]
    · have h' : x * c ∉ D := fun h' => h ((D.mul_mem_cancel_right H.c_mem).1 h')
      simp only [m1, h, h', ite_false]; rw [mul_assoc, H.c2, mul_one]
  · intro x; unfold m1; split_ifs <;> simp [xb, xc]

include xa xb in
lemma mat_m2 : Mat χ (m2 a b D) := by
  constructor
  · intro x
    by_cases h : Meets a b D x
    · simp only [m2, h, (meets_a H).2 h, ite_true]; rw [mul_assoc, H.a2, mul_one]
    · have h' : ¬ Meets a b D (x * b) := fun h' => h ((meets_b H).1 h')
      simp only [m2, h, h', ite_false]; rw [mul_assoc, H.b2, mul_one]
  · intro x; unfold m2; split_ifs <;> simp [xa, xb]

variable [Fintype G]

/-- The turn of the point `D` is one cycle of even length. -/
lemma sign_turn (I : Invs a b c) (hm : Even (orderOf (c * b))) :
    Equiv.Perm.sign (th (mat_m1 (D := D) H xb xc) (mat_mul (χ := χ) H.c2 xc)) = -1 := by
  set f := th (mat_m1 (D := D) H xb xc) (mat_mul (χ := χ) H.c2 xc)
  have f1 : ∀ x, x.1 ∈ D → (f x).1 = x.1 * (c * b) := fun x hx => by
    simp only [f, th_apply, m1, D.mul_mem hx H.c_mem, ite_true, mul_assoc]
  have f2 : ∀ x, x.1 ∉ D → f x = x := fun x hx => Subtype.ext (by
    have : x.1 * c ∉ D := fun h' => hx ((D.mul_mem_cancel_right H.c_mem).1 h')
    simp only [f, th_apply, m1, this, ite_false, mul_assoc, H.c2, mul_one])
  let o : {x : G // χ x = 1} := ⟨1, map_one χ⟩
  have fp : ∀ k : ℕ, ((f ^ k) o).1 = (c * b) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, f1 _ (by
        rw [ih]; exact D.pow_mem (D.mul_mem H.c_mem H.b_mem) k), ih, pow_succ]
  have hne : f o ≠ o := fun h => by
    have h1 := fp 1
    rw [pow_one, pow_one, h] at h1
    have h2 : c * b = 1 := h1.symm
    exact I.bc.symm ((eq_inv_of_mul_eq_one_left h2).trans (ib H))
  have hc : f.IsCycle := by
    refine ⟨o, hne, fun y hy => ?_⟩
    have hyD : y.1 ∈ D := by by_contra h; exact hy (f2 y h)
    obtain ⟨j, h | h⟩ := D_form H hyD
    swap
    · have h1 := y.2
      rw [h] at h1; simp [xb, xc] at h1
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 ⟨j, rfl⟩ :
      (c * b) ^ j ∈ Submonoid.powers (c * b))
    exact ⟨k, Subtype.ext (by rw [zpow_natCast, fp, h]; exact hk)⟩
  have h2 : Even f.support.card := by
    rw [← hc.orderOf]
    refine (even_iff_two_dvd.1 hm).trans (orderOf_dvd_of_pow_eq_one ?_) |> even_iff_two_dvd.2
    rw [← fp, pow_orderOf_eq_one]; rfl
  rw [hc.sign, h2.neg_one_pow]

/-- **The number of cycles is odd.** -/
theorem odd_cycles_explode (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hm : Even (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) :
    Odd (Nat.card (fac a b c (ex a b c D)).ConnectedComponent) := by
  have M1 := mat_m1 (D := D) H xb xc
  have M2 := mat_m2 (D := D) H xa xb
  have Mb := mat_mul (χ := χ) H.b2 xb
  have Mc := mat_mul (χ := χ) H.c2 xc
  have adjf : ∀ {col : G → G}, Valid a b c col → ∀ {s t : G → G} , (∀ x, (s x = a ∨ s x = b ∨ s x = c) ∧
      (t x = a ∨ t x = b ∨ t x = c) ∧ s x ≠ col x ∧ t x ≠ col x ∧ s x ≠ t x) →
      ∀ x y, (fac a b c col).Adj x y ↔ y = x * s x ∨ y = x * t x := by
    intro col hcol s t hst x y
    obtain ⟨h1, h2, h3, h4, h5⟩ := hst x
    constructor
    · intro h
      obtain ⟨u, hu, rfl, h6, -⟩ := Invs.adj_iff h
      have h7 := (hcol x).1
      by_contra hcon
      push Not at hcon
      have n1 : u ≠ s x := fun h => hcon.1 (by rw [h])
      have n2 : u ≠ t x := fun h => hcon.2 (by rw [h])
      rcases hu with hu | hu | hu <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        rcases h7 with h7 | h7 | h7 <;> simp_all
    · rintro (rfl | rfl)
      exacts [I.adj hcol h1 x h3, I.adj hcol h2 x h4]
  have S1 := sign_th M1 M2 (fun x h => ?_) (fac a b c (ex a b c D)) (fun x y => ?_)
  rotate_left
  · by_cases h1 : x ∈ D
    · simp only [m1, m2, h1, meets_D H h1, ite_true] at h
      exact I.ab (mul_left_cancel h).symm
    · simp only [m1, m2, h1, ite_false] at h
      split_ifs at h
      exacts [I.ac (mul_left_cancel h).symm, I.bc (mul_left_cancel h).symm]
  · rw [adjf (ex_valid H) (s := fun x => if x ∈ D then b else c)
      (t := fun x => if Meets a b D x then a else b) (fun x => ?_) x y]
    · unfold m1 m2; split_ifs <;> rfl
    · by_cases h1 : x ∈ D
      · simp only [ex, h1, meets_D H h1, ite_true]
        exact ⟨by simp, by simp, I.bc, I.ac, I.ab.symm⟩
      by_cases h2 : Meets a b D x
      · have h3 : ((1 : G) : G ⧸ D) ∈ tri a b D x := h2
        simp only [ex, h1, h2, h3, ite_true, ite_false]
        exact ⟨by simp, by simp, I.bc.symm, I.ab, I.ac.symm⟩
      · have h3 : ¬ ((1 : G) : G ⧸ D) ∈ tri a b D x := h2
        simp only [ex, h1, h2, h3, ite_false]
        exact ⟨by simp, by simp, I.ac.symm, I.ab.symm, I.bc.symm⟩
  have ha : Valid a b c fun _ : G => a := fun x => ⟨Or.inl rfl, rfl⟩
  have S2 := sign_th Mc Mb (fun x h => I.bc (mul_left_cancel h).symm) (fac a b c fun _ => a)
    (adjf ha (s := fun _ => c) (t := fun _ => b) fun x =>
      ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), I.ac.symm, I.ab.symm, I.bc.symm⟩)
  have hcard : Nat.card (fac a b c fun _ => a).ConnectedComponent = Nat.card (G ⧸ D) := by
    have hc : ∀ x, OddOverlap.Circle a D (fun _ => a) x := fun _ _ _ => rfl
    refine Nat.card_congr (Equiv.ofBijective (fun K => K.lift (fun x : G => (x : G ⧸ D))
      fun x y w _ => (hc x).stay I H.b_mem H.c_mem ha w.reachable) ⟨?_, ?_⟩)
    · intro K K'
      induction K using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
      induction K' using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
      intro h
      exact SimpleGraph.ConnectedComponent.sound ((hc x).reach I ha H.D_eq h)
    · intro p
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨(fac a b c fun _ => a).connectedComponentMk x, rfl⟩
  have T1 := sign_turn (D := D) H xb xc I hm
  have T2 : Equiv.Perm.sign (th Mb M2) = 1 := sign_cube _ _ fun x _ => by
    by_cases h : Meets a b D x
    · have e : ∀ y, Meets a b D y → m2 a b D y * b = y * (a * b) := fun y hy => by
        simp only [m2, hy, ite_true, mul_assoc]
      have k : ∀ y, Meets a b D y → Meets a b D (y * (a * b)) := fun y hy => by
        rw [← mul_assoc, meets_b H, meets_a H]; exact hy
      show m2 a b D (m2 a b D (m2 a b D x * b) * b) * b = x
      rw [e x h, e _ (k _ h), e _ (k _ (k _ h))]
      have : a * b * (a * b) * (a * b) = 1 := by
        rw [show a * b * (a * b) * (a * b) = (a * b * a) * (b * a * b) by simp only [mul_assoc],
          H.braid, show b * a * b * (b * a * b) = b * (a * (b * b) * a) * b by
            simp only [mul_assoc], H.b2, mul_one, H.a2, mul_one, H.b2]
      rw [show x * (a * b) * (a * b) * (a * b) = x * (a * b * (a * b) * (a * b)) by
        simp only [mul_assoc], this, mul_one]
    · have e : m2 a b D x * b = x := by simp only [m2, h, ite_false, mul_assoc, H.b2, mul_one]
      show m2 a b D (m2 a b D (m2 a b D x * b) * b) * b = x
      rw [e, e, e]
  have h1 := sign_mul3 M1 Mc M2
  rw [sign_mul3 Mc Mb M2, T1, T2, S1, S2, hcard, mul_one, pow_add, pow_add, hv.neg_one_pow,
    mul_one] at h1
  by_contra hk
  rw [Nat.not_odd_iff_even] at hk
  rw [hk.neg_one_pow, mul_one] at h1
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ Fintype.card {x : G // χ x = 1}) with h | h <;>
    rw [h] at h1 <;> exact absurd h1 (by decide)

end

end EvenOverlap

#print axioms EvenOverlap.odd_cycles_explode
