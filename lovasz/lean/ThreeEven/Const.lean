import ThreeEven.Lab
import Straight.Three

/-! A function that is constant on the links and on the pairs of the pattern at `D` is constant on the circles of
`Lab.lean`. -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open Finset HardCase Explode EvenOverlap
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include H

/-- The pattern: all links of the point `D` are left out. -/
lemma pat : (hexes3 I' h').Good (fun x => x ∈ D) fun _ => True where
  Pτ x hx := D.mul_mem hx H.c_mem
  Po x hx := by
    rw [hexes3_o]
    have e : a * (a * b * a) * a = b := by simp only [mul_assoc, H.a2, ← mul_assoc a a, one_mul, mul_one]
    rw [e]; exact D.mul_mem hx H.b_mem
  Pα x hx := xa_notMem H hx D.one_mem ∘ fun h => by rwa [mul_one]
  Pβ x hx := fun h => by
    have h1 : x * (a * b * a) ∈ D := h
    rw [H.braid, ← mul_assoc, ← mul_assoc] at h1
    exact xa_notMem H (D.mul_mem hx H.b_mem) D.one_mem (by rw [mul_one]; exact (D.mul_mem_cancel_right H.b_mem).1 h1)
  crα _ _ := trivial
  crβ _ _ := trivial

/-- The hexagons away from `D`. -/
lemma free_iff {x : G} : (hexes3 I' h').Free (fun x => x ∈ D) x ↔ ((1 : G) : G ⧸ D) ∉ tri a b D x := by
  rw [one_mem_tri H]
  have e : (x * (a * b * a) ∈ D) ↔ x * b * a ∈ D := by
    rw [H.braid, ← mul_assoc, ← mul_assoc]; exact D.mul_mem_cancel_right H.b_mem
  change ¬ (x ∈ D) ∧ ¬ (x * a ∈ D) ∧ ¬ (x * (a * b * a) ∈ D) ↔ _
  rw [e]; tauto

/-- The pairs of the pattern. -/
lemma base_cases (x : G) : (((1 : G) : G ⧸ D) ∉ tri a b D x ∧
      (hexes3 I' h').base (fun x => x ∈ D) (fun _ => True) x = x * b) ∨
    (x ∈ D ∧ (hexes3 I' h').base (fun x => x ∈ D) (fun _ => True) x = x * b) ∨
    ∃ w ∈ D, x = w * a ∧ (hexes3 I' h').base (fun x => x ∈ D) (fun _ => True) x = w * b * a * b ∨
      x = w * b * a * b ∧ (hexes3 I' h').base (fun x => x ∈ D) (fun _ => True) x = w * a := by
  have W := pat H I' h'
  have eo : ∀ x, (hexes3 I' h').o x = x * b := fun x => by
    rw [hexes3_o]
    congr 1; simp only [mul_assoc, H.a2, ← mul_assoc a a, one_mul, mul_one]
  have eβ : ∀ w : G, w * (a * b * a) = w * b * a * b := fun w => by rw [H.braid]; simp only [mul_assoc]
  by_cases h1 : x ∈ D
  · exact Or.inr (Or.inl ⟨h1, by rw [Straight.Hexes.base_P (P := fun x => x ∈ D) h1, eo]⟩)
  by_cases h2 : x * a ∈ D
  · refine Or.inr (Or.inr ⟨x * a, h2, Or.inl ⟨by rw [mul_assoc, H.a2, mul_one], ?_⟩⟩)
    rw [W.base_α (x := x) h2 trivial, ← eβ]; rfl
  by_cases h3 : x * (a * b * a) ∈ D
  · have e : a * b * a * (a * b * a) = 1 := I'.b2
    refine Or.inr (Or.inr ⟨x * (a * b * a), h3, Or.inr ⟨?_, ?_⟩⟩)
    · rw [← eβ, mul_assoc, e, mul_one]
    · rw [W.base_β (x := x) h3 trivial]; rfl
  · refine Or.inl ⟨(free_iff H I' h').1 ⟨h1, h2, h3⟩, ?_⟩
    rw [Straight.Hexes.base_free (P := fun x => x ∈ D) h1 h2 h3, eo]

variable {n : ℤ} (R : Ref a b c D n) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
include R

/-- The pairs of the pattern stay on their circles. -/
lemma lab_base (xb : χ b = -1) (xc : χ c = -1) (x : G) :
    lab a b c D n ((hexes3 I' h').base (fun x => x ∈ D) (fun _ => True) x) = lab a b c D n x := by
  rcases base_cases H I' h' x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨w, hw, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rw [h2, lab_b H R h1]
  · have key : ∀ x ∈ D, lab a b c D n x = ((1 : G) : G ⧸ D) := by
      intro x hx
      have h3 : (x : G ⧸ D) = ((1 : G) : G ⧸ D) := mk_one H hx
      rw [lab_out (by rintro ⟨q, hq⟩; exact (hq.ne H).2 h3), h3]
    rw [h2, key _ h1, key _ (D.mul_mem h1 H.b_mem)]
  · obtain ⟨k1, -, -, k4⟩ := lab_at H R xb xc hw
    rw [h2, h1, k1, k4]
  · obtain ⟨k1, -, -, k4⟩ := lab_at H R xb xc hw
    rw [h2, h1, k1, k4]

section const
variable {M : Type*} {f : G → M} (hτ : ∀ x, f (x * c) = f x)
  (hb : ∀ x, f ((hexes3 I' h').base (fun x => x ∈ D) (fun _ => True) x) = f x)
include hτ hb

omit R hτ in
lemma cb {x : G} (hx : ((1 : G) : G ⧸ D) ∉ tri a b D x) : f (x * b) = f x := by
  have h1 := hb x
  rcases base_cases H I' h' x with ⟨-, h2⟩ | ⟨h3, h2⟩ | ⟨w, hw, ⟨h3, h2⟩ | ⟨h3, h2⟩⟩
  · rwa [h2] at h1
  · rwa [h2] at h1
  · exact absurd ((one_mem_tri H).2 (Or.inr (Or.inl (by rw [h3, mul_assoc, H.a2, mul_one]; exact hw)))) hx
  · refine absurd ((one_mem_tri H).2 (Or.inr (Or.inr ?_))) hx
    rw [h3, H.bb, mul_assoc, H.a2, mul_one]; exact D.mul_mem hw H.b_mem

omit R hτ in
lemma cw {w : G} (hw : w ∈ D) : f (w * a) = f (w * b * a * b) := by
  have h1 := hb (w * a)
  have hn : w * a ∉ D := by have := xa_notMem H hw D.one_mem; rwa [mul_one] at this
  rcases base_cases H I' h' (w * a) with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨v, hv, ⟨h3, h2⟩ | ⟨h3, h2⟩⟩
  · exact absurd ((one_mem_tri H).2 (Or.inr (Or.inl (by rw [mul_assoc, H.a2, mul_one]; exact hw)))) h3
  · exact absurd h3 hn
  · obtain rfl := mul_right_cancel h3
    rw [h2] at h1; exact h1.symm
  · exfalso
    have h4 : ((w * a : G) : G ⧸ D) = (w * b * a : G) := by
      -- both points of the pair agree, a contradiction
      have h5 : w * a * (a * b * a) = v := by
        rw [h3, show v * b * a * b = v * (a * b * a) by rw [H.braid]; simp only [mul_assoc], mul_assoc,
          show a * b * a * (a * b * a) = 1 from I'.b2, mul_one]
      have h6 : w * (b * a) = v := by
        rw [← h5]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
      have h7 : w * b * a ∈ D := by rw [mul_assoc, h6]; exact hv
      exact absurd h7 (by have := xa_notMem H (D.mul_mem hw H.b_mem) D.one_mem; rwa [mul_one] at this)
    exact H.ne3 w h4

/-- Along a half of a neighbour. -/
lemma c_seg {x g : G} {j : ℤ} (hx : x ∈ D) (h : Seg a b c x g j) :
    f g = f (x * a * (c * b) ^ (n * (j / n))) := by
  have hn := R.pos
  have h1 : f g = f (x * a * (c * b) ^ j) := by
    rcases h with rfl | rfl
    exacts [rfl, hτ _]
  have step : ∀ j : ℤ, ¬ n ∣ j → f (x * a * (c * b) ^ j) = f (x * a * (c * b) ^ (j - 1)) := by
    intro j hj
    rw [← cb H I' h' hb (by rw [tog H R hx]; exact hj), mul_assoc (x * a), sc H, ← mul_assoc, hτ]
  have key : ∀ (q : ℤ) (k : ℕ), (k : ℤ) < n → f (x * a * (c * b) ^ (n * q + k)) = f (x * a * (c * b) ^ (n * q)) := by
    intro q k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk
      rw [step _ (fun h => ?_), ← ih (by omega)]
      · congr 3; push_cast; ring
      · rw [dvd_add_right (dvd_mul_right n q)] at h
        have := Int.le_of_dvd (by omega) h
        push_cast at this; omega
  have h2 := Int.emod_add_mul_ediv j n
  have h3 := Int.emod_nonneg j hn.ne'
  have h4 := Int.emod_lt_of_pos j hn
  have h5 := key (j / n) (j % n).toNat (by omega)
  rw [show n * (j / n) + ((j % n).toNat : ℤ) = j by omega] at h5
  rw [h1, h5]

/-- On the first half of a neighbour. -/
lemma c_even (hz : (c * b) ^ (2 * n) = 1) {x g : G} {j : ℤ} (hx : x ∈ D) (h : Seg a b c x g j)
    (hj : ¬ Odd (j / n)) : f g = f (x * a) := by
  obtain ⟨i, hi⟩ := Int.not_odd_iff_even.1 hj
  rw [c_seg H I' h' R hτ hb hx h, hi, show n * (i + i) = 2 * n * i by ring, zpow_mul, hz, one_zpow, mul_one]

/-- On the second half of a neighbour. -/
lemma c_odd (hz : (c * b) ^ (2 * n) = 1) {x g : G} {j : ℤ} (hx : x ∈ D) (h : Seg a b c x g j)
    (hj : Odd (j / n)) : f g = f (x * b * a) := by
  have hn := R.pos
  have hneg : (c * b) ^ (-n) = (c * b) ^ n := by
    rw [two_mul, zpow_add] at hz
    rw [zpow_neg]; exact inv_eq_of_mul_eq_one_left hz
  have hc : ∀ i : ℤ, a * ((c * b) ^ n * b) = (c * b) ^ n * b * a := fun _ => by
    have h1 : a * ((c * b) ^ n * b) * a = (c * b) ^ n * b := by rw [R.cen, bs H, hneg]
    calc a * ((c * b) ^ n * b) = a * ((c * b) ^ n * b) * a * a := by rw [mul_assoc _ a a, H.a2, mul_one]
      _ = _ := by rw [h1]
  have hr : (c * b) ^ n * b ∈ D := D.mul_mem (s_mem H n) H.b_mem
  -- the start of the second half
  have h1 : f (x * a * (c * b) ^ n) = f (x * b * a) := by
    have e1 : x * a * (c * b) ^ n = x * ((c * b) ^ n * b) * a * b := by
      calc _ = x * (a * ((c * b) ^ n * b)) * b := by simp only [mul_assoc, H.b2, mul_one]
        _ = _ := by rw [hc 0]; simp only [mul_assoc]
    have e2 : x * ((c * b) ^ n * b) * b * a = x * b * a * (c * b) ^ (n - 1) * c := by
      rw [mul_assoc _ _ c, ← sc H, mul_assoc (x * b) a, hc 0]
      have : b * ((c * b) ^ n * b) = (c * b) ^ n := by rw [← mul_assoc, bs H, hneg, mul_assoc, H.b2, mul_one]
      calc _ = x * ((c * b) ^ n * b * b) * a := by simp only [mul_assoc]
        _ = x * (b * ((c * b) ^ n * b)) * a := by rw [this, mul_assoc _ b b, H.b2, mul_one]
        _ = _ := by simp only [mul_assoc]
    have h2 := cw H I' h' hb (D.mul_mem (D.mul_mem hx hr) H.b_mem)
    rw [H.bb, e2] at h2
    rw [e1, ← h2]
    refine c_even H I' h' R hτ hb hz (D.mul_mem hx H.b_mem) (Or.inr rfl) ?_
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; decide
  rw [← h1]
  obtain ⟨i, hi⟩ := hj
  rw [c_seg H I' h' R hτ hb hx h, hi, show n * (2 * i + 1) = 2 * n * i + n by ring, zpow_add, zpow_mul, hz,
    one_zpow, one_mul]

/-- **A function that is constant on links and pairs is constant on the circles.** -/
theorem const_lab (xb : χ b = -1) (xc : χ c = -1) (hz : (c * b) ^ (2 * n) = 1) {g g' : G}
    (h : lab a b c D n g = lab a b c D n g') (hg : g ∉ D) : f g = f g' := by
  have hK := R.bnorm H
  have hne : ∀ {g : G}, g ∉ D → (g : G ⧸ D) ≠ ((1 : G) : G ⧸ D) := fun hg h => hg (mk_iff.1 h.symm)
  -- over a neighbour the circle is named by `xaD` and the value is that of `xa`
  have nb : ∀ g : G, (∃ q, Pr a b D (g : G ⧸ D) q) → ∃ x ∈ D, lab a b c D n g = (x * a : G) ∧ f g = f (x * a) := by
    rintro g ⟨q, x, hx, hgx, -⟩
    obtain ⟨j, hj⟩ := exists_seg H hgx
    by_cases ho : Odd (j / n)
    · exact ⟨x * b, D.mul_mem hx H.b_mem, lab_odd H R xb xc hx hj ho, c_odd H I' h' R hτ hb hz hx hj ho⟩
    · exact ⟨x, hx, lab_even H R xb xc hx hj ho, c_even H I' h' R hτ hb hz hx hj ho⟩
  by_cases h1 : ∃ q, Pr a b D (g : G ⧸ D) q
  · obtain ⟨x, hx, h2, h3⟩ := nb g h1
    by_cases h4 : ∃ q, Pr a b D (g' : G ⧸ D) q
    · obtain ⟨y, hy, h5, h6⟩ := nb g' h4
      have h7 : ((y * a : G) : G ⧸ D) = (x * a : G) := by rw [← h5, ← h, h2]
      obtain ⟨j, hj⟩ := exists_seg H h7
      rw [h3, h6]
      refine (c_even H I' h' R hτ hb hz hx hj ?_).symm
      rw [← seg_move H R xb xc hy hx (seg0 H y) hj, Int.zero_ediv]; decide
    · exact absurd ⟨_, x, hx, by rw [← lab_out h4, ← h, h2], rfl⟩ h4
  · by_cases h4 : ∃ q, Pr a b D (g' : G ⧸ D) q
    · obtain ⟨y, hy, h5, -⟩ := nb g' h4
      exact absurd ⟨_, y, hy, by rw [← lab_out h1, h, h5], rfl⟩ h1
    · rw [lab_out h1, lab_out h4] at h
      -- a point that is not a neighbour of `D`
      have hout : ∀ y : G, (y : G ⧸ D) = g → ((1 : G) : G ⧸ D) ∉ tri a b D y := by
        intro y hy h2
        have hgy : ((y : G) : G ⧸ D) ∈ tri a b D y := by simp [tri]
        obtain ⟨e, he, he', -⟩ := flag2 H h2 hgy (fun h => hg (mk_iff.1 (h.trans hy)))
        exact h1 ⟨_, e, mk_iff.1 he.symm, by rw [← hy, he'], rfl⟩
      have hall : ∀ d ∈ Subgroup.closure ({b, c} : Set G), f (g * d) = f g := by
        have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y := by
          rintro y (rfl | rfl)
          exacts [ib H, ic H]
        have st : ∀ d ∈ Subgroup.closure ({b, c} : Set G), ∀ y ∈ ({b, c} : Set G),
            f (g * d) = f g → f (g * (d * y)) = f g := by
          intro d hd y hy ih
          have hd' : d ∈ D := by rw [H.D_eq]; exact hd
          rw [← mul_assoc]
          rcases hy with rfl | rfl
          · rw [cb H I' h' hb (hout _ (QuotientGroup.mk_mul_of_mem g hd')), ih]
          · rw [hτ, ih]
        intro d hd
        induction hd using Subgroup.closure_induction_right with
        | one => rw [mul_one]
        | mul_right d hd y hy ih => exact st d hd y hy ih
        | mul_inv_cancel d hd y hy ih => rw [hs y hy]; exact st d hd y hy ih
      have h5 := hall (g⁻¹ * g') (by rw [← H.D_eq]; exact QuotientGroup.eq.1 h)
      rw [mul_inv_cancel_left] at h5
      exact h5.symm

end const

end

end ThreeEven
