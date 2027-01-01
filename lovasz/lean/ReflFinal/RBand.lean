import EvenFull.Flag
import SmallTurns.Heal
import Dense.RingBand

/-! The curve of a closed chain of three hexagons with an even turn `y`, if `D ∩ aDa = {1, r}`: where
its bands meet. `2n = |bc|` is allowed. -/

namespace ReflFinal

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Pure Od Uc)
open TheoremD hiding Good Good.const Good.connected
open EvenFull
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y n : ℕ}

/-- The curve of the chain with three turns `y`; `r = (cb)ⁿb`, and `n` and `|bc| - n` are larger
than `y`. There are no two pure numbers with the sum `y`. -/
structure Rg₀ (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (r : G) (n : ℕ) (g : ZMod 3 → G) (y : ℕ) :
    Prop where
  B : Bas a b c D χ 3 g (fun _ => y - 1) (fun _ => False)
  E : EvenRefl.Fl a b c D χ r n
  st : ∀ k, g (k + 1) = g k * (c * b) ^ y * W a b true
  y2 : 2 ≤ y
  ev : Even y
  nl : 14 * y + 14 ≤ n
  nh : n + 14 * y + 14 ≤ orderOf (c * b)
  nr : ∀ j, Od a b c y j → ¬ Od a b c y (y - j)

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg₀ a b c D χ r n g y)
include R in
lemma Rg₀.big : 4 * y + 4 ≤ orderOf (c * b) := by have := R.nh; omega

include H R

lemma st_a (k : ZMod 3) : (g k : G ⧸ D) = (nb a b (g (k + 1) * (c * b) ^ 0) false : G) := by
  rw [R.st, pow_zero, mul_one]
  simp only [nb, W, Bool.false_eq_true, ite_false, ite_true, ← mul_assoc]
  rw [H.aa, H.pb, p_pow H]

lemma st_b (k : ZMod 3) : (g (k + 1) : G ⧸ D) = (nb a b (g k * (c * b) ^ y) true : G) := by
  rw [R.st, pt_W H]

include xb xc

/-- The 2-factor is valid. -/
lemma Rg₀.cv : Cv a b c D χ 3 g (fun _ => y - 1) (fun _ => False) := by
  have t1' := R.nl
  have t2' := R.nh
  refine ⟨R.B, fun _ _ h => h.elim, fun k j h0 hj s l h => ?_⟩
  have hj : j ≤ y - 1 := hj
  rcases t3 k l with rfl | rfl | rfl
  · exact nb_ne H (g l * (c * b) ^ j) s (by rw [h, p_pow H])
  · rw [st_b H R] at h
    cases s
    · have := fl_flip H xb xc R.E (by omega) (by omega) h
      omega
    · have := fl_num H xb xc R.E (by omega) (by omega) true h
      omega
  · rw [st_a H R (k + 2), (t1 k).2.2.2.2] at h
    cases s
    · have := fl_num H xb xc R.E (by omega) (by omega) false h
      omega
    · have := fl_flip H xb xc R.E (by omega) (by omega) h.symm
      omega

include xa

lemma chi_Uc (k : ZMod 3) (j : ℕ) (s : Bool) : χ (Uc a b c g k j s) = 1 := by
  rw [Uc, chi_W xa xb, chi_pow xb xc, R.B.sign]

lemma Uc_cut {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) :
    Cut a b c g (fun _ => y - 1) (fun _ => False) (Uc a b c g k j s) :=
  cut_W.2 (Or.inl ⟨k, j, s, h0, by omega, rfl⟩)

/-- Every cut edge is one of a band. -/
lemma cut_Uc {v : G} (h : Cut a b c g (fun _ => y - 1) (fun _ => False) v) :
    ∃ k j s, 0 < j ∧ j < y ∧ v = Uc a b c g k j s := by
  rcases cut_W.1 h with ⟨k, j, s, h0, hj, h1⟩ | ⟨k, h, -⟩
  · exact ⟨k, j, s, h0, by omega, h1⟩
  · exact h.elim

lemma hx_Uc (k : ZMod 3) (j : ℕ) (s : Bool) :
    hx a b (Uc a b c g k j s) = hx a b (g k * (c * b) ^ j) := hx_W H _ _

lemma Uc_notP {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) (l : ZMod 3) :
    ((Uc a b c g k j s : G) : G ⧸ D) ≠ g l :=
  Cut.not_P H (R.cv H xb xc) (Uc_cut H xa xb xc R s h0 hj) l

/-- Two bands of one `P_k` have no common point. -/
lemma Uc_same {k : ZMod 3} {j j' : ℕ} {s s' : Bool} (hj : j < y) (hj' : j' < y)
    (h : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g k j' s') : j = j' ∧ s = s' := by
  have t1' := R.nl
  have t2' := R.nh
  rw [Uc, Uc, pt_W H, pt_W H] at h
  cases s <;> cases s'
  · exact ⟨fl_num H xb xc R.E (by omega) (by omega) _ h, rfl⟩
  · have := fl_flip H xb xc R.E (by omega) (by omega) h; omega
  · have := fl_flip H xb xc R.E (by omega) (by omega) h.symm; omega
  · exact ⟨fl_num H xb xc R.E (by omega) (by omega) _ h, rfl⟩

variable [Finite G]

/-- **Where two bands meet.** -/
lemma meet {k : ZMod 3} {j j' : ℕ} {s s' : Bool} (hj : j < y) (hj' : j' < y) (h0' : 0 < j')
    (h : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g (k + 1) j' s') :
    ∃ T, 0 < T ∧ T < orderOf (c * b) ∧ Uc a b c g k j s = Uc a b c g (k + 1) j' s' * (c * b) ^ T ∧
      j + j' = y ∧ (s = false ∧ s' = true ∧ T = j' ∧ Od a b c y j' ∨
        s = true ∧ s' = false ∧ T + n = j' + orderOf (c * b)) := by
  have t1' := R.nl
  have t2' := R.nh
  have m0 := orderOf_pos (c * b)
  obtain ⟨T, T1, e⟩ : ∃ T, T < orderOf (c * b) ∧
      Uc a b c g k j s = Uc a b c g (k + 1) j' s' * (c * b) ^ T := by
    obtain ⟨T, hT, h1 | h1⟩ := mem_coset H h
    · exact ⟨T, hT, h1⟩
    · exact absurd h1 fun h1 => by
        have := congrArg χ h1
        rw [map_mul, chi_pow xb xc, chi_Uc H xa xb xc R, chi_Uc H xa xb xc R, xc] at this
        exact absurd this (by decide)
  have rel : ∀ T, Uc a b c g k j s = Uc a b c g (k + 1) j' s' * (c * b) ^ T →
      (c * b) ^ (y - j) * W a b true * (c * b) ^ j' * W a b s' * (c * b) ^ T * W a b (!s) = 1 := by
    intro T e
    rw [Uc, Uc, R.st, show (c * b) ^ y = (c * b) ^ j * (c * b) ^ (y - j) by
      rw [← pow_add]; congr 1; omega] at e
    have h2 : W a b s = (c * b) ^ (y - j) * W a b true * (c * b) ^ j' * W a b s' * (c * b) ^ T := by
      refine mul_left_cancel (a := g k * (c * b) ^ j) ?_
      rw [e]; simp only [mul_assoc]
    rw [← W_inv H, ← h2, mul_inv_cancel]
  rcases Nat.eq_zero_or_pos T with rfl | T0
  · have := tc_small H xa xb xc R.E (y := y) m0 le_rfl
      (rel (orderOf (c * b)) (by rw [e, pow_zero, pow_orderOf_eq_one])) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    omega
  · refine ⟨T, T0, T1, e, ?_⟩
    rcases tc_small H xa xb xc R.E (y := y) T0 T1.le (rel T e) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨by omega, Or.inl ⟨by simpa using h2, h1, h4, h0', hj', h5⟩⟩
    · exact ⟨by omega, Or.inr ⟨by simpa using h2, h1, by omega⟩⟩

/-- The other cut edge at the point of a cut edge. -/
lemma cut_at {k k' : ZMod 3} {j j' d : ℕ} {s s' : Bool} (h0 : 0 < j) (hj : j < y) (h0' : 0 < j')
    (hj' : j' < y) (d0 : 0 < d) (d1 : d < orderOf (c * b))
    (e : Uc a b c g k j s * (c * b) ^ d = Uc a b c g k' j' s') :
    j + j' = y ∧ s' = !s ∧
      (s = true ∧ Od a b c y j ∨ n < d + y ∨ orderOf (c * b) < d + n + y) := by
  have t1' := R.nl
  have t2' := R.nh
  have hp : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g k' j' s' := by rw [← e, p_pow H]
  rcases t3 k k' with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Uc_same H xa xb xc R hj hj' hp
    have := pow_inj (u := Uc a b c g k' j s) d1 (l := 0) (by omega) (by rw [e, pow_zero, mul_one])
    omega
  · obtain ⟨T, T0, T1, e1, h1, h2⟩ := meet H xa xb xc R hj hj' h0' hp
    rw [← e, mul_assoc, ← pow_add] at e1
    have hT : d + T = orderOf (c * b) := by
      rcases Nat.lt_or_ge (d + T) (orderOf (c * b)) with h | h
      · have := pow_inj (b := b) (c := c) (u := Uc a b c g k j s) h (l := 0) (by omega) (by rw [pow_zero, mul_one]; exact e1.symm)
        omega
      · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le h
        rw [hz, pow_add, pow_orderOf_eq_one, one_mul] at e1
        have := pow_inj (b := b) (c := c) (u := Uc a b c g k j s) (j := z) (by omega) (l := 0) (by omega)
          (by rw [pow_zero, mul_one]; exact e1.symm)
        omega
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨rfl, rfl, h2, -⟩ | ⟨rfl, rfl, h2⟩
    · exact ⟨rfl, Or.inr (Or.inr (by omega))⟩
    · exact ⟨rfl, Or.inr (Or.inl (by omega))⟩
  · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k + 2, (t1 k).2.2.2.2.symm⟩
    have ek := (show ∀ k₀ : ZMod 3, k₀ + 1 + 2 = k₀ by decide) k₀
    rw [ek] at hp e
    obtain ⟨T, T0, T1, e1, h1, h2⟩ := meet H xa xb xc R hj' hj h0 hp.symm
    have hT := pow_inj d1 T1 (e.trans e1)
    refine ⟨by omega, ?_⟩
    rcases h2 with ⟨rfl, rfl, h2, h3⟩ | ⟨rfl, rfl, h2⟩
    · exact ⟨rfl, Or.inl ⟨rfl, h3⟩⟩
    · exact ⟨rfl, Or.inr (Or.inr (by omega))⟩

end

end ReflFinal
