import ShortChains.Reduce

/-! Closed chains of 3 hexagons as relations: turns are equal in pairs (`SMALL_TURNS.md`, Lemma A),
and the choice of the chain (section 3). -/

namespace SmallTurns

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- One step of a chain: `ba` if it goes along the `a`-edge, `ab = (ba)⁻¹` if it goes round. -/
def W (a b : G) (e : Bool) : G := if e then b * a else a * b

/-- A closed chain of 3 hexagons with turns `p, q, s` and signs `e₁, e₂, e₃` (formula (1) of
`SMALL_TURNS.md`). -/
structure TC (a b c : G) (p q s : ℕ) (e₁ e₂ e₃ : Bool) : Prop where
  p0 : 0 < p
  p1 : p < orderOf (c * b)
  q0 : 0 < q
  q1 : q < orderOf (c * b)
  s0 : 0 < s
  s1 : s < orderOf (c * b)
  rel : (c * b) ^ p * W a b e₁ * (c * b) ^ q * W a b e₂ * (c * b) ^ s * W a b e₃ = 1

lemma TC.rot {p q s : ℕ} {e₁ e₂ e₃ : Bool} (h : TC a b c p q s e₁ e₂ e₃) :
    TC a b c q s p e₂ e₃ e₁ := by
  refine ⟨h.q0, h.q1, h.s0, h.s1, h.p0, h.p1, ?_⟩
  have h1 := h.rel
  have : (c * b) ^ q * W a b e₂ * (c * b) ^ s * W a b e₃ * (c * b) ^ p * W a b e₁ =
      ((c * b) ^ p * W a b e₁)⁻¹ * ((c * b) ^ p * W a b e₁ * (c * b) ^ q * W a b e₂ * (c * b) ^ s *
        W a b e₃) * ((c * b) ^ p * W a b e₁) := by group
  rw [this, h1]; group

section
variable (H : Pts a b c D)
include H

lemma W_inv (e : Bool) : (W a b e)⁻¹ = W a b (!e) := by
  cases e <;> simp [W, inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2]

lemma W_conj (e : Bool) : b * W a b e * b = W a b (!e) := by
  cases e
  · simp only [W, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    rw [mul_assoc, H.bb]
  · simp only [W, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    rw [← mul_assoc, H.b2, one_mul]

/-- `w³ = 1`. -/
lemma W_sq (e : Bool) : W a b e * W a b e = W a b (!e) := by
  cases e <;> simp only [W, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
  · rw [← mul_assoc, H.braid, H.bb]
  · rw [← mul_assoc, ← H.braid, H.aa]

lemma r_conj (n : ℕ) : b * (c * b) ^ n * b = ((c * b) ^ n)⁻¹ := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have h : b * (c * b) ^ n * b⁻¹ = (b * (c * b) * b⁻¹) ^ n := (conj_pow).symm
  rw [ib] at h
  rw [h, ← inv_pow]
  congr 1
  rw [mul_inv_rev, ib, ic, ← mul_assoc, H.bb]

lemma W_notMem (e : Bool) : W a b e ∉ D := by
  intro h
  cases e <;> simp only [W, ite_true, Bool.false_eq_true, ite_false] at h
  · exact H.a_notMem ((Subgroup.mul_mem_cancel_right _ H.b_mem).1 h)
  · exact H.a_notMem ((Subgroup.mul_mem_cancel_left _ H.b_mem).1 h)

/-- The inverse conjugated by `b`: all exponents are read backwards. -/
lemma flip_rel {x y z : ℕ} {e₁ e₂ e₃ : Bool}
    (h : (c * b) ^ x * W a b e₁ * (c * b) ^ y * W a b e₂ * (c * b) ^ z * W a b e₃ = 1) :
    W a b e₃ * (c * b) ^ z * W a b e₂ * (c * b) ^ y * W a b e₁ * (c * b) ^ x = 1 := by
  have e : ∀ x y : G, b * (x * y) * b = (b * x * b) * (b * y * b) := fun x y => by
    have : b * x * b * (b * y * b) = b * x * (b * b) * y * b := by simp only [mul_assoc]
    rw [this, H.b2, mul_one]; simp only [mul_assoc]
  have h1 := congrArg (fun x => (b * x * b)⁻¹) h
  simp only [e, r_conj H, W_conj H, mul_one, H.b2, inv_one, mul_inv_rev, W_inv H, Bool.not_not,
    inv_inv] at h1
  simpa only [mul_assoc] using h1

/-- **Lemma A.** -/
theorem TC.eq (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) {p q s : ℕ} {e e' : Bool}
    (h : TC a b c p q s e e e') : p = s := by
  have h1 := h.rel
  have h2 := flip_rel H h1
  have rm : ∀ n : ℕ, (c * b) ^ n ∈ D := cb_mem H
  set r := c * b
  set u := W a b e
  set v := W a b e' with hv
  have h3 : r ^ p * u * r ^ q * u * r ^ s = v⁻¹ := eq_inv_of_mul_eq_one_left h1
  have h4 : r ^ s * u * r ^ q * u * r ^ p = v⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    simpa only [mul_assoc] using h2
  set K := r ^ p * (r ^ s)⁻¹ with hK
  set Y := r ^ s * u * r ^ q * u * r ^ s with hY
  have cps : Commute (r ^ p) (r ^ s) := (Commute.refl r).pow_pow p s
  have h5 : K * Y = v⁻¹ := by rw [← h3, hK, hY]; group
  have h6 : Y * K = v⁻¹ := by
    have : K = (r ^ s)⁻¹ * r ^ p := (cps.inv_right).eq
    rw [← h4, this, hY]; group
  have h7 : K * v⁻¹ = v⁻¹ * K := by
    calc K * v⁻¹ = K * (Y * K) := by rw [h6]
      _ = K * Y * K := (mul_assoc _ _ _).symm
      _ = v⁻¹ * K := by rw [h5]
  have h8 : K * v = v * K := by
    have := congrArg (fun x => v * x * v) h7
    simpa [mul_assoc] using this.symm
  have KD : K ∈ D := D.mul_mem (rm _) (D.inv_mem (rm _))
  have h9 : a * K * a ∈ D := by
    have h10 : v⁻¹ * K * v = K := by rw [mul_assoc, h8, inv_mul_cancel_left]
    have h11 : v * K * v⁻¹ = K := by rw [← h8, mul_inv_cancel_right]
    have key : a * K * a = b * K * b := by
      cases e'
      · -- `v = ab`
        have hv' : v = a * b := rfl
        have hvi : v⁻¹ = b * a := by rw [hv, W_inv H]; rfl
        rw [hvi, hv'] at h10
        rw [show a * K * a = b * (b * a * K * (a * b)) * b by
          simp only [← mul_assoc, H.b2, one_mul]; rw [H.bb], h10]
      · have hv' : v = b * a := rfl
        have hvi : v⁻¹ = a * b := by rw [hv, W_inv H]; rfl
        rw [hvi, hv'] at h11
        rw [show a * K * a = b * (b * a * K * (a * b)) * b by
          simp only [← mul_assoc, H.b2, one_mul]; rw [H.bb], h11]
    rw [key]
    exact D.mul_mem (D.mul_mem H.b_mem KD) H.b_mem
  have h12 : r ^ p = r ^ s := mul_inv_eq_one.1 (hF K KD h9)
  exact pow_injOn_Iio_orderOf h.p1 h.s1 h12

/-- The other sense. -/
lemma TC.rev {p q s : ℕ} {e₁ e₂ e₃ : Bool} (h : TC a b c p q s e₁ e₂ e₃) :
    TC a b c (orderOf (c * b) - s) (orderOf (c * b) - q) (orderOf (c * b) - p) (!e₂) (!e₁) (!e₃) := by
  obtain ⟨p0, p1, q0, q1, s0, s1, h⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have e : ∀ n, n < orderOf (c * b) → (c * b) ^ (orderOf (c * b) - n) = ((c * b) ^ n)⁻¹ := by
    intro n hn
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, Nat.sub_add_cancel hn.le, pow_orderOf_eq_one]
  rw [e _ p1, e _ q1, e _ s1, ← W_inv H, ← W_inv H, ← W_inv H]
  have h1 := congrArg (fun x => W a b e₃ * x⁻¹ * (W a b e₃)⁻¹) h
  simp only [mul_inv_rev, inv_one, mul_one, mul_inv_cancel] at h1
  rw [← h1]; group

/-- **The choice of the chain**, with turns `α k`, signs `e k` and the least pair value `x`.
`(M)`: `h₀` is the odd hexagon. `(P)`: all chains are pure, and the signs are `-`. -/
def Best (a b c : G) (α : ZMod 3 → ℕ) (e : ZMod 3 → Bool) : Prop :=
  (∃ δ x, 2 * x ≤ orderOf (c * b) ∧ α 0 = x ∧ α 1 = x ∧ e 0 = !δ ∧ e 1 = δ ∧ e 2 = δ ∧
    ∀ p y δ, TC a b c p p y (!δ) δ δ → x ≤ p) ∨
  (∃ x, (∀ k, α k = x) ∧ (∀ k, e k = false) ∧ (∀ p, TC a b c p p p false false false → x ≤ p) ∧
    ∀ p y δ, ¬ TC a b c p p y (!δ) δ δ)

/-- The three rules of Lemma A at once. -/
lemma TC.all (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) {p q s : ℕ} {e₁ e₂ e₃ : Bool}
    (h : TC a b c p q s e₁ e₂ e₃) : (e₁ = e₂ → p = s) ∧ (e₂ = e₃ → q = p) ∧ (e₃ = e₁ → s = q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; exact h.eq H hF
  · rintro rfl; exact h.rot.eq H hF
  · rintro rfl; exact h.rot.rot.eq H hF

theorem exists_best (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (h : ∃ p q s e₁ e₂ e₃, TC a b c p q s e₁ e₂ e₃) :
    ∃ α e, TC a b c (α 0) (α 1) (α 2) (e 0) (e 1) (e 2) ∧ Best a b c α e := by
  classical
  by_cases hM : ∃ p y δ, TC a b c p p y (!δ) δ δ
  · have h1 := Nat.find_spec hM
    set x := Nat.find hM with hx
    obtain ⟨y, δ, h1⟩ := h1
    have hmin : ∀ p y δ, TC a b c p p y (!δ) δ δ → x ≤ p := fun p y δ h =>
      Nat.find_min' hM ⟨y, δ, h⟩
    refine ⟨![x, x, y], ![!δ, δ, δ], h1, Or.inl ⟨δ, x, ?_, rfl, rfl, rfl, rfl, rfl, hmin⟩⟩
    have h2 := h1.rev H |>.rot
    have h3 := hmin _ _ (!δ) (by simpa using h2)
    have := h1.p1
    omega
  · push Not at hM
    have pure : ∀ {p q s e₁ e₂ e₃}, TC a b c p q s e₁ e₂ e₃ → e₁ = e₂ ∧ e₂ = e₃ := by
      intro p q s e₁ e₂ e₃ h
      have ⟨r1, r2, r3⟩ := h.all H hF
      cases e₁ <;> cases e₂ <;> cases e₃ <;> first
        | exact ⟨rfl, rfl⟩
        | exfalso
      · obtain rfl := r1 rfl; exact hM _ _ false h.rot.rot
      · obtain rfl := r3 rfl; exact hM _ _ false h.rot
      · obtain rfl := r2 rfl; exact hM _ _ true h
      · obtain rfl := r2 rfl; exact hM _ _ false h
      · obtain rfl := r3 rfl; exact hM _ _ true h.rot
      · obtain rfl := r1 rfl; exact hM _ _ true h.rot.rot
    have hP : ∃ p, TC a b c p p p false false false := by
      obtain ⟨p, q, s, e₁, e₂, e₃, h⟩ := h
      obtain ⟨rfl, rfl⟩ := pure h
      obtain ⟨r1, r2, -⟩ := h.all H hF
      obtain rfl := r1 rfl
      obtain rfl := r2 rfl
      cases e₁
      · exact ⟨_, h⟩
      · exact ⟨_, h.rev H⟩
    exact ⟨fun _ => Nat.find hP, fun _ => false, Nat.find_spec hP, Or.inr ⟨_, fun _ => rfl,
      fun _ => rfl, fun p hp => Nat.find_min' hP hp, hM⟩⟩

end

end SmallTurns
