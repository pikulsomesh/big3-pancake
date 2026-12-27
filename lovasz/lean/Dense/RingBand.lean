import Dense.RingOrder
import SmallTurns.Heal

/-! A pure chain with the least even value `y`: where bands meet, and the free hexagons at a point in
two bands. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y : ℕ}

/-- The curve of the pure chain with signs `+` and the least even value `y`. -/
structure Rg (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (g : ZMod 3 → G) (y : ℕ) : Prop where
  B : Bas a b c D χ 3 g (fun _ => y - 1) (fun _ => False)
  st : ∀ k, g (k + 1) = g k * (c * b) ^ y * W a b true
  y2 : 2 ≤ y
  ev : Even y
  big : 4 * y + 4 ≤ orderOf (c * b)
  od : Odd (orderOf (c * b))
  hF : ∀ x ∈ D, a * x * a ∈ D → x = 1
  hmin : ∀ x : ℕ, 0 < x → x < y → Even x → ¬ Pure a b c x
  one : ¬ Pure a b c 1
  mix : ∀ x : ℕ, 0 < x → x < y → ¬ Mixed a b c x ∧ ¬ Mixed a b c (-x)

/-- The cut edge of band number `j` of `P_k`, at its end `s`. -/
def Uc (a b c : G) (g : ZMod 3 → G) (k : ZMod 3) (j : ℕ) (s : Bool) : G :=
  g k * (c * b) ^ j * W a b s

/-- A turn that is small in one of the two senses. -/
def Sml (b c : G) (y p : ℕ) : Prop := p < y ∨ orderOf (c * b) < p + y

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (R : Rg a b c D χ g y)
include H

lemma w_inv : (b * a)⁻¹ = W a b false := W_inv H true

omit H in
lemma pow_sub_ord {p : ℕ} (hp : p ≤ orderOf (c * b)) :
    (c * b) ^ (-((orderOf (c * b) - p : ℕ) : ℤ)) = (c * b) ^ p := by
  rw [zpow_neg, zpow_natCast, inv_eq_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hp,
    pow_orderOf_eq_one]

/-- A relation conjugated by `b`. -/
lemma conj_rel {x y' z : ℕ} {e₁ e₂ e₃ : Bool}
    (h : (c * b) ^ x * W a b e₁ * (c * b) ^ y' * W a b e₂ * (c * b) ^ z * W a b e₃ = 1) :
    (c * b) ^ (-(x : ℤ)) * W a b (!e₁) * (c * b) ^ (-(y' : ℤ)) * W a b (!e₂) *
      (c * b) ^ (-(z : ℤ)) * W a b (!e₃) = 1 := by
  have e : ∀ x y : G, b * (x * y) * b = (b * x * b) * (b * y * b) := fun x y => by
    have : b * x * b * (b * y * b) = b * x * (b * b) * y * b := by simp only [mul_assoc]
    rw [this, H.b2, mul_one]; simp only [mul_assoc]
  have h1 := congrArg (fun x => b * x * b) h
  simp only [e, r_conj H, W_conj H, mul_one, H.b2] at h1
  simpa only [zpow_neg, zpow_natCast] using h1

include R

/-- No mixed chain has a small pair value. -/
lemma no_mix {p z : ℕ} {δ : Bool} (h : TC a b c p p z (!δ) δ δ) : ¬ Sml b c y p := by
  have w1 := w_inv H
  have hp := h.p1
  have hp0 := h.p0
  have h1 := h.rel
  have h2 := conj_rel H h.rel
  have R1 : ∀ x : ℤ, (c * b) ^ x = (c * b) ^ p → δ = true → Mixed a b c x := by
    rintro x hx rfl
    refine ⟨z, ?_⟩
    unfold MixedWith
    rw [w1, hx, zpow_natCast]
    simpa only [W, Bool.not_true, mul_assoc, ite_true, Bool.false_eq_true, ite_false] using h1
  have R2 : ∀ x : ℤ, (c * b) ^ x = (c * b) ^ (-(p : ℤ)) → δ = false → Mixed a b c x := by
    rintro x hx rfl
    refine ⟨-z, ?_⟩
    unfold MixedWith
    rw [w1, hx]
    simpa only [W, Bool.not_true, Bool.not_false, mul_assoc, ite_true, Bool.false_eq_true,
      ite_false] using h2
  rintro (h3 | h3)
  · obtain ⟨m1, m2⟩ := R.mix p hp0 h3
    cases δ
    · exact m2 (R2 _ rfl rfl)
    · exact m1 (R1 _ (zpow_natCast _ _) rfl)
  · obtain ⟨m1, m2⟩ := R.mix (orderOf (c * b) - p) (by omega) (by omega)
    cases δ
    · refine m1 (R2 _ ?_ rfl)
      rw [zpow_neg, zpow_natCast, zpow_natCast]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, Nat.sub_add_cancel hp.le, pow_orderOf_eq_one]
    · exact m2 (R1 _ (pow_sub_ord hp.le) rfl)

/-- **A chain with two small turns is pure.** -/
lemma small_pure {p q s : ℕ} {e₁ e₂ e₃ : Bool} (h : TC a b c p q s e₁ e₂ e₃) (hp : Sml b c y p)
    (hq : Sml b c y q) : e₁ = e₂ ∧ e₂ = e₃ ∧ p = q ∧ q = s := by
  have r := h.all H R.hF
  have key : ∀ {p q s e₁ e₂ e₃}, TC a b c p q s e₁ e₂ e₃ → e₁ ≠ e₂ → e₂ = e₃ → ¬ Sml b c y p := by
    intro p q s e₁ e₂ e₃ h h1 h2
    obtain rfl := (h.all H R.hF).2.1 h2
    subst h2
    obtain rfl : e₁ = !e₂ := by cases e₁ <;> cases e₂ <;> simp_all
    exact no_mix H R h
  have k1 := key h
  have k2 := key h.rot
  have k3 := key h.rot.rot
  obtain ⟨r1, r2, r3⟩ := r
  by_cases h1 : e₁ = e₂ <;> by_cases h2 : e₂ = e₃
  · exact ⟨h1, h2, (r2 h2).symm, (r2 h2).trans (r1 h1)⟩
  · have h3 : e₃ ≠ e₁ := fun h => h2 (h1 ▸ h.symm)
    exact absurd (r1 h1 ▸ hp) (k3 h3 h1)
  · exact absurd hp (k1 h1 h2)
  · have h3 : e₃ = e₁ := by
      clear h k1 k2 k3 r1 r2 r3 hp hq key
      revert e₁ e₂ e₃; decide
    exact absurd hq (k2 h2 h3)

lemma pure_pos {p : ℕ} (h : TC a b c p p p true true true) : Pure a b c p := by
  have h1 := h.rel
  unfold Pure
  rw [← h1, zpow_natCast]
  simp only [W, ite_true, pow_succ, pow_zero, one_mul, mul_assoc]

lemma pure_neg {p : ℕ} (h : TC a b c p p p false false false) :
    Pure a b c ((orderOf (c * b) - p : ℕ) : ℤ) := pure_pos H R (h.rev H)

lemma tc_pure {k : ℕ} (h0 : 0 < k) (hk : k < orderOf (c * b)) (h : Pure a b c k) :
    TC a b c k k k true true true := by
  refine ⟨h0, hk, h0, hk, h0, hk, ?_⟩
  unfold Pure at h
  rw [← h, zpow_natCast]
  simp only [W, ite_true, pow_succ, pow_zero, one_mul, mul_assoc]

omit H in
lemma hE : ∀ k : ZMod 3, (fun _ : ZMod 3 => False) k ↔ (fun _ : ZMod 3 => true) k = false := by simp

/-- **Converse overlaps, 5.1 (b).** -/
lemma ring_eq (k : ZMod 3) {j : ℕ} (hj : Od a b c y j) :
    Uc a b c g k (y - j) false = Uc a b c g (k + 1) j true * (c * b) ^ j := by
  obtain ⟨h0, h1, h2⟩ := hj
  have t := R.big
  have h3 := (tc_pure H R h0 (by omega) h2).rel
  have h4 : (c * b) ^ y = (c * b) ^ (y - j) * (c * b) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel h1.le]
  unfold Uc
  rw [R.st, h4]
  have h5 : W a b false = (c * b) ^ j * W a b true * (c * b) ^ j * W a b true * (c * b) ^ j := by
    rw [show W a b false = (W a b true)⁻¹ from (W_inv H true).symm]
    exact (eq_inv_of_mul_eq_one_left h3).symm
  rw [h5]; simp only [mul_assoc]

include xa xb xc

omit R in
omit xc in
lemma chi_Uc (R : Rg a b c D χ g y) (xc : χ c = -1) (k : ZMod 3) (j : ℕ) (s : Bool) :
    χ (Uc a b c g k j s) = 1 := by
  rw [Uc, chi_W xa xb, chi_pow xb xc, R.B.sign]

include T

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
  Cut.not_P H (R.B.cv3 H xb xc T) (Uc_cut H xa xb xc T R s h0 hj) l

/-- Two bands of one `P_k` have no common point. -/
lemma Uc_same {k : ZMod 3} {j j' : ℕ} {s s' : Bool} (h0 : 0 < j) (hj : j < y) (h0' : 0 < j')
    (hj' : j' < y) (h : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g k j' s') : j = j' ∧ s = s' := by
  have t := R.big
  have h1 := onP3 H xb xc R.B k j
  have h2 := onP3 H xb xc R.B k j'
  rw [← hx_Uc H xa xb xc T R _ _ s] at h1
  rw [← hx_Uc H xa xb xc T R _ _ s'] at h2
  have h3 := T (Uc_notP H xa xb xc T R s h0 hj k) (on_self H _) h1 (by rw [h]; exact on_self H _) h2
  rw [hx_Uc H xa xb xc T R, hx_Uc H xa xb xc T R] at h3
  obtain rfl := hx_num H xb xc (by omega) (by omega) h3
  refine ⟨rfl, ?_⟩
  by_contra hs
  obtain rfl : s' = !s := by cases s <;> cases s' <;> simp_all
  rw [Uc, Uc, pt_W H, pt_W H] at h
  exact nb_ne' H _ _ h

variable [Finite G]

/-- **Overlaps, 5.1 (a).** -/
lemma Uc_next {k : ZMod 3} {j j' : ℕ} {s s' : Bool} (h0 : 0 < j) (hj : j < y) (h0' : 0 < j')
    (hj' : j' < y) (h : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g (k + 1) j' s') :
    s = false ∧ s' = true ∧ j + j' = y ∧ Od a b c y j' := by
  have t := R.big
  have hh : hx a b (Uc a b c g (k + 1) j' s') ≠ hx a b (Uc a b c g k j s) := by
    rw [hx_Uc H xa xb xc T R, hx_Uc H xa xb xc T R]
    intro h
    exact (t1 _).1 (ex_inj H xb xc T R.B h0' (by omega) (by omega) h).1
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc h (by
    rw [chi_Uc H xa xb R xc, chi_Uc H xa xb R xc]) hh
  have tB := tc_band H xa xb xc R.B (e := fun _ => true) (hE R) rfl (k := k) (j := j) (j' := j')
    (n := n) (s := s) (s' := s') (by omega) h0' (by omega) n0 n1 hn
  rw [show y - 1 + 1 = y by omega] at tB
  obtain ⟨r1, r2, r3, r4⟩ := small_pure H R tB (Or.inl (by omega)) (Or.inl hj')
  subst r1
  refine ⟨by simpa using r2, rfl, by omega, h0', hj', ?_⟩
  rw [← r2, r3, ← r4] at tB
  exact pure_pos H R tB

/-- A chain through `P_k`, a point `u` of one of its hexagons and a third point. -/
lemma tc_line {u : G} {κ j q n : ℕ} {s₀ s t : Bool} (hκ : κ < orderOf (c * b))
    (hj : j < orderOf (c * b)) (hne : κ ≠ j) (q0 : 0 < q) (q1 : q < orderOf (c * b)) (n0 : 0 < n)
    (n1 : n < orderOf (c * b)) (h : u * (c * b) ^ κ * W a b s₀ * (c * b) ^ q * W a b t =
      u * (c * b) ^ j * W a b s * (c * b) ^ n) :
    TC a b c (if j < κ then κ - j else orderOf (c * b) + κ - j) q (orderOf (c * b) - n) s₀ t (!s) := by
  have h1 : (c * b) ^ (if j < κ then κ - j else orderOf (c * b) + κ - j) =
      ((c * b) ^ j)⁻¹ * (c * b) ^ κ := by
    refine eq_inv_mul_of_mul_eq ?_
    rw [← pow_add]
    split_ifs
    · congr 1; omega
    · rw [show j + (orderOf (c * b) + κ - j) = orderOf (c * b) + κ by omega, pow_add,
        pow_orderOf_eq_one, one_mul]
  have h2 : (c * b) ^ (orderOf (c * b) - n) = ((c * b) ^ n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, Nat.sub_add_cancel n1.le, pow_orderOf_eq_one]
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, q0, q1, by omega, by omega, ?_⟩
  rw [h1, h2, ← W_inv H]
  have h3 : (c * b) ^ κ * W a b s₀ * (c * b) ^ q * W a b t =
      (c * b) ^ j * W a b s * (c * b) ^ n := by
    refine mul_left_cancel (a := u) ?_
    simpa only [mul_assoc] using h
  calc _ = ((c * b) ^ j)⁻¹ * ((c * b) ^ κ * W a b s₀ * (c * b) ^ q * W a b t) *
        ((c * b) ^ n)⁻¹ * (W a b s)⁻¹ := by simp only [mul_assoc]
    _ = 1 := by rw [h3]; group

/-- The data of a point in two bands and a free number. -/
structure Fr (a b c : G) (y k l : ℕ) : Prop where
  k0 : Od a b c y k
  k1 : Od a b c y (y - k)
  l0 : 0 < l
  l1 : l < k
  l2 : ¬ Od a b c y l
  l3 : ¬ Od a b c y (k - l)

/-- The hexagon number `l` at the point of the band `k` of `P_{q+1}`. -/
def Xl (a b c : G) (g : ZMod 3 → G) (q : ZMod 3) (k l : ℕ) : G := Uc a b c g (q + 1) k true * (c * b) ^ l

variable {k l : ℕ} (F : Fr a b c y k l) (q : ZMod 3)
include F

lemma Xl_p : ((Xl a b c g q k l : G) : G ⧸ D) = Uc a b c g (q + 1) k true := p_pow H _ _

/-- This hexagon contains neither `P_q` nor `P_{q+1}`. -/
lemma Xl_off {q' : ZMod 3} (hq : q' = q ∨ q' = q + 1) :
    ¬ On a b D (g q' : G ⧸ D) (hx a b (Xl a b c g q k l)) := by
  intro h
  have t := R.big
  have k0 := F.k0
  have l1 := F.l1
  have l0 := F.l0
  have hu : On a b D ((Uc a b c g (q + 1) k true : G) : G ⧸ D) (hx a b (Xl a b c g q k l)) :=
    ⟨_, rfl, p_pow H _ _⟩
  rcases hq with rfl | rfl
  · have e1 := ring_eq H R q' k0
    have h1 : On a b D ((Uc a b c g (q' + 1) k true : G) : G ⧸ D) (hx a b (Uc a b c g q' (y - k) false)) :=
      ⟨_, rfl, by rw [e1, p_pow H]⟩
    have h2 : On a b D (g q' : G ⧸ D) (hx a b (Uc a b c g q' (y - k) false)) := by
      rw [hx_Uc H xa xb xc T R]; exact onP3 H xb xc R.B _ _
    have h3 := T (Uc_notP H xa xb xc T R true k0.1 k0.2.1 q') hu h h1 h2
    rw [e1, Xl] at h3
    have := hx_num H xb xc (by have := k0.2.1; omega) (by have := k0.2.1; omega) h3
    omega
  · have h2 : On a b D (g (q + 1) : G ⧸ D) (hx a b (Uc a b c g (q + 1) k true)) := by
      rw [hx_Uc H xa xb xc T R]; exact onP3 H xb xc R.B _ _
    have h3 := T (Uc_notP H xa xb xc T R true k0.1 k0.2.1 (q + 1)) hu h (on_self H _) h2
    have := hx_num0 H xb xc (by have := k0.2.1; omega) h3
    omega

/-- **5.3**, for bands of `P_{q+1}` and for `P_{q+2}`: the two other points of the hexagon. -/
lemma Xl_next {t : Bool} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y ∨ j = y ∧ s = true) :
    ((Xl a b c g q k l * W a b t : G) : G ⧸ D) ≠ Uc a b c g (q + 1) j s := by
  intro h
  have t' := R.big
  have k0 := F.k0
  have k2 := k0.2.1
  have l1 := F.l1
  have l0 := F.l0
  have hh : hx a b (Uc a b c g (q + 1) j s) ≠ hx a b (Xl a b c g q k l * W a b t) := by
    intro h1
    refine Xl_off H xa xb xc T R F q (Or.inr rfl) ?_
    rw [hx_W H] at h1
    rw [← h1, hx_Uc H xa xb xc T R]
    exact onP3 H xb xc R.B _ _
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc h (by
    rw [chi_W xa xb, Xl, chi_pow xb xc, chi_Uc H xa xb R xc, chi_Uc H xa xb R xc]) hh
  have hne : k ≠ j := by
    rintro rfl
    refine Xl_off H xa xb xc T R F q (Or.inr rfl) ?_
    -- the hexagon would be the one of the band
    have h1 : On a b D ((Xl a b c g q k l * W a b t : G) : G ⧸ D) (hx a b (g (q + 1) * (c * b) ^ k)) := by
      rw [h]; exact ⟨_, hx_Uc H xa xb xc T R _ _ _, rfl⟩
    have h2 : On a b D ((Uc a b c g (q + 1) k true : G) : G ⧸ D) (hx a b (g (q + 1) * (c * b) ^ k)) :=
      ⟨_, hx_Uc H xa xb xc T R _ _ _, rfl⟩
    have h3 := T (p := ((Xl a b c g q k l * W a b t : G) : G ⧸ D))
      (q := ((Uc a b c g (q + 1) k true : G) : G ⧸ D)) (by
        rw [pt_W H, ← Xl_p H xa xb xc T R F q]; exact nb_ne H _ _) h1 h2
      ⟨_, hx_W H _ _, rfl⟩ ⟨_, rfl, Xl_p H xa xb xc T R F q⟩
    rw [← h3]; exact onP3 H xb xc R.B _ _
  have tc := tc_line H xa xb xc T R (u := g (q + 1)) (κ := k) (j := j) (q := l) (n := n)
    (s₀ := true) (s := s) (t := t) (by omega) (by omega) hne l0 (by omega) n0 n1 hn
  obtain ⟨r1, r2, r3, r4⟩ := small_pure H R tc (by
    unfold Sml; split_ifs <;> omega) (Or.inl (by omega))
  subst r1
  rcases hj with hj | ⟨-, rfl⟩
  · refine F.l2 ⟨l0, by omega, ?_⟩
    rw [← r2, r3, ← r4] at tc
    exact pure_pos H R tc
  · cases r2

/-- **5.3**, for bands of `P_q`. -/
lemma Xl_prev {t : Bool} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y) :
    ((Xl a b c g q k l * W a b t : G) : G ⧸ D) ≠ Uc a b c g q j s := by
  intro h
  have t' := R.big
  have k0 := F.k0
  have k2 := k0.2.1
  have l1 := F.l1
  have l0 := F.l0
  have e1 := ring_eq H R q k0
  have e2 : Xl a b c g q k l = Uc a b c g q (y - k) false * (c * b) ^ (orderOf (c * b) - (k - l)) := by
    rw [e1, Xl, mul_assoc, ← pow_add, show k + (orderOf (c * b) - (k - l)) = orderOf (c * b) + l by omega,
      pow_add, pow_orderOf_eq_one, one_mul]
  have hh : hx a b (Uc a b c g q j s) ≠ hx a b (Xl a b c g q k l * W a b t) := by
    intro h1
    refine Xl_off H xa xb xc T R F q (Or.inl rfl) ?_
    rw [hx_W H] at h1
    rw [← h1, hx_Uc H xa xb xc T R]
    exact onP3 H xb xc R.B _ _
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc h (by
    rw [chi_W xa xb, Xl, chi_pow xb xc, chi_Uc H xa xb R xc, chi_Uc H xa xb R xc]) hh
  have hp : ((Xl a b c g q k l : G) : G ⧸ D) = Uc a b c g q (y - k) false := by rw [e2, p_pow H]
  have hne : y - k ≠ j := by
    rintro rfl
    refine Xl_off H xa xb xc T R F q (Or.inl rfl) ?_
    have h1 : On a b D ((Xl a b c g q k l * W a b t : G) : G ⧸ D) (hx a b (g q * (c * b) ^ (y - k))) := by
      rw [h]; exact ⟨_, hx_Uc H xa xb xc T R _ _ _, rfl⟩
    have h2 : On a b D ((Xl a b c g q k l : G) : G ⧸ D) (hx a b (g q * (c * b) ^ (y - k))) := by
      rw [hp]; exact ⟨_, hx_Uc H xa xb xc T R _ _ _, rfl⟩
    have h3 := T (p := ((Xl a b c g q k l * W a b t : G) : G ⧸ D))
      (q := ((Xl a b c g q k l : G) : G ⧸ D)) (by rw [pt_W H]; exact nb_ne H _ _) h1 h2
      ⟨_, hx_W H _ _, rfl⟩ (on_self H _)
    rw [← h3]; exact onP3 H xb xc R.B _ _
  rw [e2] at hn
  have tc := tc_line H xa xb xc T R (u := g q) (κ := y - k) (j := j)
    (q := orderOf (c * b) - (k - l)) (n := n)
    (s₀ := false) (s := s) (t := t) (by omega) (by omega) hne (by omega) (by omega) n0 n1 hn
  obtain ⟨r1, r2, r3, r4⟩ := small_pure H R tc (by
    unfold Sml; split_ifs <;> omega) (Or.inr (by omega))
  subst r1
  refine F.l3 ⟨by omega, by omega, ?_⟩
  rw [← r2, r3, ← r4] at tc
  have := pure_neg H R tc
  rwa [show orderOf (c * b) - (orderOf (c * b) - (k - l)) = k - l by omega] at this

/-- The two other points are off the curve. -/
lemma Xl_notP {t : Bool} (q' : ZMod 3) : ((Xl a b c g q k l * W a b t : G) : G ⧸ D) ≠ g q' := by
  intro h
  have o : On a b D ((Xl a b c g q k l * W a b t : G) : G ⧸ D) (hx a b (Xl a b c g q k l)) :=
    ⟨_, hx_W H _ _, rfl⟩
  rcases t3 q q' with rfl | rfl | rfl
  · exact Xl_off H xa xb xc T R F q' (Or.inl rfl) (h ▸ o)
  · exact Xl_off H xa xb xc T R F q (Or.inr rfl) (h ▸ o)
  · refine Xl_next H xa xb xc T R F q (j := y) (s := true) (by have := R.y2; omega) (Or.inr ⟨rfl, rfl⟩)
      (h.trans ?_)
    have := R.st (q + 1)
    rw [(t1 q).2.2.2.1] at this
    rw [this]; rfl

/-- The hexagon is untouched. -/
lemma Xl_noP (q' : ZMod 3) : ¬ On a b D (g q' : G ⧸ D) (hx a b (Xl a b c g q k l)) := by
  rintro ⟨x, h1, h2⟩
  have hu := Xl_p H xa xb xc T R F q
  rcases hx_pts H h1 with h | ⟨s, h⟩
  · refine Uc_notP H xa xb xc T R (k := q + 1) true F.k0.1 F.k0.2.1 q' ?_
    rw [← hu, ← h2]
    rcases h with rfl | rfl
    exacts [rfl, (H.pb _).symm]
  · exact Xl_notP H xa xb xc T R F q (t := s) q' (by rw [pt_W H, ← h, h2])

end

end Dense
