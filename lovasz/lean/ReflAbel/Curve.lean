import ReflAbel.Cyc

/-! The curve with three turns `2` in the groups of `ReflAbel.Alg`, and the cycles that pass through the bands. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Uc Rx Ord)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {u : ℤ} {t : ℕ}

/-- The generator of the curve. -/
def gg (a b c : G) : G := X b c * b * a

/-- The curve. -/
def cu (a b c : G) (k : ZMod 3) : G := gg a b c ^ k.val

lemma z3 (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

/-- `t` divides a small number. -/
lemma dv {t : ℕ} {e : ℤ} (h : (t : ℤ) ∣ e) (h1 : -(3 * t : ℤ) < e) (h2 : e < 3 * t) :
    e = -(2 * t : ℤ) ∨ e = -t ∨ e = 0 ∨ e = t ∨ e = 2 * t := by
  obtain ⟨q, rfl⟩ := h
  have t0 : (0 : ℤ) < t := by
    by_contra h
    have : (t : ℤ) = 0 := by omega
    rw [this] at h1; simp at h1
  have q1 : -3 < q := by by_contra h; nlinarith
  have q2 : q < 3 := by by_contra h; nlinarith
  obtain rfl | rfl | rfl | rfl | rfl : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 ∨ q = 2 := by omega
  all_goals omega

namespace Tor
variable (T : Tor a b c r D χ u t)
include T

lemma gg_sq : gg a b c * gg a b c = Z a b c * a * b := by
  have h1 := T.a_X 1
  have h2 := T.b_Z 1
  rw [zpow_one, zpow_one] at h1
  rw [zpow_one, zpow_neg, zpow_one] at h2
  calc _ = X b c * b * (a * X b c) * b * a := by simp only [gg, mul_assoc]
    _ = X b c * (b * Z a b c) * (a * b * a) := by rw [h1]; simp only [mul_assoc]
    _ = X b c * (X b c)⁻¹ * Z a b c * b * (b * a * b) := by rw [h2, T.H.braid]; simp only [mul_assoc]
    _ = Z a b c * (b * b) * a * b := by rw [mul_inv_cancel, one_mul]; simp only [mul_assoc]
    _ = _ := by rw [T.H.b2, mul_one]

lemma gg_cube : gg a b c ^ 3 = 1 := by
  have h1 := T.b_X 1
  rw [zpow_one, zpow_neg, zpow_one] at h1
  calc _ = gg a b c * gg a b c * gg a b c := by rw [pow_succ, pow_two]
    _ = Z a b c * a * (b * X b c) * b * a := by rw [T.gg_sq]; simp only [gg, mul_assoc]
    _ = Z a b c * a * (X b c)⁻¹ * (b * b) * a := by rw [h1]; simp only [mul_assoc]
    _ = Z a b c * (a * X b c ^ (-1 : ℤ)) * a := by rw [T.H.b2, mul_one, zpow_neg_one]; simp only [mul_assoc]
    _ = Z a b c * Z a b c ^ (-1 : ℤ) * (a * a) := by rw [T.a_X]; simp only [mul_assoc]
    _ = 1 := by rw [T.H.a2, mul_one, zpow_neg_one, mul_inv_cancel]

lemma cu_add (k l : ZMod 3) : cu a b c (k + l) = cu a b c k * cu a b c l := by
  unfold cu
  rw [← pow_add, ZMod.val_add, pow_eq_pow_iff_modEq]
  exact (Nat.mod_modEq _ _).of_dvd (orderOf_dvd_of_pow_eq_one T.gg_cube)

omit T in
lemma cu0 : cu a b c 0 = 1 := by simp [cu]
omit T in
lemma cu1 : cu a b c 1 = gg a b c := by
  unfold cu; rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]
lemma cu2 : cu a b c 2 = Z a b c * a * b := by
  unfold cu; rw [show (2 : ZMod 3).val = 2 from rfl, pow_two, T.gg_sq]

/-- Rotation of the points. -/
lemma gP {w : G} {i : ℤ} (h : (w : G ⧸ D) = P a b c D i) : ((gg a b c * w : G) : G ⧸ D) = R a b c D (1 - i) := by
  have key : ((gg a b c * w : G) : G ⧸ D) = (gg a b c * Z a b c ^ i : G) := by
    rw [P, QuotientGroup.eq] at h
    rw [QuotientGroup.eq]; rwa [show (gg a b c * w)⁻¹ * (gg a b c * Z a b c ^ i) = w⁻¹ * Z a b c ^ i by group]
  have e : gg a b c * Z a b c ^ i = X b c ^ (1 - i) * (b * a) := by
    calc _ = X b c * b * (a * Z a b c ^ i) := by simp only [gg, mul_assoc]
      _ = X b c * (b * X b c ^ i) * a := by rw [T.a_Z]; simp only [mul_assoc]
      _ = _ := by rw [T.b_X, sub_eq_add_neg, zpow_add, zpow_one]; simp only [mul_assoc]
  rw [key, e]; rfl

lemma gQ {w : G} {i : ℤ} (h : (w : G ⧸ D) = Q a b c D i) : ((gg a b c * w : G) : G ⧸ D) = P a b c D i := by
  have key : ((gg a b c * w : G) : G ⧸ D) = (gg a b c * (X b c ^ i * a) : G) := by
    rw [Q, QuotientGroup.eq] at h
    rw [QuotientGroup.eq]
    rwa [show (gg a b c * w)⁻¹ * (gg a b c * (X b c ^ i * a)) = w⁻¹ * (X b c ^ i * a) by group]
  have e : gg a b c * (X b c ^ i * a) = Z a b c ^ i * X b c ^ (1 - i) * b := by
    calc _ = X b c * b * (a * (X b c ^ i * a)) := by simp only [gg, mul_assoc]
      _ = X b c * (b * Z a b c ^ i) := by rw [T.aQ]; simp only [mul_assoc]
      _ = X b c ^ (1 - i) * Z a b c ^ i * b := by
        rw [T.b_Z, sub_eq_add_neg, zpow_add, zpow_one]; simp only [mul_assoc]
      _ = _ := by rw [T.XZ]
  rw [key, e, T.H.pb, T.p0]

lemma gR {w : G} {i : ℤ} (h : (w : G ⧸ D) = R a b c D i) : ((gg a b c * w : G) : G ⧸ D) = Q a b c D (1 - i) := by
  have key : ((gg a b c * w : G) : G ⧸ D) = (gg a b c * (X b c ^ i * (b * a)) : G) := by
    rw [R, QuotientGroup.eq] at h
    rw [QuotientGroup.eq]
    rwa [show (gg a b c * w)⁻¹ * (gg a b c * (X b c ^ i * (b * a))) = w⁻¹ * (X b c ^ i * (b * a)) by group]
  have e : gg a b c * (X b c ^ i * (b * a)) = X b c ^ (1 - i) * a * (X b c ^ i * b) := by
    calc _ = X b c * b * (a * (X b c ^ i * (b * a))) := by simp only [gg, mul_assoc]
      _ = X b c * (b * X b c ^ i) * b * a * X b c ^ i * b := by rw [T.aR]; simp only [mul_assoc]
      _ = X b c ^ (1 - i) * (b * b) * a * X b c ^ i * b := by
        rw [T.b_X, sub_eq_add_neg, zpow_add, zpow_one]; simp only [mul_assoc]
      _ = _ := by rw [T.H.b2, mul_one]; simp only [mul_assoc]
  rw [key, e, QuotientGroup.mk_mul_of_mem _ (D.mul_mem (T.XD i) T.H.b_mem)]; rfl

omit T in
lemma cu_step (k : ZMod 3) (T : Tor a b c r D χ u t) : cu a b c (k + 1) = gg a b c * cu a b c k := by
  rw [add_comm, T.cu_add, cu1]

lemma Uc_step (k : ZMod 3) (s : Bool) :
    Uc a b c (cu a b c) (k + 1) 1 s = gg a b c * Uc a b c (cu a b c) k 1 s := by
  unfold Dense.Uc; rw [cu_step k T]; simp only [mul_assoc]

lemma Uc0t : ((Uc a b c (cu a b c) 0 1 true : G) : G ⧸ D) = Q a b c D u := by
  have h := T.q1 0 0
  rw [zpow_zero, zpow_zero, one_mul, one_mul, zero_add] at h
  rw [← h, Dense.Uc, cu0, one_mul, pow_one, W]; simp only [ite_true, mul_assoc]

lemma Uc0f : ((Uc a b c (cu a b c) 0 1 false : G) : G ⧸ D) = R a b c D (1 - u) := by
  have h := T.r1 0 0
  rw [zpow_zero, zpow_zero, one_mul, one_mul, zero_add, zero_add] at h
  rw [← h, Dense.Uc, cu0, one_mul, pow_one, W]
  simp only [Bool.false_eq_true, ite_false, ← mul_assoc]
  exact T.H.pb _

lemma Uc1t : ((Uc a b c (cu a b c) 1 1 true : G) : G ⧸ D) = P a b c D u := by
  have h := T.Uc_step 0 true
  rw [zero_add] at h
  rw [h]; exact T.gQ T.Uc0t
lemma Uc1f : ((Uc a b c (cu a b c) 1 1 false : G) : G ⧸ D) = Q a b c D u := by
  have h := T.Uc_step 0 false
  rw [zero_add] at h
  rw [h, T.gR T.Uc0f]; congr 1; ring
lemma Uc2t : ((Uc a b c (cu a b c) 2 1 true : G) : G ⧸ D) = R a b c D (1 - u) := by
  have h := T.Uc_step 1 true
  rw [show (1 : ZMod 3) + 1 = 2 from rfl] at h
  rw [h]; exact T.gP T.Uc1t
lemma Uc2f : ((Uc a b c (cu a b c) 2 1 false : G) : G ⧸ D) = P a b c D u := by
  have h := T.Uc_step 1 false
  rw [show (1 : ZMod 3) + 1 = 2 from rfl] at h
  rw [h]; exact T.gQ T.Uc1f

lemma cP0 : ((cu a b c 0 : G) : G ⧸ D) = P a b c D 0 := by rw [cu0, P, zpow_zero]
lemma cP1 : ((cu a b c 1 : G) : G ⧸ D) = R a b c D 1 := by
  rw [cu1, gg, R, zpow_one, mul_assoc]
lemma cP2 : ((cu a b c 2 : G) : G ⧸ D) = Q a b c D 0 := by
  rw [T.cu2, T.H.pb]
  have := T.q0 1 0
  rwa [zpow_one, zpow_zero, mul_one] at this

/-- The cut edges at `P u`. -/
lemma Uc1t_eq : Uc a b c (cu a b c) 1 1 true = Z a b c ^ u * (c * b) := by
  have e : X b c * b * c = c * b := by
    have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
    have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
    rw [mul_assoc, show b * c = (c * b)⁻¹ by rw [mul_inv_rev, h1, h2], X, pow_two, mul_inv_cancel_right]
  calc _ = X b c * b * (a * (c * b * b * a)) := by
        rw [Dense.Uc, cu1, gg, pow_one, W]; simp only [ite_true, mul_assoc]
    _ = X b c * b * (a * X b c ^ u * a) * r := by rw [T.s_ba]; simp only [mul_assoc]
    _ = X b c * (b * Z a b c ^ u) * r := by rw [T.a_X, mul_assoc _ a a, T.H.a2, mul_one]; simp only [mul_assoc]
    _ = X b c * (X b c ^ (-u) * Z a b c ^ u) * b * (X b c ^ (-u) * c) := by
        rw [T.b_Z]; conv_lhs => rw [T.r_eq]
        simp only [mul_assoc]
    _ = X b c * (Z a b c ^ u * X b c ^ (-u)) * (b * X b c ^ (-u)) * c := by rw [T.XZ]; simp only [mul_assoc]
    _ = X b c * Z a b c ^ u * (X b c ^ (-u) * X b c ^ u) * b * c := by rw [T.b_X, neg_neg]; simp only [mul_assoc]
    _ = X b c ^ (1 : ℤ) * Z a b c ^ u * b * c := by
        rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one, zpow_one]
    _ = Z a b c ^ u * (X b c * b * c) := by rw [T.XZ, zpow_one]; simp only [mul_assoc]
    _ = _ := by rw [e]

lemma Uc2f_eq : Uc a b c (cu a b c) 2 1 false = Z a b c ^ u * X b c ^ (-u) * (c * b) := by
  calc _ = Z a b c * a * b * (c * b * a) * b := by
        rw [Dense.Uc, T.cu2, pow_one, W]; simp only [Bool.false_eq_true, ite_false, mul_assoc]
    _ = Z a b c * a * (b * X b c ^ (1 - u)) * b * a * r * b := by rw [T.s_a]; simp only [mul_assoc]
    _ = Z a b c * (a * X b c ^ (-(1 - u))) * (b * b) * a * r * b := by rw [T.b_X]; simp only [mul_assoc]
    _ = Z a b c * Z a b c ^ (-(1 - u)) * (a * a) * r * b := by rw [T.a_X, T.H.b2, mul_one]; simp only [mul_assoc]
    _ = Z a b c ^ u * r * b := by rw [T.H.a2, mul_one, ← zpow_one_add]; congr 3; ring
    _ = _ := by conv_lhs => rw [T.r_eq]
                simp only [mul_assoc]

/-- The two cut edges at a point are `2u` steps apart. -/
lemma Uc_next (k : ZMod 3) :
    Uc a b c (cu a b c) k 1 true = Uc a b c (cu a b c) (k + 1) 1 false * X b c ^ u := by
  have h1 : Uc a b c (cu a b c) 1 1 true = Uc a b c (cu a b c) 2 1 false * X b c ^ u := by
    have h : Commute (c * b) (X b c ^ u) := ((Commute.refl (c * b)).pow_right 2).zpow_right u
    rw [T.Uc1t_eq, T.Uc2f_eq, mul_assoc _ (c * b), h.eq,
      ← mul_assoc _ (X b c ^ u) (c * b), mul_assoc (Z a b c ^ u) (X b c ^ (-u)) (X b c ^ u), ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  have e : ∀ l m s, Uc a b c (cu a b c) (l + m) 1 s = cu a b c l * Uc a b c (cu a b c) m 1 s := fun l m s => by
    unfold Dense.Uc; rw [T.cu_add]; simp only [mul_assoc]
  have e1 : ∀ k : ZMod 3, k = (k + 2) + 1 ∧ k + 1 = (k + 2) + 2 := by decide
  obtain ⟨e2, e3⟩ := e1 k
  have h2 := e (k + 2) 1 true
  have h3 := e (k + 2) 2 false
  rw [← e2] at h2
  rw [← e3] at h3
  rw [h2, h3, h1, mul_assoc]

section
variable (hu : ¬ (t : ℤ) ∣ u) (hu1 : ¬ (t : ℤ) ∣ u - 1)
include hu

lemma Uc_ne (k l : ZMod 3) (s : Bool) :
    ((Uc a b c (cu a b c) k 1 s : G) : G ⧸ D) ≠ (cu a b c l : G) := by
  have q1 : ∀ i j, Q a b c D i ≠ P a b c D j := fun i j => (T.P_ne_Q j i).symm
  have q2 : ∀ i j, R a b c D i ≠ P a b c D j := fun i j => (T.P_ne_R j i).symm
  have q3 : ∀ i j, R a b c D i ≠ Q a b c D j := fun i j => (T.Q_ne_R j i).symm
  have n1 : P a b c D u ≠ P a b c D 0 := fun h => hu (by rw [T.P_eq] at h; simpa using h)
  have n2 : Q a b c D u ≠ Q a b c D 0 := fun h => hu (by rw [T.Q_eq] at h; simpa using h)
  have n3 : R a b c D (1 - u) ≠ R a b c D 1 := fun h => hu (by rw [T.R_eq] at h; simpa using h)
  fin_cases k <;> fin_cases l <;> cases s
  · change ((Uc a b c (cu a b c) 0 1 false : G) : G ⧸ D) ≠ (cu a b c 0 : G); rw [T.Uc0f, T.cP0]; exact q2 _ _
  · change ((Uc a b c (cu a b c) 0 1 true : G) : G ⧸ D) ≠ (cu a b c 0 : G); rw [T.Uc0t, T.cP0]; exact q1 _ _
  · change ((Uc a b c (cu a b c) 0 1 false : G) : G ⧸ D) ≠ (cu a b c 1 : G); rw [T.Uc0f, T.cP1]; exact n3
  · change ((Uc a b c (cu a b c) 0 1 true : G) : G ⧸ D) ≠ (cu a b c 1 : G); rw [T.Uc0t, T.cP1]; exact T.Q_ne_R _ _
  · change ((Uc a b c (cu a b c) 0 1 false : G) : G ⧸ D) ≠ (cu a b c 2 : G); rw [T.Uc0f, T.cP2]; exact q3 _ _
  · change ((Uc a b c (cu a b c) 0 1 true : G) : G ⧸ D) ≠ (cu a b c 2 : G); rw [T.Uc0t, T.cP2]; exact n2
  · change ((Uc a b c (cu a b c) 1 1 false : G) : G ⧸ D) ≠ (cu a b c 0 : G); rw [T.Uc1f, T.cP0]; exact q1 _ _
  · change ((Uc a b c (cu a b c) 1 1 true : G) : G ⧸ D) ≠ (cu a b c 0 : G); rw [T.Uc1t, T.cP0]; exact n1
  · change ((Uc a b c (cu a b c) 1 1 false : G) : G ⧸ D) ≠ (cu a b c 1 : G); rw [T.Uc1f, T.cP1]; exact T.Q_ne_R _ _
  · change ((Uc a b c (cu a b c) 1 1 true : G) : G ⧸ D) ≠ (cu a b c 1 : G); rw [T.Uc1t, T.cP1]; exact T.P_ne_R _ _
  · change ((Uc a b c (cu a b c) 1 1 false : G) : G ⧸ D) ≠ (cu a b c 2 : G); rw [T.Uc1f, T.cP2]; exact n2
  · change ((Uc a b c (cu a b c) 1 1 true : G) : G ⧸ D) ≠ (cu a b c 2 : G); rw [T.Uc1t, T.cP2]; exact T.P_ne_Q _ _
  · change ((Uc a b c (cu a b c) 2 1 false : G) : G ⧸ D) ≠ (cu a b c 0 : G); rw [T.Uc2f, T.cP0]; exact n1
  · change ((Uc a b c (cu a b c) 2 1 true : G) : G ⧸ D) ≠ (cu a b c 0 : G); rw [T.Uc2t, T.cP0]; exact q2 _ _
  · change ((Uc a b c (cu a b c) 2 1 false : G) : G ⧸ D) ≠ (cu a b c 1 : G); rw [T.Uc2f, T.cP1]; exact T.P_ne_R _ _
  · change ((Uc a b c (cu a b c) 2 1 true : G) : G ⧸ D) ≠ (cu a b c 1 : G); rw [T.Uc2t, T.cP1]; exact n3
  · change ((Uc a b c (cu a b c) 2 1 false : G) : G ⧸ D) ≠ (cu a b c 2 : G); rw [T.Uc2f, T.cP2]; exact T.P_ne_Q _ _
  · change ((Uc a b c (cu a b c) 2 1 true : G) : G ⧸ D) ≠ (cu a b c 2 : G); rw [T.Uc2t, T.cP2]; exact q3 _ _

omit hu in
lemma Uct_inj {k l : ZMod 3} (h : ((Uc a b c (cu a b c) k 1 true : G) : G ⧸ D) = Uc a b c (cu a b c) l 1 true) :
    k = l := by
  have q1 : ∀ i j, Q a b c D i ≠ P a b c D j := fun i j => (T.P_ne_Q j i).symm
  have q2 : ∀ i j, R a b c D i ≠ P a b c D j := fun i j => (T.P_ne_R j i).symm
  have q3 : ∀ i j, R a b c D i ≠ Q a b c D j := fun i j => (T.Q_ne_R j i).symm
  have h0 := T.Uc0t
  have h1 := T.Uc1t
  have h2 := T.Uc2t
  rcases z3 k with rfl | rfl | rfl <;>
    rcases z3 l with rfl | rfl | rfl
  · rfl
  · rw [h0, h1] at h; exact absurd h (q1 _ _)
  · rw [h0, h2] at h; exact absurd h (T.Q_ne_R _ _)
  · rw [h0, h1] at h; exact absurd h (T.P_ne_Q _ _)
  · rfl
  · rw [h1, h2] at h; exact absurd h (T.P_ne_R _ _)
  · rw [h2, h0] at h; exact absurd h (q3 _ _)
  · rw [h2, h1] at h; exact absurd h (q2 _ _)
  · rfl

/-- **The 2-factor.** -/
lemma rg : Rg a b c D χ (cu a b c) 2 := by
  have t2 := T.t2
  have hord := T.ord
  have st : ∀ k, cu a b c (k + 1) = cu a b c k * (c * b) ^ 2 * W a b true := fun k => by
    rw [T.cu_add, cu1, gg, W]; simp only [ite_true, X, mul_assoc]
  have B : Bas a b c D χ 3 (cu a b c) (fun _ => 2 - 1) (fun _ => False) := by
    refine ⟨by norm_num, fun k => ?_, fun _ => by omega, fun k _ => ?_, fun k h => h.elim, fun k l h => ?_⟩
    · unfold cu
      rw [map_pow, gg, map_mul, map_mul, X, map_pow, map_mul, T.xa, T.xb, T.xc]; simp
    · rw [st, nxt, W]; simp only [ite_true, mul_assoc]
    · have h0 := T.cP0
      have h1 := T.cP1
      have h2 := T.cP2
      rcases z3 k with rfl | rfl | rfl <;>
        rcases z3 l with rfl | rfl | rfl
      · rfl
      · rw [h0, h1] at h; exact absurd h (T.P_ne_R _ _)
      · rw [h0, h2] at h; exact absurd h (T.P_ne_Q _ _)
      · rw [h0, h1] at h; exact absurd h.symm (T.P_ne_R _ _)
      · rfl
      · rw [h1, h2] at h; exact absurd h.symm (T.Q_ne_R _ _)
      · rw [h0, h2] at h; exact absurd h.symm (T.P_ne_Q _ _)
      · rw [h1, h2] at h; exact absurd h (T.Q_ne_R _ _)
      · rfl
  refine ⟨B, st, le_rfl, even_two, by omega, B, fun _ _ h => h.elim, fun k j h0 hj s l h => ?_⟩
  obtain rfl : j = 1 := by have : j ≤ 1 := hj; omega
  refine T.Uc_ne hu k l s ?_
  rw [← h]
  cases s
  · rw [Dense.Uc, W]; simp only [Bool.false_eq_true, ite_false, nb, ← mul_assoc]; exact T.H.pb _
  · rw [Dense.Uc, W]; simp only [ite_true, nb, ← mul_assoc]

end
end Tor
end ReflAbel
