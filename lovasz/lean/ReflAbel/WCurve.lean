import ReflAbel.WAlg
import ReflAbel.WCyc

/-! The curve of length `3o` in the general case. -/

namespace ReflAbelW

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open ReflAbel (X Z gg)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {u : ℤ} {t o : ℕ}

/-- The curve. -/
def cu (a b c : G) (o : ℕ) (k : ZMod (3 * o)) : G := gg a b c ^ k.val

/-- The residues. -/
lemma zz (o : ℕ) [NeZero (3 * o)] (k : ZMod (3 * o)) : ∃ l : ℤ, k = ((3 * l : ℤ) : ZMod (3 * o)) ∨
    k = ((3 * l + 1 : ℤ) : ZMod (3 * o)) ∨ k = ((3 * l + 2 : ℤ) : ZMod (3 * o)) := by
  have h : k = ((k.val : ℤ) : ZMod (3 * o)) := by simp
  refine ⟨k.val / 3, ?_⟩
  have h1 : (k.val : ℤ) % 3 = 0 ∨ (k.val : ℤ) % 3 = 1 ∨ (k.val : ℤ) % 3 = 2 := by omega
  rcases h1 with h1 | h1 | h1
  · left; conv_lhs => rw [h]
    congr 1; omega
  · right; left; conv_lhs => rw [h]
    congr 1; omega
  · right; right; conv_lhs => rw [h]
    congr 1; omega

lemma z_eq {o : ℕ} {x y : ℤ} : ((x : ℤ) : ZMod (3 * o)) = y ↔ (3 * o : ℤ) ∣ x - y := by
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; rfl

namespace Tor
variable (T : Tor a b c r D χ u t o) [NeZero (3 * o)]
include T

lemma gg_sq : gg a b c ^ 2 = om a b c * Z a b c * a * b := by
  have h1 := T.a_X 1
  have h2 := T.b_Z 1
  rw [zpow_one, zpow_one] at h1
  rw [zpow_one, zpow_neg, zpow_one, zpow_one] at h2
  calc _ = X b c * b * (a * X b c) * b * a := by rw [pow_two]; simp only [gg, mul_assoc]
    _ = X b c * (b * Z a b c) * (a * b * a) := by rw [h1]; simp only [mul_assoc]
    _ = X b c * (X b c)⁻¹ * om a b c * Z a b c * b * (b * a * b) := by rw [h2, T.H.braid]; simp only [mul_assoc]
    _ = om a b c * Z a b c * (b * b) * a * b := by rw [mul_inv_cancel, one_mul]; simp only [mul_assoc]
    _ = _ := by rw [T.H.b2, mul_one]

lemma gg_L : gg a b c ^ (3 * o) = 1 := by
  rw [pow_mul, ← om, ← T.ow, pow_orderOf_eq_one]

lemma cuz (z : ℤ) : cu a b c o (z : ZMod (3 * o)) = gg a b c ^ z := by
  unfold cu
  have h : z % ((3 * o : ℕ) : ℤ) = z - ((3 * o : ℕ) : ℤ) * (z / ((3 * o : ℕ) : ℤ)) := by
    have := Int.emod_add_mul_ediv z ((3 * o : ℕ) : ℤ); linarith
  rw [← zpow_natCast, ZMod.val_intCast, h, zpow_sub, zpow_mul, zpow_natCast, T.gg_L, one_zpow, inv_one, mul_one]

lemma cu_add (k l : ZMod (3 * o)) : cu a b c o (k + l) = cu a b c o k * cu a b c o l := by
  have h : ∀ k : ZMod (3 * o), k = ((k.val : ℤ) : ZMod (3 * o)) := fun k => by simp
  rw [h k, h l, ← Int.cast_add, T.cuz, T.cuz, T.cuz, zpow_add]

lemma cu0 : cu a b c o 0 = 1 := by
  have := T.cuz 0; rwa [Int.cast_zero, zpow_zero] at this
lemma cu1 : cu a b c o 1 = gg a b c := by
  have := T.cuz 1; rwa [Int.cast_one, zpow_one] at this

/-- The height. -/
lemma cu3 (l m : ℤ) : cu a b c o ((3 * l + m : ℤ) : ZMod (3 * o)) = om a b c ^ l * gg a b c ^ m := by
  have h : gg a b c ^ (3 : ℤ) = om a b c := by rw [om]; norm_cast
  rw [T.cuz, zpow_add, zpow_mul, h]

/-- Rotation of the points. -/
lemma gP {w : G} {i h : ℤ} (e : (w : G ⧸ D) = P a b c D i h) : ((gg a b c * w : G) : G ⧸ D) = R a b c D (1 - i) h := by
  have hX := T.Xw 1 h
  rw [zpow_one] at hX
  rw [act (g := gg a b c) e, show gg a b c * (om a b c ^ h * Z a b c ^ i) = X b c * (b * (a * (om a b c ^ h * Z a b c ^ i))) by
    simp only [gg, mul_assoc], T.aP, T.bQ, neg_neg, R, sub_eq_add_neg, zpow_add, zpow_one, ← mul_assoc, hX]
  simp only [mul_assoc]

lemma XP (i h : ℤ) : ((X b c * (om a b c ^ h * Z a b c ^ i) : G) : G ⧸ D) = P a b c D i h := by
  have h1 := T.Xw 1 h
  have h2 := T.XZ 1 i
  rw [zpow_one] at h1 h2
  rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
  have := T.XD 1
  rw [zpow_one] at this
  exact QuotientGroup.mk_mul_of_mem _ this

lemma gQ {w : G} {i h : ℤ} (e : (w : G ⧸ D) = Q a b c D i h) : ((gg a b c * w : G) : G ⧸ D) = P a b c D i (i + h) := by
  rw [act (g := gg a b c) e, show gg a b c * (om a b c ^ h * (X b c ^ i * a)) = X b c * (b * (a * (om a b c ^ h * (X b c ^ i * a)))) by
    simp only [gg, mul_assoc], T.aQ, act (g := X b c) (T.bP i (-h)), T.XP]
  congr 1; ring

lemma gR {w : G} {i h : ℤ} (e : (w : G ⧸ D) = R a b c D i h) :
    ((gg a b c * w : G) : G ⧸ D) = Q a b c D (1 - i) (h + i) := by
  have hX := T.Xw 1 (h + i)
  rw [zpow_one] at hX
  rw [act (g := gg a b c) e, show gg a b c * (om a b c ^ h * (X b c ^ i * (b * a))) =
    X b c * b * (a * (om a b c ^ h * (X b c ^ i * (b * a)))) by simp only [gg, mul_assoc], act (g := X b c * b) (T.aR i h),
    mul_assoc, T.bR, show -(-h - i) = h + i by ring, Q, sub_eq_add_neg, zpow_add _ 1, zpow_one, ← mul_assoc, hX]
  simp only [mul_assoc]

lemma wP {w : G} {i h : ℤ} (l : ℤ) (e : (w : G ⧸ D) = P a b c D i h) : ((om a b c ^ l * w : G) : G ⧸ D) = P a b c D i (l + h) := by
  rw [act (g := om a b c ^ l) e, P, zpow_add, mul_assoc]
lemma wQ {w : G} {i h : ℤ} (l : ℤ) (e : (w : G ⧸ D) = Q a b c D i h) : ((om a b c ^ l * w : G) : G ⧸ D) = Q a b c D i (l + h) := by
  rw [act (g := om a b c ^ l) e, Q, zpow_add, mul_assoc]
lemma wR {w : G} {i h : ℤ} (l : ℤ) (e : (w : G ⧸ D) = R a b c D i h) : ((om a b c ^ l * w : G) : G ⧸ D) = R a b c D i (l + h) := by
  rw [act (g := om a b c ^ l) e, R, zpow_add, mul_assoc]

/-- The points of the curve. -/
lemma cP0 (l : ℤ) : ((cu a b c o ((3 * l : ℤ) : ZMod (3 * o)) : G) : G ⧸ D) = P a b c D 0 l := by
  have h := T.cu3 l 0
  rw [add_zero, zpow_zero, mul_one] at h
  rw [h, P, zpow_zero, mul_one]
lemma cP1 (l : ℤ) : ((cu a b c o ((3 * l + 1 : ℤ) : ZMod (3 * o)) : G) : G ⧸ D) = R a b c D 1 l := by
  rw [T.cu3, R, zpow_one, zpow_one, gg, mul_assoc (X b c)]
lemma cP2 (l : ℤ) : ((cu a b c o ((3 * l + 2 : ℤ) : ZMod (3 * o)) : G) : G ⧸ D) = Q a b c D 0 (l + 1) := by
  rw [T.cu3]
  refine T.wQ l ?_
  have h1 : ((gg a b c : G) : G ⧸ D) = R a b c D 1 0 := by
    rw [R, zpow_one, zpow_zero, one_mul, gg, mul_assoc]
  have h2 := T.gR h1
  rw [show gg a b c ^ (2 : ℤ) = gg a b c * gg a b c from zpow_two _, h2]
  congr 1

lemma Uc_add (l m : ZMod (3 * o)) (s : Bool) :
    Uc a b c (cu a b c o) (l + m) 1 s = cu a b c o l * Uc a b c (cu a b c o) m 1 s := by
  unfold Uc; rw [T.cu_add]; simp only [mul_assoc]

lemma Uc_step (z : ℤ) (s : Bool) :
    Uc a b c (cu a b c o) ((z + 1 : ℤ) : ZMod (3 * o)) 1 s = gg a b c * Uc a b c (cu a b c o) (z : ZMod (3 * o)) 1 s := by
  rw [add_comm, Int.cast_add, T.Uc_add, Int.cast_one, T.cu1]

lemma Uc_h (l m : ℤ) (s : Bool) : Uc a b c (cu a b c o) ((3 * l + m : ℤ) : ZMod (3 * o)) 1 s =
    om a b c ^ l * Uc a b c (cu a b c o) (m : ZMod (3 * o)) 1 s := by
  have h := T.cu3 l 0
  rw [add_zero, zpow_zero, mul_one] at h
  rw [Int.cast_add, T.Uc_add, h]

lemma v0t : ((Uc a b c (cu a b c o) ((0 : ℤ) : ZMod (3 * o)) 1 true : G) : G ⧸ D) = Q a b c D u 0 := by
  rw [Uc, Int.cast_zero, T.cu0, one_mul, pow_one, W]; simp only [ite_true]
  rw [show c * b * (b * a) = c * (b * b) * a by simp only [mul_assoc], T.H.b2, mul_one, T.e_ca, QuotientGroup.mk_mul_of_mem _ T.rD,
    Q, zpow_zero, one_mul]
lemma v0f : ((Uc a b c (cu a b c o) ((0 : ℤ) : ZMod (3 * o)) 1 false : G) : G ⧸ D) = R a b c D (1 - u) 0 := by
  rw [Uc, Int.cast_zero, T.cu0, one_mul, pow_one, W]; simp only [Bool.false_eq_true, ite_false]
  rw [← mul_assoc, T.H.pb, T.e_cba, QuotientGroup.mk_mul_of_mem _ T.rD, R, zpow_zero, one_mul]

lemma U0t (l : ℤ) : ((Uc a b c (cu a b c o) ((3 * l : ℤ) : ZMod (3 * o)) 1 true : G) : G ⧸ D) = Q a b c D u l := by
  have h := T.Uc_h l 0 true
  rw [add_zero] at h
  rw [h, T.wQ l T.v0t, add_zero]
lemma U0f (l : ℤ) : ((Uc a b c (cu a b c o) ((3 * l : ℤ) : ZMod (3 * o)) 1 false : G) : G ⧸ D) = R a b c D (1 - u) l := by
  have h := T.Uc_h l 0 false
  rw [add_zero] at h
  rw [h, T.wR l T.v0f, add_zero]
lemma v1t : ((Uc a b c (cu a b c o) ((1 : ℤ) : ZMod (3 * o)) 1 true : G) : G ⧸ D) = P a b c D u u := by
  have h := T.Uc_step 0 true
  rw [zero_add] at h
  rw [h, T.gQ T.v0t, add_zero]
lemma v1f : ((Uc a b c (cu a b c o) ((1 : ℤ) : ZMod (3 * o)) 1 false : G) : G ⧸ D) = Q a b c D u (1 - u) := by
  have h := T.Uc_step 0 false
  rw [zero_add] at h
  rw [h, T.gR T.v0f]; congr 1 <;> ring
lemma U1t (l : ℤ) : ((Uc a b c (cu a b c o) ((3 * l + 1 : ℤ) : ZMod (3 * o)) 1 true : G) : G ⧸ D) = P a b c D u (l + u) := by
  rw [T.Uc_h, T.wP l T.v1t]
lemma U1f (l : ℤ) : ((Uc a b c (cu a b c o) ((3 * l + 1 : ℤ) : ZMod (3 * o)) 1 false : G) : G ⧸ D) = Q a b c D u (l + (1 - u)) := by
  rw [T.Uc_h, T.wQ l T.v1f]
lemma U2t (l : ℤ) : ((Uc a b c (cu a b c o) ((3 * l + 2 : ℤ) : ZMod (3 * o)) 1 true : G) : G ⧸ D) = R a b c D (1 - u) (l + u) := by
  rw [T.Uc_h]
  have h := T.Uc_step 1 true
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at h
  rw [h]
  exact T.wR l (T.gP T.v1t)
lemma U2f (l : ℤ) : ((Uc a b c (cu a b c o) ((3 * l + 2 : ℤ) : ZMod (3 * o)) 1 false : G) : G ⧸ D) = P a b c D u (l + 1) := by
  rw [T.Uc_h]
  have h := T.Uc_step 1 false
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at h
  rw [h]
  have := T.wP l (T.gQ T.v1f)
  rw [this]; congr 1; ring

/-- The cut edges at the points `P u`. -/
lemma Uc1t_eq (l : ℤ) : Uc a b c (cu a b c o) ((3 * l + 1 : ℤ) : ZMod (3 * o)) 1 true = om a b c ^ (l + u) * (Z a b c ^ u * (c * b)) := by
  have e : X b c * b * c = c * b := by
    have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
    have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
    rw [mul_assoc, show b * c = (c * b)⁻¹ by rw [mul_inv_rev, h1, h2], X, pow_two, mul_inv_cancel_right]
  have hX := fun i => T.Xw 1 i
  have hZ := fun i => T.XZ 1 i
  rw [zpow_one] at hX hZ
  rw [T.Uc_h, zpow_add, mul_assoc]; congr 1
  calc _ = X b c * b * (a * (c * (b * b) * a)) := by
        rw [Uc, Int.cast_one, T.cu1, gg, pow_one, W]; simp only [ite_true, mul_assoc]
    _ = X b c * b * (a * X b c ^ u) * a * r := by rw [T.H.b2, mul_one, T.e_ca]; simp only [mul_assoc]
    _ = X b c * (b * Z a b c ^ u) * r := by
        rw [T.a_X]; simp only [mul_assoc]; rw [← mul_assoc a a, T.H.a2, one_mul]
    _ = X b c * (X b c ^ (-u) * om a b c ^ u * Z a b c ^ u * b) * (X b c ^ (-u) * c) := by
        rw [T.b_Z]; conv_lhs => rw [T.r_eq]
    _ = X b c * (om a b c ^ u * (Z a b c ^ u * X b c ^ (-u))) * (b * X b c ^ (-u)) * c := by
        rw [T.Xw, mul_assoc (om a b c ^ u), T.XZ]; simp only [mul_assoc]
    _ = X b c * om a b c ^ u * Z a b c ^ u * (X b c ^ (-u) * X b c ^ u) * b * c := by rw [T.b_X, neg_neg]; simp only [mul_assoc]
    _ = X b c * om a b c ^ u * Z a b c ^ u * b * c := by rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    _ = om a b c ^ u * (Z a b c ^ u * (X b c * b * c)) := by rw [hX, mul_assoc (om a b c ^ u), hZ]; simp only [mul_assoc]
    _ = _ := by rw [e]

lemma Uc2f_eq (l : ℤ) : Uc a b c (cu a b c o) ((3 * l + 2 : ℤ) : ZMod (3 * o)) 1 false =
    om a b c ^ (l + 1) * (Z a b c ^ u * X b c ^ (-u) * (c * b)) := by
  rw [T.Uc_h, zpow_add, mul_assoc, zpow_one]; congr 1
  have h2 : cu a b c o ((2 : ℤ) : ZMod (3 * o)) = om a b c * Z a b c * a * b := by
    rw [T.cuz, ← T.gg_sq]; norm_cast
  calc _ = om a b c * Z a b c * a * b * (c * b * a) * b := by
        rw [Uc, h2, pow_one, W]; simp only [Bool.false_eq_true, ite_false, mul_assoc]
    _ = om a b c * Z a b c * a * (b * X b c ^ (1 - u)) * b * a * r * b := by rw [T.e_cba]; simp only [mul_assoc]
    _ = om a b c * Z a b c * (a * X b c ^ (-(1 - u))) * (b * b) * a * r * b := by rw [T.b_X]; simp only [mul_assoc]
    _ = om a b c * (Z a b c * Z a b c ^ (-(1 - u))) * (a * a) * r * b := by rw [T.a_X, T.H.b2, mul_one]; simp only [mul_assoc]
    _ = om a b c * Z a b c ^ u * r * b := by rw [T.H.a2, mul_one, ← zpow_one_add]; congr 4; ring
    _ = _ := by conv_lhs => rw [T.r_eq]
                simp only [mul_assoc]

/-- The two cut edges at a point are `2u` steps apart. -/
lemma Uc_next (k : ZMod (3 * o)) : Uc a b c (cu a b c o) k 1 true =
    Uc a b c (cu a b c o) (k + ((3 * u - 2 : ℤ) : ZMod (3 * o))) 1 false * X b c ^ u := by
  have h1 : Uc a b c (cu a b c o) ((1 : ℤ) : ZMod (3 * o)) 1 true =
      Uc a b c (cu a b c o) ((1 + (3 * u - 2) : ℤ) : ZMod (3 * o)) 1 false * X b c ^ u := by
    have h : Commute (c * b) (X b c ^ u) := ((Commute.refl (c * b)).pow_right 2).zpow_right u
    have h3 := T.Uc1t_eq 0
    have h4 := T.Uc2f_eq (u - 1)
    rw [mul_zero, zero_add, zero_add] at h3
    rw [show 3 * (u - 1) + 2 = 1 + (3 * u - 2) by ring, sub_add_cancel] at h4
    rw [h3, h4]
    simp only [mul_assoc]; congr 2
    rw [← mul_assoc c b, h.eq, ← mul_assoc (X b c ^ (-u)), ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have e : k = (k - 1) + ((1 : ℤ) : ZMod (3 * o)) := by rw [Int.cast_one, sub_add_cancel]
  have e' : k + ((3 * u - 2 : ℤ) : ZMod (3 * o)) = (k - 1) + ((1 + (3 * u - 2) : ℤ) : ZMod (3 * o)) := by
    rw [Int.cast_add 1 (3 * u - 2), Int.cast_one, ← add_assoc, sub_add_cancel]
  rw [e']
  conv_lhs => rw [e]
  rw [T.Uc_add, T.Uc_add, h1, mul_assoc]

section
variable (hu : ¬ (t : ℤ) ∣ u)
include hu

lemma Uc_ne (k l : ZMod (3 * o)) (s : Bool) :
    ((Uc a b c (cu a b c o) k 1 s : G) : G ⧸ D) ≠ (cu a b c o l : G) := by
  have q1 : ∀ i j h h', Q a b c D i h ≠ P a b c D j h' := fun i j h h' => (T.P_ne_Q j i h' h).symm
  have q2 : ∀ i j h h', R a b c D i h ≠ P a b c D j h' := fun i j h h' => (T.P_ne_R j i h' h).symm
  have q3 : ∀ i j h h', R a b c D i h ≠ Q a b c D j h' := fun i j h h' => (T.Q_ne_R j i h' h).symm
  have q4 := T.P_ne_Q
  have q5 := T.P_ne_R
  have q6 := T.Q_ne_R
  have n1 : ∀ h h', P a b c D u h ≠ P a b c D 0 h' := fun h h' e => hu (by have := (T.P_eq.1 e).1; simpa using this)
  have n2 : ∀ h h', Q a b c D u h ≠ Q a b c D 0 h' := fun h h' e => hu (by have := (T.Q_eq.1 e).1; simpa using this)
  have n3 : ∀ h h', R a b c D (1 - u) h ≠ R a b c D 1 h' := fun h h' e => hu (by have := (T.R_eq.1 e).1; simpa using this)
  obtain ⟨m, rfl | rfl | rfl⟩ := zz o k <;> obtain ⟨n, rfl | rfl | rfl⟩ := zz o l <;> cases s <;>
    simp only [T.cP0, T.cP1, T.cP2, T.U0t, T.U0f, T.U1t, T.U1f, T.U2t, T.U2f] <;>
    first
      | exact q1 _ _ _ _
      | exact q2 _ _ _ _
      | exact q3 _ _ _ _
      | exact q4 _ _ _ _
      | exact q5 _ _ _ _
      | exact q6 _ _ _ _
      | exact n1 _ _
      | exact n2 _ _
      | exact n3 _ _

omit hu in
lemma lift3 {l l' : ℤ} (m : ℤ) (h : (o : ℤ) ∣ l - l') : ((3 * l + m : ℤ) : ZMod (3 * o)) = ((3 * l' + m : ℤ) : ZMod (3 * o)) := by
  rw [z_eq, show 3 * l + m - (3 * l' + m) = 3 * (l - l') by ring]
  exact mul_dvd_mul_left 3 h

omit hu in
lemma Uct_inj {k l : ZMod (3 * o)} (e : ((Uc a b c (cu a b c o) k 1 true : G) : G ⧸ D) = Uc a b c (cu a b c o) l 1 true) :
    k = l := by
  obtain ⟨m, rfl | rfl | rfl⟩ := zz o k <;> obtain ⟨n, rfl | rfl | rfl⟩ := zz o l <;>
    simp only [T.U0t, T.U1t, T.U2t] at e
  · have := T.lift3 0 (T.Q_eq.1 e).2; rwa [add_zero, add_zero] at this
  · exact (T.P_ne_Q _ _ _ _ e.symm).elim
  · exact (T.Q_ne_R _ _ _ _ e).elim
  · exact (T.P_ne_Q _ _ _ _ e).elim
  · exact T.lift3 1 (by have := (T.P_eq.1 e).2; rwa [add_sub_add_right_eq_sub] at this)
  · exact (T.P_ne_R _ _ _ _ e).elim
  · exact (T.Q_ne_R _ _ _ _ e.symm).elim
  · exact (T.P_ne_R _ _ _ _ e.symm).elim
  · exact T.lift3 2 (by have := (T.R_eq.1 e).2; rwa [add_sub_add_right_eq_sub] at this)

/-- **The 2-factor.** -/
lemma rg : Rg a b c D χ (cu a b c o) 2 := by
  have t2 := T.t2
  have hord := T.ord
  have st : ∀ k, cu a b c o (k + 1) = cu a b c o k * (c * b) ^ 2 * W a b true := fun k => by
    rw [T.cu_add, T.cu1, gg, W]; simp only [ite_true, X, mul_assoc]
  have B : Bas a b c D χ (3 * o) (cu a b c o) (fun _ => 2 - 1) (fun _ => False) := by
    refine ⟨Nat.pos_of_ne_zero (NeZero.ne _), fun k => ?_, fun _ => by omega, fun k _ => ?_, fun k h => h.elim, fun k l e => ?_⟩
    · unfold cu
      have h := T.chiX 1
      rw [zpow_one] at h
      rw [map_pow, gg, map_mul, map_mul, h, T.xa, T.xb]; simp
    · rw [st, nxt, W]; simp only [ite_true, mul_assoc]
    · obtain ⟨m, rfl | rfl | rfl⟩ := zz o k <;> obtain ⟨n, rfl | rfl | rfl⟩ := zz o l <;>
        simp only [T.cP0, T.cP1, T.cP2] at e
      · have := T.lift3 0 (T.P_eq.1 e).2; rwa [add_zero, add_zero] at this
      · exact (T.P_ne_R _ _ _ _ e).elim
      · exact (T.P_ne_Q _ _ _ _ e).elim
      · exact (T.P_ne_R _ _ _ _ e.symm).elim
      · exact T.lift3 1 (T.R_eq.1 e).2
      · exact (T.Q_ne_R _ _ _ _ e.symm).elim
      · exact (T.P_ne_Q _ _ _ _ e.symm).elim
      · exact (T.Q_ne_R _ _ _ _ e).elim
      · exact T.lift3 2 (by have := (T.Q_eq.1 e).2; rwa [add_sub_add_right_eq_sub] at this)
  refine ⟨B, st, le_rfl, even_two, by omega, (by decide : Odd 3).mul T.odd, B, fun _ _ h => h.elim, fun k j h0 hj s l h => ?_⟩
  obtain rfl : j = 1 := by have : j ≤ 1 := hj; omega
  refine T.Uc_ne hu k l s ?_
  rw [← h]
  cases s
  · rw [Uc, W]; simp only [Bool.false_eq_true, ite_false, nb, ← mul_assoc]; exact T.H.pb _
  · rw [Uc, W]; simp only [ite_true, nb, ← mul_assoc]

end
end Tor
end ReflAbelW
