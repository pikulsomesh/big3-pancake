import EvenFull.Flag
import SmallTurns.Heal
import Dense.RingBand

/-! Groups in which `s² = (cb)²` commutes with `as²a` and the two generate a normal abelian subgroup: the points
fall into three classes, and hexagons are the triples of two Latin squares. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {u : ℤ} {t : ℕ}

/-- The square of the rotation at the first point. -/
def X (b c : G) : G := (c * b) ^ 2

/-- Its conjugate by `a`. -/
def Z (a b c : G) : G := a * (c * b) ^ 2 * a

/-- The setting: `|cb| = 2t`, `r` is a reflection of `D` that commutes with `a`, `c = (cb)²ᵘ r`, and `X`, `Z` commute
with `bZb = X⁻¹Z`. -/
structure Tor (a b c r : G) (D : Subgroup G) (χ : G →* ℤˣ) (u : ℤ) (t : ℕ) : Prop where
  H : Pts a b c D
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  rD : r ∈ D
  ar : a * r = r * a
  rr : r * r = 1
  cr : c = X b c ^ u * r
  com : Commute (X b c) (Z a b c)
  rel : b * Z a b c * b = (X b c)⁻¹ * Z a b c
  free : ∀ y ∈ D, χ y = 1 → a * y * a ∈ D → y = 1
  ord : orderOf (c * b) = 2 * t
  t2 : 2 ≤ t

namespace Tor
variable (T : Tor a b c r D χ u t)
include T

/-! ### Conjugation -/

lemma conj_zpow {g y w : G} (hg : g * g = 1) (h : g * y * g = w) (i : ℤ) : g * y ^ i = w ^ i * g := by
  have e : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg
  have h1 : g * y * g⁻¹ = w := by rw [e, h]
  rw [← h1, _root_.conj_zpow]
  simp [mul_assoc]

lemma bXb : b * X b c * b = (X b c)⁻¹ := by
  have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
  simp only [X, pow_two, mul_inv_rev, h1, h2, mul_assoc]
  rw [T.H.b2, mul_one]

lemma cXc : c * X b c * c = (X b c)⁻¹ := by
  have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
  simp only [X, pow_two, mul_inv_rev, h1, h2, ← mul_assoc]
  rw [T.H.c2, one_mul]

lemma aZa : a * Z a b c * a = X b c := by
  simp only [Z, ← mul_assoc]
  rw [T.H.a2, one_mul, mul_assoc, T.H.a2, mul_one]; rfl

lemma a_X (i : ℤ) : a * X b c ^ i = Z a b c ^ i * a := T.conj_zpow T.H.a2 rfl i
lemma a_Z (i : ℤ) : a * Z a b c ^ i = X b c ^ i * a := T.conj_zpow T.H.a2 T.aZa i
lemma b_X (i : ℤ) : b * X b c ^ i = X b c ^ (-i) * b := by
  rw [T.conj_zpow T.H.b2 T.bXb i, inv_zpow, zpow_neg]
lemma c_X (i : ℤ) : c * X b c ^ i = X b c ^ (-i) * c := by
  rw [T.conj_zpow T.H.c2 T.cXc i, inv_zpow, zpow_neg]
lemma b_Z (i : ℤ) : b * Z a b c ^ i = X b c ^ (-i) * Z a b c ^ i * b := by
  rw [T.conj_zpow T.H.b2 T.rel i, (T.com.inv_left).mul_zpow, inv_zpow, zpow_neg]
lemma XZ (i j : ℤ) : X b c ^ i * Z a b c ^ j = Z a b c ^ j * X b c ^ i := T.com.zpow_zpow i j

lemma r_eq : r = X b c ^ (-u) * c := by
  have h := congrArg (fun w => X b c ^ (-u) * w) T.cr
  rw [show X b c ^ (-u) * c = X b c ^ (-u) * (X b c ^ u * r) from h, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]

lemma c_Z (i : ℤ) : c * Z a b c ^ i = Z a b c ^ (-i) * c := by
  have h1 : r * X b c ^ i = X b c ^ (-i) * r := by
    conv_lhs => rw [T.r_eq]
    conv_rhs => rw [T.r_eq]
    rw [mul_assoc, T.c_X, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_comm]
  have h2 : r * Z a b c ^ i = Z a b c ^ (-i) * r := by
    have h3 : Z a b c ^ i = a * X b c ^ i * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
    have h4 : Z a b c ^ (-i) = a * X b c ^ (-i) * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
    rw [h3, h4, ← mul_assoc, ← mul_assoc, ← T.ar, mul_assoc a r, h1]
    simp only [mul_assoc]; rw [T.ar]
  have h5 : c * Z a b c ^ i = X b c ^ u * (r * Z a b c ^ i) := by rw [← mul_assoc, ← T.cr]
  rw [h5, h2, ← mul_assoc, T.XZ, mul_assoc, ← T.cr]

lemma XD (i : ℤ) : X b c ^ i ∈ D := D.zpow_mem (D.pow_mem (D.mul_mem T.H.c_mem T.H.b_mem) 2) i

lemma chiX (i : ℤ) : χ (X b c ^ i) = 1 := by
  rw [map_zpow, X, map_pow, map_mul, T.xb, T.xc]; simp

lemma ordX : orderOf (X b c) = t := by
  rw [X, orderOf_pow' _ two_ne_zero, T.ord, Nat.gcd_eq_right ⟨t, rfl⟩, Nat.mul_div_cancel_left _ two_pos]

lemma X_one {i : ℤ} : X b c ^ i = 1 ↔ (t : ℤ) ∣ i := by rw [← orderOf_dvd_iff_zpow_eq_one, T.ordX]

lemma Z_mem {i : ℤ} : Z a b c ^ i ∈ D ↔ (t : ℤ) ∣ i := by
  have h3 : Z a b c ^ i = a * X b c ^ i * a := by rw [T.a_X, mul_assoc, T.H.a2, mul_one]
  rw [← T.X_one, h3]
  constructor
  · exact T.free _ (T.XD i) (T.chiX i)
  · intro h; rw [h, mul_one, T.H.a2]; exact D.one_mem

lemma Z_notMem : Z a b c ∉ D := fun h => by
  have := T.Z_mem (i := 1)
  rw [zpow_one] at this
  have h1 := Int.le_of_dvd one_pos (this.1 h)
  have := T.t2
  omega

/-! ### The points -/

/-- The rotation by one step, before `a` and before `ba`. -/
lemma s_a : c * b * a = X b c ^ (1 - u) * (b * a) * r := by
  have h1 : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  have h2 : c⁻¹ = c := inv_eq_of_mul_eq_one_left T.H.c2
  have h3 : r⁻¹ = r := inv_eq_of_mul_eq_one_left T.rr
  have e : c * b = X b c * (b * c) := by
    simp only [X, pow_two]
    rw [show b * c = (c * b)⁻¹ by rw [mul_inv_rev, h1, h2], mul_inv_cancel_right]
  have e2 : c = r * X b c ^ (-u) := by
    have := congrArg (·⁻¹) T.cr
    simp only [mul_inv_rev] at this
    rwa [h2, h3, ← zpow_neg] at this
  calc c * b * a = X b c * (b * c) * a := by rw [← e]
    _ = X b c * b * (r * X b c ^ (-u)) * a := by rw [← e2]; simp only [mul_assoc]
    _ = X b c * b * r * (X b c ^ (-u) * a) := by simp only [mul_assoc]
    _ = X b c * b * r * (a * Z a b c ^ (-u)) := by rw [T.a_Z]
    _ = X b c * b * (r * a) * Z a b c ^ (-u) := by simp only [mul_assoc]
    _ = X b c * b * a * (r * Z a b c ^ (-u)) := by rw [← T.ar]; simp only [mul_assoc]
    _ = X b c * b * a * (Z a b c ^ u * r) := by
        congr 1
        rw [T.r_eq, mul_assoc, T.c_Z, neg_neg, ← mul_assoc, ← mul_assoc, T.XZ]
    _ = X b c * b * (a * Z a b c ^ u) * r := by simp only [mul_assoc]
    _ = X b c * (b * X b c ^ u) * a * r := by rw [T.a_Z]; simp only [mul_assoc]
    _ = X b c ^ (1 - u) * (b * a) * r := by
        rw [T.b_X, sub_eq_add_neg, zpow_add, zpow_one]; simp only [mul_assoc]

lemma s_ba : c * b * b * a = X b c ^ u * a * r := by
  rw [T.H.bb]; conv_lhs => rw [T.cr]
  rw [mul_assoc, ← T.ar, mul_assoc]

omit T in
/-- The three classes of points. -/
def P (a b c : G) (D : Subgroup G) (i : ℤ) : G ⧸ D := (Z a b c ^ i : G)
omit T in
def Q (a b c : G) (D : Subgroup G) (i : ℤ) : G ⧸ D := (X b c ^ i * a : G)
omit T in
def R (a b c : G) (D : Subgroup G) (i : ℤ) : G ⧸ D := (X b c ^ i * (b * a) : G)

lemma p0 (i j : ℤ) : ((Z a b c ^ i * X b c ^ j : G) : G ⧸ D) = P a b c D i :=
  QuotientGroup.mk_mul_of_mem _ (T.XD j)

lemma q0 (i j : ℤ) : ((Z a b c ^ i * X b c ^ j * a : G) : G ⧸ D) = Q a b c D j := by
  rw [← T.XZ, mul_assoc, ← T.a_X, ← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ (T.XD i)

lemma r0' (i j : ℤ) : Z a b c ^ i * X b c ^ j * b * a = X b c ^ (i + j) * (b * a) * X b c ^ i := by
  have h1 : X b c ^ (i + j) * (b * a) * X b c ^ i = X b c ^ (i + j) * b * (a * X b c ^ i) := by simp only [mul_assoc]
  have h2 : X b c ^ (i + j) * b * (Z a b c ^ i * a) = X b c ^ (i + j) * (b * Z a b c ^ i) * a := by simp only [mul_assoc]
  rw [h1, T.a_X, h2, T.b_Z, ← mul_assoc, ← mul_assoc, ← zpow_add, show i + j + -i = j by ring, T.XZ]

lemma r0 (i j : ℤ) : ((Z a b c ^ i * X b c ^ j * b * a : G) : G ⧸ D) = R a b c D (i + j) := by
  rw [T.r0']
  exact QuotientGroup.mk_mul_of_mem _ (T.XD i)

lemma p1 (i j : ℤ) : ((Z a b c ^ i * X b c ^ j * (c * b) : G) : G ⧸ D) = P a b c D i := by
  rw [QuotientGroup.mk_mul_of_mem _ (D.mul_mem T.H.c_mem T.H.b_mem)]; exact T.p0 i j

lemma r1 (i j : ℤ) : ((Z a b c ^ i * X b c ^ j * (c * b) * a : G) : G ⧸ D) = R a b c D (i + j + 1 - u) := by
  rw [mul_assoc, T.s_a, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ T.rD, ← mul_assoc, mul_assoc (Z a b c ^ i), ← zpow_add,
    ← mul_assoc, T.r0]
  congr 1; ring

lemma q1 (i j : ℤ) : ((Z a b c ^ i * X b c ^ j * (c * b) * b * a : G) : G ⧸ D) = Q a b c D (j + u) := by
  rw [show Z a b c ^ i * X b c ^ j * (c * b) * b * a = Z a b c ^ i * X b c ^ j * (c * b * b * a) by simp only [mul_assoc],
    T.s_ba, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ T.rD, ← mul_assoc, mul_assoc (Z a b c ^ i), ← zpow_add, T.q0]

lemma P_eq {i j : ℤ} : P a b c D i = P a b c D j ↔ (t : ℤ) ∣ i - j := by
  rw [P, P, QuotientGroup.eq, ← zpow_neg, ← zpow_add, T.Z_mem, ← dvd_neg]
  congr! 1; ring

lemma Q_eq {i j : ℤ} : Q a b c D i = Q a b c D j ↔ (t : ℤ) ∣ i - j := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left T.H.a2
  rw [Q, Q, QuotientGroup.eq, mul_inv_rev, ia, ← zpow_neg,
    show a * X b c ^ (-i) * (X b c ^ j * a) = a * (X b c ^ (-i) * X b c ^ j) * a by simp only [mul_assoc], ← zpow_add,
    T.a_X, mul_assoc, T.H.a2, mul_one, T.Z_mem, ← dvd_neg]
  congr! 1; ring

lemma R_eq {i j : ℤ} : R a b c D i = R a b c D j ↔ (t : ℤ) ∣ i - j := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left T.H.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left T.H.b2
  rw [R, R, QuotientGroup.eq, mul_inv_rev, mul_inv_rev, ia, ib, ← zpow_neg,
    show a * b * X b c ^ (-i) * (X b c ^ j * (b * a)) = a * (b * (X b c ^ (-i) * X b c ^ j)) * b * a by
      simp only [mul_assoc], ← zpow_add,
    T.b_X, ← mul_assoc, T.a_X]
  rw [show Z a b c ^ (-(-i + j)) * a * b * b * a = Z a b c ^ (-(-i + j)) * (a * (b * b) * a) by simp only [mul_assoc],
    T.H.b2, mul_one, T.H.a2, mul_one, T.Z_mem]
  congr! 1; ring

/-- An element of `D` sends `X` to an element of `D`. -/
lemma conj_mem {d w : G} (hd : d ∈ D) (h : d * X b c = w * d) : w ∈ D := by
  have : w = d * X b c * d⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [this]
  exact D.mul_mem (D.mul_mem hd (by have := T.XD 1; rwa [zpow_one] at this)) (D.inv_mem hd)

lemma P_ne_Q (i j : ℤ) : P a b c D i ≠ Q a b c D j := fun h => by
  rw [P, Q, QuotientGroup.eq, ← zpow_neg, ← mul_assoc] at h
  refine T.Z_notMem (T.conj_mem h ?_)
  have h1 := T.a_X 1
  have h2 := T.XZ j 1
  rw [zpow_one, zpow_one] at h1
  rw [zpow_one] at h2
  have h3 : Z a b c ^ (-i) * Z a b c = Z a b c * Z a b c ^ (-i) := by rw [← zpow_add_one, ← zpow_one_add, add_comm]
  calc _ = Z a b c ^ (-i) * X b c ^ j * (a * X b c) := by simp only [mul_assoc]
    _ = Z a b c ^ (-i) * (X b c ^ j * Z a b c) * a := by rw [h1]; simp only [mul_assoc]
    _ = Z a b c ^ (-i) * Z a b c * X b c ^ j * a := by rw [h2]; simp only [mul_assoc]
    _ = _ := by rw [h3]; simp only [mul_assoc]

lemma P_ne_R (i j : ℤ) : P a b c D i ≠ R a b c D j := fun h => by
  rw [P, R, QuotientGroup.eq, ← zpow_neg] at h
  have h3 : Z a b c ^ (-i) * (X b c ^ j * (b * a)) * X b c =
      ((X b c)⁻¹ * Z a b c) * (Z a b c ^ (-i) * (X b c ^ j * (b * a))) := by
    have h1 := T.a_X 1
    have h2 := T.b_Z 1
    rw [zpow_one, zpow_one] at h1
    rw [zpow_one, zpow_neg, zpow_one] at h2
    have c1 : Commute (Z a b c ^ (-i) * X b c ^ j) ((X b c)⁻¹ * Z a b c) := by
      have k := T.com
      have k1 := ((Commute.refl (Z a b c)).zpow_left (-i)).mul_left (k.zpow_left j)
      have k2 := (k.symm.zpow_left (-i)).mul_left ((Commute.refl (X b c)).zpow_left j)
      exact k2.inv_right.mul_right k1
    calc _ = Z a b c ^ (-i) * X b c ^ j * (b * (a * X b c)) := by simp only [mul_assoc]
      _ = Z a b c ^ (-i) * X b c ^ j * (b * Z a b c * a) := by rw [h1]; simp only [mul_assoc]
      _ = Z a b c ^ (-i) * X b c ^ j * ((X b c)⁻¹ * Z a b c) * (b * a) := by rw [h2]; simp only [mul_assoc]
      _ = _ := by rw [c1.eq]; simp only [mul_assoc]
  have h4 := T.conj_mem h h3
  refine T.Z_notMem ?_
  have := D.mul_mem (T.XD 1) h4
  rwa [zpow_one, mul_inv_cancel_left] at this

/-- Left multiplication by `a` and `b`. -/
lemma smul_a {x y : G} : ((a * x : G) : G ⧸ D) = (a * y : G) ↔ (x : G ⧸ D) = y := by
  rw [QuotientGroup.eq, QuotientGroup.eq]; congr! 1; group

lemma aQ (i : ℤ) : a * (X b c ^ i * a) = Z a b c ^ i := by rw [← mul_assoc, T.a_X, mul_assoc, T.H.a2, mul_one]
lemma aP (i : ℤ) : a * Z a b c ^ i = X b c ^ i * a := T.a_Z i
lemma aR (i : ℤ) : a * (X b c ^ i * (b * a)) = X b c ^ i * (b * a) * X b c ^ i * b := by
  have h := T.r0' i 0
  rw [zpow_zero, mul_one, add_zero] at h
  rw [← h, ← mul_assoc, T.a_X]
  have := T.H.braid
  rw [mul_assoc, show a * (b * a) = b * a * b by rw [← mul_assoc]; exact this]
  simp only [mul_assoc]

lemma Q_ne_R (i j : ℤ) : Q a b c D i ≠ R a b c D j := fun h => by
  rw [Q, R, ← T.smul_a, T.aQ, T.aR, T.H.pb, QuotientGroup.mk_mul_of_mem _ (T.XD j)] at h
  exact T.P_ne_R _ _ h

/-- Every point is in one of the classes. -/
lemma cover (g : G) : ∃ i, (g : G ⧸ D) = P a b c D i ∨ (g : G ⧸ D) = Q a b c D i ∨ (g : G ⧸ D) = R a b c D i := by
  have hg : g ∈ Subgroup.closure {a, b, c} := by rw [T.H.gen]; trivial
  have step : ∀ x ∈ ({a, b, c} : Set G), ∀ g : G,
      (∃ i, (g : G ⧸ D) = P a b c D i ∨ (g : G ⧸ D) = Q a b c D i ∨ (g : G ⧸ D) = R a b c D i) →
      ∃ i, ((x * g : G) : G ⧸ D) = P a b c D i ∨ ((x * g : G) : G ⧸ D) = Q a b c D i ∨
        ((x * g : G) : G ⧸ D) = R a b c D i := by
    intro x hx g hg
    have key : ∀ {w : G}, (g : G ⧸ D) = (w : G) → ((x * g : G) : G ⧸ D) = (x * w : G) := fun {w} h => by
      rw [QuotientGroup.eq] at h ⊢
      rwa [show (x * g)⁻¹ * (x * w) = g⁻¹ * w by group]
    obtain ⟨i, hg⟩ := hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> rcases hg with hg | hg | hg <;> have h := key hg
    · exact ⟨i, Or.inr (Or.inl (by rw [h, T.aP]; rfl))⟩
    · exact ⟨i, Or.inl (by rw [h, T.aQ]; rfl)⟩
    · exact ⟨i, Or.inr (Or.inr (by rw [h, T.aR, T.H.pb, QuotientGroup.mk_mul_of_mem _ (T.XD i)]; rfl))⟩
    · refine ⟨i, Or.inl ?_⟩
      rw [h, T.b_Z, T.H.pb, T.XZ]; exact T.p0 i _
    · refine ⟨-i, Or.inr (Or.inr ?_)⟩
      rw [h, ← mul_assoc, T.b_X, mul_assoc]; rfl
    · refine ⟨-i, Or.inr (Or.inl ?_)⟩
      rw [h, ← mul_assoc, T.b_X, mul_assoc, ← mul_assoc x x, T.H.b2, one_mul]; rfl
    · refine ⟨-i, Or.inl ?_⟩
      rw [h, T.c_Z, QuotientGroup.mk_mul_of_mem _ T.H.c_mem]; rfl
    · refine ⟨-i + u, Or.inr (Or.inl ?_)⟩
      rw [h, ← mul_assoc, T.c_X]
      have := T.q1 0 (-i)
      rw [zpow_zero, one_mul] at this
      rw [← this]; congr 1
      simp only [mul_assoc]; rw [← mul_assoc b b, T.H.b2, one_mul]
    · refine ⟨-i + 1 - u, Or.inr (Or.inr ?_)⟩
      rw [h, ← mul_assoc, T.c_X]
      have := T.r1 0 (-i)
      rw [zpow_zero, one_mul, zero_add] at this
      rw [← this]; congr 1
      simp only [mul_assoc]
  refine Subgroup.closure_induction_left (p := fun (g : G) _ => ∃ i, (g : G ⧸ D) = P a b c D i ∨
    (g : G ⧸ D) = Q a b c D i ∨ (g : G ⧸ D) = R a b c D i) ⟨0, Or.inl (by rw [P, zpow_zero])⟩ (fun x hx y _ h => step x hx y h)
    (fun x hx y _ h => ?_) hg
  have : x⁻¹ = x := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    exacts [inv_eq_of_mul_eq_one_left T.H.a2, inv_eq_of_mul_eq_one_left T.H.b2, inv_eq_of_mul_eq_one_left T.H.c2]
  rw [this]; exact step x hx y h

end Tor
end ReflAbel
