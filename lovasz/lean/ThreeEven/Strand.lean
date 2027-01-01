import ThreeEven.Cycle

/-! Functions for a factor `k` along the points (`THREE_ORDERS.md`, section 8). The rotation is `s = cb`, `ν = s²ⁿ`, and
`r = sⁿb` is the reflection of the overlap, `ara = brb`. -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase Explode EvenOverlap
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- At `x` the pair of the pattern is `{x, xb}`. -/
def Pl (a b : G) (D : Subgroup G) (st : G → Fin 3) (x : G) : Prop :=
  ((1 : G) : G ⧸ D) ∉ tri a b D x ∧ st x = 2

/-- The vertices of a hexagon. -/
def Six (a b h : G) : Prop := h = 1 ∨ h = a ∨ h = b ∨ h = a * b ∨ h = b * a ∨ h = a * b * a

section
variable (H : Pts a b c D) {n : ℤ} (R : Ref a b c D n)
include H

lemma Six.mul_a {h : G} (hh : Six a b h) : Six a b (h * a) := by
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (one_mul a))
  · exact Or.inl H.a2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inr (Or.inl (H.aa b)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (H.aa _))))

lemma Six.mul_b {h : G} (hh : Six a b h) : Six a b (h * b) := by
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (one_mul b)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl H.b2
  · exact Or.inr (Or.inl (H.bb a))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr H.braid.symm))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [H.braid, H.bb]

lemma cs (j : ℤ) : c * (c * b) ^ j = (c * b) ^ (-j) * c := by
  have h := bs H (1 - j)
  have h1 := sc H (j)
  calc c * (c * b) ^ j = c * ((c * b) ^ (j - 1) * (c * b)) := by rw [← zpow_add_one, sub_add_cancel]
    _ = c * ((c * b) ^ (j - 1) * c) * b := by simp only [mul_assoc]
    _ = c * ((c * b) ^ j * b) * b := by rw [← h1]
    _ = c * (c * b) ^ j := by rw [mul_assoc, mul_assoc _ b b, H.b2, mul_one]
    _ = (c * b) ^ (-j) * c := by
      have h2 : c * (c * b) ^ j * c⁻¹ = (c * (c * b) * c⁻¹) ^ j := (conj_zpow).symm
      have h3 : c * (c * b) * c⁻¹ = (c * b)⁻¹ := by
        rw [mul_inv_rev, ib H, ic H, ← mul_assoc, H.c2, one_mul]
      rw [h3, inv_zpow'] at h2
      rw [← h2, inv_mul_cancel_right]

include R

lemma as {j : ℤ} (hj : 2 * n ∣ j) : a * (c * b) ^ j = (c * b) ^ (-j) * a := by
  rw [← a_rot H R hj, mul_assoc _ a a, H.a2, mul_one]

/-- The elements on the even side commute with the rotations of the overlap, the others invert them. -/
lemma zx {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (x : G) :
    ∀ j : ℤ, 2 * n ∣ j → x * (c * b) ^ j = (c * b) ^ (((χ x : ℤˣ) : ℤ) * j) * x := by
  have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [H.gen]; trivial
  have key : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧ χ y = -1 ∧ ∀ j : ℤ, 2 * n ∣ j →
      y * (c * b) ^ j = (c * b) ^ (-j) * y := by
    rintro y (rfl | rfl | rfl)
    exacts [⟨ia H, xa, fun j hj => as H R hj⟩, ⟨ib H, xb, fun j _ => bs H j⟩, ⟨ic H, xc, fun j _ => cs H j⟩]
  have step : ∀ y ∈ ({a, b, c} : Set G), ∀ x, (∀ j : ℤ, 2 * n ∣ j → x * (c * b) ^ j =
      (c * b) ^ (((χ x : ℤˣ) : ℤ) * j) * x) → ∀ j : ℤ, 2 * n ∣ j →
      y * x * (c * b) ^ j = (c * b) ^ (((χ (y * x) : ℤˣ) : ℤ) * j) * (y * x) := by
    intro y hy x ih j hj
    obtain ⟨-, k2, k3⟩ := key y hy
    rw [mul_assoc, ih j hj, ← mul_assoc, k3 _ (hj.mul_left _), mul_assoc, map_mul, k2]
    congr 2; push_cast; ring
  induction hx using Subgroup.closure_induction_left with
  | one => intro j _; simp
  | mul_left y hy x _ ih => exact step y hy x ih
  | inv_mul_cancel y hy x _ ih => rw [(key y hy).1]; exact step y hy x ih

/-- The reflection moves past `a`. -/
lemma ba : b * a = (c * b) ^ (-n) * a * (c * b) ^ (-n) * b := by
  have h1 : (c * b) ^ n * b * a = a * (b * (c * b) ^ n) := by
    rw [← R.cen]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
  have h2 : b * a = (c * b) ^ (-n) * ((c * b) ^ n * b * a) := by
    rw [mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [h2, h1, bs H]; simp only [mul_assoc]

lemma ba' (x : G) : x * b * a = x * (c * b) ^ (-n) * a * (c * b) ^ (-n) * b := by
  rw [mul_assoc, ba H R]; simp only [mul_assoc]

lemma bab' (x : G) : x * b * a * b = x * (c * b) ^ (-n) * a * (c * b) ^ (-n) := by
  rw [ba' H R, H.bb]

end

section
variable {F : Type*} [Field F] {k : F} {f : G → F} {st : G → Fin 3} {ν : G} (S : Fk a b c D ν st k f) (H : Pts a b c D)
include S H

lemma Fk.sb (x : G) (j : ℤ) : f (x * (c * b) ^ j * b) = f (x * (c * b) ^ (j - 1)) := by
  rw [mul_assoc, sc H, ← mul_assoc, S.lk]

lemma Fk.pl {x : G} (h : Pl a b D st x) : f (x * b) = f x := S.s2 x h.1 h.2

/-- Along a strand the function is constant. -/
lemma Fk.strand {x : G} {p q : ℤ} (hpq : p ≤ q) (h : ∀ i, p < i → i ≤ q → Pl a b D st (x * (c * b) ^ i)) :
    f (x * (c * b) ^ q) = f (x * (c * b) ^ p) := by
  obtain ⟨N, rfl⟩ := Int.le.dest hpq
  clear hpq
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← S.pl H (h (p + ((N + 1 : ℕ) : ℤ)) (by push_cast; omega) le_rfl), S.sb H,
      show p + ((N + 1 : ℕ) : ℤ) - 1 = p + N by push_cast; ring]
    exact ih fun i h1 h2 => h i h1 (by push_cast; omega)

end

section
variable {F : Type*} [Field F] {k : F} {f : G → F} {st : G → Fin 3} {n : ℤ}
  (S : Fk a b c D ((c * b) ^ (2 * n)) st k f) (k0 : k ≠ 0) (H : Pts a b c D)
include S H

include k0 in
lemma Fk.nz (l : ℤ) (x : G) : f ((c * b) ^ (2 * n * l) * x) = k ^ l * f x := by
  have up : ∀ x, f ((c * b) ^ (2 * n) * x) = k * f x := S.nu
  have e : ∀ l : ℤ, (c * b) ^ (2 * n * (l + 1)) = (c * b) ^ (2 * n) * (c * b) ^ (2 * n * l) := fun l => by
    rw [← zpow_add]; congr 1; ring
  induction l using Int.induction_on with
  | zero => simp
  | succ l ih => rw [e, mul_assoc, up, ih, zpow_add_one₀ k0]; ring
  | pred l ih =>
    have h1 := up ((c * b) ^ (2 * n * (-(l : ℤ) - 1)) * x)
    rw [← mul_assoc, ← e, sub_add_cancel, ih] at h1
    rw [zpow_sub_one₀ k0]
    have h2 : f ((c * b) ^ (2 * n * (-(l : ℤ) - 1)) * x) = k⁻¹ * (k ^ (-(l : ℤ)) * f x) := by
      rw [h1, inv_mul_cancel_left₀ k0]
    rw [h2]; ring

variable (R : Ref a b c D n) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include R xa xb xc k0

/-- Turning around a point. -/
lemma Fk.rz (x : G) (q l : ℤ) :
    f (x * (c * b) ^ (q + 2 * n * l)) = k ^ (((χ x : ℤˣ) : ℤ) * l) * f (x * (c * b) ^ q) := by
  have e : x * (c * b) ^ (q + 2 * n * l) = (c * b) ^ (2 * n * (((χ x : ℤˣ) : ℤ) * l)) * (x * (c * b) ^ q) := by
    rw [add_comm, zpow_add, ← mul_assoc, zx H R xa xb xc x _ (Dvd.intro l rfl), mul_assoc]
    congr 2; ring
  rw [e, S.nz k0 H]

lemma Fk.rz_odd {x : G} (hx : χ x = -1) (q l : ℤ) :
    f (x * (c * b) ^ (q + 2 * n * l)) = k ^ (-l) * f (x * (c * b) ^ q) := by
  rw [S.rz k0 H R xa xb xc, hx]; congr 2; simp

lemma Fk.rz_even {x : G} (hx : χ x = 1) (q l : ℤ) :
    f (x * (c * b) ^ (q + 2 * n * l)) = k ^ l * f (x * (c * b) ^ q) := by
  rw [S.rz k0 H R xa xb xc, hx]; congr 2; simp

/-- **Zero.** If at every position of the point of `x` the pair is that of the pattern, or the function is zero, then
`f x = 0`. -/
lemma Fk.zero_pt (k1 : k ≠ 1) {x : G}
    (h : ∀ i : ℤ, Pl a b D st (x * (c * b) ^ i) ∨ f (x * (c * b) ^ i * b) = 0) : f x = 0 := by
  have hn := R.pos
  by_cases hall : ∀ i : ℤ, 0 < i → i ≤ 2 * n → Pl a b D st (x * (c * b) ^ i)
  · have h1 := S.strand H (by omega : (0 : ℤ) ≤ 2 * n) hall
    have h2 := S.rz k0 H R xa xb xc x 0 1
    rw [zero_add, mul_one, h1, zpow_zero, mul_one, mul_one] at h2
    have h3 : k ^ (((χ x : ℤˣ) : ℤ)) ≠ 1 := by
      rcases Int.units_eq_one_or (χ x) with e | e <;> rw [e]
      · simpa using k1
      · simpa using k1
    have h4 : (k ^ (((χ x : ℤˣ) : ℤ)) - 1) * f x = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h3)
  · push Not at hall
    have hex : ∃ i : ℕ, ¬ Pl a b D st (x * (c * b) ^ ((i : ℤ) + 1)) := by
      obtain ⟨i, h1, -, h3⟩ := hall
      refine ⟨(i - 1).toNat, ?_⟩
      rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel]
    have h1 := Nat.find_spec hex
    have h2 := (h _).resolve_left h1
    rw [S.sb H, add_sub_cancel_right, S.strand H (p := 0) (by omega) fun i h3 h4 => ?_] at h2
    · simpa using h2
    · have h5 := Nat.find_min hex (m := (i - 1).toNat) (by omega)
      rw [not_not, Int.toNat_of_nonneg (by omega), sub_add_cancel] at h5
      exact h5

lemma chi_sa (i : ℤ) : χ ((c * b) ^ i * a) = -1 := by simp [xa, xb, xc]

/-- The ends of the strands at the two points over the pairs at `D`. -/
lemma Fk.ends (i : ℤ) :
    f ((c * b) ^ i * a * (c * b) ^ (0 : ℤ)) = k * f ((c * b) ^ (i - n) * a * (c * b) ^ n) ∧
    f ((c * b) ^ i * a * (c * b) ^ (n - 1)) = k * f ((c * b) ^ (i - n) * a * (c * b) ^ (2 * n - 1)) ∧
    f ((c * b) ^ (i - n) * a * (c * b) ^ (0 : ℤ)) = f ((c * b) ^ i * a * (c * b) ^ n) ∧
    f ((c * b) ^ (i - n) * a * (c * b) ^ (n - 1)) = f ((c * b) ^ i * a * (c * b) ^ (2 * n - 1)) := by
  have hD : ∀ i : ℤ, (c * b) ^ i ∈ D := s_mem H
  have hs : ∀ i : ℤ, χ ((c * b) ^ i * a) = -1 := fun i => by simp [xa, xb, xc]
  have ek : ∀ j : ℤ, (c * b) ^ j * (c * b) ^ (-n) = (c * b) ^ (j - n) := fun j => by
    rw [← zpow_add]; rfl
  have d0 : ∀ i : ℤ, f ((c * b) ^ i * a * (c * b) ^ (0 : ℤ)) = f ((c * b) ^ (i - n) * a * (c * b) ^ (-n)) := fun i => by
    have h1 := S.at_ _ (hD i)
    rw [bab' H R, ek] at h1
    rw [zpow_zero, mul_one]; exact h1
  have d1 : ∀ i : ℤ, f ((c * b) ^ i * a * (c * b) ^ (-1 : ℤ)) =
      f ((c * b) ^ (i - n) * a * (c * b) ^ (-n - 1)) := fun i => by
    have h1 := S.at_ _ (D.mul_mem (hD i) H.b_mem)
    rw [H.bb, ba' H R, ek, S.sb H] at h1
    have h2 := S.sb H ((c * b) ^ i * a) 0
    rw [zpow_zero, mul_one, zero_sub] at h2
    rw [← h2, h1]
  have sh : ∀ (i q : ℤ), f ((c * b) ^ (i - 2 * n) * a * (c * b) ^ q) = k⁻¹ * f ((c * b) ^ i * a * (c * b) ^ q) :=
    fun i q => by
      have h1 := S.nz k0 H (-1) ((c * b) ^ i * a * (c * b) ^ q)
      rw [zpow_neg_one] at h1
      rw [← h1]; congr 1
      rw [← mul_assoc, ← mul_assoc, ← zpow_add]; congr 4; ring
  have tr : ∀ (i q : ℤ), f ((c * b) ^ i * a * (c * b) ^ q) = k * f ((c * b) ^ i * a * (c * b) ^ (q + 2 * n)) :=
    fun i q => by
      have h1 := S.rz_odd k0 H R xa xb xc (hs i) q 1
      rw [mul_one, zpow_neg_one] at h1
      rw [h1, mul_inv_cancel_left₀ k0]
  have e1 : ∀ i : ℤ, i - n - n = i - 2 * n := fun i => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d0, tr]; congr 4; ring
  · have h1 := d1 (i - n)
    rw [e1, sh, tr (i - n), tr i (-n - 1), inv_mul_cancel_left₀ k0] at h1
    rw [show n - 1 = -n - 1 + 2 * n by ring, ← h1]; congr 4; ring
  · rw [d0, e1, sh, tr, inv_mul_cancel_left₀ k0]; congr 3; ring
  · have h1 := d1 i
    rw [tr, tr (i - n)] at h1
    have h2 := mul_left_cancel₀ k0 h1
    rw [show n - 1 = -n - 1 + 2 * n by ring, ← h2]; congr 3; ring

/-- **A hexagon and its image under the reflection, both with the pairs `{x, xa}`.** If the function agrees at the two ends
of each of the two cuts, and all other pairs at the two outer points are those of the pattern, it is zero on both. -/
lemma Fk.outer (k1 : k ≠ 1) {w : G} (hw : χ w = -1)
    (h1 : f (w * b) = f w) (h2 : f (w * (c * b) ^ n * b) = f (w * (c * b) ^ n))
    (A : ∀ x, Six a b x → f (w * x * a) = f (w * x))
    (A' : ∀ x, Six a b x → f (w * (c * b) ^ n * x * a) = f (w * (c * b) ^ n * x))
    (hX : ∀ q : ℤ, ¬ n ∣ q → Pl a b D st (w * a * (c * b) ^ q))
    (hX' : ∀ q : ℤ, ¬ n ∣ q → Pl a b D st (w * b * a * (c * b) ^ q)) :
    f w = 0 ∧ f (w * a * b) = 0 ∧ f (w * (c * b) ^ n) = 0 ∧ f (w * (c * b) ^ n * a * b) = 0 := by
  have hn := R.pos
  have hnd : ∀ i : ℤ, 0 < i → i < n → ¬ n ∣ i := fun i h3 h4 h5 => by
    have := Int.le_of_dvd h3 h5; omega
  have cwa : χ (w * a) = 1 := by rw [map_mul, hw, xa]; decide
  have cwba : χ (w * b * a) = -1 := by rw [map_mul, map_mul, hw, xa, xb]; decide
  have e0 : ∀ j : ℤ, (c * b) ^ j * (c * b) ^ (-j) = 1 := fun j => by rw [← zpow_add, add_neg_cancel, zpow_zero]
  have six1 : Six a b 1 := Or.inl rfl
  have sixb : Six a b b := Or.inr (Or.inr (Or.inl rfl))
  have sixab : Six a b (a * b) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  -- the vertices of the image
  have x1 : w * (c * b) ^ n * a * b * a = w * a * (c * b) ^ (-n) := by
    rw [H.aba, bab' H R, mul_assoc w, e0, mul_one]
  have x2 : w * (c * b) ^ n * b * a = w * a * (c * b) ^ (-n) * b := by
    rw [ba' H R, mul_assoc w, e0, mul_one]
  have x3 : w * b * a * (c * b) ^ n = w * (c * b) ^ n * a * b := by
    have h3 : w * b * a * (c * b) ^ n = w * (c * b) ^ (-n) * (a * (c * b) ^ (-(2 * n))) * b := by
      rw [ba' H R, mul_assoc _ b, bs H, show -(2 * n) = -n + -n by ring, zpow_add]; simp only [mul_assoc]
    rw [h3, as H R (dvd_neg.2 dvd_rfl), neg_neg, ← mul_assoc, mul_assoc w, ← zpow_add]
    congr 4; ring
  -- the four strands
  have s1 : f (w * a * b) = f (w * (c * b) ^ n * a * b) := by
    have h3 := S.strand H (x := w * a) (p := -n) (q := -1) (by omega) fun i h4 h5 => hX i fun h6 => by
      have := Int.le_of_dvd (by omega : 0 < -i) (dvd_neg.2 h6); omega
    have h4 := S.sb H (w * a) 0
    rw [zpow_zero, mul_one, zero_sub] at h4
    have h5 := A' (a * b) sixab
    rw [← mul_assoc, x1] at h5
    rw [h4, h3, h5]
  have s2 : f w = k * f (w * (c * b) ^ n) := by
    have h3 := S.strand H (x := w * a) (p := 0) (q := n - 1) (by omega) fun i h4 h5 =>
      hX i (hnd i h4 (by omega))
    have h4 := S.rz_even k0 H R xa xb xc cwa (-n - 1) 1
    rw [show -n - 1 + 2 * n * 1 = n - 1 by ring, zpow_one, h3, zpow_zero, mul_one, ← S.sb H, ← x2] at h4
    have h5 := A 1 six1
    have h6 := A' b sixb
    rw [mul_one] at h5
    rw [h6, h2, h5] at h4
    exact h4
  have s3 : f (w * (c * b) ^ n) = f w := by
    have h3 := S.strand H (x := w * b * a) (p := 0) (q := n - 1) (by omega) fun i h4 h5 =>
      hX' i (hnd i h4 (by omega))
    have h5 := A' 1 six1
    have h6 := A b sixb
    rw [mul_one] at h5
    rw [← S.sb H, x3, H.bb, h5, zpow_zero, mul_one, h6, h1] at h3
    exact h3
  have s4 : f (w * (c * b) ^ n * a * b) = k⁻¹ * f (w * a * b) := by
    have h3 := S.strand H (x := w * b * a) (p := n) (q := 2 * n - 1) (by omega) fun i h4 h5 =>
      hX' i fun h6 => hnd (i - n) (by omega) (by omega) (dvd_sub h6 dvd_rfl)
    have h4 := S.rz_odd k0 H R xa xb xc cwba (-1) 1
    have h5 := A (a * b) sixab
    have h6 := S.sb H (w * b * a) 0
    rw [zpow_zero, mul_one, zero_sub, ← H.aba] at h6
    rw [← mul_assoc] at h5
    rw [show -1 + 2 * n * 1 = 2 * n - 1 by ring, zpow_neg_one, h3, x3, ← h6, h5] at h4
    exact h4
  have h3 : f w = 0 := by
    have h4 : (k - 1) * f w = 0 := by rw [s3] at s2; linear_combination -s2
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 k1)
  have h4 : f (w * a * b) = 0 := by
    have h5 : (k - 1) * f (w * a * b) = 0 := by
      have h6 : k * f (w * a * b) = f (w * a * b) := by
        conv_lhs => rw [s1, s4]
        rw [mul_inv_cancel_left₀ k0]
      linear_combination h6
    exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 k1)
  exact ⟨h3, h4, by rw [s3, h3], by rw [← s1, h4]⟩

end

end ThreeEven
