import ThreeEven.Spec

/-! The case in which some hexagon away from `D` has two neighbours of `D` (`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase Explode EvenOverlap Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n : ℤ}

/-- The hexagon of `a s^j` has the neighbours `aD` and `s^e aD` of `D`, and its third point is not at `D`. -/
structure Line (a b c : G) (D : Subgroup G) (n j e : ℤ) : Prop where
  j0 : 0 < j
  jn : j < n
  ne : 2 * j ≠ n
  eq : a * (c * b) ^ j * a = (c * b) ^ e * a * (c * b) ^ (n - j) * b
  far : ∀ q : ℤ, ((1 : G) : G ⧸ D) ∉ tri a b D (a * (c * b) ^ j * b * a * (c * b) ^ q)

/-- The hexagons `sⁱ a s^j ⟨a, b⟩`. -/
def Orb (a b c : G) (j : ℤ) (x : G) : Prop := ∃ i : ℤ, ∃ h, Six a b h ∧ x = (c * b) ^ i * (a * (c * b) ^ j * h)

/-- The factor along the powers of `s`. -/
lemma fz_of {F : Type*} [Field F] {μ : F} (m0 : μ ≠ 0) {s : G} {f : G → F} (fs : ∀ x, f (s * x) = μ * f x) :
    ∀ (i : ℤ) x, f (s ^ i * x) = μ ^ i * f x := fun i => by
  induction i using Int.induction_on with
  | zero => intro x; simp
  | succ i ih => intro x; rw [zpow_add_one, mul_assoc, ih, fs, zpow_add_one₀ m0, mul_assoc]
  | pred i ih =>
    intro x
    have h1 := fs (s⁻¹ * x)
    rw [mul_inv_cancel_left] at h1
    rw [zpow_sub_one, mul_assoc, ih, h1, zpow_sub_one₀ m0, mul_assoc, inv_mul_cancel_left₀ m0]

section
variable (H : Pts a b c D) (R : Ref a b c D n) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  {j e : ℤ} (L : Line a b c D n j e)
include H

lemma Orb.mul_a {x : G} (h : Orb a b c j x) : Orb a b c j (x * a) := by
  obtain ⟨i, h, h1, rfl⟩ := h
  exact ⟨i, h * a, h1.mul_a H, by simp only [mul_assoc]⟩

lemma Orb.mul_b {x : G} (h : Orb a b c j x) : Orb a b c j (x * b) := by
  obtain ⟨i, h, h1, rfl⟩ := h
  exact ⟨i, h * b, h1.mul_b H, by simp only [mul_assoc]⟩

omit H in
lemma Orb.s {x : G} (l : ℤ) : Orb a b c j ((c * b) ^ l * x) ↔ Orb a b c j x := by
  have key : ∀ (l : ℤ) x, Orb a b c j x → Orb a b c j ((c * b) ^ l * x) := by
    rintro l _ ⟨i, h, h1, rfl⟩
    exact ⟨l + i, h, h1, by rw [zpow_add]; simp only [mul_assoc]⟩
  refine ⟨fun h => ?_, key l x⟩
  have := key (-l) _ h
  rwa [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at this

include R xa xb xc L

/-- The hexagons at the neighbours of `D`. -/
lemma orb_at {e' q : ℤ} (h : Orb a b c j ((c * b) ^ e' * a * (c * b) ^ q)) :
    2 * n ∣ q - j ∨ 2 * n ∣ q - (n - j) := by
  obtain ⟨i, h, h1, h2⟩ := h
  have hx := congrArg χ h2
  have same : ∀ (i q' : ℤ), (c * b) ^ e' * a * (c * b) ^ q = (c * b) ^ i * a * (c * b) ^ q' → 2 * n ∣ q - q' := by
    intro i q' h3
    refine (R.rot _).1 ?_
    have e1 : a * (c * b) ^ (q - q') * a = (c * b) ^ (-e') * ((c * b) ^ e' * a * (c * b) ^ q) * ((c * b) ^ (-q') * a) := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg (c * b) e']; simp only [mul_assoc, inv_mul_cancel_left]
    have e2 : (c * b) ^ (-e') * ((c * b) ^ i * a * (c * b) ^ q') * ((c * b) ^ (-q') * a) = (c * b) ^ (-e' + i) := by
      rw [zpow_add, zpow_neg (c * b) q']; simp only [mul_assoc, mul_inv_cancel_left, H.a2, mul_one]
    rw [e1, h3, e2]; exact s_mem H _
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · left; refine same i j ?_
    rw [h2, mul_one]; simp only [mul_assoc]
  · simp [xa, xb, xc] at hx
  · simp [xa, xb, xc] at hx
  · right; refine same (i + e) (n - j) ?_
    rw [h2, ← mul_assoc (a * (c * b) ^ j), L.eq, H.bb, zpow_add]; simp only [mul_assoc]
  · exfalso
    refine L.far (-q) ((one_mem_tri H).2 (Or.inr (Or.inl ?_)))
    have e1 : a * (c * b) ^ j * b * a * (c * b) ^ (-q) * a =
        (c * b) ^ (-i) * ((c * b) ^ i * (a * (c * b) ^ j * (b * a))) * ((c * b) ^ (-q) * a) := by
      rw [zpow_neg (c * b) i]; simp only [mul_assoc, inv_mul_cancel_left]
    have e2 : (c * b) ^ (-i) * ((c * b) ^ e' * a * (c * b) ^ q) * ((c * b) ^ (-q) * a) = (c * b) ^ (-i + e') := by
      rw [zpow_add, zpow_neg (c * b) q]; simp only [mul_assoc, mul_inv_cancel_left, H.a2, mul_one]
    rw [e1, ← h2, e2]; exact s_mem H _
  · simp [xa, xb, xc] at hx

/-- The hexagons at the third point. -/
lemma orb_far {q : ℤ} (h : Orb a b c j (a * (c * b) ^ j * b * a * (c * b) ^ q)) :
    ∃ i : ℤ, a * (c * b) ^ j * b * a * (c * b) ^ q = (c * b) ^ i * (a * (c * b) ^ j * b * a) := by
  obtain ⟨i, h, h1, h2⟩ := h
  have hx := congrArg χ h2
  have diff : ∀ (i q' : ℤ), a * (c * b) ^ j * b * a * (c * b) ^ q ≠ (c * b) ^ i * a * (c * b) ^ q' := by
    intro i q' h3
    refine L.far (q - q') ((one_mem_tri H).2 (Or.inr (Or.inl ?_)))
    have e1 : a * (c * b) ^ j * b * a * (c * b) ^ (q - q') * a =
        a * (c * b) ^ j * b * a * (c * b) ^ q * ((c * b) ^ (-q') * a) := by
      rw [sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
    rw [e1, h3, zpow_neg]; simp only [mul_assoc, mul_inv_cancel_left, H.a2, mul_one]; exact s_mem H _
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · refine absurd ?_ (diff i j); rw [h2, mul_one]; simp only [mul_assoc]
  · simp [xa, xb, xc] at hx
  · simp [xa, xb, xc] at hx
  · refine absurd ?_ (diff (i + e) (n - j))
    rw [h2, ← mul_assoc (a * (c * b) ^ j), L.eq, H.bb, zpow_add]; simp only [mul_assoc]
  · exact ⟨i, by rw [h2]; simp only [mul_assoc]⟩
  · simp [xa, xb, xc] at hx

/-- The first return to these hexagons at the third point. -/
lemma first_return : ∃ t : ℕ, ∃ i : ℤ, 0 < t ∧
    a * (c * b) ^ j * b * a * (c * b) ^ (t : ℤ) = (c * b) ^ i * (a * (c * b) ^ j * b * a) ∧
    ∀ t' : ℕ, 0 < t' → t' < t → ¬ Orb a b c j (a * (c * b) ^ j * b * a * (c * b) ^ (t' : ℤ)) := by
  have hn := R.pos
  have hex : ∃ t : ℕ, 0 < t ∧ Orb a b c j (a * (c * b) ^ j * b * a * (c * b) ^ (t : ℤ)) := by
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 * n)
    refine ⟨N, by omega, ?_⟩
    rw [← hN, zx H R xa xb xc _ _ dvd_rfl, Orb.s]
    exact ⟨0, b * a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by
      rw [zpow_zero, one_mul]; simp only [mul_assoc]⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := orb_far H R xa xb xc L h2
  exact ⟨Nat.find hex, i, h1, hi, fun t' h3 h4 h5 => Nat.find_min hex h4 ⟨h3, h5⟩⟩

/-- **The special family.** The state is `v` on the hexagons `sⁱ a s^j ⟨a, b⟩`, and `2` elsewhere. With the factor `μ` along
`s` only zero respects it, if `v` fits to `μ`. -/
theorem line_zero {t : ℕ} {i₀ : ℤ} (t0 : 0 < t)
    (ht : a * (c * b) ^ j * b * a * (c * b) ^ (t : ℤ) = (c * b) ^ i₀ * (a * (c * b) ^ j * b * a))
    (hmin : ∀ t' : ℕ, 0 < t' → t' < t → ¬ Orb a b c j (a * (c * b) ^ j * b * a * (c * b) ^ (t' : ℤ)))
    {F : Type*} [Field F] {μ k : F} (m0 : μ ≠ 0) (k0 : k ≠ 0) (k1 : k ≠ 1) {st : G → Fin 3} {v : Fin 3}
    (hst : ∀ x, st x = if Orb a b c j x then v else 2) (E1 : μ ^ e ≠ 1)
    (hv : v = 0 ∧ μ ^ i₀ * μ ^ e ≠ 1 ∨ v = 1 ∧ μ ^ i₀ ≠ μ ^ e) {f : G → F}
    (S : Fk a b c D ((c * b) ^ (2 * n)) st k f) (fs : ∀ x, f (c * b * x) = μ * f x) : ∀ x, f x = 0 := by
  have hn := R.pos
  have j0 := L.j0
  have jn := L.jn
  have jne := L.ne
  have st2 : ∀ x, ¬ Orb a b c j x → st x = 2 := fun x h => by rw [hst, ite_eq_right h]
  have stv : ∀ x, Orb a b c j x → st x = v := fun x h => by rw [hst, ite_eq_left h]
  have fz := fz_of m0 fs
  have hsm : ∀ z : ℤ, z ≠ 0 → -(2 * n) < z → z < 2 * n → ¬ 2 * n ∣ z := fun z h1 h2 h3 h4 => by
    obtain ⟨t, ht⟩ := h4
    exact h1 (by rw [ht, small ht h2 h3, mul_zero])
  have hsn : ∀ z : ℤ, 0 < z → z < 2 * n → z ≠ n → ¬ n ∣ z := fun z h1 h2 h3 h4 => by
    obtain ⟨t, ht⟩ := h4
    have h5 : 0 < t := by
      by_contra h6
      have : n * t ≤ n * 0 := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    have h7 : t < 2 := by
      by_contra h6
      have : n * 2 ≤ n * t := mul_le_mul_of_nonneg_left (by omega) hn.le
      omega
    have h8 : t = 1 := by omega
    rw [h8, mul_one] at ht; exact h3 ht
  -- the values along `aD`
  have one : ∀ x : G, (c * b) ^ (0 : ℤ) * x = x := fun x => by rw [zpow_zero, one_mul]
  have pl : ∀ q : ℤ, 0 < q → q < 2 * n → q ≠ n → q ≠ j → q ≠ n - j → Pl a b D st (a * (c * b) ^ q) :=
    fun q h1 h2 h3 h4 h5 => by
      have h6 := (tog H R (s_mem H 0) q).1
      have h7 : Orb a b c j (a * (c * b) ^ q) → 2 * n ∣ q - j ∨ 2 * n ∣ q - (n - j) := fun h => by
        refine orb_at H R xa xb xc L (e' := 0) ?_
        rw [mul_assoc, one]; exact h
      rw [mul_assoc, one] at h6
      refine ⟨fun h => hsn q h1 h2 h3 (h6 h), st2 _ fun h => ?_⟩
      rcases h7 h with h | h
      · exact hsm _ (by omega) (by omega) (by omega) h
      · exact hsm _ (by omega) (by omega) (by omega) h
  obtain ⟨P, hP⟩ : ∃ P : ℤ → F, ∀ q, f (a * (c * b) ^ q) = P q := ⟨_, fun _ => rfl⟩
  have hP' : ∀ i q : ℤ, f ((c * b) ^ i * a * (c * b) ^ q) = μ ^ i * P q := fun i q => by rw [mul_assoc, fz, hP]
  have str : ∀ p q : ℤ, 0 ≤ p → p ≤ q → q < 2 * n → (∀ i, p < i → i ≤ q → i ≠ n ∧ i ≠ j ∧ i ≠ n - j) → P q = P p := by
    intro p q h1 h2 h3 h4
    rw [← hP, ← hP]
    exact S.strand H h2 fun i h5 h6 => pl i (by omega) (by omega) (h4 i h5 h6).1 (h4 i h5 h6).2.1 (h4 i h5 h6).2.2
  obtain ⟨u1, u2, u3, u4⟩ := S.ends k0 H R xa xb xc 0
  rw [hP', hP', zpow_zero, one_mul] at u1 u2
  rw [hP', hP', zpow_zero, one_mul] at u3 u4
  have w1 : P (2 * n - 1) = P n := str n (2 * n - 1) (by omega) (by omega) (by omega) fun i _ _ => by omega
  have w2 : P (n - 1) = P 0 := by rw [u1, u2, w1]
  have sb : ∀ q : ℤ, f (a * (c * b) ^ q * b) = P (q - 1) := fun q => by rw [S.sb H, hP]
  have main : P (n - j - 1) = P j ∧ P (n - j) = P (j - 1) ∧ (P 0 = P j ∨ P 0 = P (j - 1)) := by
    rcases lt_or_gt_of_ne (by omega : j ≠ n - j) with h | h
    · have v1 := str 0 (j - 1) (by omega) (by omega) (by omega) fun i _ _ => by omega
      have v2 := str j (n - j - 1) (by omega) (by omega) (by omega) fun i _ _ => by omega
      have v3 := str (n - j) (n - 1) (by omega) (by omega) (by omega) fun i _ _ => by omega
      exact ⟨v2, by rw [← v3, w2, v1], Or.inr v1.symm⟩
    · have v1 := str 0 (n - j - 1) (by omega) (by omega) (by omega) fun i _ _ => by omega
      have v2 := str (n - j) (j - 1) (by omega) (by omega) (by omega) fun i _ _ => by omega
      have v3 := str j (n - 1) (by omega) (by omega) (by omega) fun i _ _ => by omega
      exact ⟨by rw [v1, ← v3, w2], v2.symm, Or.inl (by rw [← w2, v3])⟩
  obtain ⟨m1, m2, m3⟩ := main
  -- the six vertices
  obtain ⟨o, ho⟩ : ∃ o, o = a * (c * b) ^ j := ⟨_, rfl⟩
  have f1 : f o = P j := by rw [ho, hP]
  have f2 : f (o * b) = P (j - 1) := by rw [ho, sb]
  have f3 : f (o * a) = μ ^ e * P j := by
    rw [ho, L.eq, S.sb H, hP', m1]
  have f4 : f (o * a * b) = μ ^ e * P (j - 1) := by
    rw [ho, L.eq, H.bb, hP', m2]
  have f5 : f (o * b * a) = μ ^ i₀ * f (o * b * a * b) := by
    have h1 := S.strand H (x := o * b * a) (p := 0) (q := (t : ℤ) - 1) (by omega) fun i h2 h3 => by
      obtain ⟨i', rfl⟩ := Int.eq_ofNat_of_zero_le h2.le
      rw [ho]
      exact ⟨L.far _, st2 _ (hmin i' (by omega) (by omega))⟩
    rw [zpow_zero, mul_one, ← S.sb H, ho, ht, mul_assoc _ _ b, fz] at h1
    rw [ho]; exact h1.symm
  have f6 : o * a * b * a = o * b * a * b := by simp only [mul_assoc]; rw [← mul_assoc a b a, H.braid, mul_assoc]
  have onb : ∀ h, Six a b h → ((1 : G) : G ⧸ D) ∉ tri a b D (o * h) ∧ st (o * h) = v := fun h h1 => by
    refine ⟨?_, stv _ ⟨0, h, h1, by rw [one, ho]⟩⟩
    rw [tri_six H h1, ho]
    have h6 := (tog H R (s_mem H 0) j).1
    rw [mul_assoc, one] at h6
    exact fun h => hsn j j0 (by omega) (by omega) (h6 h)
  have six1 : Six a b 1 := Or.inl rfl
  have sixa : Six a b a := Or.inr (Or.inl rfl)
  have sixb : Six a b b := Or.inr (Or.inr (Or.inl rfl))
  have sixab : Six a b (a * b) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have zero : P j = 0 ∧ P (j - 1) = 0 ∧ f (o * b * a) = 0 ∧ f (o * b * a * b) = 0 := by
    have kill : ∀ (z w : F), z ≠ 1 → z * w = w → w = 0 := fun z w h1 h2 => by
      have h3 : (z - 1) * w = 0 := by linear_combination h2
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h1)
    rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · have a1 := S.s0 _ (onb 1 six1).1 (onb 1 six1).2
      have a2 := S.s0 _ (onb b sixb).1 (onb b sixb).2
      have a3 := S.s0 _ (onb _ sixab).1 (onb _ sixab).2
      rw [mul_one, f3, f1] at a1
      rw [← mul_assoc, f6, f4] at a3
      rw [a3, a2, f2, ← mul_assoc] at f5
      have z1 := kill _ _ E1 a1
      have z2 := kill _ _ hv f5.symm
      exact ⟨z1, z2, by rw [a2, f2, z2], by rw [a3, z2, mul_zero]⟩
    · have b1 := S.s1 _ (onb 1 six1).1 (onb 1 six1).2
      have b2 := S.s1 _ (onb b sixb).1 (onb b sixb).2
      have b3 := S.s1 _ (onb a sixa).1 (onb a sixa).2
      rw [mul_one, f1] at b1
      rw [mul_assoc o b b, H.b2, mul_one, f4, f2] at b2
      have e1 : o * a * b * a * b = o * b * a := by rw [f6, H.bb]
      rw [e1, f3] at b3
      rw [b3, b1] at f5
      have z2 := kill _ _ E1 b2
      have z1 : P j = 0 := by
        have h3 : (μ ^ e - μ ^ i₀) * P j = 0 := by linear_combination f5
        exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hv))
      exact ⟨z1, z2, by rw [b3, z1, mul_zero], by rw [b1, z1]⟩
  obtain ⟨z1, z2, z3, z4⟩ := zero
  have p0 : P 0 = 0 := by
    rcases m3 with h | h
    · rw [h, z1]
    · rw [h, z2]
  have pn : P n = 0 := by rw [← u3, p0, mul_zero]
  refine S.zero_of H R xa xb xc k0 k1 (O := Orb a b c j) (fun x h => h.mul_b H) st2 ?_ fun i => ?_
  · rintro _ ⟨i, h, h1, rfl⟩
    rw [fz, ← ho]
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [mul_one, f1, z1, mul_zero]
    · rw [f3, z1, mul_zero, mul_zero]
    · rw [f2, z2, mul_zero]
    · rw [← mul_assoc, f4, z2, mul_zero, mul_zero]
    · rw [← mul_assoc, z3, mul_zero]
    · rw [← mul_assoc, ← mul_assoc, f6, z4, mul_zero]
  · rw [hP', hP', hP', hP', w1, w2, p0, pn, mul_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩

end

section
variable (H : Pts a b c D) (R : Ref a b c D n) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H R xa xb xc

/-- **One of two hexagons fits to every factor.** If `f(sx) = μ f(x)` and `μ²ⁿ ≠ 1`, one of two hexagons has neighbours
`aD`, `s^e aD` with `μ^e ≠ 1`, or `f = 0`. -/
theorem exists_line (hS : Special a b c D n) {F : Type*} [Field F] {μ : F} (m0 : μ ≠ 0) (m1 : μ ^ (2 * n) ≠ 1) :
    (∃ j e, Line a b c D n j e ∧ μ ^ e ≠ 1) ∨ ∀ f : G → F, (∀ x, f (c * b * x) = μ * f x) → ∀ x, f x = 0 := by
  have hn := R.pos
  obtain ⟨d, l, w, d0, hw, hu, hU⟩ := special_data H R xa xb xc hS
  have h3d : 3 * d ≤ 2 * n := by rw [hu]; exact mul_le_mul_of_nonneg_right (by omega) d0.le
  have nd : ∀ z : ℤ, 0 < z → z < 2 * n → ¬ 2 * n ∣ z := fun z h1 h2 h3 => by
    have := Int.le_of_dvd h1 h3; omega
  have L1 : Line a b c D n (n - d) (-n - d + 2 * n * l) :=
    { j0 := by omega
      jn := by omega
      ne := fun h => by
        have h4 : (2 * w + 1 - 4) * d = 0 := by linear_combination 2 * h - hu
        rcases mul_eq_zero.1 h4 with h5 | h5 <;> omega
      eq := by rw [hU.line H R, sub_sub_cancel]
      far := fun q => by
        have := far H R xa xb xc hu (t := 1) (by rw [one_mul]; exact nd d d0 (by omega)) q
        rwa [one_mul] at this }
  by_cases E1 : μ ^ (-n - d + 2 * n * l) = 1
  swap
  · exact Or.inl ⟨_, _, L1, E1⟩
  rcases lt_or_eq_of_le hw with h2 | h2
  · -- the second hexagon
    left
    have h5d : 5 * d ≤ 2 * n := by rw [hu]; exact mul_le_mul_of_nonneg_right (by omega) d0.le
    have hU2 := hU.comb H R xa xb xc 2 0
    rw [mul_zero, add_zero, mul_zero, add_zero] at hU2
    refine ⟨n - 2 * d, -n - 2 * d + 2 * n * (l * 2),
      { j0 := by omega
        jn := by omega
        ne := fun h => by
          have h4 : (2 * w + 1 - 8) * d = 0 := by linear_combination 2 * h - hu
          rcases mul_eq_zero.1 h4 with h5 | h5 <;> omega
        eq := by rw [hU2.line H R, sub_sub_cancel]
        far := far H R xa xb xc hu (nd _ (by omega) (by omega)) }, fun E2 => m1 ?_⟩
    have h6 : μ ^ n = 1 := by
      have h7 : n = -n - 2 * d + 2 * n * (l * 2) + (-n - d + 2 * n * l) * (-2) := by ring
      rw [h7, zpow_add₀ m0, zpow_mul, E1, E2, one_zpow, one_mul]
    rw [mul_comm, zpow_mul, h6, one_zpow]
  · -- three hexagons
    right
    intro f fs x
    by_contra hx
    have h3 := hU.comb H R xa xb xc 3 (-1)
    rw [show 3 * d + 2 * n * -1 = 0 by rw [hu, ← h2]; ring, Un, zpow_zero, mul_one, w3 H] at h3
    have h4 := fz_of m0 fs (2 * n * (l * 3 + 3 * -1)) x
    rw [← h3, one_mul] at h4
    have h5 : μ ^ (2 * n * (l * 3 + 3 * -1)) = 1 := by
      have h6 : (μ ^ (2 * n * (l * 3 + 3 * -1)) - 1) * f x = 0 := by linear_combination -h4
      exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right hx)
    refine m1 ?_
    have h7 : 2 * n = (-n - d + 2 * n * l) * 6 + 2 * n * (l * 3 + 3 * -1) * (-2) := by
      have h8 : 2 * n = 3 * d := by rw [hu, ← h2]; ring
      linear_combination (-2) * h8
    rw [h7, zpow_add₀ m0, zpow_mul, zpow_mul _ _ (-2), E1, h5, one_zpow, one_zpow, one_mul]

/-- **The special family.** For every factor `μ` along `s` with `μ²ⁿ ≠ 1` there is a state of the quotient, constant along
`s`, for which every function with this factor is zero. -/
theorem case_one {Q : Type u} [Group Q] {φ : G →* Q} (D' : Subgroup Q) (hφ : Function.Surjective φ)
    (hker : ∀ u, φ u = 1 → ∃ m : ℤ, u = (c * b) ^ (2 * n * m)) (hS : Special a b c D n) {F : Type*} [Field F]
    [CharP F 2] {μ k : F} (m0 : μ ≠ 0) (hk : μ ^ (2 * n) = k) (k1 : k ≠ 1) :
    ∃ st : Q → Fin 3, Hst (φ a) (φ b) D' st ∧ (∀ y, st (φ (c * b) * y) = st y) ∧ ∀ f : G → F,
      Fk a b c D ((c * b) ^ (2 * n)) (fun x => st (φ x)) k f → (∀ x, f (c * b * x) = μ * f x) → ∀ x, f x = 0 := by
  have k0 : k ≠ 0 := by rw [← hk]; exact zpow_ne_zero _ m0
  rcases exists_line H R xa xb xc hS m0 (by rwa [hk]) with ⟨j, e, L, E1⟩ | h
  swap
  · exact ⟨fun _ => 2, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun f _ fs => h f fs⟩
  obtain ⟨t, i₀, t0, ht, hmin⟩ := first_return H R xa xb xc L
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, v = 0 ∧ μ ^ i₀ * μ ^ e ≠ 1 ∨ v = 1 ∧ μ ^ i₀ ≠ μ ^ e := by
    by_cases h : μ ^ i₀ * μ ^ e = 1
    · refine ⟨1, Or.inr ⟨rfl, fun h1 => E1 ?_⟩⟩
      rw [h1] at h
      have h2 := CharTwo.add_self_eq_zero (1 : F)
      have h3 : (μ ^ e - 1) * (μ ^ e - 1) = 0 := by linear_combination h - (μ ^ e - 1) * h2
      exact sub_eq_zero.1 (mul_self_eq_zero.1 h3)
    · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  obtain ⟨st, h1, h2⟩ := exists_st (φ := φ) D' hφ H (O := Orb a b c j) v (fun x u hu => by
    obtain ⟨m, rfl⟩ := hker u hu
    exact Orb.s _) (fun x h => h.mul_a H) fun x h => h.mul_b H
  refine ⟨st, h1, fun y => ?_, fun f S fs => line_zero H R xa xb xc L t0 ht hmin m0 k0 k1 h2 E1 hv S fs⟩
  obtain ⟨x, rfl⟩ := hφ y
  have h3 := Orb.s (a := a) (b := b) (c := c) (j := j) (x := x) 1
  rw [zpow_one] at h3
  rw [← map_mul, h2, h2, if_congr h3 rfl rfl]

end

end ThreeEven
