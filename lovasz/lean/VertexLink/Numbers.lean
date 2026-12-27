import VertexLink.Graph

/-! The numbers for Theorems A and B of `lovasz/VERTEX_LINK.md`. Only parts `K` with 3, 4 or 5 points besides
`w` and its neighbours need the estimate (E), and only degrees below 50 a finite check. -/

namespace VertexLink

open Finset

/-- Case `r + 1` points besides `w` and its neighbours: `X` is `r` times the least possible number of arcs inside a
part of `i` points. -/
def Big (m J J₁ r i : ℤ) : Prop :=
  0 < r * i * m - (m * (m + r - J₁) - 10) ∧
  i * r * (1 + J₁) ≤ 2 * (r * i * m - (m * (m + r - J₁) - 10)) + i * J * r ∧
  i * (1 + J₁) * r * (r * i * m - (m * (m + r - J₁) - 10)) + r * r * i ^ 3 * J <
    (r * i * m - (m * (m + r - J₁) - 10)) ^ 2 + i * J * r * (r * i * m - (m * (m + r - J₁) - 10)) +
      r * r * i * i * J

private lemma large_2 {w v s : ℚ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hm : 50 ≤ 5 * w + v) (hs : 0 ≤ s)
    (hs' : s ≤ 4 / 5 * (5 * w + v) + 2) :
    (4 / 5 * (5 * w + v) - 2 + s) * (1 + w) * 2 * (2 * (4 / 5 * (5 * w + v) - 2 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 2 - w) - 10)) + 4 * (4 / 5 * (5 * w + v) - 2 + s) ^ 3 * ((5 * w + v) / 5) <
      (2 * (4 / 5 * (5 * w + v) - 2 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 2 - w) - 10)) ^ 2 + (4 / 5 * (5 * w + v) - 2 + s) * ((5 * w + v) / 5) * 2 * (2 * (4 / 5 * (5 * w + v) - 2 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 2 - w) - 10)) + 4 * (4 / 5 * (5 * w + v) - 2 + s) ^ 2 * ((5 * w + v) / 5) := by
  have h : 0 ≤ 5 * w + v - 50 := by linarith
  have h1 := mul_nonneg h (pow_nonneg hv 3)
  have h2 := mul_nonneg h (mul_nonneg (pow_nonneg hv 2) hw)
  have h3 := mul_nonneg h (mul_nonneg hv (pow_nonneg hw 2))
  have h4 := mul_nonneg h (pow_nonneg hw 3)
  have h5 := mul_nonneg h hv
  have h6 := mul_nonneg h hw
  have h7 := mul_nonneg hw hv
  have h8 := mul_nonneg h (pow_nonneg hv 2)
  have h9 := mul_nonneg h (pow_nonneg hw 2)
  have h10 := mul_nonneg h h7
  have p1 := pow_nonneg hv 4
  have p2 := mul_nonneg (pow_nonneg hv 3) hw
  have p3 := mul_nonneg (pow_nonneg hv 2) (pow_nonneg hw 2)
  have p4 := mul_nonneg hv (pow_nonneg hw 3)
  have p5 := pow_nonneg hw 4
  have q1 := pow_nonneg hv 2
  have q2 := pow_nonneg hw 2
  have q3 := pow_nonneg hv 3
  have q4 := pow_nonneg hw 3
  have q5 := mul_nonneg (pow_nonneg hv 2) hw
  have q6 := mul_nonneg hv (pow_nonneg hw 2)
  have hA : 0 < 89*v^4/25 + 426*v^3*w/5 - 872*v^3/5 + 729*v^2*w^2 - 2676*v^2*w + 1444*v^2 + 2680*v*w^3 - 13580*v*w^2 + 14040*v*w - 3960*v + 3600*w^4 - 22800*w^3 + 34100*w^2 - 18800*w + 3500 := by linarith
  have hB : 0 ≤ 218*v^3/5 + 654*v^2*w - 586*v^2 + 3220*v*w^2 - 5410*v*w + 1280*v + 5200*w^3 - 12400*w^2 + 5900*w - 500 := by linarith
  have hC : 0 ≤ 56*v^2 + 460*v*w + 900*w^2 := by linarith
  have hK : 0 ≤ 20*v + 100*w := by linarith
  have e1 := mul_nonneg hB hs
  have e2 := mul_nonneg hC (pow_nonneg hs 2)
  have e3 := mul_nonneg (mul_nonneg hK (pow_nonneg hs 2)) (sub_nonneg.2 hs')
  linarith

private lemma large_3 {w v s : ℚ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hm : 50 ≤ 5 * w + v) (hs : 0 ≤ s)
    (hs' : s ≤ 4 / 5 * (5 * w + v) + 3) :
    (4 / 5 * (5 * w + v) - 3 + s) * (1 + w) * 3 * (3 * (4 / 5 * (5 * w + v) - 3 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 3 - w) - 10)) + 9 * (4 / 5 * (5 * w + v) - 3 + s) ^ 3 * ((5 * w + v) / 5) <
      (3 * (4 / 5 * (5 * w + v) - 3 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 3 - w) - 10)) ^ 2 + (4 / 5 * (5 * w + v) - 3 + s) * ((5 * w + v) / 5) * 3 * (3 * (4 / 5 * (5 * w + v) - 3 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 3 - w) - 10)) + 9 * (4 / 5 * (5 * w + v) - 3 + s) ^ 2 * ((5 * w + v) / 5) := by
  have h : 0 ≤ 5 * w + v - 50 := by linarith
  have h1 := mul_nonneg h (pow_nonneg hv 3)
  have h2 := mul_nonneg h (mul_nonneg (pow_nonneg hv 2) hw)
  have h3 := mul_nonneg h (mul_nonneg hv (pow_nonneg hw 2))
  have h4 := mul_nonneg h (pow_nonneg hw 3)
  have h5 := mul_nonneg h hv
  have h6 := mul_nonneg h hw
  have h7 := mul_nonneg hw hv
  have h8 := mul_nonneg h (pow_nonneg hv 2)
  have h9 := mul_nonneg h (pow_nonneg hw 2)
  have h10 := mul_nonneg h h7
  have p1 := pow_nonneg hv 4
  have p2 := mul_nonneg (pow_nonneg hv 3) hw
  have p3 := mul_nonneg (pow_nonneg hv 2) (pow_nonneg hw 2)
  have p4 := mul_nonneg hv (pow_nonneg hw 3)
  have p5 := pow_nonneg hw 4
  have q1 := pow_nonneg hv 2
  have q2 := pow_nonneg hw 2
  have q3 := pow_nonneg hv 3
  have q4 := pow_nonneg hw 3
  have q5 := mul_nonneg (pow_nonneg hv 2) hw
  have q6 := mul_nonneg hv (pow_nonneg hw 2)
  have hA : 0 < 1069*v^4/25 + 4266*v^3*w/5 - 843*v^3 + 6349*v^2*w^2 - 12315*v^2*w + 4807*v^2 + 20880*v*w^3 - 59700*v*w^2 + 45495*v*w - 8130*v + 25600*w^4 - 96000*w^3 + 107300*w^2 - 38400*w + 4750 := by linarith
  have hB : 0 ≤ 903*v^3/5 + 2589*v^2*w - 1680*v^2 + 12270*v*w^2 - 15300*v*w + 1740*v + 19200*w^3 - 34500*w^2 + 7950*w - 750 := by linarith
  have hC : 0 ≤ 126*v^2 + 1035*v*w + 90*v + 2025*w^2 + 450*w := by linarith
  have hK : 0 ≤ 45*v + 225*w := by linarith
  have e1 := mul_nonneg hB hs
  have e2 := mul_nonneg hC (pow_nonneg hs 2)
  have e3 := mul_nonneg (mul_nonneg hK (pow_nonneg hs 2)) (sub_nonneg.2 hs')
  linarith

private lemma large_4 {w v s : ℚ} (hw : 0 ≤ w) (hv : 0 ≤ v) (hm : 50 ≤ 5 * w + v) (hs : 0 ≤ s)
    (hs' : s ≤ 4 / 5 * (5 * w + v) + 4) :
    (4 / 5 * (5 * w + v) - 4 + s) * (1 + w) * 4 * (4 * (4 / 5 * (5 * w + v) - 4 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 4 - w) - 10)) + 16 * (4 / 5 * (5 * w + v) - 4 + s) ^ 3 * ((5 * w + v) / 5) <
      (4 * (4 / 5 * (5 * w + v) - 4 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 4 - w) - 10)) ^ 2 + (4 / 5 * (5 * w + v) - 4 + s) * ((5 * w + v) / 5) * 4 * (4 * (4 / 5 * (5 * w + v) - 4 + s) * (5 * w + v) - ((5 * w + v) * ((5 * w + v) + 4 - w) - 10)) + 16 * (4 / 5 * (5 * w + v) - 4 + s) ^ 2 * ((5 * w + v) / 5) := by
  have h : 0 ≤ 5 * w + v - 50 := by linarith
  have h1 := mul_nonneg h (pow_nonneg hv 3)
  have h2 := mul_nonneg h (mul_nonneg (pow_nonneg hv 2) hw)
  have h3 := mul_nonneg h (mul_nonneg hv (pow_nonneg hw 2))
  have h4 := mul_nonneg h (pow_nonneg hw 3)
  have h5 := mul_nonneg h hv
  have h6 := mul_nonneg h hw
  have h7 := mul_nonneg hw hv
  have h8 := mul_nonneg h (pow_nonneg hv 2)
  have h9 := mul_nonneg h (pow_nonneg hw 2)
  have h10 := mul_nonneg h h7
  have p1 := pow_nonneg hv 4
  have p2 := mul_nonneg (pow_nonneg hv 3) hw
  have p3 := mul_nonneg (pow_nonneg hv 2) (pow_nonneg hw 2)
  have p4 := mul_nonneg hv (pow_nonneg hw 3)
  have p5 := pow_nonneg hw 4
  have q1 := pow_nonneg hv 2
  have q2 := pow_nonneg hw 2
  have q3 := pow_nonneg hv 3
  have q4 := pow_nonneg hw 3
  have q5 := mul_nonneg (pow_nonneg hv 2) hw
  have q6 := mul_nonneg hv (pow_nonneg hw 2)
  have hA : 0 < 2881*v^4/25 + 11274*v^3*w/5 - 11032*v^3/5 + 16481*v^2*w^2 - 31776*v^2*w + 11756*v^2 + 53320*v*w^3 - 151880*v*w^2 + 109660*v*w - 13200*v + 64400*w^4 - 240800*w^3 + 254400*w^2 - 62000*w + 6500 := by linarith
  have hB : 0 ≤ 1972*v^3/5 + 5596*v^2*w - 3596*v^2 + 26280*v*w^2 - 32460*v*w + 1320*v + 40800*w^3 - 72400*w^2 + 5600*w - 1000 := by linarith
  have hC : 0 ≤ 224*v^2 + 1840*v*w + 320*v + 3600*w^2 + 1600*w := by linarith
  have hK : 0 ≤ 80*v + 400*w := by linarith
  have e1 := mul_nonneg hB hs
  have e2 := mul_nonneg hC (pow_nonneg hs 2)
  have e3 := mul_nonneg (mul_nonneg hK (pow_nonneg hs 2)) (sub_nonneg.2 hs')
  linarith

/-- The estimate for `m ≥ 50`. -/
lemma big_large {m J J₁ r i : ℤ} (hr : r = 2 ∨ r = 3 ∨ r = 4) (hm : 50 ≤ m) (h0 : 0 ≤ J₁)
    (h1 : 5 * J₁ ≤ m) (hJ0 : 0 ≤ J) (hJ : 5 * J ≤ m) (h2 : 4 * m ≤ 5 * (i + r)) (h3 : 5 * i ≤ 8 * m) :
    Big m J J₁ r i := by
  have a1 : (0 : ℚ) ≤ J₁ := by exact_mod_cast h0
  have a2 : (0 : ℚ) ≤ m - 5 * J₁ := by have : (5 * J₁ : ℚ) ≤ m := by exact_mod_cast h1
                                       linarith
  have a3 : (50 : ℚ) ≤ m := by exact_mod_cast hm
  have a4 : (4 * m : ℚ) ≤ 5 * (i + r) := by exact_mod_cast h2
  have a5 : (5 * i : ℚ) ≤ 8 * m := by exact_mod_cast h3
  have a6 : (0 : ℚ) ≤ J := by exact_mod_cast hJ0
  have a7 : (0 : ℚ) ≤ m / 5 - J := by have : (5 * J : ℚ) ≤ m := by exact_mod_cast hJ
                                      linarith
  have key : ∀ q : ℚ, (r : ℚ) = q → q = 2 ∨ q = 3 ∨ q = 4 →
      ((i : ℚ) * (1 + J₁) * q * (q * i * m - (m * (m + q - J₁) - 10)) + q * q * i ^ 3 * (m / 5) <
      (q * i * m - (m * (m + q - J₁) - 10)) ^ 2 + i * (m / 5) * q * (q * i * m - (m * (m + q - J₁) - 10)) +
        q * q * i ^ 2 * (m / 5)) → Big m J J₁ r i := by
    intro q hq hq' h
    set w : ℚ := (J₁ : ℚ) with hw
    set M : ℚ := (m : ℚ) with hM
    set I : ℚ := (i : ℚ) with hI'
    rw [hq] at a4
    have hI : 0 < I := by rcases hq' with rfl | rfl | rfl <;> linarith
    have b1 : 0 ≤ q * I ^ 2 - (q * I * M - (M * (M + q - w) - 10)) - q * I := by
      rcases hq' with rfl | rfl | rfl <;> nlinarith [mul_nonneg a1 a2, sq_nonneg (I - M / 2)]
    have b2 := mul_nonneg (mul_nonneg a7 (mul_nonneg (by rcases hq' with rfl | rfl | rfl <;> norm_num : 0 ≤ q) hI.le)) b1
    refine ⟨?_, ?_, ?_⟩
    · have : 0 < q * I * M - (M * (M + q - w) - 10) := by
        rcases hq' with rfl | rfl | rfl <;> nlinarith
      rw [← hq] at this; simp only [hw, hM, hI'] at this; exact_mod_cast this
    · have : I * q * (1 + w) ≤ 2 * (q * I * M - (M * (M + q - w) - 10)) + I * J * q := by
        have : 0 ≤ I * J * q := mul_nonneg (mul_nonneg hI.le a6) (by rcases hq' with rfl | rfl | rfl <;> norm_num)
        rcases hq' with rfl | rfl | rfl <;> nlinarith
      rw [← hq] at this; simp only [hw, hM, hI'] at this; exact_mod_cast this
    · have : I * (1 + w) * q * (q * I * M - (M * (M + q - w) - 10)) + q * q * I ^ 3 * J <
          (q * I * M - (M * (M + q - w) - 10)) ^ 2 + I * J * q * (q * I * M - (M * (M + q - w) - 10)) +
            q * q * I * I * J := by linarith
      rw [← hq] at this; simp only [hw, hM, hI'] at this; exact_mod_cast this
  rcases hr with rfl | rfl | rfl
  · refine key 2 (by norm_num) (by norm_num) ?_
    have := large_2 (w := (J₁ : ℚ)) (v := (m : ℚ) - 5 * J₁) (s := (i : ℚ) + 2 - 4 / 5 * m) a1 a2 (by linarith)
      (by push_cast at a4; linarith) (by linarith)
    convert this using 1 <;> ring
  · refine key 3 (by norm_num) (by norm_num) ?_
    have := large_3 (w := (J₁ : ℚ)) (v := (m : ℚ) - 5 * J₁) (s := (i : ℚ) + 3 - 4 / 5 * m) a1 a2 (by linarith)
      (by push_cast at a4; linarith) (by linarith)
    convert this using 1 <;> ring
  · refine key 4 (by norm_num) (by norm_num) ?_
    have := large_4 (w := (J₁ : ℚ)) (v := (m : ℚ) - 5 * J₁) (s := (i : ℚ) + 4 - 4 / 5 * m) a1 a2 (by linarith)
      (by push_cast at a4; linarith) (by linarith)
    convert this using 1 <;> ring

instance (m J J₁ r i : ℤ) : Decidable (Big m J J₁ r i) := by unfold Big; infer_instance

/-- The finite check, for one `m`. -/
def smallCheck (m : ℕ) : Bool :=
  (List.range (m / 5 + 1)).all fun J₁ => (List.range 5).all fun r => (List.range (m - m / 5 - r - 1)).all fun n =>
    J₁ < 3 || r < 2 || decide (Big m (m / 5 : ℕ) J₁ r (m - m / 5 - r + n : ℕ))

lemma smallCheck_all : ((List.range 14).all fun n => smallCheck (22 + 2 * n)) = true := by decide +kernel

lemma big_small {m J₁ r n : ℕ} (hm : m < 50) (hm' : 22 ≤ m) (he : m % 2 = 0) (h1 : 5 * J₁ ≤ m) (h3 : 3 ≤ J₁)
    (hr : 2 ≤ r) (hr' : r < 5) (hn : n < m - m / 5 - r - 1) :
    Big m (m / 5 : ℕ) J₁ r (m - m / 5 - r + n : ℕ) := by
  have h := List.all_eq_true.1 smallCheck_all ((m - 22) / 2) (List.mem_range.2 (by omega))
  rw [show 22 + 2 * ((m - 22) / 2) = m by omega] at h
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h J₁ (List.mem_range.2 (by omega))) r
    (List.mem_range.2 hr')) n (List.mem_range.2 hn)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h | h) | h
  · omega
  · omega
  · exact h

/-- The estimate for all `m ≥ 22`. -/
lemma big_all {m J₁ r i : ℕ} (hm : 22 ≤ m) (he : m % 2 = 0) (h1 : 5 * J₁ ≤ m) (h3 : 3 ≤ J₁)
    (hr : 2 ≤ r) (hr' : r < 5) (hi : m - m / 5 - r ≤ i) (hi' : i + 2 ≤ 2 * (m - m / 5 - r)) :
    Big m (m / 5 : ℕ) J₁ r i := by
  rcases lt_or_ge m 50 with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact big_small h hm he h1 h3 hr hr' (by omega)
  · refine big_large ?_ (by exact_mod_cast h) (Int.natCast_nonneg _) (by exact_mod_cast h1) (Int.natCast_nonneg _) ?_ ?_ ?_
    · have : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      exact_mod_cast this
    · have : 5 * (m / 5) ≤ m := by omega
      zify at this; simpa using this
    · have : 4 * m ≤ 5 * (i + r) := by omega
      exact_mod_cast this
    · have : 5 * i ≤ 8 * m := by omega
      exact_mod_cast this

open Classical

/-- If the number `S` of arcs inside a part is at least `X / r`, the estimate (E) fails. -/
lemma Big.not_ins {m J J₁ r i S : ℤ} (h : Big m J J₁ r i) (hr : 0 < r)
    (hS : r * i * m - (m * (m + r - J₁) - 10) ≤ r * S) :
    i * (1 + J₁) * S + i ^ 3 * J < S ^ 2 + i * J * S + i * i * J := by
  obtain ⟨h1, h2, h3⟩ := h
  set X := r * i * m - (m * (m + r - J₁) - 10)
  obtain ⟨y, hy⟩ : ∃ y, r * S = X + y := ⟨r * S - X, by ring⟩
  have hy0 : 0 ≤ y := by linarith
  have h4 : r * r * (i * (1 + J₁) * S + i ^ 3 * J) < r * r * (S ^ 2 + i * J * S + i * i * J) := by
    have e1 : r * r * (i * (1 + J₁) * S + i ^ 3 * J) = i * (1 + J₁) * r * (r * S) + r * r * i ^ 3 * J := by ring
    have e2 : r * r * (S ^ 2 + i * J * S + i * i * J) = (r * S) ^ 2 + i * J * r * (r * S) + r * r * i * i * J := by ring
    rw [e1, e2, hy]
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 h2), sq_nonneg y]
  exact lt_of_mul_lt_mul_left h4 (by positivity)

/-- The condition on the degree `m` and the numbers `J`, `J₁` of common neighbours. -/
def Few (m J J₁ : ℕ) : Prop :=
  J₁ = 2 ∧ 3 * J + 5 ≤ m ∧ 10 ≤ m ∨ 5 * J ≤ m ∧ 5 * J₁ ≤ m ∧ 22 ≤ m ∧ m % 2 = 0

variable {V : Type*} [Fintype V] {G : Type*} [Group G] [MulAction G V] {E : V → V → Prop} {m J J₁ : ℕ}

omit [Fintype V] in
lemma Parts.mono {K : Finset V} {P P' : Finset (Finset V)} (h : Parts E K P) (hs : P' ⊆ P) : Parts E K P' :=
  ⟨fun C hC => h.ne C (hs hC), fun C hC => h.out C (hs hC), fun C hC C' hC' => h.disj C (hs hC) C' (hs hC'),
    fun C hC => h.closed C (hs hC)⟩

namespace Surf
variable (H : Surf G E m J J₁)
include H

lemma ins_le (C : Finset V) : ins E C + C.card ≤ C.card * C.card := by
  have h : ∀ x ∈ C, (nb E x ∩ C).card + 1 ≤ C.card := fun x hx => by
    rw [← card_erase_add_one hx]
    refine Nat.add_le_add_right (card_le_card fun y hy => ?_) 1
    obtain ⟨h1, h2⟩ := mem_inter.1 hy
    exact mem_erase.2 ⟨by rintro rfl; exact H.arc.irr _ (mem_nb.1 h1), h2⟩
  have := sum_le_sum h
  rw [sum_add_distrib, sum_const, sum_const] at this
  simpa [ins] using this

/-- The simple cut bound. -/
lemma out_simple {k : ℕ} (hk : 1 ≤ k) (h3 : 3 * k ≤ m + 3) (C : Finset V) (hC : k ≤ C.card) (hC' : k ≤ Cᶜ.card) :
    k * (m + 1 - k) ≤ out E C := by
  refine H.cut_general hk (Nat.mul_le_mul_left _ (by omega)) (fun A h1 h2 => ?_) C hC hC'
  have e1 := H.out_add_ins A
  have e2 := H.ins_le A
  have e3 : k * (m + 1 - k) ≤ A.card * (m + 1 - A.card) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (by omega : A.card ≤ m + 1)
    rw [show m + 1 - k = d + e by omega, show m + 1 - A.card = e by omega, hd]
    have : k ≤ e := by omega
    nlinarith
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (by omega : A.card ≤ m + 1)
  rw [show m + 1 - A.card = e by omega] at e3
  have : A.card * (m + 1) = A.card * (A.card + e) := by rw [he]
  nlinarith

/-- The cut bound from (E). -/
lemma out_big {k r : ℕ} (hk : 1 ≤ k) (hr : 0 < r) (hkm : m * (m + r) < r * (k * m) + m * J₁ + 10)
    (hbig : ∀ i : ℕ, k ≤ i → i + 2 ≤ 2 * k → Big m J J₁ r i) (C : Finset V) (hC : k ≤ C.card) (hC' : k ≤ Cᶜ.card) :
    m * (m + r) < r * out E C + m * J₁ + 10 := by
  by_contra hcon
  push Not at hcon
  have key := H.cut_general (t := out E C + 1) hk (by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left r (Nat.lt_succ_iff.1 h)
    omega) (fun A h1 h2 => ?_) C hC hC'
  · omega
  by_contra h
  push Not at h
  have h3 := Nat.mul_le_mul_left r (Nat.lt_succ_iff.1 h)
  have e1 := H.out_add_ins A
  have e2 := H.ins_sq A
  have h4 := (hbig _ h1 h2).not_ins (S := ins E A) (by exact_mod_cast hr) (by
    zify at e1 h3 hcon
    have : (r : ℤ) * out E A + r * ins E A = r * (m * A.card) := by rw [← mul_add, e1]
    linarith)
  zify at e2
  nlinarith

section
variable {w z₀ : V} {g : ℕ → V} {K : Finset V} {P : Finset (Finset V)}

omit H in
lemma third_le {m : ℕ} (hm : 22 ≤ m) : m * (2 * m + 3) ≤ 9 * ((m + 2) / 3 * (m + 1 - (m + 2) / 3)) := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 3 ∧ m = 3 * a + b := ⟨m / 3, m % 3, by omega, by omega⟩
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [show (3 * a + 0 + 2) / 3 = a by omega, show 3 * a + 0 + 1 - a = 2 * a + 1 by omega]; nlinarith
  · rw [show (3 * a + 1 + 2) / 3 = a + 1 by omega, show 3 * a + 1 + 1 - (a + 1) = 2 * a + 1 by omega]; nlinarith
  · rw [show (3 * a + 2 + 2) / 3 = a + 1 by omega, show 3 * a + 2 + 1 - (a + 1) = 2 * a + 2 by omega]; nlinarith

omit H in
lemma fifth_le {m : ℕ} (hm : 22 ≤ m) : 4 * m * (m + 5) ≤ 25 * ((m + 9) / 5 * (m + 1 - (m + 9) / 5)) := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 5 ∧ m = 5 * a + b := ⟨m / 5, m % 5, by omega, by omega⟩
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [show (5 * a + 0 + 9) / 5 = a + 1 by omega, show 5 * a + 0 + 1 - (a + 1) = 4 * a by omega]; nlinarith
  · rw [show (5 * a + 1 + 9) / 5 = a + 2 by omega, show 5 * a + 1 + 1 - (a + 2) = 4 * a by omega]; nlinarith
  · rw [show (5 * a + 2 + 9) / 5 = a + 2 by omega, show 5 * a + 2 + 1 - (a + 2) = 4 * a + 1 by omega]; nlinarith
  · rw [show (5 * a + 3 + 9) / 5 = a + 2 by omega, show 5 * a + 3 + 1 - (a + 2) = 4 * a + 2 by omega]; nlinarith
  · rw [show (5 * a + 4 + 9) / 5 = a + 2 by omega, show 5 * a + 4 + 1 - (a + 2) = 4 * a + 3 by omega]; nlinarith

omit H in
lemma arith_third {m u A S f : ℕ} (hm : 22 ≤ m) (hu : 3 ≤ u) (hD : S + 2 * m + A + 10 ≤ m * (m + 1 + (u + 3)))
    (hA : 3 * m ≤ A) (h1 : (u + 2) * f ≤ S) (h2 : m * (2 * m + 3) ≤ 9 * f) : False := by
  have h3 := Nat.mul_le_mul_left (u + 2) h2
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  zify at *
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) v) (Nat.cast_nonneg (α := ℤ) n),
    mul_nonneg (Nat.cast_nonneg (α := ℤ) v) (sq_nonneg (n : ℤ)), sq_nonneg (n : ℤ)]

omit H in
lemma arith_fifth {m u A S f o : ℕ} (hm : 22 ≤ m) (hu : 9 ≤ u)
    (hD : S + 2 * m + A + 10 ≤ m * (m + 1 + (u + 3))) (hA : 3 * m ≤ A) (ho : m ≤ o) (h1 : o + (u + 1) * f ≤ S)
    (h2 : 4 * m * (m + 5) ≤ 25 * f) : False := by
  have h3 := Nat.mul_le_mul_left (u + 1) h2
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  zify at *
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) v) (Nat.cast_nonneg (α := ℤ) n),
    mul_nonneg (Nat.cast_nonneg (α := ℤ) v) (sq_nonneg (n : ℤ)), sq_nonneg (n : ℤ)]

set_option maxHeartbeats 1000000 in
/-- **The numbers do not allow too many parts.** -/
theorem parts_le (hF : Few m J J₁) (hm : 8 ≤ m) (Q : Pocket E m w z₀ g) (hw : w ∈ K) (hN : nb E w ⊆ K)
    (hg : ∀ k < 3, g k ∈ K) (hP : Parts E K P) (h2 : 2 * P.card + 3 ≤ K.card) :
    P.card + (m + 4) ≤ K.card + 1 := by
  by_contra hcon
  push Not at hcon
  have hK := H.card_rest hw hN
  set t := (rest E w K).card with ht
  -- it is enough to look at `t - 1` parts
  obtain ⟨P', hs, hc⟩ := exists_subset_card_eq (by omega : t - 1 ≤ P.card)
  have ht3 : 3 ≤ t := by
    have : (range 3).image g ⊆ rest E w K := fun y hy => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      have hk := mem_range.1 hk
      exact mem_rest.2 ⟨hg k hk, (Q.off k hk).1, (Q.off k hk).2⟩
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    exact Q.rot.inj i (by omega) j (by omega) h
  have hP' := hP.mono hs
  have hG := H.bound_G hm Q hw hN hg hP'
  have hD := H.bound_D hm Q hw hN hg hP'
  rw [hc] at hG
  rw [← ht] at hG hD
  have htm : t ≤ m := by omega
  obtain ⟨u, hu⟩ : ∃ u, t = u + 3 := ⟨t - 3, by omega⟩
  -- the smallest part
  obtain ⟨C₀, hC₀, hmin⟩ := exists_min_image P' card (card_pos.1 (by omega))
  have hB := H.bound_B hw hN hP' hC₀
  have hC : ∀ C ∈ P'.erase C₀, 2 * m + 2 ≤ 2 * C.card + 3 * J + t := fun C hC => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hC
    have := H.bound_C hw hN hP' h2 hC₀ h1
    have := hmin C h2
    omega
  rw [← ht] at hB
  have hcomp : ∀ C ∈ P', m ≤ Cᶜ.card := fun C hC =>
    le_trans (by omega) (card_le_card (fun x hx => mem_compl.2 fun h => hP'.out C hC x h hx : K ⊆ Cᶜ))
  have h1 : m ≤ out E C₀ := by
    have := H.out_simple le_rfl (by omega) C₀ (card_pos.2 (hP'.ne _ hC₀)) (by have := hcomp _ hC₀; omega)
    simpa using this
  have hsum : ∀ φ : ℕ, (∀ C ∈ P'.erase C₀, φ ≤ out E C) → out E C₀ + (u + 1) * φ ≤ ∑ C ∈ P', out E C := by
    intro φ hφ
    rw [← add_sum_erase _ _ hC₀]
    refine Nat.add_le_add_left ?_ _
    have := card_nsmul_le_sum _ _ _ hφ
    rwa [card_erase_of_mem hC₀, hc, smul_eq_mul, show t - 1 - 1 = u + 1 by omega] at this
  have large : 3 * J + 5 ≤ m → 10 ≤ m → J₁ = 2 → False := by
    rintro hJ hm10 rfl
    -- `t` is large
    have h3 : m ≤ t + J + 1 := by
      by_contra h3
      push Not at h3
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt h3
      rw [show t - 1 = u + 2 by omega] at hG
      subst he
      rw [hu] at hG hJ
      nlinarith
    have h4 : ∀ C ∈ P'.erase C₀, 4 * (m - 3) ≤ out E C := fun C hC' => by
      have := hC C hC'
      have := H.out_simple (k := 4) (by norm_num) (by omega) C (by omega)
        (by have := hcomp C (mem_of_mem_erase hC'); omega)
      rwa [show m + 1 - 4 = m - 3 by omega] at this
    have h5 := hsum _ h4
    obtain ⟨n, hn⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    rw [hn] at h5 hD h1 htm h3 hJ
    rw [Nat.add_sub_cancel] at h5
    rw [hu] at hD htm h3
    nlinarith
  have hJ1 : 2 ≤ J₁ := by
    obtain ⟨f, R⟩ := H.rot z₀
    rw [← H.cod₁ z₀ (f 1) (R.at' 1)]
    have : ({f 0, f 2} : Finset V) ⊆ nb E z₀ ∩ nb E (f 1) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.2 ⟨mem_nb.2 (R.at' 0), mem_nb.2 (H.symm _ _ (R.next 0))⟩
      · exact mem_inter.2 ⟨mem_nb.2 (R.at' 2), mem_nb.2 (R.next 1)⟩
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_pair fun h => absurd (R.inj 0 (by omega) 2 (by omega) h) (by norm_num)]
  rcases hF with ⟨h3, h4, h5⟩ | ⟨hJ, hJ', hm22, hmod⟩
  · exact large h4 h5 h3
  rcases hJ1.eq_or_lt with h3 | hJ3
  · exact large (by omega) (by omega) h3.symm
  have hall : ∀ φ : ℕ, (∀ C ∈ P', φ ≤ out E C) → (u + 2) * φ ≤ ∑ C ∈ P', out E C := fun φ hφ => by
    have := card_nsmul_le_sum _ _ _ hφ
    rwa [hc, smul_eq_mul, show t - 1 = u + 2 by omega] at this
  rcases lt_or_ge t 6 with ht6 | ht6
  · -- few points: the estimate (E)
    have hr : 2 ≤ t - 1 := by omega
    -- `J` may be replaced by `m / 5`
    have H5 : Surf G E m (m / 5) J₁ := ⟨H.arc, H.symm, H.cod₁, fun x y h h' =>
      (H.cod x y h h').trans (by omega), H.rot⟩
    set k := m - m / 5 - (t - 1) with hk
    have hbig : ∀ i : ℕ, k ≤ i → i + 2 ≤ 2 * k → Big m (m / 5 : ℕ) J₁ (t - 1 : ℕ) i := fun i h1 h2 =>
      big_all hm22 hmod hJ' hJ3 hr (by omega) h1 h2
    have hkm : m * (m + (t - 1)) < (t - 1) * (k * m) + m * J₁ + 10 := by
      have h3 : 3 * m + 1 ≤ 4 * k + 13 := by omega
      have h4 : m + (t - 1) ≤ (t - 1) * k + J₁ := by
        have := Nat.mul_le_mul_right k hr
        omega
      have := Nat.mul_le_mul_left m h4
      nlinarith
    have key : ∀ C ∈ P', m * (m + (t - 1)) < (t - 1) * out E C + m * J₁ + 10 := fun C hC =>
      H5.out_big (by omega) (by omega) hkm hbig C (by
        have := H5.bound_B hw hN hP' hC
        omega) (by have := hcomp C hC; omega)
    have h3 := sum_le_sum fun C hC => Nat.succ_le_of_lt (key C hC)
    simp only [Nat.succ_eq_add_one, sum_add_distrib, sum_const, hc, smul_eq_mul, ← mul_sum] at h3
    have h4 : (t - 1) * (m * (m + (t - 1)) + 1) ≤ (t - 1) * (∑ C ∈ P', out E C + m * J₁ + 10) := by
      calc _ = (t - 1) * (m * (m + (t - 1))) + (t - 1) * 1 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h5 := Nat.le_of_mul_le_mul_left h4 (by omega)
    rw [show m + 1 + t = m + (t - 1) + 2 by omega, mul_add] at hD
    omega
  have h8 : 3 * m ≤ m * J₁ := by rw [mul_comm]; exact Nat.mul_le_mul_left m hJ3
  rcases le_or_gt (3 * (J + t)) (2 * m + 3) with h3 | h3
  · -- all parts have at least a third of the degree
    set k := (m + 2) / 3 with hk
    have h4 := hall _ fun C hC => H.out_simple (k := k) (by omega) (by omega) C (by
      have := H.bound_B hw hN hP' hC
      omega) (by have := hcomp C hC; omega)
    have h5 := third_le hm22
    rw [← hk] at h5
    rw [hu] at hD
    exact arith_third (by omega) (by omega) hD h8 h4 h5
  · -- all parts but one have more than a fifth of the degree
    set k := (m + 9) / 5 with hk
    have h4 := hsum _ fun C hC' => H.out_simple (k := k) (by omega) (by omega) C (by
      have := hC C hC'
      omega) (by have := hcomp C (mem_of_mem_erase hC'); omega)
    have h5 := fifth_le hm22
    rw [← hk] at h5
    rw [hu] at hD
    exact arith_fifth (by omega) (by omega) hD h8 h1 h4 h5

end
end Surf
end VertexLink
