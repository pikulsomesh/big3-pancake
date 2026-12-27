import VertexLink.Numbers

/-! The numbers for Theorem D of `lovasz/VERTEX_LINK.md`. They are for the graph of twin pairs, of degree `n`. -/

namespace VertexLink

open Finset

/-- `r` parts of `i` points each send out more than `T` arcs, by the estimate (E). -/
def BigT (n J J₁ r T i : ℤ) : Prop :=
  0 < r * i * n - T ∧ i * r * (1 + J₁) ≤ 2 * (r * i * n - T) + i * J * r ∧
  i * (1 + J₁) * r * (r * i * n - T) + r * r * i ^ 3 * J <
    (r * i * n - T) ^ 2 + i * J * r * (r * i * n - T) + r * r * i * i * J

private lemma twin_2 {p q s : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 64 ≤ 4 * p + q) (hs : 0 ≤ s)
    (hs' : s ≤ 3 / 4 * (4 * p + q) + 2) :
    (3 / 4 * (4 * p + q) - 1 + s) * (1 + (2 + p)) * 2 * (2 * (3 / 4 * (4 * p + q) - 1 + s) * (4 * p + q) - (4 * p + q) * ((4 * p + q) - 1 - (2 + p))) + 4 * (3 / 4 * (4 * p + q) - 1 + s) ^ 3 * (((4 * p + q) + 8) / 4) <
      (2 * (3 / 4 * (4 * p + q) - 1 + s) * (4 * p + q) - (4 * p + q) * ((4 * p + q) - 1 - (2 + p))) ^ 2 + (3 / 4 * (4 * p + q) - 1 + s) * (((4 * p + q) + 8) / 4) * 2 * (2 * (3 / 4 * (4 * p + q) - 1 + s) * (4 * p + q) - (4 * p + q) * ((4 * p + q) - 1 - (2 + p))) + 4 * (3 / 4 * (4 * p + q) - 1 + s) ^ 2 * (((4 * p + q) + 8) / 4) := by
  have h : 0 ≤ 4 * p + q - 64 := by linarith
  have h1 := mul_nonneg h (pow_nonneg hq 3)
  have h2 := mul_nonneg h (mul_nonneg (pow_nonneg hq 2) hp)
  have h3 := mul_nonneg h (mul_nonneg hq (pow_nonneg hp 2))
  have h4 := mul_nonneg h (pow_nonneg hp 3)
  have h5 := mul_nonneg h hq
  have h6 := mul_nonneg h hp
  have h7 := mul_nonneg hp hq
  have h8 := mul_nonneg h (pow_nonneg hq 2)
  have h9 := mul_nonneg h (pow_nonneg hp 2)
  have h10 := mul_nonneg h h7
  have p1 := pow_nonneg hq 4
  have p2 := mul_nonneg (pow_nonneg hq 3) hp
  have p3 := mul_nonneg (pow_nonneg hq 2) (pow_nonneg hp 2)
  have p4 := mul_nonneg hq (pow_nonneg hp 3)
  have p5 := pow_nonneg hp 4
  have q1 := pow_nonneg hq 2
  have q2 := pow_nonneg hp 2
  have q3 := pow_nonneg hq 3
  have q4 := pow_nonneg hp 3
  have q5 := mul_nonneg (pow_nonneg hq 2) hp
  have q6 := mul_nonneg hq (pow_nonneg hp 2)
  have hA : 0 < 36*p^4 + 30*p^3*q - 48*p^3 + 17*p^2*q^2/2 - 38*p^2*q + 244*p^2 + 7*p*q^3/8 - 19*p*q^2/2 + 118*p*q - 104*p + q^4/64 - 3*q^3/4 + 57*q^2/4 - 26*q + 16 := by linarith
  have hB : 0 ≤ 84*p^3 + 65*p^2*q - 128*p^2 + 65*p*q^2/4 - 64*p*q + 180*p + 21*q^3/16 - 8*q^2 + 45*q - 40 := by linarith
  have hC : 0 ≤ 16*p^2 + 12*p*q - 104*p + 2*q^2 - 26*q + 16 := by linarith
  have hK : 0 ≤ 4*p + q + 8 := by linarith
  have e1 := mul_nonneg hB hs
  have e2 := mul_nonneg hC (pow_nonneg hs 2)
  have e3 := mul_nonneg (mul_nonneg hK (pow_nonneg hs 2)) (sub_nonneg.2 hs')
  linarith

private lemma twin_4 {p q s : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hn : 64 ≤ 4 * p + q) (hs : 0 ≤ s)
    (hs' : s ≤ 3 / 4 * (4 * p + q) + 2) :
    (3 / 4 * (4 * p + q) - 2 + s) * (1 + (2 + p)) * 4 * (4 * (3 / 4 * (4 * p + q) - 2 + s) * (4 * p + q) - (4 * p + q) * ((4 * p + q) - 0 - (2 + p))) + 16 * (3 / 4 * (4 * p + q) - 2 + s) ^ 3 * (((4 * p + q) + 8) / 4) <
      (4 * (3 / 4 * (4 * p + q) - 2 + s) * (4 * p + q) - (4 * p + q) * ((4 * p + q) - 0 - (2 + p))) ^ 2 + (3 / 4 * (4 * p + q) - 2 + s) * (((4 * p + q) + 8) / 4) * 4 * (4 * (3 / 4 * (4 * p + q) - 2 + s) * (4 * p + q) - (4 * p + q) * ((4 * p + q) - 0 - (2 + p))) + 16 * (3 / 4 * (4 * p + q) - 2 + s) ^ 2 * (((4 * p + q) + 8) / 4) := by
  have h : 0 ≤ 4 * p + q - 64 := by linarith
  have h1 := mul_nonneg h (pow_nonneg hq 3)
  have h2 := mul_nonneg h (mul_nonneg (pow_nonneg hq 2) hp)
  have h3 := mul_nonneg h (mul_nonneg hq (pow_nonneg hp 2))
  have h4 := mul_nonneg h (pow_nonneg hp 3)
  have h5 := mul_nonneg h hq
  have h6 := mul_nonneg h hp
  have h7 := mul_nonneg hp hq
  have h8 := mul_nonneg h (pow_nonneg hq 2)
  have h9 := mul_nonneg h (pow_nonneg hp 2)
  have h10 := mul_nonneg h h7
  have p1 := pow_nonneg hq 4
  have p2 := mul_nonneg (pow_nonneg hq 3) hp
  have p3 := mul_nonneg (pow_nonneg hq 2) (pow_nonneg hp 2)
  have p4 := mul_nonneg hq (pow_nonneg hp 3)
  have p5 := pow_nonneg hp 4
  have q1 := pow_nonneg hq 2
  have q2 := pow_nonneg hp 2
  have q3 := pow_nonneg hq 3
  have q4 := pow_nonneg hp 3
  have q5 := mul_nonneg (pow_nonneg hq 2) hp
  have q6 := mul_nonneg hq (pow_nonneg hp 2)
  have hA : 0 < 864*p^4 + 900*p^3*q - 2016*p^3 + 349*p^2*q^2 - 1596*p^2*q + 2400*p^2 + 239*p*q^3/4 - 418*p*q^2 + 1240*p*q - 1536*p + 61*q^4/16 - 145*q^3/4 + 160*q^2 - 384*q + 384 := by linarith
  have hB : 0 ≤ 720*p^3 + 592*p^2*q - 1296*p^2 + 160*p*q^2 - 700*p*q + 1312*p + 57*q^3/4 - 94*q^2 + 328*q - 512 := by linarith
  have hC : 0 ≤ 64*p^2 + 48*p*q - 368*p + 8*q^2 - 92*q + 160 := by linarith
  have hK : 0 ≤ 16*p + 4*q + 32 := by linarith
  have e1 := mul_nonneg hB hs
  have e2 := mul_nonneg hC (pow_nonneg hs 2)
  have e3 := mul_nonneg (mul_nonneg hK (pow_nonneg hs 2)) (sub_nonneg.2 hs')
  linarith

instance (n J J₁ r T i : ℤ) : Decidable (BigT n J J₁ r T i) := by unfold BigT; infer_instance

/-- The estimate for `n ≥ 64`. -/
lemma bigT_large {n J J₁ r i e : ℤ} (hr : r = 2 ∧ e = 1 ∨ r = 4 ∧ e = 0) (hn : 64 ≤ n) (h0 : 2 ≤ J₁)
    (h1 : 4 * J₁ ≤ n + 8) (hJ0 : 0 ≤ J) (hJ : 4 * J ≤ n + 8) (h2 : 3 * n ≤ 4 * (i + 2 - e)) (h3 : 2 * i ≤ 3 * n) :
    BigT n J J₁ r (n * (n - e - J₁)) i := by
  have a1 : (0 : ℚ) ≤ J₁ - 2 := by have : (2 : ℚ) ≤ J₁ := by exact_mod_cast h0
                                   linarith
  have a2 : (0 : ℚ) ≤ n - 4 * (J₁ - 2) := by have : (4 * J₁ : ℚ) ≤ n + 8 := by exact_mod_cast h1
                                             linarith
  have a3 : (64 : ℚ) ≤ n := by exact_mod_cast hn
  have a4 : (3 * n : ℚ) ≤ 4 * (i + 2 - e) := by exact_mod_cast h2
  have a5 : (2 * i : ℚ) ≤ 3 * n := by exact_mod_cast h3
  have a6 : (0 : ℚ) ≤ J := by exact_mod_cast hJ0
  have a7 : (0 : ℚ) ≤ (n + 8) / 4 - J := by have : (4 * J : ℚ) ≤ n + 8 := by exact_mod_cast hJ
                                            linarith
  have key : ∀ q f : ℚ, (r : ℚ) = q → (e : ℚ) = f → (q = 2 ∧ f = 1 ∨ q = 4 ∧ f = 0) →
      ((i : ℚ) * (1 + J₁) * q * (q * i * n - n * (n - f - J₁)) + q * q * i ^ 3 * ((n + 8) / 4) <
      (q * i * n - n * (n - f - J₁)) ^ 2 + i * ((n + 8) / 4) * q * (q * i * n - n * (n - f - J₁)) +
        q * q * i ^ 2 * ((n + 8) / 4)) → BigT n J J₁ r (n * (n - e - J₁)) i := by
    intro q f hq hf hq' h
    set w : ℚ := (J₁ : ℚ) with hw
    set M : ℚ := (n : ℚ) with hM
    set I : ℚ := (i : ℚ) with hI'
    rw [hf] at a4
    have hI : 0 < I := by rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have hq0 : 0 ≤ q := by rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    set X := q * I * M - M * (M - f - w) with hX
    have hX0 : 0 < X := by rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    -- `J` may be replaced by its bound, or `X` is large
    have g1 : 0 < X := hX0
    have g2 : I * q * (1 + w) ≤ 2 * X + I * J * q := by
      have : 0 ≤ I * J * q := mul_nonneg (mul_nonneg hI.le a6) hq0
      rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have g3 : I * (1 + w) * q * X + q * q * I ^ 3 * J < X ^ 2 + I * J * q * X + q * q * I * I * J := by
      rcases le_total (X + q * I) (q * I ^ 2) with h4 | h4
      · have b2 := mul_nonneg (mul_nonneg a7 (mul_nonneg hq0 hI.le)) (sub_nonneg.2 h4)
        nlinarith
      · have b2 := mul_nonneg (mul_nonneg a6 (mul_nonneg hq0 hI.le)) (sub_nonneg.2 h4)
        have b3 : I * (1 + w) * q < X := by
          have : I * q * (1 + w) + q * I < q * I ^ 2 := by
            have h5 : 0 < I - 2 - w := by rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
            have := mul_pos (mul_pos (by rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num : 0 < q) hI) h5
            nlinarith
          linarith
        have b4 := mul_lt_mul_of_pos_right b3 hX0
        nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hX, ← hq, ← hf] at g1; simp only [hw, hM, hI'] at g1; exact_mod_cast g1
    · rw [hX, ← hq, ← hf] at g2; simp only [hw, hM, hI'] at g2; exact_mod_cast g2
    · rw [hX, ← hq, ← hf] at g3; simp only [hw, hM, hI'] at g3; exact_mod_cast g3
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine key 2 1 (by norm_num) (by norm_num) (Or.inl ⟨rfl, rfl⟩) ?_
    have := twin_2 (p := (J₁ : ℚ) - 2) (q := (n : ℚ) - 4 * (J₁ - 2)) (s := (i : ℚ) + 1 - 3 / 4 * n) a1 a2 (by linarith)
      (by push_cast at a4; linarith) (by linarith)
    convert this using 1 <;> ring
  · refine key 4 0 (by norm_num) (by norm_num) (Or.inr ⟨rfl, rfl⟩) ?_
    have := twin_4 (p := (J₁ : ℚ) - 2) (q := (n : ℚ) - 4 * (J₁ - 2)) (s := (i : ℚ) + 2 - 3 / 4 * n) a1 a2 (by linarith)
      (by push_cast at a4; linarith) (by linarith)
    convert this using 1 <;> ring

/-- The finite check, for one `n`. -/
def twinCheck (n : ℕ) : Bool :=
  (List.range ((n + 8) / 4 - 1)).all fun w => (List.range (n - (n + 8) / 4)).all fun x =>
    decide (BigT n ((n + 8) / 4 : ℕ) (w + 2 : ℕ) 2 (n * (n - 1 - (w + 2 : ℕ))) (n + 1 - (n + 8) / 4 + x : ℕ)) &&
    decide (BigT n ((n + 8) / 4 : ℕ) (w + 2 : ℕ) 4 (n * (n - 0 - (w + 2 : ℕ))) (n - (n + 8) / 4 + x : ℕ))

lemma twinCheck_all : ((List.range 56).all fun x => twinCheck (8 + x)) = true := by decide +kernel

/-- The estimate for zero (`e = 1`) or one (`e = 0`) further point in `K`. -/
lemma bigT_all {n J₁ i e : ℕ} (he : e ≤ 1) (hn : 8 ≤ n) (h0 : 2 ≤ J₁) (h1 : 4 * J₁ ≤ n + 8)
    (hi : n + e ≤ i + (n + 8) / 4) (hi' : i + 2 ≤ 2 * (n + e - (n + 8) / 4)) :
    BigT n ((n + 8) / 4 : ℕ) J₁ (4 - 2 * e : ℕ) (n * (n - e - J₁)) i := by
  rcases lt_or_ge n 64 with h | h
  · have h2 := List.all_eq_true.1 twinCheck_all (n - 8) (List.mem_range.2 (by omega))
    rw [show 8 + (n - 8) = n by omega] at h2
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 h2 (J₁ - 2) (List.mem_range.2 (by omega)))
      (i - (n + e - (n + 8) / 4)) (List.mem_range.2 (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.sub_add_cancel h0] at h3
    have : e = 1 ∨ e = 0 := by omega
    rcases this with rfl | rfl
    · have := h3.1
      rw [show n + 1 - (n + 8) / 4 + (i - (n + 1 - (n + 8) / 4)) = i by omega] at this
      exact_mod_cast this
    · have := h3.2
      rw [show n - (n + 8) / 4 + (i - (n + 0 - (n + 8) / 4)) = i by omega] at this
      exact_mod_cast this
  · refine bigT_large ?_ (by exact_mod_cast h) (by exact_mod_cast h0) (by exact_mod_cast h1) (Int.natCast_nonneg _) ?_ ?_ ?_
    · have : e = 1 ∨ e = 0 := by omega
      rcases this with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · have : 4 * ((n + 8) / 4) ≤ n + 8 := by omega
      exact_mod_cast this
    · have : 3 * n + 4 * e ≤ 4 * (i + 2) := by omega
      have : (3 * n + 4 * e : ℤ) ≤ 4 * (i + 2) := by exact_mod_cast this
      linarith
    · have : 2 * i ≤ 3 * n := by omega
      exact_mod_cast this

/-- Two or more further points in `K`: the simple cut bound is enough. `2 ≤ k ≤ k₂` are bounds for the parts. -/
def cutCheck (n t : ℕ) : Bool :=
  let K := (n + 2) / 3
  let k := min (n + 1 - (n + 8) / 4 - t) K
  let k₂ := min (max 2 ((2 * n + 3 - 3 * ((n + 8) / 4) - t) / 2)) K
  (decide (2 ≤ k) && decide (n * (n + t - 3) < (2 * t + 2) * (k * (n + 1 - k)))) ||
    decide (n * (n + t - 3) < n + 2 * t * (k₂ * (n + 1 - k₂)))

lemma cutCheck_all : ((List.range 56).all fun x => (List.range (x + 4)).all fun t =>
    x % 3 == 1 || cutCheck (8 + x) (t + 2)) = true := by decide +kernel

lemma cutCheck_big {n t : ℕ} (hn : 64 ≤ n) (ht : 2 ≤ t) (ht' : t + 3 ≤ n) : cutCheck n t = true := by
  unfold cutCheck
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  set K := (n + 2) / 3 with hK
  set J := (n + 8) / 4 with hJ
  rcases le_or_gt K (n + 1 - J - t) with h | h
  · left
    rw [min_eq_right h]
    refine ⟨by omega, ?_⟩
    have h1 := Surf.third_le (m := n) (by omega)
    rw [← hK] at h1
    have h2 := Nat.mul_le_mul_left (2 * t + 2) h1
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show n + (2 + u) - 3 = n + u - 1 by omega]
    have h3 : n + u - 1 ≤ n + u := Nat.sub_le _ _
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : 9 * (n * (n + u)) < (2 * (2 + u) + 2) * (n * (2 * n + 3)) := by nlinarith [Nat.zero_le (n * n * u), Nat.zero_le (n * u)]
    nlinarith
  · right
    set k₂ := min (max 2 ((2 * n + 3 - 3 * J - t) / 2)) K with hk
    have h1 : n ≤ 8 * k₂ + 8 := by omega
    have h2 : k₂ ≤ K := min_le_right _ _
    have h3 : 5 * n ≤ 12 * t + 24 := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (by omega : k₂ ≤ n + 1)
    have h4 : n + 1 - k₂ = e := by omega
    rw [h4]
    have h5 : 2 * n ≤ 3 * e := by omega
    have h6 : (n - 8) * (2 * n) ≤ 24 * (k₂ * e) := by
      calc _ ≤ (8 * k₂) * (3 * e) := Nat.mul_le_mul (by omega) h5
        _ = _ := by ring
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 64 + v - 8 = 56 + v by omega] at h6
    have h7 : 64 + v + t - 3 ≤ 125 + 2 * v := by omega
    have h8 := Nat.mul_le_mul_left (64 + v) h7
    have h9 : 24 ≤ t := by omega
    have h10 := Nat.mul_le_mul h9 h6
    nlinarith

lemma cutCheck_ok {n t : ℕ} (hn : 8 ≤ n) (h3 : n % 3 ≠ 0) (ht : 2 ≤ t) (ht' : t + 3 ≤ n) : cutCheck n t = true := by
  rcases lt_or_ge n 64 with h | h
  · have h1 := List.all_eq_true.1 (List.all_eq_true.1 cutCheck_all (n - 8) (List.mem_range.2 (by omega))) (t - 2)
      (List.mem_range.2 (by omega))
    rw [show 8 + (n - 8) = n by omega, Nat.sub_add_cancel ht, Bool.or_eq_true, beq_iff_eq] at h1
    exact h1.resolve_left (by omega)
  · exact cutCheck_big h ht ht'

end VertexLink
