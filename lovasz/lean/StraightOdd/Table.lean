import StraightOdd.Scheme

/-! A checker for the inequalities of `Rules` when `n` is 5 or 7. The pay of a block minus what it needs is a
linear program in the numbers of triples; a certificate is a vector of multipliers, and `chk` checks it with
integers. Weights from `2n + 1` on are replaced by `2n + 1` or `2n + 2`. -/

namespace StraightOdd

/-- The best lower bound of a cut from the list `K` of pairs `(k, C)` with `CutOk n k C`. -/
def cv (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], i, pi, j, pj => max (i * (2 * n + 1 - i) / 2 - pi) (j * (2 * n + 1 - j) / 2 - pj)
  | (k, C) :: K, i, pi, j, pj => max (cv n K i pi j pj)
      (max (if k ≤ i ∧ k ≤ j + 1 then C - pi else 0) (if k ≤ j ∧ k ≤ i + 1 then C - pj else 0))

lemma half_cut {n i pi : ℕ} {c : ℚ} (h0 : 0 ≤ c) (h : (i : ℚ) * (2 * n + 1 - i) / 2 - pi ≤ c) :
    ((i * (2 * n + 1 - i) / 2 - pi : ℕ) : ℚ) ≤ c := by
  rcases Nat.eq_zero_or_pos (i * (2 * n + 1 - i) / 2 - pi) with h1 | h1
  · rw [h1]; simpa using h0
  refine le_trans ?_ h
  have h2 : i ≤ 2 * n + 1 := by
    by_contra h2
    rw [Nat.sub_eq_zero_of_le (by omega : 2 * n + 1 ≤ i)] at h1; simp at h1
  rw [Nat.cast_sub (by omega)]
  have h3 : ((i * (2 * n + 1 - i) / 2 : ℕ) : ℚ) ≤ (i * (2 * n + 1 - i) : ℕ) / 2 := Nat.cast_div_le
  rw [Nat.cast_mul, Nat.cast_sub h2] at h3
  push_cast at h3; linarith

lemma CF.cv {n i pi j pj : ℕ} {c : ℚ} (h : CF n i pi j pj c) (h0 : 0 ≤ c) :
    ∀ K : List (ℕ × ℕ), (∀ x ∈ K, CutOk n x.1 x.2) → (cv n K i pi j pj : ℚ) ≤ c
  | [], _ => by
    rw [StraightOdd.cv, Nat.cast_max]; exact max_le (half_cut h0 h.sl) (half_cut h0 h.sr)
  | (k, C) :: K, hK => by
    have h1 := CF.cv h h0 K fun x hx => hK x (List.mem_cons_of_mem _ hx)
    have h2 := hK (k, C) List.mem_cons_self
    have h3 : ∀ p : ℕ, (C : ℚ) - p ≤ c → ((C - p : ℕ) : ℚ) ≤ c := fun p hp => by
      rcases le_total p C with h4 | h4
      · rwa [Nat.cast_sub h4]
      · rw [Nat.sub_eq_zero_of_le h4]; simpa using h0
    rw [StraightOdd.cv, Nat.cast_max, Nat.cast_max]
    refine max_le h1 (max_le ?_ ?_) <;> split_ifs with h4
    · exact h3 _ (h.kl k C h2 h4.1 h4.2)
    · simpa using h0
    · exact h3 _ (h.kr k C h2 h4.1 h4.2)
    · simpa using h0

/-- `i'` may replace `i`. -/
def Cap (n i' i : ℕ) : Prop := i' = i ∨ 2 * n + 1 ≤ i' ∧ i' ≤ i

lemma Cap.le {n i' i : ℕ} (h : Cap n i' i) : i' ≤ i := by rcases h with h | h <;> omega

lemma Cap.half {n i' i : ℕ} (h : Cap n i' i) (p : ℕ) :
    i' * (2 * n + 1 - i') / 2 - p ≤ i * (2 * n + 1 - i) / 2 - p := by
  rcases h with h | h
  · rw [h]
  · rw [Nat.sub_eq_zero_of_le h.1]; simp

lemma cv_cap {n i' i j' j pi pj : ℕ} (hi : Cap n i' i) (hj : Cap n j' j) :
    ∀ K : List (ℕ × ℕ), cv n K i' pi j' pj ≤ cv n K i pi j pj
  | [] => max_le_max (hi.half _) (hj.half _)
  | (k, C) :: K => by
    have h1 := hi.le
    have h2 := hj.le
    rw [cv, cv]
    refine max_le_max (cv_cap hi hj K) (max_le_max ?_ ?_) <;> split_ifs <;> omega

/-- The replacement. -/
def capN (n i : ℕ) : ℕ := if i < 2 * n + 1 then i else 2 * n + 1 + (i - (2 * n + 1)) % 2

lemma capN_spec (n i : ℕ) : Cap n (capN n i) i ∧ capN n i % 2 = i % 2 ∧ capN n i < 2 * n + 3 := by
  unfold capN Cap; split_ifs <;> omega

lemma Cap.add {n i' i : ℕ} (h : Cap n i' i) (a b : ℕ) : Cap n (a + i' + b) (a + i + b) := by
  unfold Cap at *; omega

/-- A part of the block: its weight, its heavy vertices, its degree, its lines, and the bounds for `Q`. -/
structure Prt where
  /-- weight -/
  k : ℕ
  /-- heavy vertices -/
  p : ℕ
  /-- degree -/
  D : ℤ
  /-- for the multiplier `k` the payment is at least `a + α t - β Q` -/
  ln : ℤ → ℤ × ℤ × ℤ
  /-- lower bound of `Q` -/
  q0 : ℤ
  /-- upper bound of `Q` -/
  q1 : ℤ

/-- The meaning of `Prt`. -/
structure Prt.Sem (W : ℤ) (x : Prt) (t Q pay : ℚ) : Prop where
  t0 : 0 ≤ t
  q0 : (x.q0 : ℚ) ≤ Q
  q1 : Q ≤ x.q1
  ln : ∀ k : ℤ, 0 ≤ k → k ≤ W → ((x.ln k).1 : ℚ) + (x.ln k).2.1 * t - (x.ln k).2.2 * Q ≤ W * pay

/-- The multipliers. -/
structure Cert where
  /-- light cut -/
  lL : ℤ
  /-- cut around the single vertices -/
  l1 : ℤ
  /-- cut around the block -/
  l2 : ℤ
  /-- cut around the single vertices and the first part -/
  l3 : ℤ
  /-- cut around the single vertices and the second part -/
  l4 : ℤ
  /-- line of the first part -/
  k1 : ℤ
  /-- line of the second part -/
  k2 : ℤ
  /-- degree of the first part -/
  v1 : ℤ
  /-- degree of the second part -/
  v2 : ℤ

/-- The least value of `c * x` for `lo ≤ x ≤ hi`. -/
def bx (c lo hi : ℤ) : ℤ := if 0 ≤ c then c * lo else c * hi

lemma bx_le {c lo hi : ℤ} {x : ℚ} (h1 : (lo : ℚ) ≤ x) (h2 : x ≤ hi) : (bx c lo hi : ℚ) ≤ c * x := by
  unfold bx; split_ifs with h
  · push_cast; exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast h)
  · push_cast; exact mul_le_mul_of_nonpos_left h2 (by exact_mod_cast (not_le.1 h).le)

/-- The check of one certificate. `C0` to `C4` are the cuts, `e` is the least number of triples outside for each
point of the single vertices. -/
def chk (n : ℕ) (W g m : ℤ) (x y : Prt) (full : Bool) (s p need C0 C1 C2 C3 C4 e : ℕ) (c : Cert) : Bool :=
  let a := x.ln c.k1
  let b := y.ln c.k2
  let s4 := c.l1 + c.l2 + c.l3 + c.l4
  let ccl := W - c.lL - s4
  let ct2 := b.2.1 - c.lL - c.l1 + c.l2 - c.l3 + c.l4 + c.v2
  decide (0 ≤ c.lL) && decide (0 ≤ c.l1) && decide (0 ≤ c.l2) && decide (0 ≤ c.l3) && decide (0 ≤ c.l4) &&
  decide (0 ≤ c.k1) && decide (0 ≤ c.k2) && decide (0 ≤ c.v1) && decide (0 ≤ c.v2) &&
  decide (c.k1 ≤ W) && decide (c.k2 ≤ W) && (decide (s = 0) || decide (0 ≤ ccl)) &&
  (full || (decide (c.l2 = 0) && decide (c.l4 = 0) && decide (c.v2 = 0) && decide (0 ≤ ct2))) &&
  decide (need * W ≤ g * p + a.1 + b.1 + c.lL * (C0 - (2 * n - 2) * p) + c.l1 * C1 + c.l2 * (C2 - x.D - y.D) +
    c.l3 * (C3 - x.D) + c.l4 * (C4 - y.D) - c.v1 * x.D - c.v2 * y.D +
    (if 0 ≤ ccl then ccl * (s * e : ℕ) else 0) + bx (m + c.lL - s4) (2 * p * e : ℕ) ((2 * n - 2) * p) +
    bx (a.2.1 - c.lL - c.l1 + c.l2 + c.l3 - c.l4 + c.v1) 0 x.D + bx ct2 0 y.D +
    bx (-a.2.2 + c.l2 + c.l3 + 2 * c.v1) x.q0 x.q1 + bx (-b.2.2 + c.l2 + c.l4 + 2 * c.v2) y.q0 y.q1)

lemma chk_sound {n : ℕ} {W g m : ℤ} (hW : 0 < W) {x y : Prt} {full : Bool} {s p need C0 C1 C2 C3 C4 e : ℕ} {c : Cert}
    (h : chk n W g m x y full s p need C0 C1 C2 C3 C4 e c = true)
    {cl ch P t₁ Q₁ pay₁ t₂ Q₂ pay₂ : ℚ} (hx : x.Sem W t₁ Q₁ pay₁) (hy : y.Sem W t₂ Q₂ pay₂)
    (hP : cl * W + g * p + m * ch ≤ P * W) (cl0 : ((s * e : ℕ) : ℚ) ≤ cl) (cls : s = 0 → cl = 0)
    (ch0 : ((2 * p * e : ℕ) : ℚ) ≤ ch) (ch1 : ch ≤ (2 * n - 2) * p)
    (c0 : (C0 : ℚ) ≤ cl + ((2 * n - 2) * p - ch) + (t₁ + t₂)) (c1 : (C1 : ℚ) ≤ cl + ch + (t₁ + t₂))
    (c2 : full = true → (C2 : ℚ) ≤ cl + ch + ((x.D - t₁ - Q₁) + (y.D - t₂ - Q₂)))
    (c3 : (C3 : ℚ) ≤ cl + ch + (x.D - t₁ - Q₁) + t₂)
    (c4 : full = true → (C4 : ℚ) ≤ cl + ch + (y.D - t₂ - Q₂) + t₁)
    (d1 : t₁ + 2 * Q₁ ≤ x.D) (d2 : full = true → t₂ + 2 * Q₂ ≤ y.D) (q1 : 0 ≤ Q₁) (q2 : 0 ≤ Q₂) :
    (need : ℚ) ≤ P + (pay₁ + pay₂) := by
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, h1⟩, h2⟩, h3⟩, h4⟩, k1⟩, k2⟩, v1⟩, v2⟩, k1'⟩, k2'⟩, hs⟩, hf⟩, ht⟩ := h
  have a1 := hx.ln c.k1 k1 k1'
  have a2 := hy.ln c.k2 k2 k2'
  generalize x.ln c.k1 = a at a1 ht
  generalize y.ln c.k2 = b at a2 ht hf
  obtain ⟨a, α, β⟩ := a
  obtain ⟨b, α', β'⟩ := b
  dsimp only at a1 a2 ht hf
  have hL' : (0 : ℚ) ≤ c.lL := by exact_mod_cast hL
  have h1' : (0 : ℚ) ≤ c.l1 := by exact_mod_cast h1
  have h2' : (0 : ℚ) ≤ c.l2 := by exact_mod_cast h2
  have h3' : (0 : ℚ) ≤ c.l3 := by exact_mod_cast h3
  have h4' : (0 : ℚ) ≤ c.l4 := by exact_mod_cast h4
  have v1' : (0 : ℚ) ≤ c.v1 := by exact_mod_cast v1
  have v2' : (0 : ℚ) ≤ c.v2 := by exact_mod_cast v2
  have m0 := mul_le_mul_of_nonneg_left c0 hL'
  have m1 := mul_le_mul_of_nonneg_left c1 h1'
  have m3 := mul_le_mul_of_nonneg_left c3 h3'
  have n1 := mul_le_mul_of_nonneg_left d1 v1'
  have m2 : (c.l2 : ℚ) * C2 ≤ c.l2 * (cl + ch + ((x.D - t₁ - Q₁) + (y.D - t₂ - Q₂))) := by
    rcases hf with hf | hf
    · exact mul_le_mul_of_nonneg_left (c2 hf) h2'
    · rw [hf.1.1.1]; simp
  have m4 : (c.l4 : ℚ) * C4 ≤ c.l4 * (cl + ch + (y.D - t₂ - Q₂) + t₁) := by
    rcases hf with hf | hf
    · exact mul_le_mul_of_nonneg_left (c4 hf) h4'
    · rw [hf.1.1.2]; simp
  have n2 : (c.v2 : ℚ) * (t₂ + 2 * Q₂) ≤ c.v2 * y.D := by
    rcases hf with hf | hf
    · exact mul_le_mul_of_nonneg_left (d2 hf) v2'
    · rw [hf.1.2]; simp
  set s4 := c.l1 + c.l2 + c.l3 + c.l4 with hs4
  have b1 : ((if 0 ≤ W - c.lL - s4 then (W - c.lL - s4) * (s * e : ℕ) else 0 : ℤ) : ℚ) ≤
      ((W - c.lL - s4 : ℤ) : ℚ) * cl := by
    split_ifs with h
    · rw [Int.cast_mul, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left cl0 (by exact_mod_cast h)
    · rcases hs with hs | hs
      · rw [cls hs]; simp
      · exact absurd hs h
  have b2 : (bx (m + c.lL - s4) (2 * p * e : ℕ) ((2 * n - 2) * p) : ℚ) ≤ ((m + c.lL - s4 : ℤ) : ℚ) * ch :=
    bx_le (by rw [Int.cast_natCast]; exact ch0) (by push_cast; exact ch1)
  have b3 : (bx (α - c.lL - c.l1 + c.l2 + c.l3 - c.l4 + c.v1) 0 x.D : ℚ) ≤
      ((α - c.lL - c.l1 + c.l2 + c.l3 - c.l4 + c.v1 : ℤ) : ℚ) * t₁ :=
    bx_le (by simpa using hx.t0) (by linarith)
  have b4 : (bx (α' - c.lL - c.l1 + c.l2 - c.l3 + c.l4 + c.v2) 0 y.D : ℚ) ≤
      ((α' - c.lL - c.l1 + c.l2 - c.l3 + c.l4 + c.v2 : ℤ) : ℚ) * t₂ := by
    rcases hf with hf | hf
    · exact bx_le (by simpa using hy.t0) (by have := d2 hf; linarith)
    · unfold bx; rw [ite_eq_left hf.2, mul_zero, Int.cast_zero]
      exact mul_nonneg (by exact_mod_cast hf.2) hy.t0
  have b5 : (bx (-β + c.l2 + c.l3 + 2 * c.v1) x.q0 x.q1 : ℚ) ≤
      ((-β + c.l2 + c.l3 + 2 * c.v1 : ℤ) : ℚ) * Q₁ := bx_le hx.q0 hx.q1
  have b6 : (bx (-β' + c.l2 + c.l4 + 2 * c.v2) y.q0 y.q1 : ℚ) ≤
      ((-β' + c.l2 + c.l4 + 2 * c.v2 : ℤ) : ℚ) * Q₂ := bx_le hy.q0 hy.q1
  have ht' := (Int.cast_le (R := ℚ)).2 ht
  have hW' : (0 : ℚ) < W := by exact_mod_cast hW
  refine le_of_mul_le_mul_right ?_ hW'
  generalize (if 0 ≤ W - c.lL - s4 then (W - c.lL - s4) * (s * e : ℕ) else 0 : ℤ) = z1 at b1 ht'
  generalize bx (m + c.lL - s4) (2 * p * e : ℕ) ((2 * n - 2) * p) = z2 at b2 ht'
  generalize bx (α - c.lL - c.l1 + c.l2 + c.l3 - c.l4 + c.v1) 0 x.D = z3 at b3 ht'
  generalize bx (α' - c.lL - c.l1 + c.l2 - c.l3 + c.l4 + c.v2) 0 y.D = z4 at b4 ht'
  generalize bx (-β + c.l2 + c.l3 + 2 * c.v1) x.q0 x.q1 = z5 at b5 ht'
  generalize bx (-β' + c.l2 + c.l4 + 2 * c.v2) y.q0 y.q1 = z6 at b6 ht'
  rw [hs4] at b1 b2
  push_cast at ht' b1 b2 b3 b4 b5 b6
  linarith

end StraightOdd
