import EvenRefl.Lifts

/-! A band over a normal subgroup `⟨(cb)^m⟩` of even order: one exploded hexagon and its translates.
The elements of its two points lie on two cycles, and each cycle has every second arc of length `m`. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOverlap
open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G} {m : ℕ}

/-- The relations that are used: `a` inverts `(cb)^m`. -/
structure Rel (a b c : G) (m : ℕ) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  braid : a * b * a = b * a * b
  za : a * (c * b) ^ (m : ℤ) * a = ((c * b) ^ (m : ℤ))⁻¹
  m0 : 0 < m

section
variable (E : Rel a b c m)
include E

lemma sb (t : ℤ) : b * (c * b) ^ t = (c * b) ^ (-t) * b := by
  have h : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left E.b2, inv_eq_of_mul_eq_one_left E.c2, mul_assoc,
      mul_assoc c, E.b2, mul_one]
  have h1 := conj_zpow (i := t) (a := b) (b := c * b)
  rw [h, inv_zpow, ← zpow_neg] at h1
  rw [h1]; group

lemma sc (t : ℤ) : (c * b) ^ t * c = (c * b) ^ (t + 1) * b := by
  rw [zpow_add_one, mul_assoc _ (c * b), mul_assoc c, E.b2, mul_one]

lemma sa (k : ℤ) : a * (c * b) ^ (m * k : ℤ) = (c * b) ^ (-(m * k) : ℤ) * a := by
  have h1 := conj_zpow (i := k) (a := a) (b := (c * b) ^ (m : ℤ))
  rw [inv_eq_of_mul_eq_one_left E.a2, E.za, inv_zpow, ← zpow_mul, ← zpow_neg] at h1
  rw [h1, mul_assoc, E.a2, mul_one]

lemma nab (x : G) (k : ℤ) : x * a * b * (c * b) ^ (m * k : ℤ) = x * (c * b) ^ (m * k : ℤ) * a * b := by
  rw [mul_assoc _ b, sb E, ← mul_neg, ← mul_assoc, mul_assoc x, sa E, ← mul_neg, neg_neg, ← mul_assoc]

lemma nba (x : G) (k : ℤ) : x * b * a * (c * b) ^ (m * k : ℤ) = x * (c * b) ^ (m * k : ℤ) * b * a := by
  rw [mul_assoc _ a, sa E, ← mul_neg, ← mul_assoc, mul_assoc x, sb E, ← mul_neg, neg_neg, ← mul_assoc]

lemma aa' (x : G) : x * a * a = x := by rw [mul_assoc, E.a2, mul_one]
lemma bb' (x : G) : x * b * b = x := by rw [mul_assoc, E.b2, mul_one]
lemma br (x : G) : x * a * b * a = x * b * a * b := by
  rw [show x * a * b * a = x * (a * b * a) by group, E.braid]; group

end

/-- The colours at the two points `xaD`, `xbaD` of a band and at `x`: the hexagon of `x` and its
translates are exploded, the other hexagons at the two points are not changed. -/
structure Bnd (a b c : G) (m : ℕ) (col : G → G) (x : G) : Prop where
  p0 : ∀ k : ℤ, col (x * a * b * (c * b) ^ (m * k : ℤ)) = b ∧
    col (x * a * b * (c * b) ^ (m * k : ℤ) * b) = b
  p1 : ∀ t : ℤ, ¬ (m : ℤ) ∣ t → col (x * a * b * (c * b) ^ t) = a ∧
    col (x * a * b * (c * b) ^ t * b) = a
  q0 : ∀ k : ℤ, col (x * b * a * (c * b) ^ (m * k : ℤ)) = b ∧
    col (x * b * a * (c * b) ^ (m * k : ℤ) * b) = b
  q1 : ∀ t : ℤ, ¬ (m : ℤ) ∣ t → col (x * b * a * (c * b) ^ t) = a ∧
    col (x * b * a * (c * b) ^ t * b) = a
  d : ∀ k : ℤ, col (x * (c * b) ^ (m * k : ℤ)) = c ∧ col (x * (c * b) ^ (m * k : ℤ) * b) = c

/-- The elements of one of the two cycles, `ε = 0, 1`. -/
def Arc (a b c : G) (m : ℕ) (x : G) (ε : ℤ) (y : G) : Prop :=
  (∃ t : ℤ, t / m % 2 = ε ∧ (y = x * a * b * (c * b) ^ t ∨ y = x * a * b * (c * b) ^ (t + 1) * b)) ∨
  (∃ t : ℤ, t / m % 2 = 1 - ε ∧
    (y = x * b * a * (c * b) ^ t ∨ y = x * b * a * (c * b) ^ (t + 1) * b)) ∨
  ∃ k : ℤ, k % 2 = 1 - ε ∧ (y = x * (c * b) ^ (m * k : ℤ) ∨ y = x * (c * b) ^ (m * k : ℤ) * b)

lemma div_succ (hm : 0 < m) {t : ℤ} (h : ¬ (m : ℤ) ∣ t + 1) : (t + 1) / m = t / m := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_add_mul_ediv t m
  have h2 := Int.emod_nonneg t m1.ne'
  have h3 := Int.emod_lt_of_pos t m1
  rw [Int.ediv_eq_iff_of_pos m1]
  have : t % m + 1 ≠ m := fun h' => h ⟨t / m + 1, by rw [mul_add, mul_one]; linarith⟩
  constructor
  · rw [mul_comm]; omega
  · rw [mul_comm]; omega

lemma div_mul (hm : 0 < m) (k : ℤ) : (m * k : ℤ) / m = k ∧ (m * k - 1 : ℤ) / m = k - 1 := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast hm
  refine ⟨Int.mul_ediv_cancel_left _ m1.ne', ?_⟩
  rw [Int.ediv_eq_iff_of_pos m1]
  constructor
  · nlinarith
  · nlinarith

section
variable (E : Rel a b c m) {col : G → G} {x : G}
include E

/-- The elements are closed under the edges of the 2-factor. -/
lemma Arc.step (B : Bnd a b c m col x) {ε : ℤ} {y y' : G}
    (h : Arc a b c m x ε y) (hy : (fac a b c col).Adj y y') : Arc a b c m x ε y' := by
  obtain ⟨u, hu, rfl, hc, -⟩ := Invs.adj_iff hy
  have hc' : col y ≠ u := fun h => hc h.symm
  have D := div_mul (m := m) E.m0
  have S := fun {t} => div_succ (m := m) (t := t) E.m0
  rcases h with ⟨t, ht, rfl | rfl⟩ | ⟨t, ht, rfl | rfl⟩ | ⟨k, hk, rfl | rfl⟩
  · by_cases h : (m : ℤ) ∣ t
    · obtain ⟨k, rfl⟩ := h
      rw [(D k).1] at ht
      rw [(B.p0 k).1] at hc'
      rcases hu with rfl | rfl | rfl
      · refine Or.inr (Or.inl ⟨m * k - 1, by rw [(D k).2]; omega, Or.inr ?_⟩)
        rw [sub_add_cancel, nab E, br E, nba E]
      · exact absurd rfl hc'
      · exact Or.inl ⟨m * k, by rw [(D k).1]; exact ht, Or.inr (by rw [mul_assoc, sc E, ← mul_assoc])⟩
    · rw [(B.p1 t h).1] at hc'
      rcases hu with rfl | rfl | rfl
      · exact absurd rfl hc'
      · refine Or.inl ⟨t - 1, ?_, Or.inr (by rw [sub_add_cancel])⟩
        rw [← S (by rwa [sub_add_cancel]), sub_add_cancel]; exact ht
      · exact Or.inl ⟨t, ht, Or.inr (by rw [mul_assoc, sc E, ← mul_assoc])⟩
  · have hcc : x * a * b * (c * b) ^ (t + 1) * b * c = x * a * b * (c * b) ^ t := by
      rw [mul_assoc _ _ b, ← sc E, ← mul_assoc, mul_assoc, E.c2, mul_one]
    by_cases h : (m : ℤ) ∣ t + 1
    · obtain ⟨k, hk⟩ := h
      have hb := (B.p0 k).2
      rw [hk, hb] at hc'
      have ht' : (k - 1) % 2 = ε := by rw [← (D k).2, ← hk]; simpa using ht
      rcases hu with rfl | rfl | rfl
      · refine Or.inr (Or.inr ⟨k, by omega, Or.inl ?_⟩)
        rw [hk, nab E, bb' E, aa' E]
      · exact absurd rfl hc'
      · exact Or.inl ⟨t, ht, Or.inl hcc⟩
    · rw [(B.p1 _ h).2] at hc'
      rcases hu with rfl | rfl | rfl
      · exact absurd rfl hc'
      · exact Or.inl ⟨t + 1, by rw [S h]; exact ht, Or.inl (bb' E _)⟩
      · exact Or.inl ⟨t, ht, Or.inl hcc⟩
  · by_cases h : (m : ℤ) ∣ t
    · obtain ⟨k, rfl⟩ := h
      rw [(D k).1] at ht
      rw [(B.q0 k).1] at hc'
      rcases hu with rfl | rfl | rfl
      · refine Or.inr (Or.inr ⟨k, ht, Or.inr ?_⟩)
        rw [nba E, aa' E]
      · exact absurd rfl hc'
      · exact Or.inr (Or.inl ⟨m * k, by rw [(D k).1]; exact ht,
          Or.inr (by rw [mul_assoc, sc E, ← mul_assoc])⟩)
    · rw [(B.q1 t h).1] at hc'
      rcases hu with rfl | rfl | rfl
      · exact absurd rfl hc'
      · refine Or.inr (Or.inl ⟨t - 1, ?_, Or.inr (by rw [sub_add_cancel])⟩)
        rw [← S (by rwa [sub_add_cancel]), sub_add_cancel]; exact ht
      · exact Or.inr (Or.inl ⟨t, ht, Or.inr (by rw [mul_assoc, sc E, ← mul_assoc])⟩)
  · have hcc : x * b * a * (c * b) ^ (t + 1) * b * c = x * b * a * (c * b) ^ t := by
      rw [mul_assoc _ _ b, ← sc E, ← mul_assoc, mul_assoc, E.c2, mul_one]
    by_cases h : (m : ℤ) ∣ t + 1
    · obtain ⟨k, hk⟩ := h
      have hb := (B.q0 k).2
      rw [hk, hb] at hc'
      have ht' : (k - 1) % 2 = 1 - ε := by rw [← (D k).2, ← hk]; simpa using ht
      rcases hu with rfl | rfl | rfl
      · refine Or.inl ⟨m * k, by rw [(D k).1]; omega, Or.inl ?_⟩
        rw [hk, nba E, ← br E, aa' E, nab E]
      · exact absurd rfl hc'
      · exact Or.inr (Or.inl ⟨t, ht, Or.inl hcc⟩)
    · rw [(B.q1 _ h).2] at hc'
      rcases hu with rfl | rfl | rfl
      · exact absurd rfl hc'
      · exact Or.inr (Or.inl ⟨t + 1, by rw [S h]; exact ht, Or.inl (bb' E _)⟩)
      · exact Or.inr (Or.inl ⟨t, ht, Or.inl hcc⟩)
  · rw [(B.d k).1] at hc'
    rcases hu with rfl | rfl | rfl
    · refine Or.inl ⟨m * k - 1, by rw [(D k).2]; omega, Or.inr ?_⟩
      rw [sub_add_cancel, nab E, bb' E]
    · exact Or.inr (Or.inr ⟨k, hk, Or.inr rfl⟩)
    · exact absurd rfl hc'
  · rw [(B.d k).2] at hc'
    rcases hu with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨m * k, by rw [(D k).1]; exact hk, Or.inl (nba E _ _).symm⟩)
    · exact Or.inr (Or.inr ⟨k, hk, Or.inl (bb' E _)⟩)
    · exact absurd rfl hc'

lemma Arc.closed (B : Bnd a b c m col x) {ε : ℤ} {y y' : G}
    (h : Arc a b c m x ε y) (hy : (fac a b c col).Reachable y y') : Arc a b c m x ε y' := by
  obtain ⟨w⟩ := hy
  induction w with
  | nil => exact h
  | cons hadj _ ih => exact ih (h.step E B hadj)

/-! ### Paths -/

variable (I : Invs a b c) (h0 : Valid a b c col)
include I h0

/-- Along a point, from `u(cb)^i` to `u(cb)^j b`, if no `b`-edge between is changed or in `C`. -/
lemma run {u : G} {i j : ℤ} (hij : i < j) (C : Set G)
    (h1 : ∀ t, i < t → t < j → col (u * (c * b) ^ t) = a ∧ col (u * (c * b) ^ t * b) = a)
    (h2 : col (u * (c * b) ^ i) ≠ c)
    (hC : ∀ t, i < t → t < j → u * (c * b) ^ t ∉ C ∧ u * (c * b) ^ t * b ∉ C) :
    (cutFac a b c col C).Reachable (u * (c * b) ^ i) (u * (c * b) ^ j * b) := by
  have ec : ∀ t : ℤ, u * (c * b) ^ t * c = u * (c * b) ^ (t + 1) * b := fun t => by
    rw [mul_assoc, sc E, ← mul_assoc]
  have hbc : ∀ z : G, z * c ≠ z * b := fun z h => I.bc (mul_left_cancel h).symm
  have c1 : ∀ t : ℤ, col (u * (c * b) ^ t) ≠ c →
      (cutFac a b c col C).Adj (u * (c * b) ^ t) (u * (c * b) ^ (t + 1) * b) := by
    intro t h
    rw [← ec]
    refine ⟨I.adj h0 (by simp) _ h.symm, fun h => hbc _ h.1, ?_⟩
    rintro ⟨h1, -⟩
    refine hbc (u * (c * b) ^ t * c) ?_
    rw [← h1, mul_assoc _ c c, E.c2, mul_one]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - i - 1 by omega)
  have key : ∀ n : ℕ, i + (n : ℤ) + 1 ≤ j →
      (cutFac a b c col C).Reachable (u * (c * b) ^ i) (u * (c * b) ^ (i + (n : ℤ) + 1) * b) := by
    intro n
    induction n with
    | zero => intro _; simpa using (c1 i h2).reachable
    | succ n ih =>
      intro hj
      push_cast at hj ⊢
      have h3 := h1 (i + n + 1) (by omega) (by omega)
      have h4 := hC (i + n + 1) (by omega) (by omega)
      have h5 : (cutFac a b c col C).Adj (u * (c * b) ^ (i + (n : ℤ) + 1))
          (u * (c * b) ^ (i + (n : ℤ) + 1) * b) :=
        ⟨I.adj h0 (by simp) _ (by rw [h3.1]; exact I.ab.symm), fun h => h4.1 h.2, fun h => h4.2 h.2⟩
      have h6 := (c1 (i + n + 1) (by rw [h3.1]; exact I.ac)).reachable
      rw [show i + ((n : ℤ) + 1) + 1 = i + n + 1 + 1 by ring]
      exact ((ih (by omega)).trans h5.symm.reachable).trans h6
  have := key n (by omega)
  rwa [show i + n + 1 = j by omega] at this

/-- A path of edges `a` and `b` over an exploded hexagon. -/
lemma cross {z : G} (C : Set G) (h2 : col z = c) (h3 : col (z * b) = c)
    (hz : z ∉ C) (hz' : z * b ∉ C) : (cutFac a b c col C).Reachable (z * a) (z * b * a) := by
  have hab : ∀ y : G, y * a ≠ y * b := fun y h => I.ab (mul_left_cancel h)
  have e1 : (cutFac a b c col C).Adj z (z * a) := by
    refine ⟨I.adj h0 (by simp) _ (by rw [h2]; exact I.ac), fun h => hab _ h.1, ?_⟩
    rintro ⟨h, -⟩
    exact hab (z * a) (by rw [← h, aa' E])
  have e2 : (cutFac a b c col C).Adj (z * b) (z * b * a) := by
    refine ⟨I.adj h0 (by simp) _ (by rw [h3]; exact I.ac), fun h => hab _ h.1, ?_⟩
    rintro ⟨h, -⟩
    exact hab (z * b * a) (by rw [← h, aa' E])
  have e3 : (cutFac a b c col C).Adj z (z * b) :=
    ⟨I.adj h0 (by simp) _ (by rw [h2]; exact I.bc), fun h => hz h.2, fun h => hz' h.2⟩
  exact (e1.symm.reachable.trans e3.reachable).trans e2.reachable

end

end EvenSparse
