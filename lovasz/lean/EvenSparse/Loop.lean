import EvenSparse.Band

/-! The two cycles of a band: they are different, they contain all elements of the two points, and
each contains with `y` also `y(cb)^{2m}`, on a way that meets no other translate of `y`. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOverlap
open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G} {m : ℕ} {col : G → G} {x : G}

section
variable (E : Rel a b c m)
include E

lemma Bnd.shift (B : Bnd a b c m col x) (j : ℤ) : Bnd a b c m col (x * (c * b) ^ (m * j : ℤ)) := by
  have e1 : ∀ t : ℤ, x * (c * b) ^ (m * j : ℤ) * a * b * (c * b) ^ t =
      x * a * b * (c * b) ^ (m * j + t : ℤ) := fun t => by rw [← nab E, zpow_add, ← mul_assoc]
  have e2 : ∀ t : ℤ, x * (c * b) ^ (m * j : ℤ) * b * a * (c * b) ^ t =
      x * b * a * (c * b) ^ (m * j + t : ℤ) := fun t => by rw [← nba E, zpow_add, ← mul_assoc]
  have e3 : ∀ k : ℤ, (m * j + m * k : ℤ) = m * (j + k) := fun k => by ring
  have e4 : ∀ t : ℤ, ¬ (m : ℤ) ∣ t → ¬ (m : ℤ) ∣ m * j + t := fun t h h' =>
    h ((Int.dvd_add_right (Dvd.intro _ rfl)).1 h')
  refine ⟨fun k => ?_, fun t h => ?_, fun k => ?_, fun t h => ?_, fun k => ?_⟩
  · rw [e1, e3]; exact B.p0 _
  · rw [e1]; exact B.p1 _ (e4 t h)
  · rw [e2, e3]; exact B.q0 _
  · rw [e2]; exact B.q1 _ (e4 t h)
  · rw [mul_assoc x, ← zpow_add, e3]; exact B.d _

/-- `x` and `xb` have the same hexagon. -/
lemma Bnd.flip (B : Bnd a b c m col x) : Bnd a b c m col (x * b) := by
  have e0 : ∀ (u : G) (t : ℤ), u * b * (c * b) ^ t = u * (c * b) ^ (-t) * b := fun u t => by
    rw [mul_assoc, sb E, ← mul_assoc]
  have e1 : ∀ t : ℤ, x * b * a * b * (c * b) ^ t = x * b * a * (c * b) ^ (-t) * b := fun t => e0 _ _
  have e2 : ∀ t : ℤ, x * b * b * a * (c * b) ^ t = x * a * b * (c * b) ^ (-t) * b := fun t => by
    rw [bb' E, ← e0, bb' E]
  have e3 : ∀ k : ℤ, -(m * k : ℤ) = m * (-k) := fun k => by ring
  have e4 : ∀ t : ℤ, ¬ (m : ℤ) ∣ t → ¬ (m : ℤ) ∣ -t := fun t h h' => h (Int.dvd_neg.1 h')
  refine ⟨fun k => ?_, fun t h => ?_, fun k => ?_, fun t h => ?_, fun k => ?_⟩
  · rw [e1, e3, bb' E]; exact (B.q0 _).symm
  · rw [e1, bb' E]; exact (B.q1 _ (e4 t h)).symm
  · rw [e2, e3, bb' E]; exact (B.p0 _).symm
  · rw [e2, bb' E]; exact (B.p1 _ (e4 t h)).symm
  · rw [e0, e3, bb' E]; exact (B.d _).symm

variable (I : Invs a b c) (h0 : Valid a b c col) (B : Bnd a b c m col x)
include I h0 B

/-- From an exploded hexagon along the first point to the second one. -/
lemma leg1 {i k : ℤ} (C : Set G) (hi : m * (k - 1) ≤ i) (hik : i < m * k)
    (hC : ∀ t, i < t → t < m * k → x * a * b * (c * b) ^ t ∉ C ∧ x * a * b * (c * b) ^ t * b ∉ C)
    (hx : x * (c * b) ^ (m * k : ℤ) ∉ C ∧ x * (c * b) ^ (m * k : ℤ) * b ∉ C) :
    (cutFac a b c col C).Reachable (x * a * b * (c * b) ^ i) (x * b * a * (c * b) ^ (m * k : ℤ)) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have hd : ∀ t : ℤ, m * (k - 1) < t → t < m * k → ¬ (m : ℤ) ∣ t := by
    rintro _ h1 h2 ⟨j, rfl⟩
    have := lt_of_mul_lt_mul_left h1 m1.le
    have := lt_of_mul_lt_mul_left h2 m1.le
    omega
  have h1 := run E I h0 (u := x * a * b) hik C (fun t h1 h2 => B.p1 t (hd t (by omega) h2)) (by
    by_cases h : (m : ℤ) ∣ i
    · obtain ⟨j, rfl⟩ := h; rw [(B.p0 j).1]; exact I.bc
    · rw [(B.p1 i h).1]; exact I.ac) hC
  have h2 := cross E I h0 (z := x * (c * b) ^ (m * k : ℤ)) C (B.d k).1 (B.d k).2 hx.1 hx.2
  rw [nab E, bb' E] at h1
  rw [nba E]
  exact h1.trans h2

/-- And back. -/
lemma leg2 {i k : ℤ} (C : Set G) (hi : m * (k - 1) ≤ i) (hik : i < m * k)
    (hC : ∀ t, i < t → t < m * k → x * b * a * (c * b) ^ t ∉ C ∧ x * b * a * (c * b) ^ t * b ∉ C) :
    (cutFac a b c col C).Reachable (x * b * a * (c * b) ^ i) (x * a * b * (c * b) ^ (m * k : ℤ)) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have hd : ∀ t : ℤ, m * (k - 1) < t → t < m * k → ¬ (m : ℤ) ∣ t := by
    rintro _ h1 h2 ⟨j, rfl⟩
    have := lt_of_mul_lt_mul_left h1 m1.le
    have := lt_of_mul_lt_mul_left h2 m1.le
    omega
  have h1 := run E I h0 (u := x * b * a) hik C (fun t h1 h2 => B.q1 t (hd t (by omega) h2)) (by
    by_cases h : (m : ℤ) ∣ i
    · obtain ⟨j, rfl⟩ := h; rw [(B.q0 j).1]; exact I.bc
    · rw [(B.q1 i h).1]; exact I.ac) hC
  refine h1.trans (SimpleGraph.Adj.reachable ?_)
  have hab : ∀ y : G, y * a ≠ y * b := fun y h => I.ab (mul_left_cancel h)
  have e : x * a * b * (c * b) ^ (m * k : ℤ) = x * b * a * (c * b) ^ (m * k : ℤ) * b * a := by
    rw [nba E, ← br E, aa' E, nab E]
  rw [e]
  refine ⟨I.adj h0 (by simp) _ (by rw [(B.q0 k).2]; exact I.ab), fun h => hab _ h.1, ?_⟩
  rintro ⟨h, -⟩
  exact hab (x * b * a * (c * b) ^ (m * k : ℤ) * b * a) (by rw [← h, aa' E])

/-- The last part of the way. -/
lemma leg3 {i k : ℤ} (C : Set G) (hi : 0 < i) (hik : i < m)
    (hC : ∀ t, 0 < t → t < i → x * a * b * (c * b) ^ (m * k + t : ℤ) ∉ C ∧
      x * a * b * (c * b) ^ (m * k + t : ℤ) * b ∉ C) :
    (cutFac a b c col C).Reachable (x * a * b * (c * b) ^ (m * k : ℤ))
      (x * a * b * (c * b) ^ (m * k + i : ℤ) * b) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  refine run E I h0 (by omega) C (fun t h1 h2 => B.p1 t ?_) (by rw [(B.p0 k).1]; exact I.bc)
    fun t h1 h2 => ?_
  · rintro ⟨j, rfl⟩
    have h3 := lt_of_mul_lt_mul_left h1 m1.le
    have h4 : (m * j : ℤ) < m * (k + 1) := by rw [mul_add]; omega
    have := lt_of_mul_lt_mul_left h4 m1.le
    omega
  · have := hC (t - m * k) (by omega) (by omega)
    rwa [show (m * k + (t - m * k) : ℤ) = t by ring] at this

/-! ### Each cycle reaches all its elements -/

omit E I h0 B in
lemma of_cut {C : Set G} {y y' : G} (h : (cutFac a b c col C).Reachable y y') :
    (fac a b c col).Reachable y y' :=
  h.mono fun _ _ (h : (cutFac a b c col C).Adj _ _) => h.1

lemma two_up (k : ℤ) : (fac a b c col).Reachable (x * a * b * (c * b) ^ (m * k : ℤ))
    (x * a * b * (c * b) ^ (m * (k + 2) : ℤ)) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have h1 := leg1 E I h0 B (i := m * k) (k := k + 1) ∅ (le_of_eq (by ring)) (by nlinarith) (by simp)
    (by simp)
  have h2 := leg2 E I h0 B (i := m * (k + 1)) (k := k + 2) ∅ (le_of_eq (by ring)) (by nlinarith)
    (by simp)
  exact of_cut (h1.trans h2)

lemma two_all (k j : ℤ) (h : k % 2 = j % 2) : (fac a b c col).Reachable
    (x * a * b * (c * b) ^ (m * k : ℤ)) (x * a * b * (c * b) ^ (m * j : ℤ)) := by
  have key : ∀ i : ℕ, ∀ k : ℤ, (fac a b c col).Reachable (x * a * b * (c * b) ^ (m * k : ℤ))
      (x * a * b * (c * b) ^ (m * (k + 2 * i) : ℤ)) := by
    intro i k
    induction i with
    | zero => simp
    | succ i ih =>
      have := two_up E I h0 B (k + 2 * i)
      rw [show k + 2 * i + 2 = k + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring] at this
      exact ih.trans this
  rcases le_total k j with h1 | h1
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, j = k + 2 * i := ⟨((j - k) / 2).toNat, by omega⟩
    rw [hi]; exact key i k
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, k = j + 2 * i := ⟨((k - j) / 2).toNat, by omega⟩
    rw [hi]; exact (key i j).symm

omit B in
/-- An arc of a point. -/
lemma arcU {u : G} (p0 : ∀ k : ℤ, col (u * (c * b) ^ (m * k : ℤ)) = b)
    (p1 : ∀ t : ℤ, ¬ (m : ℤ) ∣ t → col (u * (c * b) ^ t) = a ∧ col (u * (c * b) ^ t * b) = a) (t : ℤ) :
    (fac a b c col).Reachable (u * (c * b) ^ (m * (t / m) : ℤ)) (u * (c * b) ^ t) ∧
    (fac a b c col).Reachable (u * (c * b) ^ (m * (t / m) : ℤ)) (u * (c * b) ^ (t + 1) * b) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have h1 := Int.emod_add_mul_ediv t m
  have h2 := Int.emod_nonneg t m1.ne'
  have h3 := Int.emod_lt_of_pos t m1
  have hr : (fac a b c col).Reachable (u * (c * b) ^ (m * (t / m) : ℤ)) (u * (c * b) ^ (t + 1) * b) := by
    refine of_cut (run E I h0 (by omega) ∅ (fun s h4 h5 => p1 s ?_) (by rw [p0]; exact I.bc) (by simp))
    rintro ⟨j, rfl⟩
    have h6 := lt_of_mul_lt_mul_left h4 m1.le
    have h7 : (m * j : ℤ) < m * (t / m + 1) := by rw [mul_add]; omega
    have := lt_of_mul_lt_mul_left h7 m1.le
    omega
  refine ⟨hr.trans (SimpleGraph.Reachable.symm (SimpleGraph.Adj.reachable ?_)), hr⟩
  rw [mul_assoc u _ b, ← sc E, ← mul_assoc]
  refine I.adj h0 (by simp) _ ?_
  by_cases h : (m : ℤ) ∣ t
  · obtain ⟨j, rfl⟩ := h; rw [p0 j]; exact I.bc.symm
  · rw [(p1 t h).1]; exact I.ac.symm

/-- All elements of a cycle. -/
theorem Arc.reach {ε : ℤ} {y : G} (h : Arc a b c m x ε y) :
    (fac a b c col).Reachable (x * a * b * (c * b) ^ (m * ε : ℤ)) y := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have arc := arcU E I h0 (u := x * a * b) (fun k => (B.p0 k).1) B.p1
  have arc' := arcU E I h0 (u := x * b * a) (fun k => (B.q0 k).1) B.q1
  rcases h with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨k, hk, h⟩
  · refine (two_all E I h0 B ε (t / m) (by omega)).trans ?_
    rcases h with rfl | rfl
    exacts [(arc t).1, (arc t).2]
  · have h1 := of_cut (leg2 E I h0 B (i := m * (t / m)) (k := t / m + 1) ∅ (le_of_eq (by ring))
      (by nlinarith) (by simp))
    refine ((two_all E I h0 B ε (t / m + 1) (by omega)).trans h1.symm).trans ?_
    rcases h with rfl | rfl
    exacts [(arc' t).1, (arc' t).2]
  · have h1 := (arc (m * k - 1)).2
    rw [(div_mul E.m0 k).2, sub_add_cancel, nab E x k, bb' E] at h1
    have h2 := (I.adj h0 (s := a) (by simp) (x * (c * b) ^ (m * k : ℤ))
      (by rw [(B.d k).1]; exact I.ac)).symm.reachable
    have h3 := (I.adj h0 (s := b) (by simp) (x * (c * b) ^ (m * k : ℤ))
      (by rw [(B.d k).1]; exact I.bc)).reachable
    have h4 := ((two_all E I h0 B ε (k - 1) (by omega)).trans h1).trans h2
    rcases h with rfl | rfl
    exacts [h4, h4.trans h3]

end

/-! ### The two cycles are different -/

section
variable {D : Subgroup G} {χ : G →* ℤˣ} (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (hdvd : 2 * m ∣ orderOf (c * b))

lemma cb_D (H : Pts a b c D) (t : ℤ) : (c * b) ^ t ∈ D := D.zpow_mem (D.mul_mem H.c_mem H.b_mem) t

lemma mk_s (H : Pts a b c D) (u : G) (t : ℤ) : ((u * (c * b) ^ t : G) : G ⧸ D) = u :=
  QuotientGroup.mk_mul_of_mem u (cb_D H t)

lemma chi_pow (xb : χ b = -1) (xc : χ c = -1) (t : ℤ) : χ ((c * b) ^ t) = 1 := by
  rw [map_zpow, map_mul, xb, xc]; simp

lemma ne_b (xb : χ b = -1) (xc : χ c = -1) (u : G) (s t : ℤ) : u * (c * b) ^ s ≠ u * (c * b) ^ t * b :=
  fun h => by
  have := congrArg χ h
  rw [map_mul χ _ b, map_mul, map_mul, chi_pow xb xc, chi_pow xb xc, xb, mul_one, mul_neg,
    mul_one] at this
  rcases Int.units_eq_one_or (χ u) with h | h <;> rw [h] at this <;> exact absurd this (by decide)

lemma pow_eq2 (hdvd : 2 * m ∣ orderOf (c * b)) {u : G} {s t : ℤ} (h : u * (c * b) ^ s = u * (c * b) ^ t) :
    (2 * m : ℤ) ∣ s - t := by
  have h1 := mul_left_cancel h
  have h2 : (c * b) ^ (s - t) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
  exact (by exact_mod_cast hdvd : ((2 * m : ℕ) : ℤ) ∣ (orderOf (c * b) : ℤ)).trans
    (orderOf_dvd_iff_zpow_eq_one.2 h2) |> fun h => by simpa using h

include H xb xc hdvd

lemma arc_ne (E : Rel a b c m) : ¬ Arc a b c m x 0 (x * a * b * (c * b) ^ (m * 1 : ℤ)) := by
  rintro (⟨t, ht, h | h⟩ | ⟨t, ht, h⟩ | ⟨k, hk, h⟩)
  · obtain ⟨j, hj⟩ := pow_eq2 hdvd h
    have h1 : t = m * (1 - 2 * j) := by linarith
    rw [h1, (div_mul E.m0 _).1] at ht
    omega
  · exact ne_b xb xc _ _ _ h
  · have h1 : ((x * a * b * (c * b) ^ (m * 1 : ℤ) : G) : G ⧸ D) = (x * b * a : G) := by
      rcases h with h | h <;> rw [h]
      exacts [mk_s H _ _, (H.pb _).trans (mk_s H _ _)]
    rw [mk_s H, H.pb] at h1
    exact H.ne3 _ h1
  · have h1 : ((x * a * b * (c * b) ^ (m * 1 : ℤ) : G) : G ⧸ D) = x := by
      rcases h with h | h <;> rw [h]
      exacts [mk_s H _ _, (H.pb _).trans (mk_s H _ _)]
    rw [mk_s H, H.pb] at h1
    exact H.ne1 _ h1.symm

/-- **The two cycles are different.** -/
theorem Arc.disj (E : Rel a b c m) (I : Invs a b c) (h0 : Valid a b c col) (B : Bnd a b c m col x) {y y' : G}
    (h : Arc a b c m x 0 y) (h' : Arc a b c m x 1 y') : ¬ (fac a b c col).Reachable y y' := fun h1 =>
  arc_ne H xb xc hdvd E (Arc.closed E B h (h1.trans (Arc.reach E I h0 B h').symm))

/-! ### The way to the next but one translate -/

/-- From `y` one gets to `y(cb)^{2m}b` without passing other translates of the edge `y, yb`. -/
theorem loop (E : Rel a b c m) (I : Invs a b c) (h0 : Valid a b c col) (B : Bnd a b c m col x) {i : ℤ}
    (i0 : 0 < i) (im : i < m) (C : Set G)
    (hC : ∀ w ∈ C, Arc a b c m x 0 w → ∃ k : ℤ, w = x * a * b * (c * b) ^ (i + 2 * m * k : ℤ) ∨
      w = x * a * b * (c * b) ^ (i + 2 * m * k : ℤ) * b) :
    (cutFac a b c col C).Reachable (x * a * b * (c * b) ^ i) (x * a * b * (c * b) ^ (2 * m + i : ℤ) * b) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have dv : ∀ {t j : ℤ}, (m : ℤ) * j ≤ t → t < m * (j + 1) → t / m = j := fun {t j} h1 h2 => by
    rw [Int.ediv_eq_iff_of_pos m1]; constructor <;> nlinarith
  -- elements of the first point
  have p1 : ∀ t : ℤ, t / m % 2 = 0 → x * a * b * (c * b) ^ t ∈ C → (2 * m : ℤ) ∣ t - i := fun t ht h => by
    obtain ⟨k, h1 | h1⟩ := hC _ h (Or.inl ⟨t, ht, Or.inl rfl⟩)
    · obtain ⟨j, hj⟩ := pow_eq2 hdvd h1
      exact ⟨j + k, by linarith⟩
    · exact absurd h1 (ne_b xb xc _ _ _)
  have p2 : ∀ t : ℤ, (t - 1) / m % 2 = 0 → x * a * b * (c * b) ^ t * b ∈ C → (2 * m : ℤ) ∣ t - i :=
    fun t ht h => by
    obtain ⟨k, h1 | h1⟩ := hC _ h (Or.inl ⟨t - 1, ht, Or.inr (by rw [sub_add_cancel])⟩)
    · exact absurd h1.symm (ne_b xb xc _ _ _)
    · obtain ⟨j, hj⟩ := pow_eq2 hdvd (mul_right_cancel h1)
      exact ⟨j + k, by linarith⟩
  have pp : ∀ {w : G}, w ∈ C → Arc a b c m x 0 w → (w : G ⧸ D) = (x * a : G) := fun h h' => by
    obtain ⟨k, rfl | rfl⟩ := hC _ h h'
    · rw [mk_s H, H.pb]
    · rw [H.pb, mk_s H, H.pb]
  have l1 := leg1 E I h0 B (i := i) (k := 1) C (by omega) (by omega)
    (fun t h1 h2 => ⟨fun h => ?_, fun h => ?_⟩) ⟨fun h => ?_, fun h => ?_⟩
  have l2 := leg2 E I h0 B (i := m * 1) (k := 2) C (le_of_eq (by ring)) (by omega)
    (fun t h1 h2 => ⟨fun h => ?_, fun h => ?_⟩)
  have l3 := leg3 E I h0 B (i := i) (k := 2) C i0 im (fun t h1 h2 => ⟨fun h => ?_, fun h => ?_⟩)
  · have := (l1.trans l2).trans l3
    rwa [mul_comm (m : ℤ) 2] at this
  · obtain ⟨j, hj⟩ := p1 _ (by rw [dv (j := 2) (by omega) (by linarith)]; rfl) h
    have h3 : (2 * m : ℤ) * j < 2 * m * 2 := by linarith
    have h4 : (2 * m : ℤ) * 0 < 2 * m * j := by nlinarith
    have := lt_of_mul_lt_mul_left h3 (by omega)
    have := lt_of_mul_lt_mul_left h4 (by omega)
    obtain rfl : j = 1 := by omega
    omega
  · obtain ⟨j, hj⟩ := p2 _ (by rw [dv (j := 2) (by omega) (by linarith)]; rfl) h
    have h3 : (2 * m : ℤ) * j < 2 * m * 2 := by linarith
    have h4 : (2 * m : ℤ) * 0 < 2 * m * j := by nlinarith
    have := lt_of_mul_lt_mul_left h3 (by omega)
    have := lt_of_mul_lt_mul_left h4 (by omega)
    obtain rfl : j = 1 := by omega
    omega
  · have := pp h (Or.inr (Or.inl ⟨t, by rw [dv (j := 1) (by omega) (by linarith)]; rfl, Or.inl rfl⟩))
    rw [mk_s H] at this
    exact H.ne3 _ this.symm
  · have := pp h (Or.inr (Or.inl ⟨t - 1, by rw [dv (j := 1) (by omega) (by linarith)]; rfl,
      Or.inr (by rw [sub_add_cancel])⟩))
    rw [H.pb, mk_s H] at this
    exact H.ne3 _ this.symm
  · obtain ⟨j, hj⟩ := p1 _ (by rw [dv (j := 0) (by omega) (by linarith)]; rfl) h
    have h3 : (2 * m : ℤ) * j < 2 * m * 1 := by linarith
    have h4 : (2 * m : ℤ) * 0 < 2 * m * j := by linarith
    have := lt_of_mul_lt_mul_left h3 (by omega)
    have := lt_of_mul_lt_mul_left h4 (by omega)
    omega
  · obtain ⟨j, hj⟩ := p2 _ (by rw [dv (j := 0) (by omega) (by linarith)]; rfl) h
    have h3 : (2 * m : ℤ) * j < 2 * m * 1 := by linarith
    have h4 : (2 * m : ℤ) * 0 < 2 * m * j := by linarith
    have := lt_of_mul_lt_mul_left h3 (by omega)
    have := lt_of_mul_lt_mul_left h4 (by omega)
    omega
  · have := pp h (Or.inr (Or.inr ⟨1, rfl, Or.inl rfl⟩))
    rw [mk_s H] at this
    exact H.ne1 _ this
  · have := pp h (Or.inr (Or.inr ⟨1, rfl, Or.inr rfl⟩))
    rw [H.pb, mk_s H] at this
    exact H.ne1 _ this

/-- The same for any element of the two points that is not on the exploded hexagon. -/
theorem loop_any (E : Rel a b c m) (I : Invs a b c) (h0 : Valid a b c col) (B : Bnd a b c m col x) {y : G}
    {t : ℤ} (ht : ¬ (m : ℤ) ∣ t) (hy : y = x * a * b * (c * b) ^ t ∨ y = x * a * b * (c * b) ^ t * b ∨
      y = x * b * a * (c * b) ^ t ∨ y = x * b * a * (c * b) ^ t * b) (C : Set G)
    (hC : ∀ w ∈ C, (fac a b c col).Reachable y w → ∃ k : ℤ, w = y * (c * b) ^ (2 * m * k : ℤ) ∨
      w = y * (c * b) ^ (2 * m * k : ℤ) * b) :
    (cutFac a b c col C).Reachable y (y * (c * b) ^ (2 * m : ℤ) * b) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have eb : ∀ (u : G) (t j : ℤ), u * (c * b) ^ t * b * (c * b) ^ j * b = u * (c * b) ^ (t - j) := fun u t j => by
    rw [mul_assoc _ b, sb E, ← mul_assoc, mul_assoc u, ← zpow_add, bb' E, sub_eq_add_neg]
  have eb' : ∀ (u : G) (t j : ℤ), u * (c * b) ^ t * b * (c * b) ^ j = u * (c * b) ^ (t - j) * b := fun u t j => by
    rw [← eb u t j, bb' E]
  have ea : ∀ (u : G) (t j : ℤ), u * (c * b) ^ t * (c * b) ^ j = u * (c * b) ^ (t + j) := fun u t j => by
    rw [mul_assoc, ← zpow_add]
  -- the first point, both kinds
  have key : ∀ {x : G}, Bnd a b c m col x → ∀ {t : ℤ}, ¬ (m : ℤ) ∣ t → ∀ C : Set G,
      (∀ w ∈ C, (fac a b c col).Reachable (x * a * b * (c * b) ^ t) w → ∃ k : ℤ,
        w = x * a * b * (c * b) ^ (t + 2 * m * k : ℤ) ∨ w = x * a * b * (c * b) ^ (t + 2 * m * k : ℤ) * b) →
      (cutFac a b c col C).Reachable (x * a * b * (c * b) ^ t) (x * a * b * (c * b) ^ (t + 2 * m : ℤ) * b) := by
    intro x B t ht C hC
    have q1 := Int.emod_add_mul_ediv t m
    have q2 := Int.emod_nonneg t m1.ne'
    have q3 := Int.emod_lt_of_pos t m1
    have q4 : t % m ≠ 0 := fun h => ht (Int.dvd_of_emod_eq_zero h)
    have e1 : ∀ s : ℤ, x * (c * b) ^ (m * (t / m) : ℤ) * a * b * (c * b) ^ s =
        x * a * b * (c * b) ^ (m * (t / m) + s : ℤ) := fun s => by rw [← nab E, zpow_add, ← mul_assoc]
    have B' := B.shift E (t / m)
    have := loop H xb xc hdvd E I h0 B' (i := t % m) (by omega) q3 C (fun w hw h => by
      obtain ⟨k, h1⟩ := hC w hw (by
        have h2 : Arc a b c m (x * (c * b) ^ (m * (t / m) : ℤ)) 0 (x * a * b * (c * b) ^ t) :=
          Or.inl ⟨t % m, by rw [Int.ediv_eq_zero_of_lt q2 q3]; rfl, Or.inl (by rw [e1]; congr 2; linarith)⟩
        exact (Arc.reach E I h0 B' h2).symm.trans (Arc.reach E I h0 B' h))
      refine ⟨k, ?_⟩
      rw [e1, show (m * (t / m) + (t % m + 2 * m * k) : ℤ) = t + 2 * m * k by linarith]
      exact h1)
    rwa [e1, e1, show (m * (t / m) + t % m : ℤ) = t by linarith,
      show (m * (t / m) + (2 * m + t % m) : ℤ) = t + 2 * m by linarith] at this
  have key2 : ∀ {x : G}, Bnd a b c m col x → ∀ {t : ℤ}, ¬ (m : ℤ) ∣ t → ∀ {y : G},
      (y = x * a * b * (c * b) ^ t ∨ y = x * a * b * (c * b) ^ t * b) → ∀ C : Set G,
      (∀ w ∈ C, (fac a b c col).Reachable y w → ∃ k : ℤ, w = y * (c * b) ^ (2 * m * k : ℤ) ∨
        w = y * (c * b) ^ (2 * m * k : ℤ) * b) →
      (cutFac a b c col C).Reachable y (y * (c * b) ^ (2 * m : ℤ) * b) := by
    rintro x B t ht y (rfl | rfl) C hC
    · rw [ea]
      refine key B ht C fun w hw h => ?_
      obtain ⟨k, h1⟩ := hC w hw h
      rw [ea] at h1
      exact ⟨k, h1⟩
    · have ht' : ¬ (m : ℤ) ∣ t - 2 * m := fun h => ht (by
        have := dvd_add h (⟨2, by ring⟩ : (m : ℤ) ∣ 2 * m); rwa [sub_add_cancel] at this)
      rw [eb]
      have h2 : (fac a b c col).Reachable (x * a * b * (c * b) ^ (t - 2 * m : ℤ)) (x * a * b * (c * b) ^ t * b) := by
        have := of_cut (key B ht' ∅ (by simp))
        rwa [sub_add_cancel] at this
      have := key B ht' C fun w hw h => by
        obtain ⟨k, h1⟩ := hC w hw (h2.symm.trans h)
        rw [eb, eb'] at h1
        exact ⟨1 - k, by rw [show (t - 2 * m + 2 * m * (1 - k) : ℤ) = t - 2 * m * k by ring]; exact h1.symm⟩
      rw [sub_add_cancel] at this
      exact this.symm
  have e2 : ∀ t : ℤ, x * b * a * b * (c * b) ^ (-t) = x * b * a * (c * b) ^ t * b := fun t => by
    rw [mul_assoc _ b, sb E, neg_neg, ← mul_assoc]
  have hn : ¬ (m : ℤ) ∣ -t := fun h => ht (Int.dvd_neg.1 h)
  rcases hy with h | h | h | h
  · exact key2 B ht (Or.inl h) C hC
  · exact key2 B ht (Or.inr h) C hC
  · exact key2 (B.flip E) hn (Or.inr (by rw [e2, bb' E]; exact h)) C hC
  · exact key2 (B.flip E) hn (Or.inl (by rw [e2]; exact h)) C hC

end

/-! ### The other hexagon through the two points -/

/-- Each element of the first or second point is on one of the two cycles. -/
lemma arc_all (hm : 0 < m) (t : ℤ) (y : G) (hy : y = x * a * b * (c * b) ^ t ∨ y = x * a * b * (c * b) ^ t * b ∨
    y = x * b * a * (c * b) ^ t ∨ y = x * b * a * (c * b) ^ t * b) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ Arc a b c m x ε y := by
  rcases hy with h | h | h | h
  · exact ⟨t / m % 2, by omega, Or.inl ⟨t, rfl, Or.inl h⟩⟩
  · exact ⟨(t - 1) / m % 2, by omega, Or.inl ⟨t - 1, rfl, Or.inr (by rw [sub_add_cancel]; exact h)⟩⟩
  · exact ⟨1 - t / m % 2, by omega, Or.inr (Or.inl ⟨t, by omega, Or.inl h⟩)⟩
  · exact ⟨1 - (t - 1) / m % 2, by omega, Or.inr (Or.inl ⟨t - 1, by omega,
      Or.inr (by rw [sub_add_cancel]; exact h)⟩)⟩

/-- **The second hexagon.** Its elements at the two points are on different cycles. -/
theorem second (E : Rel a b c m) {ρ : G} {M u : ℤ} (hρ : ρ = (c * b) ^ M * b) (hM : ¬ (m : ℤ) ∣ M)
    (hz : a * ρ * a = (c * b) ^ (m * u : ℤ) * ρ) (hu : u % 2 = 1) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ Arc a b c m x ε (x * a * b * ρ) ∧ Arc a b c m x (1 - ε) (x * a * b * ρ * a) := by
  have m1 : (0 : ℤ) < m := by exact_mod_cast E.m0
  have e1 : ρ * a = a * ((c * b) ^ (m * u : ℤ) * ρ) := by
    rw [← hz, ← mul_assoc, ← mul_assoc, E.a2, one_mul]
  have e2 : x * a * b * ρ * a = x * b * a * (c * b) ^ (m * (-u) - M : ℤ) := by
    rw [mul_assoc _ ρ, e1, ← mul_assoc, br E, hρ, ← mul_assoc (_ ^ _), ← zpow_add, mul_assoc _ b,
      ← mul_assoc b, sb E, mul_assoc _ b b, E.b2, mul_one]
    congr 2; ring
  have h1 : (M - 1) / m = M / m := by
    have := div_succ E.m0 (t := M - 1) (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at this; exact this.symm
  have h2 : (m * (-u) - M : ℤ) / m = -u - M / m - 1 := by
    have q1 := Int.emod_add_mul_ediv M m
    have q2 := Int.emod_nonneg M m1.ne'
    have q3 := Int.emod_lt_of_pos M m1
    have q4 : M % m ≠ 0 := fun h => hM (Int.dvd_of_emod_eq_zero h)
    have q5 : 0 < M % m := by omega
    rw [Int.ediv_eq_iff_of_pos m1]
    constructor <;> nlinarith
  refine ⟨M / m % 2, by omega, Or.inl ⟨M - 1, by rw [h1], Or.inr ?_⟩, Or.inr (Or.inl ⟨_, ?_, Or.inl e2⟩)⟩
  · rw [sub_add_cancel, hρ, ← mul_assoc]
  · rw [h2]; omega

end EvenSparse
