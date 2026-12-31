import EvenSparse.Loop
import EvenSparse.Combine

/-! The vertices: orbits of the cycles under the subgroup `⟨(cb)^{2m}⟩`. At a point where no hexagon is
changed there is one vertex, at the two points of a simple band there are two. -/

namespace EvenSparse

open HardCase PathTheorem CoreLoop OddOverlap OddOrders
open TheoremD hiding Good Good.const Good.connected
open EvenRefl (RotN)

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {m : ℕ} {col : G → G}

/-- A 2-factor that is invariant under a normal subgroup `⟨(bc)^m⟩` of even order. -/
structure Ctx (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (m : ℕ) (col : G → G) : Prop where
  H : Pts a b c D
  I : Invs a b c
  xb : χ b = -1
  xc : χ c = -1
  O : RotN a b c m
  O2 : RotN a b c (2 * m)
  h0 : Valid a b c col
  inv : ∀ κ ∈ Ker b c m, ∀ x, col (κ * x) = col x

/-- `K`-orbits of cycles. -/
def orb (N : (Ker b c (2 * m)).Normal) (hinv : ∀ κ ∈ Ker b c (2 * m), ∀ x, col (κ * x) = col x) : Setoid G where
  r x y := ∃ κ ∈ Ker b c (2 * m), (fac a b c col).Reachable (κ * x) y
  iseqv := ⟨fun x => ⟨1, one_mem _, by rw [one_mul]⟩, fun {x y} ⟨κ, hκ, h⟩ => ⟨κ⁻¹, inv_mem hκ, by
      have := reach_mul (hinv _ (inv_mem hκ)) h
      rw [inv_mul_cancel_left] at this
      exact this.symm⟩, fun {x y z} ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩ => ⟨κ' * κ, mul_mem hκ' hκ, by
      have := reach_mul (hinv _ hκ') h
      rw [← mul_assoc] at this
      exact this.trans h'⟩⟩

/-- The point `zD` has no changed hexagon, or it is on one band. -/
def Nice (a b c : G) (D : Subgroup G) (m : ℕ) (col : G → G) (z : G) : Prop := Circle a D col z ∨
  ∃ x, Bnd a b c m col x ∧ (((z : G) : G ⧸ D) = (x * a : G) ∨ ((z : G) : G ⧸ D) = (x * b * a : G))

namespace Ctx
variable (T : Ctx a b c D χ m col)
include T

lemma inv2 : ∀ κ ∈ Ker b c (2 * m), ∀ x, col (κ * x) = col x := fun κ hκ => T.inv κ (by
  have : Ker b c (2 * m) ≤ Ker b c m := by
    rw [Subgroup.zpowers_le, mul_comm, pow_mul]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
  exact this hκ)

lemma ker_iff {n : ℕ} {κ : G} : κ ∈ Ker b c n ↔ ∃ k : ℤ, κ = (c * b) ^ (n * k : ℤ) := by
  have e : (c * b) ^ n = ((b * c) ^ n)⁻¹ := (turn_inv T.I).symm
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by rw [zpow_mul, zpow_natCast, e, inv_zpow, zpow_neg, inv_inv]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by rw [zpow_mul, zpow_natCast, e, inv_zpow, zpow_neg]⟩

lemma left {n : ℕ} (O : RotN a b c n) {κ : G} (hκ : κ ∈ Ker b c n) (z : G) :
    ∃ k : ℤ, κ * z = z * (c * b) ^ (n * k : ℤ) := by
  have h := O.normal.conj_mem _ hκ z⁻¹
  rw [inv_inv] at h
  obtain ⟨k, hk⟩ := T.ker_iff.1 h
  exact ⟨k, by rw [← hk]; group⟩

lemma right {n : ℕ} (O : RotN a b c n) (k : ℤ) (z : G) :
    ∃ κ ∈ Ker b c n, z * (c * b) ^ (n * k : ℤ) = κ * z := by
  have h := O.normal.conj_mem _ (T.ker_iff.2 ⟨k, rfl⟩) z
  exact ⟨_, h, by group⟩

lemma rel : Rel a b c m := ⟨T.I.a2, T.I.b2, T.I.c2, T.H.braid, by
  have h := conj_a T.I T.H.braid T.O.dvd T.O.normal
  have e : (c * b) ^ (m : ℤ) = ((b * c) ^ m)⁻¹ := by rw [zpow_natCast]; exact (turn_inv T.I).symm
  rw [e, inv_inv, ← h]
  have ha := T.I.a2
  rw [show a * (a * (b * c) ^ m * a) * a = a * a * (b * c) ^ m * (a * a) by simp only [mul_assoc], ha]
  simp, T.O.pos⟩

lemma dvd2 : 2 * m ∣ orderOf (c * b) := by
  have : orderOf (c * b) = orderOf (b * c) := by
    rw [← orderOf_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left T.I.b2, inv_eq_of_mul_eq_one_left T.I.c2]
  rw [this]; exact T.O2.dvd

lemma pt_ker {n : ℕ} (O : RotN a b c n) {κ : G} (hκ : κ ∈ Ker b c n) (z : G) : ((κ * z : G) : G ⧸ D) = z :=
  EvenRefl.mk_ker O T.H hκ z

omit T in
/-- Translates of the elements of a cycle. -/
lemma sh (E : Rel a b c m) {x y : G} {ε : ℤ} (he : ε = 0 ∨ ε = 1) (h : Arc a b c m x ε y) (k : ℤ) :
    Arc a b c m x ((ε + k) % 2) (y * (c * b) ^ (m * k : ℤ)) := by
  have m1 : (m : ℤ) ≠ 0 := by exact_mod_cast E.m0.ne'
  have d1 : ∀ t : ℤ, (t + m * k) / m = t / m + k := fun t => Int.add_mul_ediv_left t k m1
  have d2 : ∀ t : ℤ, (t - m * k) / m = t / m - k := fun t => by
    rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_ediv_left t _ m1]; ring
  have e1 : ∀ (u : G) (t : ℤ), u * (c * b) ^ t * (c * b) ^ (m * k : ℤ) = u * (c * b) ^ (t + m * k : ℤ) :=
    fun u t => by rw [mul_assoc, ← zpow_add]
  have e2 : ∀ (u : G) (t : ℤ), u * (c * b) ^ t * b * (c * b) ^ (m * k : ℤ) =
      u * (c * b) ^ (t - m * k : ℤ) * b := fun u t => by
    rw [mul_assoc _ b, sb E, ← mul_assoc, mul_assoc u, ← zpow_add, sub_eq_add_neg]
  rcases h with ⟨t, ht, rfl | rfl⟩ | ⟨t, ht, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩
  · exact Or.inl ⟨t + m * k, by rw [d1]; omega, Or.inl (e1 _ _)⟩
  · exact Or.inl ⟨t - m * k, by rw [d2]; omega, Or.inr (by rw [e2]; congr 3; ring)⟩
  · exact Or.inr (Or.inl ⟨t + m * k, by rw [d1]; omega, Or.inl (e1 _ _)⟩)
  · exact Or.inr (Or.inl ⟨t - m * k, by rw [d2]; omega, Or.inr (by rw [e2]; congr 3; ring)⟩)
  · exact Or.inr (Or.inr ⟨j + k, by omega, Or.inl (by rw [e1, mul_add])⟩)
  · exact Or.inr (Or.inr ⟨j - k, by omega, Or.inr (by rw [e2, mul_sub])⟩)

/-- Elements of a point. -/
lemma form [Finite G] {z u : G} (h : (z : G ⧸ D) = u) :
    ∃ t : ℤ, z = u * b * (c * b) ^ t ∨ z = u * b * (c * b) ^ t * b := by
  obtain ⟨j, -, h1⟩ := mem_coset T.H (x := z) (u := u * b) (by rw [T.H.pb]; exact h)
  rcases h1 with h1 | h1
  · exact ⟨j, Or.inl (by rw [zpow_natCast]; exact h1)⟩
  · exact ⟨j + 1, Or.inr (by rw [h1, ← zpow_natCast, mul_assoc _ _ c, sc T.rel, ← mul_assoc])⟩

/-- An element of the two points of a band. -/
lemma band_form [Finite G] {x z : G}
    (h : ((z : G) : G ⧸ D) = (x * a : G) ∨ ((z : G) : G ⧸ D) = (x * b * a : G)) :
    ∃ t : ℤ, z = x * a * b * (c * b) ^ t ∨ z = x * a * b * (c * b) ^ t * b ∨
      z = x * b * a * (c * b) ^ t ∨ z = x * b * a * (c * b) ^ t * b := by
  rcases h with h | h
  · obtain ⟨t, h1 | h1⟩ := T.form h
    exacts [⟨t, Or.inl h1⟩, ⟨t, Or.inr (Or.inl h1)⟩]
  · obtain ⟨t, h1 | h1⟩ := T.form (z := z) (u := x * b * a * b) (by rw [T.H.pb]; exact h)
    · exact ⟨t, Or.inr (Or.inr (Or.inl (by rw [h1, bb' T.rel])))⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inr (by rw [h1, bb' T.rel])))⟩

lemma band_arc [Finite G] {x z : G}
    (h : ((z : G) : G ⧸ D) = (x * a : G) ∨ ((z : G) : G ⧸ D) = (x * b * a : G)) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧ Arc a b c m x ε z := by
  obtain ⟨t, h1⟩ := T.band_form h
  exact arc_all T.O.pos t z h1

/-- The same translate modulo `2m`: the same cycle. -/
lemma sh2 {x z κ : G} {ε : ℤ} (he : ε = 0 ∨ ε = 1) (h : Arc a b c m x ε z) (hκ : κ ∈ Ker b c (2 * m)) :
    Arc a b c m x ε (κ * z) := by
  obtain ⟨k, hk⟩ := T.left T.O2 hκ z
  have := sh T.rel he h (2 * k)
  rw [show (ε + 2 * k) % 2 = ε by omega] at this
  rw [hk]
  convert this using 3
  push_cast; ring

/-- The next translate: the other cycle. -/
lemma sh1 {x z : G} {ε : ℤ} (he : ε = 0 ∨ ε = 1) (h : Arc a b c m x ε z) :
    Arc a b c m x (1 - ε) ((c * b) ^ (m : ℤ) * z) := by
  obtain ⟨k, hk⟩ := T.left T.O (κ := (c * b) ^ (m : ℤ)) (T.ker_iff.2 ⟨1, by rw [mul_one]⟩) z
  by_cases hk2 : k % 2 = 0
  · -- then `(cb)^m` would be an even multiple
    exfalso
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    obtain ⟨κ, h1, h2⟩ := T.right T.O2 j z
    rw [hj, show (m * (2 * j) : ℤ) = ((2 * m : ℕ) : ℤ) * j by push_cast; ring, h2] at hk
    have h3 := mul_right_cancel hk
    obtain ⟨i, hi⟩ := T.ker_iff.1 (h3 ▸ h1 : (c * b) ^ (m : ℤ) ∈ Ker b c (2 * m))
    have h4 := pow_eq2 T.dvd2 (u := 1) (by rw [hi] : 1 * (c * b) ^ (m : ℤ) = 1 * (c * b) ^ (((2 * m : ℕ) : ℤ) * i))
    have m1 : (0 : ℤ) < m := by exact_mod_cast T.O.pos
    obtain ⟨l, hl⟩ := h4
    push_cast at hl
    have h5 : (m : ℤ) * 1 = m * (2 * l + 2 * i) := by linarith
    have := mul_left_cancel₀ m1.ne' h5
    omega
  · have := sh T.rel he h k
    rw [show (ε + k) % 2 = 1 - ε by omega] at this
    rwa [hk]

lemma arc_iff {x : G} (B : Bnd a b c m col x) {ε ε' : ℤ} (he : ε = 0 ∨ ε = 1) (he' : ε' = 0 ∨ ε' = 1)
    {z y : G} (h : Arc a b c m x ε z) (h' : Arc a b c m x ε' y) :
    (∃ κ ∈ Ker b c (2 * m), (fac a b c col).Reachable (κ * z) y) ↔ ε = ε' := by
  constructor
  · rintro ⟨κ, hκ, h1⟩
    have h2 := T.sh2 he h hκ
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> try rfl
    · exact absurd h1 (Arc.disj T.H T.xb T.xc T.dvd2 T.rel T.I T.h0 B h2 h')
    · exact absurd h1.symm (Arc.disj T.H T.xb T.xc T.dvd2 T.rel T.I T.h0 B h' h2)
  · rintro rfl
    exact ⟨1, one_mem _, by
      rw [one_mul]
      exact (Arc.reach T.rel T.I T.h0 B h).symm.trans (Arc.reach T.rel T.I T.h0 B h')⟩

/-- A nice element is on the same cycle as its translates. -/
lemma nice_K [Finite G] {z κ : G} (h : Nice a b c D m col z) (hκ : κ ∈ Ker b c (2 * m)) :
    (fac a b c col).Reachable z (κ * z) := by
  rcases h with h | ⟨x, B, h⟩
  · exact h.reach T.I T.h0 T.H.D_eq (T.pt_ker T.O2 hκ z).symm
  · obtain ⟨ε, he, h1⟩ := T.band_arc h
    exact (Arc.reach T.rel T.I T.h0 B h1).symm.trans (Arc.reach T.rel T.I T.h0 B (T.sh2 he h1 hκ))

/-- The way from a nice element to its translate. -/
lemma nice_round [Finite G] {y : G} (h : Nice a b c D m col y) (hy : col y = a) :
    Round a b c (2 * m) col y := by
  intro C hC
  have conj : ∀ κ ∈ Ker b c (2 * m), y⁻¹ * κ * y ∈ Ker b c (2 * m) := fun κ hκ => by
    have := T.O2.normal.conj_mem _ hκ y⁻¹
    rwa [inv_inv] at this
  rcases h with h | ⟨x, B, h⟩
  · refine EvenRefl.arcN T.O2 T.I T.H.b_mem T.H.c_mem T.h0 T.xb T.xc h fun w hw h1 => ?_
    obtain ⟨κ, hκ, h2⟩ := hC _ h1 (h.reach T.I T.h0 T.H.D_eq (QuotientGroup.mk_mul_of_mem _ hw).symm)
    rcases h2 with h2 | h2
    · exact Or.inl (by rw [show w = y⁻¹ * κ * y by rw [mul_assoc, ← h2]; group]; exact conj κ hκ)
    · refine Or.inr ?_
      rw [show w * b = y⁻¹ * κ * y by
        rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, h2, T.H.bb]]
      exact conj κ hκ
  · obtain ⟨t, ht⟩ := T.band_form h
    have hab := T.I.ab
    have hm : ¬ (m : ℤ) ∣ t := by
      rintro ⟨k, rfl⟩
      rcases ht with rfl | rfl | rfl | rfl
      exacts [hab ((B.p0 k).1 ▸ hy).symm, hab ((B.p0 k).2 ▸ hy).symm, hab ((B.q0 k).1 ▸ hy).symm,
        hab ((B.q0 k).2 ▸ hy).symm]
    have := loop_any T.H T.xb T.xc T.dvd2 T.rel T.I T.h0 B hm ht C fun w hw h1 => by
      obtain ⟨κ, hκ, h2⟩ := hC w hw h1
      obtain ⟨k, hk⟩ := T.left T.O2 hκ y
      rw [hk] at h2
      push_cast at h2
      exact ⟨k, h2⟩
    rwa [turn_inv T.I, ← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]

end Ctx

end EvenSparse
