import Explode.Switch

/-! Exploding the point `D` when `D ∩ aDa` contains a reflection `r` that commutes with `ab`, and
`(rb)² ∈ D ∩ aDa`. Over each pair of neighbours of `D` the exploded 2-factor has two cycles, and one of
them passes `D`. -/

namespace EvenOverlap

universe u

open Finset HardCase TheoremD Explode
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `D ∩ aDa` consists of the powers of `(cb)²ⁿ` and their products with the reflection
`r = (cb)ⁿb`, and `ara = brb`. -/
structure Ref (a b c : G) (D : Subgroup G) (n : ℤ) : Prop where
  pos : 0 < n
  rot : ∀ i : ℤ, a * (c * b) ^ i * a ∈ D ↔ 2 * n ∣ i
  ref : ∀ i : ℤ, a * ((c * b) ^ i * b) * a ∈ D ↔ 2 * n ∣ i - n
  cen : a * ((c * b) ^ n * b) * a = b * (c * b) ^ n

/-- the element `x a (cb)ʲ` or `x a (cb)ʲ c` -/
def Seg (a b c x g : G) (j : ℤ) : Prop := g = x * a * (c * b) ^ j ∨ g = x * a * (c * b) ^ j * c

/-- The cycle through `xa`; it passes `D`. -/
def C0 (a b c : G) (n : ℤ) (x g : G) : Prop :=
  (∃ j, Even (j / n) ∧ (Seg a b c x g j ∨ Seg a b c (x * b) g j)) ∨
    ∃ j, n ∣ j ∧ (g = x * (c * b) ^ j ∨ g = x * (c * b) ^ j * b)

/-- The other cycle; it does not pass `D`. -/
def C1 (a b c : G) (n : ℤ) (x g : G) : Prop :=
  ∃ j, Odd (j / n) ∧ (Seg a b c x g j ∨ Seg a b c (x * b) g j)

lemma div_pred {n j : ℤ} (hn : 0 < n) (h : ¬ n ∣ j) : (j - 1) / n = j / n := by
  have h1 := Int.emod_add_mul_ediv j n
  have h2 := Int.emod_nonneg j hn.ne'
  have h3 := Int.emod_lt_of_pos j hn
  have h4 : j % n ≠ 0 := fun h' => h (Int.dvd_of_emod_eq_zero h')
  have h5 : (j / n + 1) * n = n * (j / n) + n := by ring
  rw [Int.ediv_eq_iff_of_pos hn, mul_comm (j / n) n]
  constructor <;> omega

lemma div_mul_pred {n k : ℤ} (hn : 0 < n) : (n * k - 1) / n = k - 1 := by
  rw [Int.ediv_eq_iff_of_pos hn]
  constructor <;> nlinarith

lemma div_mul {n k : ℤ} (hn : 0 < n) : n * k / n = k := Int.mul_ediv_cancel_left _ hn.ne'

section
variable (H : Pts a b c D) (I : Invs a b c) {n : ℤ} (R : Ref a b c D n)
include H

lemma ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
lemma ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
lemma ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2

lemma s_mem (j : ℤ) : (c * b) ^ j ∈ D := D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _

/-- `b` inverts the powers of `cb`. -/
lemma bs (j : ℤ) : b * (c * b) ^ j = (c * b) ^ (-j) * b := by
  have h1 : b * (c * b) ^ j * b⁻¹ = (b * (c * b) * b⁻¹) ^ j := (conj_zpow).symm
  have h2 : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by
    rw [mul_inv_rev, ib H, ic H, mul_assoc, mul_assoc, H.b2, mul_one]
  rw [h2, inv_zpow'] at h1
  rw [← h1, inv_mul_cancel_right]

/-- the other name of an element -/
lemma sc (j : ℤ) : (c * b) ^ j * b = (c * b) ^ (j - 1) * c := by
  rw [zpow_sub_one, mul_inv_rev, ib H, ic H]; simp only [mul_assoc, H.c2, mul_one]

lemma sc' (j : ℤ) : (c * b) ^ j * c * b = (c * b) ^ (j + 1) := by
  rw [zpow_add_one, mul_assoc]

/-- Elements of `D`. -/
lemma D_form {h : G} (hh : h ∈ D) : ∃ j : ℤ, h = (c * b) ^ j ∨ h = (c * b) ^ j * c := by
  have st : ∀ h, (∃ j : ℤ, h = (c * b) ^ j ∨ h = (c * b) ^ j * c) → ∀ y ∈ ({b, c} : Set G),
      ∃ j : ℤ, h * y = (c * b) ^ j ∨ h * y = (c * b) ^ j * c := by
    rintro h ⟨j, rfl | rfl⟩ y (rfl | rfl)
    · exact ⟨j - 1, Or.inr (sc H j)⟩
    · exact ⟨j, Or.inr rfl⟩
    · exact ⟨j + 1, Or.inl (sc' H j)⟩
    · exact ⟨j, Or.inl (by rw [mul_assoc, H.c2, mul_one])⟩
  have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl)
    exacts [ib H, ic H]
  rw [H.D_eq] at hh
  induction hh using Subgroup.closure_induction_right with
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul_right h hh y hy ih => exact st h ih y hy
  | mul_inv_cancel h hh y hy ih => rw [hs y hy]; exact st h ih y hy

lemma xs_notMem {x : G} (hx : x ∈ D) (j : ℤ) : x * a * (c * b) ^ j ∉ D := xa_notMem H hx (s_mem H j)

include R

/-- `a` inverts the rotations of `D ∩ aDa`. -/
lemma a_rot {j : ℤ} (hj : 2 * n ∣ j) : a * (c * b) ^ j * a = (c * b) ^ (-j) := by
  obtain ⟨k, rfl⟩ := hj
  have h0 : a * (c * b) ^ (2 * n) * a⁻¹ = (c * b) ^ (-(2 * n)) := by
    have e : (c * b) ^ (2 * n) = ((c * b) ^ n * b) * (b * (c * b) ^ n) := by
      rw [mul_assoc, ← mul_assoc b b, H.b2, one_mul, ← zpow_add]; congr 1; ring
    have e2 : a * (b * (c * b) ^ n) * a = (c * b) ^ n * b := by
      rw [← R.cen]; simp only [mul_assoc, H.a2, ← mul_assoc a a, one_mul, mul_one]
    calc a * (c * b) ^ (2 * n) * a⁻¹
        = (a * ((c * b) ^ n * b) * a) * (a * (b * (c * b) ^ n) * a) := by
          rw [e, ia H]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
      _ = b * (c * b) ^ (2 * n) * b := by
          rw [R.cen, e2, two_mul, zpow_add]; simp only [mul_assoc]
      _ = _ := by rw [bs H, mul_assoc, H.b2, mul_one]
  have h1 : (a * (c * b) ^ (2 * n) * a⁻¹) ^ k = a * ((c * b) ^ (2 * n)) ^ k * a⁻¹ := conj_zpow
  rw [h0, ← zpow_mul, ← zpow_mul, ia H] at h1
  rw [← h1]; congr 1; ring

/-- The reflections of `D ∩ aDa`. -/
lemma a_ref {j : ℤ} (hj : 2 * n ∣ j - n) : a * ((c * b) ^ j * b) * a = (c * b) ^ (-j) * b := by
  have e : (c * b) ^ j * b = (c * b) ^ (j - n) * ((c * b) ^ n * b) := by
    rw [← mul_assoc, ← zpow_add]; congr 2; ring
  calc a * ((c * b) ^ j * b) * a = (a * (c * b) ^ (j - n) * a) * (a * ((c * b) ^ n * b) * a) := by
        rw [e]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
    _ = _ := by
        rw [a_rot H R hj, R.cen, bs H, ← mul_assoc, ← zpow_add]; congr 2; ring

/-- The switched edges at a neighbour of `D`. -/
lemma tog {x : G} (hx : x ∈ D) (j : ℤ) :
    ((1 : G) : G ⧸ D) ∈ tri a b D (x * a * (c * b) ^ j) ↔ n ∣ j := by
  have e1 : x * a * (c * b) ^ j * a = x * (a * (c * b) ^ j * a) := by simp only [mul_assoc]
  have e2 : x * a * (c * b) ^ j * b * a = x * (a * ((c * b) ^ j * b) * a) := by simp only [mul_assoc]
  rw [one_mem_tri H, e1, e2, D.mul_mem_cancel_left hx, D.mul_mem_cancel_left hx, R.rot, R.ref]
  constructor
  · rintro (h | h | h)
    · exact absurd h (xs_notMem H hx j)
    · exact (Dvd.intro_left 2 rfl).trans h
    · have := (dvd_add_right (dvd_refl n)).2 ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h)
      rwa [add_sub_cancel] at this
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨i, rfl | rfl⟩
    · exact Or.inr (Or.inl ⟨i, by ring⟩)
    · exact Or.inr (Or.inr ⟨i, by ring⟩)

lemma tog' {x : G} (hx : x ∈ D) (j : ℤ) :
    ((1 : G) : G ⧸ D) ∈ tri a b D (x * a * (c * b) ^ j * c) ↔ n ∣ j + 1 := by
  rw [← tog H R hx (j + 1), ← sc' H j, ← mul_assoc, ← mul_assoc, H.tri_b]

omit R in
lemma dvd2 {n j : ℤ} (hn : 0 < n) (h : n ∣ j) : (Even (j / n) → 2 * n ∣ j) ∧ (Odd (j / n) → 2 * n ∣ j - n) := by
  obtain ⟨k, rfl⟩ := h
  rw [div_mul hn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, by ring⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, by ring⟩

omit R in
lemma Seg.symm2 {x g : G} {j : ℤ} : Seg a b c x g j ∨ Seg a b c (x * b) g j ↔
    Seg a b c (x * b) g j ∨ Seg a b c (x * b * b) g j := by
  rw [H.bb]; exact or_comm

/-- `C0` is the same for both points of a pair. -/
lemma C0.symm {x g : G} (h : C0 a b c n x g) : C0 a b c n (x * b) g := by
  rcases h with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
  · exact Or.inl ⟨j, h1, (Seg.symm2 H).1 h2⟩
  · refine Or.inr ⟨-j, (dvd_neg).2 h1, ?_⟩
    have e : x * b * (c * b) ^ (-j) = x * (c * b) ^ j * b := by
      rw [mul_assoc, bs H, neg_neg, mul_assoc]
    rcases h2 with rfl | rfl
    · right; rw [e, H.bb]
    · left; rw [e]

/-- `C0` is closed under the edges at `xaD`. -/
lemma C0_step {x g g' : G} (hx : x ∈ D) {j : ℤ} (hj : Even (j / n)) (hg : Seg a b c x g j)
    (hadj : (fac a b c (ex a b c D)).Adj g g') : C0 a b c n x g' := by
  obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
  have hn := R.pos
  rcases hg with rfl | rfl
  · have hx1 := xs_notMem H hx j
    rw [ex, ite_eq_right hx1] at h1
    rcases hs with rfl | rfl | rfl
    · split_ifs at h1 with h3
      · have h4 := (dvd2 H hn ((tog H R hx j).1 h3)).1 hj
        refine Or.inr ⟨-j, dvd_neg.2 ((tog H R hx j).1 h3), Or.inl ?_⟩
        rw [← a_rot H R h4]; simp only [mul_assoc]
      · exact absurd rfl h1
    · split_ifs at h1 with h3
      · exact absurd rfl h1
      · refine Or.inl ⟨j - 1, ?_, Or.inl (Or.inr ?_)⟩
        · rwa [div_pred hn fun h => h3 ((tog H R hx j).2 h)]
        · rw [mul_assoc (x * a), sc H, ← mul_assoc]
    · exact Or.inl ⟨j, hj, Or.inl (Or.inr rfl)⟩
  · have hx1 : x * a * (c * b) ^ j * c ∉ D := fun h =>
      xs_notMem H hx j ((D.mul_mem_cancel_right H.c_mem).1 h)
    rw [ex, ite_eq_right hx1] at h1
    have e : x * a * (c * b) ^ j * c = x * a * ((c * b) ^ (j + 1) * b) := by
      rw [sc H, add_sub_cancel_right, ← mul_assoc]
    rcases hs with rfl | rfl | rfl
    · split_ifs at h1 with h3
      · have h4 := (tog' H R hx j).1 h3
        have h5 : 2 * n ∣ j + 1 - n := by
          obtain ⟨k, hk⟩ := h4
          have : j / n = k - 1 := by rw [← div_mul_pred (k := k) hn, ← hk, add_sub_cancel_right]
          rw [this] at hj
          obtain ⟨i, hi⟩ := hj
          exact ⟨i, by rw [hk, show k = i + i + 1 by omega]; ring⟩
        refine Or.inr ⟨-(j + 1), dvd_neg.2 h4, Or.inr ?_⟩
        rw [e, show x * s * ((c * b) ^ (j + 1) * b) * s = x * (s * ((c * b) ^ (j + 1) * b) * s) by
          simp only [mul_assoc], a_ref H R h5, ← mul_assoc]
      · exact absurd rfl h1
    · split_ifs at h1 with h3
      · exact absurd rfl h1
      · refine Or.inl ⟨j + 1, ?_, Or.inl (Or.inl ?_)⟩
        · have := div_pred hn fun h => h3 ((tog' H R hx j).2 h)
          rwa [← this, add_sub_cancel_right]
        · rw [mul_assoc (x * a), mul_assoc (x * a), sc' H]
    · exact Or.inl ⟨j, hj, Or.inl (Or.inl (by rw [mul_assoc _ s s, H.c2, mul_one]))⟩

/-- `C0` is closed under the edges. -/
lemma C0_adj {x g g' : G} (hx : x ∈ D) (hg : C0 a b c n x g)
    (hadj : (fac a b c (ex a b c D)).Adj g g') : C0 a b c n x g' := by
  have hn := R.pos
  have hxb := D.mul_mem hx H.b_mem
  rcases hg with ⟨j, hj, h | h⟩ | ⟨j, hj, h2⟩
  · exact C0_step H R hx hj h hadj
  · have := C0.symm H R (C0_step H R hxb hj h hadj)
    rwa [H.bb] at this
  · obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
    have hgD : g ∈ D := by
      rcases h2 with rfl | rfl
      exacts [D.mul_mem hx (s_mem H j), D.mul_mem (D.mul_mem hx (s_mem H j)) H.b_mem]
    rw [ex, ite_eq_left hgD] at h3
    rcases hs with rfl | rfl | rfl
    · obtain ⟨k, rfl⟩ := hj
      rcases Int.even_or_odd' k with ⟨i, rfl | rfl⟩
      · have h4 : 2 * n ∣ -(n * (2 * i)) := ⟨-i, by ring⟩
        have h5 := a_rot H R h4
        rw [neg_neg] at h5
        have e : (c * b) ^ (n * (2 * i)) * s = s * (c * b) ^ (-(n * (2 * i))) := by
          rw [← h5]; simp only [mul_assoc, H.a2, mul_one]
        rcases h2 with rfl | rfl
        · refine Or.inl ⟨-(n * (2 * i)), ?_, Or.inl (Or.inl ?_)⟩
          · rw [show -(n * (2 * i)) = n * (2 * -i) by ring, div_mul hn]; exact even_two_mul _
          · rw [mul_assoc, e, ← mul_assoc]
        · refine Or.inl ⟨n * (2 * i), ?_, Or.inr (Or.inl ?_)⟩
          · rw [div_mul hn]; exact even_two_mul _
          · have h6 : 2 * n ∣ n * (2 * i) := ⟨i, by ring⟩
            have h7 := a_rot H R h6
            have h8 : x * (c * b) ^ (n * (2 * i)) * b = x * b * (c * b) ^ (-(n * (2 * i))) := by
              rw [mul_assoc x b, bs H, neg_neg, mul_assoc]
            rw [h8, ← h7]; simp only [mul_assoc, H.a2, mul_one]
      · have h4 : 2 * n ∣ n * (2 * i + 1) - n := ⟨i, by ring⟩
        have h4' : 2 * n ∣ -(n * (2 * i + 1)) - n := ⟨-i - 1, by ring⟩
        rcases h2 with rfl | rfl
        · -- `x sʲ a = x b a sʲ b`
          refine Or.inl ⟨n * (2 * i + 1) - 1, ?_, Or.inr (Or.inr ?_)⟩
          · rw [div_mul_pred hn, add_sub_cancel_right]; exact even_two_mul _
          · have h7 := a_ref H R h4
            have h8 : x * (c * b) ^ (n * (2 * i + 1)) = x * b * ((c * b) ^ (-(n * (2 * i + 1))) * b) := by
              rw [← bs H, ← mul_assoc, H.bb]
            rw [mul_assoc (x * b * s), ← sc H, h8, ← h7]; simp only [mul_assoc, H.a2, mul_one]
        · refine Or.inl ⟨n * (-(2 * i + 1)) - 1, ?_, Or.inl (Or.inr ?_)⟩
          · rw [div_mul_pred hn]; exact ⟨-i - 1, by ring⟩
          · have h7 := a_ref H R h4'
            rw [neg_neg] at h7
            rw [mul_assoc (x * s), ← sc H, mul_assoc x, ← h7,
              show n * (-(2 * i + 1)) = -(n * (2 * i + 1)) by ring]
            simp only [mul_assoc, H.a2, mul_one]
    · rcases h2 with rfl | rfl
      · exact Or.inr ⟨j, hj, Or.inr rfl⟩
      · exact Or.inr ⟨j, hj, Or.inl (H.bb _)⟩
    · exact absurd rfl h3

/-- `C0` and `C1` are disjoint. -/
lemma C1.not {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {x g : G} (hx : x ∈ D)
    (h : C1 a b c n x g) : ¬ C0 a b c n x g := by
  have hn := R.pos
  have hxb := D.mul_mem hx H.b_mem
  have xs : ∀ j : ℤ, χ ((c * b) ^ j) = 1 := fun j => by simp [xb, xc]
  -- the numbers of one element
  have num : ∀ y i j, Seg a b c y g i → Seg a b c y g j → Odd (i / n) → Odd (j / n) := by
    intro y i j h1 h2
    have k1 : ∀ i j : ℤ, (c * b) ^ i = (c * b) ^ j → Odd (i / n) → Odd (j / n) := by
      intro i j e hi
      have : 2 * n ∣ i - j := by
        rw [← R.rot, zpow_sub, e, mul_inv_cancel, mul_one, H.a2]; exact D.one_mem
      obtain ⟨k, hk⟩ := this
      rw [show i = j + n * (2 * k) by linarith, Int.add_mul_ediv_left _ _ hn.ne'] at hi
      exact (Int.odd_add.1 hi).2 (even_two_mul k)
    have k2 : ∀ i j : ℤ, (c * b) ^ i ≠ (c * b) ^ j * c := by
      intro i j e
      have := congrArg χ e
      rw [map_mul, xs, xs, xc] at this
      exact absurd this (by decide)
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    · exact k1 _ _ (mul_left_cancel h2)
    · rw [mul_assoc (y * a) _ c] at h2; exact (k2 i j (mul_left_cancel h2)).elim
    · rw [mul_assoc (y * a) _ c] at h2; exact (k2 j i (mul_left_cancel h2).symm).elim
    · exact k1 _ _ (mul_left_cancel (mul_right_cancel h2))
  have pt : ∀ y i, Seg a b c y g i → (g : G ⧸ D) = (y * a : G) := by
    rintro y i (rfl | rfl)
    · exact QuotientGroup.mk_mul_of_mem _ (s_mem H i)
    · rw [QuotientGroup.mk_mul_of_mem _ H.c_mem]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H i)
  obtain ⟨i, hi, h⟩ := h
  rintro (⟨j, hj, h'⟩ | ⟨j, -, h'⟩)
  · rw [← Int.not_odd_iff_even] at hj
    rcases h with h | h <;> rcases h' with h' | h'
    · exact hj (num _ _ _ h h' hi)
    · exact H.ne3 x ((pt _ _ h).symm.trans (pt _ _ h'))
    · exact H.ne3 x ((pt _ _ h').symm.trans (pt _ _ h))
    · exact hj (num _ _ _ h h' hi)
  · have hgD : g ∈ D := by
      rcases h' with rfl | rfl
      exacts [D.mul_mem hx (s_mem H j), D.mul_mem (D.mul_mem hx (s_mem H j)) H.b_mem]
    have : ∀ y ∈ D, ∀ i, ¬ Seg a b c y g i := by
      rintro y hy i (rfl | rfl)
      · exact xs_notMem H hy i hgD
      · exact xs_notMem H hy i ((D.mul_mem_cancel_right H.c_mem).1 hgD)
    exact h.elim (this x hx i) (this _ hxb i)

/-- `C0` and `C1` contain everything over the pair. -/
lemma cover {x g : G} (hx : x ∈ D) (hg : rep a D g = (x * a : G) ∨ rep a D g = (x * b * a : G)) :
    C0 a b c n x g ∨ C1 a b c n x g := by
  have hn := R.pos
  have hxb := D.mul_mem hx H.b_mem
  by_cases hgD : g ∈ D
  · left
    have key : ∀ y ∈ D, rep a D g = (y * a : G) → C0 a b c n y g := by
      intro y hy h
      rw [rep, ite_eq_left hgD] at h
      have h1 := QuotientGroup.eq.1 h.symm
      obtain ⟨j, hj⟩ := D_form H (D.mul_mem (D.inv_mem hy) hgD)
      have e : (y * a)⁻¹ * (g * a) = a * (y⁻¹ * g) * a := by
        rw [mul_inv_rev, ia H]; simp only [mul_assoc]
      rw [e] at h1
      rcases hj with hj | hj
      · rw [hj, R.rot] at h1
        exact Or.inr ⟨j, (Dvd.intro_left 2 rfl).trans h1, Or.inl (by rw [← hj, mul_inv_cancel_left])⟩
      · rw [show (c * b) ^ j * c = (c * b) ^ (j + 1) * b by rw [sc H, add_sub_cancel_right]] at hj
        rw [hj, R.ref] at h1
        have := (dvd_add_right (dvd_refl n)).2 ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h1)
        rw [add_sub_cancel] at this
        exact Or.inr ⟨j + 1, this, Or.inr (by rw [mul_assoc, ← hj, mul_inv_cancel_left])⟩
    rcases hg with hg | hg
    · exact key x hx hg
    · have := C0.symm H R (key _ hxb hg)
      rwa [H.bb] at this
  · rw [rep, ite_eq_right hgD] at hg
    have key : ∀ y, (g : G ⧸ D) = (y * a : G) → ∃ j, Seg a b c y g j := by
      intro y h
      obtain ⟨j, hj⟩ := D_form H (QuotientGroup.eq.1 h.symm)
      refine ⟨j, hj.imp (fun h => ?_) fun h => ?_⟩
      · rw [← h, mul_inv_cancel_left]
      · rw [mul_assoc, ← h, mul_inv_cancel_left]
    obtain ⟨j, hj⟩ : ∃ j, Seg a b c x g j ∨ Seg a b c (x * b) g j :=
      hg.elim (fun h => (key _ h).imp fun _ => Or.inl) fun h => (key _ h).imp fun _ => Or.inr
    exact (Int.even_or_odd (j / n)).imp (fun h => Or.inl ⟨j, h, hj⟩) fun h => ⟨j, h, hj⟩

end

end EvenOverlap
