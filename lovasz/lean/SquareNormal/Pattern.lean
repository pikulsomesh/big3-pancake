import SquareNormal.Words

/-! The closed word for the family, when `A ≥ 3` and there are at least five lines. It has `4 * A * n` letters,
depends on two numbers `i₁`, `i₂`, and ends at `t ^ e` times its start, with `e = 2 * j * (i₁ + i₂) + 2 * q + j - 1`.
If `A` divides `4 * (i₁ + i₂) + 3` then `t ^ e = t ^ (-2)`, which generates the powers of `t`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

lemma Seg.step {a b c s x g h : G} (hx : x = a ∨ x = b ∨ x = c) (e : ℤ) (H : g * x = s ^ e * h) :
    Seg a b c s {g} g e h 1 := by
  have := (Seg.letter (a := a) (b := b) (c := c) (s := s) hx g).tail e H
  rwa [zero_add] at this

/-- The passes over the lines `(c a) ^ r D`, `r = ν + 1, …, 2`: what they visit. -/
def Pass (a b c : G) (A ν : ℕ) : Set G :=
  {v | ∃ r : ℕ, 2 ≤ r ∧ r < ν + 2 ∧
    ((∃ i : ℤ, -(2 * A) + 1 ≤ i ∧ i ≤ -1 ∧ v = (c * a) ^ r * (b * c) ^ i) ∨
      (∃ i : ℤ, -(2 * A) + 2 ≤ i ∧ i ≤ -1 ∧ v = (c * a) ^ r * (b * c) ^ i * c) ∨ v = (c * a) ^ (r + 1) * (b * c) ^ (1 : ℤ) * c)}

/-- `x` is a translate, by a power of `s`, of an element of `V`. -/
def Hit (s : G) (V : Set G) (x : G) : Prop := ∃ l : ℤ, ∃ v ∈ V, x = s ^ l * v

lemma Hit.left {s x : G} {V : Set G} (h : Hit s V x) (e : ℤ) : Hit s V (s ^ e * x) := by
  obtain ⟨l, v, hv, rfl⟩ := h
  exact ⟨e + l, v, hv, by rw [zpow_add, mul_assoc]⟩

/-- All of the line `u D` is met. -/
def Cv (a b c : G) (V : Set G) (u : G) : Prop := ∀ i : ℤ, Hit (a * b * a * b) V (u * (b * c) ^ i) ∧ Hit (a * b * a * b) V (u * (b * c) ^ i * c)

namespace Fam
variable {a b c : G} [Fintype G] {A n : ℕ} {j q : ℤ} (F : Fam a b c A n j q)
include F

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma rel : Rel a b c (ρ ^ (2 : ℤ)) t j := by
  have ha' : ∀ g, a * (a * g) = g := fun g => by rw [← mul_assoc, F.aa, one_mul]
  have hb' : ∀ g, b * (b * g) = g := fun g => by rw [← mul_assoc, F.bb, one_mul]
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left F.aa
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left F.bb
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left F.cc
  have e2 : ρ ^ (2 : ℤ) = b * (c * (b * c)) := by rw [zpow_ofNat, pow_two, mul_assoc]
  have as : a * t * a⁻¹ = t⁻¹ := by simp only [mul_inv_rev, ai, bi, mul_assoc, ha']
  have bs : b * t * b⁻¹ = t⁻¹ := by simp only [mul_inv_rev, ai, bi, mul_assoc, F.bb, mul_one]
  have aα : a * ρ ^ (2 : ℤ) * a⁻¹ = ρ ^ (2 : ℤ) * t ^ j := by rw [ai]; exact F.aρ
  have bα : b * ρ ^ (2 : ℤ) * b⁻¹ = (ρ ^ (2 : ℤ))⁻¹ := by
    rw [e2]; simp only [mul_inv_rev, bi, ci, mul_assoc, hb']
  have cα : c * ρ ^ (2 : ℤ) * c⁻¹ = (ρ ^ (2 : ℤ))⁻¹ := by
    rw [e2]; simp only [mul_inv_rev, bi, ci, mul_assoc, F.cc, mul_one]
  refine ⟨F.aa, F.bb, F.cc, as, bs, F.ct, bα, cα, ?_, aα, rfl, ?_⟩
  · have hρ : ρ * t * ρ⁻¹ = t⁻¹ := by
      calc ρ * t * ρ⁻¹ = b * (c * t * c⁻¹) * b⁻¹ := by group
        _ = _ := by rw [F.ct, bs]
    simpa using inv_even hρ 1
  · rw [e2]; simp only [mul_assoc]

lemma per {x y : ℤ} (w : ℤ) (h : x = y + 2 * A * w) : ρ ^ x = ρ ^ y := by
  rw [h, zpow_add, zpow_mul, F.ρA, one_zpow, mul_one]

lemma e0 (x : ℤ) : ρ ^ (2 * x) = (ρ ^ (2 : ℤ)) ^ x := zpow_mul _ _ _
lemma ep (x : ℤ) : ρ ^ (2 * x + 1) = (ρ ^ (2 : ℤ)) ^ x * (b * c) := by rw [zpow_add_one, zpow_mul]
lemma em (x : ℤ) : ρ ^ (2 * x - 1) = (ρ ^ (2 : ℤ)) ^ x * (c * b) := by
  rw [zpow_sub_one, zpow_mul, Seg.cb_eq F.bb F.cc]
lemma e1 : ρ ^ (-1 : ℤ) = c * b := by rw [zpow_neg_one, Seg.cb_eq F.bb F.cc]

/-- `a c a (b c) ^ A = t ^ q (c a) ^ (n - 2)`. -/
lemma aca_A {m : ℕ} (hm : n = m + 2) : a * c * a * ρ ^ (A : ℤ) = t ^ q * (c * a) ^ m := by
  have R := F.rel
  have h1 : (c * a) ^ m = a * c * (a * c) * (c * ρ ^ (A : ℤ) * t ^ q) := by
    have e : (c * a) ^ n = c * a * (c * a) * (c * a) ^ m := by rw [hm, add_comm, pow_add, pow_two]
    rw [← F.y, e]; simp only [mul_assoc, R.ra, R.rc]
  obtain ⟨A', hA'⟩ := F.Ao
  have h2 : ρ ^ (A : ℤ) = (ρ ^ (2 : ℤ)) ^ (A' : ℤ) * (b * c) := by rw [hA', ← F.ep]; push_cast; rfl
  rw [h1, h2]
  exact R.id_y _ _

lemma pass (ν p : ℕ) (hp : 2 * A = p + 2) :
    Seg a b c t (Pass a b c A ν) ((c * a) ^ (ν + 2) * ρ ^ (1 : ℤ) * c) (ν % 2 : ℕ)
      ((c * a) ^ 2 * ρ ^ (1 : ℤ) * c) (ν * (2 * p + 2)) := by
  have R := F.rel
  induction ν with
  | zero =>
    rw [zero_mul]
    exact (Seg.nil _).mono (by rintro v ⟨r, h1, h2, -⟩; omega)
  | succ ν ih =>
    have s1 : Seg a b c t _ ((c * a) ^ (ν + 1 + 2) * ρ ^ (1 : ℤ) * c) _ _ _ :=
      Seg.step (x := a) (by simp) ((-1 : ℤ) ^ ν) (h := (c * a) ^ (ν + 2) * ρ ^ (-1 : ℤ)) (by
        have := R.id_a6 (ν + 2)
        rw [zpow_one, F.e1, this, pow_add (-1 : ℤ) ν 2]; norm_num)
    have s2 := Seg.dn1 (a := a) (s := t) F.bb F.cc ((c * a) ^ (ν + 2)) (-1) p
    have s3 : Seg a b c t _ ((c * a) ^ (ν + 2) * ρ ^ (-1 - p : ℤ)) _ _ _ :=
      Seg.step (x := c) (by simp) 0 (h := (c * a) ^ (ν + 2) * ρ ^ (1 : ℤ) * c) (by
        rw [zpow_zero, one_mul, F.per (x := -1 - p) (y := 1) (-1) (by omega)])
    have s4 := ((s1.trans s2).trans s3).trans ih
    have e1 : (-1 : ℤ) ^ ν + 0 + 0 + ((ν % 2 : ℕ) : ℤ) = ((ν + 1) % 2 : ℕ) := by
      rcases Nat.even_or_odd' ν with ⟨m, h | h⟩
      · rw [h, pow_mul]; norm_num
      · rw [h, pow_succ, pow_mul]; norm_num; omega
    have e2 : 1 + 2 * p + 1 + ν * (2 * p + 2) = (ν + 1) * (2 * p + 2) := by ring
    rw [e1, e2] at s4
    refine s4.mono ?_
    rintro v ⟨r, h1, h2, h⟩
    by_cases hr : r = ν + 2
    · subst hr
      rcases h with ⟨i, hi1, hi2, rfl⟩ | ⟨i, hi1, hi2, rfl⟩ | rfl
      · by_cases hi : i = -(2 * A) + 1
        · refine Or.inl (Or.inr ?_)
          rw [Set.mem_singleton_iff]; congr 2; omega
        · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨i, by omega, hi2, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, by omega, hi2, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inr ⟨r, h1, by omega, h⟩

lemma cv_of {V : Set G} (u : G) (lo lo' : ℤ) (h : ∀ i, lo ≤ i → i < lo + 2 * A → Hit t V (u * ρ ^ i))
    (h' : ∀ i, lo' ≤ i → i < lo' + 2 * A → Hit t V (u * ρ ^ i * c)) : Cv a b c V u := by
  have hA : (0 : ℤ) < 2 * A := by
    have := F.Ao.pos; omega
  have key : ∀ lo i : ℤ, lo ≤ lo + (i - lo) % (2 * A) ∧ lo + (i - lo) % (2 * A) < lo + 2 * A ∧
      ρ ^ i = ρ ^ (lo + (i - lo) % (2 * A)) := by
    intro lo i
    have h1 := Int.emod_nonneg (i - lo) hA.ne'
    have h2 := Int.emod_lt_of_pos (i - lo) hA
    have h3 := Int.emod_add_mul_ediv (i - lo) (2 * A)
    exact ⟨by omega, by omega, F.per ((i - lo) / (2 * A)) (by linear_combination -h3)⟩
  intro i
  obtain ⟨k1, k2, k3⟩ := key lo i
  obtain ⟨k4, k5, k6⟩ := key lo' i
  exact ⟨by rw [k3]; exact h _ k1 k2, by rw [k6]; exact h' _ k4 k5⟩

lemma swap (u : G) (e : ℤ) : ∃ e' : ℤ, u * t ^ e = t ^ e' * u := by
  obtain ⟨i, hi⟩ := F.nrm u
  refine ⟨i * e, ?_⟩
  rw [zpow_mul, ← hi, conj_zpow, inv_mul_cancel_right]

lemma cv_mul {V : Set G} {u : G} (h : Cv a b c V u) (e p : ℤ) : Cv a b c V (t ^ e * (u * ρ ^ p)) := by
  intro i
  obtain ⟨h1, h2⟩ := h (p + i)
  rw [zpow_add, ← mul_assoc] at h1 h2
  constructor
  · have := h1.left e
    simpa only [mul_assoc] using this
  · have := h2.left e
    simpa only [mul_assoc] using this

lemma c_zpow (p : ℤ) : c * ρ ^ p = ρ ^ (-p) * c := by
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left F.cc
  have h : c * ρ ^ p * c⁻¹ = ρ ^ (-p) := by
    rw [← conj_zpow, zpow_neg, ← inv_zpow]; congr 1
    rw [ci, mul_inv_rev, ci, inv_eq_of_mul_eq_one_left F.bb, mul_assoc, mul_assoc, F.cc, mul_one]
  rw [← h, inv_mul_cancel_right]

lemma cv_c {V : Set G} {u : G} (h : Cv a b c V u) : Cv a b c V (u * c) := by
  intro i
  obtain ⟨h1, h2⟩ := h (-i)
  constructor
  · rwa [mul_assoc u c, F.c_zpow, ← mul_assoc u]
  · rwa [mul_assoc u c, F.c_zpow, ← mul_assoc u, mul_assoc _ c c, F.cc, mul_one]

/-- If the lines of `(c * a) ^ r` with `0 ≤ r < n` are met, then everything is met. -/
lemma hit_all {V : Set G} (h : ∀ r : ℕ, r < n → Cv a b c V ((c * a) ^ r)) (x : G) : Hit t V x := by
  have yy : (c * a) ^ n * (c * a) ^ n = 1 := by
    rw [F.y]
    obtain ⟨A', hA'⟩ := F.Ao
    have h2 : ρ ^ (A : ℤ) = (ρ ^ (2 : ℤ)) ^ (A' : ℤ) * (b * c) := by rw [hA', ← F.ep]; push_cast; rfl
    rw [h2]; exact F.rel.id_yy _ _
  have hn : (0 : ℤ) < n := by have := F.no.pos; omega
  have h0 : ∀ r : ℤ, Cv a b c V ((c * a) ^ r) := by
    intro r
    obtain ⟨r', hr'⟩ : ∃ r' : ℕ, (r' : ℤ) = r % n := ⟨(r % n).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')⟩
    have h1 := h r' (by have := Int.emod_lt_of_pos r hn; omega)
    have h3 := Int.emod_add_mul_ediv r n
    rw [← h3, ← hr', zpow_add, zpow_natCast, zpow_mul, zpow_natCast]
    rcases Int.even_or_odd' (r / n) with ⟨w, hw | hw⟩
    · rw [hw, zpow_mul, zpow_ofNat, pow_two, yy, one_zpow, mul_one]; exact h1
    · rw [hw, zpow_add_one, zpow_mul, zpow_ofNat, pow_two, yy, one_zpow, one_mul, F.y]
      obtain ⟨e', he'⟩ := F.swap ((c * a) ^ r' * (c * ρ ^ (A : ℤ))) q
      rw [← mul_assoc, he', ← mul_assoc ((c * a) ^ r')]
      exact F.cv_mul (F.cv_c h1) _ _
  obtain ⟨r, m, l, hx | hx⟩ := F.cov x
  · obtain ⟨e', he'⟩ := F.swap ((c * a) ^ r * ρ ^ m) l
    rw [hx, ← mul_assoc, he']
    exact ((h0 r m).1).left e'
  · obtain ⟨e', he'⟩ := F.swap ((c * a) ^ r * (ρ ^ m * b)) l
    have e : ρ ^ m * b = ρ ^ (m + 1) * c := by
      rw [zpow_add_one]; simp only [mul_assoc, F.cc, mul_one]
    rw [hx, ← mul_assoc, he', e, ← mul_assoc ((c * a) ^ r)]
    exact ((h0 r (m + 1)).2).left e'

theorem chain (ν i₁ i₂ m1 m3 m6 m12 m16 m23 m27 : ℕ) (hn : n = ν + 4) (hν : ν % 2 = 1)
    (h1 : 2 * A = m1 + 2 * i₂ + 1)
    (h3 : 2 * A = m3 + 2 * i₁ + 1) (h6 : A = m6 + 2 * i₁ + 1) (h12 : 2 * i₂ = m12 + 1) (h16 : 2 * i₁ = m16 + 1)
    (h23 : A = m23 + 1) (h27 : 2 * A = m27 + 2 + 2 * i₂) :
    ∃ V : Set G, Seg a b c t V (1 * ρ ^ (-2 * i₂ - 1 : ℤ)) (2 * j * (i₁ + i₂) + 2 * q + j - 1)
      (1 * ρ ^ (-2 * i₂ - 1 : ℤ)) (4 * A * n) ∧ ∀ x : G, Hit t V x := by
  have R := F.rel
  have bb := F.bb
  have cc := F.cc
  have ha : a = a ∨ a = b ∨ a = c := Or.inl rfl
  have hb : b = a ∨ b = b ∨ b = c := Or.inr (Or.inl rfl)
  have hc : c = a ∨ c = b ∨ c = c := Or.inr (Or.inr rfl)
  have hA : ((m6 : ℤ) + 2 * i₁ + 1) = A := by omega
  have y2 := F.aca_A (m := ν + 2) (by omega)
  have e1 := F.e1
  have s1 := Seg.dn1 (a := a) (s := t) bb cc 1 (-2 * i₂ - 1) m1
  have s2 := Seg.step (s := t) (g := 1 * ρ ^ (-2 * i₂ - 1 - m1 : ℤ)) ha 0 (h := a * ρ ^ (0 : ℤ)) (by
    rw [F.per (x := -2 * i₂ - 1 - m1) (y := 0) (-1) (by omega)]; simp)
  have s3 := Seg.up1 (a := a) (s := t) bb cc a 0 m3
  have s4 := Seg.step (s := t) (g := a * ρ ^ (0 + m3 : ℤ)) ha (1 + j * i₁) (h := a * c * a * ρ ^ (2 * i₁ + 1 : ℤ) * c) (by
    rw [F.per (x := 0 + m3) (y := 2 * (-i₁) - 1) 1 (by omega), F.em, F.ep]; exact R.id_a1 _)
  have s5 := Seg.step (s := t) (g := a * c * a * ρ ^ (2 * i₁ + 1 : ℤ) * c) hc 0 (h := a * c * a * ρ ^ (2 * i₁ + 1 : ℤ)) (by
    rw [zpow_zero, one_mul, mul_assoc _ c c, cc, mul_one])
  have s6 := (Seg.up1 (a := a) (s := t) bb cc (a * c * a) (2 * i₁ + 1) m6).tail q (k := (c * a) ^ (ν + 2)) (by
    rw [show (2 * i₁ + 1 + m6 : ℤ) = A by omega]; exact y2)
  have s7 := (Seg.alt (s := t) ha hc ((c * a) ^ (ν + 2)) (ν + 1)).tail 0 (k := c * a * ρ ^ (0 : ℤ)) (by
    have h : ∀ m : ℕ, (c * a) ^ (m + 1) * (a * c) ^ m = c * a := by
      intro m
      have h2 : a * c = (c * a)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left F.aa, inv_eq_of_mul_eq_one_left cc]
      rw [h2, inv_pow, pow_succ', mul_inv_cancel_right]
    rw [h]; simp)
  have s8 := Seg.step (s := t) (g := c * a * ρ ^ (0 : ℤ)) ha 0 (h := 1 * ρ ^ (0 : ℤ) * c) (by
    simp only [zpow_zero, one_mul, mul_one, mul_assoc, F.aa])
  have s9 := Seg.step (s := t) (g := 1 * ρ ^ (0 : ℤ) * c) hb 0 (h := 1 * ρ ^ (-1 : ℤ)) (by
    rw [e1]; simp only [zpow_zero, one_mul])
  have s10 := Seg.step (s := t) (g := 1 * ρ ^ (-1 : ℤ)) ha (-1) (h := c * a * ρ ^ (1 : ℤ) * c) (by
    rw [e1, one_mul, zpow_one]; exact R.id_a8)
  have s11 := Seg.step (s := t) (g := c * a * ρ ^ (1 : ℤ) * c) hc 0 (h := c * a * ρ ^ (1 : ℤ)) (by
    rw [zpow_zero, one_mul, mul_assoc _ c c, cc, mul_one])
  have s12 := Seg.up1 (a := a) (s := t) bb cc (c * a) 1 m12
  have s13 := Seg.step (s := t) (g := c * a * ρ ^ (1 + m12 : ℤ)) ha (j * i₂) (h := 1 * ρ ^ (-2 * i₂ : ℤ) * c) (by
    rw [show (1 + m12 : ℤ) = 2 * i₂ by omega, show (-2 * i₂ : ℤ) = 2 * (-i₂) by ring, F.e0, F.e0, one_mul]
    exact R.id_a2 _)
  have s14 := Seg.up2 (a := a) (s := t) bb cc 1 (-2 * i₂) m12
  have s15 := Seg.step (s := t) (g := 1 * ρ ^ (-2 * i₂ + m12 : ℤ) * c) ha (j - 1) (h := a * ρ ^ (-1 : ℤ) * c) (by
    rw [show (-2 * i₂ + m12 : ℤ) = -1 by omega, e1, one_mul]; exact R.id_a3)
  have s16 := Seg.dn2 (a := a) (s := t) bb cc a (-1) m16
  have s17 := Seg.step (s := t) (g := a * ρ ^ (-1 - m16 : ℤ) * c) ha (j * i₁) (h := a * c * a * ρ ^ (2 * i₁ : ℤ)) (by
    rw [show (-1 - m16 : ℤ) = 2 * (-i₁) by omega, F.e0, F.e0]; exact R.id_a4 _)
  have s18 := Seg.dn1 (a := a) (s := t) bb cc (a * c * a) (2 * i₁) m16
  have s19 := Seg.step (s := t) (g := a * c * a * ρ ^ (2 * i₁ - m16 : ℤ)) hc 0 (h := a * c * a * ρ ^ (1 : ℤ) * c) (by
    rw [zpow_zero, one_mul, show (2 * i₁ - m16 : ℤ) = 1 by omega])
  have s20 := Seg.step (s := t) (g := a * c * a * ρ ^ (1 : ℤ) * c) ha (-1) (h := a * ρ ^ (-1 : ℤ)) (by
    rw [e1, zpow_one]; exact R.id_a5)
  have s21 := Seg.step (s := t) (g := a * ρ ^ (-1 : ℤ)) hb 0 (h := a * ρ ^ (0 : ℤ) * c) (by
    rw [e1]; simp only [zpow_zero, one_mul, mul_one, mul_assoc, bb])
  have s22 := Seg.step (s := t) (g := a * ρ ^ (0 : ℤ) * c) ha 0 (h := a * c * a * ρ ^ (0 : ℤ)) (by
    simp only [zpow_zero, one_mul, mul_one])
  have s23 := Seg.dn1 (a := a) (s := t) bb cc (a * c * a) 0 m23
  have s24 := Seg.step (s := t) (g := a * c * a * ρ ^ (0 - m23 : ℤ)) hc q (h := (c * a) ^ (ν + 2) * ρ ^ (1 : ℤ) * c) (by
    rw [F.per (x := 0 - m23) (y := A + 1) (-1) (by omega), zpow_add, zpow_one, ← mul_assoc, y2]
    simp only [mul_assoc])
  have s25 := F.pass ν (2 * m23) (by omega)
  have s26 := Seg.step (s := t) (g := (c * a) ^ 2 * ρ ^ (1 : ℤ) * c) ha (-1) (h := c * a * ρ ^ (-1 : ℤ)) (by
    have := R.id_a6 1
    rw [e1, zpow_one, this]; norm_num)
  have s27 := Seg.dn1 (a := a) (s := t) bb cc (c * a) (-1) m27
  have s28 := Seg.step (s := t) (g := c * a * ρ ^ (-1 - m27 : ℤ)) hc 0 (h := c * a * ρ ^ (2 * i₂ + 1 : ℤ) * c) (by
    rw [zpow_zero, one_mul, F.per (x := -1 - m27) (y := 2 * i₂ + 1) (-1) (by omega)])
  have s29 := Seg.step (s := t) (g := c * a * ρ ^ (2 * i₂ + 1 : ℤ) * c) ha (j * i₂ + 1) (h := 1 * ρ ^ (-2 * i₂ - 1 : ℤ)) (by
    rw [show (-2 * i₂ - 1 : ℤ) = 2 * (-i₂) - 1 by ring, F.ep, F.em, one_mul]; exact R.id_a7 _)
  have S := ((((((((((((((((((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans
    s9).trans s10).trans s11).trans s12).trans s13).trans s14).trans s15).trans s16).trans s17).trans s18).trans
    s19).trans s20).trans s21).trans s22).trans s23).trans s24).trans s25).trans s26).trans s27).trans s28).trans s29)
  have E : 0 + 0 + 0 + (1 + j * i₁) + 0 + (0 + q) + (0 + 0) + 0 + 0 + -1 + 0 + 0 + j * i₂ + 0 + (j - 1) + 0 + j * i₁ + 0 + 0 +
      -1 + 0 + 0 + 0 + q + ((ν % 2 : ℕ) : ℤ) + -1 + 0 + 0 + (j * i₂ + 1) = 2 * j * (i₁ + i₂) + 2 * q + j - 1 := by
    rw [hν]; push_cast; ring
  have N : 2 * m1 + 1 + 2 * m3 + 1 + 1 + 2 * m6 + 2 * (ν + 1) + 1 + 1 + 1 + 1 + 2 * m12 + 1 + 2 * m12 + 1 + 2 * m16 + 1 +
      2 * m16 + 1 + 1 + 1 + 1 + 2 * m23 + 1 + ν * (2 * (2 * m23) + 2) + 1 + 2 * m27 + 1 + 1 = 4 * A * n := by
    have k1 : (m1 : ℤ) = 2 * A - 2 * i₂ - 1 := by omega
    have k3 : (m3 : ℤ) = 2 * A - 2 * i₁ - 1 := by omega
    have k6 : (m6 : ℤ) = A - 2 * i₁ - 1 := by omega
    have k12 : (m12 : ℤ) = 2 * i₂ - 1 := by omega
    have k16 : (m16 : ℤ) = 2 * i₁ - 1 := by omega
    have k23 : (m23 : ℤ) = A - 1 := by omega
    have k27 : (m27 : ℤ) = 2 * A - 2 - 2 * i₂ := by omega
    have kn : (n : ℤ) = ν + 4 := by omega
    zify
    rw [k1, k3, k6, k12, k16, k23, k27, kn]; ring
  rw [E, N] at S
  obtain ⟨V, hV, S'⟩ : ∃ V : Set G, _ ⊆ V ∧ Seg a b c t V (1 * ρ ^ (-2 * i₂ - 1 : ℤ)) (2 * j * (i₁ + i₂) + 2 * q + j - 1)
      (1 * ρ ^ (-2 * i₂ - 1 : ℤ)) (4 * A * n) := ⟨_, subset_rfl, S⟩
  refine ⟨V, S', F.hit_all ?_⟩
  have hv : ∀ v, v ∈ _ → Hit t V v := fun v h => ⟨0, v, hV h, by rw [zpow_zero, one_mul]⟩
  clear hV S S' s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29
  simp only [Set.mem_union, or_imp, forall_and] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v1, v1'⟩, v2⟩, ⟨v3, v3'⟩⟩, v4⟩, v5⟩, ⟨v6, v6'⟩⟩, v7⟩, v8⟩, v9⟩, v10⟩, v11⟩, ⟨v12, v12'⟩⟩, v13⟩, ⟨v14, v14'⟩⟩, v15⟩, ⟨v16, v16'⟩⟩, v17⟩, ⟨v18, v18'⟩⟩, v19⟩, v20⟩, v21⟩, v22⟩, ⟨v23, v23'⟩⟩, v24⟩, v25⟩, v26⟩, ⟨v27, v27'⟩⟩, v28⟩, v29⟩ := hv
  have L1 : Cv a b c V (1) := by
    refine F.cv_of _ (-(2 * A)) (-(2 * A) + 1) (fun i h h' => ?_) (fun i h h' => ?_)
    · have d : i = -2 * i₂ - 1 - m1 ∨ (-2 * i₂ - 1 - m1 + 1 ≤ i ∧ i ≤ -2 * i₂ - 1) ∨ (-2 * i₂ ≤ i ∧ i ≤ -2) ∨ i = -1 := by omega
      rcases d with d | d | d | d
      · rw [show i = -2 * i₂ - 1 - m1 by omega]; exact v2 _ rfl
      · exact v1 _ ⟨i, by omega, by omega, rfl⟩
      · exact v14' _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = -1 by omega]; exact v10 _ rfl
    · have d : (-2 * i₂ - 1 - m1 + 1 ≤ i ∧ i ≤ -2 * i₂ - 1) ∨ (-2 * i₂ ≤ i ∧ i ≤ -2) ∨ i = -2 * i₂ + m12 ∨ i = 0 := by omega
      rcases d with d | d | d | d
      · exact v1' _ ⟨i, by omega, by omega, rfl⟩
      · exact v14 _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = -2 * i₂ + m12 by omega]; exact v15 _ rfl
      · rw [show i = 0 by omega]; exact v9 _ rfl
  have L2 : Cv a b c V (a) := by
    refine F.cv_of _ (-(2 * i₁)) (-(2 * i₁)) (fun i h h' => ?_) (fun i h h' => ?_)
    · have d : (-1 - m16 ≤ i ∧ i ≤ -2) ∨ i = -1 ∨ (0 ≤ i ∧ i ≤ 0 + m3 - 1) ∨ i = 0 + m3 := by omega
      rcases d with d | d | d | d
      · exact v16' _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = -1 by omega]; exact v21 _ rfl
      · exact v3 _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 0 + m3 by omega]; exact v4 _ rfl
    · have d : i = -1 - m16 ∨ (-1 - m16 + 1 ≤ i ∧ i ≤ -1) ∨ i = 0 ∨ (0 + 1 ≤ i ∧ i ≤ 0 + m3) := by omega
      rcases d with d | d | d | d
      · rw [show i = -1 - m16 by omega]; exact v17 _ rfl
      · exact v16 _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 0 by omega]; exact v22 _ rfl
      · exact v3' _ ⟨i, by omega, by omega, rfl⟩
  have hp : ∀ r i : ℕ, r + i = ν + 2 → (c * a) ^ (ν + 2) * (a * c) ^ i = (c * a) ^ r := by
    intro r i hi
    have h2 : a * c = (c * a)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left F.aa, inv_eq_of_mul_eq_one_left cc]
    rw [h2, inv_pow, ← hi, pow_add, mul_inv_cancel_right]
  have L3 : Cv a b c V (a * c * a) := by
    refine F.cv_of _ (-A + 1) (-A + 2) (fun i h h' => ?_) (fun i h h' => ?_)
    · have d : i = 0 - m23 ∨ (0 - m23 + 1 ≤ i ∧ i ≤ 0) ∨ i = 2 * i₁ - m16 ∨ (2 * i₁ - m16 + 1 ≤ i ∧ i ≤ 2 * i₁) ∨ (2 * i₁ + 1 ≤ i ∧ i ≤ 2 * i₁ + 1 + m6 - 1) ∨ i = A := by omega
      rcases d with d | d | d | d | d | d
      · rw [show i = 0 - m23 by omega]; exact v24 _ rfl
      · exact v23 _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 2 * i₁ - m16 by omega]; exact v19 _ rfl
      · exact v18 _ ⟨i, by omega, by omega, rfl⟩
      · exact v6 _ ⟨i, by omega, by omega, rfl⟩
      · rw [d, y2]; exact (v7 _ ⟨0, by omega, Or.inl (by rw [pow_zero, mul_one])⟩).left q
    · have d : (0 - m23 + 1 ≤ i ∧ i ≤ 0) ∨ i = 1 ∨ (2 * i₁ - m16 + 1 ≤ i ∧ i ≤ 2 * i₁) ∨ i = 2 * i₁ + 1 ∨ (2 * i₁ + 1 + 1 ≤ i ∧ i ≤ 2 * i₁ + 1 + m6) ∨ i = A + 1 := by omega
      rcases d with d | d | d | d | d | d
      · exact v23' _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 1 by omega]; exact v20 _ rfl
      · exact v18' _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 2 * i₁ + 1 by omega]; exact v5 _ rfl
      · exact v6' _ ⟨i, by omega, by omega, rfl⟩
      · rw [d, zpow_add, ← mul_assoc, y2]
        have := (v25 _ ⟨ν + 1, by omega, by omega, Or.inr (Or.inr rfl)⟩).left q
        simpa only [mul_assoc] using this
  have L4 : Cv a b c V (c * a) := by
    refine F.cv_of _ (-(2 * A) + 2 * i₂ + 1) (-(2 * A) + 2 * i₂ + 2) (fun i h h' => ?_) (fun i h h' => ?_)
    · have d : i = -1 - m27 ∨ (-1 - m27 + 1 ≤ i ∧ i ≤ -1) ∨ i = 0 ∨ (1 ≤ i ∧ i ≤ 1 + m12 - 1) ∨ i = 1 + m12 := by omega
      rcases d with d | d | d | d | d
      · rw [show i = -1 - m27 by omega]; exact v28 _ rfl
      · exact v27 _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 0 by omega]; exact v8 _ rfl
      · exact v12 _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 1 + m12 by omega]; exact v13 _ rfl
    · have d : (-1 - m27 + 1 ≤ i ∧ i ≤ -1) ∨ i = 0 ∨ i = 1 ∨ (1 + 1 ≤ i ∧ i ≤ 1 + m12) ∨ i = 2 * i₂ + 1 := by omega
      rcases d with d | d | d | d | d
      · exact v27' _ ⟨i, by omega, by omega, rfl⟩
      · rw [d, zpow_zero, mul_one]
        have := v7 _ ⟨ν, by omega, Or.inr rfl⟩
        rwa [hp 2 ν (by omega), pow_two, ← mul_assoc, mul_assoc _ a a, F.aa, mul_one] at this
      · rw [show i = 1 by omega]; exact v11 _ rfl
      · exact v12' _ ⟨i, by omega, by omega, rfl⟩
      · rw [show i = 2 * i₂ + 1 by omega]; exact v29 _ rfl
  have L5 : ∀ r : ℕ, 2 ≤ r → r < ν + 2 → Cv a b c V ((c * a) ^ r) := by
    intro r hr hr'
    refine F.cv_of _ (-(2 * A) + 1) (-(2 * A) + 2) (fun i h h' => ?_) (fun i h h' => ?_)
    · have d : (i ≤ -1) ∨ i = 0 := by omega
      rcases d with d | d
      · exact v25 _ ⟨r, hr, hr', Or.inl ⟨i, h, d, rfl⟩⟩
      · rw [d, zpow_zero, mul_one]
        have := v7 _ ⟨ν + 2 - r, by omega, Or.inl rfl⟩
        rwa [hp r _ (by omega)] at this
    · have d : (i ≤ -1) ∨ i = 0 ∨ i = 1 := by omega
      rcases d with d | d | d
      · exact v25 _ ⟨r, hr, hr', Or.inr (Or.inl ⟨i, h, d, rfl⟩)⟩
      · rw [d, zpow_zero, mul_one]
        have := v7 _ ⟨ν + 1 - r, by omega, Or.inr rfl⟩
        rwa [hp (r + 1) _ (by omega), pow_succ, ← mul_assoc, mul_assoc _ a a, F.aa, mul_one] at this
      · rw [d]
        by_cases hr2 : r = 2
        · rw [hr2]; exact v26 _ rfl
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          exact v25 _ ⟨r', by omega, by omega, Or.inr (Or.inr rfl)⟩
  intro r hr
  have d : r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < ν + 2) ∨ r = ν + 2 ∨ r = ν + 3 := by omega
  rcases d with d | d | d | d | d
  · rw [d, pow_zero]; exact L1
  · rw [d, pow_one]; exact L4
  · exact L5 r d.1 d.2
  · have := F.cv_mul L3 (-q) A
    rwa [y2, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← d] at this
  · have e : (c * a) ^ r = a * ρ ^ (A : ℤ) * t ^ q := by
      have h1 : (c * a) ^ n = c * a * (c * a) ^ r := by rw [← pow_succ', hn, d]
      rw [F.y] at h1
      calc (c * a) ^ r = a * c * (c * a * (c * a) ^ r) := by simp only [mul_assoc, R.ra, R.rc]
        _ = _ := by rw [← h1]; simp only [mul_assoc, R.rc]
    obtain ⟨e', he'⟩ := F.swap (a * ρ ^ (A : ℤ)) q
    rw [e, he']
    exact F.cv_mul L2 _ _

end Fam
end SquareNormal
