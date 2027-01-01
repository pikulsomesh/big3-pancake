import SquareNormal.Pattern

/-! Coordinates for the groups in which `t = (a * b) ^ 2` is inverted by `a, b, c` and `(a * c) ^ 2` is a power of `t`.

Let `L x` be the product of the first `x` letters of `b c b c …`. Every element is `A x e = t ^ e * L x` or
`B x β = t ^ (β + σ x) * L x * a`. The letters `b` and `c` change `x` by one and keep `e` and `β`, and `a` leads from
`A x e` to `B x (e - σ x)`. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

structure Str (a b c t : G) (j : ℤ) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  cc : c * c = 1
  at' : a * t * a⁻¹ = t⁻¹
  bt : b * t * b⁻¹ = t⁻¹
  ct : c * t * c⁻¹ = t⁻¹
  ab : a * b = t * (b * a)
  ac : a * c = t ^ (-j) * (c * a)

/-- The product of the first `x` letters of `b c b c …`. -/
def Lw (b c : G) (x : ℤ) : G := (b * c) ^ (x / 2) * (if x % 2 = 0 then 1 else b)
/-- How much the `B`-line rises. -/
def sgm (j x : ℤ) : ℤ := x / 2 * (1 + j) + x % 2
def Az (b c t : G) (x e : ℤ) : G := t ^ e * Lw b c x
def Bz (a b c t : G) (j x β : ℤ) : G := t ^ (β + sgm j x) * Lw b c x * a

lemma sgm_even (j n : ℤ) : sgm j (2 * n) = n * (1 + j) := by
  unfold sgm; rw [show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega, add_zero]
lemma sgm_odd (j n : ℤ) : sgm j (2 * n + 1) = n * (1 + j) + 1 := by
  unfold sgm; rw [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]
lemma Lw_even (b c : G) (n : ℤ) : Lw b c (2 * n) = (b * c) ^ n := by
  unfold Lw; rw [show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]; simp
lemma Lw_odd (b c : G) (n : ℤ) : Lw b c (2 * n + 1) = (b * c) ^ n * b := by
  unfold Lw; rw [show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]; simp

/-- The letter that leads from column `x` to column `x + 1`. -/
def rt (b c : G) (x : ℤ) : G := if x % 2 = 0 then b else c
/-- The letter that leads from column `x` to column `x - 1`. -/
def lt (b c : G) (x : ℤ) : G := if x % 2 = 0 then c else b

lemma rt_mem {a b c : G} (x : ℤ) : rt b c x = a ∨ rt b c x = b ∨ rt b c x = c := by
  unfold rt; split_ifs <;> simp
lemma lt_mem {a b c : G} (x : ℤ) : lt b c x = a ∨ lt b c x = b ∨ lt b c x = c := by
  unfold lt; split_ifs <;> simp
lemma rt_even (b c : G) (n : ℤ) : rt b c (2 * n) = b := by unfold rt; rw [ite_eq_left (by omega)]
lemma rt_odd (b c : G) (n : ℤ) : rt b c (2 * n + 1) = c := by unfold rt; rw [ite_eq_right (by omega)]
lemma lt_even (b c : G) (n : ℤ) : lt b c (2 * n) = c := by unfold lt; rw [ite_eq_left (by omega)]
lemma lt_odd (b c : G) (n : ℤ) : lt b c (2 * n + 1) = b := by unfold lt; rw [ite_eq_right (by omega)]

lemma Seg.run {a b c s : G} (f l : ℤ → G) (hl : ∀ i, l i = a ∨ l i = b ∨ l i = c) (h : ∀ i, f i * l i = f (i + 1))
    (n : ℕ) : Seg a b c s {v | ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ v = f i} (f 0) 0 (f n) n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact (Seg.nil (f 0)).mono (by rintro v ⟨i, h1, h2, -⟩; omega)
  | succ n ih =>
    have h1 := ih.trans (Seg.step (s := s) (hl n) 0 (h := f (n + 1)) (by rw [h, zpow_zero, one_mul]))
    push_cast
    refine h1.mono ?_
    rintro v ⟨i, h1, h2, rfl⟩
    by_cases hi : i = n
    · subst hi; exact Or.inr rfl
    · exact Or.inl ⟨i, h1, by omega, rfl⟩

namespace Str
variable {a b c t : G} {j : ℤ} (S : Str a b c t j)
include S

lemma Lw_r (x : ℤ) : Lw b c x * rt b c x = Lw b c (x + 1) := by
  rcases Int.even_or_odd' x with ⟨n, rfl | rfl⟩
  · rw [Lw_even, Lw_odd, rt_even]
  · rw [Lw_odd, rt_odd, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Lw_even, zpow_add_one, mul_assoc]
lemma Lw_l (x : ℤ) : Lw b c x * lt b c x = Lw b c (x - 1) := by
  rcases Int.even_or_odd' x with ⟨n, rfl | rfl⟩
  · rw [Lw_even, lt_even, show 2 * n - 1 = 2 * (n - 1) + 1 by ring, Lw_odd]
    nth_rw 1 [show n = n - 1 + 1 by ring]
    rw [zpow_add_one]; simp only [mul_assoc, S.cc, mul_one]
  · rw [Lw_odd, lt_odd, show 2 * n + 1 - 1 = 2 * n by ring, Lw_even, mul_assoc, S.bb, mul_one]

lemma ta (e : ℤ) : a * t ^ e = t ^ (-e) * a := by
  have : a * t ^ e * a⁻¹ = t ^ (-e) := by rw [← conj_zpow, S.at', inv_zpow, zpow_neg]
  rw [← this, inv_mul_cancel_right]
lemma tb (e : ℤ) : b * t ^ e = t ^ (-e) * b := by
  have : b * t ^ e * b⁻¹ = t ^ (-e) := by rw [← conj_zpow, S.bt, inv_zpow, zpow_neg]
  rw [← this, inv_mul_cancel_right]
lemma tc (e : ℤ) : c * t ^ e = t ^ (-e) * c := by
  have : c * t ^ e * c⁻¹ = t ^ (-e) := by rw [← conj_zpow, S.ct, inv_zpow, zpow_neg]
  rw [← this, inv_mul_cancel_right]
lemma tρ (n e : ℤ) : (b * c) ^ n * t ^ e = t ^ e * (b * c) ^ n := by
  have h : Commute (b * c) (t ^ e) := by
    change b * c * t ^ e = t ^ e * (b * c)
    rw [mul_assoc, S.tc, ← mul_assoc, S.tb, neg_neg, mul_assoc]
  exact (h.zpow_left n).eq

/-- Move a power of `t` past `L x`. -/
lemma Lw_t (x e : ℤ) : Lw b c x * t ^ e = t ^ (if x % 2 = 0 then e else -e) * Lw b c x := by
  rcases Int.even_or_odd' x with ⟨n, rfl | rfl⟩
  · rw [Lw_even, ite_eq_left (by omega), S.tρ]
  · rw [Lw_odd, ite_eq_right (by omega), mul_assoc, S.tb, ← mul_assoc, S.tρ, mul_assoc]

lemma Ar (x e : ℤ) : Az b c t x e * rt b c x = Az b c t (x + 1) e := by
  unfold Az; rw [mul_assoc, S.Lw_r]
lemma Al (x e : ℤ) : Az b c t x e * lt b c x = Az b c t (x - 1) e := by
  unfold Az; rw [mul_assoc, S.Lw_l]
lemma Br (x β : ℤ) : Bz a b c t j x β * rt b c x = Bz a b c t j (x + 1) β := by
  have h := S.Lw_r x
  unfold Bz
  rcases Int.even_or_odd' x with ⟨n, rfl | rfl⟩
  · rw [rt_even] at h ⊢
    have h2 := S.Lw_t (2 * n) 1
    rw [ite_eq_left (by omega), zpow_one] at h2
    rw [mul_assoc _ a b, S.ab, ← h, sgm_even, sgm_odd, ← add_assoc, zpow_add_one]
    calc t ^ (β + n * (1 + j)) * Lw b c (2 * n) * (t * (b * a))
        = t ^ (β + n * (1 + j)) * (Lw b c (2 * n) * t) * b * a := by simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [mul_assoc]
  · rw [rt_odd] at h ⊢
    have h2 := S.Lw_t (2 * n + 1) (-j)
    rw [ite_eq_right (by omega), neg_neg] at h2
    rw [mul_assoc _ a c, S.ac, ← h, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, sgm_even, sgm_odd,
      show β + (n + 1) * (1 + j) = β + (n * (1 + j) + 1) + j by ring, zpow_add _ _ j]
    calc t ^ (β + (n * (1 + j) + 1)) * Lw b c (2 * n + 1) * (t ^ (-j) * (c * a))
        = t ^ (β + (n * (1 + j) + 1)) * (Lw b c (2 * n + 1) * t ^ (-j)) * c * a := by simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [mul_assoc]
lemma Bl (x β : ℤ) : Bz a b c t j x β * lt b c x = Bz a b c t j (x - 1) β := by
  have h := S.Br (x - 1) β
  have e : rt b c (x - 1) = lt b c x := by
    unfold rt lt
    rcases Int.even_or_odd' x with ⟨n, rfl | rfl⟩
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  have e2 : lt b c x * lt b c x = 1 := by
    unfold lt; split_ifs; exacts [S.cc, S.bb]
  rw [sub_add_cancel, e] at h
  rw [← h, mul_assoc, e2, mul_one]
lemma Aa (x e : ℤ) : Az b c t x e * a = Bz a b c t j x (e - sgm j x) := by
  unfold Az Bz; rw [sub_add_cancel]
lemma Ba (x β : ℤ) : Bz a b c t j x β * a = Az b c t x (β + sgm j x) := by
  unfold Az Bz; rw [mul_assoc, S.aa, mul_one]

variable {s : G}

/-- Runs along the lines. -/
lemma runAr (x e : ℤ) (n : ℕ) : Seg a b c s {v | ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ v = Az b c t (x + i) e} (Az b c t x e) 0
    (Az b c t (x + n) e) n := by
  have := Seg.run (s := s) (fun i => Az b c t (x + i) e) (fun i => rt b c (x + i)) (fun i => rt_mem (a := a) _)
    (fun i => by rw [S.Ar, add_assoc]) n
  simpa only [add_zero] using this
lemma runAl (x e : ℤ) (n : ℕ) : Seg a b c s {v | ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ v = Az b c t (x - i) e} (Az b c t x e) 0
    (Az b c t (x - n) e) n := by
  have := Seg.run (s := s) (fun i => Az b c t (x - i) e) (fun i => lt b c (x - i)) (fun i => lt_mem (a := a) _)
    (fun i => by rw [S.Al, sub_sub]) n
  simpa only [sub_zero] using this
lemma runBr (x β : ℤ) (n : ℕ) : Seg a b c s {v | ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ v = Bz a b c t j (x + i) β}
    (Bz a b c t j x β) 0 (Bz a b c t j (x + n) β) n := by
  have := Seg.run (s := s) (fun i => Bz a b c t j (x + i) β) (fun i => rt b c (x + i)) (fun i => rt_mem (a := a) _)
    (fun i => by rw [S.Br, add_assoc]) n
  simpa only [add_zero] using this
lemma runBl (x β : ℤ) (n : ℕ) : Seg a b c s {v | ∃ i : ℤ, 0 ≤ i ∧ i < n ∧ v = Bz a b c t j (x - i) β}
    (Bz a b c t j x β) 0 (Bz a b c t j (x - n) β) n := by
  have := Seg.run (s := s) (fun i => Bz a b c t j (x - i) β) (fun i => lt b c (x - i)) (fun i => lt_mem (a := a) _)
    (fun i => by rw [S.Bl, sub_sub]) n
  simpa only [sub_zero] using this
lemma rungA (x e : ℤ) : Seg a b c s {Az b c t x e} (Az b c t x e) 0 (Bz a b c t j x (e - sgm j x)) 1 :=
  Seg.step (Or.inl rfl) 0 (by rw [S.Aa, zpow_zero, one_mul])
lemma rungB (x β : ℤ) : Seg a b c s {Bz a b c t j x β} (Bz a b c t j x β) 0 (Az b c t x (β + sgm j x)) 1 :=
  Seg.step (Or.inl rfl) 0 (by rw [S.Ba, zpow_zero, one_mul])

end Str
end SquareNormal
