import ReflShift.Group
import ReflLiftAb.Normal

/-! When is `⟨x, axa⟩` normal? Setting for `K₀ = 1`: `X = (cb)ᵈ` commutes with `Z = aXa` and `(Xba)³ = 1`. The conjugate of `Z` by
`(cb)ʰ`, `h` the half period, is `XZ⁻¹`; the group `⟨X, Z⟩` is normalised by `a, b, r` and `(cb)ʰ`. It is normalised by `c` exactly
if `(cb)²` commutes with `Z`, that is `h = 1`. -/

namespace ReflShift

open ReflAbel ReflLiftAb

universe u

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

/-- **The half period normalises** `⟨X, Z⟩`: if `k` is an odd multiple of `h` and `(cb)^(2h)` commutes with `Z`, then `(cb)ʰ` takes `Z`
to `XZ⁻¹`. -/
theorem conj_half (C : Com a b c r k d) (cube : ((c * b) ^ d * (b * a)) ^ 3 = 1) {h i : ℤ} (hk : k = h * (2 * i + 1))
    (hc : Commute ((c * b) ^ (2 * h)) (Zz a b c d)) :
    (c * b) ^ h * Zz a b c d * ((c * b) ^ h)⁻¹ = Xx b c d * (Zz a b c d)⁻¹ := by
  rw [← com_skZ C cube, zpow_neg, show k = h + 2 * h * i by rw [hk]; ring, zpow_add, zpow_mul, mul_inv_rev]
  calc _ = (c * b) ^ h * (((c * b) ^ (2 * h)) ^ i * Zz a b c d * (((c * b) ^ (2 * h)) ^ i)⁻¹) * ((c * b) ^ h)⁻¹ := by
        rw [(hc.zpow_left i).eq, mul_inv_cancel_right]
    _ = _ := by simp only [mul_assoc]

/-- Conjugation by powers. -/
lemma conj_pow_X {τ X Z : G} {A : ℤ} (h1 : Commute τ X) (h2 : Commute X Z) (h : τ * Z * τ⁻¹ = X ^ A * Z) (p : ℤ) :
    τ ^ p * Z * (τ ^ p)⁻¹ = X ^ (A * p) * Z := by
  have e1 : Z⁻¹ * τ * Z = X ^ A * τ := by
    have : τ * Z = X ^ A * Z * τ := by rw [← h, inv_mul_cancel_right]
    rw [mul_assoc, this, (h2.zpow_left A).eq]; group
  have e2 : Z⁻¹ * τ ^ p * Z = X ^ (A * p) * τ ^ p := by
    have := conj_zpow (i := p) (a := Z⁻¹) (b := τ)
    rw [inv_inv, e1, ((h1.symm).zpow_left A).mul_zpow, ← zpow_mul] at this
    exact this.symm
  have e3 : τ ^ p * Z = Z * (X ^ (A * p) * τ ^ p) := by rw [← e2]; group
  rw [e3, ← mul_assoc, mul_inv_cancel_right, (h2.zpow_left _).eq]

/-- The rotation `S` acts on `⟨X, Z⟩`, and an odd power takes `Z` to `XZ⁻¹`: then `S²` acts trivially. -/
lemma square_trivial {S X Z : G} (sX : Commute S X) (hc : Commute X Z) (free : ∀ m n : ℤ, Z ^ n = X ^ m → X ^ n = 1 ∧ Z ^ n = 1)
    {e j u k : ℤ} (h1 : S * Z * S⁻¹ = X ^ e * Z ^ j) (h2 : Z = X ^ u * Z ^ (j * j)) (hk : Odd k)
    (h3 : S ^ k * Z * (S ^ k)⁻¹ = X * Z⁻¹) : Commute (S ^ (2 : ℤ)) Z := by
  have tw : ∀ m n : ℤ, S * (X ^ m * Z ^ n) * S⁻¹ = X ^ (m + e * n) * Z ^ (j * n) := by
    intro m n
    have e : S * (X ^ m * Z ^ n) * S⁻¹ = (S * X ^ m * S⁻¹) * (S * Z * S⁻¹) ^ n := by rw [conj_zpow]; group
    rw [e, (sX.zpow_right m).eq, mul_inv_cancel_right, h1, (hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc, ← zpow_add]
  obtain ⟨-, j2⟩ := free (-u) (j * j - 1) (by
    rw [zpow_sub, zpow_one, zpow_neg, mul_inv_eq_iff_eq_mul]
    nth_rewrite 2 [h2]; rw [inv_mul_cancel_left])
  have j3 : Z ^ (j * j) = Z := by
    have : Z ^ (j * j) = Z ^ (j * j - 1) * Z := by rw [← zpow_add_one, sub_add_cancel]
    rw [this, j2, one_mul]
  have s2 : S ^ (2 : ℤ) * Z * (S ^ (2 : ℤ))⁻¹ = X ^ (e + e * j) * Z := by
    have : S ^ (2 : ℤ) * Z * (S ^ (2 : ℤ))⁻¹ = S * (S * Z * S⁻¹) * S⁻¹ := by rw [zpow_two]; group
    rw [this, h1, tw, j3]
  obtain ⟨p, hp⟩ := hk
  have s3 := conj_pow_X (sX.zpow_left 2) hc s2 p
  have s4 : X ^ ((e + e * j) * p + e) * Z ^ j = X * Z⁻¹ := by
    have h5 := tw ((e + e * j) * p) 1
    rw [mul_one, mul_one, zpow_one, ← s3] at h5
    rw [← h5, ← h3, show k = 1 + 2 * p by rw [hp]; ring, zpow_add, zpow_one, zpow_mul, mul_inv_rev]
    simp only [mul_assoc]
  obtain ⟨j4, -⟩ := free (1 - ((e + e * j) * p + e)) (j + 1) (by
    generalize (e + e * j) * p + e = t at s4
    rw [zpow_add_one, show (1 : ℤ) - t = -t + 1 by ring, zpow_add_one, zpow_neg]
    calc Z ^ j * Z = (X ^ t)⁻¹ * (X ^ t * Z ^ j) * Z := by group
      _ = _ := by rw [s4]; group)
  have j5 : X ^ (e + e * j) = 1 := by
    rw [show e + e * j = (j + 1) * e by ring, zpow_mul, j4, one_zpow]
  rw [j5, one_mul] at s2
  exact mul_inv_eq_iff_eq_mul.1 s2

/-- **Normal or not.** `c` normalises `⟨X, Z⟩` if and only if `(cb)²` commutes with `Z`. -/
theorem normal_iff (C : Com a b c r k d) (cube : ((c * b) ^ d * (b * a)) ^ 3 = 1)
    (free : ∀ i : ℤ, a * (c * b) ^ i * a ∈ Subgroup.closure {b, c} → (c * b) ^ i = 1) (one : Xx b c d ≠ 1) :
    (∃ i j : ℤ, c * Zz a b c d * c = Xx b c d ^ i * Zz a b c d ^ j) ↔ Commute ((c * b) ^ (2 : ℤ)) (Zz a b c d) := by
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left C.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left C.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left C.c2
  have h1 := com_bZb C cube
  have skZ := com_skZ C cube
  rw [zpow_neg] at skZ
  have hc : Commute (Xx b c d) (Zz a b c d) := C.com
  have sX : Commute (c * b) (Xx b c d) := (Commute.refl (c * b)).pow_right d
  have cX : c * Xx b c d * c = (Xx b c d)⁻¹ := by
    have := C.bs d
    rw [zpow_natCast, zpow_neg, zpow_natCast] at this
    calc c * Xx b c d * c = (c * b) * (b * Xx b c d * b) * (c * b)⁻¹ := by
          rw [mul_inv_rev, ib, ic]; simp only [mul_assoc]
          rw [← mul_assoc b b, C.b2, one_mul, ← mul_assoc b b, C.b2, one_mul]
      _ = (Xx b c d)⁻¹ := by rw [show b * Xx b c d * b = (Xx b c d)⁻¹ from this, sX.inv_right.eq, mul_inv_cancel_right]
  have sZ : (c * b) * Zz a b c d * (c * b)⁻¹ = Xx b c d * (c * Zz a b c d * c) := by
    have e : (c * b) * Zz a b c d * (c * b)⁻¹ = c * (b * Zz a b c d * b) * c := by rw [mul_inv_rev, ib, ic]; simp only [mul_assoc]
    rw [e, h1]
    have : c * ((Xx b c d)⁻¹ * Zz a b c d) * c = (c * Xx b c d * c)⁻¹ * (c * Zz a b c d * c) := by
      rw [mul_inv_rev, mul_inv_rev, ic]; simp only [mul_assoc]; rw [← mul_assoc c c, C.c2, one_mul]
    rw [this, cX, inv_inv]
  have cz : ∀ m : ℤ, Zz a b c d ^ m = a * Xx b c d ^ m * a := fun m => by
    have := conj_zpow (i := m) (a := a) (b := (c * b) ^ d)
    rw [ia] at this; exact this
  have Zf : ∀ m n : ℤ, Zz a b c d ^ n = Xx b c d ^ m → Xx b c d ^ n = 1 ∧ Zz a b c d ^ n = 1 := fun m n hm => by
    have h5 : Xx b c d ^ n = 1 := by
      have := free (d * n) (by
        rw [zpow_mul, zpow_natCast]
        change a * Xx b c d ^ n * a ∈ _
        rw [← cz, hm]
        exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ cD bD) _) m)
      rwa [zpow_mul, zpow_natCast] at this
    exact ⟨h5, by rw [cz, h5, mul_one, C.a2]⟩
  constructor
  · rintro ⟨i, j, h⟩
    have ho := odd_of_normal C cube free one h
    rw [h, ← mul_assoc (Xx b c d), ← zpow_one_add] at sZ
    have cc : Zz a b c d = Xx b c d ^ (-i + i * j) * Zz a b c d ^ (j * j) := by
      have e : c * (c * Zz a b c d * c) * c = Zz a b c d := by
        calc _ = (c * c) * Zz a b c d * (c * c) := by simp only [mul_assoc]
          _ = _ := by rw [C.c2, one_mul, mul_one]
      have cj : ∀ (y : G) (m : ℤ), c * y ^ m * c = (c * y * c) ^ m := fun y m => by
        have := conj_zpow (i := m) (a := c) (b := y); rw [ic] at this; exact this.symm
      have e2 : c * (Xx b c d ^ i * Zz a b c d ^ j) * c = (c * Xx b c d ^ i * c) * (c * Zz a b c d ^ j * c) := by
        simp only [mul_assoc]; rw [← mul_assoc c c, C.c2, one_mul]
      rw [h, e2, cj, cj, cX, h, (hc.zpow_zpow _ _).mul_zpow, inv_zpow', ← zpow_mul, ← zpow_mul, ← mul_assoc, ← zpow_add] at e
      exact e.symm
    exact square_trivial sX hc Zf sZ cc ho skZ
  · intro h2
    have ho : Odd k := by
      by_contra hk
      obtain ⟨p, hp⟩ := Int.not_odd_iff_even.1 hk
      rw [show k = 2 * p by rw [hp]; ring, zpow_mul, (h2.zpow_left p).eq, mul_inv_cancel_right, eq_mul_inv_iff_mul_eq, ← pow_two] at skZ
      exact one (C.bad1 (fun i hi => free i (Subgroup.zpowers_le.2 (Subgroup.mul_mem _ cD bD) hi)) skZ.symm)
    obtain ⟨i, hi⟩ := ho
    have := conj_half C cube (h := 1) (i := i) (by rw [hi]; ring) (by rwa [mul_one])
    rw [zpow_one, sZ] at this
    refine ⟨0, -1, ?_⟩
    rw [zpow_zero, one_mul, zpow_neg, zpow_one]
    exact mul_left_cancel this

end
end ReflShift
