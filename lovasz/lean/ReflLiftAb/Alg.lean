import ReflLiftAb.Any
import ReflAbel.Alg2

/-! The algebra for `X = s^d` with `X` and `Z = aXa` commuting and `(Xba)³ = 1`, where `s = cb`. The group `N = ⟨X, Z⟩` is
normal when `r = s^k b` commutes with `a` and `k` is prime to `d`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel

universe u

variable {G : Type u} [Group G]

/-- The setting. -/
structure Set' (a b c r : G) (D : Subgroup G) (k : ℤ) (d : ℕ) : Prop extends Com a b c r k d where
  cube : ((c * b) ^ d * (b * a)) ^ 3 = 1
  D_eq : D = Subgroup.closure {b, c}
  free : ∀ i : ℤ, a * (c * b) ^ i * a ∈ D → (c * b) ^ i = 1
  cop : IsCoprime k (d : ℤ)
  out : a ∉ D
  gen : Subgroup.closure {a, b, c} = ⊤

/-- `X = s^d` -/
abbrev Xx (b c : G) (d : ℕ) : G := (c * b) ^ d
/-- `Z = aXa` -/
abbrev Zz (a b c : G) (d : ℕ) : G := a * (c * b) ^ d * a

namespace Set'
set_option linter.unusedSectionVars false
variable {a b c r : G} {D : Subgroup G} {k : ℤ} {d : ℕ} (S : Set' a b c r D k d)
include S

lemma bD : b ∈ D := by rw [S.D_eq]; exact Subgroup.subset_closure (by simp)
lemma cD : c ∈ D := by rw [S.D_eq]; exact Subgroup.subset_closure (by simp)
lemma sD (i : ℤ) : (c * b) ^ i ∈ D := D.zpow_mem (D.mul_mem S.cD S.bD) i
lemma XD (i : ℤ) : Xx b c d ^ i ∈ D := D.zpow_mem (D.pow_mem (D.mul_mem S.cD S.bD) d) i

lemma mem_D {u : G} (hu : u ∈ D) : ∃ i : ℤ, u = (c * b) ^ i ∨ u = (c * b) ^ i * b := by
  rw [S.D_eq] at hu
  rw [Set.pair_comm] at hu
  exact (mem_dihedral S.c2 S.b2).1 hu

lemma Zpow (i : ℤ) : Zz a b c d ^ i = a * Xx b c d ^ i * a := by
  have := conj_zpow (i := i) (a := a) (b := Xx b c d)
  rw [S.ia] at this; exact this

lemma Xpow (i : ℤ) : Xx b c d ^ i = (c * b) ^ (d * i) := by rw [zpow_mul, zpow_natCast]

lemma aZa (i : ℤ) : a * Zz a b c d ^ i * a = Xx b c d ^ i := by
  rw [S.Zpow]; simp only [← mul_assoc, S.a2, one_mul]; rw [mul_assoc, S.a2, mul_one]

lemma cXZ (i j : ℤ) : Commute (Xx b c d ^ i) (Zz a b c d ^ j) := S.com.zpow_zpow i j

/-- A power of `Z` in `D` is trivial. -/
lemma Z_free {i : ℤ} (h : Zz a b c d ^ i ∈ D) : Xx b c d ^ i = 1 ∧ Zz a b c d ^ i = 1 := by
  rw [S.Zpow, S.Xpow] at h
  have h1 := S.free _ h
  rw [S.Zpow, S.Xpow, h1, mul_one]; exact ⟨rfl, S.a2⟩

lemma bZb : b * Zz a b c d * b = (Xx b c d)⁻¹ * Zz a b c d := by
  have hg : (b * a) ^ 3 = 1 := by
    have : (b * a) ^ 3 = (b * a * b) * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, S.braid]; simp only [← mul_assoc]
    rw [mul_assoc (b * a) b b, S.b2, mul_one, mul_assoc b a a, S.a2, mul_one, S.b2]
  have h := S.cube
  rw [S.toCom.cube hg] at h
  have h1 := S.conj1 0
  have h2 := S.conj2 0
  rw [zpow_zero, one_mul] at h1 h2
  rw [zero_sub, neg_neg] at h1
  rw [h2, h1, ← S.bZ] at h
  have := eq_mul_inv_of_mul_eq h
  rw [inv_inv, one_mul] at this
  exact eq_inv_mul_of_mul_eq this

/-- Conjugation by `s^k`. -/
lemma skZ : (c * b) ^ k * Zz a b c d * (c * b) ^ (-k) = Xx b c d * (Zz a b c d)⁻¹ := by
  have h := S.bZ
  have h1 := S.bZb
  have hc : Commute ((c * b) ^ k) (Xx b c d) := ((Commute.refl (c * b)).zpow_left k).pow_right d
  rw [h1] at h
  have h2 : (c * b) ^ k * ((Xx b c d)⁻¹ * Zz a b c d) * (c * b) ^ (-k) = (Zz a b c d)⁻¹ := by
    rw [h, zpow_neg]; group
  have h3 : (Xx b c d)⁻¹ * ((c * b) ^ k * Zz a b c d * (c * b) ^ (-k)) = (Zz a b c d)⁻¹ := by
    rw [← h2]; simp only [← mul_assoc]; rw [(hc.inv_right).eq]
  exact eq_mul_of_inv_mul_eq h3

/-- `N = ⟨X, Z⟩` -/
def N : Subgroup G where
  carrier := {n | ∃ i j : ℤ, n = Xx b c d ^ i * Zz a b c d ^ j}
  one_mem' := ⟨0, 0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨i, j, rfl⟩ ⟨i', j', rfl⟩
    refine ⟨i + i', j + j', ?_⟩
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (Zz a b c d ^ j), ← (S.cXZ i' j).eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨i, j, rfl⟩
    exact ⟨-i, -j, by rw [mul_inv_rev, zpow_neg, zpow_neg, (S.cXZ i j).inv_inv.eq]⟩

lemma mem_N {n : G} : n ∈ S.N ↔ ∃ i j : ℤ, n = Xx b c d ^ i * Zz a b c d ^ j := Iff.rfl
lemma XN (i : ℤ) : Xx b c d ^ i ∈ S.N := ⟨i, 0, by simp⟩
lemma ZN (i : ℤ) : Zz a b c d ^ i ∈ S.N := ⟨0, i, by simp⟩

/-- an element whose conjugation maps `X` and `Z` into `N` -/
lemma conj_N {g : G} (h1 : g * Xx b c d * g⁻¹ ∈ S.N) (h2 : g * Zz a b c d * g⁻¹ ∈ S.N) : ∀ n ∈ S.N, g * n * g⁻¹ ∈ S.N := by
  rintro _ ⟨i, j, rfl⟩
  have : g * (Xx b c d ^ i * Zz a b c d ^ j) * g⁻¹ = (g * Xx b c d * g⁻¹) ^ i * (g * Zz a b c d * g⁻¹) ^ j := by
    rw [conj_zpow, conj_zpow]; group
  rw [this]; exact S.N.mul_mem (S.N.zpow_mem h1 i) (S.N.zpow_mem h2 j)

lemma normal : S.N.Normal := by
  have hX : Xx b c d ∈ S.N := by simpa using S.XN 1
  have hZ : Zz a b c d ∈ S.N := by simpa using S.ZN 1
  have inv2 : ∀ g : G, g * g = 1 → (∀ n ∈ S.N, g * n * g⁻¹ ∈ S.N) → g ∈ Subgroup.normalizer (S.N : Set G) := fun g hg h => by
    rw [Subgroup.mem_normalizer_iff]
    refine fun n => ⟨h n, fun hn => ?_⟩
    have := h _ hn
    have ig : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg
    rw [ig] at this
    have e : g * (g * n * g) * g = n := by
      simp only [← mul_assoc, hg, one_mul]; rw [mul_assoc, hg, mul_one]
    rwa [e] at this
  have na : a ∈ Subgroup.normalizer (S.N : Set G) := inv2 a S.a2 (S.conj_N (by rw [S.ia]; exact hZ) (by
    rw [S.ia]; have := S.aZa 1; rw [zpow_one, zpow_one] at this; rw [this]; exact hX))
  have nb : b ∈ Subgroup.normalizer (S.N : Set G) := inv2 b S.b2 (S.conj_N (by
    have := S.bs d
    rw [zpow_natCast, zpow_neg, zpow_natCast] at this
    rw [S.ib]; change b * (c * b) ^ d * b ∈ _
    rw [this]; exact S.N.inv_mem hX) (by rw [S.ib, S.bZb]; exact S.N.mul_mem (S.N.inv_mem hX) hZ))
  have nX : Xx b c d ∈ Subgroup.normalizer (S.N : Set G) := Subgroup.le_normalizer hX
  have hc : Commute ((c * b) ^ k) (Xx b c d) := ((Commute.refl (c * b)).zpow_left k).pow_right d
  have nk : (c * b) ^ k ∈ Subgroup.normalizer (S.N : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    have f1 := S.conj_N (g := (c * b) ^ k) (by rw [hc.eq, mul_inv_cancel_right]; exact hX) (by
      rw [← zpow_neg, S.skZ]; exact S.N.mul_mem hX (S.N.inv_mem hZ))
    have f2 := S.conj_N (g := ((c * b) ^ k)⁻¹) (by rw [(hc.inv_left).eq, mul_inv_cancel_right]; exact hX) (by
      have e : ((c * b) ^ k)⁻¹ * Zz a b c d * ((c * b) ^ k)⁻¹⁻¹ = (Zz a b c d)⁻¹ * Xx b c d := by
        have h := S.bZ
        have h1 := S.bZb
        have h2 : ((c * b) ^ k)⁻¹ * (Zz a b c d)⁻¹ * ((c * b) ^ k)⁻¹⁻¹ = (Xx b c d)⁻¹ * Zz a b c d := by
          rw [← h1, h, inv_inv, zpow_neg]
        have h3 := congrArg (·⁻¹) h2
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using h3
      rw [e]; exact S.N.mul_mem (S.N.inv_mem hZ) hX)
    refine fun n => ⟨f1 n, fun h => ?_⟩
    have := f2 _ h
    rwa [inv_inv, show ((c * b) ^ k)⁻¹ * ((c * b) ^ k * n * ((c * b) ^ k)⁻¹) * (c * b) ^ k = n by group] at this
  have ns : c * b ∈ Subgroup.normalizer (S.N : Set G) := by
    obtain ⟨u, v, h⟩ := S.cop
    have : c * b = ((c * b) ^ k) ^ u * (Xx b c d) ^ v := by
      rw [S.Xpow, ← zpow_mul, ← zpow_add, show k * u + d * v = 1 by linarith, zpow_one]
    rw [this]; exact mul_mem (Subgroup.zpow_mem _ nk u) (Subgroup.zpow_mem _ nX v)
  have nc : c ∈ Subgroup.normalizer (S.N : Set G) := by
    have := mul_mem ns nb
    rwa [mul_assoc, S.b2, mul_one] at this
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← S.gen, Subgroup.closure_le]
  rintro x (rfl | rfl | rfl)
  exacts [na, nb, nc]

/-- The elements of `N ∩ D`. -/
lemma N_D {n : G} (hn : n ∈ S.N) (hD : n ∈ D) : ∃ i : ℤ, n = Xx b c d ^ i := by
  obtain ⟨i, j, rfl⟩ := hn
  refine ⟨i, ?_⟩
  rw [(S.Z_free (i := j) (by have := D.mul_mem (D.inv_mem (S.XD i)) hD; rwa [inv_mul_cancel_left] at this)).2, mul_one]

/-- An element `u` of `D` with `aua` in `DN`. -/
lemma lap {u e n : G} (he : e ∈ D) (hn : n ∈ S.N) (h : a * u * a = e * n) :
    ∃ q : ℤ, a * (u * Xx b c d ^ q) * a ∈ D := by
  obtain ⟨i, j, rfl⟩ := hn
  refine ⟨-j, ?_⟩
  have : a * (u * Xx b c d ^ (-j)) * a = (a * u * a) * Zz a b c d ^ (-j) := by
    rw [S.Zpow]; simp only [mul_assoc]; rw [← mul_assoc a a, S.a2, one_mul]
  rw [this, h, mul_assoc, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  exact D.mul_mem he (S.XD i)

/-- A rotation `u` with `aua` in `DN` is a power of `X`. -/
lemma lap_rot {i : ℤ} {e n : G} (he : e ∈ D) (hn : n ∈ S.N) (h : a * (c * b) ^ i * a = e * n) :
    (c * b) ^ i ∈ S.N := by
  obtain ⟨q, hq⟩ := S.lap he hn h
  rw [S.Xpow, ← zpow_add] at hq
  have h1 := S.free _ hq
  rw [zpow_add, ← S.Xpow] at h1
  rw [eq_inv_of_mul_eq_one_left h1]
  exact S.N.inv_mem (S.XN q)

/-- A reflection `u` with `aua` in `DN` is `r` up to `N`. -/
lemma lap_ref {i : ℤ} {e n : G} (he : e ∈ D) (hn : n ∈ S.N) (h : a * ((c * b) ^ i * b) * a = e * n) :
    (c * b) ^ (i - k) ∈ S.N := by
  have hr : r ∈ D := by rw [S.eq]; exact D.mul_mem (S.sD k) S.bD
  have : S.N.Normal := S.normal
  have e1 : (c * b) ^ (i - k) = (c * b) ^ i * b * r := by
    rw [mul_assoc, S.bsk, ← zpow_add, sub_eq_add_neg]
  have hara : a * r * a = r := by rw [S.ar, mul_assoc, S.a2, mul_one]
  refine S.lap_rot (e := e * r) (n := r⁻¹ * n * r) (D.mul_mem he hr) (by
    have := this.conj_mem n hn r⁻¹; rwa [inv_inv] at this) ?_
  rw [e1]
  calc a * ((c * b) ^ i * b * r) * a = (a * ((c * b) ^ i * b) * a) * (a * r * a) := by
        simp only [mul_assoc]; rw [← mul_assoc a a, S.a2, one_mul]
    _ = _ := by rw [h, hara]; group

/-- Powers of `s` in `N`. -/
lemma pow_N {i : ℤ} (hd : d ∣ orderOf (c * b)) (h : (c * b) ^ i ∈ S.N) : (d : ℤ) ∣ i := by
  obtain ⟨q, hq⟩ := S.N_D h (S.sD i)
  rw [S.Xpow] at hq
  have h1 : (orderOf (c * b) : ℤ) ∣ i - d * q := by
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, hq, mul_inv_cancel]
  have h2 := (Int.natCast_dvd_natCast.2 hd).trans h1
  have := dvd_add h2 (Dvd.intro q rfl : (d : ℤ) ∣ d * q)
  rwa [sub_add_cancel] at this

/-- `a` is not in `DN`. -/
lemma a_out {e n : G} (he : e ∈ D) (hn : n ∈ S.N) : a ≠ e * n := by
  intro h
  obtain ⟨i, j, rfl⟩ := hn
  by_cases one : (c * b) ^ d = 1
  · refine S.out ?_
    rw [h, Xx, Zz, one, mul_one, S.a2, one_zpow, one_zpow, mul_one, mul_one]; exact he
  have h1 : Zz a b c d = e * Xx b c d * e⁻¹ := by
    have hc : Commute (Xx b c d ^ i * Zz a b c d ^ j) (Xx b c d) :=
      ((Commute.refl (Xx b c d)).zpow_left i).mul_left ((S.com.zpow_right j).symm)
    have : Zz a b c d = a * Xx b c d * a⁻¹ := by rw [S.ia]
    rw [this]
    nth_rewrite 1 [h]; nth_rewrite 2 [h]
    rw [mul_inv_rev, mul_assoc e, hc.eq]; group
  have := (S.Z_free (i := 1) (by
    rw [zpow_one, h1]; exact D.mul_mem (D.mul_mem he (by simpa using S.XD 1)) (D.inv_mem he))).1
  rw [zpow_one] at this
  exact one this

end Set'
end ReflLiftAb
