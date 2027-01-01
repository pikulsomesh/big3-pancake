import ReflLiftAb.Half

/-! `k ≡ -1`, an odd number of points in `G/N`, and `X` of even order: the group `N' = ⟨X², Z²⟩`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

lemma Xtwo : Xx b c (2 * d) = Xx b c d ^ (2 : ℤ) := by
  rw [Xx, mul_comm, pow_mul]; norm_cast

lemma Set'.Ztwo {D : Subgroup G} (S : Set' a b c r D k d) : Zz a b c (2 * d) = Zz a b c d ^ (2 : ℤ) := by
  rw [S.Zpow, ← Xtwo]

/-- the setting for `2d` -/
lemma Set'.dbl {D : Subgroup G} (S : Set' a b c r D k d) (hk : IsCoprime k 2) : Set' a b c r D k (2 * d) := by
  have hX : (c * b) ^ (2 * d) = ((c * b) ^ d) ^ (2 : ℤ) := Xtwo
  refine ⟨⟨S.a2, S.b2, S.c2, S.braid, S.eq, S.ar, ?_⟩, ?_, S.D_eq, S.free, ?_, S.out, S.gen⟩
  · have := S.cXZ 2 2
    rw [S.Zpow] at this
    rw [hX]; exact this
  · rw [hX]; exact (S.toCom.om_pow 2).trans (by rw [S.cube, one_zpow])
  · push_cast; exact hk.mul_right S.cop

lemma Set'.dbl_le {D : Subgroup G} (S : Set' a b c r D k d) (S' : Set' a b c r D k (2 * d)) : S'.N ≤ S.N := by
  rintro _ ⟨i, j, rfl⟩
  rw [Xtwo, S.Ztwo, ← zpow_mul, ← zpow_mul]
  exact ⟨_, _, rfl⟩

/-- the walk for `k ≡ -1` -/
lemma neg_tw (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i - 1) (d3 : 3 ≤ d)
    {Q : Type u} [Group Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N) :
    Tw a b c (Subgroup.closure {b, c}) (a * b * a * c) χ ∧
    (∀ j : ℕ, ((a * ((a * b * a * c) * (a * b * a * c)) ^ j * b * a : G) : G ⧸ Subgroup.closure {b, c}) =
      (((a * b * a * c) * (a * b * a * c)) ^ j * b * a : G)) ∧
    φ ((a * b * a * c) * (a * b * a * c)) = 1 ∧
    (φ 1 : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ (a * b * a * c) : Q) ∧
    (φ 1 : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ a : Q) ∧
    (φ 1 : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ (a * b * a * c * a) : Q) ∧
    (φ (a * b * a * c) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ a : Q) ∧
    (φ (a * b * a * c) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ (a * b * a * c * a) : Q) ∧
    (φ a : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ (a * b * a * c * a) : Q) := by
  have hw := S.sq hi
  have hw1 : φ ((a * b * a * c) * (a * b * a * c)) = 1 := by rw [hw]; exact (S.kN hk).2 (S.ZN _)
  have bE : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have e1 : qp φ (Subgroup.closure {b, c}) (b * a) = (φ (a * b * a * c) : Q) := by
    rw [S.braid, show b * a * b * c = b * a * (b * c) by simp only [mul_assoc], map_mul φ (b * a)]
    exact (QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ (Subgroup.mul_mem _ S.bD S.cD))).symm
  have e3 : qp φ (Subgroup.closure {b, c}) (c * a) = (φ (a * b * a * c * a) : Q) := by
    have h1 : φ (a * b * a * c) = φ (c * a * b * a) := by
      rw [map_mul] at hw1
      rw [eq_inv_of_mul_eq_one_left hw1, ← map_inv]; congr 1
      simp only [mul_inv_rev, S.ia, S.ib, S.ic, mul_assoc]
    rw [map_mul, h1, ← map_mul, show c * a * b * a * a = c * a * b * (a * a) by simp only [mul_assoc], S.a2, mul_one, map_mul φ (c * a)]
    exact (QuotientGroup.mk_mul_of_mem _ bE).symm
  obtain ⟨d1, d2, d3', d4, d5, d6⟩ := four_ne S hd hi hφ hk d3
  rw [e1] at d1 d4 d5
  rw [e3] at d3' d5 d6
  have h2 : ∀ j : ℕ, ((a * ((a * b * a * c) * (a * b * a * c)) ^ j * b * a : G) : G ⧸ Subgroup.closure {b, c}) =
      (((a * b * a * c) * (a * b * a * c)) ^ j * b * a : G) := by
    intro j
    rw [hw, ← zpow_natCast, ← zpow_mul]
    generalize -i * (j : ℤ) = m
    rw [QuotientGroup.eq]
    have e : (a * Zz a b c d ^ m * b * a)⁻¹ * (Zz a b c d ^ m * b * a) = b * Xx b c d ^ m := by
      have h1 : a * Zz a b c d ^ m * b * a = Xx b c d ^ m * (b * a * b) := by
        rw [← S.braid, ← S.aZa m]; simp only [mul_assoc]; rw [← mul_assoc a a, S.a2, one_mul]
      have h2 : b * Xx b c d ^ (-m) * b = Xx b c d ^ m := by rw [S.Xpow, S.Xpow, S.bs]; congr 1; ring
      have h4 : b * Zz a b c d ^ m * b = Xx b c d ^ (-m) * Zz a b c d ^ m := by
        rw [S.bconj, S.bZb, (S.com.inv_left).mul_zpow, inv_zpow, ← zpow_neg]
      rw [h1, mul_inv_rev, ← zpow_neg, mul_inv_rev, mul_inv_rev, S.ia, S.ib]
      calc b * (a * b) * Xx b c d ^ (-m) * (Zz a b c d ^ m * b * a)
          = b * (a * (b * Xx b c d ^ (-m) * b) * (b * Zz a b c d ^ m * b) * a) := by
            simp only [mul_assoc]; rw [← mul_assoc b b, S.b2, one_mul]
        _ = b * (a * Zz a b c d ^ m * a) := by
            rw [h2, h4, ← mul_assoc (a * _), mul_assoc a (Xx b c d ^ m), ← zpow_add]; simp
        _ = _ := by rw [S.aZa]
    rw [e]; exact Subgroup.mul_mem _ S.bD (S.XD m)
  refine ⟨?_, h2, hw1, d1, d2, d3', d4, d5, d6⟩
  have hfix : a * ((a * b * a * c) * (a * b * a * c)) * a ∈ Subgroup.closure {b, c} := by rw [hw, S.aZa]; exact S.XD _
  generalize hu : a * b * a * c = w at *
  have hwk : ∀ j : ℤ, φ ((w * w) ^ j) = 1 := fun j => by rw [map_zpow, hw1, one_zpow]
  have hodd : ∀ j : ℤ, φ (w ^ (2 * j + 1)) = φ w := fun j => by
    rw [zpow_add, ← Tw.uu, map_mul, hwk, one_mul, zpow_one]
  have heven : ∀ j : ℤ, φ (w ^ (2 * j)) = 1 := fun j => by rw [← Tw.uu, hwk]
  have dn : ∀ g g' : G, (g : G ⧸ Subgroup.closure {b, c}) = g' →
      ((φ g : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ g' : Q) := fun g g' h =>
    congrArg (down φ (Subgroup.closure {b, c})) h
  have fixz : ∀ j : ℤ, a * (w * w) ^ j * a ∈ Subgroup.closure {b, c} := fun j => by
    have := (Subgroup.closure {b, c}).zpow_mem hfix j
    rwa [show a * (w * w) * a = a * (w * w) * a⁻¹ by rw [S.ia], conj_zpow, S.ia] at this
  refine ⟨I, S.braid, hu.symm, rfl, hfix, fun n hn => ?_, fun n hn => ?_, xa, xb, xc⟩
  · have h := dn 1 (w ^ n * a) (by rw [QuotientGroup.eq]; simpa using hn)
    rw [map_mul] at h
    rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [heven, one_mul] at h; exact d2 h
    · rw [hodd, ← map_mul] at h; exact d3' h
  · rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [← Tw.uu] at hn ⊢
      exact S.triv hk _ (MonoidHom.mem_ker.2 (hwk j)) hn (fixz j)
    · have h := dn 1 (w ^ (2 * j + 1)) (by rw [QuotientGroup.eq]; simpa using hn)
      rw [hodd] at h; exact absurd h d1
end
end ReflLiftAb
