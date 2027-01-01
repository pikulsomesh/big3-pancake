import ReflLiftAb.Double
import ReflLiftAb.Four

/-! `k ≡ -1` modulo `d`: the element `u = abac` of the walk has `u² = Z^{-i}`, which fixes the points `aD` and `uaD`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

lemma Set'.bconj {D : Subgroup G} (S : Set' a b c r D k d) (g : G) (i : ℤ) : b * g ^ i * b = (b * g * b) ^ i := by
  have := conj_zpow (i := i) (a := b) (b := g)
  rw [S.ib] at this; exact this.symm

/-- `(abac)² = Z^{-i}` -/
lemma Set'.sq {D : Subgroup G} (S : Set' a b c r D k d) {i : ℤ} (hi : k = d * i - 1) :
    (a * b * a * c) * (a * b * a * c) = Zz a b c d ^ (-i) := by
  have hr : r = Xx b c d ^ i * (b * c * b) := by
    rw [S.eq, hi, sub_eq_add_neg, zpow_add, ← S.Xpow, zpow_neg, zpow_one, mul_inv_rev, S.ib, S.ic]; simp only [mul_assoc]
  have h1 := S.ar
  rw [hr] at h1
  have q2 : (b * c * b) * (b * c * b) = 1 := by
    rw [show b * c * b * (b * c * b) = b * c * (b * b) * c * b by simp only [mul_assoc], S.b2, mul_one,
      mul_assoc b c c, S.c2, mul_one, S.b2]
  have h2 : Zz a b c d ^ i * (a * (b * c * b) * a) = Xx b c d ^ i * (b * c * b) := by
    rw [S.Zpow]
    calc a * Xx b c d ^ i * a * (a * (b * c * b) * a) = a * (Xx b c d ^ i * ((a * a) * (b * c * b))) * a := by simp only [mul_assoc]
      _ = (Xx b c d ^ i * (b * c * b) * a) * a := by rw [S.a2, one_mul, h1]
      _ = _ := by rw [mul_assoc, S.a2, mul_one]
  have h3 : a * (b * c * b) * a = Zz a b c d ^ (-i) * (Xx b c d ^ i * (b * c * b)) := by
    rw [← h2, zpow_neg, inv_mul_cancel_left]
  have h4 : a * b * a * c = b * (a * (b * c * b)) * b := by
    rw [S.braid]; simp only [mul_assoc, S.b2, mul_one]
  have hXb : b * Xx b c d ^ i * b = Xx b c d ^ (-i) := by
    rw [S.Xpow, S.Xpow, S.bs]; congr 1; ring
  rw [h4]
  calc b * (a * (b * c * b)) * b * (b * (a * (b * c * b)) * b)
      = b * (a * (b * c * b)) * (b * b) * (a * (b * c * b)) * b := by simp only [mul_assoc]
    _ = b * ((a * (b * c * b) * a) * (b * c * b)) * b := by rw [S.b2, mul_one]; simp only [mul_assoc]
    _ = b * (Zz a b c d ^ (-i) * Xx b c d ^ i * ((b * c * b) * (b * c * b))) * b := by rw [h3]; simp only [mul_assoc]
    _ = b * Zz a b c d ^ (-i) * (b * b) * Xx b c d ^ i * b := by rw [q2, mul_one, S.b2, mul_one]; simp only [mul_assoc]
    _ = (b * Zz a b c d ^ (-i) * b) * (b * Xx b c d ^ i * b) := by simp only [mul_assoc]
    _ = _ := by
      rw [S.bconj, S.bZb, hXb, ((S.com.inv_left)).mul_zpow, inv_zpow, ← zpow_neg, neg_neg, mul_assoc,
        ← (S.cXZ (-i) (-i)).eq, ← mul_assoc, ← zpow_add]; simp

/-- **`k ≡ -1`.** Two forests of `G/N` give a Hamilton cycle of `G`. -/
theorem hamilton_of_neg [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i - 1) (d3 : 3 ≤ d)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (F1 : ∃ T : Finset Q, JoinsAll (φ a) (φ b) ({qp φ _ 1, qp φ _ (b * a), qp φ _ a, qp φ _ (c * a)} :
      Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) T ∧ 2 * T.card + 4 = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ))
    (F2 : ∃ T : Finset Q, JoinsAll (φ a) (φ b) ({qp φ _ 1, qp φ _ (b * a)} :
      Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) T ∧ 2 * T.card + 2 = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨T₁, f1, f1'⟩ := F1
  obtain ⟨T₂, f2, f2'⟩ := F2
  have hw := S.sq hi
  have hw1 : φ ((a * b * a * c) * (a * b * a * c)) = 1 := by rw [hw]; exact (S.kN hk).2 (S.ZN _)
  have bE : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have cE : φ c ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.cD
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
  have z0 : a = (c * b) ^ (0 : ℤ) * a := by simp
  have z1 : b * a = (c * b) ^ (0 : ℤ) * b * a := by simp
  have z2 : c * a = (c * b) ^ (1 : ℤ) * b * a := by rw [zpow_one, mul_assoc c b b, S.b2, mul_one]
  have hdk : (d : ℤ) ∣ k + 1 := ⟨i, by rw [hi]; ring⟩
  have dne : ∀ {m : ℤ}, (d : ℤ) ∣ m → |m| < d → m = 0 := fun h h' => Int.eq_zero_of_abs_lt_dvd h h'
  refine hamilton_of_double I h3 xa xb xc rfl hφ (S.two hk) (S.triv hk) hw1 ?_ ?_
    (p₀ := qp φ _ 1) (p₁ := qp φ _ (b * a)) (q₀ := qp φ _ a) (q₁ := qp φ _ (c * a)) rfl e1 rfl e3
    (S.p0 hk S.bD) ?_ (S.p0 hk S.cD) ?_ ?_ ?_ f1 f1' f2 f2'
  · rw [hw, S.aZa]; exact S.XD _
  · intro j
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
  · have := S.p0 hk (Subgroup.one_mem _); rwa [one_mul] at this
  · intro h
    rw [z1] at h; nth_rewrite 2 [z0] at h
    have h1 := dvd_add (S.p2 hk hd h.symm) hdk
    have := dne (m := 1) (by convert h1 using 1; ring) (by rw [abs_lt]; omega); omega
  · intro h
    rw [z1, z2] at h
    have := dne (S.p3 hk hd h) (by rw [abs_lt]; omega); omega
  · intro h
    rw [z2] at h; nth_rewrite 1 [z0] at h
    have h1 := dvd_add (S.p2 hk hd h) hdk
    have := dne (m := 2) (by convert h1 using 1; ring) (by rw [abs_lt]; omega); omega

end ReflLiftAb
