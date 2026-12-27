import Dense.AlgGroup

/-! Two collinear points have at most `P + 3M` common
neighbours, where `P` is the number of pure and `M` that of mixed values. -/

namespace Dense

open ShortChains
open scoped Classical

variable {G : Type*} [Group G]

/-- The number of pure values among `0, …, |cb| - 1`. -/
noncomputable def pureCount (a b c : G) : ℕ :=
  ((Finset.range (orderOf (c * b))).filter fun x : ℕ => Pure a b c x).card

/-- The number of mixed pair values among `0, …, |cb| - 1`. -/
noncomputable def mixedCount (a b c : G) : ℕ :=
  ((Finset.range (orderOf (c * b))).filter fun x : ℕ => Mixed a b c x).card

namespace Sys
variable {a b r s u w : G} (H : Sys a b r s u w)
include H

/-- A chain with three reflections has three equal turns. -/
lemma three_eq {x y z : ℤ} (h : a * (r ^ x * b) * a * (r ^ y * b) * a * (r ^ z * b) = 1) :
    (r ^ x * w) ^ 3 = 1 ∧ r ^ z = r ^ x := by
  have key : ∀ x y z : ℤ, r ^ x * w * (r ^ y * w) * (r ^ z * w) = 1 → r ^ x = r ^ z := by
    intro x y z h
    -- `r^x u^y s^z = 1`
    have e : ∀ x y z : ℤ, r ^ x * w * (r ^ y * w) * (r ^ z * w) = r ^ x * u ^ y * s ^ z := by
      intro x y z
      calc _ = r ^ x * (w * r ^ y) * w * (r ^ z * w) := by simp only [mul_assoc]
        _ = r ^ x * u ^ y * (w * w * w) * s ^ z := by
            rw [← H.uw, H.rw_]; simp only [mul_assoc]
        _ = _ := by rw [H.w3, mul_one]
    have h1 := h
    rw [e] at h1
    have h2 : r ^ z * w * (r ^ y * w) * (r ^ x * w) = 1 := by
      have bw : ∀ n : ℤ, b * (r ^ n * w) * b = r ^ (-n) * w⁻¹ := by
        intro n
        have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
        have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
        rw [← H.br n, H.wab, mul_inv_rev, ai, bi]
        simp only [mul_assoc]
      have h3 : (b * (r ^ x * w) * b) * (b * (r ^ y * w) * b) * (b * (r ^ z * w) * b) = 1 := by
        calc _ = b * (r ^ x * w * (b * b) * (r ^ y * w) * (b * b) * (r ^ z * w)) * b := by
              simp only [mul_assoc]
          _ = _ := by rw [H.b2, mul_one, mul_one, h, mul_one, H.b2]
      rw [bw, bw, bw] at h3
      have h4 := congrArg (·⁻¹) h3
      simp only [mul_inv_rev, inv_inv, zpow_neg, inv_one] at h4
      -- w r^z w r^y w r^x = 1
      have h5 := congrArg (fun v => w⁻¹ * v * w) h4
      simpa [mul_assoc] using h5
    rw [e] at h2
    have h3 : u ^ y = r ^ (-x) * s ^ (-z) := by
      rw [zpow_neg, zpow_neg, eq_mul_inv_iff_mul_eq]
      exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact h1)
    have h4 : u ^ y = r ^ (-z) * s ^ (-x) := by
      rw [zpow_neg, zpow_neg, eq_mul_inv_iff_mul_eq]
      exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact h2)
    have h5 : r ^ (z - x) = s ^ (z - x) := by
      rw [sub_eq_add_neg, zpow_add, add_comm z, zpow_add s]
      have h6 := h3.symm.trans h4
      have h7 := congrArg (fun v => r ^ z * v * s ^ z) h6
      simpa [mul_assoc, zpow_neg] using h7
    have := H.dis _ _ h5
    rw [zpow_sub, mul_inv_eq_one] at this
    exact this.symm
  have cyc : r ^ x * w * (r ^ y * w) * (r ^ z * w) = 1 := by
    have h1 := congrArg (fun v => a * v * a) h
    simp only [mul_one, H.a2] at h1
    rw [← h1, H.wab]
    simp only [mul_assoc]
    rw [← mul_assoc a a, H.a2, one_mul]
  have cyc2 : r ^ y * w * (r ^ z * w) * (r ^ x * w) = 1 := by
    have h1 := congrArg (fun v => (r ^ x * w)⁻¹ * v * (r ^ x * w)) cyc
    simpa [mul_assoc] using h1
  have h1 := key _ _ _ cyc
  have h2 := key _ _ _ cyc2
  refine ⟨?_, h1.symm⟩
  rw [← h1, h2] at cyc
  simpa [pow_succ, mul_assoc] using cyc

/-- A chain with one reflection. -/
lemma one_refl {p q z : ℤ} (h : a * r ^ p * a * (r ^ q * b) * a * r ^ z = 1) :
    r ^ p = r ^ (-z) ∧ r ^ z * w⁻¹ * (r ^ z * w) * (r ^ q * w) = 1 := by
  have h1 : s ^ (-p) * (r ^ q * b * a) * r ^ z = 1 := by
    rw [← H.ar, ← h]; simp only [mul_assoc]
  have h2 : r ^ q * b * a = s ^ p * r ^ (-z) := by
    rw [zpow_neg r, eq_mul_inv_iff_mul_eq, ← inv_inv (s ^ p), ← zpow_neg]
    exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact h1)
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have h3 : r ^ q * b * a = s ^ (-z) * r ^ p := by
    -- `(r^q b)² = 1`
    have h4 : r ^ q * b = (r ^ q * b)⁻¹ := by
      rw [mul_inv_rev, bi, ← zpow_neg, ← H.br q]
      simp only [mul_assoc]
      rw [← mul_assoc, H.b2, one_mul]
    have h5 := congrArg (fun v => a * v⁻¹ * a) h2
    have h6 : a * (r ^ q * b * a)⁻¹ * a = r ^ q * b * a := by
      rw [mul_inv_rev, ← h4, ai, ← mul_assoc, H.a2, one_mul]
    simp only [h6] at h5
    rw [h5, mul_inv_rev, ← zpow_neg, ← zpow_neg, neg_neg, H.aconj, H.ar, H.as, neg_neg]
  have h4 : r ^ (p + z) = s ^ (p + z) := by
    have h5 := h2.symm.trans h3
    have h7 := congrArg (fun v => s ^ z * v * r ^ z) h5
    rw [zpow_add r, add_comm p z, zpow_add s]
    simpa [mul_assoc, zpow_neg] using h7.symm
  have h5 : r ^ p = r ^ (-z) := by
    have := H.dis _ _ h4
    rw [zpow_add] at this
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left this
  refine ⟨h5, ?_⟩
  have h6 : s ^ z * (r ^ q * w) * r ^ z = 1 := by
    rw [H.wab, ← mul_assoc (r ^ q), h3, h5]; group
  rw [H.mixed_iff]
  have h7 := congrArg (fun v => r ^ z * v * (r ^ z)⁻¹) h6
  simpa [mul_assoc] using h7

end Sys

section
variable {a b c : G} {D : Subgroup G} (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1)
  (h3 : (a * b) ^ 3 = 1) (hD : D = Subgroup.closure {b, c})
  (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
include a2 b2 c2 hD

omit a2 in
lemma mem_D {x : G} (hx : x ∈ D) : ∃ n : ℤ, x = (c * b) ^ n ∨ x = (c * b) ^ n * b := by
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have br : ∀ n : ℤ, b * (c * b) ^ n = (c * b) ^ (-n) * b := fun n => by
    have h := conj_zpow (a := b) (b := c * b) (i := n)
    have h2 : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by
      rw [mul_inv_rev, bi, inv_eq_of_mul_eq_one_left c2]; simp only [mul_assoc, b2, mul_one]
    rw [h2, inv_zpow, ← zpow_neg] at h
    rw [h, inv_mul_cancel_right]
  rw [hD] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · exact ⟨1, Or.inr (by simp [mul_assoc, b2])⟩
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, rfl | rfl⟩ := hx <;> obtain ⟨k, rfl | rfl⟩ := hy
    · exact ⟨n + k, Or.inl (by rw [zpow_add])⟩
    · exact ⟨n + k, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨n + -k, Or.inr (by rw [mul_assoc, br, zpow_add, mul_assoc])⟩
    · exact ⟨n + -k, Or.inl (by rw [mul_assoc, ← mul_assoc b, br, zpow_add, mul_assoc, b2, mul_one])⟩
  | inv x _ hx =>
    obtain ⟨n, rfl | rfl⟩ := hx
    · exact ⟨-n, Or.inl (by rw [zpow_neg])⟩
    · exact ⟨n, Or.inr (by rw [mul_inv_rev, bi, ← zpow_neg, br, neg_neg])⟩

include h3 hF

/-- Two collinear points have at most `P + 3M` common neighbours. -/
theorem card_common_le (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (h0 : 0 < orderOf (c * b)) {p q : G ⧸ D} (hpq : Nb a D p q) :
    {t | Nb a D p t ∧ Nb a D q t}.ncard ≤ pureCount a b c + 3 * mixedCount a b c := by
  have H := sys_of a2 b2 c2 h3 (by rw [← hD]; exact hF)
  obtain ⟨g, rfl, rfl⟩ := hpq
  set r := c * b with hr
  have rD : ∀ n : ℤ, r ^ n ∈ D := fun n => by
    rw [hD]
    exact zpow_mem (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) _
  have bD : b ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  set P := (Finset.range (orderOf r)).filter fun x : ℕ => Pure a b c x
  set M := (Finset.range (orderOf r)).filter fun x : ℕ => Mixed a b c x
  -- the four maps
  let f0 : ℕ → G ⧸ D := fun x => ((g * (r ^ (x : ℤ) * b)⁻¹ * a : G) : G ⧸ D)
  let f1 : ℕ → G ⧸ D := fun x => ((g * r ^ (x : ℤ) * a : G) : G ⧸ D)
  let f2 : ℕ → G ⧸ D := fun x => ((g * (r ^ (x : ℤ))⁻¹ * a : G) : G ⧸ D)
  let f3 : ℕ → G ⧸ D := fun x => ((g * a * r ^ (x : ℤ) * a : G) : G ⧸ D)
  have cov : {t | Nb a D ((g : G) : G ⧸ D) t ∧ Nb a D ((g * a : G) : G ⧸ D) t} ⊆
      ((P.image f0 ∪ (M.image f1 ∪ (M.image f2 ∪ M.image f3)) : Finset (G ⧸ D)) : Set (G ⧸ D)) := by
    -- reduction of exponents
    have red : ∀ n : ℤ, ∃ k : ℕ, k < orderOf r ∧ r ^ (k : ℤ) = r ^ n := fun n => by
      refine ⟨(n % orderOf r).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos n (by exact_mod_cast h0 : (0:ℤ) < orderOf r)
        have := Int.emod_nonneg n (by exact_mod_cast h0.ne' : (orderOf r : ℤ) ≠ 0)
        omega
      · rw [Int.toNat_of_nonneg (Int.emod_nonneg n (by exact_mod_cast h0.ne')), zpow_mod_orderOf]
    have xr : ∀ n : ℤ, χ (r ^ n) = 1 := fun n => by simp [hr, xb, xc]
    rintro t ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
    -- x = g d₃⁻¹, y = g a d₁, a d₁ a d₂ a d₃ = 1
    obtain ⟨d1, hd1, rfl⟩ : ∃ d ∈ D, y = g * a * d :=
      ⟨(g * a)⁻¹ * y, QuotientGroup.eq.1 hy.symm, by group⟩
    obtain ⟨d3, hd3, rfl⟩ : ∃ d ∈ D, x = g * d⁻¹ :=
      ⟨(g⁻¹ * x)⁻¹, inv_mem (QuotientGroup.eq.1 hx.symm), by group⟩
    obtain ⟨d2, hd2, e⟩ : ∃ d ∈ D, a * d1 * a * d * a * d3 = 1 := by
      refine ⟨_, QuotientGroup.eq.1 hxy, ?_⟩
      simp only [mul_inv_rev, ai]
      simp only [mul_assoc, inv_mul_cancel_left]
      calc _ = a * (d1 * ((a * a) * (d1⁻¹ * (a * (d3⁻¹ * ((a * a) * d3)))))) := by
            simp only [mul_assoc]
        _ = 1 := by rw [a2]; simp [a2]
    obtain ⟨x1, h1⟩ := mem_D b2 c2 hD hd1
    obtain ⟨x2, h2⟩ := mem_D b2 c2 hD hd2
    obtain ⟨x3, h3'⟩ := mem_D b2 c2 hD hd3
    have xe := congrArg χ e
    rw [← hr] at h1 h2 h3'
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
    -- a rotation value of a chain with one reflection
    have mix : ∀ {p q z : ℤ}, a * r ^ p * a * (r ^ q * b) * a * r ^ z = 1 →
        ∃ k ∈ M, r ^ (k : ℤ) = r ^ z := by
      intro p q z h
      obtain ⟨k, hk, e'⟩ := red z
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, q, ?_⟩, e'⟩
      have := (H.one_refl h).2
      rw [← e'] at this
      exact this
    have opp : ∀ {p q z : ℤ}, a * r ^ p * a * (r ^ q * b) * a * r ^ z = 1 →
        r ^ p = r ^ (-z) := fun h => (H.one_refl h).1
    have rot : ∀ A B : G, A * B = 1 → B * A = 1 := fun A B h => mul_eq_one_comm.1 h
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3' with rfl | rfl
    · simp [xa, xr] at xe
    · -- d₃ is the reflection, d₁ = r^{x1}
      right; right; right
      have h : a * r ^ x2 * a * (r ^ x3 * b) * a * r ^ x1 = 1 := by
        have := rot (a * r ^ x1) (a * r ^ x2 * a * (r ^ x3 * b))
          (by simpa only [mul_assoc] using e)
        simpa only [mul_assoc] using this
      obtain ⟨k, hk, e'⟩ := mix h
      refine ⟨k, hk, ?_⟩
      simp only [f3, e']; exact hxy
    · right; right; left
      obtain ⟨k, hk, e'⟩ := mix e
      exact ⟨k, hk, by simp only [f2, e']⟩
    · simp [xa, xb, xr] at xe
    · right; left
      have h : a * r ^ x2 * a * r ^ x3 * a * (r ^ x1 * b) = 1 := by
        have := rot (a * (r ^ x1 * b)) (a * r ^ x2 * a * r ^ x3)
          (by simpa only [mul_assoc] using e)
        simpa only [mul_assoc] using this
      have h' : a * r ^ x3 * a * (r ^ x1 * b) * a * r ^ x2 = 1 := by
        have := rot (a * r ^ x2) (a * r ^ x3 * a * (r ^ x1 * b))
          (by simpa only [mul_assoc] using h)
        simpa only [mul_assoc] using this
      obtain ⟨k, hk, e'⟩ := mix h'
      refine ⟨k, hk, ?_⟩
      simp only [f1, e', opp h', zpow_neg, inv_inv]
    · simp [xa, xb, xr] at xe
    · simp [xa, xb, xr] at xe
    · left
      obtain ⟨h1, h2⟩ := H.three_eq e
      obtain ⟨k, hk, e'⟩ := red x1
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, ?_⟩, ?_⟩
      · show (r ^ (k : ℤ) * (b * a)) ^ 3 = 1
        rw [e']; exact h1
      · simp only [f0, e', h2]
  refine (Set.ncard_le_ncard cov (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  have i0 : (P.image f0).card ≤ pureCount a b c := Finset.card_image_le
  have i1 : (M.image f1).card ≤ mixedCount a b c := Finset.card_image_le
  have i2 : (M.image f2).card ≤ mixedCount a b c := Finset.card_image_le
  have i3 : (M.image f3).card ≤ mixedCount a b c := Finset.card_image_le
  have j1 := Finset.card_union_le (P.image f0) (M.image f1 ∪ (M.image f2 ∪ M.image f3))
  have j2 := Finset.card_union_le (M.image f1) (M.image f2 ∪ M.image f3)
  have j3 := Finset.card_union_le (M.image f2) (M.image f3)
  omega

/-- If `ColCommon a D L` fails, then `L < P + 3M`. -/
theorem lt_of_not_colCommon (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (h0 : 0 < orderOf (c * b)) {L : ℕ} (h : ¬ ColCommon a D L) :
    L < pureCount a b c + 3 * mixedCount a b c := by
  simp only [ColCommon, not_forall, not_le] at h
  obtain ⟨p, q, hpq, h⟩ := h
  exact h.trans_le (card_common_le a2 b2 c2 h3 hD hF χ xa xb xc h0 hpq)

end
end Dense
