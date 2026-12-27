import ShortRel.SixCount
import ShortRel.SixData

/-! At most seven neighbours. With 1, 2, 3 or 5 there is only one point, with 4 there are nine points, an odd
number, and for 6 and 7 the tables give the forest. So the forest exists in every quotient
(`lovasz/SIX_POINTS.md`, section 4). -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The number of neighbours is not 1, 2, 3 or 5. -/
theorem few_none [Finite G] (P : Par a b c χ) (R : Rel a b c) (haD : a ∉ Subgroup.closure {b, c})
    (h : (nbrs a (Subgroup.closure {b, c})).ncard ∣ 2 ∨ (nbrs a (Subgroup.closure {b, c})).ncard = 3 ∨
      (nbrs a (Subgroup.closure {b, c})).ncard = 5) : False := by
  have hper := Table.rots_triv P R (pow_nbrs P R)
  set n := (nbrs a (Subgroup.closure {b, c})).ncard with hn
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  let o : G ⧸ Subgroup.closure {b, c} := ((1 : G) : G ⧸ Subgroup.closure {b, c})
  have fix : ∀ x ∈ Subgroup.closure {b, c}, x • o = o := fun x hx =>
    QuotientGroup.eq.2 (by change (x * 1)⁻¹ * 1 ∈ _; simpa using hx)
  let X : ℤ → G ⧸ Subgroup.closure {b, c} := fun k => (b * c) ^ k • a • o
  have hX : ∀ k, X k = (b * c) ^ k • a • o := fun _ => rfl
  have X0 : X 0 = a • o := by rw [hX, zpow_zero, one_smul]
  have ne : X 0 ≠ o := by
    rw [X0]
    intro h
    have := QuotientGroup.eq.1 h
    change (a * 1)⁻¹ * 1 ∈ _ at this
    rw [mul_one, mul_one] at this
    exact haD (by simpa using Subgroup.inv_mem _ this)
  have aa : ∀ p : G ⧸ Subgroup.closure {b, c}, a • a • p = p := fun p => by
    rw [smul_smul, P.I.a2, one_smul]
  have cc : ∀ p : G ⧸ Subgroup.closure {b, c}, c • c • p = p := fun p => by
    rw [smul_smul, P.I.c2, one_smul]
  have aX0 : a • X 0 = o := by rw [X0, aa]
  have ρX : ∀ k l : ℤ, (b * c) ^ k • X l = X (k + l) := fun k l => by
    rw [hX, hX, smul_smul, ← zpow_add]
  -- the reflection `r = bcbcb`
  have hr := comm_r P.I R.braid R.sb
  set r := b * c * b * c * b with hrd
  have r2 : r * r = 1 := by simp only [hrd, mul_assoc, P.cc, P.bb, P.I.b2]
  have rρ : r * (b * c) * r⁻¹ = (b * c)⁻¹ := by
    rw [inv_eq_of_mul_eq_one_left r2, hrd]
    simp only [mul_assoc, mul_inv_rev, P.ib, P.ic, P.bb, P.cc, P.I.b2]
  have rk : ∀ k : ℤ, r * (b * c) ^ k = (b * c) ^ (-k) * r := fun k => by
    have := conj_zpow (a := r) (b := b * c) (i := k)
    rw [rρ, inv_zpow, ← zpow_neg] at this
    rw [this, inv_mul_cancel_right]
  have rD : r ∈ Subgroup.closure {b, c} := by
    rw [hrd]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hbD hcD) hbD) hcD) hbD
  have rX : ∀ k, r • X k = X (-k) := fun k => by
    rw [hX, smul_smul, rk, mul_smul, smul_smul r a, hr, mul_smul, fix r rD]
  have hbr : b = (b * c) ^ (-2 : ℤ) * r := by
    rw [zpow_neg, eq_inv_mul_iff_mul_eq, hrd, zpow_ofNat, pow_two]; simp only [mul_assoc]
  have hcr : c = (b * c) ^ (-3 : ℤ) * r := by
    rw [zpow_neg, eq_inv_mul_iff_mul_eq, hrd, zpow_ofNat]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, P.I.c2, mul_one]
  have hb' : ∀ p : G ⧸ Subgroup.closure {b, c}, b • p = (b * c) ^ (-2 : ℤ) • r • p := fun p => by
    rw [smul_smul]; exact congrArg (· • p) hbr
  have hc' : ∀ p : G ⧸ Subgroup.closure {b, c}, c • p = (b * c) ^ (-3 : ℤ) • r • p := fun p => by
    rw [smul_smul]; exact congrArg (· • p) hcr
  have bX : ∀ k, b • X k = X (-2 - k) := fun k => by
    rw [hb', rX, ρX]; congr 1
  have cX : ∀ k, c • X k = X (-3 - k) := fun k => by
    rw [hc', rX, ρX]; congr 1
  have per : ∀ k, X (n + k) = X k := fun k => by
    rw [← ρX, zpow_natCast]; exact hper _
  have ra : ∀ p : G ⧸ Subgroup.closure {b, c}, r • a • p = a • r • p := fun p => by
    rw [smul_smul, hr, mul_smul]
  have a2 : a • X (-2) = X (-2) := by
    have h1 : X (-2) = b • a • o := by rw [← X0, bX]; rfl
    rw [h1]
    calc a • b • a • o = (a * b * a) • o := by simp only [mul_smul]
      _ = b • a • b • o := by rw [P.braid]; simp only [mul_smul]
      _ = _ := by rw [fix b hbD]
  have sa : ∀ p : G ⧸ Subgroup.closure {b, c}, c • a • b • a • c • a • p = a • c • a • b • a • c • p := by
    intro p
    have := congrArg (· • p) R.sa
    simpa only [mul_smul] using this
  have E1 : a • X (-1) = c • a • b • a • X (-3) := by
    have h1 := sa o
    rw [← X0, cX, fix c hcD, ← X0, bX, sub_zero, sub_zero, a2, cX] at h1
    simpa using h1.symm
  rcases h with h | h | h
  · obtain ⟨m, hm⟩ := h
    have h1 : ∀ m : ℕ, X (-(n * m : ℕ)) = X 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← ih, ← per]; congr 1; push_cast; ring
    have h2 := h1 m
    rw [← hm] at h2
    have h3 : X (-2) = X 0 := h2
    rw [h3, aX0] at a2
    exact ne a2.symm
  · rw [h] at per
    have h1 : X (-3) = X 0 := (per (-3)).symm
    rw [h1, aX0, fix b hbD, ← X0, cX, sub_zero, h1] at E1
    have h2 : X (-1) = o := by rw [← aa (X (-1)), E1, aX0]
    apply ne
    have h3 := ρX 1 (-1)
    rw [h2, fix _ (Subgroup.zpow_mem _ (Subgroup.mul_mem _ hbD hcD) 1)] at h3
    exact h3.symm
  · rw [h] at per
    have p2 : X (-3) = X 2 := (per (-3)).symm
    have p1 : X (-4) = X 1 := (per (-4)).symm
    have a2' : a • X 2 = X 2 := by
      have := congrArg (r • ·) a2
      simpa only [ra, rX, neg_neg] using this
    have r1 : a • X 1 = r • a • X (-1) := by rw [ra, rX, neg_neg]
    have hy : a • X (-1) = (b * c) ^ (-3 : ℤ) • a • X (-1) := by
      conv_lhs => rw [E1, p2, a2', bX]
      change c • a • X (-4) = _
      rw [p1, r1]
      rw [hc', smul_smul r r, r2, one_smul]
    set y := a • X (-1) with hyd
    have hy5 : (b * c) ^ (5 : ℤ) • y = y := by
      have := hper y
      rw [h] at this
      exact_mod_cast this
    have hy3 : (b * c) ^ (3 : ℤ) • y = y := by
      conv_lhs => rw [hy, smul_smul, ← zpow_add]
      simp
    have hy1 : (b * c) ^ (1 : ℤ) • y = y := by
      have e : (b * c) ^ (1 : ℤ) = (b * c) ^ (3 : ℤ) * (b * c) ^ (3 : ℤ) * ((b * c) ^ (5 : ℤ))⁻¹ := by
        rw [← zpow_add, ← zpow_neg, ← zpow_add]; norm_num
      rw [e, mul_smul, mul_smul, inv_smul_eq_iff.2 hy5.symm, hy3, hy3]
    have by1 : b • y = r • y := by
      have e : r = b * (b * c) ^ (-2 : ℤ) := by
        have := rk (-2)
        rw [neg_neg] at this
        calc r = (b * c) ^ (-2 : ℤ) * (r * (b * c) ^ (-2 : ℤ)) := by
              rw [this, ← mul_assoc, ← zpow_add]; simp
          _ = _ := by rw [← mul_assoc, ← hbr]
      have h2 : (b * c) ^ (-2 : ℤ) • y = y := by
        rw [show (-2 : ℤ) = -(1 + 1) by norm_num, zpow_neg, inv_smul_eq_iff, zpow_add, mul_smul, hy1, hy1]
      rw [e, mul_smul, h2]
    -- the point `X (-2)`
    have h3 := sa (X (-2))
    rw [a2, cX] at h3
    change c • a • b • a • X (-1) = a • c • a • b • a • X (-1) at h3
    rw [← hyd, by1, ← r1, aa, cX, show (-3 - 1 : ℤ) = -4 by norm_num, p1, r1] at h3
    have h4 : y = X (-1) := by
      have := congrArg (r • ·) h3
      simp only [rX, smul_smul r r, r2, one_smul] at this
      exact this.symm
    rw [h4, ρX] at hy1
    have h5 : X (-1) = X 0 := hy1.symm
    have h6 : X (-2) = X 0 := by
      have := ρX (-1) (-1)
      rw [h5, ρX] at this
      rw [← h5]; exact this.symm
    rw [h6, aX0] at a2
    exact ne a2.symm

/-- **The forest for the six points exists in every quotient.** -/
theorem forest_all [Fintype G] (P : Par a b c χ) (R : Rel a b c)
    (haD : a ∉ Subgroup.closure {b, c}) (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))) :
    6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard ∧ HasForest a b c := by
  have h0 : 0 < (nbrs a (Subgroup.closure {b, c})).ncard := FaceSmall.pos_nbrs
  have h1 := few_none P R haD
  by_cases h8 : 8 ≤ (nbrs a (Subgroup.closure {b, c})).ncard
  · exact ⟨by omega, forest_eight P R haD hv h8⟩
  have h : (nbrs a (Subgroup.closure {b, c})).ncard = 4 ∨ (nbrs a (Subgroup.closure {b, c})).ncard = 6 ∨
      (nbrs a (Subgroup.closure {b, c})).ncard = 7 := by
    generalize (nbrs a (Subgroup.closure {b, c})).ncard = n at *
    push Not at h8
    interval_cases n <;> first | omega | exact (h1 (by decide)).elim
  rcases h with h | h | h
  · rw [Table.card_eq (T := Table.data4) P R Table.ok4 h (by decide) haD] at hv
    exact absurd hv (by decide)
  · exact ⟨h.ge, Table.hasForest P R Table.ok6 h (by decide) haD Table.forest6⟩
  · exact ⟨by omega, Table.hasForest P R Table.ok7 h (by decide) haD Table.forest7⟩

end ShortRel
