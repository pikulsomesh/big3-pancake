import NoChainLarge.Geo

/-! The curve of a cycle without short chords, with its points (`NO_CHAIN_LARGE.md`). -/

namespace NoChainLarge

open HardCase PathTheorem OddOrders

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}

section
variable (H : Pts a b c D)
include H

variable (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include xa xb xc

open Classical in
/-- `OddOrders.curve_of_ring`, and `g k` is on the point of `y k`. -/
theorem curve_of_ring' [Finite G] (hG : NoShort a b D) (hL : 0 < L) {T : ℕ} {y : ZMod L → G}
    (R : Ring a b c D T y) (hneq : ∀ k : ZMod L, k - 1 ≠ k) :
    ∃ (g : ZMod L → G) (i : ZMod L → ℕ), Curve a b c D χ L g i (fun k => χ (y k) = 1) ∧
      (∀ k, (g k : G ⧸ D) = y k) ∧
      ∃ k, T ≤ i k + 1 ∧ i k + 1 + T ≤ orderOf (c * b) := by
  have u1 : ∀ x : G, χ x ≠ 1 → χ x = -1 := fun x h => (Int.units_eq_one_or _).resolve_left h
  have m0 := orderOf_pos (c * b)
  let e : ZMod L → G := fun k => y (k - 1) * a
  let g : ZMod L → G := fun k => if χ (e k) = 1 then e k else e k * b
  let o : ZMod L → G := fun k => if χ (y k) = 1 then y k * b else y k
  have ge : ∀ k, g k = e k ∨ g k = e k * b := fun k => by simp only [g]; split_ifs <;> simp
  have oe : ∀ k, o k = y k ∨ o k = y k * b := fun k => by simp only [o]; split_ifs <;> simp
  have pe : ∀ k, (e k : G ⧸ D) = y k := fun k => by simp only [e]; rw [R.adj, sub_add_cancel]
  have pg : ∀ k, (g k : G ⧸ D) = y k := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [H.pb, pe]
  have po : ∀ k, (o k : G ⧸ D) = y k := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [H.pb]
  have hg : ∀ k, hx a b (g k) = hx a b (y (k - 1)) := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [e, hx_a H, hx_b H]
  have ho : ∀ k, hx a b (o k) = hx a b (y k) := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [hx_b H]
  have sg : ∀ k, χ (g k) = 1 := fun k => by
    simp only [g]; split_ifs with h
    · exact h
    · rw [chi_b xb, u1 _ h, neg_neg]
  have so : ∀ k, χ (o k) = -1 := fun k => by
    simp only [o]; split_ifs with h
    · rw [chi_b xb, h]
    · exact u1 _ h
  -- the turn
  have hi : ∀ k, ∃ i, i + 2 ≤ orderOf (c * b) ∧ o k = g k * (c * b) ^ (i + 1) * b := by
    intro k
    obtain ⟨j, hj, h | h⟩ := mem_coset H ((po k).trans (pg k).symm)
    · have := so k
      rw [h, chi_pow xb xc, sg] at this
      exact absurd this (by decide)
    · refine ⟨j, ?_, by rw [h, pow_b H]⟩
      by_contra hj'
      have h1 : o k = g k * b := by
        rw [h, mul_b_last H (g k), show orderOf (c * b) - 1 = j by omega]
      have h2 := ho k
      rw [h1, hx_b H, hg] at h2
      exact hneq k (R.hinj _ _ h2)
  choose i hi1 hi2 using hi
  have hn : ∀ k, nxt a b c g i k = o k * a := fun k => by rw [nxt, ← hi2]
  have hnU : ∀ k, χ (y k) = 1 → nxt a b c g i k = y k * b * a := fun k h => by
    rw [hn]; simp only [o, h, ite_true]
  have es : ∀ k, e (k + 1) = y k * a := fun k => by simp only [e, add_sub_cancel_right]
  -- hexagons off the cycle
  have offP : ∀ k j, 0 < j → j < orderOf (c * b) → j ≠ i k + 1 → ∀ n,
      hx a b (g k * (c * b) ^ j) ≠ hx a b (y n) := by
    intro k j h0 hj hji n h
    have h1 : k = n ∨ k = n + 1 := by
      rcases hx_pts H h with (h1 | h1) | ⟨s, h1⟩
      · left; apply R.pinj; rw [← pg, ← p_pow H (g k) j, h1]
      · left; apply R.pinj; rw [← pg, ← p_pow H (g k) j, h1, H.pb]
      · rw [p_pow H, pg] at h1
        cases s
        · right; exact R.pinj _ _ (h1.trans (R.adj n))
        · exact absurd h1.symm (R.pu0 _ _)
    rcases h1 with rfl | rfl
    · rw [← ho] at h
      rcases same H h.symm ((po k).trans (by rw [p_pow H, pg])) with h2 | h2
      · have := so k
        rw [← h2, chi_pow xb xc, sg] at this
        exact absurd this (by decide)
      · rw [hi2, H.bb] at h2
        exact hji (pow_inj hj (by have := hi1 k; omega) h2)
    · have h3 := hg (n + 1)
      rw [add_sub_cancel_right, ← h] at h3
      rcases same H h3 (p_pow H _ _).symm with h2 | h2
      · have := pow_inj (b := b) (c := c) (u := g (n + 1)) (l := 0) hj m0
          (by rw [pow_zero, mul_one]; exact h2)
        omega
      · have := congrArg χ h2
        rw [chi_pow xb xc, chi_b xb, sg] at this
        exact absurd this (by decide)
  have offU : ∀ k j, χ (y k) = 1 → 0 < j → j < orderOf (c * b) → ∀ n,
      hx a b (nxt a b c g i k * (c * b) ^ j) ≠ hx a b (y n) := by
    intro k j hk h0 hj n h
    have h1 : k = n := by
      rcases hx_pts H h with (h1 | h1) | ⟨s, h1⟩
      · refine absurd ?_ (R.pu0 k n)
        rw [← hnU k hk, ← p_pow H _ j, h1]
      · refine absurd ?_ (R.pu0 k n)
        rw [← hnU k hk, ← p_pow H _ j, h1, H.pb]
      · rw [p_pow H, hnU k hk] at h1
        cases s
        · exact absurd (h1.trans (R.adj n)) (R.pu0 _ _)
        · exact R.uu0 _ _ h1
    subst h1
    have h3 : hx a b (nxt a b c g i k) = hx a b (y k) := by rw [hnU k hk, hx_a H, hx_b H]
    rw [← h] at h3
    rcases same H h3 (p_pow H _ _).symm with h2 | h2
    · have := pow_inj (b := b) (c := c) (u := nxt a b c g i k) (l := 0) hj m0
        (by rw [pow_zero, mul_one]; exact h2)
      omega
    · have := congrArg χ h2
      rw [chi_pow xb xc, chi_b xb] at this
      rcases Int.units_eq_one_or (χ (nxt a b c g i k)) with h4 | h4 <;> rw [h4] at this <;>
        exact absurd this (by decide)
  -- `nb x s` is `q * a` for `q` in the same edge
  have hnb : ∀ x s, ∃ q, nb a b x s = q * a ∧ (q : G ⧸ D) = x ∧ hx a b q = hx a b x := by
    intro x s
    cases s
    · exact ⟨x, rfl, rfl, rfl⟩
    · exact ⟨x * b, rfl, H.pb x, hx_b H x⟩
  have hon : ∀ {p : G ⧸ D}, OnC a b c D g i (fun k => χ (y k) = 1) p →
      (∃ k, p = y k) ∨ ∃ k, p = (y k * b * a : G) := by
    rintro p (⟨k, h⟩ | ⟨k, h1, h⟩)
    · exact Or.inl ⟨k, h.trans (pg k)⟩
    · exact Or.inr ⟨k, by rw [h, hnU k h1]⟩
  have off : ∀ k j, 0 < j → j < orderOf (c * b) → j ≠ i k + 1 → ∀ s,
      ¬ OnC a b c D g i (fun k => χ (y k) = 1) (nb a b (g k * (c * b) ^ j) s : G) := by
    intro k j h0 hj hji s h
    have h1 := offP k j h0 hj hji
    obtain ⟨q, h2, h3, h4⟩ := hnb (g k * (c * b) ^ j) s
    rw [← h4] at h1
    rw [h2] at h
    rw [p_pow H, pg] at h3
    rcases hon h with ⟨l, h⟩ | ⟨l, h⟩
    · by_cases hkl : k = l
      · subst hkl; exact H.ne1 q (h3.trans h.symm)
      · exact R.pp1 k l hkl q h1 h3 h
    · exact R.pu1 k l q h1 h3 h
  refine ⟨g, i, ⟨hL, sg, hi1, fun k hk => ?_, fun k hk => ?_, fun k l h => ?_, fun k l hk => ?_,
    fun k l hk hl h => ?_, off, ?_, ?_⟩, pg, ?_⟩
  · have h1 : χ (y k * a) = 1 := by rw [chi_a xa, u1 _ hk, neg_neg]
    rw [hn]; simp only [g, o, es, h1, hk, ite_true, ite_false]
  · have h1 : χ (y k * a) ≠ 1 := by rw [chi_a xa, hk]; decide
    rw [hnU k hk]; simp only [g, es, h1, ite_false]
    rw [← H.aba, H.aa]
  · rw [pg, pg] at h; exact R.pinj _ _ h
  · rw [hnU k hk, pg]; exact R.pu0 _ _
  · rw [hnU k hk, hnU l hl] at h; exact R.uu0 _ _ h
  · intro k j hk h0 hj s h
    have h1 := offU k j hk h0 hj
    obtain ⟨q, h2, h3, h4⟩ := hnb (nxt a b c g i k * (c * b) ^ j) s
    rw [← h4] at h1
    rw [h2] at h
    rw [p_pow H, hnU k hk] at h3
    rcases hon h with ⟨l, h⟩ | ⟨l, h⟩
    · exact R.pu1 l k (q * a) (by simpa only [hx_a H] using h1) h (by rw [H.aa]; exact h3)
    · by_cases hkl : k = l
      · subst hkl; exact H.ne1 q (h3.trans h.symm)
      · exact R.uu1 k l hkl q h1 h3 h
  · intro k l j j' h0 hj hji h0' hj' hji' s s' h
    have h1 := offP k j h0 hj hji
    have h1' := offP l j' h0' hj' hji'
    obtain ⟨q, h2, h3, h4⟩ := hnb (g k * (c * b) ^ j) s
    obtain ⟨q', h2', h3', h4'⟩ := hnb (g l * (c * b) ^ j') s'
    rw [h2, h2'] at h
    by_cases hkl : k = l
    · subst hkl
      refine ⟨rfl, ?_⟩
      have h5 := two_hex H hG (q := q) (r := q') (by rw [h3, h3', p_pow H, p_pow H]) h
      rw [h4, h4'] at h5
      rcases same H h5 (by rw [p_pow H, p_pow H]) with h6 | h6
      · exact (pow_inj hj' hj h6).symm
      · have := congrArg χ h6
        rw [chi_pow xb xc, chi_b xb, chi_pow xb xc, sg] at this
        exact absurd this (by decide)
    · exfalso
      refine R.pp2 k l hkl q (q' * a) (by rwa [h4]) (by rwa [hx_a H, h4']) ?_
        (by rw [h3, p_pow H, pg]) h (by rw [H.aa, h3', p_pow H, pg])
      intro h5
      rw [hx_a H, h4, h4'] at h5
      rcases hx_pts H h5.symm with (h6 | h6) | ⟨s₂, h6⟩
      · have := congrArg (fun x : G => (x : G ⧸ D)) h6
        simp only [p_pow H, pg] at this
        exact hkl (R.pinj _ _ this).symm
      · have := congrArg (fun x : G => (x : G ⧸ D)) h6
        simp only [p_pow H, H.pb, pg] at this
        exact hkl (R.pinj _ _ this).symm
      · exact off k j h0 hj hji s₂ (Or.inl ⟨l, by rw [← h6, p_pow H]⟩)
  · obtain ⟨k, hk⟩ := R.wide
    rw [← es] at hk
    have h1 : ¬ Near b c T ((c * b) ^ (i (k + 1) + 1)) := by
      intro h
      apply hk
      have h2 : g (k + 1) * (c * b) ^ (i (k + 1) + 1) * b = o (k + 1) := (hi2 _).symm
      have h3 : Near b c T ((g (k + 1))⁻¹ * o (k + 1)) := by
        rw [← h2, mul_assoc, inv_mul_cancel_left]; exact (Near.mul_b H).2 h
      have h4 : Near b c T ((e (k + 1))⁻¹ * o (k + 1)) := by
        rcases ge (k + 1) with h5 | h5
        · rwa [h5] at h3
        · rw [h5, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, mul_assoc] at h3
          exact (Near.b_mul H).1 h3
      rcases oe (k + 1) with h5 | h5
      · rwa [h5] at h4
      · rw [h5, ← mul_assoc] at h4; exact (Near.mul_b H).1 h4
    refine ⟨k + 1, ?_, ?_⟩
    · by_contra h
      exact h1 ⟨(i (k + 1) + 1 : ℕ), by omega, Or.inl (zpow_natCast _ _).symm⟩
    · by_contra h
      have := hi1 (k + 1)
      refine h1 ⟨((i (k + 1) + 1 : ℕ) : ℤ) - orderOf (c * b), by omega, Or.inl ?_⟩
      rw [zpow_sub, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, inv_one, mul_one]

/-- **The curve of the shortest cycle.** -/
theorem curve_of_geo [Finite G] (hG : NoShort a b D) (hL : 5 ≤ L) {y : ZMod L → G} (g : Geo a b D y)
    (hT : ∃ k, ¬ Near b c 2 ((y k * a)⁻¹ * y (k + 1))) :
    ∃ (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop), Curve a b c D χ L g i neg ∧
      Near4 a b D g ∧ (∃ k, neg k) ∧ ∃ k, i k + 3 ≤ orderOf (c * b) := by
  have R := g.ring H hG hL hT
  have hneq : ∀ k : ZMod L, k - 1 ≠ k := by
    intro k h
    have h1 : (1 : ZMod L) = 0 := by linear_combination -h
    have : Fact (1 < L) := ⟨by omega⟩
    exact one_ne_zero h1
  have tr : ∀ {g y : ZMod L → G}, (∀ k, (g k : G ⧸ D) = y k) → Near4 a b D y → Near4 a b D g := by
    intro g y h h' k l h1
    rw [h, h] at h1; exact h' k l h1
  by_cases h : ∃ k, χ (y k) = 1
  · obtain ⟨g', i, C, hp, k, -, hk⟩ := curve_of_ring' H xa xb xc hG (by omega) R hneq
    exact ⟨g', i, _, C, tr hp g.near4, h, k, by omega⟩
  · push Not at h
    obtain ⟨g', i, C, hp, k, -, hk⟩ := curve_of_ring' H xa xb xc hG (by omega) (R.rev H) hneq
    refine ⟨g', i, _, C, tr hp g.near4_rev, ⟨0, ?_⟩, k, by omega⟩
    have := (Int.units_eq_one_or (χ (y (-0)))).resolve_left (h _)
    rw [chi_a xa, this, neg_neg]

end

end NoChainLarge
