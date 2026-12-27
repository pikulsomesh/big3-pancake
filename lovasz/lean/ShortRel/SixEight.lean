import ShortRel.SixFar

/-! Eight neighbours: the points `caD` and `acaD` of the walk are not neighbours either
(`lovasz/SIX_POINTS.md`, section 4). -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The group argument: `a`, a rotation `ρ` of order 8 and a reflection `r` that commutes with `a`. -/
lemma eight_aux {a ρ r : G} (a2 : a * a = 1) (r2 : r * r = 1) (rρ : r * ρ * r = ρ⁻¹)
    (ra : r * a = a * r) (h1 : a * (ρ * a * ρ⁻¹) = ρ * a * ρ⁻¹ * a)
    (h2 : a * (ρ ^ (2 : ℤ) * a * ρ ^ (-2 : ℤ)) * a = ρ ^ (2 : ℤ) * r) (h8 : ρ ^ (8 : ℤ) = 1)
    (hN : ∀ i j : ℤ, a * ρ ^ i * a = ρ ^ j → 8 ∣ i) (q t : ℤ)
    (h : a * ρ ^ (-3 : ℤ) * a * ρ ^ (3 : ℤ) * a = ρ ^ q * a * ρ ^ t) : False := by
  have aa : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, a2, one_mul]
  have rr : ∀ x, r * (r * x) = x := fun x => by rw [← mul_assoc, r2, one_mul]
  have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left r2
  have rk : ∀ k : ℤ, r * ρ ^ k * r = ρ ^ (-k) := fun k => by
    have := conj_zpow (a := r) (b := ρ) (i := k)
    rw [ir, rρ, inv_zpow, ← zpow_neg] at this
    exact this.symm
  let A : ℤ → G := fun i => ρ ^ i * a * ρ ^ (-i)
  have hA : ∀ i, A i = ρ ^ i * a * ρ ^ (-i) := fun _ => rfl
  have A0 : A 0 = a := by simp [A]
  have sq : ∀ i, A i * A i = 1 := fun i => by
    calc A i * A i = ρ ^ i * a * (ρ ^ (-i) * ρ ^ i) * a * ρ ^ (-i) := by simp only [A, mul_assoc]
      _ = ρ ^ i * (a * a) * ρ ^ (-i) := by rw [← zpow_add, neg_add_cancel, zpow_zero, mul_one, mul_assoc _ a a]
      _ = 1 := by rw [a2, mul_one, ← zpow_add, add_neg_cancel, zpow_zero]
  have sqm : ∀ i x, A i * (A i * x) = x := fun i x => by rw [← mul_assoc, sq, one_mul]
  have shift : ∀ k i, ρ ^ k * A i * ρ ^ (-k) = A (k + i) := fun k i => by
    simp only [A]
    rw [show ρ ^ k * (ρ ^ i * a * ρ ^ (-i)) * ρ ^ (-k) = (ρ ^ k * ρ ^ i) * a * (ρ ^ (-i) * ρ ^ (-k)) by
      simp only [mul_assoc], ← zpow_add, ← zpow_add, neg_add_rev]
  have shift3 : ∀ k i j l, ρ ^ k * (A i * A j * A l) * ρ ^ (-k) = A (k + i) * A (k + j) * A (k + l) := by
    intro k i j l
    rw [← shift, ← shift, ← shift]
    simp only [zpow_neg]; group
  have flip : ∀ i, r * A i * r = A (-i) := fun i => by
    calc r * A i * r = r * ρ ^ i * (r * r) * a * ρ ^ (-i) * r := by
          rw [r2]; simp only [A, mul_assoc, one_mul]
      _ = (r * ρ ^ i * r) * (r * a) * ρ ^ (-i) * r := by simp only [mul_assoc]
      _ = ρ ^ (-i) * a * (r * ρ ^ (-i) * r) := by rw [rk, ra]; simp only [mul_assoc]
      _ = A (-i) := by rw [rk]
  have eq8 : ∀ i j, A i = A j → 8 ∣ i - j := by
    intro i j hij
    refine hN (i - j) (i - j) ?_
    have := congrArg (fun x => ρ ^ (-j) * x * ρ ^ i * a) hij
    simp only [A] at this
    have e1 : ρ ^ (-j) * (ρ ^ i * a * ρ ^ (-i)) * ρ ^ i * a = ρ ^ (i - j) := by
      rw [show i - j = -j + i by ring, zpow_add, zpow_neg ρ i]
      simp only [mul_assoc, inv_mul_cancel_left, a2, mul_one]
    have e2 : ρ ^ (-j) * (ρ ^ j * a * ρ ^ (-j)) * ρ ^ i * a = a * ρ ^ (i - j) * a := by
      rw [show i - j = -j + i by ring, zpow_add, zpow_neg ρ j]
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [e1, e2] at this
    exact this.symm
  have per : ∀ i j, 8 ∣ i - j → A i = A j := by
    rintro i j ⟨k, hk⟩
    obtain rfl : i = j + 8 * k := by omega
    have e : ρ ^ (8 * k) = 1 := by rw [zpow_mul, h8, one_zpow]
    simp only [A]
    rw [zpow_add, e, mul_one, neg_add, zpow_add, zpow_neg ρ (8 * k), e, inv_one, mul_one]
  -- the relation
  have hq : A 0 * A (-3) * A 0 = A q := by
    have e : A 0 * A (-3) * A 0 = ρ ^ q * a * ρ ^ t := by
      rw [← h, A0, hA, neg_neg]; simp only [mul_assoc]
    have e2 : ρ ^ q * a * ρ ^ t * (ρ ^ q * a * ρ ^ t) = 1 := by
      rw [← e]; simp only [mul_assoc, sqm, sq]
    have e3 : 8 ∣ t + q := by
      refine hN _ (-(t + q)) ?_
      have := congrArg (fun x => ρ ^ (-q) * x * ρ ^ (-t)) e2
      have e4 : ρ ^ (-q) * (ρ ^ q * a * ρ ^ t * (ρ ^ q * a * ρ ^ t)) * ρ ^ (-t) = a * ρ ^ (t + q) * a := by
        rw [zpow_add, zpow_neg, zpow_neg]; group
      rw [e4, mul_one, ← zpow_add] at this
      rw [this]; congr 1; ring
    obtain ⟨k, hk⟩ := e3
    obtain rfl : t = -q + 8 * k := by omega
    rw [e, zpow_add, zpow_mul, h8, one_zpow, mul_one]
  have hq' : A 0 * A 3 * A 0 = A (-q) := by
    rw [← flip q, ← hq]
    have := flip (-3)
    rw [neg_neg] at this
    rw [← this]
    have e := flip 0
    rw [neg_zero] at e
    conv_lhs => rw [← e]
    simp only [mul_assoc, rr]
  have c23 : A 2 * A 3 * A 2 = A 3 := by
    have c : A 0 * A 1 = A 1 * A 0 := by
      rw [A0, hA, zpow_one, zpow_neg, zpow_one]; exact h1
    have c' : A 2 * A 3 = A 3 * A 2 := by
      have := congrArg (fun x => ρ ^ (2 : ℤ) * x * ρ ^ (-2 : ℤ)) c
      have e : ∀ i j, ρ ^ (2 : ℤ) * (A i * A j) * ρ ^ (-2 : ℤ) = A (2 + i) * A (2 + j) := fun i j => by
        rw [← shift, ← shift, zpow_neg]; group
      simp only [e] at this
      exact this
    rw [c', mul_assoc, sq, mul_one]
  have h2' : A 0 * A 2 * A 0 = ρ ^ (2 : ℤ) * r := by rw [A0, hA]; exact h2
  have key : A (2 + q) = A (-q) := by
    have e1 : ρ ^ (2 : ℤ) * r * A (-q) * (r * ρ ^ (-2 : ℤ)) = A (2 + q) := by
      rw [← shift 2 q, ← neg_neg q, ← flip (-q), neg_neg]; simp only [mul_assoc]
    have e2 : r * ρ ^ (-2 : ℤ) = ρ ^ (2 : ℤ) * r := by
      have := rk (-2)
      rw [neg_neg] at this
      rw [← this]; simp only [mul_assoc, r2, mul_one]
    rw [← e1, e2, ← h2', ← hq']
    calc A 0 * A 2 * A 0 * (A 0 * A 3 * A 0) * (A 0 * A 2 * A 0)
        = A 0 * (A 2 * A 3 * A 2) * A 0 := by simp only [mul_assoc, sqm]
      _ = _ := by rw [c23]
  have k1 := eq8 _ _ key
  rcases (by omega : 8 ∣ -q - 1 ∨ 8 ∣ q - 3) with h | h
  · rw [per _ _ h] at hq'
    have c : A 0 * A 1 = A 1 * A 0 := by
      rw [A0, hA, zpow_one, zpow_neg, zpow_one]; exact h1
    have : A 3 = A 1 := by
      calc A 3 = A 0 * (A 0 * A 3 * A 0) * A 0 := by simp only [mul_assoc, sqm, sq, mul_one]
        _ = A 1 := by rw [hq', c, mul_assoc, sq, mul_one]
    have := eq8 _ _ this
    omega
  · rw [per _ _ h] at hq
    -- `A(-3) A0 A(-3) = A2`
    have e1 : A (-3) * A 0 * A (-3) = A 2 := by
      have := shift3 3 0 (-3) 0
      rw [hq, shift] at this
      have h6 : A 3 * A 0 * A 3 = A 6 := by simpa using this.symm
      have := congrArg (fun x => r * x * r) h6
      have e : r * (A 3 * A 0 * A 3) * r = A (-3) * A 0 * A (-3) := by
        rw [← flip 3]
        have e0 := flip 0
        rw [neg_zero] at e0
        conv_rhs => rw [← e0]
        simp only [mul_assoc, rr]
      simp only [e, flip] at this
      rw [this]; exact per _ _ (by norm_num)
    have e2 : A 0 * A 2 = A 3 * A (-3) := by rw [← e1, ← hq]; simp only [mul_assoc]
    have e3 : A 0 * A 2 = ρ ^ (2 : ℤ) * (r * a) := by
      calc A 0 * A 2 = A 0 * A 2 * A 0 * A 0 := by rw [mul_assoc _ (A 0), sq, mul_one]
        _ = _ := by rw [h2', A0, mul_assoc]
    have p6 : ρ ^ (-6 : ℤ) = ρ ^ (2 : ℤ) := by
      rw [show (2 : ℤ) = -6 + 8 by norm_num, zpow_add, h8, mul_one]
    have e4 : A 3 * A (-3) = ρ ^ (3 : ℤ) * (A 0 * A 2) * ρ ^ (5 : ℤ) := by
      rw [A0, hA, hA, hA, neg_neg]
      calc ρ ^ (3 : ℤ) * a * ρ ^ (-3 : ℤ) * (ρ ^ (-3 : ℤ) * a * ρ ^ (3 : ℤ))
          = ρ ^ (3 : ℤ) * a * (ρ ^ (-3 : ℤ) * ρ ^ (-3 : ℤ)) * a * ρ ^ (3 : ℤ) := by simp only [mul_assoc]
        _ = ρ ^ (3 : ℤ) * a * ρ ^ (2 : ℤ) * a * ρ ^ (3 : ℤ) := by rw [← zpow_add]; norm_num [p6]
        _ = ρ ^ (3 : ℤ) * a * ρ ^ (2 : ℤ) * a * (ρ ^ (-2 : ℤ) * ρ ^ (5 : ℤ)) := by
            rw [← zpow_add]; norm_num
        _ = _ := by simp only [mul_assoc]
    rw [← e2, e3] at e4
    have e5 : a * ρ ^ (5 : ℤ) * a = ρ ^ (3 : ℤ) := by
      have e6 : r * a = ρ ^ (3 : ℤ) * (r * (a * ρ ^ (5 : ℤ))) := by
        have := congrArg (ρ ^ (-2 : ℤ) * ·) e4
        have z : ∀ x, ρ ^ (-2 : ℤ) * (ρ ^ (2 : ℤ) * x) = x := fun x => by
          rw [← mul_assoc, ← zpow_add]; simp
        have z2 : ∀ x, ρ ^ (-2 : ℤ) * (ρ ^ (3 : ℤ) * (ρ ^ (2 : ℤ) * x)) = ρ ^ (3 : ℤ) * x := fun x => by
          rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add]; norm_num
        simp only [mul_assoc, z, z2] at this
        exact this
      have e7 := rk 3
      have e8 : a = ρ ^ (-3 : ℤ) * (a * ρ ^ (5 : ℤ)) := by
        rw [← e7]; simp only [mul_assoc]; rw [← e6, rr]
      calc a * ρ ^ (5 : ℤ) * a = ρ ^ (3 : ℤ) * (ρ ^ (-3 : ℤ) * (a * ρ ^ (5 : ℤ))) * a := by
            rw [← mul_assoc (ρ ^ (3 : ℤ)), ← zpow_add]; simp
        _ = ρ ^ (3 : ℤ) := by rw [← e8, mul_assoc, a2, mul_one]
    have := hN _ _ e5
    omega

theorem far_eight (P : Par a b c χ) (R : Rel a b c)
    (hd : 8 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) (h8 : (b * c) ^ 8 = 1) :
    Far a b c (start a (six b c) 1) (start a (six b c) 4) := by
  intro x hx d hd' h
  have hr := comm_r P.I R.braid R.sb
  have hχ1 : χ (b * c) = 1 := by rw [map_mul, P.xb, P.xc]; decide
  have few := fun (k : ℕ) (h1 : 0 < k) h2 => few_nbrs P.I hr h1 h2
  have r2 : (b * c * b * c * b) * (b * c * b * c * b) = 1 := by
    simp only [mul_assoc, P.bb, P.cc, P.I.b2]
  have rρ : (b * c * b * c * b) * (b * c) * (b * c * b * c * b) = (b * c)⁻¹ := by
    simp only [mul_assoc, mul_inv_rev, P.ib, P.ic, P.bb, P.cc, P.I.b2, mul_one]
  have rk0 : ∀ k : ℤ, (b * c * b * c * b) * (b * c) ^ k * (b * c * b * c * b) = (b * c) ^ (-k) :=
    fun k => by
    have := conj_zpow (a := b * c * b * c * b) (b := b * c) (i := k)
    rw [inv_eq_of_mul_eq_one_left r2, rρ, inv_zpow, ← zpow_neg] at this
    exact this.symm
  have hP : ∀ k, start a (six b c) (k + 1) = start a (six b c) k * six b c k * a := fun _ => rfl
  have p0 : start a (six b c) 0 = 1 := rfl
  have p4 : (start a (six b c) 1)⁻¹ * start a (six b c) 4 = b * (a * c * a * c * a) := by
    simp [hP, p0, six, mul_assoc, P.ia, P.ic, P.cc, P.aa]
  have ia := P.ia
  have h1 : a * (b * c * a * (b * c)⁻¹) = b * c * a * (b * c)⁻¹ * a := by
    have := congrArg (fun x => b * c * x * (c * b)) R.sa
    rw [R.braid] at this
    simp only [mul_assoc, P.bb, P.cc] at this
    simp only [mul_inv_rev, P.ib, P.ic, mul_assoc]
    have t : ∀ x, c * (b * (a * (b * (c * (a * x))))) = a * (c * (b * (a * (b * (c * x))))) := fun x => by
      have := congrArg (· * x) R.sa
      rw [R.braid] at this
      simpa only [mul_assoc] using this
    have t2 := t (c * b)
    simp only [P.cc, P.I.b2, mul_one] at t2
    have t3 := congrArg (fun x => b * (c * x)) t2
    simp only [P.cc, P.bb] at t3
    exact t3
  have e2 : (b * c) ^ (2 : ℤ) = b * c * b * c := by rw [zpow_ofNat, pow_two, ← mul_assoc]
  have e2' : (b * c) ^ (-2 : ℤ) = c * b * c * b := by
    rw [zpow_neg, e2]; simp only [mul_inv_rev, P.ib, P.ic, mul_assoc]
  have e3 : (b * c) ^ (3 : ℤ) = b * c * b * c * b * c := by
    rw [zpow_ofNat]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e3' : (b * c) ^ (-3 : ℤ) = c * b * c * b * c * b := by
    rw [zpow_neg, e3]; simp only [mul_inv_rev, P.ib, P.ic, mul_assoc]
  have hr' : ∀ x, b * (c * (b * (c * (b * (a * x))))) = a * (b * (c * (b * (c * (b * x))))) := fun x => by
    simpa only [mul_assoc] using congrArg (· * x) hr
  have h2 : a * ((b * c) ^ (2 : ℤ) * a * (b * c) ^ (-2 : ℤ)) * a =
      (b * c) ^ (2 : ℤ) * (b * c * b * c * b) := by
    rw [e2, e2']
    have k : a * (b * (a * (b * a))) = b := by
      have := congrArg (fun x => x * (b * a)) R.braid
      simp only [mul_assoc, P.bb, P.aa, P.I.a2, mul_one] at this
      simpa only [mul_assoc] using this
    have e5 : b * c * b * c = b * c * b * c * b * b := by simp only [mul_assoc, P.I.b2, mul_one]
    have e6 : c * b * c * b = b * (b * c * b * c * b) := by simp only [mul_assoc, P.bb]
    generalize hw : b * c * b * c * b = w at hr r2 e5 e6 ⊢
    have w2 : ∀ x, w * (w * x) = x := fun x => by rw [← mul_assoc, r2, one_mul]
    have wa : ∀ x, w * (a * x) = a * (w * x) := fun x => by rw [← mul_assoc, hr, mul_assoc]
    rw [e5, e6]
    calc a * (w * b * a * (b * w)) * a = a * (w * (b * (a * (b * (w * a))))) := by simp only [mul_assoc]
      _ = w * (a * (b * (a * (b * (a * w))))) := by rw [hr, ← wa]
      _ = w * (a * (b * (a * (b * a)))) * w := by simp only [mul_assoc]
      _ = w * b * w := by rw [k]
  have hN : ∀ i j : ℤ, a * (b * c) ^ i * a = (b * c) ^ j → 8 ∣ i := by
    intro i j h
    by_contra h0
    have h3 : (b * c) ^ i = (b * c) ^ (i % 8).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      conv_lhs => rw [← Int.emod_add_mul_ediv i 8, zpow_add, zpow_mul]
      rw [show (b * c) ^ (8 : ℤ) = 1 by exact_mod_cast h8, one_zpow, mul_one]
    have := few (i % 8).toNat (by omega) (by
      rw [← h3, h]
      exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) j)
    omega
  have ra : ∀ z, (b * c * b * c * b) * (a * z) = a * ((b * c * b * c * b) * z) := fun z => by
    rw [← mul_assoc, hr, mul_assoc]
  have hc : c = (b * c) ^ (-3 : ℤ) * (b * c * b * c * b) := by
    rw [e3']; simp only [mul_assoc, P.bb, P.cc, P.I.b2, mul_one]
  have norm : ∀ d ∈ Subgroup.closure {b, c},
      ∃ k : ℤ, d = (b * c) ^ k ∨ d = (b * c) ^ k * (b * c * b * c * b) := by
    intro d hd
    obtain ⟨n, rfl | rfl⟩ := (mem_dihedral P.I.b2 P.I.c2).1 hd
    · exact ⟨n, Or.inl rfl⟩
    · refine ⟨n - 3, Or.inr ?_⟩
      rw [sub_eq_add_neg, zpow_add, mul_assoc, ← hc]
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  obtain ⟨q, t, hqt⟩ : ∃ q t : ℤ, a * c * a * c * a = (b * c) ^ q * a * (b * c) ^ t := by
    have h' : a * c * a * c * a = b * x * a * d := by
      rw [p4] at h
      have := congrArg (b * ·) h
      simpa only [mul_assoc, P.bb] using this
    have hz : ∀ k : ℤ, χ ((b * c) ^ k) = 1 := fun k => by rw [map_zpow, hχ1, one_zpow]
    obtain ⟨q, e | e⟩ := norm _ (Subgroup.mul_mem _ hbD hx) <;>
      obtain ⟨t, e' | e'⟩ := norm _ hd' <;> rw [e, e'] at h'
    · exact ⟨q, t, h'⟩
    · exfalso
      have := congrArg χ h'
      simp only [map_mul, hz, P.xa, P.xb, P.xc] at this
      revert this; decide
    · exfalso
      have := congrArg χ h'
      simp only [map_mul, hz, P.xa, P.xb, P.xc] at this
      revert this; decide
    · refine ⟨q, -t, ?_⟩
      rw [h', ← rk0 t]
      generalize b * c * b * c * b = w at ra ⊢
      simp only [mul_assoc, ra]
  refine eight_aux P.I.a2 r2 rρ hr h1 h2 (by exact_mod_cast h8) hN q t ?_
  have e : (b * c) ^ (3 : ℤ) = (b * c * b * c * b) * (b * c) ^ (-3 : ℤ) * (b * c * b * c * b) := by
    rw [rk0, neg_neg]
  rw [← hqt, e]
  generalize b * c * b * c * b = w at hc ra ⊢
  conv_rhs => rw [hc]
  simp only [mul_assoc, ← ra]

/-- Eight neighbours: at most five units of triples have exactly two points on the walk. -/
theorem blocked_eight [Fintype G] (P : Par a b c χ) (R : Rel a b c)
    (haD : a ∉ Subgroup.closure {b, c}) (X : SixPts a b c)
    (hd : 8 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) (h8 : (b * c) ^ 8 = 1)
    {Z : Finset (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ x, x ∈ Z ↔ ∃ k < 6, x = (start a (six b c) k : G)) :
    FaceSmall.blocked a b (Subgroup.closure {b, c}) Z ≤
      5 * FaceSmall.unit a (Subgroup.closure {b, c}) := by
  have h := blocked_of_far P R haD X hZ
    (E := {(1, 4), (0, 3), (2, 5), (0, 4), (1, 3), (1, 5), (2, 4)}) (by decide) fun kl h => by
      rcases Finset.mem_insert.1 h with rfl | h
      · exact far_eight P R hd h8
      · exact six_far P R haD X h
  rw [show ({(1, 4), (0, 3), (2, 5), (0, 4), (1, 3), (1, 5), (2, 4)} : Finset (ℕ × ℕ)).card = 7
    by decide] at h
  omega

end ShortRel
