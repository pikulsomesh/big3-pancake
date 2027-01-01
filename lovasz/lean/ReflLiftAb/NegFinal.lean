import ReflLiftAb.Parity

/-! The theorem for `k ≡ -1`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

/-- `d` is even -/
lemma Set'.even_d {D : Subgroup G} (S : Set' a b c r D k d) (one : Xx b c d ≠ 1) : Even d := by
  by_contra hd
  have h1 := S.skZ
  have hX : Commute ((c * b) ^ k) (Xx b c d) := ((Commute.refl (c * b)).zpow_left k).pow_right d
  have h2 : (c * b) ^ k * (Xx b c d * (Zz a b c d)⁻¹) * (c * b) ^ (-k) = Zz a b c d := by
    have e : (c * b) ^ k * (Xx b c d * (Zz a b c d)⁻¹) * (c * b) ^ (-k) =
        ((c * b) ^ k * Xx b c d * (c * b) ^ (-k)) * ((c * b) ^ k * Zz a b c d * (c * b) ^ (-k))⁻¹ := by
      rw [zpow_neg]; group
    have h0 : (c * b) ^ k * Xx b c d * (c * b) ^ (-k) = Xx b c d := by rw [hX.eq, zpow_neg, mul_inv_cancel_right]
    rw [e, h1, h0, mul_inv_rev, inv_inv, ← mul_assoc, S.com.eq, mul_inv_cancel_right]
  have h3 : Commute ((c * b) ^ (2 * k)) (Zz a b c d) := by
    have : (c * b) ^ (2 * k) * Zz a b c d * ((c * b) ^ (2 * k))⁻¹ = Zz a b c d := by
      nth_rewrite 2 [← h2]
      rw [← h1, two_mul, zpow_add, zpow_neg]; group
    exact mul_inv_eq_iff_eq_mul.1 this
  have h4 : Commute ((c * b) ^ ((d : ℤ) * k)) (Zz a b c d) := by
    rw [zpow_mul, zpow_natCast]; exact S.com.zpow_left k
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 hd
  have h5 : Commute ((c * b) ^ k) (Zz a b c d) := by
    have e : (c * b) ^ k = (c * b) ^ ((d : ℤ) * k) * ((c * b) ^ (2 * k)) ^ (-(m : ℤ)) := by
      rw [← zpow_mul, ← zpow_add]; congr 1; rw [hm]; push_cast; ring
    rw [e]; exact h4.mul_left (h3.zpow_left _)
  have h6 : Zz a b c d = Xx b c d * (Zz a b c d)⁻¹ := by
    rw [← h1, h5.eq, zpow_neg, mul_inv_cancel_right]
  have h7 : Zz a b c d ^ (2 : ℤ) = Xx b c d ^ (1 : ℤ) := by
    rw [zpow_one, show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]; exact eq_mul_inv_iff_mul_eq.1 h6
  have h8 := (S.Z_free (i := 2) (by rw [h7]; exact S.XD 1)).2
  rw [h7, zpow_one] at h8
  exact one h8

/-- the number of points of `G/N` is even if `4 ∣ d` -/
lemma Set'.even_v [Finite G] (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b))
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (h4 : 4 ∣ d)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N) :
    Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) := by
  have hs : χ (c * b) = 1 := by rw [map_mul, xb, xc]; decide
  have hker : φ.ker ≤ χ.ker := by
    rw [hk]
    rintro _ ⟨i, j, rfl⟩
    rw [MonoidHom.mem_ker, map_mul, map_zpow, map_zpow]
    simp only [Xx, Zz, map_mul, map_pow, hs, one_pow, xa, mul_one]
    norm_num
  let χ' : Q →* ℤˣ := φ.liftOfSurjective hφ ⟨χ, hker⟩
  have hχ : ∀ g, χ' (φ g) = χ g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have P := S.pts hk hφ
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (orderOf_pos _)
  have od : orderOf (φ c * φ b) = d := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
    · rw [← map_mul, ← map_pow]; exact (S.kN hk).2 (by simpa using S.XN 1)
    · refine Int.natCast_dvd_natCast.1 (S.pow_N hd ?_)
      rw [← S.kN hk, zpow_natCast, map_pow, map_mul, pow_orderOf_eq_one]
  have d4 := Nat.le_of_dvd hd0 h4
  have ne1 : ∀ g : G, χ g = -1 → φ g ≠ 1 := fun g h h' => by
    have := hχ g; rw [h', map_one, h] at this; exact absurd this (by decide)
  have bE : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have cE : φ c ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.cD
  have I : TheoremD.Invs (φ a) (φ b) (φ c) := by
    refine ⟨P.a2, P.b2, P.c2, ne1 a xa, ne1 b xb, ne1 c xc, fun h => P.a_notMem (h ▸ bE), fun h => P.a_notMem (h ▸ cE), fun h => ?_⟩
    rw [h, P.c2, orderOf_one] at od; omega
  have hD : Nat.card ((Subgroup.closure {b, c}).map φ) = 2 * orderOf (φ c * φ b) := by
    rw [P.D_eq, PathTheorem.card_dihedral I, ← orderOf_inv (φ b * φ c), mul_inv_rev, inv_eq_of_mul_eq_one_left P.b2,
      inv_eq_of_mul_eq_one_left P.c2]
  have hko : Odd k := by
    rw [← Int.not_even_iff_odd]
    intro h
    have h1 := S.cop.isUnit_of_dvd' (even_iff_two_dvd.1 h) ((by norm_num : (2 : ℤ) ∣ 4).trans (by exact_mod_cast h4))
    exact absurd h1 (by decide)
  have er : φ a * ((φ c * φ b) ^ k * φ b) = φ (a * r) := by
    rw [S.eq]; simp only [map_mul, map_zpow]
  refine even_points (χ := χ') (by rw [hχ, xa]) (by rw [hχ, xb]) (by rw [hχ, xc]) P.b2 P.c2 ?_ hko ?_ ?_ hD (by rwa [od])
  · have h1 : (a * b) ^ 3 = 1 := by
      have : (a * b) ^ 3 = (a * b * a) * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [this, S.braid]; simp only [mul_assoc]
      rw [← mul_assoc b b, S.b2, one_mul, ← mul_assoc a a, S.a2, one_mul, S.b2]
    rw [← map_mul, ← map_pow, h1, map_one]
  · rw [er, ← map_mul]
    have rr : r * r = 1 := by
      rw [S.eq, mul_assoc, ← mul_assoc b, S.bs, ← zpow_add, add_neg_cancel, zpow_zero]
    have : a * r * (a * r) = 1 := by
      rw [← mul_assoc, S.ara hk, rr]
    rw [this, map_one]
  · rw [er]
    intro h
    rw [map_mul] at h
    refine P.a_notMem ?_
    rw [eq_inv_of_mul_eq_one_left h]
    exact Subgroup.inv_mem _ (Subgroup.mem_map_of_mem _ (S.rD hk))

/-- `k ≡ -1`, `d ≥ 8`, an even number of points in `G/N`. -/
theorem hamilton_of_neg_eight [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i - 1) (h8 : 8 ≤ d)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (hv : Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := four_ne S hd hi hφ hk (by omega)
  have c2 : ({qp φ _ 1, qp φ _ (b * a)} : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ)).card = 2 := Finset.card_pair d1
  have c4 : ({qp φ _ 1, qp φ _ (b * a), qp φ _ a, qp φ _ (c * a)} : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair d6]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d4, d5⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d1, d2, d3⟩
  have F := neg_eight S hd hi hφ hk h8
  refine hamilton_of_neg I h3 xa xb xc S hd hi (by omega) hφ hk ?_ ?_
  · obtain ⟨T, t1, t2⟩ := F {⟨b, S.bD⟩, ⟨1, Subgroup.one_mem _⟩, ⟨c, S.cD⟩} (by simp) Finset.card_le_three
      {qp φ _ 1, qp φ _ (b * a), qp φ _ a, qp φ _ (c * a)} (by
        simp only [Finset.image_insert, Finset.image_singleton, one_mul]) (by rw [c4]; exact hv.add (by decide))
    rw [c4] at t2
    exact ⟨T, by simpa using t1, t2⟩
  · obtain ⟨T, t1, t2⟩ := F {⟨b, S.bD⟩} (by simp) (by simp)
      {qp φ _ 1, qp φ _ (b * a)} (by simp only [Finset.image_singleton]) (by rw [c2]; exact hv.add (by decide))
    rw [c2] at t2
    exact ⟨T, by simpa using t1, t2⟩

/-- `k ≡ -1`, `d = 4`. -/
theorem hamilton_of_neg_four [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k 4) (hd : 4 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (4 : ℕ) * i - 1)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hX : φ ((c * b) ^ 4) = 1 := (S.kN hk).2 (by simpa using S.XN 1)
  have P := S.pts hk hφ
  have bE : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have cE : φ c ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.cD
  have sh : ∀ x : Q, φ b * (φ b * x) = x := fun x => by rw [← mul_assoc, P.b2, one_mul]
  have sc : ∀ x : Q, φ c * (φ c * x) = x := fun x => by rw [← mul_assoc, P.c2, one_mul]
  have ib : (φ b)⁻¹ = φ b := inv_eq_of_mul_eq_one_left P.b2
  have ic : (φ c)⁻¹ = φ c := inv_eq_of_mul_eq_one_left P.c2
  have four : φ c * φ b * φ c * φ b = φ b * φ c * φ b * φ c := by
    have h1 : (φ c * φ b * φ c * φ b) * (φ c * φ b * φ c * φ b) = 1 := by
      rw [← hX]; simp only [← map_mul]; congr 1; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [eq_comm, ← inv_eq_of_mul_eq_one_left h1]
    simp only [mul_inv_rev, ib, ic, mul_assoc]
  have hrc : φ r = φ b * φ c * φ b := by
    have : r = Xx b c 4 ^ i * (b * c * b) := by
      rw [S.eq, hi, sub_eq_add_neg, zpow_add, ← S.Xpow, zpow_neg, zpow_one, mul_inv_rev, S.ib, S.ic]; simp only [mul_assoc]
    have e := congrArg φ this
    rw [map_mul, (S.kN hk).2 (S.XN i), one_mul, map_mul, map_mul] at e; exact e
  have O : Octa (φ a) (φ b) (φ b * φ c * φ b) ((Subgroup.closure {b, c}).map φ) := by
    refine ⟨P.a2, P.b2, by simp only [mul_assoc, sh, sc, P.b2], P.braid, ?_, ?_, bE, Subgroup.mul_mem _ (Subgroup.mul_mem _ bE cE) bE, ?_⟩
    · rw [← hrc, ← map_mul, ← map_mul, S.ar]
    · simp only [mul_assoc, sh, P.b2, mul_one] at four ⊢; exact four.symm
    · rw [eq_top_iff, ← P.gen, Subgroup.closure_le]
      have mb : φ b ∈ Subgroup.closure {φ a, φ b, φ b * φ c * φ b} := Subgroup.subset_closure (by simp)
      rintro x (rfl | rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact mb
      · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ mb (Subgroup.subset_closure (show φ b * φ c * φ b ∈ ({φ a, φ b, φ b * φ c * φ b} : Set Q) by simp))) mb
        simp only [mul_assoc, sh, P.b2, mul_one] at this ⊢; exact this
  have z0 : φ a = φ ((c * b) ^ (0 : ℤ) * a) := by simp
  have z1 : φ b * φ c * φ b * φ b * φ a = φ ((c * b) ^ (-1 : ℤ) * a) := by
    rw [zpow_neg, zpow_one, mul_inv_rev, S.ib, S.ic]; simp only [map_mul, mul_assoc, sh]
  have z2 : φ b * φ c * φ b * φ b * (φ b * φ c * φ b) * φ b * φ a = φ ((c * b) ^ (-2 : ℤ) * a) := by
    rw [show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add, zpow_neg, zpow_one, mul_inv_rev, S.ib, S.ic]; simp only [map_mul, mul_assoc, sh]
  have z3 : φ b * φ a = φ ((c * b) ^ (0 : ℤ) * b * a) := by simp
  have n0 : ∀ e ∈ Subgroup.closure {b, c}, ((1 : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ (e * a) : Q) := fun e he => by
    have := S.p0 hk he; rwa [map_one] at this
  obtain ⟨hv, -, -, ⟨f2, f2'⟩, f1⟩ := O.points (by rw [z0]; exact n0 _ (S.sD 0)) (by rw [z1]; exact n0 _ (S.sD _)) (by rw [z2]; exact n0 _ (S.sD _))
    (by rw [z3]; exact n0 _ (Subgroup.mul_mem _ (S.sD 0) S.bD))
    (by rw [z1, z0]; intro h; have := S.p1 hk hd h; omega)
    (by rw [z2, z0]; intro h; have := S.p1 hk hd h; omega)
    (by rw [z3, z0]; intro h; have := S.p2 hk hd h; omega)
    (by rw [z2, z1]; intro h; have := S.p1 hk hd h; omega)
    (by rw [z3, z1]; intro h; have := S.p2 hk hd h; omega)
    (by rw [z3, z2]; intro h; have := S.p2 hk hd h; omega)
  have hq : ((φ b * φ c * φ b * φ b * (φ b * φ c * φ b) * φ b * φ a : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = qp φ _ (c * a) := by
    have h1 := O.sc (φ b * φ c * φ b * φ b * (φ b * φ c * φ b) * φ b * φ a)
    rw [← h1, ← O.e3]
    simp only [mul_assoc, sh, qp, map_mul]
  rw [hq] at f1
  rw [← map_one φ, ← map_mul φ b a] at f1 f2
  exact hamilton_of_neg I h3 xa xb xc S hd hi (by omega) hφ hk ⟨_, f1, by rw [hv, Finset.card_singleton]⟩
    ⟨_, f2, by rw [hv, Finset.card_pair f2']⟩
end
end ReflLiftAb
