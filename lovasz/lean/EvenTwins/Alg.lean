import EvenChain.Main

/-! Two commuting rotations `S = sᵗ` and `U = xsᵗx`: if `n`, `f` and `f + t` are solutions of
`(sᵉx)³ = 1` and `n + f` is odd, then `s^(t²) = 1`. -/

namespace EvenTwins

open ReflDense (Sol conj_pow)

section
variable {G : Type*} [Group G]

/-- If `h * g` maps `p` to `w` and `g` maps `p` to `q`, then `h` maps `q` to `w`. -/
lemma semi_cancel {g h p q w : G} (h1 : SemiconjBy (h * g) p w) (h2 : SemiconjBy g p q) :
    SemiconjBy h q w := by
  have e1 : q = g * p * g⁻¹ := by rw [h2.eq, mul_inv_cancel_right]
  have e2 : w = h * g * p * (h * g)⁻¹ := by rw [h1.eq, mul_inv_cancel_right]
  rw [SemiconjBy, e1, e2]; group

lemma semi_unique {g p q w : G} (h1 : SemiconjBy g p q) (h2 : SemiconjBy g p w) : q = w :=
  mul_right_cancel (h1.eq.symm.trans h2.eq)

/-- The case where `n` acts on `S, U` as a rotation-reflection of order two and `f + n` acts
trivially. -/
lemma fix_of_odd {s A B : G} {n j : ℤ} (hA : ∀ z : ℤ, SemiconjBy (s ^ z) A A)
    (hn : SemiconjBy (s ^ n) B (A⁻¹ * B⁻¹)) (hj : SemiconjBy (s ^ j) B B) (c : Commute A B)
    (o : Odd j) : B = A⁻¹ * B⁻¹ := by
  obtain ⟨k, rfl⟩ := o
  have h2 : SemiconjBy (s ^ (n + n)) B B := by
    have := (((hA n).inv_right).mul_right hn.inv_right).mul_left hn
    rw [← zpow_add] at this
    rwa [mul_inv_rev, inv_inv, inv_inv, ← c.eq, inv_mul_cancel_left] at this
  have h3 : SemiconjBy (s ^ ((n + n) * k)) B B := by
    rw [zpow_mul]; exact (Commute.zpow_left h2 k)
  have h4 : SemiconjBy (s ^ ((2 * k + 1) * n)) B B := by
    rw [zpow_mul]; exact (Commute.zpow_left hj n)
  rw [show (2 * k + 1) * n = n + (n + n) * k by ring, zpow_add] at h4
  exact semi_unique (semi_cancel h4 h3) hn

variable {s x : G}

/-- **An odd difference is impossible.** -/
theorem pow_sq_eq_one (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1)
    {n f t : ℤ} (hn : Sol s x n) (h0 : Sol s x f) (h1 : Sol s x (f + t))
    (c : Commute ((x * s * x) ^ t) (s ^ t)) (o : Odd (f + n)) : s ^ (t * t) = 1 := by
  have xx : ∀ y : G, x * (x * y * x) * x = y := fun y => by
    rw [show x * (x * y * x) * x = x * x * y * (x * x) by group, hx, one_mul, mul_one]
  have xs : ∀ y : G, SemiconjBy x y (x * y * x) := fun y => by
    rw [SemiconjBy, mul_assoc (x * y), hx, mul_one]
  obtain ⟨S, hS⟩ : ∃ S, S = s ^ t := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = x * S * x := ⟨_, rfl⟩
  have hv : (x * s * x) ^ t = U := by rw [← conj_pow hx, hU, hS]
  rw [hv, ← hS] at c
  have x1 : SemiconjBy x S U := by rw [hU]; exact xs _
  have x2 : SemiconjBy x U S := by have := xs U; rwa [hU, xx, ← hU] at this
  have sS : ∀ z : ℤ, SemiconjBy (s ^ z) S S := fun z => by
    rw [hS, SemiconjBy, ← zpow_add, ← zpow_add, add_comm]
  -- the action of `sᶠ`
  have f1 : SemiconjBy (s ^ (-f)) U (S⁻¹ * U⁻¹) := by
    have sh := h0.shift hx h1
    rw [hv, ← hS] at sh
    have k0 : SemiconjBy ((x * s * x) ^ f)⁻¹ S (S⁻¹ * U⁻¹) := by
      rw [SemiconjBy, ← sh, mul_inv_cancel_right]
    have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
    have k1 := ((x1.inv_right).mul_right x2.inv_right).mul_left (k0.mul_left x2)
    have k2 : x * (((x * s * x) ^ f)⁻¹ * x) = s ^ (-f) := by
      rw [← conj_pow hx, mul_inv_rev, mul_inv_rev, ix, zpow_neg]
      rw [show x * (x * ((s ^ f)⁻¹ * x) * x) = x * x * (s ^ f)⁻¹ * (x * x) by group, hx]; group
    rwa [k2, c.inv_inv.eq] at k1
  have f2 : SemiconjBy (s ^ f) U (S⁻¹ * U⁻¹) := by
    have h : SemiconjBy (s ^ (-f)) (S⁻¹ * U⁻¹) U := by
      have := ((sS (-f)).inv_right).mul_right f1.inv_right
      rwa [mul_inv_rev, inv_inv, inv_inv, ← mul_assoc, mul_assoc S⁻¹, c.eq, ← mul_assoc,
        inv_mul_cancel, one_mul] at this
    refine semi_cancel (g := s ^ (-f)) ?_ h
    rw [← zpow_add, add_neg_cancel, zpow_zero]
    exact (SemiconjBy.one_left _ : SemiconjBy (1 : G) (S⁻¹ * U⁻¹) (S⁻¹ * U⁻¹))
  -- the images of `U` under `sⁿ` and `s⁻ⁿ`
  obtain ⟨T, hT⟩ : ∃ T, T = s ^ n * U * (s ^ n)⁻¹ := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T', T' = x * T * x := ⟨_, rfl⟩
  have n1 : SemiconjBy (s ^ n) U T := by rw [hT, SemiconjBy, inv_mul_cancel_right]
  have x3 : SemiconjBy x T T' := by rw [hT']; exact xs _
  have x4 : SemiconjBy x T' T := by have := xs T'; rwa [hT', xx, ← hT'] at this
  have n2 : SemiconjBy (s ^ n) T' U := by
    have y1 : SemiconjBy (s ^ n * x) U S := (sS n).mul_left x2
    have y2 : SemiconjBy (s ^ n * x) S T := n1.mul_left x1
    have y3 : SemiconjBy (s ^ n * x) T U := by
      refine semi_cancel (g := s ^ n * x * (s ^ n * x)) ?_ (y2.mul_left y1)
      have : s ^ n * x * (s ^ n * x * (s ^ n * x)) = 1 := by rw [← pow_three]; exact hn.cube hx
      rw [this]; exact SemiconjBy.one_left _
    exact semi_cancel y3 x3
  -- everything commutes
  have cST : Commute S T := semi_unique ((sS n).mul_right n1) (by
    rw [c.symm.eq]; exact n1.mul_right (sS n))
  have cUT' : Commute U T' := semi_unique (x1.mul_right x3) (by
    rw [cST.eq]; exact x3.mul_right x1)
  have cST' : Commute S T' := by
    refine semi_unique (g := (s ^ n)⁻¹) (p := S * U) ?_ ?_
    · exact ((sS n).inv_symm_left).mul_right n2.inv_symm_left
    · rw [c.symm.eq]; exact n2.inv_symm_left.mul_right (sS n).inv_symm_left
  have cUT : Commute U T := semi_unique (x1.mul_right x4) (by
    rw [cST'.eq]; exact x4.mul_right x1)
  have cn : ∀ z w : ℤ, s ^ z * s ^ w = s ^ w * s ^ z := fun z w => by
    rw [← zpow_add, ← zpow_add, add_comm]
  -- `sᶠ` inverts `Z = SUT'` and `Z' = SUT`
  have f3 : SemiconjBy (s ^ f) T (S⁻¹ * T⁻¹) := by
    refine semi_cancel (g := s ^ n) ?_ n1
    rw [cn]; exact (((sS n).inv_right).mul_right n1.inv_right).mul_left f2
  have f4 : SemiconjBy (s ^ f) T' (S⁻¹ * T'⁻¹) := by
    refine semi_cancel (g := (s ^ n)⁻¹) ?_ n2.inv_symm_left
    rw [← zpow_neg, cn, zpow_neg]
    exact (((sS n).inv_symm_left.inv_right).mul_right n2.inv_symm_left.inv_right).mul_left f2
  have inv : ∀ V : G, Commute S V → Commute U V → SemiconjBy (s ^ f) V (S⁻¹ * V⁻¹) →
      SemiconjBy (s ^ f) (S * U * V) (S * U * V)⁻¹ := fun V h2 h3 h4 => by
    have h5 := ((sS f).mul_right f2).mul_right h4
    have : S * (S⁻¹ * U⁻¹) * (S⁻¹ * V⁻¹) = (S * U * V)⁻¹ := by
      rw [mul_inv_cancel_left, mul_inv_rev, mul_inv_rev, ← mul_assoc, ← mul_assoc,
        (h3.inv_inv).symm.eq, mul_assoc, mul_assoc, h2.inv_inv.eq]
    rwa [this] at h5
  have f5 := inv T cST cUT f3
  have f6 := inv T' cST' cUT' f4
  have x5 : SemiconjBy x (S * U * T) (S * U * T') := by
    have := (x1.mul_right x2).mul_right x3; rwa [c.eq] at this
  have x6 : SemiconjBy x (S * U * T') (S * U * T) := by
    have := (x1.mul_right x2).mul_right x4; rwa [c.eq] at this
  -- hence `Z' = Z⁻¹`
  have zz : (S * U * T)⁻¹ = S * U * T' := by
    have y1 : SemiconjBy (s ^ f * x) (S * U * T') (S * U * T)⁻¹ := f5.mul_left x6
    have y2 : SemiconjBy (s ^ f * x) (S * U * T)⁻¹ (S * U * T') := by
      have := (f6.mul_left x5).inv_right; rwa [inv_inv] at this
    have y3 : SemiconjBy (s ^ f * x * (s ^ f * x * (s ^ f * x))) (S * U * T') (S * U * T)⁻¹ :=
      y1.mul_left (y2.mul_left y1)
    have : s ^ f * x * (s ^ f * x * (s ^ f * x)) = 1 := by rw [← pow_three]; exact h0.cube hx
    rw [this] at y3
    exact semi_unique y3 (SemiconjBy.one_left _)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = S * U * T' := ⟨_, rfl⟩
  have cSU := c.symm
  have cZU : Commute Z U := by
    rw [hZ]; exact ((cSU.mul_left (Commute.refl U)).mul_left cUT'.symm)
  have cZS : Commute Z S := by
    rw [hZ]; exact (((Commute.refl S).mul_left c).mul_left cST'.symm)
  -- the action of `sʲ`, `j = f + n`
  have j1 : SemiconjBy (s ^ (f + n)) U (Z * U) := by
    rw [zpow_add]
    have := f3.mul_left n1
    have e : S⁻¹ * T⁻¹ = Z * U := by
      rw [hZ, ← zz, mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, cSU.inv_left.eq,
        inv_mul_cancel_left, cST.inv_inv.eq]
    rwa [e] at this
  have j2 : SemiconjBy (s ^ (f + n)) Z Z := by
    rw [zpow_add]
    have k1 : SemiconjBy (s ^ n) Z Z⁻¹ := by
      have := ((sS n).mul_right n1).mul_right n2
      rw [show Z⁻¹ = S * U * T by rw [hZ, ← zz, inv_inv]]
      rwa [← hZ, mul_assoc, ← cUT.eq, ← mul_assoc] at this
    have k2 : SemiconjBy (s ^ f) Z⁻¹ Z := by
      have := f6.inv_right; rwa [inv_inv, ← hZ] at this
    exact k2.mul_left k1
  -- so `Zᵗ = 1`
  have j3 : ∀ k : ℕ, SemiconjBy ((s ^ (f + n)) ^ k) U (Z ^ k * U) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (j2.pow_right k).mul_right j1 |>.mul_left ih
      rwa [← pow_succ', ← mul_assoc, ← pow_succ] at this
  have Zt : Z ^ t.natAbs = 1 := by
    have h2 : SemiconjBy ((s ^ (f + n)) ^ t.natAbs) U U := by
      have h3 : SemiconjBy ((s ^ (f + n)) ^ t) U U := by
        rw [← zpow_mul, mul_comm, zpow_mul, ← hS]; exact c.symm.zpow_left _
      rcases Int.natAbs_eq t with h | h
      · rw [h, zpow_natCast] at h3; exact h3
      · rw [h, zpow_neg, zpow_natCast] at h3; exact SemiconjBy.inv_symm_left_iff.1 h3
    have := semi_unique (j3 t.natAbs) h2
    exact mul_eq_right.1 this
  have Zt' : Z ^ t = 1 := by
    rcases Int.natAbs_eq t with h | h
    · rw [h, zpow_natCast, Zt]
    · rw [h, zpow_neg, zpow_natCast, Zt, inv_one]
  -- now the powers with exponent `t`
  have g1 : SemiconjBy (s ^ (f + n)) (U ^ t) (U ^ t) := by
    have := j1.zpow_right t
    rwa [cZU.mul_zpow, Zt', one_mul] at this
  have g2 : SemiconjBy (s ^ n) (U ^ t) ((S ^ t)⁻¹ * (U ^ t)⁻¹) := by
    have h2 : T ^ t = (S ^ t)⁻¹ * (U ^ t)⁻¹ := by
      have h3 : (S * U * T) ^ t = 1 := by
        rw [show S * U * T = Z⁻¹ by rw [hZ, ← zz, inv_inv], inv_zpow, Zt', inv_one]
      rw [(cST.mul_left cUT).mul_zpow, cSU.mul_zpow, (cSU.zpow_zpow t t).eq] at h3
      rw [← mul_inv_rev]; exact eq_inv_of_mul_eq_one_right h3
    rw [← h2]; exact n1.zpow_right t
  have g3 := fix_of_odd (fun z => (sS z).zpow_right t) g2 g1 (cSU.zpow_zpow t t) o
  -- so `x s^(2t²) x` is a power of `s`
  have g4 : U ^ t * U ^ t = (S ^ t)⁻¹ := by
    nth_rw 1 [g3]; rw [inv_mul_cancel_right]
  have St : S ^ t = s ^ (t * t) := by rw [hS, ← zpow_mul]
  have Ut : ∀ z : ℤ, x * s ^ z * x = (x * s * x) ^ z := conj_pow hx
  have g5 : x * s ^ (t * t + t * t) * x = s ^ (-(t * t)) := by
    rw [Ut, zpow_add, zpow_mul, hv, g4, St, zpow_neg]
  have g6 := hr _ _ g5
  rw [g6, mul_one, hx, zpow_neg] at g5
  exact inv_eq_one.1 g5.symm

end

end EvenTwins
