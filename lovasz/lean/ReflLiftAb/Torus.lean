import ReflLiftAb.Four4

/-! `d = 6`: the quotient is the group of a triangulation of the torus with six triangles at each point. Forests, row by row. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open scoped Pointwise

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

structure Tor {Q : Type u} [Group Q] (A B C : Q) (E : Subgroup Q) : Prop where
  aa : A * A = 1
  bb : B * B = 1
  cc : C * C = 1
  br : A * B * A = B * A * B
  ac : A * C = C * A
  six : (C * B) ^ 6 = 1
  bE : B ∈ E
  cE : C ∈ E
  gen : Subgroup.closure {A, B, C} = ⊤
  lap : ∀ u ∈ E, A * u * A ∈ E → u = 1 ∨ u = C
  ne : ((C * B * A : Q) : Q ⧸ E) ≠ (B * A : Q)

namespace Tor
variable {Q : Type u} [Group Q] {A B C : Q} {E : Subgroup Q}

/-- the translation from `E` to `AE` -/
def t0 (A B C : Q) : Q := A * C * (C * B) ^ 3
/-- the next translation -/
def t1 (A B C : Q) : Q := (C * B) * t0 A B C * (C * B)⁻¹

variable (O : Tor A B C E)
include O

lemma iA : A⁻¹ = A := inv_eq_of_mul_eq_one_left O.aa
lemma iB : B⁻¹ = B := inv_eq_of_mul_eq_one_left O.bb
lemma iC : C⁻¹ = C := inv_eq_of_mul_eq_one_left O.cc
lemma sE : C * B ∈ E := E.mul_mem O.cE O.bE

lemma cub : (C * B * (A * C)) ^ 3 = 1 := by
  have h : C * B * (A * C) = C * (B * A) * C⁻¹ := by rw [O.iC]; simp only [mul_assoc]
  have h2 : (B * A) ^ 3 = 1 := by
    have : (B * A) ^ 3 = (B * A * B) * (A * B * A) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, O.br]; simp only [mul_assoc]
    rw [← mul_assoc B B, O.bb, one_mul, ← mul_assoc A A, O.aa, one_mul, O.bb]
  rw [h, _root_.conj_pow, h2, mul_one, mul_inv_cancel]

lemma hh : A * C * (A * C) = 1 := by
  rw [O.ac, mul_assoc, ← mul_assoc A C, O.ac, mul_assoc, O.aa, mul_one, O.cc]

lemma s3 : ((C * B) ^ 3)⁻¹ = (C * B) ^ 3 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_add]; exact O.six

/-- `t₀⁻¹` is the conjugate by `s³` -/
lemma t0i : (t0 A B C)⁻¹ = (C * B) ^ 3 * (A * C) := by
  rw [t0, mul_inv_rev, O.s3, inv_eq_of_mul_eq_one_left O.hh]

/-- `s t₁ s⁻¹ = t₀⁻¹ t₁` and the translations commute -/
lemma rel : t0 A B C * ((C * B) * t1 A B C * (C * B)⁻¹) = t1 A B C ∧ ((C * B) * t1 A B C * (C * B)⁻¹) * t0 A B C = t1 A B C := by
  have hc := O.cub
  have hh := O.hh
  have h6 := O.six
  unfold t1 t0
  set s := C * B with hs
  set h := A * C with hh'
  have ih : h⁻¹ = h := inv_eq_of_mul_eq_one_left hh
  have k1 : s * h * (s * h) * (s * h) = 1 := by rw [← hc]; simp only [pow_succ, pow_zero, one_mul]
  have k2 : h * s⁻¹ * (h * s⁻¹) * (h * s⁻¹) = 1 := by
    have := congrArg (·⁻¹) k1
    simpa only [mul_inv_rev, ih, inv_one, mul_assoc] using this
  have s5 : s ^ 5 = s⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h6)
  constructor
  · calc h * s ^ 3 * (s * (s * (h * s ^ 3) * s⁻¹) * s⁻¹) = h * s ^ 5 * h * s := by group
      _ = h * s⁻¹ * (h * s⁻¹) * (h * s⁻¹) * s * h⁻¹ * s ^ 2 := by rw [s5]; group
      _ = s * h * s ^ 2 := by rw [k2, ih, one_mul]
      _ = _ := by group
  · calc s * (s * (h * s ^ 3) * s⁻¹) * s⁻¹ * (h * s ^ 3) = s * (s * h * (s * h) * (s * h)) * h⁻¹ * s ^ 2 := by group
      _ = s * h * s ^ 2 := by rw [k1, ih, mul_one]
      _ = _ := by group

lemma comm : Commute (t0 A B C) (t1 A B C) := by
  obtain ⟨h1, h2⟩ := O.rel
  change t0 A B C * t1 A B C = t1 A B C * t0 A B C
  nth_rewrite 1 [← h2]
  rw [← mul_assoc, h1]

lemma st1 : (C * B) * t1 A B C * (C * B)⁻¹ = (t0 A B C)⁻¹ * t1 A B C := eq_inv_mul_of_mul_eq O.rel.1

lemma ct0 : C * t0 A B C * C⁻¹ = t0 A B C := by
  have h1 : C * (C * B) ^ 3 * C⁻¹ = (C * B) ^ 3 := by
    rw [← _root_.conj_pow, show C * (C * B) * C⁻¹ = (C * B)⁻¹ by rw [mul_inv_rev, O.iB, O.iC, ← mul_assoc, O.cc, one_mul], inv_pow, O.s3]
  calc C * t0 A B C * C⁻¹ = (C * (A * C) * C⁻¹) * (C * (C * B) ^ 3 * C⁻¹) := by unfold t0; group
    _ = _ := by rw [h1, show C * (A * C) * C⁻¹ = C * A by group, ← O.ac]; rfl

lemma ct1 : C * t1 A B C * C⁻¹ = t0 A B C * (t1 A B C)⁻¹ := by
  have h0 : C * (C * B) * C⁻¹ = (C * B)⁻¹ := by rw [mul_inv_rev, O.iB, O.iC, ← mul_assoc, O.cc, one_mul]
  have h1 : C * t1 A B C * C⁻¹ = (C * B)⁻¹ * t0 A B C * (C * B) := by
    have : C * t1 A B C * C⁻¹ = (C * (C * B) * C⁻¹) * (C * t0 A B C * C⁻¹) * (C * (C * B) * C⁻¹)⁻¹ := by unfold t1; group
    rw [this, h0, O.ct0, inv_inv]
  rw [h1]
  have h2 := congrArg (fun x => (C * B)⁻¹ * x * (C * B)) O.st1
  have h3 : t1 A B C = ((C * B)⁻¹ * t0 A B C * (C * B))⁻¹ * t0 A B C := by
    calc t1 A B C = (C * B)⁻¹ * ((C * B) * t1 A B C * (C * B)⁻¹) * (C * B) := by group
      _ = (C * B)⁻¹ * ((t0 A B C)⁻¹ * t1 A B C) * (C * B) := h2
      _ = _ := by unfold t1; group
  have h4 : (C * B)⁻¹ * t0 A B C * (C * B) = t0 A B C * (t1 A B C)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]; nth_rewrite 1 [h3]; group
  exact h4

/-- a translation -/
def tt (A B C : Q) (x y : ℤ) : Q := t0 A B C ^ x * t1 A B C ^ y

lemma tt_mul (x y x' y' : ℤ) : tt A B C x y * tt A B C x' y' = tt A B C (x + x') (y + y') := by
  unfold tt
  rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (t1 A B C ^ y), ← (O.comm.zpow_zpow x' y).eq]; simp only [mul_assoc]
omit O in
lemma tt0 : tt A B C 0 0 = 1 := by simp [tt]
lemma tt_inv (x y : ℤ) : (tt A B C x y)⁻¹ = tt A B C (-x) (-y) := by
  rw [inv_eq_iff_mul_eq_one, O.tt_mul]; simp [tt]

lemma s_conj (x y : ℤ) : (C * B) * tt A B C x y * (C * B)⁻¹ = tt A B C (-y) (x + y) := by
  have h1 : (C * B) * tt A B C x y * (C * B)⁻¹ = ((C * B) * t0 A B C * (C * B)⁻¹) ^ x * ((C * B) * t1 A B C * (C * B)⁻¹) ^ y := by
    rw [conj_zpow, conj_zpow]; unfold tt; group
  rw [h1, O.st1, (O.comm.inv_left).mul_zpow, inv_zpow, ← zpow_neg]
  change t1 A B C ^ x * _ = _
  unfold tt
  rw [← mul_assoc, ← (O.comm.zpow_zpow (-y) x).eq, mul_assoc, ← zpow_add]

lemma c_conj (x y : ℤ) : C * tt A B C x y * C⁻¹ = tt A B C (x + y) (-y) := by
  have h1 : C * tt A B C x y * C⁻¹ = (C * t0 A B C * C⁻¹) ^ x * (C * t1 A B C * C⁻¹) ^ y := by
    rw [conj_zpow, conj_zpow]; unfold tt; group
  rw [h1, O.ct0, O.ct1, (O.comm.inv_right).mul_zpow, inv_zpow, ← zpow_neg, ← mul_assoc, ← zpow_add]; rfl

/-- a point -/
abbrev pp (A B C : Q) (E : Subgroup Q) (x y : ℤ) : Q ⧸ E := ((tt A B C x y : Q) : Q ⧸ E)
omit O in
lemma smk (g h : Q) : g • ((h : Q) : Q ⧸ E) = ((g * h : Q) : Q ⧸ E) := rfl
omit O in
lemma ppc {x y x' y' : ℤ} (h : x = x') (h' : y = y') : pp A B C E x y = pp A B C E x' y' := by rw [h, h']

lemma act {g : Q} (hg : g ∈ E) {x y x' y' : ℤ} (h : g * tt A B C x y * g⁻¹ = tt A B C x' y') :
    g • pp A B C E x y = pp A B C E x' y' := by
  change ((g * tt A B C x y : Q) : Q ⧸ E) = _
  rw [QuotientGroup.eq, ← h, mul_inv_rev, show (tt A B C x y)⁻¹ * g⁻¹ * (g * tt A B C x y * g⁻¹) = g⁻¹ by group]
  exact E.inv_mem hg

lemma s_act (x y : ℤ) : (C * B) • pp A B C E x y = pp A B C E (-y) (x + y) := O.act O.sE (O.s_conj x y)
lemma c_act (x y : ℤ) : C • pp A B C E x y = pp A B C E (x + y) (-y) := O.act O.cE (O.c_conj x y)
lemma t_act (x y x' y' : ℤ) : tt A B C x y • pp A B C E x' y' = pp A B C E (x + x') (y + y') := by
  change ((tt A B C x y * tt A B C x' y' : Q) : Q ⧸ E) = _
  rw [O.tt_mul]

lemma A_eq : A = tt A B C 1 0 * (C * B) * (C * B) * (C * B) * C := by
  have h1 : t0 A B C * (C * B) ^ 3 = A * C := by
    unfold t0; rw [mul_assoc, ← pow_add, O.six, mul_one]
  have h2 : tt A B C 1 0 * (C * B) * (C * B) * (C * B) * C = t0 A B C * (C * B) ^ 3 * C := by
    simp only [tt, zpow_one, zpow_zero, mul_one, pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h2, h1, mul_assoc, O.cc, mul_one]

lemma A_act (x y : ℤ) : A • pp A B C E x y = pp A B C E (1 - x - y) y := by
  nth_rewrite 1 [O.A_eq]
  rw [mul_smul, mul_smul, mul_smul, mul_smul, O.c_act, O.s_act, O.s_act, O.s_act, O.t_act]
  exact ppc (by ring) (by ring)
lemma B_act (x y : ℤ) : B • pp A B C E x y = pp A B C E x (-(x + y)) := by
  have : B = C * (C * B) := by rw [← mul_assoc, O.cc, one_mul]
  nth_rewrite 1 [this]
  rw [mul_smul, O.s_act, O.c_act]
  exact ppc (by ring) (by ring)

/-- every point is a translate of `E` -/
lemma cover (p : Q ⧸ E) : ∃ x y : ℤ, p = pp A B C E x y := by
  refine all_points O.gen ?_ {p | ∃ x y : ℤ, p = pp A B C E x y} ⟨0, 0, by rw [pp, tt0]⟩ ?_ p
  · rintro t (rfl | rfl | rfl)
    exacts [O.aa, O.bb, O.cc]
  · rintro t ht p ⟨x, y, rfl⟩
    rcases ht with h | h | h
    · rw [h]; exact ⟨_, _, O.A_act x y⟩
    · rw [h]; exact ⟨_, _, O.B_act x y⟩
    · rw [h]; exact ⟨_, _, O.c_act x y⟩

/-- neighbours -/
lemma nb0 : ((A : Q) : Q ⧸ E) = pp A B C E 1 0 := by
  rw [QuotientGroup.eq]
  simp only [tt, zpow_one, zpow_zero, mul_one, t0]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  exact E.mul_mem O.cE (E.pow_mem O.sE 3)
lemma nb1 : ((C * B * A : Q) : Q ⧸ E) = pp A B C E 0 1 := by
  have := O.s_act 1 0
  rw [← O.nb0] at this
  exact this
lemma nb2 : ((C * B * (C * B) * A : Q) : Q ⧸ E) = pp A B C E (-1) 1 := by
  have := O.s_act 0 1
  rw [← O.nb1] at this
  have h2 : ((C * B) • ((C * B * A : Q) : Q ⧸ E)) = ((C * B * (C * B) * A : Q) : Q ⧸ E) := by
    rw [smk]; congr 1; simp only [mul_assoc]
  rw [← h2, this]; congr 1
lemma nb5 : ((B * A : Q) : Q ⧸ E) = pp A B C E 1 (-1) := by
  have := O.c_act 0 1
  rw [← O.nb1] at this
  have h2 : C • ((C * B * A : Q) : Q ⧸ E) = ((B * A : Q) : Q ⧸ E) := by
    rw [smk]; congr 1; simp only [← mul_assoc, O.cc, one_mul]
  rw [← h2, this]; congr 1

/-- the triangle `(x,y), (x,y+1), (x+1,y)` -/
lemma upT (x y : ℤ) : ((tt A B C x y * (C * B) : Q) : Q ⧸ E) = pp A B C E x y ∧
    ((tt A B C x y * (C * B) * A : Q) : Q ⧸ E) = pp A B C E x (y + 1) ∧
    ((tt A B C x y * (C * B) * B * A : Q) : Q ⧸ E) = pp A B C E (x + 1) y := by
  refine ⟨QuotientGroup.mk_mul_of_mem _ O.sE, ?_, ?_⟩
  · have := congrArg (fun p => tt A B C x y • p) O.nb1
    simp only [O.t_act, add_zero] at this
    rw [← this, smk]; congr 1; simp only [mul_assoc]
  · have h1 : ((C * B * B * A : Q) : Q ⧸ E) = pp A B C E 1 0 := by
      rw [← O.nb0, mul_assoc C B B, O.bb, mul_one, ← O.ac]; exact QuotientGroup.mk_mul_of_mem _ O.cE
    have := congrArg (fun p => tt A B C x y • p) h1
    simp only [O.t_act, add_zero] at this
    rw [← this, smk]; congr 1; simp only [mul_assoc]

/-- the triangle `(x,y), (x-1,y+1), (x,y+1)` -/
lemma dnT (x y : ℤ) : ((tt A B C x y * (C * B * (C * B)) : Q) : Q ⧸ E) = pp A B C E x y ∧
    ((tt A B C x y * (C * B * (C * B)) * A : Q) : Q ⧸ E) = pp A B C E (x - 1) (y + 1) ∧
    ((tt A B C x y * (C * B * (C * B)) * B * A : Q) : Q ⧸ E) = pp A B C E x (y + 1) := by
  refine ⟨QuotientGroup.mk_mul_of_mem _ (E.mul_mem O.sE O.sE), ?_, ?_⟩
  · have := congrArg (fun p => tt A B C x y • p) O.nb2
    simp only [O.t_act] at this
    rw [sub_eq_add_neg, ← this, smk]; congr 1; simp only [mul_assoc]
  · have h1 : ((C * B * (C * B) * B * A : Q) : Q ⧸ E) = pp A B C E 0 1 := by
      rw [← O.nb1, show C * B * (C * B) * B * A = C * B * C * (B * B) * A by simp only [mul_assoc], O.bb, mul_one,
        mul_assoc (C * B), ← O.ac, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ O.cE
    have := congrArg (fun p => tt A B C x y • p) h1
    simp only [O.t_act, add_zero] at this
    rw [← this, smk]; congr 1; simp only [mul_assoc]

/-- translations act freely -/
lemma free {x y : ℤ} (h : tt A B C x y ∈ E) : tt A B C x y = 1 := by
  have fx : ∀ x' y', pp A B C E (x + x') (y + y') = pp A B C E x' y' := fun x' y' => by
    rw [← O.t_act, eq_comm]
    have : tt A B C x y * tt A B C x' y' = tt A B C x' y' * tt A B C x y := by rw [O.tt_mul, O.tt_mul, add_comm, add_comm y]
    rw [smk, this]; exact (QuotientGroup.mk_mul_of_mem _ h).symm
  have h1 : A * tt A B C x y * A ∈ E := by
    have h2 := fx 1 0
    rw [← O.t_act, ← O.nb0, smk, eq_comm] at h2
    have h3 := QuotientGroup.eq.1 h2
    rwa [O.iA, ← mul_assoc] at h3
  rcases O.lap _ h h1 with h2 | h2
  · exact h2
  · exfalso
    have h3 := O.t_act x y 0 1
    rw [h2, O.c_act, fx] at h3
    refine O.ne ?_
    rw [O.nb1, O.nb5, ← h3]; congr 1

lemma inj {x y x' y' : ℤ} (h : pp A B C E x y = pp A B C E x' y') : tt A B C (-x + x') (-y + y') = 1 := by
  refine O.free ?_
  rw [← O.tt_mul, ← O.tt_inv]; exact QuotientGroup.eq.1 h

end Tor
end ReflLiftAb
