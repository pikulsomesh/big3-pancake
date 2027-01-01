import ReflLiftAb.Final

/-! `k ≡ 1` and `d = 4`: the quotient `G/N` is the group of the octahedron, with six points. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open scoped Pointwise

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- A finite set of points that is closed under the generators is everything. -/
lemma all_points {Q : Type u} [Group Q] {D : Subgroup Q} {T : Set Q} (hT : Subgroup.closure T = ⊤) (h2 : ∀ t ∈ T, t * t = 1)
    (U : Set (Q ⧸ D)) (h1 : ((1 : Q) : Q ⧸ D) ∈ U) (h : ∀ t ∈ T, ∀ p ∈ U, t • p ∈ U) (p : Q ⧸ D) : p ∈ U := by
  have key : Subgroup.closure T ≤ MulAction.stabilizer Q U := by
    rw [Subgroup.closure_le]
    intro t ht
    refine MulAction.mem_stabilizer_iff.2 (Set.ext fun p => ?_)
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact h t ht q hq
    · intro hp; exact ⟨t • p, h t ht p hp, by rw [smul_smul, h2 t ht, one_smul]⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have h3 : g ∈ MulAction.stabilizer Q U := key (by rw [hT]; trivial)
  have h4 : g • ((1 : Q) : Q ⧸ D) ∈ g • U := Set.smul_mem_smul_set h1
  rw [MulAction.mem_stabilizer_iff.1 h3] at h4
  simpa only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] using h4

section
variable {Q : Type u} [Group Q] {A B C : Q} {E : Subgroup Q}

structure Octa (A B C : Q) (E : Subgroup Q) : Prop where
  aa : A * A = 1
  bb : B * B = 1
  cc : C * C = 1
  br : A * B * A = B * A * B
  ac : A * C = C * A
  four : C * B * C * B = B * C * B * C
  bE : B ∈ E
  cE : C ∈ E
  gen : Subgroup.closure {A, B, C} = ⊤

namespace Octa
variable (O : Octa A B C E)
include O

lemma sb (g : Q) : ((g * B : Q) : Q ⧸ E) = g := QuotientGroup.mk_mul_of_mem g O.bE
lemma sc (g : Q) : ((g * C : Q) : Q ⧸ E) = g := QuotientGroup.mk_mul_of_mem g O.cE
lemma A1 (g : Q) : A * (A * g) = g := by rw [← mul_assoc, O.aa, one_mul]
lemma B1 (g : Q) : B * (B * g) = g := by rw [← mul_assoc, O.bb, one_mul]
lemma C1 (g : Q) : C * (C * g) = g := by rw [← mul_assoc, O.cc, one_mul]

lemma e1 : A * (C * B * A) = C * B * A * B := by
  rw [show A * (C * B * A) = (A * C) * B * A by group, O.ac, show C * A * B * A = C * (A * B * A) by group, O.br]; group
lemma e2 : A * (B * A) = B * A * B := by rw [← mul_assoc, O.br]
lemma e3 : B * (C * B * A) = C * B * C * B * A * C := by
  rw [O.four, show B * C * B * C * A * C = B * C * B * (C * A) * C by group, ← O.ac, show B * C * B * (A * C) * C = B * C * B * A * (C * C) by group, O.cc]; group
lemma e4 : B * (C * B * C * B * A) = C * B * A * C := by
  rw [O.four, show B * (B * C * B * C * A) = (B * B) * (C * B * (C * A)) by group, O.bb, ← O.ac]; group
lemma e5 : C * (C * B * C * B * A) = C * B * C * B * A * C := by
  rw [← O.e3]; simp only [mul_assoc, O.C1]
omit O in
lemma e6 : C * (B * A) = C * B * A := by group
lemma e7 : B * (A * (C * B * C * B * A)) = A * (C * B * C * B * A) * C * B * C := by
  have h1 : B * (A * (C * B * C * B * A)) = (B * A * B) * (C * B * (C * A)) := by rw [O.four]; group
  have h2 : (A * B * A) * (C * B * (A * C)) = A * B * (A * C) * B * A * C := by group
  have h3 : A * B * (C * A) * B * A * C = A * B * C * (A * B * A) * C := by group
  rw [h1, ← O.br, ← O.ac, h2, O.ac, h3, O.br]
  have h4 : B * (C * B * A) * C = C * B * C * B * A := by rw [O.e3, mul_assoc, O.cc, mul_one]
  rw [← h4]
  simp only [mul_assoc, O.C1]
lemma e8 : C * (A * (C * B * C * B * A)) = A * (C * B * C * B * A) * C := by
  rw [← mul_assoc C A, ← O.ac, mul_assoc A C, O.e5]; group

lemma third1 : C * B * C * B * B * A = C * B * A * C := by
  rw [show C * B * C * B * B * A = C * B * C * (B * B) * A by group, O.bb, mul_one, mul_assoc (C * B), ← O.ac]; group
lemma third2 : A * (B * C) * A = B * A * B * C := by
  rw [show A * (B * C) * A = A * B * (C * A) by group, ← O.ac, show A * B * (A * C) = A * B * A * C by group, O.br]
lemma third3 : A * (B * C) * B * A = A * (C * B * C * B * A) * C := by
  rw [show A * (B * C) * B * A = A * (B * (C * B * A)) by group, O.e3]; group

/-- The points and the forest. -/
lemma points (n1 : ((1 : Q) : Q ⧸ E) ≠ (A : Q)) (n2 : ((1 : Q) : Q ⧸ E) ≠ (C * B * A : Q))
    (n3 : ((1 : Q) : Q ⧸ E) ≠ (C * B * C * B * A : Q)) (n4 : ((1 : Q) : Q ⧸ E) ≠ (B * A : Q))
    (n5 : ((A : Q) : Q ⧸ E) ≠ (C * B * A : Q)) (n6 : ((A : Q) : Q ⧸ E) ≠ (C * B * C * B * A : Q)) (n7 : ((A : Q) : Q ⧸ E) ≠ (B * A : Q))
    (n8 : ((C * B * A : Q) : Q ⧸ E) ≠ (C * B * C * B * A : Q)) (n9 : ((C * B * A : Q) : Q ⧸ E) ≠ (B * A : Q))
    (n10 : ((C * B * C * B * A : Q) : Q ⧸ E) ≠ (B * A : Q)) :
    Nat.card (Q ⧸ E) = 6 ∧ JoinsAll A B ({((1 : Q) : Q ⧸ E), ((A : Q) : Q ⧸ E)} : Set (Q ⧸ E)) {C * B * C * B, A * (B * C)} ∧
      C * B * C * B ≠ A * (B * C) ∧
      (JoinsAll A B ({((1 : Q) : Q ⧸ E), ((B * A : Q) : Q ⧸ E)} : Set (Q ⧸ E)) {B * (C * B * C * B), B * (A * (B * C))} ∧
        B * (C * B * C * B) ≠ B * (A * (B * C))) ∧
      JoinsAll A B ({((1 : Q) : Q ⧸ E), ((B * A : Q) : Q ⧸ E), ((A : Q) : Q ⧸ E), ((C * B * C * B * A : Q) : Q ⧸ E)} : Set (Q ⧸ E))
        {A * (C * B * C * B)} := by
  have sm : ∀ g h : Q, g • ((h : Q) : Q ⧸ E) = ((g * h : Q) : Q ⧸ E) := fun _ _ => rfl
  have a1 : A • ((1 : Q) : Q ⧸ E) = (A : Q) := by rw [sm, mul_one]
  have a2 : A • ((A : Q) : Q ⧸ E) = (1 : Q) := by rw [sm, O.aa]
  have a3 : A • ((C * B * A : Q) : Q ⧸ E) = (C * B * A : Q) := by rw [sm, O.e1, O.sb]
  have a4 : A • ((B * A : Q) : Q ⧸ E) = (B * A : Q) := by rw [sm, O.e2, O.sb]
  have a5 : A • ((C * B * C * B * A : Q) : Q ⧸ E) = (A * (C * B * C * B * A) : Q) := sm _ _
  have a6 : A • ((A * (C * B * C * B * A) : Q) : Q ⧸ E) = (C * B * C * B * A : Q) := by rw [sm, O.A1]
  have b1 : B • ((1 : Q) : Q ⧸ E) = (1 : Q) := by rw [sm, mul_one]; simpa using O.sb 1
  have b2 : B • ((A : Q) : Q ⧸ E) = (B * A : Q) := sm _ _
  have b3 : B • ((B * A : Q) : Q ⧸ E) = (A : Q) := by rw [sm, O.B1]
  have b4 : B • ((C * B * A : Q) : Q ⧸ E) = (C * B * C * B * A : Q) := by rw [sm, O.e3, O.sc]
  have b5 : B • ((C * B * C * B * A : Q) : Q ⧸ E) = (C * B * A : Q) := by rw [sm, O.e4, O.sc]
  have b6 : B • ((A * (C * B * C * B * A) : Q) : Q ⧸ E) = (A * (C * B * C * B * A) : Q) := by rw [sm, O.e7, O.sc, O.sb, O.sc]
  have c1 : C • ((1 : Q) : Q ⧸ E) = (1 : Q) := by rw [sm, mul_one]; simpa using O.sc 1
  have c2 : C • ((A : Q) : Q ⧸ E) = (A : Q) := by rw [sm, ← O.ac, O.sc]
  have c3 : C • ((B * A : Q) : Q ⧸ E) = (C * B * A : Q) := by rw [sm, e6]
  have c4 : C • ((C * B * A : Q) : Q ⧸ E) = (B * A : Q) := by rw [← c3, smul_smul, O.cc, one_smul]
  have c5 : C • ((C * B * C * B * A : Q) : Q ⧸ E) = (C * B * C * B * A : Q) := by rw [sm, O.e5, O.sc]
  have c6 : C • ((A * (C * B * C * B * A) : Q) : Q ⧸ E) = (A * (C * B * C * B * A) : Q) := by rw [sm, O.e8, O.sc]
  have t1 : ((C * B * C * B : Q) : Q ⧸ E) = (1 : Q) := by
    rw [QuotientGroup.eq, mul_one]
    exact E.inv_mem (E.mul_mem (E.mul_mem (E.mul_mem O.cE O.bE) O.cE) O.bE)
  have t2 : ((C * B * C * B * B * A : Q) : Q ⧸ E) = (C * B * A : Q) := by rw [O.third1, O.sc]
  have t3 : ((A * (B * C) : Q) : Q ⧸ E) = (A : Q) := QuotientGroup.mk_mul_of_mem _ (E.mul_mem O.bE O.cE)
  have t4 : ((A * (B * C) * A : Q) : Q ⧸ E) = (B * A : Q) := by rw [O.third2, O.sc, O.sb]
  have t5 : ((A * (B * C) * B * A : Q) : Q ⧸ E) = (A * (C * B * C * B * A) : Q) := by rw [O.third3, O.sc]
  have tr : ∀ g h k : Q, ((g * h * k : Q) : Q ⧸ E) = g • ((h * k : Q) : Q ⧸ E) := fun g h k => by rw [sm, mul_assoc]
  have tr' : ∀ g h k l : Q, ((g * h * k * l : Q) : Q ⧸ E) = g • ((h * k * l : Q) : Q ⧸ E) := fun g h k l => by
    rw [sm]; simp only [mul_assoc]
  generalize hp0 : ((1 : Q) : Q ⧸ E) = p0 at *
  generalize hq0 : ((A : Q) : Q ⧸ E) = q0 at *
  generalize hq1 : ((C * B * A : Q) : Q ⧸ E) = q1 at *
  generalize hq2 : ((C * B * C * B * A : Q) : Q ⧸ E) = q2 at *
  generalize hq3 : ((B * A : Q) : Q ⧸ E) = q3 at *
  generalize hz : ((A * (C * B * C * B * A) : Q) : Q ⧸ E) = z at *
  have m1 : p0 ≠ z := fun h => by rw [← h, a1] at a6; exact n6 a6
  have m2 : q0 ≠ z := fun h => by rw [← h, a2] at a6; exact n3 a6
  have m3 : q1 ≠ z := fun h => by rw [← h, a3] at a6; exact n8 a6
  have m4 : q2 ≠ z := fun h => by rw [← h, b5] at b6; exact n8 b6
  have m5 : q3 ≠ z := fun h => by rw [← h, a4] at a6; exact n10 a6.symm
  have cov : ∀ p, p ∈ ({p0, q0, q1, q2, q3, z} : Set (Q ⧸ E)) := by
    refine all_points O.gen ?_ _ (by rw [hp0]; simp) ?_
    · rintro t (rfl | rfl | rfl)
      exacts [O.aa, O.bb, O.cc]
    · rintro t (rfl | rfl | rfl) p (rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [a1]; simp
      · rw [a2]; simp
      · rw [a3]; simp
      · rw [a5]; simp
      · rw [a4]; simp
      · rw [a6]; simp
      · rw [b1]; simp
      · rw [b2]; simp
      · rw [b4]; simp
      · rw [b5]; simp
      · rw [b3]; simp
      · rw [b6]; simp
      · rw [c1]; simp
      · rw [c2]; simp
      · rw [c4]; simp
      · rw [c5]; simp
      · rw [c3]; simp
      · rw [c6]; simp
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← Set.ncard_univ, ← Set.eq_univ_of_forall cov]
    have : ({p0, q0, q1, q2, q3, z} : Set (Q ⧸ E)) = (({p0, q0, q1, q2, q3, z} : Finset (Q ⧸ E)) : Set (Q ⧸ E)) := by simp
    rw [this, Set.ncard_coe_finset]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exacts [m5, ⟨n10, m4⟩, ⟨n8, n9, m3⟩, ⟨n5, n6, n7, m2⟩, ⟨n1, n2, n3, n4, m1⟩]
  · intro R h
    obtain ⟨h1, h2⟩ := h
    have k0 : R p0 q0 := h1 _ (by simp) _ (by simp)
    have k1 := h2 (C * B * C * B) (by simp)
    have k2 := h2 (A * (B * C)) (by simp)
    rw [t1, t2, hq2] at k1
    rw [t3, t4, t5] at k2
    have key : ∀ p, R p0 p := by
      intro p
      rcases cov p with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R.refl _, k0, k1.2, k1.1, R.trans k0 k2.1, R.trans k0 k2.2]
    exact fun x y => R.trans (R.symm (key x)) (key y)
  · intro h
    rw [h, t3] at t1; exact n1 t1.symm
  · intro R h
    obtain ⟨h1, h2⟩ := h
    have k0 : R p0 q3 := h1 _ (by simp) _ (by simp)
    have k1 := h2 (B * (C * B * C * B)) (by simp)
    have k2 := h2 (B * (A * (B * C))) (by simp)
    rw [tr B (C * B * C * B) A, tr' B (C * B * C * B) B A, ← sm B (C * B * C * B), t1, t2, hq2, b1, b5, b4] at k1
    rw [tr B (A * (B * C)) A, tr' B (A * (B * C)) B A, ← sm B (A * (B * C)), t3, t4, t5, b2, b3, b6] at k2
    have key : ∀ p, R p0 p := by
      intro p
      rcases cov p with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R.refl _, R.trans k0 k2.1, k1.1, k1.2, k0, R.trans k0 k2.2]
    exact fun x y => R.trans (R.symm (key x)) (key y)
  · intro h
    have h := mul_left_cancel h
    rw [h, t3] at t1; exact n1 t1.symm
  · intro R h
    obtain ⟨h1, h2⟩ := h
    have k0 : R p0 q3 := h1 _ (by simp) _ (by simp)
    have k3 : R p0 q0 := h1 _ (by simp) _ (by simp)
    have k4 : R p0 q2 := h1 _ (by simp) _ (by simp)
    have k1 := h2 (A * (C * B * C * B)) (by simp)
    rw [tr A (C * B * C * B) A, tr' A (C * B * C * B) B A, ← sm A (C * B * C * B), t1, t2, hq2, a1, a5, a3] at k1
    have key : ∀ p, R p0 p := by
      intro p
      rcases cov p with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R.refl _, k3, R.trans k3 k1.2, k4, k0, R.trans k3 k1.1]
    exact fun x y => R.trans (R.symm (key x)) (key y)
end Octa
end

lemma four_points {G : Type u} [Group G] {a b c r : G} {k : ℤ}
    (S : Set' a b c r (Subgroup.closure {b, c}) k 4) (hd : 4 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (4 : ℕ) * i + 1)
    {Q : Type u} [Group Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N) :
    Octa (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) ∧ Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) = 6 ∧
      JoinsAll (φ a) (φ b) ({qp φ _ 1, qp φ _ a} : Set (Q ⧸ (Subgroup.closure {b, c}).map φ))
        {φ c * φ b * φ c * φ b, φ a * (φ b * φ c)} ∧ φ c * φ b * φ c * φ b ≠ φ a * (φ b * φ c) := by
  have hX : φ ((c * b) ^ 4) = 1 := (S.kN hk).2 (by simpa using S.XN 1)
  have hrc : φ r = φ c := by
    have : r = Xx b c 4 ^ i * c := by
      rw [S.eq, hi, zpow_add, zpow_one, ← S.Xpow]; simp only [mul_assoc, S.b2, mul_one]
    have e := congrArg φ this
    rw [map_mul, (S.kN hk).2 (S.XN i), one_mul] at e; exact e
  have bE : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have cE : φ c ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.cD
  have O : Octa (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) := by
    have cc : φ c * φ c = 1 := by rw [← map_mul, S.c2, map_one]
    have bb : φ b * φ b = 1 := by rw [← map_mul, S.b2, map_one]
    refine ⟨by rw [← map_mul, S.a2, map_one], bb, cc, by simp only [← map_mul]; rw [S.braid], ?_, ?_, bE, cE, ?_⟩
    · rw [← hrc, ← map_mul, ← map_mul, S.ar]
    · have h1 : (φ c * φ b * φ c * φ b) * (φ c * φ b * φ c * φ b) = 1 := by
        rw [← hX]; simp only [← map_mul]; congr 1; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [eq_comm, ← inv_eq_of_mul_eq_one_left h1]
      simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left bb, inv_eq_of_mul_eq_one_left cc, mul_assoc]
    · have h1 := congrArg (Subgroup.map φ) S.gen
      rwa [MonoidHom.map_closure, Subgroup.map_top_of_surjective φ hφ, Set.image_insert_eq, Set.image_pair] at h1
  have z0 : φ a = φ ((c * b) ^ (0 : ℤ) * a) := by simp
  have z1 : φ c * φ b * φ a = φ ((c * b) ^ (1 : ℤ) * a) := by simp
  have z2 : φ c * φ b * φ c * φ b * φ a = φ ((c * b) ^ (2 : ℤ) * a) := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]; simp only [map_mul, mul_assoc]
  have z3 : φ b * φ a = φ ((c * b) ^ (0 : ℤ) * b * a) := by simp
  have n0 : ∀ e ∈ Subgroup.closure {b, c}, ((1 : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ (e * a) : Q) := fun e he => by
    have := S.p0 hk he; rwa [map_one] at this
  have hP := O.points (by rw [z0]; exact n0 _ (S.sD 0)) (by rw [z1]; exact n0 _ (S.sD 1)) (by rw [z2]; exact n0 _ (S.sD 2))
    (by rw [z3]; exact n0 _ (Subgroup.mul_mem _ (S.sD 0) S.bD))
    (by rw [z1, z0]; intro h; have := S.p1 hk hd h; omega)
    (by rw [z2, z0]; intro h; have := S.p1 hk hd h; omega)
    (by rw [z3, z0]; intro h; have := S.p2 hk hd h; omega)
    (by rw [z2, z1]; intro h; have := S.p1 hk hd h; omega)
    (by rw [z3, z1]; intro h; have := S.p2 hk hd h; omega)
    (by rw [z3, z2]; intro h; have := S.p2 hk hd h; omega)
  refine ⟨O, hP.1, ?_, hP.2.2.1⟩
  have := hP.2.1
  rwa [← map_one φ] at this

/-- `k ≡ 1` and `d = 4`, for every order of `X`. -/
theorem hamilton_of_four {G : Type u} [Group G] {a b c r : G} {k : ℤ} [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k 4) (hd : 4 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (4 : ℕ) * i + 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hN := S.normal
  have hφ : Function.Surjective (QuotientGroup.mk' S.N) := QuotientGroup.mk'_surjective _
  have hk : (QuotientGroup.mk' S.N).ker = S.N := QuotientGroup.ker_mk' _
  refine hamilton_of_set ha hb hc hab hac hbc hgen h3 S hd hi hφ hk (fun Z hZ hv => ?_) le_rfl
  generalize QuotientGroup.mk' S.N = φ at *
  obtain ⟨-, h6, hJ, hne⟩ := four_points S hd hi hφ hk
  have n01 : qp φ (Subgroup.closure {b, c}) 1 ≠ qp φ _ a := by
    have := S.p0 hk (Subgroup.one_mem _); rwa [one_mul] at this
  have three : ∀ x ∈ Subgroup.closure {b, c}, qp φ (Subgroup.closure {b, c}) (x * a) ≠ qp φ _ a →
      Z ≠ {qp φ _ (x * a), qp φ _ 1, qp φ _ a} := by
    rintro x hx h rfl
    rw [h6, Finset.card_eq_three.2 ⟨_, _, _, (S.p0 hk hx).symm, h, n01, rfl⟩] at hv
    revert hv; decide
  have s0 : a = (c * b) ^ (0 : ℤ) * a := by simp
  rcases hZ with rfl | h | h | h
  · refine ⟨_, by simpa using hJ, ?_⟩
    rw [Finset.card_pair hne, Finset.card_pair n01, h6]
  · refine absurd h (three b S.bD fun h => ?_)
    have h : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (0 : ℤ) * a) = qp φ _ ((c * b) ^ (0 : ℤ) * b * a) := by
      rw [zpow_zero, one_mul, one_mul, h]
    have := S.p2 hk hd h; omega
  · refine absurd h (three _ (S.sD 2) fun h => ?_)
    have h : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (0 : ℤ) * a) = qp φ _ ((c * b) ^ (2 : ℤ) * a) := by
      rw [zpow_zero, one_mul, h]
    have := S.p1 hk hd h; omega
  · refine absurd h (three _ (Subgroup.mul_mem _ (S.sD 2) S.bD) fun h => ?_)
    have h : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (0 : ℤ) * a) = qp φ _ ((c * b) ^ (2 : ℤ) * b * a) := by
      rw [zpow_zero, one_mul, h]
    have := S.p2 hk hd h; omega

end ReflLiftAb
