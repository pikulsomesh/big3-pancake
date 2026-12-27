import Pgl2.Main

/-! Propositions D and E of `lovasz/pgl2/PGL2.md`: points with many common neighbours, and groups with few
points. -/

namespace Pgl2

universe u v

open HardCase FaceAny LargeOdd PathTheorem
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

open scoped MatrixGroups

variable {F : Type v} [Field F] {G : Type u} [Group G]

section
variable {ρ : G →* (Mat F ≃ₐ[F] Mat F)} {a b c : G} {χ : G →* ℤˣ} {M : Mat F}

/-- A common eigenvector of `bc` and `a`, if the commutator of `J` and `aJa` is isotropic. -/
lemma Sys.common_line (S : Sys ρ a b c χ M) (h : cr (ax M) (ρ a (ax M)) * cr (ax M) (ρ a (ax M)) = 0)
    {A : Mat F} (hA : Im ρ a A) :
    ∃ x : Fin 2 → F, x ≠ 0 ∧ (∃ r : F, A.mulVec x = r • x) ∧ ∃ r : F, M.mulVec x = r • x := by
  have h2 := S.R.two
  set E := cr (ax M) (ρ a (ax M)) with hE
  have tE : E.trace = 0 := cr_trace _ _
  have aE : ρ a E = -E := by rw [hE, act_cr, S.aJ', cr_swap]
  obtain ⟨l, hl⟩ := eig_exists h2 tE S.indep h (Z := ax M) (by rw [br_comm]; exact br_cr S.tJ)
  obtain ⟨r, hr⟩ := eig_exists h2 tE S.indep h (Z := A) ((neg_iff S.R hA).1 aE)
  have hM : M * E = (l + M.trace / 2) • E := by
    have : M = ax M + (M.trace / 2) • 1 := by rw [ax, sub_add_cancel]
    nth_rewrite 1 [this]
    rw [add_mul, hl, smul_mul_assoc, one_mul, add_smul]
  obtain ⟨y, hy⟩ : ∃ y, E.mulVec y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact S.indep (Matrix.ext_of_mulVec_single fun i => by rw [hc, Matrix.zero_mulVec])
  exact ⟨E.mulVec y, hy, ⟨r, by rw [Matrix.mulVec_mulVec, hr, Matrix.smul_mulVec]⟩,
    ⟨_, by rw [Matrix.mulVec_mulVec, hM, Matrix.smul_mulVec]⟩⟩

/-- Two points with more than two common neighbours -/
lemma Sys.common [Fintype G] (S : Sys ρ a b c χ M) (h : cr (ax M) (ρ a (ax M)) * cr (ax M) (ρ a (ax M)) ≠ 0)
    {p q : G ⧸ Subgroup.closure ({b, c} : Set G)} (hpq : p ≠ q)
    (hc : 2 < {w | (pointGraph a (Subgroup.closure {b, c})).Adj p w ∧
      (pointGraph a (Subgroup.closure {b, c})).Adj q w}.ncard) :
    br (ax M) (ρ a (ax M)) = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
  set z := g⁻¹ * g' with hz
  -- a common neighbour as a path of two steps from `D` to `zD`
  have steps : ∀ w : G ⧸ Subgroup.closure ({b, c} : Set G), (pointGraph a (Subgroup.closure {b, c})).Adj (g : G) w ∧
      (pointGraph a (Subgroup.closure {b, c})).Adj (g' : G) w → ∃ x ∈ Subgroup.closure ({b, c} : Set G),
      ∃ y ∈ Subgroup.closure ({b, c} : Set G), w = (g * x * a : G) ∧
        ((x * a * y * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = z := by
    rintro w ⟨h1, h3⟩
    obtain ⟨k, k1, rfl⟩ := ((adj_iff S.I.a2).1 h1).2
    obtain ⟨n, n1, n2⟩ := ((adj_iff S.I.a2).1 h3).2
    refine ⟨g⁻¹ * k, QuotientGroup.eq.1 k1.symm, a * k⁻¹ * (n * a), ?_, by rw [mul_inv_cancel_left], ?_⟩
    · have := QuotientGroup.eq.1 n2.symm
      rwa [mul_inv_rev, S.ia] at this
    · have e : g⁻¹ * k * a * (a * k⁻¹ * (n * a)) * a = g⁻¹ * n := by simp only [mul_assoc, S.aa, S.I.a2, mul_one, mul_inv_cancel_left]
      rw [e, hz, QuotientGroup.eq]
      have := QuotientGroup.eq.1 n1
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  obtain ⟨w₀, h0, w₁, h1, w₂, h2, h01, h02, h12⟩ := (Set.two_lt_ncard (Set.toFinite _)).1 hc
  let w : Fin 3 → G ⧸ Subgroup.closure ({b, c} : Set G) := ![w₀, w₁, w₂]
  have hw : ∀ i, (pointGraph a (Subgroup.closure {b, c})).Adj (g : G) (w i) ∧
      (pointGraph a (Subgroup.closure {b, c})).Adj (g' : G) (w i) := fun i => by fin_cases i <;> assumption
  have hne : ∀ i j, i ≠ j → w i ≠ w j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp_all [w, eq_comm]
  choose x hx y hy e1 e2 using fun i => steps (w i) (hw i)
  by_cases hJ : cr (ax M) (vec ρ χ (ax M) z) = 0
  swap
  · exact (S.no_three h hJ hx hy e2 fun i j hij hxx => hne i j hij (by rw [e1, e1, hxx])).elim
  -- the vector of `zD` is a multiple of `J`
  by_contra hκ
  obtain ⟨l, hl⟩ := prop_of_comm S.R.two S.tJ (S.vec_trace _) S.J0 (comm_of_cr hJ)
  have k0 : br (ax M) (vec ρ χ (ax M) a) ≠ 0 := by
    rw [vec, br_comm, br_smul, br_comm]
    exact smul_ne_zero (S.s0 _) hκ
  have h2 := S.prod (g := x 0 * a) (hy 0)
  have h3 := S.prod (g := 1) (hx 0)
  rw [S.vec_one, one_mul, br_comm] at h3
  rw [S.vec_eq (e2 0), hl, br_comm, br_smul, br_comm, h3] at h2
  have l1 : l = 1 := by
    have : (l - 1) • br (ax M) (vec ρ χ (ax M) a) = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right k0)
  -- both ends are neighbours of `x₀ a D` with the same vector
  have hv : vec ρ χ (ax M) (x 0 * a * 1 * a) = vec ρ χ (ax M) (x 0 * a * y 0 * a) := by
    rw [S.vec_eq (e2 0), hl, l1, one_smul]
    rw [show x 0 * a * 1 * a = x 0 by simp only [mul_one, mul_assoc, S.I.a2]]
    exact S.vec_D (hx 0)
  have h5 := S.inj (g := x 0 * a) (Subgroup.one_mem _) (hy 0) hv
  have h6 := e2 0
  rw [← h5, show x 0 * a * 1 * a = x 0 by simp only [mul_one, mul_assoc, S.I.a2]] at h6
  refine hpq (QuotientGroup.eq.2 ?_)
  have h7 := QuotientGroup.eq.1 h6
  exact (Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ (hx 0))).1 h7
end

/-- **Proposition D** of `lovasz/pgl2/PGL2.md`. Let `G` be as in Theorem A, and let `A` and `U` be matrices of
`a` and `bc`. If two different points have more than two common neighbours, then `A` and `U` have a common
eigenvector, or `tr(J · AJA⁻¹) = 0`, where `J = U - tr(U)/2`. -/
theorem common_neighbours [Fintype G] (h2 : (2 : F) ≠ 0) (f : G →* PGL(2, F)) (hf : Function.Injective f)
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 3 ≤ orderOf (b * c)) (A U : GL (Fin 2) F) (hA : Matrix.ProjGenLinGroup.mk A = f a)
    (hU : Matrix.ProjGenLinGroup.mk U = f (b * c))
    {p q : G ⧸ Subgroup.closure ({b, c} : Set G)} (hpq : p ≠ q)
    (hn : 2 < {w | (pointGraph a (Subgroup.closure {b, c})).Adj p w ∧
      (pointGraph a (Subgroup.closure {b, c})).Adj q w}.ncard) :
    (∃ x : Fin 2 → F, x ≠ 0 ∧ (∃ r : F, (A : Mat F).mulVec x = r • x) ∧ ∃ r : F, (U : Mat F).mulVec x = r • x) ∨
      (ax (U : Mat F) * ((A : Mat F) * ax (U : Mat F) * ((A⁻¹ : GL (Fin 2) F) : Mat F))).trace = 0 := by
  have im : ∀ (B : GL (Fin 2) F) (g : G), Matrix.ProjGenLinGroup.mk B = f g →
      ∀ X, ((conjPGL F).comp f) g X = (B : Mat F) * X * ((B⁻¹ : GL (Fin 2) F) : Mat F) := fun B g h X => by
    rw [MonoidHom.comp_apply, ← h]; rfl
  have im' : ∀ (B : GL (Fin 2) F) (g : G), Matrix.ProjGenLinGroup.mk B = f g → Im ((conjPGL F).comp f) g B :=
    fun B g h => ⟨B.isUnit, fun X => by
      rw [im B g h, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩
  obtain ⟨χ, M, S₀⟩ := sys_of_pgl h2 f hf ha hb hc hab hac hbc hgen h3 hbip hfree hm
  have S : Sys ((conjPGL F).comp f) a b c χ (U : Mat F) := ⟨S₀.toPar, S₀.R, S₀.free, im' _ _ hU, S₀.uu⟩
  by_cases h : cr (ax (U : Mat F)) ((conjPGL F).comp f a (ax (U : Mat F))) *
      cr (ax (U : Mat F)) ((conjPGL F).comp f a (ax (U : Mat F))) = 0
  · exact Or.inl (S.common_line h (im' _ _ hA))
  · refine Or.inr ?_
    have h1 := congrArg Matrix.trace (S.common h hpq hn)
    rw [im A a hA, br, Matrix.trace_add, Matrix.trace_mul_comm (_ * _ * _), Matrix.trace_zero, ← two_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left h2

/-- **Proposition E** of `PGL2.md`, for any finite group. `|ac|` and `m = |bc|` are odd, `D ∩ aDa = 1`, `m` has
`ω` prime factors, neither (C) nor (R) of `LARGE_ODD.md` holds, `m ≥ 12ω + 24`, and there are at most
`m²/(6ω + 12)` points. Then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_few_points [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hl : Odd (orderOf (a * c))) (hmo : Odd (orderOf (b * c)))
    (hm : 12 * (orderOf (b * c)).primeFactors.card + 24 ≤ orderOf (b * c))
    (hC : ¬ CondC a b c) (hR : ¬ CondR a b c)
    (hv : (6 * (orderOf (b * c)).primeFactors.card + 12) * Nat.card (G ⧸ Subgroup.closure {b, c}) ≤
      orderOf (b * c) ^ 2) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  have hω : 0 < (orderOf (b * c)).primeFactors.card :=
    Finset.card_pos.2 (Nat.nonempty_primeFactors.2 (by omega))
  refine hamilton_cycle_of_odd_order a b c ha hb hc hab hac hbc hgen h3 hfree hl (by omega) hmo hC hR (Or.inl ?_)
  have haD : a ∉ Subgroup.closure ({b, c} : Set G) := fun h =>
    I.a1 (hfree a h (by rw [I.a2, one_mul]; exact h))
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have F : Pts a b c (Subgroup.closure {b, c}) := ⟨⟨I.a2, I.b2, braid_of_pow I h3, hbD⟩, I.c2, rfl, hgen, haD⟩
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  -- the ball of radius 1
  have hball : 2 * orderOf (b * c) + 1 ≤
      (ball a (Subgroup.closure {b, c}) ((1 : G) : G ⧸ Subgroup.closure {b, c}) 1).card := by
    let D' : Finset G := Finset.univ.filter (· ∈ Subgroup.closure ({b, c} : Set G))
    have hD : D'.card = 2 * orderOf (b * c) := by
      rw [← card_dihedral I, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      congr 1; simp [D']
    let N : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)) := D'.image fun x => ((x * a : G) : G ⧸ _)
    have hN : N.card = 2 * orderOf (b * c) := by
      rw [← hD]
      refine Finset.card_image_of_injOn fun x hx y hy h => ?_
      have hx : x ∈ Subgroup.closure ({b, c} : Set G) := by simpa [D'] using hx
      have hy : y ∈ Subgroup.closure ({b, c} : Set G) := by simpa [D'] using hy
      have h1 := QuotientGroup.eq.1 h
      rw [show (x * a)⁻¹ * (y * a) = a * (x⁻¹ * y) * a by rw [mul_inv_rev, ia]; group] at h1
      exact inv_mul_eq_one.1 (hfree _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hy) h1)
    have ne : ∀ x ∈ Subgroup.closure ({b, c} : Set G), ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ≠ (x * a : G) :=
      fun x hx h => by
        have := QuotientGroup.eq.1 h
        rw [inv_one, one_mul] at this
        exact haD ((Subgroup.mul_mem_cancel_left _ hx).1 this)
    have h1 : ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ∉ N := fun h => by
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h
      exact ne x (by simpa [D'] using hx) e.symm
    rw [← hN, ← Finset.card_insert_of_notMem h1]
    refine Finset.card_le_card (Finset.insert_subset ?_ fun p hp => ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
      have hx : x ∈ Subgroup.closure ({b, c} : Set G) := by simpa [D'] using hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_eq (SimpleGraph.dist_eq_one_iff_adj.2 ?_)⟩
      exact (adj_iff I.a2).2 ⟨ne x hx, x, QuotientGroup.eq.2 (by rw [mul_one]; exact Subgroup.inv_mem _ hx), rfl⟩
  set m := orderOf (b * c)
  set v := Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))
  set ω := m.primeFactors.card
  have key : ∀ p, (4 * ω + 8) *
      (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) p ≤ m := by
    intro p
    have h5 := dist_mul_ball F ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) p 1
    set R := (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) p
    have h6 : (R + 1) * (2 * m + 1) ≤ 3 * v := (Nat.mul_le_mul_left _ hball).trans h5
    have h7 : (4 * ω + 8) * (R + 1) * (2 * m + 1) ≤ m * (2 * m + 1) := by
      calc _ = (4 * ω + 8) * ((R + 1) * (2 * m + 1)) := by ring
        _ ≤ (4 * ω + 8) * (3 * v) := Nat.mul_le_mul_left _ h6
        _ = 2 * ((6 * ω + 12) * v) := by ring
        _ ≤ 2 * m ^ 2 := Nat.mul_le_mul_left _ hv
        _ ≤ m * (2 * m + 1) := by nlinarith
    have := Nat.le_of_mul_le_mul_right h7 (by positivity)
    nlinarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun p _ => key p).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]

end Pgl2

#print axioms Pgl2.common_neighbours
#print axioms Pgl2.hamilton_cycle_of_few_points
