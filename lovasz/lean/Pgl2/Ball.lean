import Pgl2.Loop

/-! Lemma 2 of `lovasz/pgl2/PGL2.md`: at least `m²` points have distance at most `2` from a point, `m = |bc|`. -/

namespace Pgl2

universe u v

open HardCase FaceAny LargeOdd PathTheorem
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {F : Type v} [Field F]

/-- Isotropic vectors in the same eigenspace are proportional. -/
lemma eig_unique (h2 : (2 : F) ≠ 0) {Z E₁ E₂ : Mat F} {l : F} (hl : l ≠ 0) (tZ : Z.trace = 0)
    (t1 : E₁.trace = 0) (t2 : E₂.trace = 0) (h0 : E₁ ≠ 0) (s1 : E₁ * E₁ = 0) (s2 : E₂ * E₂ = 0)
    (e1 : Z * E₁ = l • E₁) (e2 : Z * E₂ = l • E₂) : ∃ r : F, E₂ = r • E₁ := by
  have right : ∀ E : Mat F, E.trace = 0 → E * E = 0 → Z * E = l • E → E * Z = -(l • E) := by
    intro E t s e
    obtain ⟨r, hr⟩ := br_scalar tZ t
    have h : r • E = 0 := by
      have h1 : br Z E * E = 0 := by
        rw [br, add_mul, mul_assoc, s, mul_zero, mul_assoc, e, mul_smul_comm, s, smul_zero, zero_add]
      rwa [hr, smul_mul_assoc, one_mul] at h1
    rcases smul_eq_zero.1 h with rfl | rfl
    · rw [zero_smul, br, e] at hr; exact eq_neg_of_add_eq_zero_right hr
    · simp
  have zero : ∀ E E' : Mat F, E * Z = -(l • E) → Z * E' = l • E' → E * E' = 0 := by
    intro E E' h h'
    have h1 : E * (Z * E') = E * Z * E' := (mul_assoc _ _ _).symm
    rw [h, h', mul_smul_comm, neg_mul, smul_mul_assoc] at h1
    have h3 : (2 * l) • (E * E') = 0 := by
      rw [mul_smul, two_smul]; exact add_eq_zero_iff_eq_neg.2 h1
    exact (smul_eq_zero.1 h3).resolve_left (mul_ne_zero h2 hl)
  exact prop_of_comm h2 t1 t2 h0
    ((zero _ _ (right _ t1 s1 e1) e2).trans (zero _ _ (right _ t2 s2 e2) e1).symm)

/-- A trace-zero matrix is determined by its two eigenspaces, given by isotropic vectors. -/
lemma eig_eq (h2 : (2 : F) ≠ 0) {Z₁ Z₂ E E' : Mat F} {l : F} (hl : l ≠ 0)
    (t1 : E.trace = 0) (t2 : E'.trace = 0) (h0 : E ≠ 0) (h0' : E' ≠ 0)
    (a1 : Z₁ * E = l • E) (a2 : Z₂ * E = l • E) (b1 : Z₁ * E' = -(l • E')) (b2 : Z₂ * E' = -(l • E')) :
    Z₁ = Z₂ := by
  obtain ⟨r, hr⟩ := br_scalar t1 t2
  have h : r • (Z₁ - Z₂) = 0 := by
    have : (Z₁ - Z₂) * br E E' = 0 := by
      have d1 : (Z₁ - Z₂) * E = 0 := by rw [sub_mul, a1, a2, sub_self]
      have d2 : (Z₁ - Z₂) * E' = 0 := by rw [sub_mul, b1, b2, sub_self]
      rw [br, mul_add, ← mul_assoc, ← mul_assoc, d1, d2, zero_mul, zero_mul, add_zero]
    rwa [hr, mul_smul_comm, mul_one] at this
  rcases smul_eq_zero.1 h with rfl | h
  · exfalso
    rw [zero_smul, br] at hr
    have h3 : E' * E = -(E * E') := eq_neg_of_add_eq_zero_right hr
    have h4 : (2 * l) • (E * E') = 0 := by
      have e1 : Z₁ * (E * E') = l • (E * E') := by rw [← mul_assoc, a1, smul_mul_assoc]
      have e3 : Z₁ * (E' * E) = -(l • (E' * E)) := by rw [← mul_assoc, b1, neg_mul, smul_mul_assoc]
      rw [h3, mul_neg, e1, smul_neg, neg_neg] at e3
      rw [mul_smul, two_smul]; nth_rewrite 1 [← e3]; exact neg_add_cancel _
    have h5 := (smul_eq_zero.1 h4).resolve_left (mul_ne_zero h2 hl)
    obtain ⟨s, rfl⟩ := prop_of_comm h2 t1 t2 h0 (by rw [h3, h5, neg_zero])
    rw [mul_smul_comm, a1] at b1
    have h6 : (2 * (s * l)) • E = 0 := by
      rw [mul_smul, two_smul, mul_smul]; nth_rewrite 1 [b1]; rw [smul_comm]; exact neg_add_cancel _
    have h7 := (smul_eq_zero.1 h6).resolve_right h0
    have : s = 0 := by simpa [h2, hl] using h7
    exact h0' (by rw [this, zero_smul])
  · exact sub_eq_zero.1 h

/-- `J E = l E` for an isotropic vector `E` orthogonal to `J`. -/
lemma eig_exists (h2 : (2 : F) ≠ 0) {Z E : Mat F} (tE : E.trace = 0) (h0 : E ≠ 0) (s : E * E = 0)
    (o : br Z E = 0) : ∃ l : F, Z * E = l • E := by
  refine prop_of_comm h2 tE ?_ h0 ?_
  · have h1 := congrArg Matrix.trace o
    rw [br, Matrix.trace_add, Matrix.trace_mul_comm E Z, Matrix.trace_zero, ← two_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left h2
  · have : E * Z = -(Z * E) := eq_neg_of_add_eq_zero_right o
    rw [← mul_assoc, this, neg_mul, mul_assoc, s, mul_zero, neg_zero]

variable {G : Type u} [Group G] {ρ : G →* (Mat F ≃ₐ[F] Mat F)}
  {a b c : G} {χ : G →* ℤˣ} {M : Mat F}

lemma act_eig (g : G) {Z E : Mat F} {l : F} (h : Z * E = l • E) : ρ g Z * ρ g E = l • ρ g E := by
  rw [← map_mul, h, map_smul]

lemma eig_smul {Z E : Mat F} {l r : F} (hr : r ≠ 0) (h : Z * (r • E) = l • (r • E)) : Z * E = l • E := by
  rw [mul_smul_comm, smul_comm] at h
  exact smul_right_injective _ hr h

set_option quotPrecheck false in
local notation "𝔻" => Subgroup.closure ({b, c} : Set G)

namespace Sys
variable (S : Sys ρ a b c χ M) [Fintype G]
include S

local notation "J" => ax M
local notation "J'" => ρ a (ax M)

lemma aD : a ∉ 𝔻 := fun h => by
  have := S.free a h (by rw [S.I.a2, one_mul]; exact h)
  have h1 := S.xa
  rw [this, map_one] at h1; exact absurd h1 (by decide)

lemma adj {g x : G} (hx : x ∈ 𝔻) : (pointGraph a 𝔻).Adj (g : G) (g * x * a : G) := by
  refine (adj_iff S.I.a2).2 ⟨fun h => S.aD ?_, g * x, QuotientGroup.mk_mul_of_mem _ hx, rfl⟩
  have := QuotientGroup.eq.1 h
  rw [mul_assoc, inv_mul_cancel_left] at this
  exact (Subgroup.mul_mem_cancel_left _ hx).1 this

/-- a point two steps away -/
lemma two_steps {x y : G} (hx : x ∈ 𝔻) (hy : y ∈ 𝔻) :
    ((x * a * y * a : G) : G ⧸ 𝔻) ∈ ball a 𝔻 ((1 : G) : G ⧸ 𝔻) 2 := by
  have h1 := S.adj (g := 1) hx
  rw [one_mul] at h1
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    SimpleGraph.dist_le (.cons h1 (.cons (S.adj (g := x * a) hy) .nil))⟩

/-- different steps give different points -/
lemma step_inj {g x y : G} (hx : x ∈ 𝔻) (hy : y ∈ 𝔻) (h : ((g * x * a : G) : G ⧸ 𝔻) = (g * y * a : G)) :
    x = y := by
  have h1 := QuotientGroup.eq.1 h
  have e : (g * x * a)⁻¹ * (g * y * a) = a * (x⁻¹ * y) * a := by rw [mul_inv_rev, S.ia]; group
  rw [e] at h1
  exact inv_mul_eq_one.1 (S.free _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hy) h1)

/-! ### Case 1: no isotropic vector is orthogonal to `J` and `aJa` -/

lemma no_iso₁ (h : cr J J' * cr J J' ≠ 0) {W : Mat F} (tW : W.trace = 0) (hW : W ≠ 0) (s : W * W = 0)
    (h1 : br W J = 0) (h3 : br W J' = 0) : False := by
  obtain ⟨r, hr⟩ := prop_cr S.R.two tW S.indep h1 h3
  rw [hr, smul_mul_smul_comm] at s
  have hr0 : r ≠ 0 := by rintro rfl; exact hW (by rw [hr, zero_smul])
  exact h ((smul_eq_zero.1 s).resolve_left (mul_ne_zero hr0 hr0))

lemma vec_one : vec ρ χ J 1 = J := S.vec_D (Subgroup.one_mem _)

/-- A point `zD` with `π(z)` independent of `J` has at most two common neighbours with `D`. -/
lemma no_three (h : cr J J' * cr J J' ≠ 0) {z : G} (hz : cr J (vec ρ χ J z) ≠ 0) {x y : Fin 3 → G}
    (hx : ∀ i, x i ∈ 𝔻) (hy : ∀ i, y i ∈ 𝔻) (e : ∀ i, ((x i * a * y i * a : G) : G ⧸ 𝔻) = z)
    (hne : ∀ i j, i ≠ j → x i ≠ x j) : False := by
  have d : ∀ i j, i ≠ j → vec ρ χ J (x i * a) ≠ vec ρ χ J (x j * a) := fun i j hij h =>
    hne i j hij (S.inj₁ (hx i) (hx j) h)
  have n : ∀ i, br (vec ρ χ J (x i * a)) J = br J (vec ρ χ J a) := fun i => by
    have := S.prod (g := 1) (hx i)
    rwa [S.vec_one, one_mul, br_comm] at this
  have p : ∀ i, br (vec ρ χ J (x i * a)) (vec ρ χ J z) = br J (vec ρ χ J a) := fun i => by
    rw [← S.vec_eq (e i)]; exact S.prod (hy i)
  obtain ⟨w1, w2⟩ := three S.R.two hz (S.vec_trace _) (S.vec_trace _) (S.vec_trace _)
    (d 0 1 (by decide)) (d 0 2 (by decide)) (d 1 2 (by decide))
    ((n 1).trans (n 0).symm) ((n 2).trans (n 0).symm) ((p 1).trans (p 0).symm) ((p 2).trans (p 0).symm)
    ((S.norm _).trans (S.norm _).symm) ((S.norm _).trans (S.norm _).symm)
  have w3 := br_cr (Y := vec ρ χ J z) S.tJ
  set W := cr J (vec ρ χ J z)
  refine S.no_iso₁ h (W := ρ (x 0)⁻¹ W) ((act_trace S.R _ W).trans (cr_trace _ _)) (act_ne _ hz)
    (by rw [← map_mul, w1, map_zero]) ?_ ?_
  · have h1 := congrArg (ρ (x 0)⁻¹) w3
    rw [act_br, map_zero] at h1
    have h0 := Subgroup.inv_mem _ (hx 0)
    rcases S.ch (x 0)⁻¹ with e | e
    · rwa [S.rot h0 e] at h1
    · rw [S.refl h0 e, br_comm, br_neg, neg_eq_zero, br_comm] at h1; exact h1
  · have h1 := congrArg (ρ (x 0)⁻¹) w2
    rw [act_br, map_zero, vec, map_smul, act_mul, act_inv, br_smul, br_comm] at h1
    exact (smul_eq_zero.1 h1).resolve_left (S.s0 _)

/-- For given `x` at most two points `x a y a D` have a vector proportional to `J`. -/
lemma bad (h : cr J J' * cr J J' ≠ 0) {x y : G} (hx : x ∈ 𝔻) (hy : y ∈ 𝔻)
    (hz : cr J (vec ρ χ J (x * a * y * a)) = 0) :
    vec ρ χ J (x * a * y * a) = J ∨ vec ρ χ J (x * a * y * a) = -J := by
  obtain ⟨l, hl⟩ := prop_of_comm S.R.two S.tJ (S.vec_trace _) S.J0 (comm_of_cr hz)
  have h1 := S.norm (x * a * y * a)
  have h2 := S.prod (g := x * a) hy
  have h3 := S.prod (g := 1) hx
  rw [S.vec_one, one_mul, br_comm] at h3
  rw [hl, br_comm, br_smul, br_comm, h3] at h2
  rw [hl, br_smul, br_comm, br_smul, smul_smul] at h1
  by_cases l1 : l = 1
  · exact Or.inl (by rw [hl, l1, one_smul])
  by_cases l2 : l = -1
  · exact Or.inr (by rw [hl, l2, neg_smul, one_smul])
  exfalso
  have k0 : br J (vec ρ χ J a) = 0 := by
    have : (l - 1) • br J (vec ρ χ J a) = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 l1)
  have j0 : br J J = 0 := by
    have : (l * l - 1) • br J J = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    refine (smul_eq_zero.1 this).resolve_left fun h => ?_
    rcases mul_self_eq_one_iff.1 (sub_eq_zero.1 h) with h | h
    · exact l1 h
    · exact l2 h
  refine S.no_iso₁ h S.tJ S.J0 (sq_zero S.R.two j0) j0 ?_
  rw [vec, br_comm, br_smul, br_comm] at k0
  exact (smul_eq_zero.1 k0).resolve_left (S.s0 _)

open Finset in
lemma ball_case₁ (h : cr J J' * cr J J' ≠ 0) (hm : 2 ≤ orderOf (b * c)) :
    orderOf (b * c) ^ 2 ≤ (ball a 𝔻 ((1 : G) : G ⧸ 𝔻) 2).card := by
  set m := orderOf (b * c) with hmd
  let D' : Finset G := univ.filter (· ∈ 𝔻)
  have mD : ∀ {x}, x ∈ D' ↔ x ∈ 𝔻 := by simp [D']
  have hD : D'.card = 2 * m := by
    rw [← card_dihedral S.I, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    congr 1; simp [D']
  let f : G × G → G ⧸ 𝔻 := fun p => (p.1 * a * p.2 * a : G)
  let s : Finset (G × G) := (D' ×ˢ D').filter fun p => cr J (vec ρ χ J (p.1 * a * p.2 * a)) ≠ 0
  have hs : 2 * m * (2 * m - 2) ≤ s.card := by
    have h1 : s.card = ∑ x ∈ D', (D'.filter fun y => cr J (vec ρ χ J (x * a * y * a)) ≠ 0).card := by
      simp only [s, card_filter, sum_product]
    rw [h1, ← hD, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have h3 := card_filter_add_card_filter_not (s := D') fun y => cr J (vec ρ χ J (x * a * y * a)) ≠ 0
    have h4 : (D'.filter fun y => ¬ cr J (vec ρ χ J (x * a * y * a)) ≠ 0).card ≤ ({J, -J} : Finset (Mat F)).card := by
      refine card_le_card_of_injOn (fun y => vec ρ χ J (x * a * y * a)) (fun y hy => ?_) fun y hy z hz h => ?_
      · obtain ⟨h1, h3⟩ := mem_filter.1 hy
        simpa using S.bad h (mD.1 hx) (mD.1 h1) (not_not.1 h3)
      · exact S.inj (mD.1 (mem_filter.1 hy).1) (mD.1 (mem_filter.1 hz).1) h
    have h5 := card_le_two (a := J) (b := -J)
    omega
  have hf : s.card ≤ 2 * (s.image f).card := by
    refine card_le_mul_card_image s 2 fun q hq => ?_
    by_contra hlt
    obtain ⟨p₀, p₁, p₂, h0, h1, h2, h01, h02, h12⟩ := two_lt_card_iff.1 (not_le.1 hlt)
    let p : Fin 3 → G × G := ![p₀, p₁, p₂]
    have hp : ∀ i, p i ∈ s.filter fun x => f x = q := fun i => by fin_cases i <;> assumption
    have hne : ∀ i j, i ≠ j → p i ≠ p j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp_all [p, eq_comm]
    have q1 := fun i => mem_filter.1 (hp i)
    have q2 := fun i => mem_filter.1 (q1 i).1
    have q3 := fun i => mem_product.1 (q2 i).1
    refine S.no_three h (q2 0).2 (x := fun i => (p i).1) (y := fun i => (p i).2) (fun i => mD.1 (q3 i).1)
      (fun i => mD.1 (q3 i).2) (fun i => (q1 i).2.trans (q1 0).2.symm) fun i j hij h => hne i j hij ?_
    refine Prod.ext h (S.step_inj (g := (p i).1 * a) (mD.1 (q3 i).2) (mD.1 (q3 j).2) ?_)
    have := (q1 i).2.trans (q1 j).2.symm
    change (((p i).1 * a * (p i).2 * a : G) : G ⧸ 𝔻) = ((p j).1 * a * (p j).2 * a : G) at this
    rw [this, show (p i).1 = (p j).1 from h]
  have hb : (s.image f).card ≤ (ball a 𝔻 ((1 : G) : G ⧸ 𝔻) 2).card := by
    refine card_le_card fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have := mem_product.1 (mem_filter.1 hp).1
    exact S.two_steps (mD.1 this.1) (mD.1 this.2)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk] at hs ⊢
  have : 2 * (2 + k) - 2 = 2 * (k + 1) := by omega
  rw [this] at hs
  nlinarith

/-! ### Case 2: `a` and `bc` fix a common line -/

lemma case₂_inj (h : cr J J' * cr J J' = 0) {r y z : G} (hr : r ∈ 𝔻) (hy : y ∈ 𝔻) (hz : z ∈ 𝔻)
    (xr : χ r = 1) (xy : χ y = -1) (xz : χ z = -1)
    (e : ((r * a * y * a : G) : G ⧸ 𝔻) = (a * z * a : G)) : r = 1 := by
  have h2 := S.R.two
  set E := cr J J' with hE
  have tE : E.trace = 0 := cr_trace _ _
  have aE : ρ a E = -E := by rw [hE, act_cr, S.aJ', cr_swap]
  obtain ⟨l, hl⟩ := eig_exists h2 tE S.indep h (Z := J) (by rw [br_comm]; exact br_cr S.tJ)
  have hl' : J' * E = l • E := by
    have := act_eig (ρ := ρ) a hl
    rwa [aE, mul_neg, smul_neg, neg_inj] at this
  have l0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl hl'
    have o : ∀ X : Mat F, X.trace = 0 → br E X = 0 → X * E = 0 → ∃ r : F, X = r • E := fun X tX hX h0 =>
      prop_of_comm h2 tE tX S.indep (by rw [br, h0, add_zero] at hX; rw [hX, h0])
    have hJ' : br E J' = 0 := by
      rw [hE, cr_swap, br_neg, br_cr S.tJ', neg_zero]
    obtain ⟨r, hr⟩ := o _ S.tJ (br_cr S.tJ) hl
    obtain ⟨s, hs⟩ := o _ S.tJ' hJ' hl'
    refine S.indep ?_
    rw [hs, hr]; simp [cr, smul_smul, mul_comm]
  -- the isotropic vectors of the other eigenspace of `J`
  have minus : ∀ y ∈ 𝔻, χ y = -1 → J * ρ y E = (-l) • ρ y E := by
    intro y hy xy
    have := act_eig (ρ := ρ) y hl
    rw [S.refl hy xy, neg_mul] at this
    rw [neg_smul, ← this, neg_neg]
  have tr : ∀ g X, X.trace = 0 → (ρ g X).trace = 0 := fun g X h => (act_trace S.R g X).trans h
  have sq : ∀ g X, X * X = 0 → ρ g X * ρ g X = 0 := fun g X h => by rw [← map_mul, h, map_zero]
  obtain ⟨μ, hμ⟩ := eig_unique h2 (neg_ne_zero.2 l0) S.tJ (tr y E tE) (tr z E tE) (act_ne y S.indep)
    (sq y E h) (sq z E h) (minus y hy xy) (minus z hz xz)
  have hμ0 : μ ≠ 0 := by rintro rfl; exact act_ne z S.indep (by rw [hμ, zero_smul])
  set E' := ρ a (ρ y E) with hE'
  have E'0 : E' ≠ 0 := act_ne a (act_ne y S.indep)
  have tE' : E'.trace = 0 := tr a _ (tr y E tE)
  have sE' : E' * E' = 0 := sq a _ (sq y E h)
  have e1 : J' * E' = (-l) • E' := act_eig a (minus y hy xy)
  -- the vector of the point
  set Z := ρ a (ρ z J') with hZ
  have hZ' : Z = ρ r (ρ a (ρ y J')) := by
    have := S.vec_eq e
    simp only [vec, map_mul, xr, xy, xz, S.xa] at this
    simpa using this.symm
  have e2 : Z * E' = l • E' := by
    have := act_eig (ρ := ρ) a (act_eig (ρ := ρ) z hl')
    rw [hμ, map_smul] at this
    exact eig_smul hμ0 this
  have e3 : Z * ρ r E' = l • ρ r E' := by
    rw [hZ']; exact act_eig r (act_eig a (act_eig y hl'))
  obtain ⟨ν, hν⟩ := eig_unique h2 l0 (tr a _ (tr z _ S.tJ')) tE' (tr r _ tE') E'0 sE' (sq r _ sE') e2 e3
  have hν0 : ν ≠ 0 := by rintro rfl; exact act_ne r E'0 (by rw [hν, zero_smul])
  have rJ := S.rot hr xr
  obtain ⟨ν', hν'⟩ := eig_unique h2 l0 S.tJ tE (tr r _ tE) S.indep h (sq r _ h) hl
    (by have := act_eig (ρ := ρ) r hl; rwa [rJ] at this)
  have hν0' : ν' ≠ 0 := by rintro rfl; exact act_ne r S.indep (by rw [hν', zero_smul])
  refine eq_one S.R S.tJ S.tJ' S.indep rJ (eig_eq h2 l0 tE tE' S.indep E'0 ?_ hl' ?_ ?_)
  · have := act_eig (ρ := ρ) r hl'
    rw [hν'] at this; exact eig_smul hν0' this
  · have := act_eig (ρ := ρ) r e1
    rw [hν] at this; rw [← neg_smul]; exact eig_smul hν0 this
  · rw [← neg_smul]; exact e1

lemma ball_case₂ (h : cr J J' * cr J J' = 0) :
    orderOf (b * c) ^ 2 ≤ (ball a 𝔻 ((1 : G) : G ⧸ 𝔻) 2).card := by
  have rot : ∀ x : Subgroup.zpowers (b * c), (x : G) ∈ 𝔻 ∧ χ x = 1 := fun x => by
    have h : (x : G) ∈ 𝔻 ⊓ χ.ker := by rw [S.even_D]; exact x.2
    exact h
  let f : Subgroup.zpowers (b * c) × Subgroup.zpowers (b * c) → G ⧸ 𝔻 :=
    fun p => (p.1 * a * (p.2 * b) * a : G)
  have hy : ∀ x : Subgroup.zpowers (b * c), (x : G) * b ∈ 𝔻 := fun x => Subgroup.mul_mem _ (rot x).1 S.bD
  have xy : ∀ x : Subgroup.zpowers (b * c), χ ((x : G) * b) = -1 := fun x => by
    rw [map_mul, (rot x).2, S.xb, one_mul]
  have hf : Function.Injective f := by
    rintro ⟨r, y⟩ ⟨s, z⟩ e
    change (((r : G) * a * (y * b) * a : G) : G ⧸ 𝔻) = ((s : G) * a * (z * b) * a : G) at e
    have h1 : (s : G)⁻¹ * r = 1 := by
      refine S.case₂_inj h (Subgroup.mul_mem _ (Subgroup.inv_mem _ (rot s).1) (rot r).1) (hy y) (hy z) ?_ (xy y) (xy z) ?_
      · rw [map_mul, map_inv, (rot r).2, (rot s).2]; simp
      · rw [QuotientGroup.eq] at e ⊢
        convert e using 1
        group
    have h3 : r = s := Subtype.ext (inv_mul_eq_one.1 h1).symm
    subst h3
    have h4 := S.step_inj (g := (r : G) * a) (hy y) (hy z) e
    rw [Subtype.ext (mul_right_cancel h4)]
  have h1 : (Set.range f).ncard = orderOf (b * c) ^ 2 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_prod, Nat.card_zpowers, sq]
  rw [← h1, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨p, rfl⟩
  exact S.two_steps (rot p.1).1 (hy p.2)

/-- **Lemma 2** -/
theorem ball_two : orderOf (b * c) ^ 2 ≤ (ball a 𝔻 ((1 : G) : G ⧸ 𝔻) 2).card := by
  by_cases h : cr J J' * cr J J' = 0
  · exact S.ball_case₂ h
  · refine S.ball_case₁ h ?_
    have h1 := orderOf_pos (b * c)
    by_contra h3
    have : b * c = 1 := orderOf_eq_one_iff.1 (by omega)
    exact S.uu (by rw [this, one_mul])

end Sys
end Pgl2
