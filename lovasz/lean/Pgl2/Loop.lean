import Pgl2.Points

/-! Theorem A of `lovasz/pgl2/PGL2.md`: the points of the loop `(abac)ᵏ` are different, and every point has at
most four neighbours on the loop. -/

namespace Pgl2

universe u v

open HardCase FaceAny LargeOdd

variable {F : Type v} [Field F] {G : Type u} [Group G] {ρ : G →* (Mat F ≃ₐ[F] Mat F)}
  {a b c : G} {χ : G →* ℤˣ} {M : Mat F}

set_option quotPrecheck false in
local notation "𝔻" => Subgroup.closure ({b, c} : Set G)

namespace Sys
variable (S : Sys ρ a b c χ M)

local notation "J" => ax M
local notation "J'" => ρ a (ax M)

section
include S

/-- An element whose square fixes a vector, and is not `1`, fixes the vector. -/
lemma fix_of_sq {w : G} {X : Mat F} (hw : w * w ≠ 1) (h : ρ (w * w) X = X) : ρ w X = X := by
  obtain ⟨H, hH⟩ := S.R.inner w
  have h1 := (im_mul hH hH).2 X
  rw [h, cayley] at h1
  have h2 : H.trace • (X * H) = H.trace • (H * X) := by
    simpa [mul_sub, sub_mul] using h1
  have h3 := smul_right_injective _ (trace_ne S.R hw hH) h2
  exact hH.1.mul_right_cancel ((hH.2 X).trans h3.symm)

lemma c1 : c ≠ 1 := fun h => by have := S.xc; rw [h, map_one] at this; exact absurd this (by decide)

lemma tt : turn a b c * turn a b c ≠ 1 := by
  intro h
  have h1 : a * (b * c * b) * a = b * c * b := by
    have e : turn a b c = b * a * b * c := by rw [turn, S.braid]
    have h2 : b * a * b * c = c * (b * a * b) := by
      rw [e] at h
      have := eq_inv_of_mul_eq_one_left h
      rw [this]; simp only [mul_inv_rev, S.ia, S.ib, S.ic, mul_assoc]
    calc a * (b * c * b) * a = a * b * c * (b * a * b) * b := by simp only [mul_assoc, S.I.b2, mul_one, S.bb]
      _ = a * b * (c * (b * a * b)) * b := by simp only [mul_assoc]
      _ = a * b * (a * b * a * c) * b := by rw [← h2, ← S.braid]
      _ = (a * b * a) * b * a * c * b := by simp only [mul_assoc]
      _ = b * c * b := by rw [S.braid]; simp only [mul_assoc, S.bb, S.aa]
  have hD : b * c * b ∈ 𝔻 := Subgroup.mul_mem _ (Subgroup.mul_mem _ S.bD S.cD) S.bD
  have h3 := S.free _ hD (by rw [h1]; exact hD)
  refine S.c1 ?_
  have : c = b * (b * c * b) * b := by simp only [mul_assoc, S.bb, S.I.b2, mul_one]
  rw [this, h3, mul_one, S.I.b2]

lemma ca : (c * a) * (c * a) ≠ 1 := by
  intro h
  refine S.c1 (S.free c S.cD ?_)
  have : a * c * a = c := by
    have := eq_inv_of_mul_eq_one_right h
    rw [mul_inv_rev, S.ia, S.ic] at this
    rw [← this, mul_assoc, S.I.a2, mul_one]
  rw [this]; exact S.cD

lemma aJ_ne : ρ a J ≠ J ∧ ρ a J ≠ -J := by
  constructor <;> intro h <;> refine S.indep ?_ <;> rw [h] <;> simp [cr]

variable {T : Mat F} (hT : Im ρ (turn a b c) T)
include hT

lemma tN : (ax T).trace = 0 := ax_trace S.R T
lemma N0 : ax T ≠ 0 := ax_ne S.R S.tt hT

lemma t_N {r : G} (hr : r ∈ Subgroup.zpowers (turn a b c)) : ρ r (ax T) = ax T := by
  rw [fix_iff S.R S.tt hT]
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr
  exact mul_inv_eq_of_eq_mul ((Commute.refl (turn a b c)).zpow_left n)

lemma c_N : ρ c (ax T) = -ax T := by
  rw [rev_iff S.R S.tt hT, S.ic]; exact S.c_inv (Subgroup.mem_zpowers _)

lemma s_N : ρ (a * b * a) (ax T) = -ax T := by
  rw [rev_iff S.R S.tt hT, inv_eq_of_mul_eq_one_left S.s2]; exact S.s_inv (Subgroup.mem_zpowers _)

lemma b_aN : ρ b (ρ a (ax T)) = -ρ a (ax T) := by
  have : b * a = a * (a * b * a) := by simp only [mul_assoc, S.aa]
  rw [← act_mul, this, act_mul, S.s_N hT, map_neg]

/-- step (1), first half -/
lemma JN : cr J (ax T) ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := prop_of_comm S.R.two S.tJ (S.tN hT) S.J0 (comm_of_cr h)
  have hr0 : r ≠ 0 := by rintro rfl; exact S.N0 hT (by rw [hr, zero_smul])
  have h1 : ρ (a * b * a) J = -J := by
    have := S.s_N hT
    rw [hr, map_smul, ← smul_neg] at this
    exact smul_right_injective _ hr0 this
  have h2 := S.refl S.bD S.xb
  have h3 : ρ (a * b * a * b) J = J := by rw [act_mul, h2, map_neg, h1, neg_neg]
  have h4 : (a * b * a * b) * (a * b * a * b) = a * b := by
    calc _ = a * b * (a * b * a) * b * a * b := by simp only [mul_assoc]
      _ = _ := by rw [S.braid]; simp only [mul_assoc, S.bb, S.aa]
  have h5 : ρ (a * b) J = J := by rw [← h4, act_mul, h3, h3]
  rw [act_mul, h2, map_neg] at h5
  exact S.aJ_ne.2 (neg_eq_iff_eq_neg.1 h5)

/-- step (1), second half -/
lemma JaN : cr J (ρ a (ax T)) ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := prop_of_comm S.R.two S.tJ ((act_trace S.R a _).trans (S.tN hT)) S.J0 (comm_of_cr h)
  have hr0 : r ≠ 0 := by rintro rfl; exact act_ne a (S.N0 hT) (by rw [hr, zero_smul])
  have h1 : ρ (a * c * a) J = -J := by
    have e : ρ (a * c * a) (ρ a (ax T)) = -ρ a (ax T) := by
      rw [← act_mul, mul_assoc (a * c), S.I.a2, mul_one, act_mul, S.c_N hT, map_neg]
    rw [hr, map_smul, ← smul_neg] at e
    exact smul_right_injective _ hr0 e
  have h2 := S.refl S.cD S.xc
  have h3 := S.fix_of_sq S.ca (X := J) (by
    rw [show c * a * (c * a) = c * (a * c * a) by simp only [mul_assoc], act_mul, h1, map_neg, h2, neg_neg])
  have h4 : ρ a J = ρ c J := by
    rw [act_mul] at h3
    nth_rewrite 2 [← h3]
    rw [← act_mul c c, S.I.c2, act_one]
  exact S.aJ_ne.2 (h4.trans h2)

omit hT in
lemma even_t {r : G} (hr : r ∈ Subgroup.zpowers (turn a b c)) : χ r = 1 := by
  rw [← S.even_loopGroup] at hr; exact hr.2

/-- step (2) -/
lemma pt₁ {r : G} (hr : r ∈ Subgroup.zpowers (turn a b c)) (h : r ∈ 𝔻) : r = 1 :=
  eq_one S.R S.tJ (S.tN hT) (S.JN hT) (S.rot h (S.even_t hr)) (S.t_N hT hr)

lemma pt₂ {r : G} (hr : r ∈ Subgroup.zpowers (turn a b c)) (h : a * r * a ∈ 𝔻) : r = 1 := by
  have h1 : a * r * a = 1 := by
    refine eq_one S.R S.tJ ((act_trace S.R a _).trans (S.tN hT)) (S.JaN hT) (S.rot h ?_) ?_
    · simp [S.even_t hr, S.xa]
    · rw [← act_mul, mul_assoc, S.I.a2, mul_one, act_mul, S.t_N hT hr]
  have : r = a * (a * r * a) * a := by simp only [mul_assoc, S.aa, S.I.a2, mul_one]
  rw [this, h1, mul_one, S.I.a2]
end

section
include S
variable [Fintype G]

lemma pt₃ {z : G} (hz : z ∈ Subgroup.zpowers (turn a b c)) (h : z * a ∈ 𝔻) : False := by
  have hx : χ (z * a) = -1 := by rw [map_mul, S.even_t hz, S.xa, one_mul]
  have h1 := refl_sq S.toPar h hx
  have ha : a * z * a = z⁻¹ := by
    rw [mul_assoc, eq_inv_iff_mul_eq_one, mul_assoc] at *
    have := congrArg (fun x => z⁻¹ * x * z) h1
    simpa [mul_assoc] using this
  have hs := S.s_inv hz
  have hc := S.c_inv hz
  have hb : b * z * b = z⁻¹ := by
    have e : b = a * (a * b * a) * a := by simp only [mul_assoc, S.aa, S.I.a2, mul_one]
    calc b * z * b = a * ((a * b * a) * (a * z * a) * (a * b * a)) * a := by
          simp only [mul_assoc, S.aa, S.I.a2, mul_one]
      _ = a * ((a * b * a) * z * (a * b * a))⁻¹ * a := by
          rw [ha]; simp only [mul_inv_rev, S.ia, S.ib, mul_assoc]
      _ = z⁻¹ := by rw [hs, inv_inv, ha]
  have hu : (b * c) * z = z * (b * c) := by
    have h2 : c * z = z⁻¹ * c := by rw [← hc, mul_assoc, S.I.c2, mul_one]
    have h3 : b * z⁻¹ = z * b := by
      have : b * z⁻¹ * b = z := by rw [← hb]; simp only [mul_assoc, S.bb, S.I.b2, mul_one]
      calc b * z⁻¹ = b * z⁻¹ * b * b := by rw [mul_assoc, S.I.b2, mul_one]
        _ = _ := by rw [this]
    rw [mul_assoc, h2, ← mul_assoc, h3, mul_assoc]
  have hD : b * c ∈ 𝔻 := Subgroup.mul_mem _ S.bD S.cD
  -- the reflection `za` inverts `u`, and `z` commutes with `u`, so `a` inverts `u`
  have h4 : ρ (z * a) J = -J := S.refl h hx
  have h5 : ρ z J = J := by
    rw [fix_iff S.R S.uu S.im, ← hu, mul_assoc, mul_inv_cancel, mul_one]
  refine S.aJ_ne.2 ((ρ z).injective ?_)
  rw [← act_mul, h4, map_neg, h5]

/-- The points of the loop are different. -/
theorem distinct : (loopPoints a b c 𝔻).ncard = 2 * orderOf (turn a b c) := by
  classical
  obtain ⟨T, hT⟩ := S.R.inner (turn a b c)
  let f : Subgroup.zpowers (turn a b c) × Bool → G ⧸ 𝔻 := fun p => ((p.1 : G) * if p.2 then a else 1 : G)
  have key : ∀ r s : Subgroup.zpowers (turn a b c), ((r : G) : G ⧸ 𝔻) ≠ ((s : G) * a : G) := fun r s h => by
    have := QuotientGroup.eq.1 h
    rw [← mul_assoc] at this
    exact S.pt₃ (Subgroup.mul_mem _ (Subgroup.inv_mem _ r.2) s.2) this
  have hf : Function.Injective f := by
    rintro ⟨r, i⟩ ⟨s, j⟩ h
    have hm : (r : G)⁻¹ * s ∈ Subgroup.zpowers (turn a b c) := Subgroup.mul_mem _ (Subgroup.inv_mem _ r.2) s.2
    cases i <;> cases j <;> simp only [f, if_true, Bool.false_eq_true, if_false, mul_one] at h
    · have := S.pt₁ hT hm (QuotientGroup.eq.1 h)
      rw [Subtype.ext (inv_mul_eq_one.1 this)]
    · exact (key r s h).elim
    · exact (key s r h.symm).elim
    · have h1 := QuotientGroup.eq.1 h
      rw [mul_inv_rev, S.ia] at h1
      have := S.pt₂ hT hm (by simpa only [mul_assoc] using h1)
      rw [Subtype.ext (inv_mul_eq_one.1 this)]
  have hr : loopPoints a b c 𝔻 = Set.range f := by
    ext p
    constructor
    · intro hp
      obtain ⟨r, hr, h | h⟩ := mem_loop hp
      · exact ⟨(⟨r, hr⟩, false), by simp [f, h]⟩
      · exact ⟨(⟨r, hr⟩, true), by simp [f, h]⟩
    · rintro ⟨⟨r, i⟩, rfl⟩
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1
        ((isOfFinOrder_of_finite (turn a b c)).mem_powers_iff_mem_zpowers.2 r.2)
      cases i
      · exact ⟨n, Or.inl (by simp [f, hn])⟩
      · exact ⟨n, Or.inr (Or.inl (by simp [f, hn]))⟩
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_prod, Nat.card_zpowers]
  simp [mul_comm]

/-- steps (3) and (4): three points `rᵢD` with a common neighbour, where the `rᵢ` fix a vector `N` that is
reversed by a reflection of `D` -/
lemma not_three {N : Mat F} (tN : N.trace = 0) (hJN : cr J N ≠ 0) {f : G} (hf : f ∈ 𝔻) (xf : χ f = -1)
    (fN : ρ f N = -N) {g : G} {r x : Fin 3 → G} (hr : ∀ i, ρ (r i) N = N) (xr : ∀ i, χ (r i) = 1)
    (hx : ∀ i, x i ∈ 𝔻) (hg : ∀ i, ((r i : G) : G ⧸ 𝔻) = (g * x i * a : G))
    (hne : ∀ i j, i ≠ j → ((r i : G) : G ⧸ 𝔻) ≠ (r j : G)) : False := by
  have hN0 : N ≠ 0 := by rintro rfl; exact hJN (by simp [cr])
  -- step (3)
  have h3 : cr N (vec ρ χ J g) ≠ 0 := by
    intro h
    -- `g D = r₀ y a D`
    have h0 := QuotientGroup.eq.1 (hg 0)
    set y := (r 0)⁻¹ * (g * x 0 * a) with hy
    have e : g = r 0 * y * a * (x 0)⁻¹ := by rw [hy]; simp [mul_assoc, S.I.a2, S.aa]
    have hv : vec ρ χ J g = vec ρ χ J (r 0 * y * a) := by
      rw [e]; exact S.vec_eq (QuotientGroup.mk_mul_of_mem _ (Subgroup.inv_mem _ (hx 0)))
    obtain ⟨l, hl⟩ := prop_of_comm S.R.two tN (S.vec_trace g) hN0 (comm_of_cr h)
    have h1 : ρ (r 0 * y * a) J = (((χ (r 0 * y * a) : ℤ) : F) * l) • N := by
      rw [mul_smul, ← hl, hv, vec, smul_smul, S.ss, one_smul]
    set l' := ((χ (r 0 * y * a) : ℤ) : F) * l
    have h2 : ρ y J' = l' • N := by
      apply (ρ (r 0)).injective
      rw [← act_mul, ← act_mul, h1, map_smul, hr]
    refine S.no_refl (q := y⁻¹ * f * y) (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h0) hf) h0) ?_ ?_
    · rw [map_mul, map_mul, map_inv, xf]; rcases S.ch y with h | h <;> simp [h]
    · rw [act_mul, h2, map_smul, act_mul, fN, map_neg, smul_neg, ← map_smul, ← h2, act_inv]
  -- step (4)
  have hv : ∀ i, vec ρ χ J (r i) = ρ (r i) J := fun i => by simp [vec, xr i]
  have d : ∀ i j, i ≠ j → vec ρ χ J (r i) ≠ vec ρ χ J (r j) := by
    intro i j hij h
    rw [S.vec_eq (hg i), S.vec_eq (hg j)] at h
    exact hne i j hij (by rw [hg i, hg j, S.inj (hx i) (hx j) h])
  have n : ∀ i, br (vec ρ χ J (r i)) N = br J N := fun i => by
    rw [hv]; nth_rewrite 1 [← hr i]; exact br_act _ S.tJ tN
  have p : ∀ i, br (vec ρ χ J (r i)) (vec ρ χ J g) = br J (vec ρ χ J a) := fun i => by
    rw [S.vec_eq (hg i), br_comm]; exact S.prod (hx i)
  have q : ∀ i, br (vec ρ χ J (r i)) (vec ρ χ J (r i)) = br J J := fun i => S.norm _
  obtain ⟨w1, w2⟩ := three S.R.two h3 (S.vec_trace (r 0)) (S.vec_trace (r 1)) (S.vec_trace (r 2))
    (d 0 1 (by decide)) (d 0 2 (by decide)) (d 1 2 (by decide))
    ((n 1).trans (n 0).symm) ((n 2).trans (n 0).symm) ((p 1).trans (p 0).symm) ((p 2).trans (p 0).symm)
    ((q 1).trans (q 0).symm) ((q 2).trans (q 0).symm)
  set W := cr N (vec ρ χ J g)
  obtain ⟨C, hC, tC, C1⟩ := S.mat_refl hf xf
  have hr' : ρ (r 0)⁻¹ N = N := by nth_rewrite 1 [← hr 0]; exact act_inv _ _
  refine no_iso S.R.two hJN tC ((act_trace S.R (r 0)⁻¹ W).trans (cr_trace _ _)) (sq_ne S.R hC) C1
    ((neg_iff S.R hC).1 fN) ?_ ?_ (act_ne _ h3) (by rw [← map_mul, w1, map_zero])
  · have := congrArg (ρ (r 0)⁻¹) w2
    rw [act_br, hv, act_inv, map_zero] at this
    rw [br_comm]; exact this
  · have := congrArg (ρ (r 0)⁻¹) (br_cr (Y := vec ρ χ J g) tN)
    rwa [act_br, hr', map_zero] at this


/-- **Theorem A**: every point has at most four neighbours on the loop. -/
theorem near_le_four (p : G ⧸ 𝔻) :
    {q | q ∈ loopPoints a b c 𝔻 ∧ (pointGraph a 𝔻).Adj p q}.ncard ≤ 4 := by
  classical
  obtain ⟨T, hT⟩ := S.R.inner (turn a b c)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  let A : Set (G ⧸ 𝔻) := {q | (∃ r ∈ Subgroup.zpowers (turn a b c), q = (r : G)) ∧ Arc a 𝔻 (g : G) q}
  let B : Set (G ⧸ 𝔻) := {q | (∃ r ∈ Subgroup.zpowers (turn a b c), q = (r * a : G)) ∧ Arc a 𝔻 (g : G) q}
  have hAB : {q | q ∈ loopPoints a b c 𝔻 ∧ (pointGraph a 𝔻).Adj (g : G) q} ⊆ A ∪ B := by
    rintro q ⟨hq, h⟩
    have h := ((adj_iff S.I.a2).1 h).2
    obtain ⟨r, hr, e | e⟩ := mem_loop hq
    · exact Or.inl ⟨⟨r, hr, e⟩, h⟩
    · exact Or.inr ⟨⟨r, hr, e⟩, h⟩
  have arc : ∀ q, Arc a 𝔻 (g : G) q → ∃ x ∈ 𝔻, q = (g * x * a : G) := by
    rintro q ⟨h, h1, rfl⟩
    exact ⟨g⁻¹ * h, QuotientGroup.eq.1 h1.symm, by rw [mul_inv_cancel_left]⟩
  have three_of : ∀ C : Set (G ⧸ 𝔻), 2 < C.ncard → ∃ q : Fin 3 → G ⧸ 𝔻, (∀ i, q i ∈ C) ∧ ∀ i j, i ≠ j → q i ≠ q j := by
    intro C hC
    obtain ⟨q₀, h0, q₁, h1, q₂, h2, h01, h02, h12⟩ := (Set.two_lt_ncard (Set.toFinite C)).1 hC
    refine ⟨![q₀, q₁, q₂], fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> simpa
    · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hA : A.ncard ≤ 2 := by
    by_contra h
    obtain ⟨q, hq, hne⟩ := three_of A (by omega)
    choose r hr hrq using fun i => (hq i).1
    choose x hx hxq using fun i => arc _ (hq i).2
    exact S.not_three (S.tN hT) (S.JN hT) S.cD S.xc (S.c_N hT) (fun i => S.t_N hT (hr i)) (fun i => S.even_t (hr i)) hx
      (fun i => (hrq i).symm.trans (hxq i)) (fun i j h => by rw [← hrq, ← hrq]; exact hne i j h)
  have hB : B.ncard ≤ 2 := by
    by_contra h
    obtain ⟨q, hq, hne⟩ := three_of B (by omega)
    choose r hr hrq using fun i => (hq i).1
    choose x hx hxq using fun i => arc _ (hq i).2
    have ha : ∀ y z : G, ((a * y : G) : G ⧸ 𝔻) = (a * z : G) ↔ (y : G ⧸ 𝔻) = z := fun y z => by
      rw [QuotientGroup.eq, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    refine S.not_three (N := ρ a (ax T)) ((act_trace S.R a _).trans (S.tN hT)) (S.JaN hT) S.bD S.xb (S.b_aN hT)
      (g := a * g) (r := fun i => a * (r i * a)) (x := x) (fun i => ?_) (fun i => ?_) hx (fun i => ?_) fun i j h => ?_
    · rw [act_mul, act_mul, ← act_mul a a, S.I.a2, act_one, S.t_N hT (hr i)]
    · simp [S.even_t (hr i), S.xa]
    · rw [show a * g * x i * a = a * (g * x i * a) by simp only [mul_assoc], ha]
      exact (hrq i).symm.trans (hxq i)
    · rw [Ne, ha, ← hrq, ← hrq]; exact hne i j h
  calc _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hAB (Set.toFinite _)
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 4 := by omega

end
end Sys
end Pgl2
