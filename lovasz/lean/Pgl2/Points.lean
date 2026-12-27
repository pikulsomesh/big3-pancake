import LargeOdd.Main
import Pgl2.Plane

/-! Points as vectors: Lemma 1 of `lovasz/pgl2/PGL2.md`. The point `gD` is sent to `χ(g) · gJg⁻¹`, where `J`
is the axis of `bc`. -/

namespace Pgl2

universe u v

open HardCase FaceAny LargeOdd

variable {F : Type v} [Field F] {G : Type u} [Group G] {ρ : G →* (Mat F ≃ₐ[F] Mat F)}
  {a b c : G} {χ : G →* ℤˣ} {M : Mat F}

set_option quotPrecheck false in
local notation "𝔻" => Subgroup.closure ({b, c} : Set G)

/-- The setting of section 2: `G` acts faithfully by conjugation on `2 × 2` matrices, `D ∩ aDa = 1`, and `M` is
a matrix of `u = bc`, with `u² ≠ 1`. -/
structure Sys (ρ : G →* (Mat F ≃ₐ[F] Mat F)) (a b c : G) (χ : G →* ℤˣ) (M : Mat F) : Prop extends Par a b c χ where
  R : Conj ρ
  free : ∀ x ∈ Subgroup.closure ({b, c} : Set G), a * x * a ∈ Subgroup.closure ({b, c} : Set G) → x = 1
  im : Im ρ (b * c) M
  uu : (b * c) * (b * c) ≠ 1

/-- the vector of an element -/
def vec (ρ : G →* (Mat F ≃ₐ[F] Mat F)) (χ : G →* ℤˣ) (J : Mat F) (g : G) : Mat F := ((χ g : ℤ) : F) • ρ g J

lemma im_smul {g : G} {H : Mat F} {r : F} (h : Im ρ g H) (hr : r ≠ 0) : Im ρ g (r • H) :=
  ⟨by simpa [Units.smul_def] using (h.1.smul (Units.mk0 r hr)), fun X => by
    rw [mul_smul_comm, h.2, smul_mul_assoc]⟩

/-- the square of a trace-zero matrix commutes with every matrix -/
lemma br_cr {X Y : Mat F} (hX : X.trace = 0) : br (cr X Y) X = 0 := by
  have h : X * X = -(X.det • 1) := by rw [cayley, hX, zero_smul, zero_sub]
  have : br (cr X Y) X = X * X * Y - Y * (X * X) := by simp only [br, cr]; noncomm_ring
  rw [this, h]; simp

lemma cr_swap (X Y : Mat F) : cr Y X = -cr X Y := by simp [cr]

lemma cr_smul (r : F) (X : Mat F) : cr X (r • X) = 0 := by simp [cr]

lemma comm_of_cr {X Y : Mat F} (h : cr X Y = 0) : X * Y = Y * X := sub_eq_zero.1 h

namespace Sys
variable (S : Sys ρ a b c χ M)
include S

local notation "J" => ax M
local notation "J'" => ρ a (ax M)

lemma tJ : (J).trace = 0 := ax_trace S.R M
lemma tJ' : (J').trace = 0 := (act_trace S.R a _).trans S.tJ
lemma J0 : J ≠ 0 := ax_ne S.R S.uu S.im
lemma bD : b ∈ 𝔻 := Subgroup.subset_closure (by simp)
lemma cD : c ∈ 𝔻 := Subgroup.subset_closure (by simp)

lemma aJ' : ρ a J' = J := by rw [← act_mul, S.I.a2, act_one]

lemma ch (g : G) : χ g = 1 ∨ χ g = -1 := Int.units_eq_one_or _

/-- rotations fix the axis -/
lemma rot {x : G} (hx : x ∈ 𝔻) (h : χ x = 1) : ρ x J = J := by
  rw [fix_iff S.R S.uu S.im]
  have hx : x ∈ Subgroup.zpowers (b * c) := by rw [← S.even_D]; exact ⟨hx, h⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  exact mul_inv_eq_of_eq_mul ((Commute.refl (b * c)).zpow_left n)

/-- reflections reverse the axis -/
lemma refl {x : G} (hx : x ∈ 𝔻) (h : χ x = -1) : ρ x J = -J := by
  have h1 : ρ c J = -J := by
    rw [rev_iff S.R S.uu S.im, S.ic, mul_inv_rev, S.ib, S.ic, mul_assoc, mul_assoc, S.I.c2, mul_one]
  have h2 : ρ (x * c) J = J := S.rot (Subgroup.mul_mem _ hx S.cD) (by rw [map_mul, h, S.xc]; simp)
  rw [act_mul, h1, map_neg] at h2
  exact neg_eq_iff_eq_neg.1 h2

/-- (i) -/
lemma indep : cr J J' ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := prop_of_comm S.R.two S.tJ S.tJ' S.J0 (comm_of_cr h)
  have h1 : (r * r) • J = (1 : F) • J := by
    have := S.aJ'
    rw [hr, map_smul, hr, smul_smul] at this
    rw [this, one_smul]
  have h2 := smul_left_injective F S.J0 h1
  have key : a * (b * c) * a⁻¹ ∈ 𝔻 := by
    have hu : b * c ∈ 𝔻 := Subgroup.mul_mem _ S.bD S.cD
    rcases mul_self_eq_one_iff.1 h2 with rfl | rfl
    · rw [(fix_iff S.R S.uu S.im a).1 (by rw [hr, one_smul])]; exact hu
    · rw [(rev_iff S.R S.uu S.im a).1 (by rw [hr, neg_smul, one_smul])]; exact Subgroup.inv_mem _ hu
  rw [S.ia] at key
  exact S.uu (by rw [S.free _ (Subgroup.mul_mem _ S.bD S.cD) key, one_mul])

variable [Fintype G]

/-- a matrix of a reflection -/
lemma mat_refl {q : G} (hq : q ∈ 𝔻) (hx : χ q = -1) : ∃ Q, Im ρ q Q ∧ Q.trace = 0 ∧ br Q J = 0 := by
  obtain ⟨Q, hQ⟩ := S.R.inner q
  refine ⟨Q, hQ, im_trace S.R (refl_sq S.toPar hq hx) (fun h => ?_) hQ, (neg_iff S.R hQ).1 (S.refl hq hx)⟩
  rw [h, map_one] at hx; exact absurd hx (by decide)

/-- (ii) -/
lemma no_refl {q : G} (hq : q ∈ 𝔻) (hx : χ q = -1) : ρ q J' ≠ -J' := by
  intro h
  obtain ⟨Q, hQ, tQ, h1⟩ := S.mat_refl hq hx
  have h2 : br Q J' = 0 := (neg_iff S.R hQ).1 h
  obtain ⟨r, hr⟩ := prop_cr S.R.two tQ S.indep h1 h2
  have h3 : ρ a Q = -Q := by rw [hr, map_smul, act_cr, S.aJ', cr_swap, smul_neg]
  have h4 := im_conj hQ a
  rw [h3] at h4
  have h5 := im_smul h4 (r := -1) (by simp)
  rw [neg_smul, one_smul, neg_neg] at h5
  have h6 := im_ext S.R h5 hQ
  rw [S.ia] at h6
  have := S.free q hq (by rw [h6]; exact hq)
  rw [this, map_one] at hx; exact absurd hx (by decide)

lemma vec_mul (g h : G) : vec ρ χ J (g * h) = ((χ g : ℤ) : F) • ρ g (vec ρ χ J h) := by
  simp only [vec, map_mul, Units.val_mul, Int.cast_mul, map_smul, mul_smul]; rfl

lemma vec_D {x : G} (hx : x ∈ 𝔻) : vec ρ χ J x = J := by
  rcases S.ch x with h | h
  · simp [vec, h, S.rot hx h]
  · simp [vec, h, S.refl hx h]

lemma vec_eq {g h : G} (e : (g : G ⧸ 𝔻) = h) : vec ρ χ J g = vec ρ χ J h := by
  have := S.vec_mul g (g⁻¹ * h)
  rw [mul_inv_cancel_left, S.vec_D (QuotientGroup.eq.1 e)] at this
  exact this.symm

lemma ss (g : G) : ((χ g : ℤ) : F) * ((χ g : ℤ) : F) = 1 := by rcases S.ch g with h | h <;> simp [h]
lemma s0 (g : G) : ((χ g : ℤ) : F) ≠ 0 := by rcases S.ch g with h | h <;> simp [h]

lemma vec_trace (g : G) : (vec ρ χ J g).trace = 0 := by
  rw [vec, Matrix.trace_smul, act_trace S.R, S.tJ, smul_zero]

/-- (iii) for the point `D` -/
lemma inj₁ {x y : G} (hx : x ∈ 𝔻) (hy : y ∈ 𝔻) (h : vec ρ χ J (x * a) = vec ρ χ J (y * a)) : x = y := by
  have hr : x⁻¹ * y ∈ 𝔻 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hy
  have h1 : vec ρ χ J (x⁻¹ * y * a) = vec ρ χ J a := by
    rw [mul_assoc, S.vec_mul, ← h, ← S.vec_mul, inv_mul_cancel_left]
  have h2 : ((χ (x⁻¹ * y) : ℤ) : F) • ρ (x⁻¹ * y) J' = J' := by
    rw [S.vec_mul] at h1
    simp only [vec, S.xa, map_smul] at h1
    simpa using h1
  rcases S.ch (x⁻¹ * y) with e | e
  · rw [e] at h2
    exact inv_mul_eq_one.1 (eq_one S.R S.tJ S.tJ' S.indep (S.rot hr e) (by simpa using h2))
  · rw [e] at h2
    exact S.no_refl hr e (neg_eq_iff_eq_neg.1 (by simpa only [Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul] using h2)) |>.elim

/-- (iii): different neighbours of a point have different vectors. -/
lemma inj {g x y : G} (hx : x ∈ 𝔻) (hy : y ∈ 𝔻) (h : vec ρ χ J (g * x * a) = vec ρ χ J (g * y * a)) : x = y := by
  rw [mul_assoc, mul_assoc, S.vec_mul g, S.vec_mul g] at h
  exact S.inj₁ hx hy ((ρ g).injective (smul_right_injective _ (S.s0 g) h))

lemma br_vec (g : G) (X Y : Mat F) (tX : X.trace = 0) (tY : Y.trace = 0) :
    br (((χ g : ℤ) : F) • ρ g X) (((χ g : ℤ) : F) • ρ g Y) = br X Y := by
  rw [br_smul, br_comm, br_smul, smul_smul, S.ss, one_smul, br_comm, br_act g tX tY]

/-- the norm of a vector -/
lemma norm (g : G) : br (vec ρ χ J g) (vec ρ χ J g) = br J J := S.br_vec g _ _ S.tJ S.tJ

/-- (iv): the product of the vectors of two neighbours -/
lemma prod {g x : G} (hx : x ∈ 𝔻) : br (vec ρ χ J g) (vec ρ χ J (g * x * a)) = br J (vec ρ χ J a) := by
  have h1 : vec ρ χ J g = vec ρ χ J (g * x) := by rw [S.vec_mul, S.vec_D hx]; rfl
  rw [h1, S.vec_mul (g * x) a]
  exact S.br_vec _ _ _ S.tJ (S.vec_trace a)

end Sys

end Pgl2
