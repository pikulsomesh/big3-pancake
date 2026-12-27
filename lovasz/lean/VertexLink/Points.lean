import VertexLink.Cycle
import VertexLink.Numbers
import FaceAll.Main
import ShortRel.Diamond

/-! The graph of points in the setting of `lovasz/VERTEX_LINK.md`, section 1: its links are cycles, and the face
`⟨a, c⟩` visits exactly the neighbours of one point. -/

namespace VertexLink

open Finset HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G]

/-- The class: `s = ρʲc` commutes with `a`, `3j = 2` modulo `m`, and `D ∩ aDa = {1, s}`. -/
structure Cls (a b c s : G) (D : Subgroup G) (m j : ℕ) : Prop extends Base a b c D m j where
  hs : s = (b * c) ^ j * c
  gen : Subgroup.closure {a, b, c} = ⊤
  aD : a ∉ D
  inter : ∀ x ∈ D, a * x * a ∈ D → x = 1 ∨ x = s
  j3 : 3 * j = m + 2 ∨ 3 * j = 2 * m + 2

namespace Cls
variable {a b c s : G} {D : Subgroup G} {m j : ℕ} (C : Cls a b c s D m j)
include C

lemma sD : s ∈ D := by rw [C.hs]; exact D.mul_mem (C.ρD _) C.cD
lemma s2 : s * s = 1 := by rw [C.hs]; exact C.r2
lemma ss (x : G) : s * (s * x) = x := by rw [← mul_assoc, C.s2, one_mul]
lemma sa' : s * a = a * s := by rw [C.hs]; exact C.comm
lemma sa (x : G) : s * (a * x) = a * (s * x) := by rw [← mul_assoc, C.sa', mul_assoc]
lemma si : s⁻¹ = s := inv_eq_of_mul_eq_one_left C.s2

/-- `sb = ρʲ⁻¹`. -/
lemma sb : s * b = (b * c) ^ (j - 1) := by rw [C.hs, C.r_eq, mul_assoc, C.I.b2, mul_one]

lemma bs_inv : b * s = ((b * c) ^ (j - 1))⁻¹ := by rw [← C.sb, mul_inv_rev, C.si, C.ib]

lemma bs_pow (k : ℕ) : (b * s) ^ k = ((b * c) ^ ((j - 1) * k))⁻¹ := by rw [C.bs_inv, inv_pow, pow_mul]

/-- `bs` is a cube root of `ρ`. -/
lemma bs3 : (b * s) ^ 3 = b * c := by
  have hj := C.j2
  rw [C.bs_pow, inv_eq_iff_mul_eq_one, ← pow_succ]
  rcases C.j3 with h3 | h3
  · rw [show (j - 1) * 3 + 1 = m by omega, C.ρm]
  · rw [show (j - 1) * 3 + 1 = m * 2 by omega, pow_mul, C.ρm, one_pow]

lemma bs_m : (b * s) ^ m = 1 := by
  rw [C.bs_pow, mul_comm, pow_mul, C.ρm, one_pow, inv_one]

lemma bs_order {k : ℕ} (h : (b * s) ^ k = 1) : m ∣ k := by
  rw [← C.ord]
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← C.bs3, ← pow_mul, mul_comm, pow_mul, h, one_pow]

lemma bsD (k : ℕ) : (b * s) ^ k ∈ D := D.pow_mem (D.mul_mem C.bD C.sD) k

/-- `(bs)ᵏ` is a rotation. -/
lemma bs_ne (k : ℕ) : (b * s) ^ k ≠ s := by
  intro h
  rw [C.bs_pow, inv_eq_iff_eq_inv, C.si, C.hs, C.r_eq] at h
  exact C.ρ_ne _ _ h

/-- `c = sbsbs`. -/
lemma c_word : c = s * (b * (s * (b * s))) := by
  have h : b * (s * (b * (s * (b * s)))) = b * c := by
    rw [← C.bs3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  exact (mul_left_cancel h).symm

/-- `cs = sbsb`. -/
lemma cs : c * s = s * (b * (s * b)) := by
  conv_lhs => rw [C.c_word]
  simp only [mul_assoc, C.s2, mul_one]

/-- `csb·s = sb`. -/
lemma csbs : c * s * b * s = s * b := by
  rw [C.cs]; simp only [mul_assoc, C.bb, C.s2, mul_one]

/-- Conjugation with `csba` turns `bs` into `ca`. -/
lemma conj : c * a * (c * s * b * a) = c * s * b * a * (b * s) := by
  have h1 : c * s * b * a = s * b * a * s := by
    rw [C.cs]; simp only [mul_assoc, C.bb]; rw [← C.sa']
  have h2 : a * (c * s * b * a) = s * (b * (a * (b * s))) := by
    rw [h1]
    calc a * (s * b * a * s) = a * (s * (b * (a * s))) := by simp only [mul_assoc]
      _ = s * (a * (b * (a * s))) := by rw [C.sa]
      _ = _ := by rw [C.aba]
  calc c * a * (c * s * b * a) = c * (a * (c * s * b * a)) := by rw [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc]

lemma conj_pow (k : ℕ) : (c * a) ^ k * (c * s * b * a) = c * s * b * a * (b * s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, C.conj, ← mul_assoc, ih, mul_assoc, ← pow_succ]

lemma csbD : c * s * b ∈ D := D.mul_mem (D.mul_mem C.cD C.sD) C.bD

/-- The points of the face are the neighbours of `csbaD`. -/
lemma face_point (k : ℕ) : (((c * a) ^ k : G) : G ⧸ D) = (c * s * b * a * (b * s) ^ k * a : G) := by
  have h : (c * a) ^ k = c * s * b * a * (b * s) ^ k * a * (c * s * b)⁻¹ := by
    rw [← C.conj_pow, eq_mul_inv_iff_mul_eq]; simp only [mul_assoc, C.I.a2, mul_one]
  rw [h]; exact QuotientGroup.mk_mul_of_mem _ (D.inv_mem C.csbD)

lemma ca_m : (c * a) ^ m = 1 := by
  have := C.conj_pow m
  rw [C.bs_m, mul_one] at this
  exact mul_eq_right.1 this

/-- When `xaD = yaD`. -/
lemma eq_pt {x y : G} (hx : x ∈ D) (hy : y ∈ D) (h : ((x * a : G) : G ⧸ D) = (y * a : G)) : y = x ∨ y = x * s := by
  have h1 := QuotientGroup.eq.1 h
  rw [mul_inv_rev, C.ia] at h1
  have h2 : a * (x⁻¹ * y) * a ∈ D := by simpa only [mul_assoc] using h1
  rcases C.inter _ (D.mul_mem (D.inv_mem hx) hy) h2 with h | h
  · left; rw [← mul_one x, ← h, mul_inv_cancel_left]
  · right; rw [← h, mul_inv_cancel_left]

/-- `xsaD = xaD`. -/
lemma pt_s (x : G) : ((x * s * a : G) : G ⧸ D) = (x * a : G) := by
  rw [mul_assoc, C.sa', ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ C.sD

/-- The neighbours of `D` are `ρᵏaD`. -/
lemma pt_inj {k k' : ℕ} (hk : k < m) (hk' : k' < m)
    (h : (((b * c) ^ k * a : G) : G ⧸ D) = ((b * c) ^ k' * a : G)) : k = k' := by
  rcases C.eq_pt (C.ρD _) (C.ρD _) h with h | h
  · exact (C.ρ_inj hk' hk h).symm
  · exfalso
    rw [C.hs, C.r_eq, ← mul_assoc, ← pow_add] at h
    exact C.ρ_ne _ _ h

/-- `ρᵏbaD` is `ρᵏ⁻ʲ⁺¹aD`. -/
lemma pt_b (k : ℕ) : (((b * c) ^ k * b * a : G) : G ⧸ D) = ((b * c) ^ (k + (m - (j - 1))) * a : G) := by
  rw [← C.pt_s]
  congr 2
  rw [mul_assoc, C.bs_inv, pow_add]
  congr 1
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← pow_add, Nat.sub_add_cancel (by have := C.jm; omega), C.ρm]

lemma pt_mod (k : ℕ) : (((b * c) ^ k * a : G) : G ⧸ D) = ((b * c) ^ (k % m) * a : G) := by
  conv_lhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, C.ρm, one_pow, mul_one]

lemma nb_D {x : G} (hx : x ∈ D) : ∃ k < m, ((x * a : G) : G ⧸ D) = ((b * c) ^ k * a : G) := by
  have hm : 0 < m := by have := C.jm; omega
  obtain ⟨k, hk, rfl | rfl⟩ := C.mem_D hx
  · exact ⟨k, hk, rfl⟩
  · exact ⟨_, Nat.mod_lt _ hm, by rw [C.pt_b, C.pt_mod]⟩

lemma pts : Pts a b c D := ⟨C.hex, C.I.c2, C.hD, C.gen, C.aD⟩

variable [Fintype G]

lemma deg : (nbrs a D).ncard = m := by
  rw [← FaceAny.arc_out (a := a) ((1 : G) : G ⧸ D)]
  have : (univ.filter fun q => FaceAny.Arc a D ((1 : G) : G ⧸ D) q) =
      (range m).image fun k => (((b * c) ^ k * a : G) : G ⧸ D) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨g, h1, rfl⟩
      obtain ⟨k, hk, h⟩ := C.nb_D (x := g) (by have := QuotientGroup.eq.1 h1.symm; simpa using this)
      exact ⟨k, hk, h.symm⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨_, by have := QuotientGroup.mk_mul_of_mem (1 : G) (C.ρD k); rwa [one_mul] at this, rfl⟩
  rw [this, card_image_of_injOn, card_range]
  intro k hk k' hk' h
  exact C.pt_inj (by simpa using hk) (by simpa using hk') h

omit [Fintype G] in
/-- The rotation around `xD`. -/
lemma rot (x : G) : Rot (FaceAny.Arc a D) m ((x : G) : G ⧸ D) fun k => ((x * (b * s) ^ k * a : G) : G ⧸ D) where
  per k := by simp only [pow_add, C.bs_m, mul_one]
  inj k hk k' hk' h := by
    have hle : ∀ k k' : ℕ, k ≤ k' → k' < m →
        ((x * (b * s) ^ k * a : G) : G ⧸ D) = (x * (b * s) ^ k' * a : G) → k = k' := by
      intro k k' h1 h2 h
      have h3 := QuotientGroup.eq.1 h
      have h4 : (x * (b * s) ^ k * a)⁻¹ * (x * (b * s) ^ k' * a) = a * (b * s) ^ (k' - k) * a := by
        rw [show k' = k + (k' - k) by omega, pow_add, Nat.add_sub_cancel_left]
        simp only [mul_inv_rev, C.ia]; group
      rw [h4] at h3
      rcases C.inter _ (C.bsD _) h3 with h5 | h5
      · have := Nat.eq_zero_of_dvd_of_lt (C.bs_order h5) (by omega); omega
      · exact absurd h5 (C.bs_ne _)
    rcases le_total k k' with h1 | h1
    · exact hle _ _ h1 hk' h
    · exact (hle _ _ h1 hk h.symm).symm
  at' k := ⟨x * (b * s) ^ k, QuotientGroup.mk_mul_of_mem _ (C.bsD k), rfl⟩
  next k := by
    refine ⟨x * (b * s) ^ k * a * b, QuotientGroup.mk_mul_of_mem _ C.bD, ?_⟩
    rw [pow_succ, ← mul_assoc x, ← mul_assoc (x * _) b s, C.pt_s]
    have : x * (b * s) ^ k * a * b * a = x * (b * s) ^ k * b * a * b := by
      have := C.braid
      simp only [mul_assoc] at this ⊢; rw [this]
    rw [this]; exact QuotientGroup.mk_mul_of_mem _ C.bD

/-- The graph of points. -/
lemma surf {J J₁ : ℕ} (h1 : ∀ x y, FaceAny.Arc a D x y →
      (nb (FaceAny.Arc a D) x ∩ nb (FaceAny.Arc a D) y).card = J₁)
    (h2 : ∀ x y, x ≠ y → ¬ FaceAny.Arc a D x y → (nb (FaceAny.Arc a D) x ∩ nb (FaceAny.Arc a D) y).card ≤ J) :
    Surf G (FaceAny.Arc a D) m J J₁ where
  arc := by have := FaceAny.arcTr C.pts; rwa [C.deg] at this
  symm x y h := FaceAny.arc_symm C.pts h
  cod₁ := h1
  cod := h2
  rot z := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨_, C.rot x⟩

end Cls
end VertexLink
