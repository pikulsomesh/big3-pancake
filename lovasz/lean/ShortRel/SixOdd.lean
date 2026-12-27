import ShortRel.SixLarge
import ShortRel.Odd

/-! The rotations that fix two neighbours. They form a normal subgroup without effect on the points; we
divide by it (`lovasz/SIX_POINTS.md`, section 2). -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The rotations that fix the points `D` and `aD`. -/
def rots (a b c : G) (χ : G →* ℤˣ) : Subgroup G where
  carrier := {x | x ∈ Subgroup.closure {b, c} ∧ a * x * a⁻¹ ∈ Subgroup.closure {b, c} ∧ χ x = 1}
  one_mem' := ⟨Subgroup.one_mem _, by simpa using Subgroup.one_mem _, map_one χ⟩
  mul_mem' := by
    rintro x y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨Subgroup.mul_mem _ h1 k1, ?_, by rw [map_mul, h3, k3, one_mul]⟩
    rw [show a * (x * y) * a⁻¹ = a * x * a⁻¹ * (a * y * a⁻¹) by group]
    exact Subgroup.mul_mem _ h2 k2
  inv_mem' := by
    rintro x ⟨h1, h2, h3⟩
    refine ⟨Subgroup.inv_mem _ h1, ?_, by rw [map_inv, h3, inv_one]⟩
    rw [show a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ h2

section
variable (P : Par a b c χ)
include P

lemma rots_pow {n : G} (h : n ∈ rots a b c χ) : n ∈ Subgroup.zpowers (b * c) := by
  rw [← even_dihedral P.I.b2 P.I.c2 P.xb P.xc]; exact ⟨h.1, h.2.2⟩

lemma rots_b {n : G} (h : n ∈ rots a b c χ) : b * n * b = n⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (rots_pow P h)
  have e : b * (b * c) ^ k * b⁻¹ = (b * (b * c) * b⁻¹) ^ k := (conj_zpow).symm
  rw [P.ib] at e
  rw [e, ← inv_zpow, mul_inv_rev, P.ib, P.ic, P.bb]

lemma rots_c {n : G} (h : n ∈ rots a b c χ) : c * n * c = n⁻¹ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (rots_pow P h)
  have e : c * (b * c) ^ k * c⁻¹ = (c * (b * c) * c⁻¹) ^ k := (conj_zpow).symm
  rw [P.ic] at e
  rw [e, ← inv_zpow, mul_inv_rev, P.ib, P.ic, mul_assoc, mul_assoc, P.I.c2, mul_one]

lemma rots_aa {n : G} (h : n ∈ rots a b c χ) : a * n * a ∈ rots a b c χ := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [P.ia] at h2
  refine ⟨h2, ?_, ?_⟩
  · rw [P.ia]; simpa only [mul_assoc, P.aa, P.I.a2, mul_one] using h1
  · rw [map_mul, map_mul, h3, P.xa]; decide

/-- `a` inverts these rotations, because `b` does and `aba = bab`. -/
lemma rots_a {n : G} (h : n ∈ rots a b c χ) : a * n * a = n⁻¹ := by
  have h1 := rots_aa P h
  -- `aba` and `bab` act in the same way
  have e1 : (a * b * a) * n * (a * b * a) = a * (a * n * a)⁻¹ * a := by
    rw [← rots_b P h1]; simp only [mul_assoc]
  have e2 : (b * a * b) * n * (b * a * b) = a * n * a := by
    calc _ = b * (a * (b * n * b) * a) * b := by simp only [mul_assoc]
      _ = (a * n⁻¹ * a)⁻¹ := by
          rw [rots_b P h, rots_b P (rots_aa P ((rots a b c χ).inv_mem h))]
      _ = a * n * a := by simp only [mul_inv_rev, P.ia, inv_inv, mul_assoc]
  rw [← e2, ← P.braid, e1]
  simp only [mul_inv_rev, P.ia, mul_assoc, P.aa, P.I.a2, mul_one]

lemma rots_normal : (rots a b c χ).Normal := by
  constructor
  intro n hn g
  have key : ∀ x y : G, y⁻¹ = y → (∀ m ∈ rots a b c χ, y * m * y = m⁻¹) →
      x * n * x⁻¹ ∈ rots a b c χ → y * x * n * (y * x)⁻¹ ∈ rots a b c χ := by
    intro x y hy h hx
    have e : y * x * n * (y * x)⁻¹ = y * (x * n * x⁻¹) * y := by
      rw [mul_inv_rev, hy]; simp only [mul_assoc]
    rw [e, h _ hx]; exact Subgroup.inv_mem _ hx
  refine P.left_ind (fun g => g * n * g⁻¹ ∈ rots a b c χ) (by simpa using hn) ?_ ?_ ?_ g
  · exact fun x => key x a P.ia fun m hm => rots_a P hm
  · exact fun x => key x b P.ib fun m hm => rots_b P hm
  · exact fun x => key x c P.ic fun m hm => rots_c P hm

/-- With `d` neighbours, `(bc)ᵈ` fixes two neighbours. -/
lemma pow_nbrs [Finite G] (R : Rel a b c) :
    (b * c) ^ (nbrs a (Subgroup.closure {b, c})).ncard ∈ rots a b c χ := by
  set D := Subgroup.closure {b, c} with hD
  have hbc : ∀ k : ℕ, (b * c) ^ k ∈ D := fun k =>
    D.pow_mem (D.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) k
  have hχ : ∀ k : ℕ, χ ((b * c) ^ k) = 1 := fun k => by
    rw [map_pow, map_mul, P.xb, P.xc]; simp
  have hex : ∃ e : ℕ, 0 < e ∧ a * (b * c) ^ e * a ∈ D :=
    ⟨orderOf (b * c), orderOf_pos _, by
      rw [pow_orderOf_eq_one, mul_one, P.I.a2]; exact D.one_mem⟩
  obtain ⟨he, h1⟩ := Nat.find_spec hex
  have hmin := fun k => Nat.find_min hex (m := k)
  set e := Nat.find hex with hedef
  have h2 := few_nbrs P.I (comm_r P.I R.braid R.sb) he h1
  have h3 : e ≤ (nbrs a D).ncard := by
    have : (Finset.range e).card ≤ (nbrs a D).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun i : ℕ => (((b * c) ^ i * a : G) : G ⧸ D))
        (fun i _ => ⟨_, hbc i, rfl⟩) ?_ (Set.toFinite _)
      have key : ∀ i j : ℕ, i < j → j < e →
          (((b * c) ^ i * a : G) : G ⧸ D) ≠ ((b * c) ^ j * a : G) := by
        intro i j hij hj h
        refine hmin (j - i) (by omega) ⟨by omega, ?_⟩
        have := QuotientGroup.eq.1 h
        rwa [mul_inv_rev, P.ia, show a * ((b * c) ^ i)⁻¹ * ((b * c) ^ j * a) =
          a * (((b * c) ^ i)⁻¹ * (b * c) ^ j) * a by group, ← inv_pow, inv_pow,
          ← pow_sub_mul_pow (b * c) hij.le, ← pow_add, add_comm, pow_add,
          inv_mul_cancel_left] at this
      intro i hi j hj h
      have hi' : i < e := by simpa using hi
      have hj' : j < e := by simpa using hj
      rcases lt_trichotomy i j with h' | h' | h'
      exacts [absurd h (key i j h' hj'), h', absurd h.symm (key j i h' hi')]
    simpa using this
  have h4 : (nbrs a D).ncard = e := le_antisymm h2 h3
  rw [h4]
  exact ⟨hbc e, by rw [P.ia]; exact h1, hχ e⟩

end

end ShortRel
