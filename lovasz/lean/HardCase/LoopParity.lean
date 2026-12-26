import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.Group

/-! The parity step in section 4 of `lovasz/LOOP.md`.

The written proof says that the Euler characteristic of a closed orientable surface is even. Here
the surface is given by three permutations of the even elements of a set `U`: turning around a
point (`p = bc`), around a triple (`r = ab`) and around an `⟨a, c⟩`-coset (`rp = ac`). The
boundary of the surface becomes one cycle of even length, and the signs are compared. -/

namespace HardCase.Surface

open Equiv Equiv.Perm
open Classical

universe u
variable {G : Type u} [Group G]

/-- `U` is a set of elements closed under `p`, containing the powers of `t`, and closed under `rp`
away from them. Here `t = r⁻¹p`, `r³ = 1`. -/
structure Piece (t p r : G) (U : Set G) : Prop where
  rel : r * t = p
  r3 : r ^ 3 = 1
  notMem : p ∉ Subgroup.zpowers t
  hp : ∀ g ∈ U, g * p ∈ U
  ht : ∀ g ∈ Subgroup.zpowers t, g ∈ U
  hq : ∀ g ∈ U, g ∉ Subgroup.zpowers t → g * r * p ∈ U ∧ g * r * p ∉ Subgroup.zpowers t

lemma sign_odd {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {n : ℕ} (hn : Odd n) (h : σ ^ n = 1) :
    sign σ = 1 := by
  have h1 : (sign σ) ^ n = 1 := by rw [← map_pow, h, map_one]
  rcases Int.units_eq_one_or (sign σ) with h2 | h2
  · exact h2
  · rw [h2, hn.neg_one_pow] at h1; exact absurd h1 (by decide)

namespace Piece
variable [Fintype G] {t p r : G} {U : Set G} (H : Piece t p r U)
include H

/-- turn around a point -/
noncomputable def P : Perm U :=
  Equiv.ofBijective (fun g => ⟨g.1 * p, H.hp _ g.2⟩) <| Finite.injective_iff_bijective.1
    fun _ _ h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))

/-- turn around an `⟨a, c⟩`-coset, with the powers of `t` fixed -/
noncomputable def L : Perm U :=
  Equiv.ofBijective (fun g => if h : g.1 ∈ Subgroup.zpowers t then g else
      ⟨g.1 * r * p, (H.hq _ g.2 h).1⟩) <| Finite.injective_iff_bijective.1 fun x y h => by
    by_cases hx : x.1 ∈ Subgroup.zpowers t <;> by_cases hy : y.1 ∈ Subgroup.zpowers t <;>
      simp only [hx, hy, dite_true, dite_false] at h
    · exact h
    · have h' : x.1 = y.1 * r * p := congrArg Subtype.val h
      exact absurd (by rwa [← h']) (H.hq _ y.2 hy).2
    · have h' : x.1 * r * p = y.1 := congrArg Subtype.val h
      exact absurd (by rwa [h']) (H.hq _ x.2 hx).2
    · exact Subtype.ext (mul_right_cancel (mul_right_cancel (congrArg Subtype.val h)))

lemma P_val (g : U) : (H.P g).1 = g.1 * p := rfl
lemma L_in {g : U} (h : g.1 ∈ Subgroup.zpowers t) : H.L g = g := by
  simp only [L, Equiv.ofBijective_apply, h, dite_true]
lemma L_out {g : U} (h : g.1 ∉ Subgroup.zpowers t) : (H.L g).1 = g.1 * r * p := by
  simp only [L, Equiv.ofBijective_apply, h, dite_false]

lemma P_pow (n : ℕ) (g : U) : ((H.P ^ n) g).1 = g.1 * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, P_val, ih, pow_succ, mul_assoc]

lemma L_pow_in (n : ℕ) {g : U} (h : g.1 ∈ Subgroup.zpowers t) : (H.L ^ n) g = g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, H.L_in h]

lemma L_pow_out (n : ℕ) {g : U} (h : g.1 ∉ Subgroup.zpowers t) :
    ((H.L ^ n) g).1 = g.1 * (r * p) ^ n ∧ ((H.L ^ n) g).1 ∉ Subgroup.zpowers t := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, H.L_out ih.2]
    exact ⟨by rw [ih.1, pow_succ]; group, (H.hq _ (Subtype.coe_prop _) ih.2).2⟩

/-- turn around a triple; the boundary is one long cycle -/
noncomputable def T : Perm U := H.P⁻¹ * H.L

lemma T_val (g : U) : (H.T g).1 = (H.L g).1 * p⁻¹ := by
  have : (H.P (H.T g)).1 = (H.L g).1 := by simp [T]
  rw [P_val] at this
  rw [← this, mul_inv_cancel_right]
lemma T_in {g : U} (h : g.1 ∈ Subgroup.zpowers t) : (H.T g).1 = g.1 * p⁻¹ := by
  rw [T_val, H.L_in h]
lemma T_out {g : U} (h : g.1 ∉ Subgroup.zpowers t) : (H.T g).1 = g.1 * r := by
  rw [T_val, H.L_out h, mul_inv_cancel_right]

omit [Fintype G] in
lemma mem_of {x : G} (h : x ∈ Subgroup.zpowers t) : x * p⁻¹ ∉ Subgroup.zpowers t := fun h' =>
  H.notMem (by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ h') h)

omit [Fintype G] in
lemma r_eq : p⁻¹ * r = t⁻¹ := by rw [← H.rel]; group

/-- the starting point -/
def o : U := ⟨1, H.ht _ (Subgroup.one_mem _)⟩

/-- The long cycle runs through `t⁻ⁱ` and `t⁻ⁱp⁻¹`. -/
lemma T_iter (n : ℕ) : ((H.T ^ (2 * n)) H.o).1 = t⁻¹ ^ n ∧
    ((H.T ^ (2 * n + 1)) H.o).1 = t⁻¹ ^ n * p⁻¹ := by
  have ht : ∀ n : ℕ, t⁻¹ ^ n ∈ Subgroup.zpowers t := fun n =>
    Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers t)) n
  have key : ∀ n : ℕ, ((H.T ^ (2 * n)) H.o).1 = t⁻¹ ^ n →
      ((H.T ^ (2 * n + 1)) H.o).1 = t⁻¹ ^ n * p⁻¹ := fun n h => by
    rw [pow_succ', Perm.mul_apply, H.T_in (by rw [h]; exact ht n), h]
  induction n with
  | zero => exact ⟨by simp [o], key 0 (by simp [o])⟩
  | succ n ih =>
    have : ((H.T ^ (2 * (n + 1))) H.o).1 = t⁻¹ ^ (n + 1) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ', Perm.mul_apply,
        H.T_out (by rw [ih.2]; exact H.mem_of (ht n)), ih.2, mul_assoc, H.r_eq, pow_succ]
    exact ⟨this, key _ this⟩

lemma sameCycle {g : U} : H.T.SameCycle H.o g ↔
    g.1 ∈ Subgroup.zpowers t ∨ g.1 * p ∈ Subgroup.zpowers t := by
  have ht : ∀ n : ℕ, t⁻¹ ^ n ∈ Subgroup.zpowers t := fun n =>
    Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers t)) n
  have hx : ∀ x ∈ Subgroup.zpowers t, ∃ n : ℕ, t⁻¹ ^ n = x := fun x hx => by
    rw [← Subgroup.zpowers_inv] at hx
    exact (mem_powers_iff_mem_zpowers (x := t⁻¹)).2 hx
  constructor
  · intro h
    obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq''
    rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
    · left; rw [← hn, (H.T_iter i).1]; exact ht i
    · right; rw [← hn, (H.T_iter i).2, inv_mul_cancel_right]; exact ht i
  · rintro (h | h)
    · obtain ⟨n, hn⟩ := hx _ h
      exact ⟨(2 * n : ℕ), by rw [zpow_natCast]; exact Subtype.ext ((H.T_iter n).1.trans hn)⟩
    · obtain ⟨n, hn⟩ := hx _ h
      refine ⟨(2 * n + 1 : ℕ), ?_⟩
      rw [zpow_natCast]
      exact Subtype.ext ((H.T_iter n).2.trans (by rw [hn, mul_inv_cancel_right]))

lemma sign_T : sign H.T = -1 := by
  have h1 : H.T H.o ≠ H.o := fun h => by
    have h2 := H.T_in (g := H.o) (Subgroup.one_mem _)
    rw [h] at h2
    exact H.mem_of (Subgroup.one_mem _) (h2 ▸ Subgroup.one_mem _)
  have hc := isCycle_cycleOf H.T h1
  have he : Even (orderOf (H.T.cycleOf H.o)) := by
    have h2 := cycleOf_pow_apply_self H.T H.o (orderOf (H.T.cycleOf H.o))
    rw [pow_orderOf_eq_one, Perm.one_apply] at h2
    rcases Nat.even_or_odd' (orderOf (H.T.cycleOf H.o)) with ⟨i, hi | hi⟩
    · exact ⟨i, by omega⟩
    · exfalso
      rw [hi] at h2
      have h3 := (H.T_iter i).2
      rw [← h2] at h3
      exact H.mem_of (Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers t)) i)
        (h3 ▸ Subgroup.one_mem _)
  have h3 : sign (H.T.cycleOf H.o) = -1 := by
    rw [hc.sign, ← hc.orderOf, he.neg_one_pow]
  have h4 : ((H.T.cycleOf H.o)⁻¹ * H.T) ^ 3 = 1 := by
    set R := (H.T.cycleOf H.o)⁻¹ * H.T with hR
    have r1 : ∀ g, H.T.SameCycle H.o g → R g = g := fun g h => by
      rw [hR, Perm.mul_apply, Perm.inv_eq_iff_eq, cycleOf_apply, ite_eq_left h]
    have r2 : ∀ g, ¬ H.T.SameCycle H.o g → R g = H.T g := fun g h => by
      rw [hR, Perm.mul_apply, Perm.inv_eq_iff_eq, cycleOf_apply, ite_eq_right]
      rwa [sameCycle_apply_right]
    have r3 : ∀ g, ¬ H.T.SameCycle H.o g → (H.T g).1 = g.1 * r := fun g h =>
      H.T_out fun h' => h (H.sameCycle.2 (Or.inl h'))
    ext g
    by_cases h : H.T.SameCycle H.o g
    · simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, r1 g h, Perm.one_apply]
    · have h5 : ¬ H.T.SameCycle H.o (H.T g) := by rwa [sameCycle_apply_right]
      have h6 : ¬ H.T.SameCycle H.o (H.T (H.T g)) := by rwa [sameCycle_apply_right]
      simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, r2 g h, r2 _ h5, r2 _ h6,
        Perm.one_apply]
      rw [r3 _ h6, r3 _ h5, r3 _ h, mul_assoc, mul_assoc, ← mul_assoc r r r]
      have := H.r3
      rw [pow_succ, pow_two] at this
      rw [this, mul_one]
  have h5 := sign_odd (by decide) h4
  rw [map_mul, sign_inv, h3] at h5
  rw [← neg_eq_iff_eq_neg, ← h5, neg_one_mul]

/-- **The parity step, odd case**: the orders of `bc` and `ac` are not both odd. -/
theorem not_odd {m l : ℕ} (hm : Odd m) (hl : Odd l) (h1 : p ^ m = 1) (h2 : (r * p) ^ l = 1) :
    False := by
  have e1 : H.P ^ m = 1 := by ext g; rw [H.P_pow, h1, mul_one]; rfl
  have e2 : H.L ^ l = 1 := by
    ext g
    by_cases h : g.1 ∈ Subgroup.zpowers t
    · rw [H.L_pow_in _ h]; rfl
    · rw [(H.L_pow_out _ h).1, h2, mul_one]; rfl
  have := H.sign_T
  rw [T, map_mul, sign_inv, sign_odd hm e1, sign_odd hl e2] at this
  exact absurd this (by decide)

/-- **The parity step, even case**: outside the powers of `t` there is an even number of
elements. -/
theorem even_card {n : ℕ} (h1 : (r * p) ^ (2 * n) = 1) (h2 : (r * p) ^ n ≠ 1) :
    Even (U \ Subgroup.zpowers t).ncard := by
  have e1 : (H.L ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    ext g
    by_cases h : g.1 ∈ Subgroup.zpowers t
    · rw [H.L_pow_in _ h]; rfl
    · rw [(H.L_pow_out _ h).1, h1, mul_one]; rfl
  have e2 := two_dvd_card_support e1
  have e3 : ((H.L ^ n).support.image Subtype.val : Set G) = U \ Subgroup.zpowers t := by
    ext g
    simp only [Finset.coe_image, Set.mem_image, Perm.mem_support, Set.mem_sdiff,
      SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, fun h => hx (H.L_pow_in n h)⟩
    · rintro ⟨hg, h⟩
      refine ⟨⟨g, hg⟩, fun h' => h2 ?_, rfl⟩
      have := (H.L_pow_out n (g := ⟨g, hg⟩) h).1
      rw [h'] at this
      exact mul_left_cancel (a := g) (by rw [mul_one]; exact this.symm)
  rw [← e3, Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.val_injective]
  exact even_iff_two_dvd.2 e2

end Piece
end HardCase.Surface
