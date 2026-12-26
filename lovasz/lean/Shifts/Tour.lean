import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic

/-!
# Tours of orbits, and inserting one tour into another

A group `G` acts on a finite set `V`. A tour of `A ⊆ V` is a cyclic order of `A` in which each step
is made by an element of `S ∩ H`. It is stored as a permutation that fixes everything outside `A`.
-/

open Equiv

namespace Shifts

variable {G V : Type*} [Group G] [MulAction G V]

/-- A cyclic order of `A` whose steps are made by elements of `S ∩ H`. -/
structure Tour (S : Set G) (H : Subgroup G) (A : Set V) (σ : Perm V) : Prop where
  out : ∀ x, x ∉ A → σ x = x
  arc : ∀ x ∈ A, ∃ r ∈ S, r ∈ H ∧ σ x = r • x
  one : ∀ x ∈ A, ∀ y, y ∈ A ↔ σ.SameCycle x y

variable {S : Set G} {H H' : Subgroup G} {A B U : Set V} {σ ν : Perm V}

lemma Tour.mem (h : Tour S H A σ) {x : V} (hx : x ∈ A) : σ x ∈ A :=
  (h.one x hx _).2 (Perm.sameCycle_apply_right.2 (.refl _ _))

lemma Tour.mem_inv (h : Tour S H A σ) {x : V} (hx : x ∈ A) : σ⁻¹ x ∈ A :=
  (h.one x hx _).2 (Perm.sameCycle_symm_apply_right.2 (.refl _ _))

lemma Tour.mono (h : Tour S H A σ) (hH : H ≤ H') : Tour S H' A σ :=
  ⟨h.out, fun x hx => by obtain ⟨r, h1, h2, h3⟩ := h.arc x hx; exact ⟨r, h1, hH h2, h3⟩, h.one⟩

lemma Tour.inv (hS : ∀ s ∈ S, s⁻¹ ∈ S) (h : Tour S H A σ) : Tour S H A σ⁻¹ := by
  refine ⟨fun x hx => by rw [Perm.inv_eq_iff_eq, h.out x hx], fun x hx => ?_, fun x hx y => ?_⟩
  · obtain ⟨r, h1, h2, h3⟩ := h.arc _ (h.mem_inv hx)
    refine ⟨r⁻¹, hS r h1, H.inv_mem h2, ?_⟩
    rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at h3
    rw [eq_inv_smul_iff, ← h3]
  · rw [h.one x hx, Perm.sameCycle_inv]

/-- The orbit of one element of `S`. -/
lemma tour_zpowers [Finite V] {r : G} (hr : r ∈ S) (x : V) :
    ∃ σ : Perm V, Tour S (Subgroup.zpowers r) (MulAction.orbit (Subgroup.zpowers r) x) σ ∧
      σ x = r • x := by
  classical
  let f : Perm V := MulAction.toPerm r
  have hf : ∀ i : ℤ, ∀ y, (f ^ i) y = r ^ i • y := fun i y => by
    have : f ^ i = MulAction.toPermHom G V (r ^ i) := by rw [map_zpow]; rfl
    rw [this]; rfl
  have horb : ∀ y, y ∈ MulAction.orbit (Subgroup.zpowers r) x ↔ f.SameCycle x y := by
    intro y
    constructor
    · rintro ⟨⟨_, i, rfl⟩, rfl⟩; exact ⟨i, hf i x⟩
    · rintro ⟨i, hi⟩; exact ⟨⟨r ^ i, i, rfl⟩, by rw [← hi, hf]; rfl⟩
  refine ⟨f.cycleOf x, ⟨fun y hy => ?_, fun y hy => ?_, fun y hy z => ?_⟩, ?_⟩
  · exact Perm.cycleOf_apply_of_not_sameCycle fun h => hy ((horb y).2 h)
  · refine ⟨r, hr, Subgroup.mem_zpowers r, ?_⟩
    rw [Perm.SameCycle.cycleOf_apply ((horb y).1 hy)]; rfl
  · have key : ∀ i : ℤ, ∀ w, f.SameCycle x w → ((f.cycleOf x) ^ i) w = (f ^ i) w := by
      intro i w hw
      rw [hw.cycleOf_eq, Perm.cycleOf_zpow_apply_self]
    have hy' := (horb y).1 hy
    rw [horb]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := hy'.symm.trans hz
      exact ⟨i, by rw [key i y hy', hi]⟩
    · rintro ⟨i, hi⟩
      exact hy'.trans ⟨i, by rw [← key i y hy', hi]⟩
  · rw [Perm.cycleOf_apply_self]; rfl

/-- **Insertion.** The tour `ν` of `B` is put between `e` and `σ e`. -/
lemma Tour.insert [Finite V] (hσ : Tour S H U σ) (hν : Tour S H B ν) (hd : ∀ z ∈ B, z ∉ U)
    {e b : V} (he : e ∈ U) (hb : b ∈ B) (h1 : ∃ t ∈ S, t ∈ H ∧ ν b = t • e)
    (h2 : ∃ t ∈ S, t ∈ H ∧ σ e = t • b) :
    ∃ σ', Tour S H (U ∪ B) σ' ∧ σ' e = ν b ∧ σ' b = σ e ∧ (∀ z ∈ U, z ≠ e → σ' z = σ z) ∧
      ∀ z ∈ B, z ≠ b → σ' z = ν z := by
  classical
  have hne : e ≠ b := fun h => hd b hb (h ▸ he)
  let ρ : Perm V := σ * ν * swap e b
  have e1 : ρ e = ν b := by
    simp only [ρ, Perm.mul_apply, swap_apply_left]; exact hσ.out _ (hd _ (hν.mem hb))
  have e2 : ρ b = σ e := by
    simp only [ρ, Perm.mul_apply, swap_apply_right]; rw [hν.out e fun h => hd e h he]
  have e3 : ∀ z ∈ U, z ≠ e → ρ z = σ z := by
    intro z hz hze
    have : z ≠ b := fun h => hd b hb (h ▸ hz)
    simp only [ρ, Perm.mul_apply, swap_apply_of_ne_of_ne hze this]
    rw [hν.out z fun h => hd z h hz]
  have e4 : ∀ z ∈ B, z ≠ b → ρ z = ν z := by
    intro z hz hzb
    have : z ≠ e := fun h => hd z hz (h ▸ he)
    simp only [ρ, Perm.mul_apply, swap_apply_of_ne_of_ne this hzb]
    exact hσ.out _ (hd _ (hν.mem hz))
  have hout : ∀ z, z ∉ U ∪ B → ρ z = z := by
    intro z hz
    have h1 : z ∉ U := fun h => hz (Or.inl h)
    have h2 : z ∉ B := fun h => hz (Or.inr h)
    simp only [ρ, Perm.mul_apply,
      swap_apply_of_ne_of_ne (fun h : z = e => h1 (h ▸ he)) (fun h : z = b => h2 (h ▸ hb))]
    rw [hν.out z h2, hσ.out z h1]
  -- walking along `σ` from `σ e` stays on the cycle of `σ e` until it reaches `e`
  have walk : ∀ {C : Set V} {τ : Perm V} {c : V}, Tour S H C τ → c ∈ C →
      (∀ z ∈ C, z ≠ c → ρ z = τ z) → ∀ z ∈ C, ρ.SameCycle z c := by
    intro C τ c hτ hc hag z hz
    obtain ⟨i, hi⟩ := ((hτ.one z hz c).1 hc).exists_nat_pow_eq
    induction i generalizing z with
    | zero => rw [show z = c from hi]
    | succ i ih =>
      by_cases hzc : z = c
      · rw [hzc]
      · have := ih (τ z) (hτ.mem hz) (by rw [← hi, pow_succ, Perm.mul_apply])
        rw [← hag z hz hzc] at this
        exact Perm.sameCycle_apply_left.1 this
  have wU := walk hσ he e3
  have wB := walk hν hb e4
  have heb : ρ.SameCycle b e := by
    have := wU _ (hσ.mem he)
    rw [← e2] at this
    exact Perm.sameCycle_apply_left.1 this
  have hall : ∀ z ∈ U ∪ B, ρ.SameCycle z e := by
    rintro z (hz | hz)
    · exact wU z hz
    · exact (wB z hz).trans heb
  refine ⟨ρ, ⟨hout, ?_, ?_⟩, e1, e2, e3, e4⟩
  · rintro z (hz | hz)
    · by_cases h : z = e
      · rw [h, e1]; exact h1
      · rw [e3 z hz h]; exact hσ.arc z hz
    · by_cases h : z = b
      · rw [h, e2]; exact h2
      · rw [e4 z hz h]; exact hν.arc z hz
  · intro z hz y
    refine ⟨fun hy => (hall z hz).trans (hall y hy).symm, fun hzy => ?_⟩
    by_contra hy
    obtain ⟨i, hi⟩ := hzy.symm
    rw [Function.IsFixedPt.perm_zpow (hout y hy) i] at hi
    exact hy (hi ▸ hz)

end Shifts
