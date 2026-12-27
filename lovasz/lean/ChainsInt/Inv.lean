import ChainsInt.Exact

/-! The elements which fix an integer function with sum 1 on every line: their index, and the end of the
argument for pure chains. -/

namespace ChainsInt

set_option linter.unusedSectionVars false

open Finset Dense DenseSharp

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ} {G : Type*} [Group G] [Fintype G] [MulAction G P] [MulAction G L]

/-- the group of the elements which fix `F` -/
def inv (G : Type*) [Group G] [MulAction G P] (F : P → ℤ) : Subgroup G where
  carrier := {g | ∀ p, F (g • p) = F p}
  one_mem' := fun p => by rw [one_smul]
  mul_mem' := fun {g h} hg hh p => by rw [mul_smul, hg, hh]
  inv_mem' := fun {g} hg p => by
    have := hg (g⁻¹ • p)
    rw [smul_inv_smul] at this
    exact this.symm

lemma mem_inv {F : P → ℤ} {g : G} : g ∈ inv G F ↔ ∀ p, F (g • p) = F p := Iff.rfl

lemma three_smul {F : P → ℤ} (h : Three F) (g : G) : Three fun p => F (g • p) := fun p => h (g • p)

lemma neg_smul_card (F : P → ℤ) (g : G) : (neg fun p => F (g • p)).card = (neg F).card :=
  card_equiv (MulAction.toPerm g) fun p => by simp [neg]

/-- An invariant nonempty set of points is a large part of all points. -/
lemma orbit_points [MulAction.IsPretransitive G P] (H : Subgroup G) (B : Finset P)
    (hB : ∀ h ∈ H, ∀ p ∈ B, h • p ∈ B) (hne : B.Nonempty) : Fintype.card P ≤ H.index * B.card := by
  obtain ⟨p, hp⟩ := hne
  exact Lines.orbit_large H B hB hp

/-- The values `-1` of a function fixed by a large group are none or many. -/
lemma neg_orbit [MulAction.IsPretransitive G P] (F : P → ℤ) (hne : (neg F).Nonempty) :
    Fintype.card P ≤ (inv G F).index * (neg F).card :=
  orbit_points (inv G F) (neg F) (fun h hh p hp => by
    have := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, by rw [hh p, this]⟩) hne

variable (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)
include hG

lemma exact1_smul {F : P → ℤ} (h : Exact1 pts F) (g : G) : Exact1 pts fun p => F (g • p) :=
  fun l => by rw [← sum_smul_line hG]; exact h _

/-- **The index.** The elements which fix `F` form a subgroup of index at most 3649. -/
theorem index_le (A : Lines pts m) (hm : 0 < m) (hv0 : 2 * m ≤ Fintype.card P)
    (hv : 1000 * Fintype.card P ≤ 9005 * m) {F : P → ℤ} (h3 : Three F) (hF : Exact1 pts F)
    (he : 300 * (neg F).card ≤ m) : (inv G F).index ≤ 3649 := by
  classical
  have e := Fintype.equivFin (G ⧸ inv G F)
  have h1 := few_fun A hm hv0 hv he (fun i p => F ((e.symm i).out⁻¹ • p))
    (fun i => three_smul h3 _) (fun i => exact1_smul hG hF _) (fun i => neg_smul_card F _)
    fun i j hij => by
      refine e.symm.injective ?_
      rw [← (e.symm i).out_eq', ← (e.symm j).out_eq']
      refine QuotientGroup.eq.2 fun p => ?_
      have h2 := congrFun hij ((e.symm j).out • p)
      simp only [inv_smul_smul] at h2
      rw [mul_smul, h2]
  rwa [← Nat.card_eq_fintype_card] at h1

/-- **No value `-1`**, if there are few of them. -/
theorem neg_empty [MulAction.IsPretransitive G P] (A : Lines pts m) (hm : 0 < m)
    (hv : 1000 * Fintype.card P ≤ 9005 * m) {F : P → ℤ} (h3 : Three F) (hF : Exact1 pts F)
    (he : 610 * (neg F).card ≤ m) : neg F = ∅ := by
  by_contra hne
  have hne := nonempty_iff_ne_empty.2 hne
  have h1 := neg_many A hm h3 hF hne
  have h2 := index_le hG A hm (by omega) hv h3 hF (by omega)
  have h4 := (neg_orbit (G := G) F hne).trans (Nat.mul_le_mul_right _ h2)
  omega

omit hG [Fintype G] in
/-- the values `-1` are exceptional -/
lemma neg_le_exc (F : P → ℤ) (Z : Finset P) : (neg F).card ≤ (exc F Z).card :=
  card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, by
    rw [(mem_filter.1 hp).2]; rcases ind_cases Z p with h | h <;> rw [h] <;> norm_num⟩

omit hG [Fintype G] in
/-- A point with more lines avoiding `Z` elsewhere than there are exceptional points has value 1. -/
lemma one_of_lines (A : Lines pts m) {F : P → ℤ} (hF : Exact1 pts F) {Z : Finset P} {p : P}
    (hp : (exc F Z).card <
      (univ.filter fun l => p ∈ pts l ∧ ∀ q ∈ pts l, q ≠ p → q ∉ Z).card) : F p = 1 := by
  obtain ⟨l, hl, h1⟩ : ∃ l, p ∈ pts l ∧ ∀ q ∈ pts l, q ≠ p → F q = 0 := by
    by_contra! hcon
    refine absurd hp (not_lt.2 ?_)
    have h2 : ∀ l ∈ univ.filter fun l => p ∈ pts l ∧ ∀ q ∈ pts l, q ≠ p → q ∉ Z,
        ∃ q, q ∈ pts l ∧ q ≠ p ∧ q ∈ exc F Z := fun l hl => by
      obtain ⟨-, h3, h4⟩ := mem_filter.1 hl
      obtain ⟨q, h5, h6, h7⟩ := hcon l h3
      exact ⟨q, h5, h6, mem_filter.2 ⟨mem_univ _, by rwa [ind, ite_eq_right (h4 q h5 h6)]⟩⟩
    have : Nonempty P := ⟨p⟩
    choose! f hf1 hf2 hf3 using h2
    refine card_le_card_of_injOn f (fun l hl => hf3 l hl) fun l hl l' hl' he => ?_
    exact A.two (hf2 l hl).symm (mem_filter.1 hl).2.1 (hf1 l hl) (mem_filter.1 hl').2.1
      (he ▸ hf1 l' hl')
  have h2 := hF l
  rwa [sum_eq_single_of_mem p hl h1] at h2

/-- **The end for pure chains.** Let the error of `Z` be at most `m² / 1855` and `v ≤ 9.005 m`. Then no
two points of one line are each on more than `m / 610` lines whose other points are outside `Z`. -/
theorem no_two_thin [MulAction.IsPretransitive G L] [MulAction.IsPretransitive G P]
    (A : Lines pts m) (hm : 0 < m) (hv : 1000 * Fintype.card P ≤ 9005 * m) (Z : Finset P)
    (hZ : 1855 * err pts Z ≤ m * m) {l₀ : L} {p q : P} (hpq : p ≠ q) (hpl : p ∈ pts l₀)
    (hql : q ∈ pts l₀)
    (hp : m < 610 * (univ.filter fun l => p ∈ pts l ∧ ∀ s ∈ pts l, s ≠ p → s ∉ Z).card)
    (hq : m < 610 * (univ.filter fun l => q ∈ pts l ∧ ∀ s ∈ pts l, s ≠ q → s ∉ Z).card) :
    False := by
  have h0 := err_nonneg (pts := pts) Z
  obtain ⟨F, h3, hF, h1⟩ := lemmaF hG A hm Z (by linarith)
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have he : 610 * (exc F Z).card ≤ m := by
    have h2 : (m : ℤ) * (76 * 1855 * (exc F Z).card) ≤ m * (231 * m) := by nlinarith
    have h4 := le_of_mul_le_mul_left h2 hm'
    omega
  have h4 := neg_empty hG A hm hv h3 hF ((Nat.mul_le_mul_left _ (neg_le_exc F Z)).trans he)
  have h5 := one_of_lines A hF (p := p) (Z := Z) (by omega)
  have h6 := one_of_lines A hF (p := q) (Z := Z) (by omega)
  have h7 := hF l₀
  have hq' : q ∈ (pts l₀).erase p := mem_erase.2 ⟨hpq.symm, hql⟩
  rw [← add_sum_erase _ _ hpl, ← add_sum_erase _ _ hq', h5, h6] at h7
  have h8 : 0 ≤ ∑ x ∈ ((pts l₀).erase p).erase q, F x := sum_nonneg fun x _ => by
    rcases h3 x with h | h | h
    · have : x ∈ neg F := mem_filter.2 ⟨mem_univ _, h⟩
      rw [h4] at this; simp at this
    · omega
    · omega
  omega

/-- The same with a set of lines at each of the two points. -/
theorem no_two_thin' [MulAction.IsPretransitive G L] [MulAction.IsPretransitive G P]
    (A : Lines pts m) (hm : 0 < m) (hv : 1000 * Fintype.card P ≤ 9005 * m) (Z : Finset P)
    (hZ : 1855 * err pts Z ≤ m * m) {l₀ : L} {p q : P} (hpq : p ≠ q) (hpl : p ∈ pts l₀)
    (hql : q ∈ pts l₀) {S S' : Finset L}
    (hS : ∀ l ∈ S, p ∈ pts l ∧ ∀ s ∈ pts l, s ≠ p → s ∉ Z)
    (hS' : ∀ l ∈ S', q ∈ pts l ∧ ∀ s ∈ pts l, s ≠ q → s ∉ Z)
    (h1 : m < 610 * S.card) (h2 : m < 610 * S'.card) : False :=
  no_two_thin hG A hm hv Z hZ hpq hpl hql
    (h1.trans_le (Nat.mul_le_mul_left _ (card_le_card fun l hl =>
      mem_filter.2 ⟨mem_univ _, hS l hl⟩)))
    (h2.trans_le (Nat.mul_le_mul_left _ (card_le_card fun l hl =>
      mem_filter.2 ⟨mem_univ _, hS' l hl⟩)))

end ChainsInt
