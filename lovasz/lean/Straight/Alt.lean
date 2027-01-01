import Straight.Cosets
import Mathlib.Tactic.Group

/-! The two matchings of the hexagons that are cosets of `⟨g⟩`, for `g` of order 6 (`STRAIGHT.md`,
Theorems 2 and 3). -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G]

/-- The two colours along the cosets of `⟨g⟩`, for `g` of even order. -/
lemma exists_col (g : G) (h : Even (orderOf g)) : ∃ col : G → ZMod 2, ∀ x, col (x * g) = col x + 1 := by
  have h1 : ∀ x : G, ∃ k : ℤ, g ^ k = (x : G ⧸ Subgroup.zpowers g).out⁻¹ * x := fun x =>
    Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
  choose k hk using h1
  refine ⟨fun x => (k x : ZMod 2), fun x => ?_⟩
  have h2 : ((x * g : G) : G ⧸ Subgroup.zpowers g) = x :=
    QuotientGroup.mk_mul_of_mem x (Subgroup.mem_zpowers g)
  have h3 : g ^ k (x * g) = g ^ (k x + 1) := by
    rw [hk, h2, zpow_add_one, hk, mul_assoc]
  have h4 : ((orderOf g : ℕ) : ℤ) ∣ k x + 1 - k (x * g) :=
    (zpow_eq_zpow_iff_modEq.1 h3).dvd
  have h5 : ((2 : ℕ) : ℤ) ∣ k x + 1 - k (x * g) :=
    (Int.natCast_dvd_natCast.2 h.two_dvd).trans h4
  have h6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h5
  push_cast at h6
  exact (sub_eq_zero.1 h6).symm

/-- The two matchings `s = 0, 1` of the hexagons: go forwards at colour `s` and backwards at the other
colour. -/
noncomputable def alt (g : G) (col : G → ZMod 2) (s : ZMod 2) (x : G) : G :=
  if col x = s then x * g else x * g⁻¹

lemma zmod_cases : ∀ x s : ZMod 2, x = s ∨ x = s + 1 := by decide
lemma zmod_ne : ∀ s : ZMod 2, s + 1 ≠ s := by decide
lemma zmod_two : ∀ s : ZMod 2, s + 1 + 1 = s := by decide

section
variable {g : G} {col : G → ZMod 2} (hc : ∀ x, col (x * g) = col x + 1)
include hc

lemma col_inv (x : G) : col (x * g⁻¹) = col x + 1 := by
  have := hc (x * g⁻¹)
  rw [inv_mul_cancel_right] at this
  rw [this, zmod_two]

lemma alt_col (s : ZMod 2) (x : G) : col (alt g col s x) = col x + 1 := by
  unfold alt; split_ifs
  exacts [hc x, col_inv hc x]

omit hc in
lemma alt_eq {s : ZMod 2} {x : G} (h : col x = s) : alt g col s x = x * g := ite_eq_left h

omit hc in
lemma alt_eq' {s : ZMod 2} {x : G} (h : col x = s + 1) : alt g col s x = x * g⁻¹ :=
  ite_eq_right fun h' => zmod_ne s (h.symm.trans h')

lemma alt_alt (s : ZMod 2) (x : G) : alt g col s (alt g col s x) = x := by
  have h := alt_col hc s x
  rcases zmod_cases (col x) s with hx | hx
  · rw [alt_eq' (by rw [h, hx]), alt_eq hx, mul_inv_cancel_right]
  · rw [alt_eq (by rw [h, hx, zmod_two]), alt_eq' hx, inv_mul_cancel_right]

lemma alt_three (h6 : g ^ 6 = 1) (s : ZMod 2) (x : G) :
    alt g col s (alt g col (s + 1) (alt g col s x)) = x * g ^ 3 := by
  have h3 : g⁻¹ ^ 3 = g ^ 3 := by
    rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, h6]
  have e : ∀ y : G, y * g * g * g = y * g ^ 3 := fun y => by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e' : ∀ y : G, y * g⁻¹ * g⁻¹ * g⁻¹ = y * g ^ 3 := fun y => by
    rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have k1 := alt_col hc s x
  have k2 := alt_col hc (s + 1) (alt g col s x)
  rw [k1, zmod_two] at k2
  rcases zmod_cases (col x) s with hx | hx
  · rw [alt_eq (k2.trans hx), alt_eq (by rw [k1, hx]), alt_eq hx, e]
  · rw [alt_eq' (k2.trans hx), alt_eq' (by rw [k1, hx]), alt_eq' hx, e']

lemma alt_ne (s : ZMod 2) (x : G) : alt g col s x ≠ x := fun h => by
  have := alt_col hc s x
  rw [h] at this
  exact zmod_ne _ this.symm

lemma alt_alt_ne (h2 : g ^ 2 ≠ 1) (x : G) : alt g col 0 x ≠ alt g col 1 x := fun h => by
  have h3 : g ≠ g⁻¹ := fun h => h2 (by rw [pow_two]; nth_rw 2 [h]; exact mul_inv_cancel g)
  rcases zmod_cases (col x) 0 with hx | hx
  · rw [alt_eq hx, alt_eq' (s := 1) (by rw [hx]; rfl)] at h
    exact h3 (mul_left_cancel h)
  · rw [alt_eq' hx, alt_eq (s := 1) (by rw [hx]; rfl)] at h
    exact h3 (mul_left_cancel h).symm

omit hc in
/-- The two matchings lead to the two neighbours on the hexagon. -/
lemma alt_or (x : G) : alt g col 0 x = x * g ∧ alt g col 1 x = x * g⁻¹ ∨
    alt g col 0 x = x * g⁻¹ ∧ alt g col 1 x = x * g := by
  rcases zmod_cases (col x) 0 with hx | hx
  · exact Or.inl ⟨alt_eq hx, alt_eq' (by rw [hx]; rfl)⟩
  · exact Or.inr ⟨alt_eq' hx, alt_eq (by rw [hx]; rfl)⟩

omit hc in
lemma pair_alt {M : Type*} (f : G → M) (x : G) :
    ({f (alt g col 0 x), f (alt g col 1 x)} : Finset M) = {f (x * g), f (x * g⁻¹)} := by
  rcases alt_or (g := g) (col := col) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact pair_comm _ _

omit hc in
lemma ne_alt (h2 : g ^ 2 ≠ 1) {a : G} (ha : a * a = 1) (s : ZMod 2) (x : G) : x * a ≠ alt g col s x :=
  fun h => by
    unfold alt at h
    split_ifs at h
    · exact h2 (by rw [pow_two, ← mul_left_cancel h, ha])
    · have := mul_left_cancel h
      exact h2 (by rw [pow_two, ← inv_inv g, ← this, ← mul_inv_rev, ha, inv_one])

/-! Cosets of a subgroup that contains `g³`. -/

variable {D : Subgroup G}

omit hc in
lemma alt_out (hg1 : g ∉ D) (s : ZMod 2) (x : G) :
    ((alt g col s x : G) : G ⧸ D) ≠ x := fun h => by
  have := QuotientGroup.eq.1 h.symm
  unfold alt at this
  split_ifs at this <;> simp only [inv_mul_cancel_left] at this
  exacts [hg1 this, hg1 (by simpa using D.inv_mem this)]

omit hc in
lemma alt_out2 (ho : g ^ 3 ∈ D) (hg1 : g ∉ D) (x : G) :
    ((alt g col 0 x : G) : G ⧸ D) ≠ (alt g col 1 x : G) := fun h => by
  have h3 : ((x * g⁻¹ : G) : G ⧸ D) = (x * g : G) := by
    rcases alt_or (g := g) (col := col) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h
    exacts [h.symm, h]
  have h4 := QuotientGroup.eq.1 h3
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h4
  refine hg1 ?_
  have : g = g ^ 3 * (g * g)⁻¹ := by group
  rw [this]; exact D.mul_mem ho (D.inv_mem h4)

omit hc in
lemma alt_closed {R : G → Prop} (r2 : ∀ x, R x → R (alt g col 0 x))
    (r3 : ∀ x, R x → R (alt g col 1 x)) (x : G) (hx : R x) : R (x * g) ∧ R (x * g⁻¹) := by
  have r2' := r2 x hx
  have r3' := r3 x hx
  rcases alt_or (g := g) (col := col) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at r2' <;>
    rw [h2] at r3'
  exacts [⟨r2', r3'⟩, ⟨r3', r2'⟩]

lemma alt_one (h1 : ∀ d ∈ D, g⁻¹ * d * g ∈ D → d = 1 ∨ d = g ^ 3) (h2 : ∀ d ∈ D, g * d * g ∉ D)
    (s : ZMod 2) {x y : G} (h : (x : G ⧸ D) = y)
    (h' : ((alt g col s x : G) : G ⧸ D) = (alt g col s y : G)) : x = y := by
  have c3 : ∀ x, col (x * g ^ 3) = col x + 1 := fun x => by
    have : x * g ^ 3 = x * g * g * g := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, hc, hc, hc, zmod_two]
  have hd := QuotientGroup.eq.1 h
  have hd' := QuotientGroup.eq.1 h'
  obtain ⟨d, rfl⟩ : ∃ d, y = x * d := ⟨x⁻¹ * y, (mul_inv_cancel_left _ _).symm⟩
  rw [inv_mul_cancel_left] at hd
  -- elements of the same colour
  have key : col (x * d) = col x → (d = 1 ∨ d = g ^ 3) → x = x * d := by
    rintro h5 (rfl | rfl)
    · rw [mul_one]
    · rw [c3] at h5; exact absurd h5 (zmod_ne _)
  rcases zmod_cases (col x) s with hx | hx <;> rcases zmod_cases (col (x * d)) s with hy | hy
  · rw [alt_eq hx, alt_eq hy] at hd'
    refine key (hy.trans hx.symm) (h1 d hd ?_)
    convert hd' using 1; group
  · rw [alt_eq hx, alt_eq' hy] at hd'
    refine absurd ?_ (h2 _ hd')
    convert hd using 1; group
  · rw [alt_eq' hx, alt_eq hy] at hd'
    refine absurd ?_ (h2 d hd)
    convert hd' using 1; group
  · rw [alt_eq' hx, alt_eq' hy] at hd'
    refine key (hy.trans hx.symm) ?_
    have h5 : (x * g⁻¹)⁻¹ * (x * d * g⁻¹) = g * d * g⁻¹ := by group
    rw [h5] at hd'
    have h6 : d = g⁻¹ * (g * d * g⁻¹) * g := by group
    rcases h1 _ hd' (by rw [← h6]; exact hd) with h7 | h7
    · left; rw [h6, h7]; group
    · right; rw [h6, h7]; group

end

/-- The edges of a Cayley graph. -/
lemma adj_mul {A : Set G} (h1 : (1 : G) ∉ A) {y : G} (hy : y ∈ A) (x : G) :
    (mulCayley A).Adj x (x * y) :=
  (mulCayley_adj' _ _ _).2 ⟨fun h => h1 (by
    have h3 : y = 1 := by simpa using h
    exact h3 ▸ hy), y, hy, Or.inl rfl⟩

lemma adj_alt {A : Set G} (h1 : (1 : G) ∉ A) {g : G} (hg : g ∈ A) (col : G → ZMod 2) (s : ZMod 2)
    (x : G) : (mulCayley A).Adj x (alt g col s x) := by
  unfold alt; split_ifs
  · exact adj_mul h1 hg x
  · have := (adj_mul h1 hg (x * g⁻¹)).symm
    rwa [inv_mul_cancel_right] at this

end Straight
