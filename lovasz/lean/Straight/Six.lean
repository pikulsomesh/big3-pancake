import Straight.Main
import Straight.Cosets

/-! An involution `a` and an element `x` of order 6 (`STRAIGHT.md`, Theorem 2). Hexagons are the
cosets of `⟨x⟩`, points the cosets of `D = ⟨a, x³⟩`. -/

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
lemma ne_alt (h2 : g ^ 2 ≠ 1) {a : G} (ha : a * a = 1) (s : ZMod 2) (x : G) : x * a ≠ alt g col s x :=
  fun h => by
    unfold alt at h
    split_ifs at h
    · exact h2 (by rw [pow_two, ← mul_left_cancel h, ha])
    · have := mul_left_cancel h
      exact h2 (by rw [pow_two, ← inv_inv g, ← this, ← mul_inv_rev, ha, inv_one])

end

/-- The hexagons of `a` and `g`. -/
noncomputable def hexes6 {a g : G} (a2 : a * a = 1) (a1 : a ≠ 1) (hg : orderOf g = 6)
    {col : G → ZMod 2} (hc : ∀ x, col (x * g) = col x + 1) : Hexes G where
  τ x := x * a
  α := alt g col 0
  β := alt g col 1
  ττ x := by rw [mul_assoc, a2, mul_one]
  αα := alt_alt hc 0
  ββ := alt_alt hc 1
  braid x := by
    have h6 : g ^ 6 = 1 := hg ▸ pow_orderOf_eq_one g
    exact (alt_three hc h6 0 x).trans (alt_three hc h6 1 x).symm
  τ_ne x h := a1 (by simpa using h)
  α_ne := alt_ne hc 0
  β_ne := alt_ne hc 1
  αβ_ne := alt_alt_ne hc (pow_ne_one_of_lt_orderOf (by decide) (by omega))
  o_ne x h := by
    have h6 : g ^ 6 = 1 := hg ▸ pow_orderOf_eq_one g
    rw [show alt g col 0 (alt g col 1 (alt g col 0 x)) = _ from alt_three hc h6 0 x] at h
    exact pow_ne_one_of_lt_orderOf (by decide) (by omega : 3 < orderOf g) (by simpa using h)
  τα_ne := ne_alt (pow_ne_one_of_lt_orderOf (by decide) (by omega)) a2 0
  τβ_ne := ne_alt (pow_ne_one_of_lt_orderOf (by decide) (by omega)) a2 1

section
variable {a g : G} (a2 : a * a = 1) (a1 : a ≠ 1) (hg : orderOf g = 6)
    {col : G → ZMod 2} (hc : ∀ x, col (x * g) = col x + 1)

lemma hexes6_o (x : G) : (hexes6 a2 a1 hg hc).o x = x * g ^ 3 :=
  alt_three hc (hg ▸ pow_orderOf_eq_one g) 0 x

/-- The points of `a, g`, if `D ∩ gDg⁻¹ = ⟨g³⟩` and no element of `gDg` is in `D`. -/
lemma ps6 [Fintype G] {D : Subgroup G} (hD : D = Subgroup.closure {a, g ^ 3})
    (hgen : Subgroup.closure {a, g} = ⊤)
    (h1 : ∀ d ∈ D, g⁻¹ * d * g ∈ D → d = 1 ∨ d = g ^ 3) (h2 : ∀ d ∈ D, g * d * g ∉ D) :
    PS (hexes6 a2 a1 hg hc) (fun x => (x : G ⧸ D)) (orderOf (a * g ^ 3)) := by
  have h6 : g ^ 6 = 1 := hg ▸ pow_orderOf_eq_one g
  have h33 : g ^ 3 * g ^ 3 = 1 := by rw [← pow_add, h6]
  have h31 : g ^ 3 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have ha : a ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have ho : g ^ 3 ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hg1 : g ∉ D := fun h => by
    rcases h1 g h (by simpa using h) with h | h
    · rw [h, orderOf_one] at hg; omega
    · refine pow_ne_one_of_lt_orderOf (x := g) (n := 2) (by decide) (by omega) ?_
      exact mul_left_cancel (a := g) (by rw [mul_one, ← pow_succ', ← h])
  have hg1' : g⁻¹ ∉ D := fun h => hg1 (by simpa using D.inv_mem h)
  have hg2 : g * g ∉ D := by simpa using h2 1 D.one_mem
  have hmk : ∀ (x : G) {d : G}, d ∈ D → ((x * d : G) : G ⧸ D) = x := fun x d hd =>
    QuotientGroup.mk_mul_of_mem x hd
  have hne : ∀ (s : ZMod 2) (x : G), ((alt g col s x : G) : G ⧸ D) ≠ x := fun s x h => by
    have := QuotientGroup.eq.1 h.symm
    unfold alt at this
    split_ifs at this <;> simp only [inv_mul_cancel_left] at this
    exacts [hg1 this, hg1' this]
  sorry
end

end Straight
