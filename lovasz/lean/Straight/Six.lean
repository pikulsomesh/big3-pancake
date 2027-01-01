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
  have c3 : ∀ x, col (x * g ^ 3) = col x + 1 := fun x => by
    have : x * g ^ 3 = x * g * g * g := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, hc, hc, hc, zmod_two]
  refine ⟨fun x => hmk x ha, fun x => ?_, hne 0, hne 1, fun x h => ?_, fun x y h h' => ?_,
    fun q => ?_, fun f q k1 k2 x y hx hy => ?_, fun R hR p q hp => ?_⟩
  · rw [hexes6_o]; exact hmk x ho
  · have h3 : ((x * g⁻¹ : G) : G ⧸ D) = (x * g : G) := by
      change ((alt g col 0 x : G) : G ⧸ D) = (alt g col 1 x : G) at h
      rcases alt_or (g := g) (col := col) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at h
      exacts [h.symm, h]
    have h4 := QuotientGroup.eq.1 h3
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h4
    exact hg2 h4
  · change ((alt g col 0 x : G) : G ⧸ D) = (alt g col 0 y : G) at h'
    have hd := QuotientGroup.eq.1 h
    have hd' := QuotientGroup.eq.1 h'
    obtain ⟨d, rfl⟩ : ∃ d, y = x * d := ⟨x⁻¹ * y, (mul_inv_cancel_left _ _).symm⟩
    rw [inv_mul_cancel_left] at hd
    -- elements of the same colour
    have key : col (x * d) = col x → (d = 1 ∨ d = g ^ 3) → x = x * d := by
      rintro h5 (rfl | rfl)
      · rw [mul_one]
      · rw [c3] at h5; exact absurd h5 (zmod_ne _)
    rcases zmod_cases (col x) 0 with hx | hx <;> rcases zmod_cases (col (x * d)) 0 with hy | hy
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
  · rw [card_coset, hD, card_two a2 h33 a1 h31]
  · refine const_coset hD f q (fun x hx y hy => ?_) x y hx hy
    rcases hy with rfl | rfl
    · exact k1 x hx
    · rw [← hexes6_o a2 a1 hg hc]; exact k2 x hx
  · refine con_of (Z := hexes6 a2 a1 hg hc) (fun x => hmk x ha)
      (fun x => by rw [hexes6_o]; exact hmk x ho) QuotientGroup.mk_surjective
      (fun R r1 r2 r3 x y => ?_) R hR p q hp
    have hs : ∀ x, R x → R (x * g) ∧ R (x * g⁻¹) := by
      intro x hx
      have r2' := r2 x hx
      have r3' := r3 x hx
      change R (alt g col 0 x) at r2'
      change R (alt g col 1 x) at r3'
      rcases alt_or (g := g) (col := col) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at r2' <;>
        rw [h2] at r3'
      exacts [⟨r2', r3'⟩, ⟨r3', r2'⟩]
    refine conn_of_gen hgen R ?_ ?_ x y
    · rintro x y (rfl | rfl) hx
      exacts [r1 x hx, (hs x hx).1]
    · rintro x y (rfl | rfl) hx
      · rw [inv_eq_of_mul_eq_one_left a2]; exact r1 x hx
      · exact (hs x hx).2

/-- Left multiplication. Where the colours differ, it exchanges the two matchings. -/
lemma symm6 [Fintype G] (D : Subgroup G) (n : ℕ) :
    Symm (hexes6 a2 a1 hg hc) (fun x => (x : G ⧸ D)) (fun _ => True) n G where
  act γ := ⟨Equiv.mulLeft γ, fun x => by
    have hm : ∀ z : G, ((γ * z : G) : G ⧸ D) = γ • (z : G ⧸ D) := fun _ => rfl
    change ({((γ * x : G) : G ⧸ D), ((alt g col 0 (γ * x) : G) : G ⧸ D),
      ((alt g col 1 (γ * x) : G) : G ⧸ D)} : Finset (G ⧸ D)) =
      ({(x : G ⧸ D), ((alt g col 0 x : G) : G ⧸ D), ((alt g col 1 x : G) : G ⧸ D)} :
        Finset (G ⧸ D)).image (γ • ·)
    simp only [image_insert, image_singleton, ← hm]
    congr 1
    rw [pair_alt (fun z : G => ((z : G) : G ⧸ D)), pair_alt (fun z : G => ((γ * z : G) : G ⧸ D)),
      mul_assoc, mul_assoc]⟩
  trans x y _ := by
    have h : ∀ z : G, (y * x⁻¹) • ((x * z : G) : G ⧸ D) = ((y * z : G) : G ⧸ D) := fun z => by
      change ((y * x⁻¹ * (x * z) : G) : G ⧸ D) = _
      congr 1; group
    have h1 : (y * x⁻¹) • (x : G ⧸ D) = (y : G ⧸ D) := by
      have := h 1; rwa [mul_one, mul_one] at this
    refine ⟨y * x⁻¹, h1, ?_⟩
    change ((y * x⁻¹) • ((alt g col 0 x : G) : G ⧸ D) = (alt g col 0 y : G) ∧
      (y * x⁻¹) • ((alt g col 1 x : G) : G ⧸ D) = (alt g col 1 y : G)) ∨
      ((y * x⁻¹) • ((alt g col 0 x : G) : G ⧸ D) = (alt g col 1 y : G) ∧
      (y * x⁻¹) • ((alt g col 1 x : G) : G ⧸ D) = (alt g col 0 y : G))
    rcases alt_or (g := g) (col := col) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases alt_or (g := g) (col := col) y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4]
    exacts [Or.inl ⟨h _, h _⟩, Or.inr ⟨h _, h _⟩, Or.inr ⟨h _, h _⟩, Or.inl ⟨h _, h _⟩]
  crα _ := Iff.rfl
  crβ _ := Iff.rfl
  kind := Or.inl fun _ => trivial

end

/-- **Theorem 2, first part** of `STRAIGHT.md`. A finite group is generated by an involution `a` and an
element `g` of order 6. Let `D = ⟨a, g³⟩`. Suppose that `g⁻¹dg` is in `D` only for `d = 1` and
`d = g³`, and `gdg` is never in `D`, for `d` in `D`. If `|ag³|` is even and at least 6, or if `D` has
odd index, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_six [Fintype G] [DecidableEq G] (a g : G) (ha : orderOf a = 2)
    (hg : orderOf g = 6) (hgen : Subgroup.closure {a, g} = ⊤)
    (h1 : ∀ d ∈ Subgroup.closure {a, g ^ 3}, g⁻¹ * d * g ∈ Subgroup.closure {a, g ^ 3} →
      d = 1 ∨ d = g ^ 3)
    (h2 : ∀ d ∈ Subgroup.closure {a, g ^ 3}, g * d * g ∉ Subgroup.closure {a, g ^ 3})
    (hn : Odd (Subgroup.closure {a, g ^ 3}).index ∨
      6 ≤ orderOf (a * g ^ 3) ∧ Even (orderOf (a * g ^ 3))) :
    ∃ v, ∃ w : (mulCayley ({a, g} : Set G)).Walk v v, w.IsHamiltonianCycle := by
  have a1 : a ≠ 1 := fun h => by rw [h, orderOf_one] at ha; omega
  have a2 : a * a = 1 := by rw [← pow_two, ← ha]; exact pow_orderOf_eq_one a
  have g1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  obtain ⟨col, hc⟩ := exists_col g (by rw [hg]; decide)
  have H := ps6 a2 a1 hg hc rfl hgen h1 h2
  have hadj : ∀ x, ∀ y ∈ ({a, g} : Set G), (mulCayley ({a, g} : Set G)).Adj x (x * y) := by
    intro x y hy
    refine (mulCayley_adj' _ _ _).2 ⟨fun h => ?_, y, hy, Or.inl rfl⟩
    have h3 : y = 1 := by simpa using h
    rcases hy with rfl | rfl
    exacts [a1 h3, g1 h3]
  have hadj' : ∀ s x, (mulCayley ({a, g} : Set G)).Adj x (alt g col s x) := by
    intro s x
    unfold alt; split_ifs
    · exact hadj x g (by simp)
    · have := (hadj (x * g⁻¹) g (by simp)).symm
      rwa [inv_mul_cancel_right] at this
  have h := H.cycle (symm6 a2 a1 hg hc _ _) (hn.imp_left fun h => by
    rwa [← Nat.card_eq_fintype_card]) (mulCayley ({a, g} : Set G))
    (fun x => hadj x a (by simp)) (hadj' 0) (hadj' 1) 1
  obtain ⟨p, hp⟩ := h
  exact ⟨1, p, by convert hp⟩

end Straight
