import Straight.Odd
import Straight.SixSix

/-! Bipartite cubic graphs made from a group `K` with an element `u` of order 3 and a second element
`r` (`STRAIGHT.md`, Theorem 6). The vertices are `K × {0, 1}`, and `(x, 0)` is joined to `(xu, 1)`,
`(xu⁻¹, 1)` and `(xr, 1)`. Such graphs are called Haar graphs of `K`; they need not be
vertex-transitive. Points are the cosets of `⟨r⟩`. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {K : Type u} [Group K] {u r : K}

/-- The neighbour of a vertex along the edge with label `g`. -/
def hstep (g : K) (x : K × Bool) : K × Bool := (x.1 * bif x.2 then g⁻¹ else g, !x.2)

lemma hstep_hstep (g : K) (x : K × Bool) : hstep g (hstep g x) = x := by
  obtain ⟨x, _ | _⟩ := x <;> simp [hstep, mul_assoc]

lemma hstep_ne (g : K) (x : K × Bool) : hstep g x ≠ x := fun h =>
  Bool.not_ne_self x.2 (congrArg Prod.snd h)

lemma hstep_inj {g g' : K} (h : g ≠ g') (x : K × Bool) : hstep g x ≠ hstep g' x := by
  obtain ⟨x, _ | _⟩ := x <;> simpa [hstep] using h

/-- Three steps around a hexagon lead to the other copy of the same element. -/
lemma hstep_three (h3 : u ^ 3 = 1) (x : K × Bool) :
    hstep u⁻¹ (hstep u (hstep u⁻¹ x)) = (x.1, !x.2) ∧ hstep u (hstep u⁻¹ (hstep u x)) = (x.1, !x.2) := by
  have h : u * (u * u) = 1 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have h' : u⁻¹ * (u⁻¹ * u⁻¹) = 1 := by
    rw [← mul_inv_rev, ← mul_inv_rev, mul_assoc, h, inv_one]
  obtain ⟨x, _ | _⟩ := x <;> simp [hstep, mul_assoc, h, h']

/-- The hexagons. -/
def hexesH (h3 : u ^ 3 = 1) (hu : u⁻¹ ≠ u) (h1 : r ≠ u⁻¹) (h2 : r ≠ u) : Hexes (K × Bool) where
  τ := hstep r
  α := hstep u⁻¹
  β := hstep u
  ττ := hstep_hstep r
  αα := hstep_hstep u⁻¹
  ββ := hstep_hstep u
  braid x := (hstep_three h3 x).1.trans (hstep_three h3 x).2.symm
  τ_ne := hstep_ne r
  α_ne := hstep_ne u⁻¹
  β_ne := hstep_ne u
  αβ_ne := hstep_inj hu
  o_ne x h := Bool.not_ne_self x.2 (congrArg Prod.snd ((hstep_three h3 x).1.symm.trans h))
  τα_ne := hstep_inj h1
  τβ_ne := hstep_inj h2

section
variable (h3 : u ^ 3 = 1) (hu : u⁻¹ ≠ u) (h1 : r ≠ u⁻¹) (h2 : r ≠ u)

lemma hexesH_o (x : K × Bool) : (hexesH h3 hu h1 h2).o x = (x.1, !x.2) := (hstep_three h3 x).1

/-- The point of a neighbour. -/
lemma pt_hstep {D : Subgroup K} (g : K) (x : K × Bool) :
    (((hstep g x).1 : K) : K ⧸ D) = ((x.1 * bif x.2 then g⁻¹ else g : K) : K ⧸ D) := rfl

/-- The points, if `u` is not a power of `r`. -/
lemma circlesH [Fintype K] (hgen : Subgroup.closure {u, r} = ⊤) (hr : u ∉ Subgroup.zpowers r) :
    Circles (hexesH h3 hu h1 h2) (fun x => (x.1 : K ⧸ Subgroup.zpowers r)) (orderOf r) := by
  have hrD : r ∈ Subgroup.zpowers r := Subgroup.mem_zpowers r
  have hmk : ∀ (x : K) {d : K}, d ∈ Subgroup.zpowers r →
      ((x * d : K) : K ⧸ Subgroup.zpowers r) = x := fun x d hd => QuotientGroup.mk_mul_of_mem x hd
  have hu' : u⁻¹ ∉ Subgroup.zpowers r := fun h => hr (by simpa using h)
  have hout : ∀ (x : K) {d : K}, d ∉ Subgroup.zpowers r →
      ((x * d : K) : K ⧸ Subgroup.zpowers r) ≠ x := fun x d hd h => hd (by
    have := QuotientGroup.eq.1 h.symm
    rwa [inv_mul_cancel_left] at this)
  have hu2 : u * u = u⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← h3, pow_succ, pow_two]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun q => ?_,
    fun f q k1 k2 x y hx hy => ?_, fun R hR p q hp => ?_⟩
  · obtain ⟨x, _ | _⟩ := x
    exacts [hmk x hrD, hmk x (Subgroup.inv_mem _ hrD)]
  · rw [hexesH_o]
  · obtain ⟨x, _ | _⟩ := x
    exacts [hout x hu', hout x (by simpa using hr)]
  · obtain ⟨x, _ | _⟩ := x
    exacts [hout x hr, hout x hu']
  · intro h
    have h := QuotientGroup.eq.1 h
    obtain ⟨x, _ | _⟩ := x
    · refine hu' ?_
      have e : (x * u⁻¹)⁻¹ * (x * u) = u⁻¹ := by
        calc _ = u * u := by group
          _ = u⁻¹ := hu2
      rw [← e]; exact h
    · refine hr ?_
      have e : (x * u⁻¹⁻¹)⁻¹ * (x * u⁻¹) = u := by
        have : u⁻¹ * u⁻¹ = u := by rw [← mul_inv_rev, hu2, inv_inv]
        calc _ = u⁻¹ * u⁻¹ := by group
          _ = u := this
      rw [← e]; exact h
  · rw [(card_copies q).1, Nat.card_zpowers]
  · -- a function on the two copies of a coset
    have e1 : ∀ z : K × Bool, (z.1 : K ⧸ Subgroup.zpowers r) = q → f z = f (z.1, false) := by
      rintro ⟨z, _ | _⟩ hz
      · rfl
      · have := k2 (z, false) hz
        rwa [hexesH_o] at this
    rw [e1 x hx, e1 y hy]
    refine const_coset (Subgroup.zpowers_eq_closure r) (fun z => f (z, false)) q
      (fun z hz y hy => ?_) x.1 y.1 hx hy
    obtain rfl : y = r := hy
    have h4 : f (z * y, true) = f (z, false) := k1 (z, false) hz
    exact (e1 (z * y, true) ((hmk z hrD).trans hz)).symm.trans h4
  · refine con_of (Z := hexesH h3 hu h1 h2) (fun x => ?_) (fun x => by rw [hexesH_o])
      (fun q => by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨(x, false), rfl⟩)
      (fun R r1 r2 r3 x y hx => ?_) R hR p q hp
    · obtain ⟨x, _ | _⟩ := x
      exacts [hmk x hrD, hmk x (Subgroup.inv_mem _ hrD)]
    have ro : ∀ x, R x → R (x.1, !x.2) := fun x h => by
      have := r2 _ (r3 _ (r2 _ h))
      have e := hexesH_o h3 hu h1 h2 x
      rw [← e]; exact this
    have e' : ∀ (z : K) s, R (z, s) ↔ R (z, false) := fun z s => by
      cases s
      · exact Iff.rfl
      · exact ⟨ro (z, true), ro (z, false)⟩
    obtain ⟨x, s⟩ := x
    obtain ⟨y, t⟩ := y
    refine (e' y t).2 (conn_of_gen hgen (fun z => R (z, false)) ?_ ?_ x y ((e' x s).1 hx))
    · rintro z y (rfl | rfl) hz
      exacts [(e' _ true).1 (r3 (z, false) hz), (e' _ true).1 (r1 (z, false) hz)]
    · rintro z y (rfl | rfl) hz
      exacts [(e' _ true).1 (r2 (z, false) hz), r1 (z, true) ((e' z true).2 hz)]

/-- Two points are on at most one hexagon. -/
lemma psH [Fintype K] (hgen : Subgroup.closure {u, r} = ⊤)
    (k1 : ∀ d ∈ Subgroup.zpowers r, u⁻¹ * d * u ∈ Subgroup.zpowers r → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers r, u * d * u ∉ Subgroup.zpowers r) :
    PS (hexesH h3 hu h1 h2) (fun x => (x.1 : K ⧸ Subgroup.zpowers r)) (orderOf r) := by
  have hr : u ∉ Subgroup.zpowers r := fun h =>
    k2 u h (Subgroup.mul_mem _ (Subgroup.mul_mem _ h h) h)
  refine ⟨circlesH h3 hu h1 h2 hgen hr, ?_⟩
  rintro ⟨x, s⟩ ⟨y, t⟩ h h'
  have hd := QuotientGroup.eq.1 h
  have hd' := QuotientGroup.eq.1 h'
  obtain ⟨d, rfl⟩ : ∃ d, y = x * d := ⟨x⁻¹ * y, (mul_inv_cancel_left _ _).symm⟩
  rw [inv_mul_cancel_left] at hd
  cases s <;> cases t
  · have e : (x * u⁻¹)⁻¹ * (x * d * u⁻¹) = u * d * u⁻¹ := by group
    have h5 : u * d * u⁻¹ ∈ Subgroup.zpowers r := by rw [← e]; exact hd'
    have h6 := k1 _ h5 (by convert hd using 1; group)
    have h7 : d = 1 := by
      calc d = u⁻¹ * (u * d * u⁻¹) * u := by group
        _ = 1 := by rw [h6]; group
    rw [h7, mul_one]
  · refine absurd ?_ (k2 d hd)
    have e : (x * u⁻¹)⁻¹ * (x * d * u⁻¹⁻¹) = u * d * u := by group
    rw [← e]; exact hd'
  · refine absurd ?_ (k2 _ (Subgroup.inv_mem _ hd))
    have e : ((x * u⁻¹⁻¹)⁻¹ * (x * d * u⁻¹))⁻¹ = u * d⁻¹ * u := by group
    rw [← e]; exact Subgroup.inv_mem _ hd'
  · have e : (x * u⁻¹⁻¹)⁻¹ * (x * d * u⁻¹⁻¹) = u⁻¹ * d * u := by group
    have h6 := k1 d hd (by rw [← e]; exact hd')
    rw [h6, mul_one]

/-- Left multiplication. Between the two copies it exchanges the two matchings. -/
lemma symmH [Fintype K] (D : Subgroup K) (n : ℕ) :
    Symm (hexesH h3 hu h1 h2) (fun x => (x.1 : K ⧸ D)) (fun _ => True) n K where
  act γ := ⟨(Equiv.mulLeft γ).prodCongr (Equiv.refl Bool), fun x => by
    have hm : ∀ z w : K, ((γ * z * w : K) : K ⧸ D) = γ • ((z * w : K) : K ⧸ D) := fun z w => by
      rw [mul_assoc]; rfl
    change ({((γ * x.1 : K) : K ⧸ D), ((γ * x.1 * bif x.2 then u⁻¹⁻¹ else u⁻¹ : K) : K ⧸ D),
      ((γ * x.1 * bif x.2 then u⁻¹ else u : K) : K ⧸ D)} : Finset (K ⧸ D)) =
      ({(x.1 : K ⧸ D), ((x.1 * bif x.2 then u⁻¹⁻¹ else u⁻¹ : K) : K ⧸ D),
        ((x.1 * bif x.2 then u⁻¹ else u : K) : K ⧸ D)} : Finset (K ⧸ D)).image (γ • ·)
    simp only [image_insert, image_singleton, hm]
    rfl⟩
  trans x y _ := by
    obtain ⟨x, s⟩ := x
    obtain ⟨y, t⟩ := y
    have h : ∀ z : K, (y * x⁻¹) • ((x * z : K) : K ⧸ D) = ((y * z : K) : K ⧸ D) := fun z => by
      change ((y * x⁻¹ * (x * z) : K) : K ⧸ D) = _
      congr 1; group
    have h' : (y * x⁻¹) • (x : K ⧸ D) = (y : K ⧸ D) := by
      have := h 1; rwa [mul_one, mul_one] at this
    refine ⟨y * x⁻¹, h', ?_⟩
    cases s <;> cases t
    · exact Or.inl ⟨h _, h _⟩
    · exact Or.inr ⟨h _, (h u).trans (by rw [show ((hexesH h3 hu h1 h2).α (y, true)).1 = y * u⁻¹⁻¹
        from rfl, inv_inv])⟩
    · refine Or.inr ⟨?_, h _⟩
      have := h u
      rw [← inv_inv u] at this
      exact this.trans (by rw [inv_inv]; rfl)
    · exact Or.inl ⟨h _, h _⟩
  crα _ := Iff.rfl
  crβ _ := Iff.rfl
  kind := Or.inl fun _ => trivial

end

lemma haar_start (hu : orderOf u = 3) (hr : u ∉ Subgroup.zpowers r) :
    u ^ 3 = 1 ∧ u⁻¹ ≠ u ∧ r ≠ u⁻¹ ∧ r ≠ u := by
  refine ⟨by rw [← hu]; exact pow_orderOf_eq_one u, fun h => ?_, fun h => hr ?_, fun h => hr ?_⟩
  · have h1 : u ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← h]; exact inv_mul_cancel u
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hu] at this; omega
  · rw [h]; simp
  · rw [h]; exact Subgroup.mem_zpowers u

lemma haar_adj {X : SimpleGraph (K × Bool)} (hX : ∀ x, X.Adj (x, false) (x * u, true) ∧
    X.Adj (x, false) (x * u⁻¹, true) ∧ X.Adj (x, false) (x * r, true)) :
    (∀ x, X.Adj x (hstep u x)) ∧ (∀ x, X.Adj x (hstep u⁻¹ x)) ∧ ∀ x, X.Adj x (hstep r x) := by
  have key : ∀ g : K, (∀ x, X.Adj (x, false) (x * g, true)) → ∀ x, X.Adj x (hstep g x) := by
    rintro g h ⟨x, _ | _⟩
    · exact h x
    · have := (h (x * g⁻¹)).symm
      rwa [inv_mul_cancel_right] at this
  exact ⟨key _ fun x => (hX x).1, key _ fun x => (hX x).2.1, key _ fun x => (hX x).2.2⟩

/-- **Theorem 6 (b)** of `STRAIGHT.md`: an odd number of points. A finite group `K` is generated by `u`
of order 3 and `r`, and `u` is not a power of `r`. If `⟨r⟩` has odd index, every graph on `K × {0, 1}`
with the edges from `(x, 0)` to `(xu, 1)`, `(xu⁻¹, 1)` and `(xr, 1)` has a Hamilton cycle. -/
theorem hamilton_cycle_haar_odd [Fintype K] [DecidableEq K] (u r : K) (hu : orderOf u = 3)
    (hgen : Subgroup.closure {u, r} = ⊤) (hr : u ∉ Subgroup.zpowers r)
    (hn : Odd (Subgroup.zpowers r).index) (X : SimpleGraph (K × Bool))
    (hX : ∀ x, X.Adj (x, false) (x * u, true) ∧ X.Adj (x, false) (x * u⁻¹, true) ∧
      X.Adj (x, false) (x * r, true)) (v : K × Bool) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨h3, h0, h1, h2⟩ := haar_start hu hr
  obtain ⟨e1, e2, e3⟩ := haar_adj hX
  obtain ⟨p, hp⟩ := (circlesH h3 h0 h1 h2 hgen hr).cycle (symmH h3 h0 h1 h2 _ _)
    (by rwa [← Nat.card_eq_fintype_card]) X e3 e2 e1 v
  exact ⟨p, by convert hp⟩

/-- **Theorem 6 (a)** of `STRAIGHT.md`. A finite group `K` is generated by `u` of order 3 and `r`. Let
`R = ⟨r⟩`. Suppose that `u⁻¹du` is in `R` only for `d = 1`, and that `udu` is never in `R`, for `d` in
`R`. If `|r|` is at least 27, or even and at least 6, every graph on `K × {0, 1}` with the edges from
`(x, 0)` to `(xu, 1)`, `(xu⁻¹, 1)` and `(xr, 1)` has a Hamilton cycle. -/
theorem hamilton_cycle_haar [Fintype K] [DecidableEq K] (u r : K) (hu : orderOf u = 3)
    (hgen : Subgroup.closure {u, r} = ⊤)
    (k1 : ∀ d ∈ Subgroup.zpowers r, u⁻¹ * d * u ∈ Subgroup.zpowers r → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers r, u * d * u ∉ Subgroup.zpowers r)
    (hn : 27 ≤ orderOf r ∨ 6 ≤ orderOf r ∧ Even (orderOf r)) (X : SimpleGraph (K × Bool))
    (hX : ∀ x, X.Adj (x, false) (x * u, true) ∧ X.Adj (x, false) (x * u⁻¹, true) ∧
      X.Adj (x, false) (x * r, true)) (v : K × Bool) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨h3, h0, h1, h2⟩ := haar_start hu fun h =>
    k2 u h (Subgroup.mul_mem _ (Subgroup.mul_mem _ h h) h)
  obtain ⟨e1, e2, e3⟩ := haar_adj hX
  have H := psH h3 h0 h1 h2 hgen k1 k2
  have S := symmH h3 h0 h1 h2 (Subgroup.zpowers r) (orderOf r)
  by_cases he : Even (orderOf r)
  · obtain ⟨p, hp⟩ := H.cycle S (by omega) he X e3 e2 e1 v
    exact ⟨p, by convert hp⟩
  · -- the two copies are the two sides
    have hχ : ∀ (g : K) (x : K × Bool), (if (hstep g x).2 then (1 : ZMod 2) else 0) =
        (if x.2 then 1 else 0) + 1 := fun g x => by
      obtain ⟨x, _ | _⟩ := x <;> simp [hstep]
      decide
    obtain ⟨p, hp⟩ := H.cycle_odd S (hn.resolve_right fun h => he h.2) (Nat.not_even_iff_odd.1 he)
      (χ := fun x => if x.2 then 1 else 0) (hχ r) (hχ u⁻¹) (hχ u) X e3 e2 e1 v
    exact ⟨p, by convert hp⟩

end Straight
