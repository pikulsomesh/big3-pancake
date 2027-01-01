import StraightThree.Cycle
import StraightThree.Fifteen
import StraightRot.Lift

/-! One circle in a group with `|abac| = 3`, without overlap and without rings of three hexagons
(`STRAIGHT_THREE.md`, section 4). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c : G}

section
variable {t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

lemma Geo.co_one {x : G} : ((x : G ⧸ D) = ((1 : G) : G ⧸ D)) ↔ x ∈ D := by
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-- The two other points of a hexagon at `D` are a pair `s^j a D`, `s^j b D`. -/
lemma Geo.pair {I : TheoremD.Invs a b c} {h3 : a * b * a = b * a * b} {p q : G ⧸ D}
    (h : Pr (hexes3 I h3) (fun x : G => (x : G ⧸ D)) ((1 : G) : G ⧸ D) p q) : ∃ j : ℤ,
      (p = ((s ^ j * a : G) : G ⧸ D) ∧ q = ((s ^ j * b : G) : G ⧸ D)) ∨
      (p = ((s ^ j * b : G) : G ⧸ D) ∧ q = ((s ^ j * a : G) : G ⧸ D)) := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  obtain ⟨j, rfl | rfl⟩ := g.dih x (g.co_one.1 hx)
  · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨j, Or.inr ⟨co_iff.1 ?_, co_iff.1 ?_⟩⟩
    · change Co D (s ^ j * t * a) _
      rw [mul_assoc, g.ta', ← g.bt', ← mul_assoc]; exact (g.co_t _).symm
    · change Co D (s ^ j * t * b) _
      rw [mul_assoc, g.tb', ← g.at', ← mul_assoc]; exact (g.co_t _).symm

lemma Geo.fre_tri {I : TheoremD.Invs a b c} {h3 : a * b * a = b * a * b} {x : G} :
    ((1 : G) : G ⧸ D) ∉ tri (hexes3 I h3) (fun x : G => (x : G ⧸ D)) x ↔ Fre D a b x := by
  simp only [tri, mem_insert, mem_singleton, not_or]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
  · rw [eq_comm, not_iff_not]; exact g.co_one

/-- Without rings the point `D` is as asked. -/
lemma Geo.apart [Fintype G] (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) {n : ℕ}
    (H : PS (hexes3 I h3) (fun x : G => (x : G ⧸ D)) n) (h : ¬ RSe D a b s) :
    StraightThree.Apart (hexes3 I h3) (fun x : G => (x : G ⧸ D)) ((1 : G) : G ⧸ D) := by
  refine ⟨?_, ?_⟩
  · intro p q q' hqq f f' hf hf' hp hq hp' hq'
    obtain ⟨j, hj⟩ := g.pair hqq
    -- two neighbours of `D` are not on a free hexagon
    have key : ∀ {r r' : G ⧸ D} {f : G}, ((1 : G) : G ⧸ D) ∉ tri (hexes3 I h3) (fun x : G => (x : G ⧸ D)) f →
        r ∈ tri (hexes3 I h3) (fun x : G => (x : G ⧸ D)) f → r' ∈ tri (hexes3 I h3) (fun x : G => (x : G ⧸ D)) f →
        r = ((s ^ j * a : G) : G ⧸ D) → r' = ((s ^ j * b : G) : G ⧸ D) → False := by
      intro r r' f hf hr hr' e e'
      have hne : r ≠ r' := fun hrr => by
        rw [e, e'] at hrr
        exact g.not_RS (x := s ^ j * b) ⟨j, co_iff.2 hrr⟩ ⟨j, Co.refl _⟩
      obtain ⟨v, -, h1, h2, hv⟩ := H.flag2 hr hr' hne
      rw [← hv, g.fre_tri] at hf
      exact (g.outer h hf (Or.inl ⟨j, (co_iff.2 (h1.trans e)).symm⟩) (Or.inl rfl)).2
        ⟨j, (co_iff.2 (h2.trans e')).symm⟩
    have hpq : q ≠ p := by
      rintro rfl
      rcases hj with ⟨e, e'⟩ | ⟨e, e'⟩
      exacts [key hf' hp' hq' e e', key hf' hq' hp' e' e]
    have hpq' : q' ≠ p := by
      rintro rfl
      rcases hj with ⟨e, e'⟩ | ⟨e, e'⟩
      exacts [key hf hq hp e e', key hf hp hq e' e]
    obtain ⟨v, -, h1, h2, hv⟩ := H.flag2 hq hp hpq
    obtain ⟨v', -, h1', h2', hv'⟩ := H.flag2 hq' hp' hpq'
    rw [← hv, g.fre_tri] at hf
    rw [← hv', g.fre_tri] at hf'
    have h5 : Co D (v * a) (v' * a) := co_iff.2 (h2.trans h2'.symm)
    rcases hj with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact g.ring_RS h hf hf' (co_iff.2 (h1.trans e)).symm (co_iff.2 (h1'.trans e')).symm
        (Or.inl rfl) (Or.inl rfl) h5
    · exact g.ring_RS h hf' hf (co_iff.2 (h1'.trans e')).symm (co_iff.2 (h1.trans e)).symm
        (Or.inl rfl) (Or.inl rfl) h5.symm
  · intro p p' q q' hpp hqq hqp _ f hf hp hq
    obtain ⟨v, -, rfl, rfl, hv⟩ := H.flag2 hp hq hqp.symm
    rw [← hv, g.fre_tri] at hf
    have h1 : IsR D a s v ∨ IsR D b s v := by
      obtain ⟨j, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := g.pair hpp
      exacts [Or.inl ⟨j, (co_iff.2 h1).symm⟩, Or.inr ⟨j, (co_iff.2 h1).symm⟩]
    have h2 := g.outer h hf h1 (Or.inl rfl)
    obtain ⟨j, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := g.pair hqq
    exacts [h2.1 ⟨j, (co_iff.2 h1).symm⟩, h2.2 ⟨j, (co_iff.2 h1).symm⟩]

end

/-- **One circle without overlap and without rings, if `|abac| = 3`.** -/
theorem circle_three [Fintype G] (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b)
    (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hfree : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hn : orderOf (a * b * a * c) = 3) (hr : ¬ RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c))
    (hv : Even (Fintype.card (G ⧸ Subgroup.closure {a * b * a, c}))) :
    ∃ W : (hexes3 I h3).Good (fun x : G => (x : G ⧸ Subgroup.closure {a * b * a, c}) = ((1 : G) : _))
      fun _ => True, ∃ st, W.sys.Inv st ∧
      W.sys.OC (fun x : G => (x : G ⧸ Subgroup.closure {a * b * a, c}) = ((1 : G) : _)) st ∧
      ∀ x, (hexes3 I h3).Free
        (fun x : G => (x : G ⧸ Subgroup.closure {a * b * a, c}) = ((1 : G) : _)) x → st x ≠ 2 := by
  have H := ps3 I h3 rfl hgen hfree
  rw [hn] at H
  have S := symm3 I h3 (Subgroup.closure {a * b * a, c}) 3
  have hz : (a * b * a * c) ^ 3 = 1 := by rw [← hn]; exact pow_orderOf_eq_one _
  have R : Rot a b c 3 := fun x => by
    rw [hz, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot]
    constructor
    · exact fun h => hfree x h.1 h.2
    · rintro rfl
      rw [mul_one, I.a2]; exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩
  have g := geo_of I h3 (k := 1) R (by rw [hn]) hgen xa xb xc
  obtain ⟨χ', hχ'⟩ := side_of χ
  exact ⟨H.good (cr := fun _ => True) S.crα S.crβ _,
    StraightThree.oc_three H S (g.apart I h3 H hr) hv (χ := χ') (hχ' c xc) (hχ' a xa) (hχ' b xb)⟩

/-- A ring in the quotient by a part of `D` comes from a ring. -/
lemma rse_quot {N : Subgroup G} [N.Normal] {D : Subgroup G} (hND : N ≤ D) {s : G}
    (h : RSe (D.map (QuotientGroup.mk' N)) (a : G ⧸ N) (b : G ⧸ N) (s : G ⧸ N)) : RSe D a b s := by
  have hm : ∀ x : G, (x : G ⧸ N) ∈ D.map (QuotientGroup.mk' N) ↔ x ∈ D := by
    intro x
    constructor
    · rintro ⟨d, hd, h⟩
      have := D.mul_mem hd (hND (QuotientGroup.eq.1 h))
      rwa [mul_inv_cancel_left] at this
    · exact fun h => ⟨x, h, rfl⟩
  have hc : ∀ x y : G, Co (D.map (QuotientGroup.mk' N)) (x : G ⧸ N) (y : G ⧸ N) ↔ Co D x y :=
    fun x y => hm (x⁻¹ * y)
  have hi : ∀ e x : G, IsR (D.map (QuotientGroup.mk' N)) (e : G ⧸ N) (s : G ⧸ N) (x : G ⧸ N) ↔ IsR D e s x :=
    fun e x => exists_congr fun j => hc (s ^ j * e) x
  obtain ⟨x, hx⟩ := h
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hx
  refine ⟨x, ⟨fun h => h1 ((hm x).2 h), fun h => h2 ((hm (x * a)).2 h), fun h => h3 ((hm (x * b)).2 h)⟩,
    (hi a x).1 h4, h5.imp (hi b (x * a)).1 (hi b (x * b)).1⟩

end

end Straight
