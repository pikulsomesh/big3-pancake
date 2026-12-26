import Tutte.Chords
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The digraph of hexagons of a cubic Cayley graph with `(ab)³ = 1`, the assumption (S), and
Theorem 6 and section 7 of `CONNECTED.md` for it. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Tutte

open Finset
open Classical

variable {G : Type*} [Group G]

/-- three involutions `a, b, c` that generate `G`, with `(ab)³ = 1`, and a bipartition of the Cayley
graph (a sign `χ` that every generator changes) -/
structure Hex (a b c : G) (χ : G →* ℤˣ) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  ab : a ≠ b
  h3 : (a * b) ^ 3 = 1
  gen : Subgroup.closure {a, b, c} = ⊤
  χa : χ a = -1
  χb : χ b = -1
  χc : χ c = -1

/-- the hexagon through the identity; the hexagons are its cosets -/
abbrev T0 (a b : G) : Subgroup G := Subgroup.closure {a, b}

/-- the digraph `Q` of hexagons: an arc for each `c`-edge, from the hexagon of its odd end to that of
its even end -/
def Arc (a b c : G) (χ : G →* ℤˣ) (x y : G ⧸ T0 a b) : Prop :=
  ∃ g : G, χ g = -1 ∧ (g : G ⧸ T0 a b) = x ∧ ((g * c : G) : G ⧸ T0 a b) = y

/-- a ring that enters the hexagon `y` from `x` at the even vertex `e` and leaves it to `z` has the
letter `aba` there -/
def Aba (a b c : G) (χ : G →* ℤˣ) (x y z : G ⧸ T0 a b) : Prop :=
  ∃ e : G, χ e = 1 ∧ ((e * c : G) : G ⧸ T0 a b) = x ∧ (e : G ⧸ T0 a b) = y ∧
    ((e * (a * b * a) * c : G) : G ⧸ T0 a b) = z

/-- **Assumption (S)** -/
structure S (a b c : G) (χ : G →* ℤˣ) : Prop where
  /-- no double arc -/
  dbl : ∀ g g' : G, χ g = -1 → χ g' = -1 → (g : G ⧸ T0 a b) = g' →
    ((g * c : G) : G ⧸ T0 a b) = ((g' * c : G) : G ⧸ T0 a b) → g = g'
  /-- no directed 2-cycle -/
  two : ∀ x y, Arc a b c χ x y → ¬ Arc a b c χ y x
  /-- no twins -/
  tw : ∀ x y, (∀ z, Arc a b c χ x z ↔ Arc a b c χ y z) → x = y
  tw' : ∀ x y, (∀ z, Arc a b c χ z x ↔ Arc a b c χ z y) → x = y
  /-- no triangle -/
  tri : ∀ h x k, Arc a b c χ h k → ¬ Aba a b c χ h x k
  /-- no square -/
  sq : ∀ h j x k, Aba a b c χ h j k → Aba a b c χ h x k → j = x

variable {a b c : G} {χ : G →* ℤˣ}

namespace Hex
variable (H : Hex a b c χ)
include H

lemma swap : Hex b a c χ where
  a2 := H.b2
  b2 := H.a2
  c2 := H.c2
  ab := H.ab.symm
  h3 := by
    have : b * a = (a * b)⁻¹ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2]
    rw [this, inv_pow, H.h3, inv_one]
  gen := by rw [Set.insert_comm]; exact H.gen
  χa := H.χb
  χb := H.χa
  χc := H.χc

lemma aa (g : G) : g * a * a = g := by rw [mul_assoc, H.a2, mul_one]
lemma bb (g : G) : g * b * b = g := by rw [mul_assoc, H.b2, mul_one]
lemma cc (g : G) : g * c * c = g := by rw [mul_assoc, H.c2, mul_one]

lemma br : a * b * a = b * a * b := by
  have h : a * b * a * b * a * b = 1 := by rw [← H.h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc a * b * a = a * b * a * b * a * b * b * a * b := by rw [H.bb, H.aa, H.bb]
    _ = b * a * b := by rw [h, one_mul]

lemma ma : a ∈ T0 a b := Subgroup.subset_closure (by simp)
lemma mb : b ∈ T0 a b := Subgroup.subset_closure (by simp)

lemma ka (g : G) : ((g * a : G) : G ⧸ T0 a b) = g := by
  rw [QuotientGroup.eq]; simpa using (T0 a b).inv_mem H.ma
lemma kb (g : G) : ((g * b : G) : G ⧸ T0 a b) = g := by
  rw [QuotientGroup.eq]; simpa using (T0 a b).inv_mem H.mb
lemma kaba (g : G) : ((g * (a * b * a) : G) : G ⧸ T0 a b) = g := by
  rw [← mul_assoc, ← mul_assoc, H.ka, H.kb, H.ka]

lemma sa (g : G) : χ (g * a) = -χ g := by rw [map_mul, H.χa, mul_neg_one]
lemma sb (g : G) : χ (g * b) = -χ g := by rw [map_mul, H.χb, mul_neg_one]
lemma sc (g : G) : χ (g * c) = -χ g := by rw [map_mul, H.χc, mul_neg_one]
lemma saba (g : G) : χ (g * (a * b * a)) = -χ g := by
  rw [← mul_assoc, ← mul_assoc, H.sa, H.sb, H.sa, neg_neg]

omit H in
lemma sgn (g : G) : χ g = 1 ∨ χ g = -1 := Int.units_eq_one_or _

lemma ab1 : a * b ≠ 1 := fun h => H.ab (by rw [← H.bb a, h, one_mul])
lemma ab2 : a * b ≠ b * a := fun h => H.ab1 (by
  have := H.br
  rw [h, H.aa] at this
  have := congrArg (b⁻¹ * ·) this
  simpa [mul_assoc] using this.symm)

/-- the six elements of a hexagon -/
lemma six {x : G} (hx : x ∈ T0 a b) : x = 1 ∨ x = a ∨ x = a * b ∨ x = a * b * a ∨ x = b * a ∨ x = b := by
  have hr := H.br
  have h1 : a * b * a * b = b * a := by rw [hr, H.bb]
  have step : ∀ x, (x = 1 ∨ x = a ∨ x = a * b ∨ x = a * b * a ∨ x = b * a ∨ x = b) → ∀ y ∈ ({a, b} : Set G),
      (x * y = 1 ∨ x * y = a ∨ x * y = a * b ∨ x * y = a * b * a ∨ x * y = b * a ∨ x * y = b) := by
    intro x hx y hy
    rcases hy with rfl | hy
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H.a2, H.aa]
    · rw [Set.mem_singleton_iff] at hy; subst hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H.b2, H.bb, h1, ← hr]
  induction hx using Subgroup.closure_induction_right with
  | one => simp
  | mul_right x _ y hy ih => exact step x ih y hy
  | mul_inv_cancel x _ y hy ih =>
    have : y⁻¹ = y := by
      rcases hy with rfl | hy
      · exact inv_eq_of_mul_eq_one_left H.a2
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact inv_eq_of_mul_eq_one_left H.b2
    rw [this]; exact step x ih y hy

/-- the vertices of a hexagon with the same sign as `g` -/
lemma three {g h : G} (h1 : (g : G ⧸ T0 a b) = h) (h2 : χ g = χ h) : h = g ∨ h = g * (a * b) ∨ h = g * (b * a) := by
  have := H.six (QuotientGroup.eq.1 h1)
  have hs : χ (g⁻¹ * h) = 1 := by rw [map_mul, map_inv, h2, inv_mul_cancel]
  have e : h = g * (g⁻¹ * h) := by group
  rcases this with h | h | h | h | h | h
  · left; rw [e, h, mul_one]
  · rw [h, H.χa] at hs; exact absurd hs (by decide)
  · right; left; rw [e, h]
  · have := H.saba 1
    rw [one_mul, map_one] at this
    rw [h, this] at hs; exact absurd hs (by decide)
  · right; right; rw [e, h]
  · rw [h, H.χb] at hs; exact absurd hs (by decide)

lemma kab (g : G) : ((g * (a * b) : G) : G ⧸ T0 a b) = g := by rw [← mul_assoc, H.kb, H.ka]
lemma kba (g : G) : ((g * (b * a) : G) : G ⧸ T0 a b) = g := by rw [← mul_assoc, H.ka, H.kb]
lemma sab (g : G) : χ (g * (a * b)) = χ g := by rw [← mul_assoc, H.sb, H.sa, neg_neg]
lemma sba (g : G) : χ (g * (b * a)) = χ g := by rw [← mul_assoc, H.sa, H.sb, neg_neg]

omit H in
lemma ne1 : (1 : ℤˣ) ≠ -1 := by decide

lemma card3 (g : G) : ({g, g * (a * b), g * (b * a)} : Finset G).card = 3 := by
  rw [card_eq_three]
  exact ⟨_, _, _, fun h => H.ab1 (by simpa using h.symm), fun h => H.swap.ab1 (by simpa using h.symm),
    fun h => H.ab2 (mul_left_cancel h), rfl⟩

/-- the letters of `Q` -/
theorem letters (hS : S a b c χ) : Letters (Arc a b c χ) (Aba a b c χ) where
  arc := by
    rintro g h k ⟨e, e1, e2, e3, e4⟩
    exact ⟨e * (a * b * a), by rw [H.saba, e1], by rw [H.kaba, e3], e4⟩
  arc' := by
    rintro g h k ⟨e, e1, e2, e3, e4⟩
    exact ⟨e * c, by rw [H.sc, e1], e2, by rw [H.cc, e3]⟩
  ex := by
    rintro g h ⟨u, u1, u2, u3⟩
    exact ⟨_, u * c, by rw [H.sc, u1, neg_neg], by rw [H.cc, u2], u3, rfl⟩
  ex' := by
    rintro h k ⟨u, u1, u2, u3⟩
    refine ⟨_, u * (a * b * a), by rw [H.saba, u1, neg_neg], rfl, by rw [H.kaba, u2], ?_⟩
    rw [show u * (a * b * a) * (a * b * a) = u by simp only [← mul_assoc, H.aa, H.bb], u3]
  inj := by
    rintro g g' h k ⟨e, e1, e2, e3, e4⟩ ⟨f, f1, f2, f3, f4⟩
    have := hS.dbl (e * (a * b * a)) (f * (a * b * a)) (by rw [H.saba, e1]) (by rw [H.saba, f1])
      (by rw [H.kaba, H.kaba, e3, f3]) (by rw [e4, f4])
    rw [← e2, ← f2, mul_right_cancel this]
  tri := hS.tri
  sq := hS.sq

variable [Fintype G]

/-- The even elements act on `Q`, and any arc can be moved to any other. Three arcs leave and enter
each hexagon, and `Q` is connected. -/
theorem arcTr (hS : S a b c χ) : ArcTr χ.ker (Arc a b c χ) 3 where
  inv := by
    rintro ⟨k, hk⟩ x y ⟨g, g1, rfl, rfl⟩
    refine ⟨k * g, by rw [map_mul, MonoidHom.mem_ker.1 hk, one_mul, g1], rfl, ?_⟩
    rw [mul_assoc]; rfl
  tr := by
    rintro x y x' y' ⟨g, g1, rfl, rfl⟩ ⟨h, h1, rfl, rfl⟩
    refine ⟨⟨h * g⁻¹, MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, g1, h1, mul_inv_cancel])⟩, ?_, ?_⟩
    · change ((h * g⁻¹ * g : G) : G ⧸ T0 a b) = h
      rw [inv_mul_cancel_right]
    · change ((h * g⁻¹ * (g * c) : G) : G ⧸ T0 a b) = _
      rw [← mul_assoc, inv_mul_cancel_right]
  out := by
    intro x
    obtain ⟨g, g1, rfl⟩ : ∃ g : G, χ g = -1 ∧ (g : G ⧸ T0 a b) = x := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rcases sgn (χ := χ) g with h | h
      · exact ⟨g * a, by rw [H.sa, h], H.ka g⟩
      · exact ⟨g, h, rfl⟩
    have : (univ.filter fun y => Arc a b c χ (g : G ⧸ T0 a b) y) =
        ({g, g * (a * b), g * (b * a)} : Finset G).image fun u => ((u * c : G) : G ⧸ T0 a b) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨u, u1, u2, u3⟩
        exact ⟨u, H.three u2.symm (by rw [g1, u1]), u3⟩
      · rintro ⟨u, rfl | rfl | rfl, rfl⟩
        · exact ⟨_, g1, rfl, rfl⟩
        · exact ⟨_, by rw [H.sab, g1], H.kab _, rfl⟩
        · exact ⟨_, by rw [H.sba, g1], H.kba _, rfl⟩
    rw [this, card_image_of_injOn, H.card3]
    have key : ∀ u ∈ ({g, g * (a * b), g * (b * a)} : Finset G), χ u = -1 ∧ (u : G ⧸ T0 a b) = g := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨g1, rfl⟩, ⟨by rw [H.sab, g1], H.kab _⟩, ⟨by rw [H.sba, g1], H.kba _⟩]
    intro u hu v hv huv
    have h1 := key u hu; have h2 := key v hv
    exact hS.dbl u v h1.1 h2.1 (h1.2.trans h2.2.symm) huv
  inn := by
    intro x
    obtain ⟨g, g1, rfl⟩ : ∃ g : G, χ g = 1 ∧ (g : G ⧸ T0 a b) = x := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rcases sgn (χ := χ) g with h | h
      · exact ⟨g, h, rfl⟩
      · exact ⟨g * a, by rw [H.sa, h, neg_neg], H.ka g⟩
    have : (univ.filter fun y => Arc a b c χ y (g : G ⧸ T0 a b)) =
        ({g, g * (a * b), g * (b * a)} : Finset G).image fun u => ((u * c : G) : G ⧸ T0 a b) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_insert, mem_singleton]
      constructor
      · rintro ⟨u, u1, u2, u3⟩
        exact ⟨u * c, H.three u3.symm (by rw [H.sc, g1, u1, neg_neg]), by rw [H.cc, u2]⟩
      · rintro ⟨u, rfl | rfl | rfl, rfl⟩
        · exact ⟨u * c, by rw [H.sc, g1], rfl, by rw [H.cc]⟩
        · exact ⟨_, by rw [H.sc, H.sab, g1], rfl, by rw [H.cc, H.kab]⟩
        · exact ⟨_, by rw [H.sc, H.sba, g1], rfl, by rw [H.cc, H.kba]⟩
    rw [this, card_image_of_injOn, H.card3]
    have key : ∀ u ∈ ({g, g * (a * b), g * (b * a)} : Finset G), χ u = 1 ∧ (u : G ⧸ T0 a b) = g := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨g1, rfl⟩, ⟨by rw [H.sab, g1], H.kab _⟩, ⟨by rw [H.sba, g1], H.kba _⟩]
    intro u hu v hv huv
    have h1 := key u hu; have h2 := key v hv
    exact mul_right_cancel (hS.dbl (u * c) (v * c) (by rw [H.sc, h1.1]) (by rw [H.sc, h2.1]) huv
      (by rw [H.cc, H.cc, h1.2, h2.2]))
  irr := fun x h => hS.two x x h h
  conn := by
    intro N hN hne
    by_contra hb
    rw [not_nonempty_iff_eq_empty] at hb
    have hcl : ∀ g : G, χ g = -1 → (g : G ⧸ T0 a b) ∈ N → ((g * c : G) : G ⧸ T0 a b) ∈ N := by
      intro g h1 h2
      by_contra h3
      have : ((g * c : G) : G ⧸ T0 a b) ∈ bdry (Arc a b c χ) N := mem_bdry.2 ⟨h3, _, h2, g, h1, rfl, rfl⟩
      rw [hb] at this; exact notMem_empty _ this
    -- the odd and the even vertices over `N`
    let O : Finset G := univ.filter fun g => χ g = -1 ∧ (g : G ⧸ T0 a b) ∈ N
    let P : Finset G := univ.filter fun g => χ g = 1 ∧ (g : G ⧸ T0 a b) ∈ N
    have hOP : O.card = P.card := by
      refine card_bij' (fun g _ => g * a) (fun g _ => g * a) ?_ ?_ (fun g _ => H.aa g) (fun g _ => H.aa g) <;>
      · intro g hg
        simp only [O, P, mem_filter, mem_univ, true_and] at hg ⊢
        rw [H.sa, H.ka, hg.1]; exact ⟨by simp, hg.2⟩
    have hO : O.image (· * c) = P := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro g hg
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hg
        simp only [O, P, mem_filter, mem_univ, true_and] at hu ⊢
        exact ⟨by rw [H.sc, hu.1, neg_neg], hcl u hu.1 hu.2⟩
      · rw [card_image_of_injective _ (mul_left_injective c), hOP]
    have hc : ∀ g : G, (g : G ⧸ T0 a b) ∈ N → ((g * c : G) : G ⧸ T0 a b) ∈ N := by
      intro g hg
      rcases sgn (χ := χ) g with h | h
      · have : g ∈ P := mem_filter.2 ⟨mem_univ _, h, hg⟩
        rw [← hO] at this
        obtain ⟨u, hu, rfl⟩ := mem_image.1 this
        change ((u * c * c : G) : G ⧸ T0 a b) ∈ N
        rw [H.cc]; exact (mem_filter.1 hu).2.2
      · exact hcl g h hg
    obtain ⟨x, hx⟩ := hN
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine hne (eq_univ_iff_forall.2 fun y => ?_)
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    have step : ∀ u : G, (u : G ⧸ T0 a b) ∈ N → ∀ y ∈ ({a, b, c} : Set G), ((u * y : G) : G ⧸ T0 a b) ∈ N := by
      rintro u hu y (rfl | rfl | hy)
      · rw [H.ka]; exact hu
      · rw [H.kb]; exact hu
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact hc u hu
    have key : ∀ w : G, ((g * w : G) : G ⧸ T0 a b) ∈ N := by
      intro w
      have hw : w ∈ Subgroup.closure {a, b, c} := by rw [H.gen]; trivial
      induction hw using Subgroup.closure_induction_right with
      | one => rw [mul_one]; exact hx
      | mul_right x _ y hy ih => rw [← mul_assoc]; exact step _ ih y hy
      | mul_inv_cancel x _ y hy ih =>
        have : y⁻¹ = y := by
          rcases hy with rfl | rfl | hy
          · exact inv_eq_of_mul_eq_one_left H.a2
          · exact inv_eq_of_mul_eq_one_left H.b2
          · rw [Set.mem_singleton_iff] at hy; subst hy; exact inv_eq_of_mul_eq_one_left H.c2
        rw [this, ← mul_assoc]; exact step _ ih y hy
    have := key (g⁻¹ * h)
    rwa [mul_inv_cancel_left] at this

/-- `(abac)ᵏ` gives a ring in which every letter but perhaps one is `aba` -/
theorem ring (hS : S a b c χ) : ∃ n r, Rg (Arc a b c χ) n r ∧ HasT (Aba a b c χ) r := by
  let t : G := a * b * a * c
  have ht : χ t = 1 := by
    change χ (a * b * a * c) = 1
    rw [H.sc, H.sa, H.sb, H.χa]; decide
  have hp : ∀ k : ℕ, χ (t ^ k) = 1 := fun k => by rw [map_pow, ht, one_pow]
  have hex : ∃ k : ℕ, 0 < k ∧ t ^ k ∈ T0 a b := ⟨orderOf t, orderOf_pos t, by rw [pow_orderOf_eq_one]; exact one_mem _⟩
  obtain ⟨h0, hN⟩ := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, 0 < k → t ^ k ∉ T0 a b := fun k hk h1 h2 => Nat.find_min hex hk ⟨h1, h2⟩
  generalize Nat.find hex = N at h0 hN hmin
  have harc : ∀ i : ℕ, Arc a b c χ ((t ^ i : G) : G ⧸ T0 a b) ((t ^ (i + 1) : G) : G ⧸ T0 a b) := fun i =>
    ⟨t ^ i * (a * b * a), by rw [H.saba, hp], H.kaba _, by rw [pow_succ, mul_assoc]⟩
  have hN2 : N ≠ 1 := by
    rintro rfl
    refine hS.two _ _ (harc 0) ?_
    have : ((t ^ (0 + 1) : G) : G ⧸ T0 a b) = ((t ^ 0 : G) : G ⧸ T0 a b) := by
      rw [eq_comm, QuotientGroup.eq]; simpa using hN
    have h1 := harc 0
    rw [this] at h1 ⊢; exact h1
  obtain ⟨r, h1, h2, -⟩ := Rg.mk' (E := Arc a b c χ) (T := Aba a b c χ) h0 (fun i => ((t ^ i : G) : G ⧸ T0 a b))
    (by
      change ((t ^ N : G) : G ⧸ T0 a b) = ((t ^ 0 : G) : G ⧸ T0 a b)
      rw [eq_comm, QuotientGroup.eq]; simpa using hN)
    (by
      have key : ∀ i j : ℕ, i < j → j < N → ((t ^ i : G) : G ⧸ T0 a b) ≠ ((t ^ j : G) : G ⧸ T0 a b) := by
        intro i j hij hj h
        rw [QuotientGroup.eq] at h
        refine hmin (j - i) (by omega) (by omega) ?_
        rwa [show t ^ (j - i) = (t ^ i)⁻¹ * t ^ j by
          rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_cancel' hij.le]]
      intro i hi j hj h
      rcases lt_trichotomy i j with h' | h' | h'
      exacts [absurd h (key i j h' hj), h', absurd h.symm (key j i h' hi)])
    (fun i _ => harc i)
    (Or.inl ⟨1, le_rfl, by omega, t ^ 1, hp 1, by
      rw [pow_one, Nat.sub_self, pow_zero, H.cc]
      have := H.kaba 1
      rwa [one_mul] at this, rfl, by rw [mul_assoc, ← pow_succ]⟩)
  exact ⟨N, r, h1, h2⟩

omit H [Fintype G] in
lemma _root_.Tutte.Con.preconnected {V : Type*} {E : V → V → Prop} {K : Finset V} (h : Con E K) :
    ((SimpleGraph.fromRel E).induce {v | v ∈ K}).Preconnected := by
  induction h with
  | single v =>
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain rfl := mem_singleton.1 hx
    obtain rfl := mem_singleton.1 hy
    exact .refl _
  | add K u v hK hu h ih =>
    have emb : ∀ x (hx : x ∈ K), ((SimpleGraph.fromRel E).induce {w | w ∈ insert v K}).Reachable
        ⟨x, mem_insert_of_mem hx⟩ ⟨u, mem_insert_of_mem hu⟩ := by
      intro x hx
      exact (ih ⟨x, hx⟩ ⟨u, hu⟩).map
        (⟨fun w => ⟨w.1, mem_insert_of_mem w.2⟩, fun h => h⟩ :
          (SimpleGraph.fromRel E).induce {w | w ∈ K} →g (SimpleGraph.fromRel E).induce {w | w ∈ insert v K})
    have hv : ((SimpleGraph.fromRel E).induce {w | w ∈ insert v K}).Reachable
        ⟨v, mem_insert_self _ _⟩ ⟨u, mem_insert_of_mem hu⟩ := by
      by_cases hvu : v = u
      · subst hvu; exact .refl _
      · exact SimpleGraph.Adj.reachable (show (SimpleGraph.fromRel E).Adj v u from
          (SimpleGraph.fromRel_adj _ _ _).2 ⟨hvu, h.symm⟩)
    have all : ∀ x : {w | w ∈ insert v K}, ((SimpleGraph.fromRel E).induce {w | w ∈ insert v K}).Reachable x
        ⟨u, mem_insert_of_mem hu⟩ := by
      rintro ⟨x, hx⟩
      rcases mem_insert.1 hx with rfl | hx
      exacts [hv, emb x hx]
    exact fun x y => (all x).trans (all y).symm

/-- **Theorem 6.** Under (S) some ring with a letter `aba` leaves the hexagons outside it connected. -/
theorem theorem6 (hS : S a b c χ) : ∃ n r, Rg (Arc a b c χ) n r ∧ HasT (Aba a b c χ) r ∧
    ((SimpleGraph.fromRel (Arc a b c χ)).induce {v | ∀ i, r i ≠ v}).Preconnected := by
  obtain ⟨n, r, h1, h2, h | ⟨K, hB, hK⟩⟩ :=
    exists_ring (H.arcTr hS) hS.two hS.tw hS.tw' (H.letters hS) (H.ring hS)
  · refine ⟨n, r, h1, h2, ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨i, hi⟩ := h v
    exact absurd hi (hv i)
  · refine ⟨n, r, h1, h2, ?_⟩
    have := hB.con.preconnected
    have e : {v | v ∈ K} = {v | ∀ i, r i ≠ v} := Set.ext hK
    rwa [e] at this

/-- **Section 7.** Under (S) some ring `r` with a letter `aba` passes through all hexagons, or the set
`K` of hexagons outside it is nonempty and connected and
* (Lemma 7) there are no good chords (replacing a part of the ring by a chord loses every letter `aba`), and at a letter `a` or `b`, the arc out and the arc in with the letter `aba` go to and come from `K`;
* (Proposition 9) if a nonempty closed set `C` of arcs of the toggled graph does not meet `K`, it contains
  two arms at one letter `aba`, the gap of another letter `aba` has no arm, and `r` has two letters `aba`;
* (Proposition 10) if the cycles of the toggled graph can be directed consistently, every gap has an arm;
* if every gap has an arm, all arms are single chords, the ring made of them has no letter `aba`, and
  `r` has at least three letters `aba`. -/
theorem section7 (hS : S a b c χ) : ∃ n r, Rg (Arc a b c χ) n r ∧ HasT (Aba a b c χ) r ∧
    ((∀ v, ∃ i, r i = v) ∨ ∃ K : Finset (G ⧸ T0 a b), K.Nonempty ∧ Con (Arc a b c χ) K ∧ (∀ v, v ∈ K ↔ ∀ i, r i ≠ v) ∧
      (∀ i q : ℤ, i + 1 < q → q < i + n → Arc a b c χ (r i) (r q) →
        (∀ j, q < j → j < i + n → ¬ Tp (Aba a b c χ) r j) ∧ ¬ Aba a b c χ (r (i - 1)) (r i) (r q) ∧
          ¬ Aba a b c χ (r i) (r q) (r (q + 1))) ∧
      (∀ i v, ¬ Tp (Aba a b c χ) r i →
        (Aba a b c χ (r (i - 1)) (r i) v → v ∈ K) ∧ (Aba a b c χ v (r i) (r (i + 1)) → v ∈ K)) ∧
      (∀ C : (G ⧸ T0 a b) × (G ⧸ T0 a b) → Prop, (∃ e, C e) →
        (∀ e f, C e → Lk (Arc a b c χ) (Aba a b c χ) r e f → C f) →
        (∀ u v, C (u, v) → Arc a b c χ u v ∧ u ∉ K ∧ v ∉ K ∧ ∀ i, r i = u → v ≠ r (i + 1)) →
        (∃ t t' q q', Tp (Aba a b c χ) r t ∧ Prev (Aba a b c χ) r t' t ∧ r q ≠ r q' ∧ C (r t, r q) ∧ C (r t, r q') ∧
          Arm (Arc a b c χ) (Aba a b c χ) r t' t q ∧ Arm (Arc a b c χ) (Aba a b c χ) r t' t q') ∧
        ∃ t, Tp (Aba a b c χ) r t ∧ ∀ t' q, Prev (Aba a b c χ) r t' t → ¬ Arm (Arc a b c χ) (Aba a b c χ) r t' t q) ∧
      (∀ C : (G ⧸ T0 a b) × (G ⧸ T0 a b) → Prop, (∃ e, C e) →
        (∀ e f, C e → Lk (Arc a b c χ) (Aba a b c χ) r e f → C f) →
        (∀ u v, C (u, v) → Arc a b c χ u v ∧ u ∉ K ∧ v ∉ K ∧ ∀ i, r i = u → v ≠ r (i + 1)) →
        ∃ t t₁, Tp (Aba a b c χ) r t ∧ Tp (Aba a b c χ) r t₁ ∧ r t ≠ r t₁) ∧
      ((∃ ε, Best.Dir (Arc a b c χ) (Aba a b c χ) r K ε) → ∀ t, Tp (Aba a b c χ) r t →
        ∃ t' q, Prev (Aba a b c χ) r t' t ∧ Arm (Arc a b c χ) (Aba a b c χ) r t' t q) ∧
      ((∀ t, Tp (Aba a b c χ) r t → ∃ t' q, Prev (Aba a b c χ) r t' t ∧ Arm (Arc a b c χ) (Aba a b c χ) r t' t q) →
        (∀ t t' q, Tp (Aba a b c χ) r t → Prev (Aba a b c χ) r t' t → Arm (Arc a b c χ) (Aba a b c χ) r t' t q → q = t') ∧
        ∀ t t' t'', Tp (Aba a b c χ) r t → Prev (Aba a b c χ) r t' t → Prev (Aba a b c χ) r t'' t' →
          ¬ Aba a b c χ (r t) (r t') (r t'') ∧ t - n < t'')) := by
  obtain ⟨n, r, h1, h2, h | ⟨K, B, hK⟩⟩ :=
    exists_ring (H.arcTr hS) hS.two hS.tw hS.tw' (H.letters hS) (H.ring hS)
  · exact ⟨n, r, h1, h2, Or.inl h⟩
  · have A := H.arcTr hS; have L := H.letters hS
    refine ⟨n, r, h1, h2, Or.inr ⟨K, B.Kne, B.con, hK, fun i q h1 h3 he => B.no_good A hS.two hS.tw hS.tw' L h1 h3 he, fun i v hi => ⟨fun h => ?_, fun h => ?_⟩, fun C c1 c2 c3 => ?_, B.prop9_two A hS.two hS.tw hS.tw' L, ?_,
      fun hall => B.all_arms A hS.two hS.tw hS.tw' L hall⟩⟩
    · exact B.out_K A hS.two hS.tw hS.tw' L hi h
    · exact B.in_K A hS.two hS.tw hS.tw' L hi h
    · exact B.prop9 A hS.two hS.tw hS.tw' L C c1 c2 c3
    · rintro ⟨ε, hε⟩ t ht
      by_contra hc
      push Not at hc
      exact B.prop10 A hS.two hS.tw hS.tw' L ht hc ε hε

end Hex

/-! ### The toggled graph -/

/-- the arc of `Q` that belongs to the `c`-edge at `g` -/
noncomputable def arcAt (a b c : G) (χ : G →* ℤˣ) (g : G) : (G ⧸ T0 a b) × (G ⧸ T0 a b) :=
  if χ g = -1 then ((g : G ⧸ T0 a b), ((g * c : G) : G ⧸ T0 a b)) else (((g * c : G) : G ⧸ T0 a b), (g : G ⧸ T0 a b))

/-- `F` is a 2-factor of the Cayley graph: two of the three edges at each vertex -/
structure Fac (a b c : G) (F : G → G → Prop) : Prop where
  symm : ∀ g h, F g h → F h g
  two : ∀ g, (F g (g * a) ∧ F g (g * b) ∧ ¬ F g (g * c)) ∨ (F g (g * a) ∧ ¬ F g (g * b) ∧ F g (g * c)) ∨
    (¬ F g (g * a) ∧ F g (g * b) ∧ F g (g * c))

/-- `F` joins the two vertices by a path inside their hexagon -/
def Inn (a b : G) (F : G → G → Prop) : G → G → Prop :=
  Relation.ReflTransGen fun g h => F g h ∧ (h = g * a ∨ h = g * b)

lemma Inn.swap {F : G → G → Prop} {g h : G} (hi : Inn a b F g h) : Inn b a F g h := by
  induction hi with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1, h.2.symm⟩

lemma Inn.symm (H : Hex a b c χ) {F : G → G → Prop} (hF : ∀ g h, F g h → F h g) {g h : G} (hi : Inn a b F g h) :
    Inn a b F h g := by
  induction hi with
  | refl => exact .refl
  | tail _ h ih =>
    refine Relation.ReflTransGen.head ⟨hF _ _ h.1, ?_⟩ ih
    rcases h.2 with rfl | rfl
    · left; rw [H.aa]
    · right; rw [H.bb]

/-- entry `e`, exit `ea` -/
lemma paths_a (H : Hex a b c χ) {F : G → G → Prop} (hF : Fac a b c F) {e : G} (h1 : ¬ F e (e * c))
    (h2 : ¬ F (e * a) (e * a * c)) (h3 : F (e * b) (e * b * c)) (h4 : F (e * a * b) (e * a * b * c)) :
    Inn a b F (e * b) (e * a * b) ∧ Inn a b F (e * a * b * a) (e * b * a) := by
  have p1 : F e (e * a) ∧ F e (e * b) := by have := hF.two e; tauto
  have p2 : F (e * a) (e * a * a) ∧ F (e * a) (e * a * b) := by have := hF.two (e * a); tauto
  constructor
  · refine ((Relation.ReflTransGen.single ⟨hF.symm _ _ p1.2, Or.inr (H.bb e).symm⟩).tail
      ⟨p1.1, Or.inl rfl⟩).tail ⟨p2.2, Or.inr rfl⟩
  · -- at `eab` the edge to `eaba` is missing, so `eaba` goes on to `eba`
    have q : ¬ F (e * a * b) (e * a * b * a) := by
      have := hF.two (e * a * b)
      rw [H.bb] at this
      have := hF.symm _ _ p2.2
      tauto
    have q2 : F (e * a * b * a) (e * a * b * a * b) := by
      have := hF.two (e * a * b * a)
      rw [H.aa] at this
      have h5 : ¬ F (e * a * b * a) (e * a * b) := fun h => q (hF.symm _ _ h)
      tauto
    refine Relation.ReflTransGen.single ⟨?_, Or.inr ?_⟩
    · convert q2 using 1
      have := H.br
      calc e * b * a = e * (b * a * b) * b := by simp only [← mul_assoc, H.bb]
        _ = _ := by rw [← this]; simp only [← mul_assoc]
    · have := H.br
      calc e * b * a = e * (b * a * b) * b := by simp only [← mul_assoc, H.bb]
        _ = _ := by rw [← this]; simp only [← mul_assoc]

/-- entry `e`, exit `eaba` -/
lemma paths_aba (H : Hex a b c χ) {F : G → G → Prop} (hF : Fac a b c F) {e : G} (h1 : ¬ F e (e * c))
    (h2 : ¬ F (e * a * b * a) (e * a * b * a * c)) :
    Inn a b F (e * a) (e * b) ∧ Inn a b F (e * a * b) (e * b * a) := by
  have p1 : F e (e * a) ∧ F e (e * b) := by have := hF.two e; tauto
  have p2 : F (e * a * b * a) (e * a * b * a * a) ∧ F (e * a * b * a) (e * a * b * a * b) := by
    have := hF.two (e * a * b * a); tauto
  have e1 : e * b * a = e * a * b * a * b := by
    have := H.br
    calc e * b * a = e * (b * a * b) * b := by simp only [← mul_assoc, H.bb]
      _ = _ := by rw [← this]; simp only [← mul_assoc]
  constructor
  · exact (Relation.ReflTransGen.single ⟨hF.symm _ _ p1.1, Or.inl (H.aa e).symm⟩).tail ⟨p1.2, Or.inr rfl⟩
  · rw [H.aa] at p2
    exact (Relation.ReflTransGen.single ⟨hF.symm _ _ p2.1, Or.inl rfl⟩).tail ⟨by rw [e1]; exact p2.2, Or.inr e1⟩

section Link
variable (H : Hex a b c χ) (hS : S a b c χ) {r : ℤ → G ⧸ T0 a b} {i : ℤ}
    {e x : G} (he : χ e = 1) (hx : χ x = -1) (e1 : ((e * c : G) : G ⧸ T0 a b) = r (i - 1)) (e2 : (e : G ⧸ T0 a b) = r i)
    (x1 : (x : G ⧸ T0 a b) = r i) (x2 : ((x * c : G) : G ⧸ T0 a b) = r (i + 1))
include H hS

omit hS in
lemma arcAt_odd {g : G} (h : χ g = -1) (h1 : (g : G ⧸ T0 a b) = r i) : arcAt a b c χ g = (r i, ((g * c : G) : G ⧸ T0 a b)) := by
  rw [arcAt, ite_eq_left h, h1]

omit hS in
lemma arcAt_even {g : G} (h : χ g = 1) (h1 : (g : G ⧸ T0 a b) = r i) : arcAt a b c χ g = (((g * c : G) : G ⧸ T0 a b), r i) := by
  rw [arcAt, ite_eq_right (by rw [h]; decide), h1]

/-- the `c`-edge at an even vertex is determined by the hexagon at its other end -/
lemma even_inj {g h : G} (g1 : χ g = 1) (h1 : χ h = 1) (hgh : (g : G ⧸ T0 a b) = h)
    (hc : ((g * c : G) : G ⧸ T0 a b) = ((h * c : G) : G ⧸ T0 a b)) : g = h :=
  mul_right_cancel (hS.dbl (g * c) (h * c) (by rw [H.sc, g1]) (by rw [H.sc, h1]) hc (by rw [H.cc, H.cc, hgh]))

include he hx e1 e2 x1 x2

lemma tp_iff : Tp (Aba a b c χ) r i ↔ x = e * (a * b * a) := by
  constructor
  · rintro ⟨f, f1, f2, f3, f4⟩
    obtain rfl := even_inj H hS f1 he (f3.trans e2.symm) (f2.trans e1.symm)
    exact hS.dbl _ _ hx (by rw [H.saba, f1]) (by rw [H.kaba, x1, f3]) (x2.trans f4.symm)
  · rintro rfl
    exact ⟨e, he, e1, e2, x2⟩

/-- the letter is `a` or `b`: the path with the letter `aba` that avoids entry and exit -/
lemma link_pass (hxe : x ≠ e * (a * b * a)) {w : G} (w1 : χ w = 1) (w2 : (w : G ⧸ T0 a b) = r i) (w3 : w ≠ e)
    (w4 : w * (a * b * a) ≠ x) :
    Lk (Arc a b c χ) (Aba a b c χ) r (arcAt a b c χ w) (arcAt a b c χ (w * (a * b * a))) := by
  have o : χ (w * (a * b * a)) = -1 := by rw [H.saba, w1]
  have o1 : ((w * (a * b * a) : G) : G ⧸ T0 a b) = r i := by rw [H.kaba, w2]
  rw [arcAt_even H w1 w2, arcAt_odd H o o1]
  refine .pass i _ _ (fun h => hxe ((tp_iff H hS he hx e1 e2 x1 x2).1 h)) ⟨w, w1, rfl, w2, rfl⟩ (fun h => w3 ?_) (fun h => w4 ?_)
  · exact even_inj H hS w1 he (w2.trans e2.symm) (h.trans e1.symm)
  · exact hS.dbl _ _ o hx (o1.trans x1.symm) (h.trans x2.symm)

/-- the letter is `a` or `b`: the two other vertices -/
lemma link_corner (hxe : x ≠ e * (a * b * a)) {w : G} (w1 : χ w = 1) (w2 : (w : G ⧸ T0 a b) = r i)
    (w4 : w * (a * b * a) = x) :
    Lk (Arc a b c χ) (Aba a b c χ) r (arcAt a b c χ w) (arcAt a b c χ (e * (a * b * a))) := by
  rw [arcAt_even H w1 w2, arcAt_odd H (by rw [H.saba, he]) (by rw [H.kaba, e2])]
  exact .corner i _ _ (fun h => hxe ((tp_iff H hS he hx e1 e2 x1 x2).1 h)) ⟨w, w1, rfl, w2, by rw [w4, x2]⟩ ⟨e, he, e1, e2, rfl⟩

lemma link_outs (hxe : x = e * (a * b * a)) {u v : G} (u1 : χ u = -1) (v1 : χ v = -1) (u2 : (u : G ⧸ T0 a b) = r i)
    (v2 : (v : G ⧸ T0 a b) = r i) (huv : u ≠ v) (hu : u ≠ x) (hv : v ≠ x) :
    Lk (Arc a b c χ) (Aba a b c χ) r (arcAt a b c χ u) (arcAt a b c χ v) := by
  rw [arcAt_odd H u1 u2, arcAt_odd H v1 v2]
  exact .outs i _ _ ((tp_iff H hS he hx e1 e2 x1 x2).2 hxe) ⟨u, u1, u2, rfl⟩ ⟨v, v1, v2, rfl⟩
    (fun h => huv (hS.dbl _ _ u1 v1 (u2.trans v2.symm) h)) (fun h => hu (hS.dbl _ _ u1 hx (u2.trans x1.symm) (h.trans x2.symm)))
    (fun h => hv (hS.dbl _ _ v1 hx (v2.trans x1.symm) (h.trans x2.symm)))

lemma link_inns (hxe : x = e * (a * b * a)) {u v : G} (u1 : χ u = 1) (v1 : χ v = 1) (u2 : (u : G ⧸ T0 a b) = r i)
    (v2 : (v : G ⧸ T0 a b) = r i) (huv : u ≠ v) (hu : u ≠ e) (hv : v ≠ e) :
    Lk (Arc a b c χ) (Aba a b c χ) r (arcAt a b c χ u) (arcAt a b c χ v) := by
  rw [arcAt_even H u1 u2, arcAt_even H v1 v2]
  exact .inns i _ _ ((tp_iff H hS he hx e1 e2 x1 x2).2 hxe) ⟨u * c, by rw [H.sc, u1], rfl, by rw [H.cc, u2]⟩
    ⟨v * c, by rw [H.sc, v1], rfl, by rw [H.cc, v2]⟩
    (fun h => huv (even_inj H hS u1 v1 (u2.trans v2.symm) h))
    (fun h => hu (even_inj H hS u1 he (u2.trans e2.symm) (h.trans e1.symm)))
    (fun h => hv (even_inj H hS v1 he (v2.trans e2.symm) (h.trans e1.symm)))

end Link

/-- **The toggled graph at the ring.** Let the ring enter a hexagon at the even vertex `e` and leave it
at the odd vertex `x`, and let `F` be a 2-factor whose `c`-edges in this hexagon are exactly the two that
are not used by the ring. Then `F` joins each of the four other vertices of the hexagon to another one,
inside the hexagon, and the two arcs of `Q` there are linked in the sense of `Lk`. -/
theorem links (H : Hex a b c χ) (hS : S a b c χ) {F : G → G → Prop} (hF : Fac a b c F) {r : ℤ → G ⧸ T0 a b} {i : ℤ}
    {e x : G} (he : χ e = 1) (hx : χ x = -1) (e1 : ((e * c : G) : G ⧸ T0 a b) = r (i - 1)) (e2 : (e : G ⧸ T0 a b) = r i)
    (x1 : (x : G ⧸ T0 a b) = r i) (x2 : ((x * c : G) : G ⧸ T0 a b) = r (i + 1))
    (hc : ∀ g : G, (g : G ⧸ T0 a b) = r i → (¬ F g (g * c) ↔ g = e ∨ g = x)) :
    ∀ u : G, (u : G ⧸ T0 a b) = r i → u ≠ e → u ≠ x → ∃ v : G, (v : G ⧸ T0 a b) = r i ∧ v ≠ e ∧ v ≠ x ∧ v ≠ u ∧
      Inn a b F u v ∧ Lk (Arc a b c χ) (Aba a b c χ) r (arcAt a b c χ u) (arcAt a b c χ v) := by
  have br := H.br
  -- the six vertices are different
  have na : ∀ g : G, χ g = 1 → χ (g * a) = -1 := fun g h => by rw [H.sa, h]
  have nb : ∀ g : G, χ g = 1 → χ (g * b) = -1 := fun g h => by rw [H.sb, h]
  have na' : ∀ g : G, χ g = -1 → χ (g * a) = 1 := fun g h => by rw [H.sa, h, neg_neg]
  have nb' : ∀ g : G, χ g = -1 → χ (g * b) = 1 := fun g h => by rw [H.sb, h, neg_neg]
  have opp : ∀ {g h : G}, χ g = 1 → χ h = -1 → g ≠ h := fun h1 h2 h => by rw [h, h2] at h1; exact absurd h1 (by decide)
  have ka := H.ka; have kb := H.kb
  have o1 := na e he
  have o2 := nb' _ o1
  have o3 := na _ o2
  have o4 := nb e he
  have o5 := na' _ o4
  have c1 : ((e * a : G) : G ⧸ T0 a b) = r i := by rw [ka, e2]
  have c2 : ((e * a * b : G) : G ⧸ T0 a b) = r i := by rw [kb, c1]
  have c3 : ((e * a * b * a : G) : G ⧸ T0 a b) = r i := by rw [ka, c2]
  have c4 : ((e * b : G) : G ⧸ T0 a b) = r i := by rw [kb, e2]
  have c5 : ((e * b * a : G) : G ⧸ T0 a b) = r i := by rw [ka, c4]
  have d1 : e * a ≠ e * b := fun h => H.ab (mul_left_cancel h)
  have d2 : e * a * b ≠ e := fun h => H.ab1 (by simpa [mul_assoc] using h)
  have d3 : e * b * a ≠ e := fun h => H.swap.ab1 (by simpa [mul_assoc] using h)
  have d4 : e * a * b ≠ e * b * a := fun h => H.ab2 (by simpa [mul_assoc] using h)
  have d5 : e * a * b * a ≠ e * a := fun h => d2 (by have := congrArg (· * a) h; simpa [H.aa] using this)
  have d6 : e * a * b * a ≠ e * b := fun h => d4 (by have := congrArg (· * a) h; simpa [H.aa] using this)
  have f3 : e * a * b * a = e * (a * b * a) := by simp only [mul_assoc]
  have f3' : e * a * b * a = e * b * a * b := by rw [f3, br]; simp only [mul_assoc]
  have g1 : e * b * a * (a * b * a) = e * a := by simp only [← mul_assoc, H.aa, H.bb]
  have g2 : e * a * b * (a * b * a) = e * b := by rw [br]; simp only [← mul_assoc, H.aa, H.bb]
  have all : ∀ u : G, (u : G ⧸ T0 a b) = r i → u = e ∨ u = e * a ∨ u = e * a * b ∨ u = e * a * b * a ∨ u = e * b * a ∨ u = e * b := by
    intro u hu
    have hh : u = e * (e⁻¹ * u) := by group
    rcases H.six (QuotientGroup.eq.1 (e2.trans hu.symm)) with h | h | h | h | h | h <;> rw [h] at hh <;> rw [hh] <;>
      simp [mul_assoc]
  have nc : ∀ g : G, (g : G ⧸ T0 a b) = r i → g ≠ e → g ≠ x → F g (g * c) := fun g h h1 h2 => by
    by_contra h3; rcases (hc g h).1 h3 with h | h; exacts [h1 h, h2 h]
  have he0 : ¬ F e (e * c) := (hc e e2).2 (Or.inl rfl)
  have hx0 : ¬ F x (x * c) := (hc x x1).2 (Or.inr rfl)
  rcases all x x1 with h | h | h | h | h | h
  · exact absurd h.symm (opp he hx)
  · -- the letter `a`
    subst h
    obtain ⟨p, q⟩ := paths_a H hF he0 hx0 (nc _ c4 (opp he o4).symm d1.symm) (nc _ c2 d2 (opp o2 o1))
    have hxe : e * a ≠ e * (a * b * a) := f3 ▸ d5.symm
    have l1 := link_pass H hS he hx e1 e2 x1 x2 hxe o2 c2 d2 (g2 ▸ d1.symm)
    have l2 := link_corner H hS he hx e1 e2 x1 x2 hxe o5 c5 g1
    rw [g2] at l1; rw [← f3] at l2
    intro u hu u1 u2
    rcases all u hu with h | h | h | h | h | h
    · exact absurd h u1
    · exact absurd h u2
    · subst h; exact ⟨_, c4, (opp he o4).symm, d1.symm, (opp o2 o4).symm, p.symm H hF.symm, l1⟩
    · subst h; exact ⟨_, c5, d3, opp o5 o1, opp o5 o3, q, l2.symm⟩
    · subst h; exact ⟨_, c3, (opp he o3).symm, d5, (opp o5 o3).symm, q.symm H hF.symm, l2⟩
    · subst h; exact ⟨_, c2, d2, opp o2 o1, opp o2 o4, p, l1.symm⟩
  · rw [h] at hx; exact absurd rfl (opp o2 hx)
  · -- the letter `aba`
    subst h
    obtain ⟨p, q⟩ := paths_aba H hF he0 hx0
    have l1 := link_outs H hS he hx e1 e2 x1 x2 f3 o1 o4 c1 c4 d1 d5.symm d6.symm
    have l2 := link_inns H hS he hx e1 e2 x1 x2 f3 o2 o5 c2 c5 d4 d2 d3
    intro u hu u1 u2
    rcases all u hu with h | h | h | h | h | h
    · exact absurd h u1
    · subst h; exact ⟨_, c4, (opp he o4).symm, d6.symm, d1.symm, p, l1⟩
    · subst h; exact ⟨_, c5, d3, opp o5 o3, d4.symm, q, l2⟩
    · exact absurd h u2
    · subst h; exact ⟨_, c2, d2, opp o2 o3, d4, q.symm H hF.symm, l2.symm⟩
    · subst h; exact ⟨_, c1, (opp he o1).symm, d5.symm, d1, p.symm H hF.symm, l1.symm⟩
  · rw [h] at hx; exact absurd rfl (opp o5 hx)
  · -- the letter `b`
    subst h
    have hF' : Fac b a c F := ⟨hF.symm, fun g => by have := hF.two g; tauto⟩
    obtain ⟨p, q⟩ := paths_a H.swap hF' he0 hx0 (nc _ c1 (opp he o1).symm d1) (nc _ c5 d3 (opp o5 o4))
    rw [← f3'] at q
    have hxe : e * b ≠ e * (a * b * a) := f3 ▸ d6.symm
    have l1 := link_pass H hS he hx e1 e2 x1 x2 hxe o5 c5 d3 (g1 ▸ d1)
    have l2 := link_corner H hS he hx e1 e2 x1 x2 hxe o2 c2 g2
    rw [g1] at l1; rw [← f3] at l2
    intro u hu u1 u2
    rcases all u hu with h | h | h | h | h | h
    · exact absurd h u1
    · subst h; exact ⟨_, c5, d3, opp o5 o4, opp o5 o1, p.swap, l1.symm⟩
    · subst h; exact ⟨_, c3, (opp he o3).symm, d6, (opp o2 o3).symm, (q.swap).symm H hF.symm, l2⟩
    · subst h; exact ⟨_, c2, d2, opp o2 o4, opp o2 o3, q.swap, l2.symm⟩
    · subst h; exact ⟨_, c1, (opp he o1).symm, d1, (opp o5 o1).symm, (p.swap).symm H hF.symm, l1⟩
    · exact absurd h u2

end Tutte

#print axioms Tutte.Hex.theorem6
#print axioms Tutte.links
#print axioms Tutte.Hex.section7
