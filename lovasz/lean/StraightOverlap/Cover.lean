import Straight.Odd

/-! Coverings of systems of hexagons, and lifting one circle through a covering of 2-power degree
(`STRAIGHT_OVERLAP.md`, sections 1 and 2). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

/-- One step along a point: the opposite vertex of the hexagon, then the link. -/
def Hexes.ρ {E : Type*} (Z : Hexes E) (x : E) : E := Z.τ (Z.o x)

lemma Hexes.ρ_injective {E : Type*} (Z : Hexes E) : Function.Injective Z.ρ := fun x y h => by
  have h1 := congrArg (fun z => Z.o (Z.τ z)) h
  simpa only [Hexes.ρ, Z.ττ, Z.oo] using h1

/-! ### The vertices of one point, in order -/

section Enum
variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ}
  (H : Circles Z pt n) {χ : E → ZMod 2}
include H

/-- The vertices of one side at a point are `x₀, ρ x₀, ..., ρⁿ⁻¹ x₀`. -/
lemma Circles.enum (χτ : ∀ x, χ (Z.τ x) = χ x + 1) (χo : ∀ x, χ (Z.o x) = χ x + 1) (x₀ : E) :
    Set.InjOn (fun j => Z.ρ^[j] x₀) (range n : Set ℕ) ∧
      (univ.filter fun x => pt x = pt x₀ ∧ χ x = χ x₀) = (range n).image (fun j => Z.ρ^[j] x₀) ∧
      Z.ρ^[n] x₀ = x₀ := by
  have z1 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
  have z2 : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  have z3 : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
  have hper : x₀ ∈ Function.periodicPts Z.ρ := Z.ρ_injective.mem_periodicPts x₀
  set p := Function.minimalPeriod Z.ρ x₀ with hp
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hpp : Z.ρ^[p] x₀ = x₀ := Function.iterate_minimalPeriod
  have hpt : ∀ j, pt (Z.ρ^[j] x₀) = pt x₀ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Hexes.ρ, H.pτ, H.po, ih]
  have hχ : ∀ j, χ (Z.ρ^[j] x₀) = χ x₀ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Hexes.ρ, χτ, χo, ih, z1]
  -- the orbit of `x₀`
  let O : E → Prop := fun x => ∃ j, x = Z.ρ^[j] x₀
  have hO1 : ∀ x, O x → O (Z.o (Z.τ x)) := by
    rintro x ⟨j, rfl⟩
    refine ⟨j + (p - 1), Z.ρ_injective ?_⟩
    rw [← Function.iterate_succ_apply' Z.ρ, show (j + (p - 1)).succ = j + p by omega,
      Function.iterate_add_apply, hpp, Hexes.ρ, Z.oo, Z.ττ]
  have hO2 : ∀ x, O (Z.o x) → O (Z.τ x) := by
    rintro x ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply', ← hj, Hexes.ρ, Z.oo]
  have hall : ∀ x, pt x = pt x₀ → O x ∨ O (Z.o x) := by
    have step : ∀ x, (O x ∨ O (Z.o x)) → (O (Z.τ x) ∨ O (Z.o (Z.τ x))) := by
      rintro x (h | h)
      exacts [Or.inr (hO1 x h), Or.inl (hO2 x h)]
    have hc := H.circ (fun x => if O x ∨ O (Z.o x) then (1 : ZMod 2) else 0) (pt x₀)
      (fun x _ => by
        have : (O (Z.τ x) ∨ O (Z.o (Z.τ x))) ↔ (O x ∨ O (Z.o x)) :=
          ⟨fun h => by have := step _ h; rwa [Z.ττ] at this, step x⟩
        simp only [this])
      (fun x _ => by
        have : (O (Z.o x) ∨ O (Z.o (Z.o x))) ↔ (O x ∨ O (Z.o x)) := by rw [Z.oo]; exact or_comm
        simp only [this])
    intro x hx
    by_contra h
    have h1 := hc x x₀ hx rfl
    have h2 : O x₀ ∨ O (Z.o x₀) := Or.inl ⟨0, rfl⟩
    simp only [h, h2, ite_true, ite_false] at h1
    exact absurd h1 (by decide)
  have hset : (univ.filter fun x => pt x = pt x₀ ∧ χ x = χ x₀) =
      (range p).image fun j => Z.ρ^[j] x₀ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hall x h1 with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact ⟨j % p, Nat.mod_lt _ hp0, by rw [hj, hp, Function.iterate_mod_minimalPeriod_eq]⟩
      · exfalso
        have h3 := hχ j
        rw [← hj, χo, h2] at h3
        exact z2 _ h3
    · rintro ⟨j, -, rfl⟩
      exact ⟨hpt j, hχ j⟩
  have hinj : Set.InjOn (fun j => Z.ρ^[j] x₀) (range p : Set ℕ) := by
    have := Function.iterate_injOn_Iio_minimalPeriod (f := Z.ρ) (x := x₀)
    intro i hi j hj hij
    exact this (by simpa using hi) (by simpa using hj) hij
  -- half of the vertices of a point are on one side
  have hcard : (univ.filter fun x => pt x = pt x₀ ∧ χ x = χ x₀).card = n := by
    have h1 := H.fib (pt x₀)
    have h2 : (univ.filter fun x => pt x = pt x₀ ∧ χ x = χ x₀).card =
        (univ.filter fun x => pt x = pt x₀ ∧ ¬ χ x = χ x₀).card := by
      refine card_nbij' Z.τ Z.τ ?_ ?_ (fun x _ => Z.ττ x) (fun x _ => Z.ττ x)
      · intro x hx
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        exact ⟨(H.pτ x).trans hx.1, by rw [χτ, hx.2]; exact z2 _⟩
      · intro x hx
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
        exact ⟨(H.pτ x).trans hx.1, by rw [χτ]; exact z3 _ _ hx.2⟩
    have h3 := card_filter_add_card_filter_not (s := univ.filter fun x => pt x = pt x₀)
      (fun x => χ x = χ x₀)
    rw [filter_filter, filter_filter, h1] at h3
    omega
  have hpn : p = n := by
    rw [← hcard, hset, card_image_of_injOn hinj, card_range]
  rw [← hpn]
  exact ⟨hinj, hset, hpp⟩

end Enum

/-! ### Coverings -/

/-- `π` maps links and hexagons to links and hexagons, and its fibres are the orbits of a symmetry
`ζ`. -/
structure Cover {E E' : Type*} (Z : Hexes E) (Z' : Hexes E') (π : E → E') (ζ : E → E) : Prop where
  surj : Function.Surjective π
  πτ : ∀ x, π (Z.τ x) = Z'.τ (π x)
  πα : ∀ x, π (Z.α x) = Z'.α (π x)
  πβ : ∀ x, π (Z.β x) = Z'.β (π x)
  ζτ : ∀ x, ζ (Z.τ x) = Z.τ (ζ x)
  ζα : ∀ x, ζ (Z.α x) = Z.α (ζ x)
  ζβ : ∀ x, ζ (Z.β x) = Z.β (ζ x)
  πζ : ∀ x, π (ζ x) = π x
  fib : ∀ x y, π x = π y → ∃ j : ℕ, y = ζ^[j] x

namespace Cover
variable {E E' : Type*} {Z : Hexes E} {Z' : Hexes E'} {π : E → E'} {ζ : E → E}
  (C : Cover Z Z' π ζ) {P : E' → Prop}
include C

lemma πo (x : E) : π (Z.o x) = Z'.o (π x) := by simp only [Hexes.o, C.πα, C.πβ]

lemma ζo (x : E) : ζ (Z.o x) = Z.o (ζ x) := by simp only [Hexes.o, C.ζα, C.ζβ]

lemma πρ (x : E) : π (Z.ρ x) = Z'.ρ (π x) := by simp only [Hexes.ρ, C.πτ, C.πo]

lemma πρj (j : ℕ) (x : E) : π (Z.ρ^[j] x) = Z'.ρ^[j] (π x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', C.πρ, ih]

lemma free {x : E} : Z.Free (fun x => P (π x)) x ↔ Z'.Free P (π x) := by
  simp only [Hexes.Free, C.πα, C.πβ]

lemma good (W : Z'.Good P fun _ => True) : Z.Good (fun x => P (π x)) fun _ => True where
  Pτ x h := by rw [C.πτ]; exact W.Pτ _ h
  Po x h := by rw [C.πo]; exact W.Po _ h
  Pα x h := by rw [C.πα]; exact W.Pα _ h
  Pβ x h := by rw [C.πβ]; exact W.Pβ _ h
  crα _ h := h
  crβ _ h := h

lemma πbase (x : E) :
    π (Z.base (fun x => P (π x)) (fun _ => True) x) = Z'.base P (fun _ => True) (π x) := by
  unfold Hexes.base
  simp only [C.πα, C.πβ, ite_true]
  split_ifs <;> simp only [C.πo, C.πα, C.πβ]

lemma ζbase (x : E) : ζ (Z.base (fun x => P (π x)) (fun _ => True) x) =
    Z.base (fun x => P (π x)) (fun _ => True) (ζ x) := by
  unfold Hexes.base
  simp only [C.πα, C.πβ, C.πζ, ite_true]
  split_ifs <;> simp only [C.ζo, C.ζα, C.ζβ]

variable [Fintype E] [Fintype E'] (W : Z'.Good P fun _ => True) (st : E' → Fin 3)

/-- The lifted state. -/
lemma inv {st : E' → Fin 3} (hs : W.sys.Inv st) : (C.good W).sys.Inv fun x => st (π x) := by
  intro x hx
  have h := hs (π x) (C.free.1 hx)
  constructor
  · change st (π (Z.α x)) = _; rw [C.πα]; exact h.1
  · change st (π (Z.β x)) = _; rw [C.πβ]; exact h.2

lemma πpair (x : E) :
    π ((C.good W).sys.pair (fun x => st (π x)) x) = W.sys.pair st (π x) := by
  have hF : (C.good W).sys.Fr x ↔ W.sys.Fr (π x) := C.free
  unfold Sys.pair
  simp only [hF]
  split_ifs
  exacts [C.πα x, C.πβ x, C.πbase x]

lemma ζpair (x : E) : ζ ((C.good W).sys.pair (fun x => st (π x)) x) =
    (C.good W).sys.pair (fun x => st (π x)) (ζ x) := by
  have hF : (C.good W).sys.Fr (ζ x) ↔ (C.good W).sys.Fr x := by
    change Z.Free (fun x => P (π x)) (ζ x) ↔ Z.Free (fun x => P (π x)) x
    rw [C.free, C.free, C.πζ]
  unfold Sys.pair
  simp only [hF, C.πζ]
  split_ifs
  exacts [C.ζα x, C.ζβ x, C.ζbase x]

lemma ζj {f : E → ZMod 2} (h : ∀ x, ¬ P (π x) → f (ζ x) = f x + 1) (j : ℕ) {x : E}
    (hx : ¬ P (π x)) : f (ζ^[j] x) = f x + j ∧ ¬ P (π (ζ^[j] x)) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [Function.iterate_succ_apply', h _ ih.2, ih.1, C.πζ]
    exact ⟨by push_cast; ring, ih.2⟩

end Cover

end Straight
