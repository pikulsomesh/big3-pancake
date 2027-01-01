import ThreeEven.NoFlip
import StraightOverlap.Lift

/-! Lifting one circle from the quotient by the rotations of the overlap, if one whole point is left out
(`THREE_ORDERS.md`, section 8). -/

namespace Straight

set_option linter.unusedSectionVars false

open Finset
open Classical

variable {E E' : Type*} {Z : Hexes E} {Z' : Hexes E'} {π : E → E'} {ζ : E → E}

section
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] (C : Cover Z Z' π ζ) {P : E' → Prop}
  (W : Z'.Good P fun _ => True)
include C

lemma Cover.base_P (x : E') : P (W.sys.b x) ↔ P x := by
  have h5 := pair_P W (fun _ => 2) x
  rwa [Sys.pair_two (Y := W.sys) (st := fun _ => 2) (x := x) rfl] at h5

/-- The symmetry of the pattern over the covering. -/
theorem Cover.symm : Sys.Symm (C.good W).sys (fun x => P (π x)) ζ (fun x => W.sys.hex (π x)) where
  ζτ := C.ζτ
  ζα := C.ζα
  ζβ := C.ζβ
  ζb := C.ζbase
  ζF x := by
    change Z.Free (fun x => P (π x)) (ζ x) ↔ Z.Free (fun x => P (π x)) x
    rw [C.free, C.free, C.πζ]
  ζP x := by simp only [C.πζ]
  ζκ x := by simp only [C.πζ]
  κα x hx := by
    have hx' : W.sys.Fr (π x) := C.free.1 hx
    have e : π ((C.good W).sys.α x) = W.sys.α (π x) := C.πα x
    rw [e]; exact Sys.hex_eq hx' (Sys.hex_α hx' (W.sys.self_mem _))
  κβ x hx := by
    have hx' : W.sys.Fr (π x) := C.free.1 hx
    have e : π ((C.good W).sys.β x) = W.sys.β (π x) := C.πβ x
    rw [e]; exact Sys.hex_eq hx' (Sys.hex_β hx' (W.sys.self_mem _))
  Pτ x := (C.good W).Pτ_iff
  Pb x _ := by
    have e : π ((C.good W).sys.b x) = W.sys.b (π x) := C.πbase x
    rw [e]; exact C.base_P W (π x)
  PF x hx := hx.1

end

/-- A state of the quotient as a function of the hexagon. -/
lemma Sys.exists_hexstate [Fintype E] [DecidableEq E] {Y : Sys E} {st : E → Fin 3} (hs : Y.Inv st) :
    ∃ st' : Finset E → Fin 3, ∀ x, Y.Fr x → st' (Y.hex x) = st x := by
  refine ⟨fun h => if hh : h.Nonempty then st hh.choose else 2, fun x hx => ?_⟩
  have hh : (Y.hex x).Nonempty := ⟨x, Y.self_mem x⟩
  simp only [hh, dite_true]
  exact hs.hex hx hh.choose_spec

/-- **One circle in the quotient lifts.** The pattern of the quotient has a state with one circle, and for every
`k ≠ 1` with `k^q = 1` a state over which the only function with `f ∘ ζ = k f` is zero. No function grows by 1 along
`ζ` off the left-out vertices. Then the pattern over the covering has a state with one circle. -/
theorem Cover.lift_any [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] (C : Cover Z Z' π ζ) {P : E' → Prop}
    (W : Z'.Good P fun _ => True) {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F] {q : ℕ} (hq : 0 < q)
    (hζ : ∀ x, ζ^[q] x = x) (h1 : ∃ st, W.sys.Inv st ∧ W.sys.OC P st)
    (hc : ∀ k : F, k ^ q = 1 → k ≠ 1 → ∃ st, W.sys.Inv st ∧ ∀ f : E → F, (∀ x, f (Z.τ x) = f x) →
      (∀ x, f ((C.good W).sys.pair (fun x => st (π x)) x) = f x) → (∀ x, f (ζ x) = k * f x) →
      (∀ x, P (π x) → f x = 0) → ∀ x, f x = 0)
    (hflip : ∀ g : E → F, (∀ x, g (Z.τ x) = g x) →
      (∀ x, ¬ Z.Free (fun x => P (π x)) x → g (Z.base (fun x => P (π x)) (fun _ => True) x) = g x) →
      (∀ x, Z.Free (fun x => P (π x)) x →
        g x + (g (Z.α x) + (g (Z.β x) + (g (Z.α (Z.β x)) + (g (Z.β (Z.α x)) + g (Z.o x))))) = 0) →
      (∀ x, P (π x) → g x = 0) → ¬ ∀ x, ¬ P (π x) → g (ζ x) = g x + 1) :
    ∃ st, (C.good W).sys.Inv st ∧ (C.good W).sys.OC (fun x => P (π x)) st ∧
      ∀ x, Z.Free (fun x => P (π x)) x → st x ≠ 2 := by
  have S := C.symm W
  have hpair : ∀ (st : E' → Fin 3) (st' : Finset E' → Fin 3), (∀ x, W.sys.Fr x → st' (W.sys.hex x) = st x) →
      ∀ x, (C.good W).sys.pair (fun x => st' (W.sys.hex (π x))) x = (C.good W).sys.pair (fun x => st (π x)) x := by
    intro st st' h x
    by_cases hx : (C.good W).sys.Fr x
    · have hx' : W.sys.Fr (π x) := C.free.1 hx
      unfold Sys.pair
      simp only [h _ hx']
    · rw [Sys.pair_out hx, Sys.pair_out hx]
  refine Sys.any_lift (F := F) S hq hζ ?_ (fun c hc1 hc2 => ?_) fun g gτ gb gs gP => ?_
  · obtain ⟨st, hs, hO⟩ := h1
    obtain ⟨st', hst'⟩ := Sys.exists_hexstate hs
    refine ⟨st', fun f fτ fp fζ x y hx hy => ?_⟩
    have hit : ∀ (j : ℕ) x, f (ζ^[j] x) = f x := fun j x => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', fζ, ih]
    have hd : ∀ x y, π x = π y → f x = f y := fun x y h => by
      obtain ⟨j, rfl⟩ := C.fib x y h
      exact (hit j x).symm
    have h3 := hO (fun e => if ∃ z, π z = e ∧ f z = f x then 1 else 0) (fun e => ?_) (fun e => ?_) (π x) (π y) hx hy
    · have h4 : ∃ z, π z = π x ∧ f z = f x := ⟨x, rfl, rfl⟩
      simp only [h4, ite_true] at h3
      by_contra hne
      have h5 : ¬ ∃ z, π z = π y ∧ f z = f x := by
        rintro ⟨z, hz, hz'⟩
        exact hne (hz'.symm.trans (hd z y hz))
      simp only [h5, ite_false] at h3
      exact one_ne_zero h3
    · refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨z, hz, hz'⟩
        refine ⟨Z.τ z, ?_, (fτ z).trans hz'⟩
        rw [C.πτ, hz]; exact W.sys.ττ e
      · rintro ⟨z, hz, hz'⟩
        refine ⟨Z.τ z, ?_, (fτ z).trans hz'⟩
        rw [C.πτ, hz]; rfl
    · have hfp : ∀ z, f ((C.good W).sys.pair (fun x => st (π x)) z) = f z := fun z => by
        rw [← hpair st st' hst']; exact fp z
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨z, hz, hz'⟩
        refine ⟨(C.good W).sys.pair (fun x => st (π x)) z, ?_, (hfp z).trans hz'⟩
        rw [C.πpair W, hz, Sys.pair_pair hs]
      · rintro ⟨z, hz, hz'⟩
        refine ⟨(C.good W).sys.pair (fun x => st (π x)) z, ?_, (hfp z).trans hz'⟩
        rw [C.πpair W, hz]
  · obtain ⟨st, hs, hG⟩ := hc c hc1 hc2
    obtain ⟨st', hst'⟩ := Sys.exists_hexstate hs
    refine ⟨st', fun f fτ fp ft fP x => hG f fτ (fun z => ?_) ft fP x⟩
    rw [← hpair st st' hst']; exact fp z
  · refine hflip g gτ gb (fun x hx => ?_) gP
    have h3 := gs x hx
    have h4 : (C.good W).sys.b x = Z.o x := (C.good W).sys.b_eq x hx
    rw [h4] at h3; exact h3

end Straight
