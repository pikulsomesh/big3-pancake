import ThreeEven.NoFlip
import StraightOverlap.Lift
import StraightRot.Weights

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

/-- What is constant on the free hexagons is a function of the hexagon. -/
lemma Sys.exists_hexfun [Fintype E] [DecidableEq E] {M : Type*} {Y : Sys E} {w : E → M}
    (hw : ∀ x, Y.Fr x → w (Y.α x) = w x ∧ w (Y.β x) = w x) (d : M) :
    ∃ w' : Finset E → M, ∀ x, Y.Fr x → w' (Y.hex x) = w x := by
  refine ⟨fun h => if hh : h.Nonempty then w hh.choose else d, fun x hx => ?_⟩
  have hh : (Y.hex x).Nonempty := ⟨x, Y.self_mem x⟩
  simp only [hh, dite_true]
  have e1 := hw _ hx
  have e2 := hw _ (Y.Frα _ hx)
  have e3 := hw _ (Y.Frβ _ hx)
  have e4 := hw _ (Y.Frβ _ (Y.Frα _ hx))
  rcases Y.mem_hex.1 hh.choose_spec with e | e | e | e | e | e <;> rw [e]
  · exact e1.1
  · exact e1.2
  · rw [e3.1, e1.2]
  · rw [e2.2, e1.1]
  · rw [Y.b_eq _ hx, e4.1, e2.2, e1.1]

/-- **One circle in the quotient lifts, with weights.** The pattern of the quotient has a state with one circle, and for
every `k ≠ 1` with `k^q = 1` weights over which the only function with `f ∘ ζ = k f` is zero. No function grows by 1
along `ζ` off the left-out vertices. Then the pattern over the covering has a state with one circle. -/
theorem Cover.lift_any_wt [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] (C : Cover Z Z' π ζ) {P : E' → Prop}
    (W : Z'.Good P fun _ => True) {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F] {q : ℕ} (hq : 0 < q)
    (hζ : ∀ x, ζ^[q] x = x) (h1 : ∃ st, W.sys.Inv st ∧ W.sys.OC P st)
    (hc : ∀ k : F, k ^ q = 1 → k ≠ 1 → ∃ w : E' → F × F,
      (∀ x, W.sys.Fr x → w (Z'.α x) = w x ∧ w (Z'.β x) = w x) ∧ ∀ f : E → F,
        (C.good W).sys.Sol (fun x => w (π x)) (fun _ => True) f → (∀ x, f (ζ x) = k * f x) →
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
  refine Sys.any_lift_wt (F := F) S hq hζ ?_ (fun c hc1 hc2 => ?_) fun g gτ gb gs gP => ?_
  · obtain ⟨st, hs, hO⟩ := h1
    obtain ⟨st', hst'⟩ := Sys.exists_hexfun hs 2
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
  · obtain ⟨w, hs, hG⟩ := hc c hc1 hc2
    obtain ⟨w', hw'⟩ := Sys.exists_hexfun hs 0
    exact ⟨w', fun f hf ft fP => hG f (hf.congr fun x hx _ => ⟨trivial, (hw' _ (C.free.1 hx)).symm⟩) ft fP⟩
  · refine hflip g gτ gb (fun x hx => ?_) gP
    have h3 := gs x hx
    have h4 : (C.good W).sys.b x = Z.o x := (C.good W).sys.b_eq x hx
    rw [h4] at h3; exact h3

/-- **Weights from a larger symmetry.** `σ'` is a symmetry of the quotient and `σ` lies over it, with `σ^r = ζ`. If for
every `μ` with `μ^r = k` some state of the quotient that is constant along `σ'` leaves only zero among the functions with
`f ∘ σ = μ f`, then some weights leave only zero among the functions with `f ∘ ζ = k f`. -/
theorem Cover.weights_of [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] (C : Cover Z Z' π ζ) {P : E' → Prop}
    (W : Z'.Good P fun _ => True) {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F] {σ : E → E} {σ' : E' → E'}
    (στ : ∀ x, σ (Z.τ x) = Z.τ (σ x)) (σα : ∀ x, σ (Z.α x) = Z.α (σ x)) (σβ : ∀ x, σ (Z.β x) = Z.β (σ x))
    (πσ : ∀ x, π (σ x) = σ' (π x)) (σP : ∀ y, P (σ' y) ↔ P y) {r : ℕ} (hr : 0 < r) (hσ : ∀ x, σ^[r] x = ζ x) {k : F}
    (h : ∀ μ : F, μ ^ r = k → ∃ st : E' → Fin 3, W.sys.Inv st ∧ (∀ y, st (σ' y) = st y) ∧ ∀ f : E → F,
      (∀ x, f (Z.τ x) = f x) → (∀ x, f ((C.good W).sys.pair (fun x => st (π x)) x) = f x) →
      (∀ x, f (σ x) = μ * f x) → (∀ x, P (π x) → f x = 0) → ∀ x, f x = 0) :
    ∃ w : E' → F × F, (∀ x, W.sys.Fr x → w (Z'.α x) = w x ∧ w (Z'.β x) = w x) ∧ ∀ f : E → F,
      (C.good W).sys.Sol (fun x => w (π x)) (fun _ => True) f → (∀ x, f (ζ x) = k * f x) →
      (∀ x, P (π x) → f x = 0) → ∀ x, f x = 0 := by
  have hP : ∀ x, P (π (σ x)) ↔ P (π x) := fun x => by rw [πσ, σP]
  have cα : ∀ y, W.sys.Fr y → W.sys.cla σ' (Z'.α y) = W.sys.cla σ' y := fun y hy =>
    (Sys.cla_eq (Or.inl ⟨hy, Or.inl rfl⟩)).symm
  have cβ : ∀ y, W.sys.Fr y → W.sys.cla σ' (Z'.β y) = W.sys.cla σ' y := fun y hy =>
    (Sys.cla_eq (Or.inl ⟨hy, Or.inr rfl⟩)).symm
  have S : Sys.Symm (C.good W).sys (fun x => P (π x)) σ (fun x => W.sys.cla σ' (π x)) :=
    { ζτ := στ
      ζα := σα
      ζβ := σβ
      ζb := fun x => by
        change σ (Z.base (fun x => P (π x)) (fun _ => True) x) = Z.base (fun x => P (π x)) (fun _ => True) (σ x)
        have e3 : σ (Z.o x) = Z.o (σ x) := by simp only [Hexes.o, σα, σβ]
        simp only [Hexes.base, ← σα, ← σβ, ← e3, hP]
        split_ifs <;> rfl
      ζF := fun x => by
        change Z.Free (fun x => P (π x)) (σ x) ↔ Z.Free (fun x => P (π x)) x
        simp only [Hexes.Free, ← σα, ← σβ, hP]
      ζP := hP
      ζκ := fun x => by rw [πσ]; exact (Sys.cla_eq (Or.inr rfl)).symm
      κα := fun x hx => by
        have e : π ((C.good W).sys.α x) = Z'.α (π x) := C.πα x
        rw [e]; exact cα _ (C.free.1 hx)
      κβ := fun x hx => by
        have e : π ((C.good W).sys.β x) = Z'.β (π x) := C.πβ x
        rw [e]; exact cβ _ (C.free.1 hx)
      Pτ := (C.symm W).Pτ
      Pb := (C.symm W).Pb
      PF := fun x hx => hx.1 }
  obtain ⟨w, hw⟩ := Sys.Symm.weights (F := F) (c := k) S hr hσ fun μ hμ => by
    obtain ⟨st, hs, hσ', hG⟩ := h μ hμ
    obtain ⟨st', hst'⟩ := Sys.cla_fac (Y := W.sys) (σ := σ') st (by
      rintro x y (⟨hF, rfl | rfl⟩ | rfl)
      · exact (hs x hF).1.symm
      · exact (hs x hF).2.symm
      · exact (hσ' x).symm) 2
    refine ⟨fun h => Sys.wt F (st' h), fun f hf hs' => funext fun x => ?_⟩
    simp only [hst'] at hs'
    obtain ⟨s1, s2⟩ := (Sys.sol_state (C.inv W hs)).1 hs'
    exact hG f s1 s2 hf.1 hf.2 x
  exact ⟨fun y => w (W.sys.cla σ' y), fun y hy => ⟨congrArg w (cα y hy), congrArg w (cβ y hy)⟩, fun f hf ft fP x =>
    congrFun (hw f ⟨ft, fP⟩ hf) x⟩

end Straight
