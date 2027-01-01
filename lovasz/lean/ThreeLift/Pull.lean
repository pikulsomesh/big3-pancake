import ThreeRefl.Pat
import ThreeLift.Repair
import ThreeLift.AnyLift

/-! Patterns pulled back along a covering, and the lifting of one circle from the quotient
(`THREE_ORDERS.md`, section 7). -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace ThreeRefl

open Straight

variable {E E' : Type*} {Z : Hexes E} {Z' : Hexes E'} {Q A : E → Prop}

/-- `Z'` lies over `Z`. -/
structure Cover (Z' : Hexes E') (Z : Hexes E) (π : E' → E) : Prop where
  τ : ∀ x, π (Z'.τ x) = Z.τ (π x)
  α : ∀ x, π (Z'.α x) = Z.α (π x)
  β : ∀ x, π (Z'.β x) = Z.β (π x)

section
variable {π : E' → E} (hπ : Cover Z' Z π)
include hπ

lemma Cover.o (x : E') : π (Z'.o x) = Z.o (π x) := by simp only [Hexes.o, hπ.α, hπ.β]

/-- The pattern over the covering. -/
lemma Pat.pull (W : Pat Z Q A) : Pat Z' (fun x => Q (π x)) (fun x => A (π x)) where
  Qτ x h := by rw [hπ.τ]; exact W.Qτ _ h
  AQ x h := W.AQ _ h
  Aα x h := by rw [hπ.α]; exact W.Aα _ h
  Aβ x h := by rw [hπ.β]; exact W.Aβ _ h
  Ao x h := by rw [hπ.o]; exact W.Ao _ h
  Io x h h' := by rw [hπ.o]; exact W.Io _ h h'
  Iα x h h' := by rw [hπ.α]; exact W.Iα _ h h'
  Iβ x h h' := by rw [hπ.β]; exact W.Iβ _ h h'

lemma base_pull (x : E') : π (base Z' (fun x => Q (π x)) (fun x => A (π x)) x) = base Z Q A (π x) := by
  unfold base
  simp only [hπ.α, hπ.β, hπ.o]
  split_ifs <;> simp only [hπ.α, hπ.β, hπ.o]

lemma free_pull (x : E') : Free Z' (fun x => Q (π x)) x ↔ Free Z Q (π x) := by
  simp only [Free, hπ.α, hπ.β, hπ.o]

omit hπ in
/-- A symmetry that fixes the points below respects the pairs. -/
lemma base_comm {ζ : E' → E'} (ζα : ∀ x, ζ (Z'.α x) = Z'.α (ζ x)) (ζβ : ∀ x, ζ (Z'.β x) = Z'.β (ζ x))
    (πζ : ∀ x, π (ζ x) = π x) (hπ : Cover Z' Z π) (x : E') :
    ζ (base Z' (fun x => Q (π x)) (fun x => A (π x)) x) = base Z' (fun x => Q (π x)) (fun x => A (π x)) (ζ x) := by
  have ζo : ∀ x, ζ (Z'.o x) = Z'.o (ζ x) := fun x => by simp only [Hexes.o, ζα, ζβ]
  unfold base
  simp only [hπ.α, hπ.β, hπ.o, πζ]
  split_ifs <;> simp only [ζα, ζβ, ζo]

end

/-- The pairs do not join left-out vertices to others. -/
lemma Pat.base_Q (W : Pat Z Q A) (x : E) : Q (base Z Q A x) ↔ Q x := by
  rcases W.cases x with ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, h1⟩ | ⟨h, h1, h2, h3⟩ | h | ⟨h, h1, h2, h3⟩
  · rw [Pat.base_A h hA]; exact iff_of_true (W.AQ _ (W.Aα _ hA)) h
  · rw [Pat.base_I h hA]; exact iff_of_true (W.Io _ h hA) h
  · rw [Pat.base_α h h1]; exact iff_of_false (W.nQβ h1) h
  · rw [Pat.base_β h h1 h2 h3]; exact iff_of_false (W.Iα _ h2 h3) h
  · obtain ⟨e, h1, -, h3⟩ := W.base_o h
    rw [e]; exact iff_of_false h3 h1
  · rw [Pat.base_else h h1 h2 h3]; exact iff_of_false (fun h4 => h3 (W.Qo h h4)) h

section
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] {π : E' → E} {ζ : E' → E'}
  (W : Pat Z Q A) (hπ : Cover Z' Z π) (πζ : ∀ x, π (ζ x) = π x) (ζτ : ∀ x, ζ (Z'.τ x) = Z'.τ (ζ x))
  (ζα : ∀ x, ζ (Z'.α x) = Z'.α (ζ x)) (ζβ : ∀ x, ζ (Z'.β x) = Z'.β (ζ x))
include πζ ζα ζβ

theorem Cover.over (fib : ∀ x y, π x = π y → ∃ j : ℕ, y = ζ^[j] x) (surj : Function.Surjective π) : Sys.Over (W.pull hπ).sys W.sys π ζ where
  πτ := hπ.τ
  πα := hπ.α
  πβ := hπ.β
  πb := base_pull hπ
  πF := free_pull hπ
  πζ := πζ
  ζb := base_comm ζα ζβ πζ hπ
  fib := fib
  surj := surj

include ζτ in
theorem Cover.symm : Sys.Symm (W.pull hπ).sys (fun x => Q (π x)) ζ (fun x => W.sys.hex (π x)) where
  ζτ := ζτ
  ζα := ζα
  ζβ := ζβ
  ζb := base_comm ζα ζβ πζ hπ
  ζF x := by
    change Free Z' (fun x => Q (π x)) (ζ x) ↔ Free Z' (fun x => Q (π x)) x
    rw [free_pull hπ, free_pull hπ, πζ]
  ζP x := by simp only [πζ]
  ζκ x := by simp only [πζ]
  κα x hx := by
    have hx' : W.sys.Fr (π x) := (free_pull hπ x).1 hx
    have e : π ((W.pull hπ).sys.α x) = W.sys.α (π x) := hπ.α x
    rw [e]; exact Sys.hex_eq hx' (Sys.hex_α hx' (W.sys.self_mem _))
  κβ x hx := by
    have hx' : W.sys.Fr (π x) := (free_pull hπ x).1 hx
    have e : π ((W.pull hπ).sys.β x) = W.sys.β (π x) := hπ.β x
    rw [e]; exact Sys.hex_eq hx' (Sys.hex_β hx' (W.sys.self_mem _))
  Pτ x := (W.pull hπ).Qτ_iff
  Pb x _ := (W.pull hπ).base_Q x
  PF x hx := hx.1

end

/-- A state of the quotient as a function of the hexagon. -/
lemma exists_hexstate [Fintype E] [DecidableEq E] {Y : Sys E} {st : E → Fin 3} (hs : Y.Inv st) :
    ∃ st' : Finset E → Fin 3, ∀ x, Y.Fr x → st' (Y.hex x) = st x := by
  refine ⟨fun h => if hh : h.Nonempty then st hh.choose else 2, fun x hx => ?_⟩
  have hh : (Y.hex x).Nonempty := ⟨x, Y.self_mem x⟩
  simp only [hh, dite_true]
  exact hs.hex hx hh.choose_spec

/-- **One circle in the quotient lifts.** The pattern of the quotient has a state with one circle, and for every
`c ≠ 1` with `c^q = 1` a state for which all bags are good. No function grows by 1 along `ζ` off the left-out vertices, if
it vanishes on them, is constant on the links and on the pairs off the free hexagons, and has sum zero on every free
hexagon. Then the pattern over the covering has a state with one circle, and every free hexagon is in one of its two
states. -/
theorem lift_pattern [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] {π : E' → E} {ζ : E' → E'}
    (W : Pat Z Q A) (hπ : Cover Z' Z π) (πζ : ∀ x, π (ζ x) = π x) (ζτ : ∀ x, ζ (Z'.τ x) = Z'.τ (ζ x))
    (ζα : ∀ x, ζ (Z'.α x) = Z'.α (ζ x)) (ζβ : ∀ x, ζ (Z'.β x) = Z'.β (ζ x))
    (fib : ∀ x y, π x = π y → ∃ j : ℕ, y = ζ^[j] x)
    {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F] {q : ℕ} (hq : 0 < q) (hζ : ∀ x, ζ^[q] x = x)
    {V : Type*} (bag : E → V) (h1 : ∃ st, W.sys.Inv st ∧ W.sys.OC Q st)
    (hc : ∀ c : F, c ^ q = 1 → c ≠ 1 → ∃ st, W.sys.Inv st ∧
      Sys.Good (W.pull hπ).sys π ζ Q bag st c Set.univ)
    (hflip : ∀ g : E' → F, (∀ x, g (Z'.τ x) = g x) →
      (∀ x, ¬ Free Z Q (π x) → g (base Z' (fun x => Q (π x)) (fun x => A (π x)) x) = g x) →
      (∀ x, Free Z Q (π x) →
        g x + (g (Z'.α x) + (g (Z'.β x) + (g (Z'.α (Z'.β x)) + (g (Z'.β (Z'.α x)) + g (Z'.o x))))) = 0) →
      (∀ x, Q (π x) → g x = 0) → ¬ ∀ x, ¬ Q (π x) → g (ζ x) = g x + 1) :
    ∃ st, (W.pull hπ).sys.Inv st ∧ (W.pull hπ).sys.OC (fun x => Q (π x)) st ∧
      ∀ x, Free Z' (fun x => Q (π x)) x → st x ≠ 2 := by
  have S := Cover.symm W hπ πζ ζτ ζα ζβ
  have hpair : ∀ (st : E → Fin 3) (st' : Finset E → Fin 3), (∀ x, W.sys.Fr x → st' (W.sys.hex x) = st x) →
      ∀ x, (W.pull hπ).sys.pair (fun x => st' (W.sys.hex (π x))) x = (W.pull hπ).sys.pair (fun x => st (π x)) x := by
    intro st st' h x
    by_cases hx : (W.pull hπ).sys.Fr x
    · have hx' : W.sys.Fr (π x) := (free_pull hπ x).1 hx
      unfold Sys.pair
      simp only [h _ hx']
    · rw [Sys.pair_out hx, Sys.pair_out hx]
  refine Sys.any_lift (F := F) S hq hζ ?_ (fun c hc1 hc2 => ?_) fun g gτ gb gs gP => ?_
  · obtain ⟨st, hs, hO⟩ := h1
    obtain ⟨st', hst'⟩ := exists_hexstate hs
    refine ⟨st', fun f fτ fp fζ x y hx hy => ?_⟩
    have hit : ∀ (j : ℕ) x, f (ζ^[j] x) = f x := fun j x => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', fζ, ih]
    have hd : ∀ x y, π x = π y → f x = f y := fun x y h => by
      obtain ⟨j, rfl⟩ := fib x y h
      exact (hit j x).symm
    -- the set where `f` has the value `f x`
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
        refine ⟨Z'.τ z, ?_, (fτ z).trans hz'⟩
        rw [hπ.τ, hz]; exact W.sys.ττ e
      · rintro ⟨z, hz, hz'⟩
        refine ⟨Z'.τ z, ?_, (fτ z).trans hz'⟩
        rw [hπ.τ, hz]; rfl
    · have hpp : ∀ z, π ((W.pull hπ).sys.pair (fun x => st (π x)) z) = W.sys.pair st (π z) := fun z => by
        by_cases hz : (W.pull hπ).sys.Fr z
        · have hz' : W.sys.Fr (π z) := (free_pull hπ z).1 hz
          rcases Sys.fin3 (st (π z)) with h0 | h0 | h0
          · rw [Sys.pair_zero hz h0, Sys.pair_zero hz' h0]; exact hπ.α z
          · rw [Sys.pair_one hz h0, Sys.pair_one hz' h0]; exact hπ.β z
          · rw [Sys.pair_two (Y := W.sys) h0, Sys.pair_two (Y := (W.pull hπ).sys) (st := fun x => st (π x)) h0]
            exact base_pull hπ z
        · rw [Sys.pair_out hz, Sys.pair_out fun hz' => hz ((free_pull hπ z).2 hz')]
          exact base_pull hπ z
      have hfp : ∀ z, f ((W.pull hπ).sys.pair (fun x => st (π x)) z) = f z := fun z => by
        rw [← hpair st st' hst']; exact fp z
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨z, hz, hz'⟩
        refine ⟨(W.pull hπ).sys.pair (fun x => st (π x)) z, ?_, (hfp z).trans hz'⟩
        rw [hpp, hz, Sys.pair_pair hs]
      · rintro ⟨z, hz, hz'⟩
        refine ⟨(W.pull hπ).sys.pair (fun x => st (π x)) z, ?_, (hfp z).trans hz'⟩
        rw [hpp, hz]
  · obtain ⟨st, hs, hG⟩ := hc c hc1 hc2
    obtain ⟨st', hst'⟩ := exists_hexstate hs
    refine ⟨st', fun f fτ fp ft fP x => hG f ⟨fτ, fun z _ => ?_, ft, fP⟩ x trivial⟩
    rw [← hpair st st' hst']; exact fp z
  · refine hflip g gτ (fun x hx => gb x fun h => hx ((free_pull hπ x).1 h)) (fun x hx => ?_) gP
    have hx' : (W.pull hπ).sys.Fr x := (free_pull hπ x).2 hx
    have h3 := gs x hx'
    have h4 : (W.pull hπ).sys.b x = Z'.o x := (W.pull hπ).base_free ((free_pull hπ x).2 hx)
    rw [h4] at h3; exact h3

end ThreeRefl
