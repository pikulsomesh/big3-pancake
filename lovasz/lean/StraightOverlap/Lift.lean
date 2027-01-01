import StraightOverlap.Two

/-! Lifting one circle through a covering of 2-power degree (`STRAIGHT_OVERLAP.md`, section 2). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

/-- The pairing of a state maps `P` to itself. -/
lemma pair_P {E : Type*} [Fintype E] {Z : Hexes E} {P : E → Prop} (W : Z.Good P fun _ => True)
    (st : E → Fin 3) (x : E) : P (W.sys.pair st x) ↔ P x := by
  by_cases hF : Z.Free P x
  · refine iff_of_false ?_ hF.1
    have hF' : W.sys.Fr x := hF
    rcases Sys.fin3 (st x) with h0 | h0 | h0
    · rw [Sys.pair_zero hF' h0]; exact hF.2.1
    · rw [Sys.pair_one hF' h0]; exact hF.2.2
    · rw [Sys.pair_two h0]; exact (Sys.Frb hF').1
  · rw [Sys.pair_out (Y := W.sys) hF]
    change P (Z.base P (fun _ => True) x) ↔ P x
    by_cases h1 : P x
    · rw [Hexes.base_P h1]; exact iff_of_true (W.Po _ h1) h1
    · exact iff_of_false (base_side W h1 hF).2 h1

variable {E E' : Type u} [Fintype E] [Fintype E'] {Z : Hexes E} {Z' : Hexes E'} {π : E → E'}
  {ζ : E → E}

/-- The functions that are constant on links and pairs and do not change under `ζ` come from below. -/
lemma Cover.descend (C : Cover Z Z' π ζ) {P : E' → Prop} (W : Z'.Good P fun _ => True)
    {st : E' → Fin 3} (h : W.sys.OC P st) {g : E → ZMod 2} (gτ : ∀ x, g (Z.τ x) = g x)
    (gp : ∀ x, g ((C.good W).sys.pair (fun x => st (π x)) x) = g x) (gζ : ∀ x, g (ζ x) = g x)
    {x y : E} (hx : ¬ P (π x)) (hy : ¬ P (π y)) : g x = g y := by
  have hj : ∀ (j : ℕ) x, g (ζ^[j] x) = g x := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', gζ, ih]
  let s : E' → E := Function.surjInv C.surj
  have hg : ∀ x, g (s (π x)) = g x := fun x => by
    obtain ⟨j, hj'⟩ := C.fib x (s (π x)) (Function.surjInv_eq C.surj _).symm
    rw [hj', hj]
  have key := h (fun x' => g (s x')) (fun x' => ?_) (fun x' => ?_) (π x) (π y) hx hy
  · simpa only [hg] using key
  · obtain ⟨z, rfl⟩ := C.surj x'
    change g (s (Z'.τ (π z))) = _
    rw [← C.πτ, hg, gτ, hg]
  · obtain ⟨z, rfl⟩ := C.surj x'
    rw [← C.πpair W st, hg, gp, hg]

/-- The difference of a function along `ζ`. -/
def dif {E : Type*} (ζ : E → E) (f : E → ZMod 2) (x : E) : ZMod 2 := f (ζ x) + f x

lemma dif_iter {E : Type*} (ζ : E → E) (i : ℕ) (f : E → ZMod 2) (x : E) :
    (dif ζ)^[2 ^ i] f x = f (ζ^[2 ^ i] x) + f x := by
  induction i generalizing f x with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, ih, Function.iterate_add_apply]
    linear_combination zz (f (ζ^[2 ^ i] x))

/-- **Lifting one circle, 2-power degree.** Let the symmetry `ζ` of a covering have order dividing
`2ⁱ`, and let it be a turn of every point by `m` steps, where `m` is the number of hexagons at a
point below. If the number of points is even, a state that leaves one circle below still leaves one
circle when it is lifted. -/
theorem Cover.lift_two {Q : Type u} [Fintype Q] [Nonempty E'] (C : Cover Z Z' π ζ) {pt : E' → Q}
    {m : ℕ} (H : Circles Z' pt m) {χ : E' → ZMod 2} (χτ : ∀ x, χ (Z'.τ x) = χ x + 1)
    (χα : ∀ x, χ (Z'.α x) = χ x + 1) (χβ : ∀ x, χ (Z'.β x) = χ x + 1)
    (hv : Even (Fintype.card Q)) {P₀ : Q} (W : Z'.Good (fun x => pt x = P₀) fun _ => True)
    {st : E' → Fin 3} (hs : W.sys.Inv st)
    (h2 : ∀ x, Z'.Free (fun x => pt x = P₀) x → st x ≠ 2)
    (hρ : ∀ x, Z.ρ^[m] x = ζ x ∨ ζ (Z.ρ^[m] x) = x) {i : ℕ} (hζ : ∀ x, ζ^[2 ^ i] x = x)
    (h : W.sys.OC (fun x => pt x = P₀) st) :
    (C.good W).sys.OC (fun x => pt (π x) = P₀) fun x => st (π x) := by
  intro f fτ fp
  replace fτ : ∀ x, f (Z.τ x) = f x := fτ
  -- make `f` zero on `P₀`, and take differences along `ζ`
  let f₀ : E → ZMod 2 := fun x => if pt (π x) = P₀ then 0 else f x
  let F : ℕ → E → ZMod 2 := fun j => (dif ζ)^[j] f₀
  have hF : ∀ j x, F (j + 1) x = F j (ζ x) + F j x := fun j x => by
    change (dif ζ)^[j + 1] f₀ x = _
    rw [Function.iterate_succ_apply']; rfl
  have F1 : ∀ j x, F j (Z.τ x) = F j x := by
    intro j
    induction j with
    | zero =>
      intro x
      change (if pt (π (Z.τ x)) = P₀ then 0 else f (Z.τ x)) = if pt (π x) = P₀ then 0 else f x
      rw [C.πτ, H.pτ, fτ]
    | succ j ih => intro x; rw [hF, hF, C.ζτ, ih, ih]
  have F2 : ∀ j x, F j ((C.good W).sys.pair (fun x => st (π x)) x) = F j x := by
    intro j
    induction j with
    | zero =>
      intro x
      have h3 : pt (π ((C.good W).sys.pair (fun x => st (π x)) x)) = P₀ ↔ pt (π x) = P₀ :=
        pair_P (C.good W) _ x
      change (if pt (π ((C.good W).sys.pair (fun x => st (π x)) x)) = P₀ then 0 else
        f ((C.good W).sys.pair (fun x => st (π x)) x)) = if pt (π x) = P₀ then 0 else f x
      simp only [h3, fp]
    | succ j ih => intro x; rw [hF, hF, C.ζpair W st, ih, ih]
  have F3 : ∀ j x, pt (π x) = P₀ → F j x = 0 := by
    intro j
    induction j with
    | zero => intro x hx; exact ite_eq_left hx
    | succ j ih => intro x hx; rw [hF, ih _ (by rw [C.πζ]; exact hx), ih _ hx, add_zero]
  have hex : ∃ j, ∀ x, F j x = 0 := ⟨2 ^ i, fun x => by
    change (dif ζ)^[2 ^ i] f₀ x = 0
    rw [dif_iter, hζ, zz]⟩
  have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hdone : ∀ c : ZMod 2, (∀ x, ¬ pt (π x) = P₀ → F 0 x = c) → ∀ x y, ¬ pt (π x) = P₀ →
      ¬ pt (π y) = P₀ → f x = f y := fun c hc x y hx hy => by
    have h3 := (hc x hx).trans (hc y hy).symm
    change (if pt (π x) = P₀ then 0 else f x) = if pt (π y) = P₀ then 0 else f y at h3
    simpa only [hx, hy, ite_false] using h3
  obtain hj | ⟨j, hj⟩ : Nat.find hex = 0 ∨ ∃ j, Nat.find hex = j + 1 := by
    cases Nat.find hex with
    | zero => exact Or.inl rfl
    | succ j => exact Or.inr ⟨j, rfl⟩
  · have h3 := Nat.find_spec hex
    rw [hj] at h3
    exact hdone 0 fun x _ => h3 x
  -- the last nonzero difference is 1 off `P₀`
  have h3 := Nat.find_spec hex
  rw [hj] at h3
  have h4 := Nat.find_min hex (m := j) (by omega)
  push Not at h4
  obtain ⟨x₁, hx₁⟩ := h4
  have hx₁P : ¬ pt (π x₁) = P₀ := fun h => hx₁ (F3 j x₁ h)
  have h5 : ∀ x, ¬ pt (π x) = P₀ → F j x = 1 := fun x hx => by
    rw [C.descend W h (F1 j) (F2 j) (fun y => by
      have h6 := h3 y
      rw [hF] at h6
      linear_combination h6 - zz (F j y)) hx hx₁P]
    exact (hc _).resolve_left hx₁
  cases j with
  | zero => exact hdone 1 h5
  | succ j =>
    refine (C.no_flip H χτ χα χβ hv W hs h2 hρ (F1 j) (F2 j) fun x hx => ?_).elim
    have h6 := h5 x hx
    rw [hF] at h6
    linear_combination h6 - zz (F j x)

end Straight
