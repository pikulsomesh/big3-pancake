import PancakeBounds.Moves
import PancakeBounds.Poor
import PancakeBounds.JoinStacks

/-!
# Free blanks: definitions

Let `H` be a set of letters in a stack; the other letters are blanks. If a sequence of flips is seen only through `H`, the flips that
have a blank on top before and after should be free. `BlankMain.lean` proves that: the letters of `H` alone need at most as many flips as
there are flips with a letter of `H` on top before or after, up to `ε |H| + C`.

This file has the definitions.
-/

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset

variable {α S : Type}

open Classical in
/-- the part of a stack with letters in `X` -/
noncomputable def res (X : Finset S) (W : Stack S) : Stack S := W.filter fun x => decide (x.1 ∈ X)

/-- least number of signed flips from `T` to `T'` (`0` if there is no way) -/
noncomputable def dist (T T' : Stack α) : ℕ := sInf {m | SReach m T T'}

/-- a quantity that one flip changes by at most one -/
def Lip (D : Stack S → ℚ) : Prop := ∀ A B : Stack S, |D (A ++ B) - D (rv A ++ B)| ≤ 1

/-- `w` is a signed order of the letters of `X` -/
def OrderOf (X : Finset S) (w : Stack S) : Prop := (w.map Prod.fst).Nodup ∧ ∀ a, a ∈ w.map Prod.fst ↔ a ∈ X

/-- mean over all signed orders -/
noncomputable def mean [Fintype S] (D : Stack S → ℚ) : ℚ := (∑ W ∈ allSt S, D W) / (allSt S).card

open Classical in
/-- mean over the signed orders in which the letters of `X` lie as in `w` -/
noncomputable def cmean [Fintype S] (X : Finset S) (w : Stack S) (D : Stack S → ℚ) : ℚ :=
  (∑ W ∈ (allSt S).filter (fun W => res X W = w), D W) / ((allSt S).filter (fun W => res X W = w)).card

/-- A row that changes the contents of the slots `X` from `Y` to `Y'` with `v` flips. It can run from every signed order of all slots
in which the slots of `X` lie as in `w`. The other slots can have any contents. Different orders go to different orders. -/
def Exec [Fintype S] (X : Finset S) (Y Y' : S → Stack α) (v : ℕ) : Prop :=
  ∃ (w w' : Stack S) (φ : Stack S → Stack S), OrderOf X w ∧ OrderOf X w' ∧ Set.InjOn φ {W | Full W} ∧
    ∀ W, Full W → res X W = w → Full (φ W) ∧ res X (φ W) = w' ∧
      ∀ Z Z' : S → Stack α, (∀ s ∈ X, Z s = Y s) → (∀ s ∈ X, Z' s = Y' s) → (∀ s ∉ X, Z' s = Z s) →
        SReach v (flat Z W) (flat Z' (φ W))

/-- the letter on top -/
def top (T : Stack α) : Option α := (T.map Prod.fst).head?

/-- `T 0, …, T F` are stacks, each one flip after the one before -/
def Flips (F : ℕ) (T : ℕ → Stack α) : Prop := ∀ i < F, ∃ A B, T i = A ++ B ∧ T (i + 1) = rv A ++ B

/-- flip `i` has a letter of `H` on top before or after -/
def Priced (H : Finset α) (T : ℕ → Stack α) (i : ℕ) : Prop := (∃ a ∈ H, top (T i) = some a) ∨ ∃ a ∈ H, top (T (i + 1)) = some a

open Classical in
/-- number of flips with a letter of `H` on top before or after -/
noncomputable def price (H : Finset α) (T : ℕ → Stack α) (F : ℕ) : ℕ := ((range F).filter (Priced H T)).card

open Classical in
/-- number of stretches of letters of `H` -/
noncomputable def blocks (H : Finset α) : Stack α → ℕ
  | [] => 0
  | [x] => if x.1 ∈ H then 1 else 0
  | x :: y :: T => (if x.1 ∈ H ∧ y.1 ∉ H then 1 else 0) + blocks H (y :: T)

open Classical in
/-- the letters of `H` from the top down to the first blank -/
noncomputable def lead (H : Finset α) (A : Stack α) : List α := (A.takeWhile fun x => decide (x.1 ∈ H)).map Prod.fst

/-- the letters of `H` that a flip of `A` in `A ++ B` can see: from the top, and from the cut in both directions, up to the first blank -/
noncomputable def near (H : Finset α) (A B : Stack α) : List α := lead H A ++ (lead H (rv A) ++ lead H B)

/-- **A sequence of flips seen in the gaps between blanks.** `p i` is the stretch of letters of `H` on top of `T i`. The other stretches,
also the empty ones, are the contents `Y i` of slots that keep their names; `W i` is their signed order. Flip `i` cuts the slot `c i`,
or it only turns a part of `p i`. -/
structure Track [Fintype S] (H : Finset α) (F : ℕ) (T A B : ℕ → Stack α) (p : ℕ → Stack α) (Y : ℕ → S → Stack α) (W : ℕ → Stack S)
    (c : ℕ → Option S) : Prop where
  full : ∀ i ≤ F, Full (W i)
  eq : ∀ i ≤ F, res H (T i) = p i ++ flat (Y i) (W i)
  rest : ∀ i ≤ F, (p i = [] ↔ ∀ a ∈ H, top (T i) ≠ some a)
  few : ∀ i ≤ F, {s | Y i s ≠ []}.ncard ≤ blocks H (T i)
  inner : ∀ i < F, c i = none → ∃ q r, p i = q ++ r ∧ p (i + 1) = rv q ++ r ∧ Y (i + 1) = Y i ∧ W (i + 1) = W i
  cut : ∀ i < F, ∀ s, c i = some s → ∃ U V b q r, W i = U ++ (s, b) :: V ∧ W (i + 1) = rv U ++ (s, b) :: V ∧
    sgn b (Y i s) = q ++ r ∧ sgn b (Y (i + 1) s) = rv (p i) ++ r ∧ (∀ s' ≠ s, Y (i + 1) s' = Y i s') ∧ p (i + 1) = rv q ∧
    (∀ x ∈ q ++ r, x.1 ∈ near H (A i) (B i)) ∧ ∀ x ∈ rv (p i) ++ r, x.1 ∈ near H (A i) (B i)

end Pancake.Blank
