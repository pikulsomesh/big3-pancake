import PancakeBounds.Rows

/-!
# The table behind the copies lemma

One copy of a row is run while the other copies, the pancakes above, and the rest of the sequence are
kept as single symbols: `100` is everything above, `101` the rest of the sequence, `200 + j` the other
copies in zone `j`, and `0, 1, 2` are the cuts of the row.
-/

namespace Pancake.Rows

def sgn {ι : Type*} (b : Bool) (L : List (Cut ι)) : List (Cut ι) := if b then L else rv L

/-- Result of running one copy. First entry: what was above is above again (`true`), or it is below
and all zones are turned over (`false`). Second entry: is it the same way up as before? -/
abbrev Out := Bool × Bool
def out {ι : Type*} (o : Out) (U Z : List (Cut ι)) : List (Cut ι) :=
  if o.1 then sgn o.2 U ++ Z else rv Z ++ sgn o.2 U

/-- position of a piece: its number, is it the same way up as listed?, are the later copies below? -/
abbrev Arr := ℕ × Bool × Bool

/-- A way to place the zones: the zones above the rest of the sequence, the way up of the rest, the
zones below it. Then the result assumed for the rest, and the result for the whole. -/
abbrev Step := List Arr × Bool × List Arr × Out × Out

structure Facts where
  /-- the pieces of the row; every piece lists its cuts from top to bottom -/
  pieces : List (List (Cut ℕ))
  /-- used if the rest can have the results "above, turned" and "below, turned" -/
  one : List Step
  /-- used if the rest can have the result "above, not turned" -/
  two : List Step

section
variable {κ : Type*} [DecidableEq κ]

/-- look for the cut `t`, which must have its `out` slot above -/
def cutAt (t : κ) : List (Cut κ) → Option (List (Cut κ) × List (Cut κ))
  | [] => none
  | x :: L => if x.1 = t then (if x.2 then some ([], L) else none)
      else (cutAt t L).map fun r => (x :: r.1, r.2)

theorem cutAt_eq {t : κ} : ∀ {L A B : List (Cut κ)}, cutAt t L = some (A, B) →
    L = A ++ (t, true) :: B
  | [], _, _, h => by simp [cutAt] at h
  | x :: L, A, B, h => by
    rw [cutAt] at h
    split_ifs at h with h1 h2
    · simp at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a, b⟩ := x; simp at h1 h2; simp [h1, h2]
    · obtain ⟨⟨A', B'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h
      simp at h4; obtain ⟨rfl, rfl⟩ := h4
      rw [cutAt_eq h3]; rfl

def exec : List κ → List (Cut κ) → Option (List (Cut κ))
  | [], L => some L
  | t :: vs, L => match cutAt t L with
    | none => none
    | some (A, B) => exec vs (rv A ++ B)
end

def symI (W : List (List (Cut ℕ))) : ℕ → List Arr → List (Cut ℕ)
  | _, [] => []
  | j, a :: as => (if a.2.2 then sgn a.2.1 (W.getD a.1 []) ++ [(200 + j, true)]
      else (200 + j, true) :: sgn a.2.1 (W.getD a.1 [])) ++ symI W (j + 1) as
def symR : ℕ → List Arr → List (Cut ℕ)
  | _, [] => []
  | j, _ :: as => (200 + j, true) :: symR (j + 1) as

def chk (W : List (List (Cut ℕ))) (k : ℕ) (d : Step) : Bool :=
  match exec (List.range k)
      ((100, true) :: (symI W 0 d.1 ++ (101, d.2.1) :: symI W d.1.length d.2.2.1)) with
  | none => false
  | some st => match cutAt 101 st with
    | none => false
    | some (P, R) => ((P ++ R).all fun x => x.1 != 101) &&
      ((if d.2.2.2.1.1 then sgn d.2.2.2.1.2 P ++ (101, true) :: R
        else (101, false) :: sgn d.2.2.2.1.2 P ++ R) ==
        out d.2.2.2.2 [(100, true)] (symR 0 d.1 ++ (101, d.2.1) :: symR d.1.length d.2.2.1)) &&
      ((d.1 ++ d.2.2.1).map Prod.fst).isPerm (List.range W.length)

/-- all starting positions from which the visits are right -/
def allRuns : List ℕ → List (List (Cut ℕ))
  | [] => [[]]
  | t :: vs => (allRuns vs).flatMap fun L => (List.range (L.length + 1)).map fun j =>
      rv (L.take j) ++ (t, true) :: L.drop j
/-- all ways to cut a list into nonempty pieces -/
def comps {β : Type*} : List β → List (List (List β))
  | [] => [[]]
  | [x] => [[[x]]]
  | x :: y :: L => (comps (y :: L)).flatMap fun W => match W with
      | [] => []
      | p :: W => [[x] :: p :: W, (x :: p) :: W]

/-- the results asked for: "above, not turned", or both "above, turned" and "below, turned" -/
def goal (os : List Out) : Bool :=
  os.contains (true, true) || (os.contains (true, false) && os.contains (false, false))

def okFacts (k : ℕ) (W : List (List (Cut ℕ))) (f : Facts) : Bool :=
  (f.pieces == W) && (W.all fun p => p.all fun x => decide (x.1 < 100)) &&
  (f.one.all fun d => chk W k d && (d.2.2.2.1 == (true, false) || d.2.2.2.1 == (false, false))) &&
  (f.two.all fun d => chk W k d && d.2.2.2.1 == (true, true)) &&
  goal (f.one.map fun d => d.2.2.2.2) && goal (f.two.map fun d => d.2.2.2.2)

end Pancake.Rows
