import PancakeBounds.PlanInput

/-!
# The target plan: data, rows and what has to be proved about them

Towards Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200), Section 4. The target is the line
`x₀ y₀ z₀ x₁ y₁ z₁ …`; here the end `false` of every pancake is its upper (left) end in the target. The cuts beside
`x_i` are `(i, false)`, between `z_{i-1}` and `x_i`, and `(i, true)`, between `x_i` and `y_i`.
-/

namespace Pancake.FT
open Pancake.Rows

/-- a cut of the target line -/
abbrev Ct (t : ℕ) := Fin t × Bool

/-- the place where the pancake after `x_k` in the input has its free end: at the cut `c`, on the side
away from the `x`, or at `x_j` -/
inductive Tg (t : ℕ) where
  | w (c : Ct t)
  | x (j : Fin t)

namespace Tg
variable {t : ℕ}
/-- the triple whose cuts contain the place -/
def owner : Tg t → Fin t
  | w c => c.1
  | x j => j
end Tg

section
variable {t : ℕ}

/-- the side of the cut on `x_i` -/
def sx (c : Ct t) : End (Lt t) := ((c.1, 0), c.2)
/-- the other side of the cut: `z_{i-1}` or `y_i` (for `i = 0` this is junk) -/
def sw (c : Ct t) : End (Lt t) :=
  if c.2 then ((c.1, 1), false) else ((⟨c.1 - 1, by omega⟩, 2), true)
def cutL (c : Ct t) : Sym2 (End (Lt t)) := s(sw c, sx c)
/-- the end where the arrow with target `τ` arrives; `ch j` is the cut at which `x_j` sends its own arrow -/
def tslot (ch : Fin t → Bool) : Tg t → End (Lt t)
  | .w c => sw c
  | .x j => sx (j, !ch j)
/-- the contact made by `x_k` -/
def arrow (ch : Fin t → Bool) (k : Fin t) (τ : Tg t) : Sym2 (End (Lt t)) := s(sx (k, ch k), tslot ch τ)
end

structure TargetData (t K : ℕ) where
  /-- the links that are cut -/
  cutsIn : Set (Ct t)
  /-- links beside an `x` that are kept -/
  glue : Set (Ct t)
  /-- links `y_i z_i` that are kept -/
  block : Set (Fin t)
  tg : Fin t → Option (Tg t)
  /-- for `x_i` without arrow: the arrow into `x_i` arrives at the cut `(i, !ch₀ i)` -/
  ch₀ : Fin t → Bool
  apart : ∀ c ∈ cutsIn, c ∉ glue
  inside : ∀ c, c ∈ cutsIn ∨ c ∈ glue → (c.1 : ℕ) % K ≠ 0
  someCut : ∀ i : Fin t, (i : ℕ) % K ≠ 0 → ∃ b, (i, b) ∈ cutsIn
  both : ∀ i, tg i ≠ none → ∀ b, (i, b) ∈ cutsIn
  tg_w : ∀ i c, tg i = some (.w c) → c ∈ cutsIn
  tg_x : ∀ i j, tg i = some (.x j) → tg j = none → (j, !ch₀ j) ∈ cutsIn
  tg_x' : ∀ i j, tg i = some (.x j) → ∃ b, (j, b) ∈ cutsIn
  inj : ∀ i i' τ, tg i = some τ → tg i' = some τ → i = i'
  /-- the arrows from `x` to `x` follow the input, so they do not run round a cycle -/
  rank : Fin t → ℕ
  rank_lt : ∀ i j, tg i = some (.x j) → rank i < rank j
  /-- two `x` facing each other have another `x` between them -/
  notNext : ∀ i j : Fin t, tg i = some (.w (j, false)) → tg j = some (.w (i, true)) → (j : ℕ) ≠ i + 1

namespace TargetData
variable {t K : ℕ} (d : TargetData t K)

/-- the links at the start -/
def G : Links (Lt t) :=
  {l | (∃ c, (c ∈ d.cutsIn ∨ c ∈ d.glue) ∧ l = cutL c) ∨
    ∃ i ∈ d.block, l = s(((i, 1), true), ((i, 2), false))}
/-- the links that are kept -/
def E : Links (Lt t) :=
  {l | (∃ c ∈ d.glue, l = cutL c) ∨ ∃ i ∈ d.block, l = s(((i, 1), true), ((i, 2), false))}
/-- the contacts to be made -/
def F (ch : Fin t → Bool) : Links (Lt t) := {l | ∃ k τ, d.tg k = some τ ∧ l = arrow ch k τ}

/-- `x_i` and `x_j` face each other: each sends its arrow to the block beside the other one, inwards -/
def Facing (i j : Fin t) : Prop :=
  i < j ∧ (i : ℕ) / K = j / K ∧ d.tg i = some (.w (j, false)) ∧ d.tg j = some (.w (i, true))

/-- a set of triples that is a union of parts of the plan -/
structure Closed (U : Set (Fin t)) : Prop where
  arrow : ∀ i τ, d.tg i = some τ → (i ∈ U ↔ τ.owner ∈ U)
  facing : ∀ i j v : Fin t, d.Facing i j → (v : ℕ) = i + 1 → i ∈ U → v ∈ U

/-- `Next i j`: the arrow of `x_i` goes to triple `j` -/
def Nxt (i j : Fin t) : Prop := ∃ τ, d.tg i = some τ ∧ τ.owner = j
/-- `i` lies on a cycle of arrows -/
def Cyc (i : Fin t) : Prop := Relation.TransGen d.Nxt i i
/-- `i` sends an arrow, but does not lie on a cycle -/
def Tree (i : Fin t) : Prop := d.tg i ≠ none ∧ ¬ d.Cyc i
end TargetData

variable {α : Type}

/-- The row `r` can be done in the state `H`: at most one link, and the ends that it joins are not linked,
at least not without passing one of the pairs of cuts in `pend`, which will be cut before. -/
def RowGood (H : Links α) (pend : Set (Sym2 (End α) × Sym2 (End α))) (r : Row α) : Prop :=
  (∃ s t, OneLink (H \ cuts r) r s t) ∧
  ∀ a b, s(a, b) ∈ contacts r → ¬ SamePiece (H \ cuts r) a.1 b.1 ∨
    ∃ p ∈ pend, ¬ SamePiece ((H \ {p.1}) \ cuts r) a.1 b.1 ∧ ¬ SamePiece ((H \ {p.2}) \ cuts r) a.1 b.1

/-- the rows can be done one after another -/
def Good (G : Links α) (pend : Set (Sym2 (End α) × Sym2 (End α))) (rs : List (Row α)) : Prop :=
  ∀ rs₁ r rs₂, rs = rs₁ ++ r :: rs₂ → RowGood (afterRows G rs₁) pend r

/-- `u` is an end of a cut of the row -/
def CutEnd (r : Row α) (u : End α) : Prop := ∃ w, s(u, w) ∈ cuts r

/-- Two different ends at cuts of `r` lie on one piece of `H` only if they are `s` and `t`. Unlike in `OneLink`, they
may be the two ends of the same cut. -/
def OneLinkAll (H : Links α) (r : Row α) (s t : End α) : Prop :=
  ∀ u w, CutEnd r u → CutEnd r w → u ≠ w → SamePiece H u.1 w.1 → s(u, w) = s(s, t)

/-- every row has at most one link in its state, links between the two ends of one cut included -/
def Tight (G : Links α) (rs : List (Row α)) : Prop :=
  ∀ rs₁ r rs₂, rs = rs₁ ++ r :: rs₂ → ∃ s t, OneLinkAll (afterRows G rs₁ \ cuts r) r s t

/-- the links cut by the rows, and the contacts made -/
def allCuts (rs : List (Row α)) : Links α := {l | ∃ r ∈ rs, l ∈ cuts r}
def allContacts (rs : List (Row α)) : Links α := {l | ∃ r ∈ rs, l ∈ contacts r}

/-- the pairs of cuts beside `x_v`, `v` in `S` -/
def pairsOf {t : ℕ} (S : Set (Fin t)) : Set (Sym2 (End (Lt t)) × Sym2 (End (Lt t))) :=
  {p | ∃ v ∈ S, p = (cutL (v, false), cutL (v, true))}

end Pancake.FT
