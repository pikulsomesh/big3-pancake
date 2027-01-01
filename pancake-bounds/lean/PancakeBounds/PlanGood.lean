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

theorem mod_between {i v j K : ℕ} (h1 : i < v) (h2 : v ≤ j) (h : i / K = j / K) : v % K ≠ 0 := by
  intro h0
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp at h0; omega
  · have h3 := Nat.div_add_mod v K
    rw [h0, Nat.add_zero] at h3
    have h4 : i / K < v / K := (Nat.div_lt_iff_lt_mul hK).2 (by rw [Nat.mul_comm, h3]; exact h1)
    have := Nat.div_le_div_right (c := K) h2
    omega

/-- the next triple, if there is one -/
def nextT {t : ℕ} (i : Fin t) : Fin t := ⟨min (i + 1) (t - 1), by omega⟩
theorem nextT_val {t : ℕ} {i j : Fin t} (h : i < j) : (nextT i : ℕ) = i + 1 := by
  have : (i : ℕ) < j := h
  simp only [nextT]; omega
/-- `nextT i` lies between two triples that are not neighbours -/
theorem nextT_between {t K : ℕ} {i j : Fin t} (h : i < j) (hK : (i : ℕ) / K = j / K) (hj : (j : ℕ) ≠ i + 1) :
    i < nextT i ∧ nextT i < j ∧ (nextT i : ℕ) % K ≠ 0 ∧ ∀ u, i < u → ¬ u < nextT i := by
  have h1 := nextT_val h
  have h2 : (i : ℕ) < j := h
  refine ⟨Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega), mod_between (i := i) (j := j) (by omega) (by omega) hK, ?_⟩
  intro u hu hu'
  have : (i : ℕ) < u := hu
  have : (u : ℕ) < nextT i := hu'
  omega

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
  both : ∀ i, tg i ≠ none → ∀ b, (i, b) ∈ cutsIn
  tg_w : ∀ i c, tg i = some (.w c) → c ∈ cutsIn
  tg_x : ∀ i j, tg i = some (.x j) → tg j = none → (j, !ch₀ j) ∈ cutsIn
  tg_x' : ∀ i j, tg i = some (.x j) → ∃ b, (j, b) ∈ cutsIn
  inj : ∀ i i' τ, tg i = some τ → tg i' = some τ → i = i'
  /-- the arrows from `x` to `x` follow the input, so they do not run round a cycle -/
  rank : Fin t → ℕ
  rank_lt : ∀ i j, tg i = some (.x j) → rank i < rank j
  /-- for two `x` facing each other: the first `x` after the left one that has a cut beside it -/
  mid : Fin t → Fin t
  /-- two `x` facing each other have another `x` with a cut between them -/
  mid_spec : ∀ i j : Fin t, i < j → (i : ℕ) / K = j / K → tg i = some (.w (j, false)) → tg j = some (.w (i, true)) →
    i < mid i ∧ mid i < j ∧ (∃ b, (mid i, b) ∈ cutsIn) ∧ ∀ u, i < u → u < mid i → tg u = none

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
  facing : ∀ i j : Fin t, d.Facing i j → i ∈ U → d.mid i ∈ U

theorem Facing.mid {d : TargetData t K} {i j : Fin t} (h : d.Facing i j) :
    i < d.mid i ∧ d.mid i < j ∧ (∃ b, (d.mid i, b) ∈ d.cutsIn) ∧ ∀ u, i < u → u < d.mid i → d.tg u = none :=
  d.mid_spec i j h.1 h.2.1 h.2.2.1 h.2.2.2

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
