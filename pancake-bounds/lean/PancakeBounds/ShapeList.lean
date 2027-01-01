import PancakeBounds.PlanWorks

/-!
# Shapes: the statement behind the small lists

A *shape* is a small set of blocks, with the letters that lie directly above its inner letters. `Shape.Good S` says: in every state in which
`S` lies, and in which every pattern of `S.stuck` is broken, there are rows that make all blocks of `S`. This is a statement about finitely
many ways to join the open ends of the shape; the lists for the single shapes are proved elsewhere.
-/

namespace Pancake.FT
open Pancake.Rows

/-- The letters are `0, …, k - 1`. Each list in `blk` is a block, its letters in the order in which they are to be joined (from left to right, or from right
to left). `(w, x) ∈ up`: `x` is directly above `w`; this is given
for every inner letter `w`. In `stuck`, `(x, y, true)` stands for `x > y`: going down from `x` one comes to `y`,
and `(x, y, false)` for `x _ y`: going down from `x` one comes up to `y` from below. -/
structure Shape where
  k : ℕ
  blk : List (List ℕ)
  up : List (ℕ × ℕ)
  stuck : List (List (ℕ × ℕ × Bool)) := []

namespace Shape
variable {α : Type} (S : Shape)

/-- all links that the shape cuts: `a i` is the lower end of the letter `i`, `b i` the end directly below it -/
def cutSet (a b : ℕ → End α) : Links α := {l | ∃ i < S.k, l = s(a i, b i)}

/-- the relation `x > y` or `x _ y` holds in the state `G` -/
def Rel (G : Links α) (a b : ℕ → End α) (r : ℕ × ℕ × Bool) : Prop :=
  SamePiece (G \ S.cutSet a b) (b r.1).1 (if r.2.2 then a r.2.1 else b r.2.1).1

/-- the shape lies in the state `G`, and no stuck pattern holds there -/
structure In (G : Links α) (a b : ℕ → End α) : Prop where
  full : ∃ T, Full T ∧ Realizes T G
  cut : ∀ i < S.k, s(a i, b i) ∈ G
  inj : ∀ i < S.k, ∀ j < S.k, (a i).1 = (a j).1 → i = j
  apart : ∀ i < S.k, ∀ j < S.k, a i ≠ b j
  up : ∀ q ∈ S.up, b q.2 = lower (a q.1)
  /-- a piece that goes up from a letter does not come down to another one -/
  turn : ∀ i < S.k, ∀ j < S.k, i ≠ j → ¬ SamePiece (G \ S.cutSet a b) (a i).1 (a j).1
  free : ∀ pat ∈ S.stuck, ∃ r ∈ pat, ¬ S.Rel G a b r

/-- `rows` make all blocks of the shape. `u i` is the end at which one comes to the letter `i` if one goes along its block. -/
structure Made (G : Links α) (a b u : ℕ → End α) (rows : List (Row α)) : Prop where
  works : WorkAll G rows
  nodup : (rows.flatten.map FT.cut).Nodup
  cuts : ∀ l, (∃ v ∈ rows.flatten, l = FT.cut v) ↔ l ∈ S.cutSet a b
  nonempty : ∀ r ∈ rows, r ≠ []
  ends : ∀ i < S.k, u i = a i ∨ u i = lower (a i)
  first : ∀ B ∈ S.blk, ∀ i, B.head? = some i → u i = lower (a i)
  last : ∀ B ∈ S.blk, ∀ i, B.getLast? = some i → u i = a i
  contacts : ∀ l, (∃ r ∈ rows, l ∈ contacts r) ↔ ∃ B ∈ S.blk, ∃ i j, [i, j] <:+: B ∧ l = s(lower (u i), u j)

/-- **The statement of a list.** -/
def Good : Prop := ∀ (α : Type) [DecidableEq α] (G : Links α) (a b : ℕ → End α), S.In G a b → ∃ u rows, S.Made G a b u rows

/-! ### The shapes

Names as in SHORT.md. `y m z` are the letters of the group. The mirror images need no lists of their own: `y` and `z` may be exchanged. -/

/-- a pair `s v` alone -/
def pair : Shape := ⟨2, [[0, 1]], [], []⟩
/-- a crossed pair `a y z b` alone: `p y = b`, `p z = a` -/
def cpair : Shape := ⟨4, [[0, 1, 2, 3]], [(1, 3), (2, 0)], []⟩
/-- S0, `s` new: `y m z`, `s v`; `p m = s` -/
def s0 : Shape := ⟨5, [[0, 1, 2], [3, 4]], [(1, 3)], []⟩
/-- S0, the pair of `s` is crossed: `y m z`, `d v s e` -/
def s0c : Shape := ⟨7, [[0, 1, 2], [3, 4, 5, 6]], [(1, 5), (5, 3), (4, 6)], []⟩
/-- S1, `s` new: `y m z`, `q r f`, `s v` -/
def s1 : Shape := ⟨8, [[0, 1, 2], [3, 4, 5], [6, 7]], [(1, 3), (4, 6)], []⟩
def s1c : Shape := ⟨10, [[0, 1, 2], [3, 4, 5], [6, 7, 8, 9]], [(1, 3), (4, 8), (8, 6), (7, 9)], []⟩
/-- S1, `s = m` -/
def s1m : Shape := ⟨6, [[0, 1, 2], [3, 4, 5]], [(1, 3), (4, 1)], []⟩
/-- S1, `s = y`, list (Y) -/
def s1y : Shape := ⟨6, [[0, 1, 2], [3, 4, 5]], [(1, 3), (4, 0)],
  [[(1, 0, true), (2, 5, true), (4, 2, true)], [(1, 5, true), (2, 3, true), (4, 2, true)], [(5, 0, true), (1, 5, true), (4, 2, true)],
   [(2, 5, true), (4, 2, true), (5, 3, true)], [(1, 5, true), (5, 2, true), (4, 3, true)], [(2, 0, true), (1, 2, true), (4, 5, false)],
   [(1, 2, false), (5, 3, true), (4, 5, true)], [(1, 2, true), (4, 5, true)], [(2, 0, true), (1, 5, true), (5, 2, true)]]⟩
/-- S1t, `s` new: `q y m z`, `s v`; `p m = q`, `p y = s` -/
def s1t : Shape := ⟨6, [[0, 1, 2, 3], [4, 5]], [(2, 0), (1, 4)], []⟩
def s1tc : Shape := ⟨8, [[0, 1, 2, 3], [4, 5, 6, 7]], [(2, 0), (1, 6), (6, 4), (5, 7)], []⟩
/-- S1t, `s = z` -/
def s1tz : Shape := ⟨4, [[0, 1, 2, 3]], [(2, 0), (1, 3)], []⟩
/-- S2, `s` new: `y m z`, `q₁ r₁ f₁`, `q₂ r₂ f₂`, `s v` -/
def s2 : Shape := ⟨11, [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10]], [(1, 3), (4, 6), (7, 9)], []⟩
def s2c : Shape := ⟨13, [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11, 12]], [(1, 3), (4, 6), (7, 11), (11, 9), (10, 12)], []⟩
/-- S2, `s = m` -/
def s2m : Shape := ⟨9, [[0, 1, 2], [3, 4, 5], [6, 7, 8]], [(1, 3), (4, 6), (7, 1)], []⟩
/-- S2, `s = f₁`, list (F) -/
def s2f : Shape := ⟨9, [[0, 1, 2], [3, 4, 5], [6, 7, 8]], [(1, 3), (4, 6), (7, 5)],
  [[(7, 3, true), (4, 8, true), (8, 5, true)], [(8, 3, true), (4, 8, true), (7, 6, true)], [(4, 3, true), (7, 8, true)],
   [(0, 1, false), (2, 0, true), (4, 2, true), (8, 6, true), (7, 8, true)],
   [(0, 2, true), (4, 0, true), (1, 2, false), (8, 6, true), (7, 8, true)]]⟩
/-- S2t, `s` new: `q₂ y m z`, `q₁ r₁ f₁`, `s v`; `p m = q₁`, `p r₁ = q₂`, `p y = s` -/
def s2t : Shape := ⟨9, [[0, 1, 2, 3], [4, 5, 6], [7, 8]], [(2, 4), (5, 0), (1, 7)], []⟩
def s2tc : Shape := ⟨11, [[0, 1, 2, 3], [4, 5, 6], [7, 8, 9, 10]], [(2, 4), (5, 0), (1, 9), (9, 7), (8, 10)], []⟩
/-- S2t, `s = f₁`, list (G) -/
def s2tf : Shape := ⟨7, [[0, 1, 2, 3], [4, 5, 6]], [(2, 4), (5, 0), (1, 6)],
  [[(2, 0, true), (1, 3, true), (3, 5, false)], [(2, 0, true), (1, 4, true), (5, 3, true)], [(1, 0, true), (2, 3, false), (5, 4, true)],
   [(1, 0, true), (2, 3, true), (5, 4, true)], [(1, 2, false), (3, 6, true), (5, 4, true)], [(1, 3, false), (2, 3, true), (5, 4, true)],
   [(1, 3, false), (2, 6, true), (5, 4, true)], [(1, 3, true), (5, 4, true)], [(2, 3, true), (3, 6, true), (5, 4, true)],
   [(2, 0, true), (1, 3, true), (5, 6, true)]]⟩
/-- S2s, `s` new: `q₁ y m z`, `q₂ r₂ f₂`, `s v`; `p m = q₁`, `p y = q₂`, `p r₂ = s` -/
def s2s : Shape := ⟨9, [[0, 1, 2, 3], [4, 5, 6], [7, 8]], [(2, 0), (1, 4), (5, 7)], []⟩
def s2sc : Shape := ⟨11, [[0, 1, 2, 3], [4, 5, 6], [7, 8, 9, 10]], [(2, 0), (1, 4), (5, 9), (9, 7), (8, 10)], []⟩
/-- S2s, `s = m` -/
def s2sm : Shape := ⟨7, [[0, 1, 2, 3], [4, 5, 6]], [(2, 0), (1, 4), (5, 2)], []⟩
/-- S2tt, `s` new: `q₁ y m z q₂`, `s v`; `p m = q₁`, `p y = q₂`, `p z = s` -/
def s2tt : Shape := ⟨7, [[0, 1, 2, 3, 4], [5, 6]], [(2, 0), (1, 4), (3, 5)], []⟩
def s2ttc : Shape := ⟨9, [[0, 1, 2, 3, 4], [5, 6, 7, 8]], [(2, 0), (1, 4), (3, 7), (7, 5), (6, 8)], []⟩
/-- S0x: `a y m z b`, `s v`; `p m = s`, `p y = b`, `p z = a` -/
def s0x : Shape := ⟨7, [[0, 1, 2, 3, 4], [5, 6]], [(2, 5), (1, 4), (3, 0)],
  [[(1, 0, true), (2, 3, false), (6, 5, true)], [(1, 2, false), (3, 4, true), (6, 5, true)], [(1, 5, true), (2, 6, true), (3, 4, true)],
   [(6, 0, true), (1, 5, true), (3, 4, true)], [(1, 0, true), (2, 6, true), (3, 5, true)], [(1, 0, true), (3, 5, true), (6, 4, true)],
   [(2, 6, true), (3, 5, true), (6, 4, true)], [(6, 0, true), (1, 5, true), (2, 6, true)]]⟩
/-- S0x, the pair of `s` is crossed: `a y m z b`, `d v s e` -/
def s0xc : Shape := ⟨9, [[0, 1, 2, 3, 4], [5, 6, 7, 8]], [(2, 7), (1, 4), (3, 0), (7, 5), (6, 8)],
  [[(1, 0, true), (2, 3, false), (6, 5, true)], [(1, 2, false), (3, 4, true), (6, 5, true)], [(1, 5, true), (2, 8, true), (3, 4, true)],
   [(6, 0, true), (1, 5, true), (3, 4, true)], [(1, 0, true), (2, 8, true), (3, 5, true)], [(1, 0, true), (3, 5, true), (6, 4, true)],
   [(2, 8, true), (3, 5, true), (6, 4, true)], [(6, 0, true), (1, 5, true), (2, 8, true)]]⟩
/-- D: `a y m z b`, `q r f`, `t v`; `p m = q`, `p q = y`, `p y = b`, `p z = a`, `p a = r`, `p r = t` -/
def dd : Shape := ⟨10, [[0, 1, 2, 3, 4], [5, 6, 7], [8, 9]], [(2, 5), (5, 1), (1, 4), (3, 0), (0, 6), (6, 8)],
  [[(2, 7, true), (3, 4, true), (7, 9, true)], [(2, 9, true), (3, 4, true), (9, 7, true)]]⟩
/-- D, the pair of `t` is crossed: `d v t e` -/
def ddc : Shape := ⟨12, [[0, 1, 2, 3, 4], [5, 6, 7], [8, 9, 10, 11]], [(2, 5), (5, 1), (1, 4), (3, 0), (0, 6), (6, 10), (10, 8), (9, 11)],
  [[(2, 7, true), (3, 4, true), (7, 11, true)], [(2, 11, true), (3, 4, true), (9, 7, true)]]⟩
end Shape
end Pancake.FT
