import EvenChain.Alg
import ReflAbel.Alg
import Dense.RingBand
import Dense.RingPair
import Dense.RingCyc
import Dense.RingClean

/-! The curve of a closed chain of `L` hexagons with an even turn `y`, `L` odd. Copies of definitions and lemmas of
`Dense.Ring*`, `EvenChain` and `ReflAbel.Band`, which treat `L = 3`. -/

namespace ReflAbelW

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ} {g : ZMod L → G} {y n : ℕ}

/-- The cut edge of band number `j` of `P_k`, at its end `s`. -/
def Uc (a b c : G) (g : ZMod L → G) (k : ZMod L) (j : ℕ) (s : Bool) : G :=
  g k * (c * b) ^ j * W a b s

/-- The cycle of an element in the 2-factor. -/
abbrev Cyl (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) : Type u :=
  (fac a b c (col0 a b c g i neg)).ConnectedComponent

noncomputable abbrev cyl (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) (x : G) :
    Cyl a b c g i neg := (fac a b c (col0 a b c g i neg)).connectedComponentMk x

section
variable {i : ZMod L → ℕ} {neg : ZMod L → Prop}
/-- The cut edges. -/
lemma cut_W {v : G} : Cut a b c g i neg v ↔
    (∃ k j s, 0 < j ∧ j ≤ i k ∧ v = g k * (c * b) ^ j * W a b s) ∨
      ∃ k, neg k ∧ v = nxt a b c g i k := by
  constructor
  · rintro (⟨k, j, h0, hj, h | h⟩ | h)
    · exact Or.inl ⟨k, j, true, h0, hj, by rw [h, W, ite_eq_left rfl, mul_assoc _ b a]⟩
    · exact Or.inl ⟨k, j, false, h0, hj, by rw [h, W]; simp [mul_assoc]⟩
    · exact Or.inr h
  · rintro (⟨k, j, s, h0, hj, h⟩ | h)
    · refine Or.inl ⟨k, j, h0, hj, ?_⟩
      cases s
      · right; rw [h, W]; simp [mul_assoc]
      · left; rw [h, W]; simp [mul_assoc]
    · exact Or.inr h
end

/-- The point of `x` is on the curve. -/
def atP (D : Subgroup G) (g : ZMod L → G) (x : G) : Prop := ∃ k, (x : G ⧸ D) = g k

/-- The hexagon of `x` is exploded. -/
def Ex (a b c : G) (g : ZMod L → G) (y : ℕ) (x : G) : Prop :=
  ∃ k j, 0 < j ∧ j < y ∧ hx a b x = hx a b (g k * (c * b) ^ j)

/-- The exit of `P_k`. -/
def ou (b c : G) (g : ZMod L → G) (y : ℕ) (k : ZMod L) : G := g k * (c * b) ^ y * b

/-- An element of the curve. -/
abbrev iC (b c : G) (g : ZMod L → G) (y : ℕ) (x : G) : Prop := InC b c g (fun _ => y - 1) x

/-- An end of a cut edge. -/
abbrev iB (a b c : G) (g : ZMod L → G) (y : ℕ) (x : G) : Prop :=
  InB a b c g (fun _ => y - 1) (fun _ => False) x

/-- An inner element of the curve. -/
def iN (b c : G) (g : ZMod L → G) (y : ℕ) (x : G) : Prop :=
  ∃ k j, 0 < j ∧ j < y ∧ (x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * b)

/-- One pairing of the 2-factor. -/
noncomputable def f1 (a b c : G) (D : Subgroup G) (g : ZMod L → G) (y : ℕ) (x : G) : G :=
  if iC b c g y x ∨ iB a b c g y x then x * a else if atP D g x then x * c else x * b

/-- The other pairing of the 2-factor. -/
noncomputable def f2 (b c : G) (D : Subgroup G) (g : ZMod L → G) (x : G) : G :=
  if atP D g x then x * b else x * c

/-- `f1`, changed on the exploded hexagons. -/
noncomputable def f1' (a b c : G) (D : Subgroup G) (g : ZMod L → G) (y : ℕ) (x : G) : G :=
  if Ex a b c g y x then x * b else f1 a b c D g y x

/-- A pairing that keeps the points. -/
noncomputable def f1'' (b c : G) (D : Subgroup G) (g : ZMod L → G) (y : ℕ) (x : G) : G :=
  if h : ∃ k, x = g k then ou b c g y h.choose else
  if h : ∃ k, x = ou b c g y k then g h.choose else
  if iN b c g y x then x * b else if atP D g x then x * c else x * b

/-- The pairing of the circles, with `b` and `c` exchanged at the curve. -/
noncomputable def f3 (b c : G) (D : Subgroup G) (g : ZMod L → G) (x : G) : G :=
  if atP D g x then x * c else x * b

/-- Reachable in the 2-factor. -/
abbrev Rx (a b c : G) (g : ZMod L → G) (y : ℕ) (x x' : G) : Prop :=
  Re a b c g (fun _ => y - 1) (fun _ => False) x x'

/-- A point off the curve and in no band. -/
def Ord (a b c : G) (D : Subgroup G) (g : ZMod L → G) (y : ℕ) (p : G ⧸ D) : Prop :=
  (∀ k, p ≠ g k) ∧ ∀ k j s, 0 < j → j < y → p ≠ (Uc a b c g k j s : G)

/-- The cycles of the 2-factor. -/
abbrev Cy (a b c : G) (g : ZMod L → G) (y : ℕ) : Type u :=
  Cyl a b c g (fun _ => y - 1) (fun _ => False)

/-- The cycle of an element. -/
noncomputable abbrev cy (a b c : G) (g : ZMod L → G) (y : ℕ) (x : G) : Cy a b c g y :=
  cyl a b c g (fun _ => y - 1) (fun _ => False) x

lemma cy_iff {x x' : G} : cy a b c g y x = cy a b c g y x' ↔ Rx a b c g y x x' :=
  SimpleGraph.ConnectedComponent.eq

/-- The curve of the chain with three turns `y`. -/
structure Rg (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (g : ZMod L → G) (y : ℕ) : Prop where
  B : Bas a b c D χ L g (fun _ => y - 1) (fun _ => False)
  st : ∀ k, g (k + 1) = g k * (c * b) ^ y * W a b true
  y2 : 2 ≤ y
  ev : Even y
  big : 2 * y ≤ orderOf (c * b)
  odd : Odd L
  cvv : Cv a b c D χ L g (fun _ => y - 1) (fun _ => False)

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y)
include H R xb xc

lemma Rg.cv : Cv a b c D χ L g (fun _ => y - 1) (fun _ => False) := R.cvv

include xa

lemma chi_Uc (k : ZMod L) (j : ℕ) (s : Bool) : χ (Uc a b c g k j s) = 1 := by
  rw [Uc, chi_W xa xb, chi_pow xb xc, R.B.sign]

lemma Uc_cut {k : ZMod L} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) :
    Cut a b c g (fun _ => y - 1) (fun _ => False) (Uc a b c g k j s) :=
  cut_W.2 (Or.inl ⟨k, j, s, h0, by omega, rfl⟩)

/-- Every cut edge is one of a band. -/
lemma cut_Uc {v : G} (h : Cut a b c g (fun _ => y - 1) (fun _ => False) v) :
    ∃ k j s, 0 < j ∧ j < y ∧ v = Uc a b c g k j s := by
  rcases cut_W.1 h with ⟨k, j, s, h0, hj, h1⟩ | ⟨k, h, -⟩
  · exact ⟨k, j, s, h0, by omega, h1⟩
  · exact h.elim

lemma hx_Uc (k : ZMod L) (j : ℕ) (s : Bool) :
    hx a b (Uc a b c g k j s) = hx a b (g k * (c * b) ^ j) := hx_W H _ _

lemma Uc_notP {k : ZMod L} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) (l : ZMod L) :
    ((Uc a b c g k j s : G) : G ⧸ D) ≠ g l :=
  Cut.not_P H (R.cv H xb xc) (Uc_cut H xa xb xc R s h0 hj) l

end

end ReflAbelW
