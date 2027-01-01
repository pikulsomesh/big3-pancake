import EvenChain.Alg
import ReflAbel.Alg
import Dense.RingBand

/-! The curve of a closed chain of three hexagons with an even turn `y`, for small `|bc|`. Copy of a part of
`EvenChain.Band`; the structure asks only that the 2-factor is valid. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Pure Od Uc)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y n : ℕ}

/-- The curve of the chain with three turns `y`. -/
structure Rg (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (g : ZMod 3 → G) (y : ℕ) : Prop where
  B : Bas a b c D χ 3 g (fun _ => y - 1) (fun _ => False)
  st : ∀ k, g (k + 1) = g k * (c * b) ^ y * W a b true
  y2 : 2 ≤ y
  ev : Even y
  big : 2 * y ≤ orderOf (c * b)
  cvv : Cv a b c D χ 3 g (fun _ => y - 1) (fun _ => False)

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y)
include H R xb xc

lemma Rg.cv : Cv a b c D χ 3 g (fun _ => y - 1) (fun _ => False) := R.cvv

include xa

lemma chi_Uc (k : ZMod 3) (j : ℕ) (s : Bool) : χ (Uc a b c g k j s) = 1 := by
  rw [Uc, chi_W xa xb, chi_pow xb xc, R.B.sign]

lemma Uc_cut {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) :
    Cut a b c g (fun _ => y - 1) (fun _ => False) (Uc a b c g k j s) :=
  cut_W.2 (Or.inl ⟨k, j, s, h0, by omega, rfl⟩)

/-- Every cut edge is one of a band. -/
lemma cut_Uc {v : G} (h : Cut a b c g (fun _ => y - 1) (fun _ => False) v) :
    ∃ k j s, 0 < j ∧ j < y ∧ v = Uc a b c g k j s := by
  rcases cut_W.1 h with ⟨k, j, s, h0, hj, h1⟩ | ⟨k, h, -⟩
  · exact ⟨k, j, s, h0, by omega, h1⟩
  · exact h.elim

lemma hx_Uc (k : ZMod 3) (j : ℕ) (s : Bool) :
    hx a b (Uc a b c g k j s) = hx a b (g k * (c * b) ^ j) := hx_W H _ _

lemma Uc_notP {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) (l : ZMod 3) :
    ((Uc a b c g k j s : G) : G ⧸ D) ≠ g l :=
  Cut.not_P H (R.cv H xb xc) (Uc_cut H xa xb xc R s h0 hj) l

end

end ReflAbel
