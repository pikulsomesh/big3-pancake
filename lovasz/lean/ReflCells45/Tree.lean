import ReflCells45.Count
import ReflCells45.Inst
import ReflTiny.Tree
import ReflCells.LInst

/-! The tree of hexagons for `m = 45` and at most four common neighbours. -/

namespace ReflCells45

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- **The tree** for `|bc| = 45`, if points on a common hexagon have at most four common neighbours. -/
theorem tree_45 (hL : ColCommon a D 4) (hD : Nat.card D = 2 * orderOf (c * b)) (h45 : orderOf (c * b) = 45)
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := exists_forest (toSy H I xa xb xc E R hL hD (W := 12) ⟨rfl, Or.inl rfl, h45⟩) hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflCells45
