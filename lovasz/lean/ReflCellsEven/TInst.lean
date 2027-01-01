import ReflCells.GInst
import ReflCellsEven.TCnt

/-! The points and hexagons for `|bc| = 3m` and `r = (cb)ⁿ b` with `m ∣ n`: every point is in `m` tetrahedra. -/

namespace ReflCells

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open ReflMap hiding crs exists_forest
open ReflFine hiding Sy toSy exists_forest crs
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open ReflCubic (crs nbs mem_nbs mem_nbs_iff pt pt_add pt_b pt_inj pt_congr pt_zero zp cut_two nb_pt)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H I xa xb xc E

variable (R : Ring a b c D χ g i neg)
include R

/-- **The tree** for `|bc| = 3m`, `m ≥ 5`, and `m ∣ n`. -/
theorem tree_ge (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) {m : ℕ} (hm : 5 ≤ m)
    (h9 : orderOf (c * b) = 3 * m) (h3 : m ∣ n) (hi : i 0 + 1 = m) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have L := toLng H I xa xb xc E hL hD (by omega) h9 h3
  obtain ⟨S, hS, hc⟩ := exists_forest_e hm L.card3 L.toTg
    (fun κ hκ p hp q hq r hr h1 h2 h3 => (mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
    (toBh H I xa xb xc E R hL hi L) hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflCells
