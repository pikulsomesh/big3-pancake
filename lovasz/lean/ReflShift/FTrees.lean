import ReflShift.FNear
import ReflChain.Trees
import AnyBags.Curve

/-! The tree for the curve through `P₀` and `P₁` for any turn, if the number `L` of common neighbours is small against `|cb|`. -/

namespace ReflShift.F

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh)
open ReflChain (toSyC tree_of)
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

/-- **Any turn.** -/
theorem tree_common {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 11532 ≤ orderOf (c * b)) (hLm : Trade L 124 (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := exists_tree (toSyC H I xa xb xc E R hL hD) hm hLm hodd
  exact tree_of H I xa xb xc E R hS hc

/-- **A short turn**, with no condition on common neighbours. -/
theorem tree_short (hD : Nat.card D = 2 * orderOf (c * b)) (hm : 10620 ≤ orderOf (c * b))
    (h : 480 * (i 0 + 1) ≤ 59 * orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  have hcard := AnyBags.card_bags H I xa xb xc E R
  rw [Nat.card_eq_fintype_card] at hodd hcard
  have hn := nbrs_eq H E hD
  have HT := AnyBags.tri_hx H xb xc hD (by omega)
  rw [hn] at HT
  obtain ⟨S, hS, hc⟩ := AnyBags.exists_tree_z HT (bagC_surj H I xa xb xc E R) hodd
    (z := orderOf (c * b) / 60) (by omega) (by omega) (by
      have h1 := Nat.div_add_mod (orderOf (c * b)) 60
      have h2 := Nat.mod_lt (orderOf (c * b)) (show 0 < 60 by norm_num)
      have h3 : 177 ≤ orderOf (c * b) / 60 := by omega
      generalize orderOf (c * b) / 60 = z at *
      have h4 := Nat.mul_le_mul_left z h3
      have e : z * (z + 5) = z * z + 5 * z := by ring
      rw [e]
      omega) (by omega)
  have hS' : IsForest (ta (trh a b D) (bagC a b c D g i neg)) S := hS
  have hc' : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by convert hc
  exact tree_of H I xa xb xc E R (ReflChain.all_of_forest hS' hc') hc'.le

end

end ReflShift.F
