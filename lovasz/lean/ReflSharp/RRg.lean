import ReflSharp.RParity
import ReflSharp.RSlots
import ReflEvenCore.Main
import ReflDenseEven.Progression

/-! The curve with three turns `y`. -/

namespace ReflSharp

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open OddOverlap (Ker least)
open EvenRefl (Fl RotN)
open Reflection (mem_of_map)
open ReflEvenCore (quot_facts normal_sub ker_form mem_rot normal_K)
open Dense (Pure Od ColCommon)
open TheoremD hiding Good Good.const Good.connected
open EvenFull
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The curve of the chain with the turns `y, y, y`. -/
lemma exists_rg₀ {G : Type u} [Group G] [Finite G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {n y : ℕ}
    (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (E : Fl a b c D χ r n) (y0 : 0 < y) (ev : Even y) (nl : 32 * y + 32 ≤ n)
    (nh : n + 32 * y + 32 ≤ orderOf (c * b)) (hy : Pure a b c y)
    (nr : ∀ j, Od a b c y j → ¬ Od a b c y (y - j)) :
    ∃ g : ZMod 3 → G, Rg₀ a b c D χ r n g y := by
  have tc : TC a b c y y y true true true := by
    refine ⟨y0, by omega, y0, by omega, y0, by omega, ?_⟩
    unfold Dense.Pure at hy
    rw [← hy, zpow_natCast]
    simp only [W, ite_true, pow_succ, pow_zero, one_mul, mul_assoc]
  obtain ⟨g, B⟩ := bas_of_tc H xa xb xc (α := fun _ => y) (e := fun _ => true) tc
  have e : (fun k : ZMod 3 => (fun _ : ZMod 3 => true) k = false) = fun _ => False := by
    funext k; simp
  rw [e] at B
  refine ⟨g, B, E, fun k => ?_, by obtain ⟨n, hn⟩ := ev; omega, ev, nl, nh, nr⟩
  have h : y - 1 + 1 = y := by omega
  rw [B.next k (by simp), nxt]
  simp only [h, W, ite_true, mul_assoc]

end ReflSharp
