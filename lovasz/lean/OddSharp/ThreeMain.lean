import OddSharp.Three
import DenseSharp.TreeMain

/-! 3-chains in a group with `D ∩ aDa = 1`: few common neighbours of collinear points, and a small
mixed value. As `DenseSharp.TreeMain`, but the Hamilton cycle has twin ears. -/

namespace OddSharp

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders Dense DenseSharp OverlapDense
open OverlapDense (X₁ bag₁ U₁)
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hD : Nat.card D = 2 * orderOf (c * b))
include H I xa xb xc T hF hD

/-- **Few common neighbours of collinear points** (`DenseSharp.hamilton_cycle_of_few_common`). -/
theorem ears_of_few_common (hN : NoChain 2 a b D) (hC : ¬ NoChain 3 a b D) (hac3 : (a * c) ^ 3 ≠ 1)
    {L : ℕ} (hL : ColCommon a D L) (hm : 28 * 10 ^ 5 * L ≤ orderOf (c * b))
    (hm13 : 10 ^ 13 ≤ orderOf (c * b))
    (hexact : ExactSharp a b D (orderOf (c * b))) : ∃ col f, Ears a b c D col f := by
  obtain ⟨α, sg, tc, hB⟩ := exists_best H hF (exists_tc H xa xb xc hN hC)
  obtain ⟨⟨g, B⟩, hB', ⟨l, hl⟩, h0⟩ := curve_of_best H xa xb xc tc hB
  have hx : (∀ k, sg k = false) → ∀ k, α k - 1 + 3 ≤ orderOf (c * b) := by
    intro he k
    rcases hB with ⟨δ, x, -, -, -, e0, e1, -⟩ | ⟨x, ha, -, -⟩
    · rw [he] at e0 e1; rw [← e1] at e0; cases e0
    · rw [he, he, he, ha, ha, ha] at tc
      have h4 : ¬ orderOf (c * b) ≤ x + 1 := fun h => hac3 (order3_of_tc H tc h)
      have := tc.p0
      rw [ha]; omega
  have hd := dn_le_nine H xb xc T B hL
  have hM := dbl_le_col H xb xc T B hL
  rcases ears_or_normal H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl hx hD hd hM (by linarith)
    (by linarith) (by linarith) with h | ⟨σ, e, K, z₀, f, A, BB, bU, ⟨N⟩, -⟩
  · exact h
  · exact (end_A H xb xc T B K z₀ A BB N hL (by omega) hF hD hexact bU (by linarith)
      (by linarith)).elim

/-- **A small mixed value** (`DenseSharp.hamilton_cycle_or_many_common`). -/
theorem ears_or_many_common {x : ℕ} (hx0 : 0 < x) (hm : 25000 * x ≤ orderOf (c * b))
    (hm13 : 10 ^ 13 ≤ orderOf (c * b))
    (hM : Mixed a b c x ∨ Mixed a b c (-x)) :
    (∃ col f, Ears a b c D col f) ∨
      ∀ L : ℕ, 100 * L < 95 * orderOf (c * b) → ¬ ColCommon a D L := by
  have hxm : x < orderOf (c * b) := by omega
  -- a mixed relation with pair value `x`
  obtain ⟨y, δ, ht⟩ : ∃ y δ, TC a b c x x y (!δ) δ δ := by
    rcases hM with h | h
    · obtain ⟨y, h⟩ := tc_of_mixed H xb xc hF hx0 hxm (zpow_natCast _ _) h
      exact ⟨y, true, h⟩
    · obtain ⟨y, h⟩ := tc_of_mixed H xb xc hF (p := orderOf (c * b) - x) (by omega) (by omega) (by
        rw [zpow_neg, zpow_natCast]
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← pow_add, Nat.sub_add_cancel hxm.le, pow_orderOf_eq_one]) h
      have h1 := (h.rev H).rot
      rw [Nat.sub_sub_self hxm.le] at h1
      exact ⟨_, false, h1⟩
  obtain ⟨α, sg, tc, hB⟩ := exists_best H hF ⟨_, _, _, _, _, _, ht⟩
  obtain ⟨⟨g, B⟩, hB', ⟨l, hl⟩, h0⟩ := curve_of_best H xa xb xc tc hB
  obtain ⟨a0, a1, hne⟩ : α 0 ≤ x ∧ α 1 ≤ x ∧ ¬ ∀ k, sg k = false := by
    rcases hB with ⟨δ', x', -, r0, r1, e0, e1, -, hmin⟩ | ⟨-, -, -, -, hno⟩
    · have := hmin _ _ _ ht
      refine ⟨by omega, by omega, fun he => ?_⟩
      rw [he] at e0 e1; rw [← e1] at e0; cases e0
    · exact absurd ht (hno _ _ _)
  have p0 := h0 0
  have p1 := h0 1
  have hd := dn_le_turn H xb xc T B (x := x) (by omega) (by omega)
  have hM := dbl_le_turn H xb xc T B (x := x) (by omega) (by omega)
  rcases ears_or_normal H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl (fun h => absurd h hne) hD
    (d := 16 * x + 24) (by omega) hM (by linarith) (by linarith) (by linarith) with
    h | ⟨σ, e, K, z₀, f, A, BB, -, ⟨N⟩, cS⟩
  · exact Or.inl h
  · right
    intro L hL1 hL
    obtain ⟨p, q, h1, h2⟩ := end_B H xb xc T B K z₀ A BB N (x := x) (by omega) (by omega) hm (by omega)
      (by omega) rfl cS
    have := hL p q h1
    omega

end

end OddSharp
