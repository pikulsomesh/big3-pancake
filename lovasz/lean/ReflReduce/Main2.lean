import ReflReduce.Main
import ReflReduce.Rain2

/-! Fewer points in the quotient. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflLiftAb ReflEvenCore
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
include ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2

/-- General form with the parameter `B` of the count; `v` is the number of points of the quotient. -/
theorem hamilton_cycle_of_big {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) (hodd : Odd (orderOf x))
    (hco : Cop k (orderOf (b * c) / orderOf x) (orderOf x)) {B : ℕ} (hm : Big (orderOf (b * c) / orderOf x) B)
    (hk2 : ¬ ((orderOf (b * c) / orderOf x : ℕ) : ℤ) ∣ 2 * k - 2) (hk3 : ¬ ((orderOf (b * c) / orderOf x : ℕ) : ℤ) ∣ 2 * k + 2)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.closure {x, a * x * a})
    (hL : ColCommon (φ a) ((Subgroup.closure {b, c}).map φ) 2)
    (hv2 : ∀ v, Nat.card (G ⧸ Subgroup.closure {b, c}) = v * orderOf x → 6 * (orderOf (b * c) / orderOf x) * (B + 1 + 2 * (orderOf (b * c) / orderOf x)) ≤ (B + 1) * v) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h105 : 93 ≤ orderOf (b * c) / orderOf x := by
    rcases hm with h | ⟨L', h1, h2, h3, h4⟩
    · omega
    · nlinarith
  refine reduce ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hg hodd hco (by omega) hφ hker hL ?_
  intro χ' n N nP e T hev hcp hde
  have : Fintype Q := Fintype.ofFinite _
  have N2 := T.N2
  have N0 := T.N0
  have hN : 2 * N + 3 ≤ orderOf (b * c) / orderOf x := by
    by_contra hcon
    have hp1 := T.pos
    have hp2 := T.ne
    generalize orderOf (b * c) / orderOf x = d at *
    obtain ⟨m, hm'⟩ := hde
    have hd : (d : ℤ) = 2 * N + 2 := by omega
    by_cases hnP : nP
    · exact hk2 ⟨2 * e - 1, by rw [hp2 hnP]; linear_combination hd⟩
    · exact hk3 ⟨2 * e + 1, by rw [hp1 hnP]; linear_combination -hd⟩
  refine rainy_low T.H T.I' T.xa T.xb T.xc T.E T.R (N := N) (B := B) hL T.cD (by rw [T.ord]; exact hm) hev
    (fun _ => by omega) (by rw [T.ord]; exact hN) ?_
  rw [T.ord]
  refine lt_of_lt_of_le ?_ (hv2 _ hcp)
  generalize orderOf (b * c) / orderOf x = d at *
  have : 2 * N < d := N2
  calc 12 * N * (B + 1) + 24 * (d * N) = 6 * (2 * N) * (B + 1 + 2 * d) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- **Fewer points.** As `hamilton_cycle_of_many`, with `g ≥ 105`, `k ≢ g/2 ± 1` modulo `g`, and at least `g² + 6g` points of `Q`. -/
theorem hamilton_cycle_of_sq {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) (hodd : Odd (orderOf x))
    (hco : Cop k (orderOf (b * c) / orderOf x) (orderOf x)) (hm : 105 ≤ orderOf (b * c) / orderOf x)
    (hk2 : ¬ ((orderOf (b * c) / orderOf x : ℕ) : ℤ) ∣ 2 * k - 2) (hk3 : ¬ ((orderOf (b * c) / orderOf x : ℕ) : ℤ) ∣ 2 * k + 2)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.closure {x, a * x * a})
    (hL : ColCommon (φ a) ((Subgroup.closure {b, c}).map φ) 2)
    (hv : orderOf x * ((orderOf (b * c) / orderOf x) ^ 2 + 6 * (orderOf (b * c) / orderOf x)) ≤ Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hB : Big (orderOf (b * c) / orderOf x) 12 := by
    by_cases h : orderOf (b * c) / orderOf x ≤ 170
    · exact Or.inl ⟨le_rfl, hm, h⟩
    · exact Or.inr ⟨8, le_rfl, by norm_num, by omega, by omega⟩
  refine hamilton_cycle_of_big ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hg hodd hco hB hk2 hk3 hφ hker hL fun v hv' => ?_
  rw [hv', mul_comm v] at hv
  have h1 := Nat.le_of_mul_le_mul_left hv (orderOf_pos x)
  generalize orderOf (b * c) / orderOf x = d at *
  nlinarith

end ReflReduce
