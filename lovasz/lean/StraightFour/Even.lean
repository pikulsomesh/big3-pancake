import StraightFour.Main
import EvenSix.Main
import ReflSmall.Main

/-! What is left when one of the orders is even (`STRAIGHT_FOUR.md`, section 5). -/

namespace StraightFour

universe u

open Classical

/-- `⟨b, c⟩` and its conjugate by `a` share a reflection `r` with `(rb)²` not shared. -/
def Skew {G : Type u} [Group G] (a b c : G) : Prop :=
  ∃ r ∈ Subgroup.closure {b, c}, r ∉ Subgroup.zpowers (b * c) ∧ a * r * a ∈ Subgroup.closure {b, c} ∧
    a * (r * b) ^ 2 * a ∉ Subgroup.closure {b, c}

/-- **One even side.** If `|bc|` is even and `⟨b, c⟩` is not skew, there is a Hamilton cycle. -/
theorem hamilton_cycle_of_not_skew {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hm : Even (orderOf (b * c))) (hs : ¬ Skew a b c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hr : ∃ r ∈ Subgroup.closure {b, c}, r ∉ Subgroup.zpowers (b * c) ∧
      a * r * a ∈ Subgroup.closure {b, c}
  · obtain ⟨r, h1, h2, h4⟩ := hr
    exact ReflSmall.hamilton_cycle_of_sq_mem ha hb hc hab hac hbc hgen h3 h1 h2 h4
      (not_not.1 fun h => hs ⟨r, h1, h2, h4, h⟩)
  · exact EvenSix.hamilton_cycle_of_rotations a b c ha hb hc hab hac hbc hgen h3 hm
      fun x h1 h2 => not_not.1 fun h => hr ⟨x, h1, h, h2⟩

/-- **What is left with `|bc|` even.** If there is no Hamilton cycle, then `⟨b, c⟩` is skew, `|ac|` is odd
or `⟨a, c⟩` is skew too, and `⟨aba, c⟩` meets its conjugate by `a` or `|abac|` is odd and at most `25`. -/
theorem left_of_even {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hm : Even (orderOf (b * c)))
    (hno : ¬ ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) :
    Skew a b c ∧ (Odd (orderOf (a * c)) ∨ Skew b a c) ∧
      ((∃ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} ∧ x ≠ 1) ∨
        Odd (orderOf (a * b * a * c)) ∧ orderOf (a * b * a * c) ≤ 25) := by
  refine ⟨not_not.1 fun h => hno (hamilton_cycle_of_not_skew a b c ha hb hc hab hac hbc hgen h3 hm h),
    ?_, ?_⟩
  · by_contra h
    rw [not_or, Nat.not_odd_iff_even] at h
    have e : ({b, a, c} : Set G) = {a, b, c} := Set.insert_comm b a {c}
    have h3' : (b * a) ^ 3 = 1 := by
      have : b * a = (a * b)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by rw [← sq, ← ha, pow_orderOf_eq_one] : a * a = 1),
          inv_eq_of_mul_eq_one_left (by rw [← sq, ← hb, pow_orderOf_eq_one] : b * b = 1)]
      rw [this, inv_pow, h3, inv_one]
    have := hamilton_cycle_of_not_skew b a c hb ha hc hab.symm hbc hac (by rw [e, hgen]) h3' h.1 h.2
    rw [e] at this
    exact hno this
  · by_contra h
    rw [not_or] at h
    refine hno (hamilton_cycle_of_even_straight a b c ha hb hc hab hac hbc hgen h3
      (fun x h1 h2 => not_not.1 fun hx => h.1 ⟨x, h1, h2, hx⟩) ?_)
    by_contra h'
    rw [not_or, Nat.not_even_iff_odd] at h'
    obtain ⟨k, hk⟩ := h'.2
    exact h.2 ⟨h'.2, by omega⟩

end StraightFour
