import ReflLiftAb.Six
import ReflLiftAb.Four4

/-! The theorems for `|bc| = 6|x|`, and for `k ≡ 1`, every `g`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
include ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2

/-- **The family `|bc| = 6|x|`.** In the setting of `hamilton_cycle_of_one`, let `|bc| = 6|x|` and let `k ≡ 1` modulo 6, or
`k ≡ -1` modulo 6 and `|x|` odd. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_six {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1) (h8 : orderOf (b * c) = 6 * orderOf x)
    (hodd : (6 : ℤ) ∣ k - 1 ∨ (6 : ℤ) ∣ k + 1 ∧ Odd (orderOf x)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hd6 : orderOf (b * c) / orderOf x = 6 := by rw [h8]; exact Nat.mul_div_cancel _ (orderOf_pos x)
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have hcop : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ) := by
    rw [hd6]
    rcases hodd with ⟨i, hi⟩ | ⟨⟨i, hi⟩, -⟩
    · exact ⟨1, -i, by push_cast; linarith⟩
    · exact ⟨-1, i, by push_cast; linarith⟩
  rcases setting ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hcop with h | ⟨S, hd, χ, xa, xb, xc⟩
  · exact h
  rw [hd6] at S hd
  rcases hodd with ⟨i, hi⟩ | ⟨⟨i, hi⟩, hx2⟩
  · exact hamilton_of_six ha hb hc hab hac hbc hgen h3 S hd (i := i) (by push_cast; linarith)
  have hN := S.normal
  have hφ : Function.Surjective (QuotientGroup.mk' S.N) := QuotientGroup.mk'_surjective _
  have hker : (QuotientGroup.mk' S.N).ker = S.N := QuotientGroup.ker_mk' _
  have hi' : k = (6 : ℕ) * i - 1 := by push_cast; linarith
  by_cases hv : Even (Nat.card ((G ⧸ S.N) ⧸ (Subgroup.closure {b, c}).map (QuotientGroup.mk' S.N)))
  · exact hamilton_of_neg_six I h3 xa xb xc S hd hi' hφ hker hv
  have hoX : orderOf (Xx b c 6) = orderOf x := by
    have ho : orderOf (c * b) = orderOf (b * c) := by
      rw [← orderOf_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
    rw [Xx, orderOf_pow_of_dvd (by norm_num) hd, ho, h8]; omega
  have hdeg := S.deg_eq hker hφ
  have hpts := card_points (D := Subgroup.closure {b, c}) hφ
  rw [hdeg, hoX] at hpts
  refine cycle_of_odd I ha hb hc hgen h3 ?_
  rw [hpts, Nat.even_mul, ← Nat.not_odd_iff_even (n := orderOf x)]; tauto
end

end ReflLiftAb
