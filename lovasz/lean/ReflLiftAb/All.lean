import ReflLiftAb.HalfFinal

/-! The theorem for `k ≡ ±1` modulo `g = |bc|/|x|`. -/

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

/-- `k ≡ -1`, `g ≥ 8`, no other condition. -/
theorem hamilton_cycle_of_neg_one' {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : ((orderOf (b * c) / orderOf x : ℕ) : ℤ) ∣ k + 1) (h8 : 8 ≤ orderOf (b * c) / orderOf x) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h4 : Odd (orderOf x)
  · exact hamilton_cycle_of_neg_one ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hg (Or.inr h8) (Or.inr h4)
  rw [Nat.not_odd_iff_even] at h4
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨i, hi⟩ := hg
  have hi' : k = (orderOf (b * c) / orderOf x : ℕ) * i - 1 := by linarith
  rcases setting ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp ⟨-1, i, by rw [hi']; ring⟩ with h | ⟨S, hd, χ, xa, xb, xc⟩
  · exact h
  have hN := S.normal
  have hxd : orderOf x ∣ orderOf (b * c) := orderOf_dvd_of_mem_zpowers hx
  have ho : orderOf (c * b) = orderOf (b * c) := by
    rw [← orderOf_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  have hoX : orderOf (Xx b c (orderOf (b * c) / orderOf x)) = orderOf x := by
    have hm : 0 < orderOf (b * c) := orderOf_pos _
    rw [Xx, orderOf_pow_of_dvd (by omega) hd, ho, Nat.div_div_self hxd hm.ne']
  have one : Xx b c (orderOf (b * c) / orderOf x) ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.1 (by rw [← hoX, h, orderOf_one]))
  have hk2 : IsCoprime k 2 := by
    obtain ⟨m, hm⟩ := S.even_d one
    exact ⟨-1, m * i, by rw [hi', hm]; push_cast; ring⟩
  refine hamilton_of_neg_half_eight I h3 xa xb xc S ?_ hi' h8 (by rwa [hoX]) (QuotientGroup.mk'_surjective S.N) (QuotientGroup.ker_mk' _) (S.dbl hk2)
  obtain ⟨m, hm⟩ := h4
  have h5 := Nat.div_mul_cancel hxd
  rw [ho]
  exact ⟨m, by nth_rewrite 1 [← h5]; nth_rewrite 2 [hm]; ring⟩
end

end ReflLiftAb
