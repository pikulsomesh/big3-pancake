import ReflLiftAb.NegFinal

/-! The theorems for `k ≡ -1` and for `|bc| = 4|x|`. -/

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

/-- **Any commuting power, `k ≡ -1`.** The setting of `hamilton_cycle_of_one`, with `g = |bc|/|x|` equal to 4 or at least 8, and
`k ≡ -1` modulo `g`. If `4 ∣ g` or `|x|` is odd, the Cayley graph has a Hamilton cycle. There is no bound on `|x|`. -/
theorem hamilton_cycle_of_neg_one {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : ((orderOf (b * c) / orderOf x : ℕ) : ℤ) ∣ k + 1) (h8 : orderOf (b * c) / orderOf x = 4 ∨ 8 ≤ orderOf (b * c) / orderOf x)
    (h4 : 4 ∣ orderOf (b * c) / orderOf x ∨ Odd (orderOf x)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨i, hi⟩ := hg
  have hi' : k = (orderOf (b * c) / orderOf x : ℕ) * i - 1 := by linarith
  rcases setting ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp ⟨-1, i, by rw [hi']; ring⟩ with h | ⟨S, hd, χ, xa, xb, xc⟩
  · exact h
  have hN := S.normal
  have hφ : Function.Surjective (QuotientGroup.mk' S.N) := QuotientGroup.mk'_surjective _
  have hker : (QuotientGroup.mk' S.N).ker = S.N := QuotientGroup.ker_mk' _
  have hxd : orderOf x ∣ orderOf (b * c) := orderOf_dvd_of_mem_zpowers hx
  have hoX : orderOf (Xx b c (orderOf (b * c) / orderOf x)) = orderOf x := by
    have ho : orderOf (c * b) = orderOf (b * c) := by
      rw [← orderOf_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
    have hm : 0 < orderOf (b * c) := orderOf_pos _
    have hd0 : 0 < orderOf (b * c) / orderOf x := Nat.div_pos (Nat.le_of_dvd hm hxd) (orderOf_pos _)
    rw [Xx, orderOf_pow_of_dvd hd0.ne' hd, ho, Nat.div_div_self hxd hm.ne']
  have hdeg := S.deg_eq hker hφ
  have hpts := card_points (D := Subgroup.closure {b, c}) hφ
  rw [hdeg, hoX] at hpts
  rcases h8 with h8 | h8
  · rw [h8] at S hd hi'
    have hN' := S.normal
    exact hamilton_of_neg_four I h3 xa xb xc S hd hi' (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' S.N)
  by_cases hv : Even (Nat.card ((G ⧸ S.N) ⧸ (Subgroup.closure {b, c}).map (QuotientGroup.mk' S.N)))
  · exact hamilton_of_neg_eight I h3 xa xb xc S hd hi' h8 hφ hker hv
  · rcases h4 with h4 | h4
    · exact absurd (S.even_v hd xa xb xc h4 hφ hker) hv
    · refine cycle_of_odd I ha hb hc hgen h3 ?_
      rw [hpts, Nat.even_mul, ← Nat.not_odd_iff_even (n := orderOf x)]; tauto

/-- **The family `|bc| = 4|x|`.** In the setting of `hamilton_cycle_of_one`, let `|bc| = 4|x|` and let `k` be odd. Then the Cayley
graph has a Hamilton cycle, for every order of `x`. The quotient by `⟨x, axa⟩` is the group of the octahedron, of order 48. -/
theorem hamilton_cycle_of_four {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1) (h8 : orderOf (b * c) = 4 * orderOf x) (hodd : Odd k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hd4 : orderOf (b * c) / orderOf x = 4 := by rw [h8]; exact Nat.mul_div_cancel _ (orderOf_pos x)
  have hmod : (4 : ℤ) ∣ k - 1 ∨ (4 : ℤ) ∣ k + 1 := by
    obtain ⟨j, rfl⟩ := hodd
    omega
  rcases hmod with h | h
  · obtain ⟨i, hi⟩ := h
    have hi' : k = (4 : ℕ) * i + 1 := by push_cast; linarith
    rcases setting ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp (by
      rw [hd4]; exact ⟨1, -i, by rw [hi']; push_cast; ring⟩) with h | ⟨S, hd, -⟩
    · exact h
    · rw [hd4] at S hd
      exact hamilton_of_four ha hb hc hab hac hbc hgen h3 S hd hi'
  · exact hamilton_cycle_of_neg_one ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp
      (by rw [hd4]; exact_mod_cast h) (Or.inl hd4) (Or.inl (by rw [hd4]))
end

end ReflLiftAb
