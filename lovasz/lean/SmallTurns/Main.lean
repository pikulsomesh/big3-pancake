import SmallTurns.Reduce
import ShortChains.Theorem1
import OddOrders.Main
import Order3.All

/-! Closed chains of 3 or 4 hexagons with no condition on the turns (`SMALL_TURNS.md`,
Theorem 1), and the version without a condition on relations. -/

namespace SmallTurns

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The relation of a curve. -/
lemma tc_of_bas {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
    {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} (H : Pts a b c D)
    (B : Bas a b c D χ 3 g i neg) : TC a b c (i 0 + 1) (i 1 + 1) (i 2 + 1)
      (decide (¬ neg 0)) (decide (¬ neg 1)) (decide (¬ neg 2)) := by
  have hs := g_step (e := fun k => decide (¬ neg k)) H B (fun k => by simp)
  have t := B.turn
  refine ⟨by omega, by have := t 0; omega, by omega, by have := t 1; omega, by omega,
    by have := t 2; omega, ?_⟩
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  rw [show (0 : ZMod 3) + 1 = 1 from rfl] at h0
  rw [show (1 : ZMod 3) + 1 = 2 from rfl] at h1
  rw [show (2 : ZMod 3) + 1 = 0 from rfl] at h2
  rw [h1, h0] at h2
  refine mul_left_cancel (a := g 0) ?_
  rw [mul_one]
  refine Eq.trans ?_ h2.symm
  simp only [mul_assoc]

/-- A pure chain with signs `-` and turns `m - 1` is the relation `(ca)³ = 1`. -/
lemma order3_of_tc {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (H : Pts a b c D) {x : ℕ}
    (h : TC a b c x x x false false false) (hx : orderOf (c * b) ≤ x + 1) : (a * c) ^ 3 = 1 := by
  have h1 := (h.rev H).rel
  have h2 := h.p1
  rw [show orderOf (c * b) - x = 1 by omega, pow_one] at h1
  have e : c * b * W a b (!false) = c * a := by
    simp only [W, Bool.not_false, ite_true]; rw [← mul_assoc, H.bb]
  have h3 : (c * a) ^ 3 = 1 := by
    rw [← h1, pow_succ, pow_two, ← e]; simp only [mul_assoc]
  have h4 : (a * c)⁻¹ = c * a := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.c2]
  rw [← inv_inj, ← inv_pow, h4, h3, inv_one]

/-- **Closed chains of 3 hexagons, reduced to a tree on bags**, with no condition on the turns: the
order of `ac` is 3, or there are bags as in `ShortChains.exists_bags`. -/
theorem exists_bags_three {G : Type u} [Group G] [Fintype G] {a b c : G} (I : Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (braid : a * b * a = b * a * b)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hC : ¬ NoChain 3 a b (Subgroup.closure {b, c}))
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 200000 * J ≤ orderOf (b * c)) :
    (a * c) ^ 3 = 1 ∨
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ Subgroup.closure {b, c}))
      (bag : G ⧸ Subgroup.closure {b, c} → W),
      Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (b * c) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b (Subgroup.closure {b, c}) e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ Subgroup.closure {b, c})) S →
        2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have hN := noChain_two (b := b) I.a2 I.a1 hF
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := fun h => hN [a] (by simp) (by simp)
    (by simpa using ⟨h, I.a1, I.ab⟩) (by simp [I.a2])
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  generalize Subgroup.closure {b, c} = D at *
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  rw [hcb] at hm ⊢
  have T : Two a b D := two_of_noChain H hN
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h⟩ : ∃ x₁ x₂ x₃ : G, (x₁ ∈ D ∧ x₁ ≠ 1 ∧ x₁ ≠ b) ∧
      (x₂ ∈ D ∧ x₂ ≠ 1 ∧ x₂ ≠ b) ∧ (x₃ ∈ D ∧ x₃ ≠ 1 ∧ x₃ ≠ b) ∧
      a * x₁ * (a * x₂) * (a * x₃) = 1 := by
    unfold NoChain at hC
    push Not at hC
    obtain ⟨l, l1, l2, l3, l4⟩ := hC
    have l5 : l.length = 3 := by
      by_contra h
      exact hN l l1 (by omega) l3 l4
    match l, l5 with
    | [x₁, x₂, x₃], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l3
      exact ⟨x₁, x₂, x₃, l3.1, l3.2.1, l3.2.2, by simpa [mul_assoc] using l4⟩
  obtain ⟨y, adj, hne⟩ := exists_steps3 H h1 h2 h3 h
  obtain ⟨g₀, i₀, neg₀, B₀⟩ := exists_bas3 H xa xb xc adj hne
  -- the choice of the chain
  obtain ⟨α, sg, tc, hB⟩ := exists_best H hF ⟨_, _, _, _, _, _, tc_of_bas H B₀⟩
  by_cases h3 : (a * c) ^ 3 = 1
  · exact Or.inl h3
  right
  obtain ⟨g, B⟩ := bas_of_tc H xa xb xc tc
  have hα : ∀ k, α k - 1 + 1 = α k := by
    intro k
    have := tc.p0
    have := tc.q0
    have := tc.s0
    rcases z3b k with rfl | rfl | rfl <;> omega
  have hB' : Best a b c (fun k => α k - 1 + 1) sg := by simpa only [hα] using hB
  have hn : ∃ l, sg l = false := by
    rcases hB with ⟨δ, x, -, -, -, e0, e1, -⟩ | ⟨x, -, he, -⟩
    · cases δ
      exacts [⟨1, e1⟩, ⟨0, e0⟩]
    · exact ⟨0, he 0⟩
  have hx : (∀ k, sg k = false) → ∀ k, α k - 1 + 3 ≤ orderOf (c * b) := by
    intro he k
    rcases hB with ⟨δ, x, -, -, -, e0, e1, -⟩ | ⟨x, ha, -, -⟩
    · rw [he] at e0 e1; rw [← e1] at e0; cases e0
    · rw [he, he, he, ha, ha, ha] at tc
      have h4 : ¬ orderOf (c * b) ≤ x + 1 := fun h => h3 (order3_of_tc H tc h)
      have := tc.p0
      rw [ha]; omega
  have J1 := one_le_J H xb xc B hJ
  obtain ⟨W, hW, X₀, bag, k1, k2, k3⟩ :=
    bags_of_curve3 H I xa xb xc T B hF (fun _ => Iff.rfl) hB' hx hJ hm hn
  exact ⟨W, hW, X₀, bag, k1, k2, by omega, k3⟩

/-- **Theorem 1 of `SMALL_TURNS.md`** (with another constant). A finite group is generated by
distinct involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩` and `D ∩ aDa = 1`. Suppose that there
is a closed chain of 3 or 4 hexagons (a relation `a x₁ ⋯ a x_r = 1`, `r ≤ 4`, `xᵢ ∈ D \ {1, b}`)
and that two different points have at most `J` common neighbours (`Common`). If
`200000 J ≤ |bc|`, then the Cayley graph has a Hamilton cycle. There is no condition on the turns
of 3-chains. -/
theorem hamilton_cycle_of_short_chain {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hC : ¬ NoChain 4 a b (Subgroup.closure {b, c}))
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 200000 * J ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hN : NoChain 3 a b (Subgroup.closure {b, c})
  · exact hamilton_cycle_of_four_chain a b c ha hb hc hab hac hbc hgen h3 hF hN hC hJ (by omega)
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  rcases exists_bags_three I hgen braid hbip hF hN hJ hm with h | h
  · -- `|ac| = 3`
    have h3' : (b * a) ^ 3 = 1 := by
      have h4 : (a * b)⁻¹ = b * a := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
      rw [← h4, inv_pow, h3, inv_one]
    have key := Order3.hamilton_cycle_of_two_order3 b a c hb ha hc hab.symm hbc hac
      (by rw [Set.insert_comm]; exact hgen) h3' h
    rwa [Set.insert_comm] at key
  · obtain ⟨W, hW, X₀, bag, B, hodd, hm0, k4⟩ := h
    obtain ⟨S, h1, h2, h4⟩ := BagTree.exists_tree_on_bags a b c ha hb hc hab hac hbc hgen h3 hF hm0
      X₀ bag ⟨B.surj, B.four, B.near, B.small, B.pairs⟩ hodd
    obtain ⟨col, h5, h6⟩ := k4 S (fun e he => (h1 e he).1) h2 h4.le
    exact I.hamiltonian h5 h6

/-- **Large `|bc|` of either parity.** `D ∩ aDa = 1`, two points never have more than `J` common
neighbours, and `|bc|` is at least `200000 J` and at least `20000 (log v / log |bc| + 1)`, where
`v` is the number of cosets of `⟨b, c⟩`. There is no condition on relations or turns. -/
theorem hamilton_cycle_of_common {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 200000 * J ≤ orderOf (b * c))
    (hl : 20000 * (Real.log (Nat.card (G ⧸ Subgroup.closure {b, c})) / Real.log (orderOf (b * c)) + 1)
      ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hC : NoChain 4 a b (Subgroup.closure {b, c})
  · exact OddOrders.hamilton_cycle_of_noShort a b c ha hb hc hab hac hbc hgen h3 hC hl
  · exact hamilton_cycle_of_short_chain a b c ha hb hc hab hac hbc hgen h3 hF hC hJ hm

end SmallTurns
