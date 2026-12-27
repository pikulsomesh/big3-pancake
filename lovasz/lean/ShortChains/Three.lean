import ShortChains.Reduce
import ShortChains.Main

/-! Closed chains of 3 or 4 hexagons, from the hypotheses on the group to the bags
(`SHORT_CHAINS.md`, Propositions 1, steps 1 and 2, and 2). -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- `D ∩ aDa = 1` says that there are no closed chains of 1 or 2 hexagons. -/
lemma noChain_two {G : Type u} [Group G] {a b : G} {D : Subgroup G} (a2 : a * a = 1) (a1 : a ≠ 1)
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) : NoChain 2 a b D := by
  intro l l1 l2 l3 l4
  match l, l1, l2 with
  | [x], _, _ =>
    simp only [List.mem_singleton, forall_eq] at l3
    have h : a * x = 1 := by simpa using l4
    have h1 : x = a := by
      rw [← one_mul x, ← a2, mul_assoc, h, mul_one]
    refine a1 (hF a (h1 ▸ l3.1) ?_)
    rw [a2, one_mul]; exact h1 ▸ l3.1
  | [x, y], _, _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l3
    have h : a * x * (a * y) = 1 := by simpa using l4
    refine l3.1.2.1 (hF x l3.1.1 ?_)
    have : a * x * a = y⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← h]; simp only [mul_assoc]
    rw [this]; exact D.inv_mem l3.2.1

lemma NoChain.mono {G : Type u} [Group G] {a b : G} {D : Subgroup G} {r s : ℕ} (hrs : r ≤ s)
    (h : NoChain s a b D) : NoChain r a b D := fun l l1 l2 => h l l1 (l2.trans hrs)

/-- **Closed chains of 3 hexagons, reduced to a tree on bags.** The setting of `exists_bags`; now
there is a closed chain of 3 hexagons, all turns of all these chains are at least `τ`, and
`1600000 J ≤ |bc|`, `1600 J ≤ τ`. -/
theorem exists_bags_three {G : Type u} [Group G] [Fintype G] {a b c : G} (I : Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (braid : a * b * a = b * a * b)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hN : NoChain 2 a b (Subgroup.closure {b, c})) (hC : ¬ NoChain 3 a b (Subgroup.closure {b, c}))
    {τ J : ℕ} (hT : Turn a b c (Subgroup.closure {b, c}) τ)
    (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 1600000 * J ≤ orderOf (b * c))
    (hτ : 1600 * J ≤ τ) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ Subgroup.closure {b, c}))
      (bag : G ⧸ Subgroup.closure {b, c} → W),
      Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (b * c) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b (Subgroup.closure {b, c}) e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ Subgroup.closure {b, c})) S →
        2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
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
  obtain ⟨g, i, neg, B, hn⟩ := exists_sense3 H xa xb xc adj hne
  have J1 := one_le_J H xb xc B hJ
  obtain ⟨W, hW, X₀, bag, k1, k2, k3⟩ := bags_of_curve3 H I xa xb xc T B hT hJ hm hτ hn
  exact ⟨W, hW, X₀, bag, k1, k2, by omega, k3⟩

/-- **Hamilton cycles from Proposition 3, for closed chains of 3 or 4 hexagons.** `tree` is the
statement of Proposition 3 for this group. No condition on the parity of `|bc|`, on the number of
points or on bipartiteness. -/
theorem hamilton_cycle_of_trees' {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hC : ¬ NoChain 4 a b (Subgroup.closure {b, c}))
    {τ J : ℕ} (hT : Turn a b c (Subgroup.closure {b, c}) τ)
    (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 1600000 * J ≤ orderOf (b * c))
    (hτ : 1600 * J ≤ τ)
    (tree : ∀ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ Subgroup.closure {b, c}))
      (bag : G ⧸ Subgroup.closure {b, c} → W),
      Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c)) → Odd (Nat.card W) →
      30000 ≤ orderOf (b * c) →
      ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b (Subgroup.closure {b, c}) e, p ∉ X₀) ∧
        JoinsV a b (fun x : G => bag (x : G ⧸ Subgroup.closure {b, c})) S ∧
        2 * S.card + 1 ≤ Nat.card W) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  by_cases hN : NoChain 3 a b (Subgroup.closure {b, c})
  · exact hamilton_cycle_of_trees a b c ha hb hc hab hac hbc hgen h3 hN hC hJ (by omega) tree
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨W, hW, X₀, bag, k1, k2, k3, k4⟩ :=
    exists_bags_three I hgen braid hbip (noChain_two I.a2 I.a1 hF) hN hT hJ hm hτ
  obtain ⟨S, s1, s2, s3⟩ := tree W hW X₀ bag k1 k2 k3
  obtain ⟨col, h1, h2⟩ := k4 S s1 s2 s3
  exact I.hamiltonian h1 h2

end ShortChains
