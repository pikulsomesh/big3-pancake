import Reflection.Setup
import Reflection.Short3

/-! Theorem B of `ODD_OVERLAP.md` for 3-chains: the choice of the chain, and the tree. -/

namespace OddShort

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders SmallTurns
open ShortChains hiding Wt cv wz ph bag3 ph_false ph_other card_bags3 bag3_eq bags3 vt_surj bag3_ph
  joins3 hamilton3 card_split
open OddOverlap (OddNormal Ker)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The bags for a 3-chain of the quotient. -/
theorem bags_three {G Q : Type u} [Group G] [Group Q] [Fintype G] [Fintype Q] {a b c : G}
    {D : Subgroup G} {n : ℕ} {π : G →* Q} {χ : G →* ℤˣ} {χq : Q →* ℤˣ}
    (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
    (hker : π.ker = Ker b c n)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
    (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
    (hF : ∀ x ∈ D.map π, π a * x * π a ∈ D.map π → x = 1)
    (hC : ¬ NoChain 3 (π a) (π b) (D.map π)) (hac : ¬ (π a * π c) ^ 3 = 1)
    {J : ℕ} (hJ : Common (π a) (D.map π) J) (hm : 200000 * J ≤ orderOf (π c * π b)) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
      Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (π c * π b) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have hN := noChain_two (b := π b) Iq.a2 Iq.a1 hF
  have T : Two (π a) (π b) (D.map π) := two_of_noChain Hq hN
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h⟩ : ∃ x₁ x₂ x₃ : Q, (x₁ ∈ D.map π ∧ x₁ ≠ 1 ∧ x₁ ≠ π b) ∧
      (x₂ ∈ D.map π ∧ x₂ ≠ 1 ∧ x₂ ≠ π b) ∧ (x₃ ∈ D.map π ∧ x₃ ≠ 1 ∧ x₃ ≠ π b) ∧
      π a * x₁ * (π a * x₂) * (π a * x₃) = 1 := by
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
  obtain ⟨y, adj, hne⟩ := exists_steps3 Hq h1 h2 h3 h
  obtain ⟨g₀, i₀, neg₀, B₀⟩ := exists_bas3 Hq ya yb yc adj hne
  -- the choice of the chain
  obtain ⟨α, sg, tc, hB⟩ := exists_best Hq hF ⟨_, _, _, _, _, _, tc_of_bas Hq B₀⟩
  obtain ⟨g, B⟩ := bas_of_tc Hq ya yb yc tc
  have hα : ∀ k, α k - 1 + 1 = α k := by
    intro k
    have := tc.p0
    have := tc.q0
    have := tc.s0
    rcases z3b k with rfl | rfl | rfl <;> omega
  have hB' : Best (π a) (π b) (π c) (fun k => α k - 1 + 1) sg := by simpa only [hα] using hB
  have hn : ∃ l, sg l = false := by
    rcases hB with ⟨δ, x, -, -, -, e0, e1, -⟩ | ⟨x, -, he, -⟩
    · cases δ
      exacts [⟨1, e1⟩, ⟨0, e0⟩]
    · exact ⟨0, he 0⟩
  have hx : (∀ k, sg k = false) → ∀ k, α k - 1 + 3 ≤ orderOf (π c * π b) := by
    intro he k
    rcases hB with ⟨δ, x, -, -, -, e0, e1, -⟩ | ⟨x, ha, -, -⟩
    · rw [he] at e0 e1; rw [← e1] at e0; cases e0
    · rw [he, he, he, ha, ha, ha] at tc
      have h4 : ¬ orderOf (π c * π b) ≤ x + 1 := fun h => hac (order3_of_tc Hq tc h)
      have := tc.p0
      rw [ha]; omega
  have J1 := one_le_J Hq yb yc B hJ
  obtain ⟨W, hW, X₀, bag, k1, k2, k3⟩ :=
    bags_of_curve3_lift O H I xa xb xc hπ hker Hq Iq ya yb yc T B hF (fun _ => Iff.rfl) hB' hx hJ hm hn
  exact ⟨W, hW, X₀, bag, k1, k2, by omega, k3⟩

/-- The tree on the bags. -/
theorem col_of_bags {G Q : Type u} [Group G] [Group Q] [Fintype G] [Fintype Q] {a b c : G}
    {π : G →* Q} (Hq : Pts (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π))
    (Iq : Invs (π a) (π b) (π c))
    (hF : ∀ x ∈ (Subgroup.closure {b, c}).map π, π a * x * π a ∈ (Subgroup.closure {b, c}).map π →
      x = 1)
    (h : ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ (Subgroup.closure {b, c}).map π))
      (bag : Q ⧸ (Subgroup.closure {b, c}).map π → W),
      Bags (π a) ((Subgroup.closure {b, c}).map π) X₀ bag (orderOf (π c * π b)) ∧
      Odd (Nat.card W) ∧ 30000 ≤ orderOf (π c * π b) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) ((Subgroup.closure {b, c}).map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ (Subgroup.closure {b, c}).map π)) S →
        2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨W, hW, X₀, bag, B, hodd, hm0, k4⟩ := h
  have o2 : ∀ x : Q, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun x h1 h2 =>
    orderOf_eq_prime (by rw [pow_two, h1]) h2
  have hcb : orderOf (π c * π b) = orderOf (π b * π c) := by
    rw [← orderOf_inv (π b * π c), mul_inv_rev, inv_eq_of_mul_eq_one_left Hq.b2,
      inv_eq_of_mul_eq_one_left Hq.c2]
  have h3 : (π a * π b) ^ 3 = 1 := by
    rw [show (π a * π b) ^ 3 = (π a * π b * π a) * (π b * π a * π b) by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc], Hq.braid,
      show π b * π a * π b * (π b * π a * π b) = π b * (π a * (π b * π b) * π a) * π b by group,
      Hq.b2, mul_one, Hq.a2, mul_one, Hq.b2]
  rw [hcb] at B hm0
  have hD := Hq.D_eq
  generalize (Subgroup.closure {b, c}).map π = D at *
  subst hD
  obtain ⟨S, h1, h2, h4⟩ := BagTree.exists_tree_on_bags (π a) (π b) (π c) (o2 _ Iq.a2 Iq.a1)
    (o2 _ Iq.b2 Iq.b1) (o2 _ Iq.c2 Iq.c1) Iq.ab Iq.ac Iq.bc Hq.gen h3 hF hm0
    X₀ bag ⟨B.surj, B.four, B.near, B.small, B.pairs⟩ hodd
  exact k4 S (fun e he => (h1 e he).1) h2 h4.le

end OddShort
