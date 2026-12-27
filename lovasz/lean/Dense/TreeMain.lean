import Dense.TreeEnd
import ManyNeighbours.Choice

/-! Closed chains of three hexagons with few common neighbours of
collinear points, and mixed chains with a small pair value. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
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
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop}

section
variable (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) [Finite G]
include H xb xc B

/-- Points of a 3-chain have common neighbours. -/
lemma one_le_col {L : ℕ} (hL : ColCommon a D L) : 1 ≤ L := by
  have h01 : Nb a D (g 0 : G ⧸ D) (g 1 : G) :=
    nb_of_on H (pne3 H xb xc B (by decide)) (on3 H xb xc B 0) (on3' H xb xc B 0)
  refine le_trans ?_ (hL (g 0) (g 1) h01)
  rw [← Set.ncard_singleton ((g 2 : G) : G ⧸ D)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro p rfl
  exact ⟨nb_of_on H (pne3 H xb xc B (by decide)) (on3'' H xb xc B 0) (on3 H xb xc B (0 + 2)),
    nb_of_on H (pne3 H xb xc B (by decide)) (on3 H xb xc B 1) (on3' H xb xc B 1)⟩

include T

/-- The number of dirty points, from common neighbours. -/
lemma dn_le_col {L : ℕ} (hL : ColCommon a D L) : dn a b c D g i neg ≤ 4 * (6 + 9 * L) := by
  refine card_dirty_le H xb xc T B ?_
  have h : {p | ∃ q r, Bd a b c D g i p q ∧ Bd a b c D g i p r ∧ r ≠ q} ⊆
      ⋃ t : ZMod 3 × ZMod 3,
        {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r} := by
    rintro p ⟨q, r, ⟨k, h1⟩, ⟨k', h2⟩, hne⟩
    refine Set.mem_iUnion.2 ⟨(k, k'), fun hk => ?_, BK3.nbr H xb xc T B h1,
      BK3.nbr H xb xc T B h2⟩
    simp only at hk
    subst hk
    exact hne (BK3.uniq H xb xc T B h2 h1)
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ?_
  have h3 := ncard_iUnion_le' (n := L) (s := fun t : ZMod 3 × ZMod 3 =>
      {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r}) fun t => by
    by_cases ht : t.1 = t.2
    · have : {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r} = ∅ :=
        Set.eq_empty_of_forall_notMem fun r hr => hr.1 ht
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
    · obtain ⟨n, h1, h2⟩ := join3 H xb xc B ht
      exact (Set.ncard_le_ncard (fun r hr => hr.2) (Set.toFinite _)).trans
        (hL _ _ (nb_of_on H (pne3 H xb xc B ht) h1 h2))
  rwa [Fintype.card_prod, ZMod.card] at h3

/-- The number of dirty points, from small turns at `P_0` and `P_1`. -/
lemma dn_le_turn {x : ℕ} (h0 : i 0 < x) (h1 : i 1 < x) :
    dn a b c D g i neg ≤ 4 * (6 + 4 * x) := by
  refine card_dirty_le H xb xc T B ?_
  let F : (Bool × Fin x) × Bool → G ⧸ D := fun t =>
    ((nb a b (g (if t.1.1 then 0 else 1) * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D)
  have key : ∀ {k p q}, k ≠ 2 → BK3 a b c D g i k p q → p ∈ Set.range F := by
    rintro k p q hk ⟨j, s, -, hj, e1, -⟩
    rcases z3b k with rfl | rfl | rfl
    · exact ⟨((true, ⟨j, by omega⟩), s), e1.symm⟩
    · exact ⟨((false, ⟨j, by omega⟩), s), e1.symm⟩
    · exact absurd rfl hk
  have h : {p | ∃ q r, Bd a b c D g i p q ∧ Bd a b c D g i p r ∧ r ≠ q} ⊆ Set.range F := by
    rintro p ⟨q, r, ⟨k, h1⟩, ⟨k', h2⟩, hne⟩
    by_cases hk : k = 2
    · refine key (fun hk' => ?_) h2
      subst hk; subst hk'
      exact hne (BK3.uniq H xb xc T B h2 h1)
    · exact key hk h1
  have h3 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (ncard_range_le F)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h3
  omega

end

/-- The curve of a chosen chain. -/
lemma curve_of_best (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    {α : ZMod 3 → ℕ} {sg : ZMod 3 → Bool} (tc : TC a b c (α 0) (α 1) (α 2) (sg 0) (sg 1) (sg 2))
    (hB : Best a b c α sg) :
    (∃ g : ZMod 3 → G, Bas a b c D χ 3 g (fun k => α k - 1) (fun k => sg k = false)) ∧
      Best a b c (fun k => α k - 1 + 1) sg ∧ (∃ l, sg l = false) ∧ ∀ k, 0 < α k := by
  have h0 : ∀ k, 0 < α k := by
    intro k
    rcases z3b k with rfl | rfl | rfl
    exacts [tc.p0, tc.q0, tc.s0]
  refine ⟨bas_of_tc H xa xb xc tc, ?_, ?_, h0⟩
  · simpa only [Nat.sub_add_cancel (h0 _)] using hB
  · rcases hB with ⟨δ, x, -, -, -, e0, e1, -⟩ | ⟨x, -, he, -⟩
    · cases δ
      exacts [⟨1, e1⟩, ⟨0, e0⟩]
    · exact ⟨0, he 0⟩

/-- A closed chain of three hexagons is a relation with turns and signs. -/
lemma exists_tc [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hN : NoChain 2 a b D) (hC : ¬ NoChain 3 a b D) :
    ∃ p q s e₁ e₂ e₃, TC a b c p q s e₁ e₂ e₃ := by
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
  exact ⟨_, _, _, _, _, _, tc_of_bas H B₀⟩

/-- A mixed value is a relation with turns `p, p, y`. -/
lemma tc_of_mixed [Finite G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) {v : ℤ} {p : ℕ} (h0 : 0 < p) (hp : p < orderOf (c * b))
    (hv : (c * b) ^ v = (c * b) ^ p) (h : Mixed a b c v) :
    ∃ y, TC a b c p p y false true true := by
  obtain ⟨y, h⟩ := h
  have m0 : (0 : ℤ) < orderOf (c * b) := by exact_mod_cast orderOf_pos (c * b)
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  obtain ⟨y', hy'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg y m0.ne')
  have hlt : y' < orderOf (c * b) := by
    have := Int.emod_lt_of_pos y m0; omega
  have hpow : (c * b) ^ y = (c * b) ^ y' := by
    rw [← zpow_mod_orderOf, hy', zpow_natCast]
  unfold MixedWith at h
  rw [hv, hpow, mul_inv_rev, ia, ib] at h
  have rel : (c * b) ^ p * W a b false * (c * b) ^ p * W a b true * (c * b) ^ y' * W a b true = 1 := by
    simp only [W, Bool.false_eq_true, ite_false, ite_true]
    rw [← h]; simp only [mul_assoc]
  refine ⟨y', h0, hp, h0, hp, Nat.pos_of_ne_zero ?_, hlt, rel⟩
  -- the third turn is not `0`: there is no closed chain of two hexagons
  rintro rfl
  have h3 : (c * b) ^ p * W a b false * (c * b) ^ p * W a b false = 1 := by
    rw [← rel, pow_zero, mul_one, mul_assoc _ (W a b true), W_sq H]; rfl
  have h4 : a * (b * (c * b) ^ p) * a = ((c * b) ^ p)⁻¹ * b⁻¹ := by
    have h5 : (c * b) ^ p * (a * (b * (c * b) ^ p) * a) * b = 1 := by
      rw [← h3]; simp only [W, Bool.false_eq_true, ite_false, mul_assoc]
    rw [eq_mul_inv_iff_mul_eq, eq_inv_iff_mul_eq_one]
    rw [mul_assoc] at h5
    exact mul_eq_one_comm.1 h5
  have rD := cb_mem H p
  have h5 := hF _ (D.mul_mem H.b_mem rD) (by
    rw [h4]; exact D.mul_mem (D.inv_mem rD) (D.inv_mem H.b_mem))
  have h6 := congrArg χ h5
  rw [map_mul, map_pow, map_mul, xb, xc, map_one] at h6
  simp at h6

/-- The setting: parity, points, and the order of `cb`. -/
lemma setting {a b c : G} (I : Invs a b c) [Finite G]
    (hgen : Subgroup.closure {a, b, c} = ⊤) (braid : a * b * a = b * a * b)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) :
    ∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1 ∧ Pts a b c (Subgroup.closure {b, c}) ∧
      Two a b (Subgroup.closure {b, c}) ∧ orderOf (b * c) = orderOf (c * b) ∧
      Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (c * b) := by
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen,
      BagTree.notMem_of_free I.a2 I.a1 hF⟩
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  have hD := card_dihedral I
  rw [hcb] at hD
  exact ⟨χ, xa, xb, xc, H, two_of_noChain H (noChain_two I.a2 I.a1 hF), hcb, hD⟩

/-- **Few common neighbours of collinear points**, from the statement on almost exact sets. A
finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩` and
`D ∩ aDa = 1`. There is a closed chain of 3 hexagons, and two points on a common hexagon have at most
`L` common neighbours, `10³⁴ L ≤ |bc|`. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_few_common {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hC : ¬ NoChain 3 a b (Subgroup.closure {b, c}))
    {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L) (hm : 10 ^ 34 * L ≤ orderOf (b * c))
    (hexact : ExactSet a b (Subgroup.closure {b, c}) (orderOf (c * b))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hac3 : (a * c) ^ 3 = 1
  · have h3' : (b * a) ^ 3 = 1 := by
      have h4 : (a * b)⁻¹ = b * a := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
      rw [← h4, inv_pow, h3, inv_one]
    have key := Order3.hamilton_cycle_of_two_order3 b a c hb ha hc hab.symm hbc hac
      (by rw [Set.insert_comm]; exact hgen) h3' hac3
    rwa [Set.insert_comm] at key
  obtain ⟨χ, xa, xb, xc, H, T, hcb, hD⟩ := setting I hgen braid hbip hF
  rw [hcb] at hm
  obtain ⟨α, sg, tc, hB⟩ := exists_best H hF (exists_tc H xa xb xc (noChain_two I.a2 I.a1 hF) hC)
  obtain ⟨⟨g, B⟩, hB', ⟨l, hl⟩, h0⟩ := curve_of_best H xa xb xc tc hB
  have hx : (∀ k, sg k = false) → ∀ k, α k - 1 + 3 ≤ orderOf (c * b) := by
    intro he k
    rcases hB with ⟨δ, x, -, -, -, e0, e1, -⟩ | ⟨x, ha, -, -⟩
    · rw [he] at e0 e1; rw [← e1] at e0; cases e0
    · rw [he, he, he, ha, ha, ha] at tc
      have h4 : ¬ orderOf (c * b) ≤ x + 1 := fun h => hac3 (order3_of_tc H tc h)
      have := tc.p0
      rw [ha]; omega
  have L1 := one_le_col H xb xc B hL
  have hd := dn_le_col H xb xc T B hL
  rcases ham_or_normal H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl hx hD (n := 1200 * L) (by omega)
    (by omega) with ⟨col, h1, h2⟩ | ⟨σ, e, K, z₀, BB, ⟨N⟩, -⟩
  · exact I.hamiltonian h1 h2
  · exact (end_A H xb xc T B K z₀ BB N hL (by omega) hF hD hexact).elim

/-- **A small mixed value.** The setting of `hamilton_cycle_of_few_common`, without a
condition on common neighbours. If there is a mixed 3-chain with pair value `x > 0`, in one of the
senses, and `10³³ x ≤ |bc|`, then the Cayley graph has a Hamilton cycle, or two points on a common
hexagon have at least `0.95 |bc|` common neighbours. -/
theorem hamilton_cycle_or_many_common {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    {x : ℕ} (hx0 : 0 < x) (hm : 10 ^ 33 * x ≤ orderOf (b * c))
    (hM : Mixed a b c x ∨ Mixed a b c (-x)) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
      ∀ L : ℕ, 100 * L < 95 * orderOf (b * c) →
        ¬ ColCommon a (Subgroup.closure {b, c}) L := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl
      (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  obtain ⟨χ, xa, xb, xc, H, T, hcb, hD⟩ := setting I hgen braid hbip hF
  rw [hcb] at hm ⊢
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
  rcases ham_or_normal H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl (fun h => absurd h hne) hD
    (n := 800 * x) (by omega) (by omega) with ⟨col, h1, h2⟩ | ⟨σ, e, K, z₀, BB, ⟨N⟩, cS⟩
  · exact Or.inl (I.hamiltonian h1 h2)
  · right
    intro L hL1 hL
    obtain ⟨p, q, h1, h2⟩ := end_B H xb xc T B K z₀ BB N (x := x) (by omega) (by omega) (by omega) cS
    have := hL p q h1
    omega

end Dense
