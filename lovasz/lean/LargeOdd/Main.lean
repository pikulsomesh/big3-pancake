import LargeOdd.Balls
import LargeOdd.Conditions
import FaceAll.Main
import PathTheorem.NonBipartite

/-! Theorems 1, 2 and 3 of `lovasz/large_odd/LARGE_ODD.md`: the loop `(abac)ᵏ` gives a Hamilton cycle when
the average distance of two points is small compared with `|bc|`, or when the loop is short. -/

namespace LargeOdd

universe u

open Finset HardCase PathTheorem FaceAny
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The points of the loop are different if `|ac|` is odd and `D ∩ aDa = 1`. -/
lemma distinct_of_odd [Finite G] (L : Loop a b c χ) (hl : Odd (orderOf (a * c)))
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) :
    (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c) := by
  have h1 := L.ncard_loopPoints hl
  have h2 : (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) : Subgroup G) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, ht⟩
    have hD : x ∈ Subgroup.closure {b, c} := by rw [← L.toPar.even_D] at hx; exact hx.1
    rw [Subgroup.mem_bot]
    exact hfree x hD (by rw [L.toPar.a_inv ht hx]; exact Subgroup.inv_mem _ hD)
  rwa [h2, Subgroup.card_bot, mul_one] at h1

/-- What it means that the points of the loop are different. -/
lemma powers_of_distinct [Finite G] (L : Loop a b c χ)
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c)) :
    (∀ r ∈ Subgroup.zpowers (turn a b c), r ∈ Subgroup.closure {b, c} → r = 1) ∧
      ∀ r ∈ Subgroup.zpowers (turn a b c), a * r * a ∈ Subgroup.closure {b, c} → r = 1 := by
  constructor
  · intro τ hτ h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    refine orderOf_dvd_iff_zpow_eq_one.1 (Loop.dvd_of_distinct h2k false n ?_)
    simp only [Bool.false_eq_true, ite_false, mul_one]
    exact (QuotientGroup.eq.2 (by simpa using h)).symm
  · intro τ hτ h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    refine orderOf_dvd_iff_zpow_eq_one.1 (Loop.dvd_of_distinct h2k true n ?_)
    simp only [ite_true]
    exact (QuotientGroup.eq.2 (by rw [L.toPar.ia, ← mul_assoc]; exact h)).symm

lemma mem_loop (P : Par a b c χ) {p : G ⧸ Subgroup.closure {b, c}}
    (hp : p ∈ loopPoints a b c (Subgroup.closure {b, c})) :
    ∃ r ∈ Subgroup.zpowers (turn a b c), p = (r : G) ∨ p = (r * a : G) := by
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hp' : ∀ i : ℕ, turn a b c ^ i ∈ Subgroup.zpowers (turn a b c) := fun i =>
    Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i
  obtain ⟨i, h | h | h | h⟩ := hp
  · exact ⟨_, hp' i, Or.inl h⟩
  · exact ⟨_, hp' i, Or.inr h⟩
  · exact ⟨_, hp' i, Or.inr (by rw [h, QuotientGroup.mk_mul_of_mem _ hb])⟩
  · exact ⟨_, hp' (i + 1), Or.inl (by rw [h, Par.turn_succ, QuotientGroup.mk_mul_of_mem _ hc])⟩
end

/-- The Hamilton cycle, if a forest exists for the points of the loop. Graphs that are not bipartite and
graphs with an odd number of points have a Hamilton cycle anyway. -/
lemma cycle_of_forest {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hpts : Odd (orderOf (a * c)) ∨
      (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (a * b * a * c))
    (hF : ∀ χ, Loop a b c χ → Free2 a b c (Subgroup.closure {b, c}) (orderOf (b * c)) →
      (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c) →
      Even (Nat.card (G ⧸ Subgroup.closure {b, c})) →
      ∀ Z : Finset (G ⧸ Subgroup.closure {b, c}), (∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c})) →
      Z.card = 2 * orderOf (turn a b c) → 4 ≤ Z.card →
      ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ Subgroup.closure {b, c})) S ∧
        2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  have c1 := card_dihedral I
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  rw [c1] at h1
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hv
  swap
  · refine hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_
    rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]; exact hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have F : Free2 a b c (Subgroup.closure {b, c}) (orderOf (b * c)) :=
    ⟨⟨⟨I.a2, I.b2, braid_of_pow I h3, hbD⟩, I.c2, rfl, hgen, haD⟩, hfree, c1⟩
  have h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c) :=
    hpts.elim (fun h => distinct_of_odd L h hfree) id
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) := univ.filter fun p => p ∈ loopPoints a b c (Subgroup.closure {b, c})
  have hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}) := fun p => by simp [Z]
  have hZc : (Z : Set (G ⧸ Subgroup.closure {b, c})) = loopPoints a b c _ := by ext p; simp [hZ]
  have hcard : Z.card = 2 * orderOf (turn a b c) := by rw [← h2k, ← hZc, Set.ncard_coe_finset]
  have h4 : 4 ≤ Z.card := by
    have h5 := L.two_mul_le
    have h6 : 0 < Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) : Subgroup G) := Nat.card_pos
    omega
  obtain ⟨S, hS, hSc⟩ := hF χ L F h2k hv Z hZ hcard h4
  rw [hZc] at hS
  rw [← Set.ncard_coe_finset Z, hZc] at hSc
  exact L.hamiltonian (L.one_cycle_of_distinct h2k) S hS hSc

/-- **Theorem 1** of `lovasz/large_odd/LARGE_ODD.md`. A finite group is generated by distinct involutions
`a, b, c` with `(ab)³ = 1` and `D ∩ aDa = 1`, `D = ⟨b, c⟩`, `m = |bc| ≥ 8`. Points are the cosets of `D`;
`gD` and `gaD` are neighbours. The loop `(abac)ᵏ`, `k = |abac|`, has `2k` different points; this holds if
`|ac|` is odd. Let every point have at most `n` neighbours on the loop, `3n ≤ m`, and let the average
distance of two points be at most `m/(n+4)`. Then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_average {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hpts : Odd (orderOf (a * c)) ∨
      (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (a * b * a * c))
    (hm : 8 ≤ orderOf (b * c)) (n : ℕ) (hnm : 3 * n ≤ orderOf (b * c))
    (hn : ∀ p, {q | q ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
      (pointGraph a (Subgroup.closure {b, c})).Adj p q}.ncard ≤ n)
    (hdist : (n + 4) * ∑ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤
      orderOf (b * c) * Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine cycle_of_forest a b c ha hb hc hab hac hbc hgen h3 hfree hpts fun χ L F _ hv Z hZ hZc hZ4 => ?_
  refine forest_of_expansion F hm hnm (by omega) (hZc ▸ even_two_mul _) hv (fun p => ?_)
    (expansion_of_dist F (by omega) hdist)
  refine le_trans (le_of_eq ?_) (hn p)
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp only [coe_filter, Set.mem_ofPred_eq, hZ]
  refine and_congr_right fun _ => ⟨fun h => (adj_iff L.I.a2).2 ⟨?_, h⟩, fun h => ((adj_iff L.I.a2).1 h).2⟩
  obtain ⟨g, rfl, rfl⟩ := h
  exact F.ne1 g

/-- Twelve times `ω + 1` is at most `m`, for `m ≥ 36` odd with `ω` prime factors. -/
lemma omega_le {m : ℕ} (hm : 36 ≤ m) (h2 : Odd m) : 12 * (m.primeFactors.card + 1) ≤ m := by
  set s := m.primeFactors with hs
  rcases Nat.lt_or_ge s.card 3 with h | h
  · omega
  have h1 : ∏ p ∈ s, p ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  refine le_trans ?_ h1
  have h7 : ∀ p ∈ s \ {3, 5}, 7 ≤ p := by
    intro p hp
    obtain ⟨hp, h35⟩ := mem_sdiff.1 hp
    obtain ⟨hpp, hpm, -⟩ := Nat.mem_primeFactors.1 hp
    have h5 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 h2) (even_iff_two_dvd.2 hpm)
    simp only [mem_insert, mem_singleton, not_or] at h35
    have := hpp.two_le
    by_contra hlt
    have h4 : p = 4 ∨ p = 6 := by omega
    rcases h4 with rfl | rfl <;> revert hpp <;> decide
  have e1 : (∏ p ∈ s \ {3, 5}, p) * ∏ p ∈ s ∩ {3, 5}, p = ∏ p ∈ s, p := by
    rw [← prod_union (disjoint_sdiff_inter s {3, 5}), sdiff_union_inter]
  have e2 := card_sdiff_add_card_inter s {3, 5}
  have e3 : 7 ^ (s \ {3, 5}).card ≤ ∏ p ∈ s \ {3, 5}, p := by
    rw [← prod_const]; exact prod_le_prod (fun _ _ => Nat.zero_le _) h7
  have e4 : 15 * 7 ^ s.card ≤ 49 * ∏ p ∈ s, p := by
    have hsub : s ∩ {3, 5} ∈ ({3, 5} : Finset ℕ).powerset := mem_powerset.2 inter_subset_right
    have hall : ∀ t ∈ ({3, 5} : Finset ℕ).powerset, 15 * 7 ^ t.card ≤ 49 * ∏ p ∈ t, p := by decide
    have := hall _ hsub
    rw [← e1, ← e2, pow_add]
    calc 15 * (7 ^ (s \ {3, 5}).card * 7 ^ (s ∩ {3, 5}).card) =
          7 ^ (s \ {3, 5}).card * (15 * 7 ^ (s ∩ {3, 5}).card) := by ring
      _ ≤ (∏ p ∈ s \ {3, 5}, p) * (49 * ∏ p ∈ s ∩ {3, 5}, p) := Nat.mul_le_mul e3 this
      _ = _ := by ring
  have e5 : ∀ n, 3 ≤ n → 49 * (12 * (n + 1)) ≤ 15 * 7 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  have := e5 _ h
  omega

/-- Neighbours on the loop if neither (C) nor (R) holds (Theorem N with Lemma R). -/
lemma near_of_not {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} (L : Loop a b c χ)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (hC : ¬ CondC a b c) (hR : ¬ CondR a b c) {Z : Finset (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c})) (p : G ⧸ Subgroup.closure {b, c}) :
    (Z.filter fun q => Arc a (Subgroup.closure {b, c}) p q).card ≤ 4 * (orderOf (b * c)).primeFactors.card + 4 := by
  obtain ⟨x1, x2⟩ := powers_of_distinct L h2k
  have hZ' := fun p hp => mem_loop L.toPar ((hZ p).1 hp)
  have h1 := near_le L.toPar x1 x2 hfree hZ' (stab_le_one L.toPar hfree hR hZ') p
  have h2 := cSum_le (orderOf_pos (b * c)) hC
  omega

/-- **Theorem 3** of `LARGE_ODD.md`, parts 1 and 3. `|ac|` is odd, `m = |bc| ≥ 36` is odd with `ω` prime
factors, `D ∩ aDa = 1`, and neither (C) nor (R) holds. If the average distance of two points is at most
`m/(4ω + 8)`, or `2|abac| ≤ m`, there is a Hamilton cycle. -/
theorem hamilton_cycle_of_average' {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hl : Odd (orderOf (a * c))) (hm : 36 ≤ orderOf (b * c)) (hmo : Odd (orderOf (b * c)))
    (hC : ¬ CondC a b c) (hR : ¬ CondR a b c)
    (h : (4 * (orderOf (b * c)).primeFactors.card + 8) *
        ∑ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤
          orderOf (b * c) * Nat.card (G ⧸ Subgroup.closure {b, c}) ∨
      2 * orderOf (a * b * a * c) ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine cycle_of_forest a b c ha hb hc hab hac hbc hgen h3 hfree (Or.inl hl) fun χ L F h2k hv Z hZ hZc hZ4 => ?_
  rcases h with h | h
  · have := omega_le hm hmo
    exact forest_of_expansion F (by omega) (by omega) (by omega) (hZc ▸ even_two_mul _) hv
      (near_of_not L hfree h2k hC hR hZ) (expansion_of_dist F (by omega) h)
  · refine FaceAll.forest F.toPts hv (hZc ▸ even_two_mul _) hZ4 ?_
    rw [F.deg_two_m, hZc]
    exact Nat.mul_le_mul_left _ h

/-- **Theorem 2** of `LARGE_ODD.md`, parts 1 and 3. `|ac|` is odd, `m = |bc| ≥ 29` is prime,
`D ∩ aDa = 1`, and `m` does not divide `|abac|` or (R) does not hold. If the average distance of two points
is at most `m/12`, or `5v ≤ b(m/12 + 1)` with `v` points in all and `b` points at distance at most `2` from
a point, or `2|abac| ≤ m`, there is a Hamilton cycle. -/
theorem hamilton_cycle_of_prime {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hl : Odd (orderOf (a * c))) (hm : 29 ≤ orderOf (b * c)) (hmp : (orderOf (b * c)).Prime)
    (hR : ¬ orderOf (b * c) ∣ orderOf (a * b * a * c) ∨ ¬ CondR a b c)
    (h : 12 * ∑ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤
          orderOf (b * c) * Nat.card (G ⧸ Subgroup.closure {b, c}) ∨
      60 * Nat.card (G ⧸ Subgroup.closure {b, c}) ≤
        {p | (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ 2}.ncard *
          (orderOf (b * c) + 12) ∨
      2 * orderOf (a * b * a * c) ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine cycle_of_forest a b c ha hb hc hab hac hbc hgen h3 hfree (Or.inl hl) fun χ L F h2k hv Z hZ hZc hZ4 => ?_
  have hR' : ¬ CondR a b c := by
    rcases hR with hR | hR
    · rintro ⟨p, hp, h1, h2, -⟩
      rw [(Nat.prime_dvd_prime_iff_eq hp hmp).1 h1] at h2
      exact hR h2
    · exact hR
  have hC : ¬ CondC a b c := fun hC => by
    refine odd_of_condC L.toPar hmp (hmp.odd_of_ne_two (by omega)) hC ?_
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c}), F.cardD]
    obtain ⟨j, hj⟩ := hv
    exact ⟨j * orderOf (b * c), by rw [hj]; ring⟩
  have key : 12 * ∑ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤
          orderOf (b * c) * Nat.card (G ⧸ Subgroup.closure {b, c}) →
      ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ Subgroup.closure {b, c})) S ∧
        2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c}) := by
    intro h
    have hn := near_of_not L hfree h2k hC hR' hZ
    rw [hmp.primeFactors, card_singleton] at hn
    exact forest_of_expansion F (by omega) (by omega) (by omega) (hZc ▸ even_two_mul _) hv hn
      (expansion_of_dist F (by omega) h)
  rcases h with h | h | h
  · exact key h
  · refine key (sum_dist_le F.toPts ?_)
    have e : {p | (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ 2} =
        (ball a (Subgroup.closure {b, c}) ((1 : G) : G ⧸ Subgroup.closure {b, c}) 2 : Set _) := by
      ext p; simp [ball]
    rwa [e, Set.ncard_coe_finset] at h
  · refine FaceAll.forest F.toPts hv (hZc ▸ even_two_mul _) hZ4 ?_
    rw [F.deg_two_m, hZc]
    exact Nat.mul_le_mul_left _ h

end LargeOdd

#print axioms LargeOdd.near_le
#print axioms LargeOdd.forest_of_expansion
#print axioms LargeOdd.hamilton_cycle_of_average
#print axioms LargeOdd.hamilton_cycle_of_average'
#print axioms LargeOdd.hamilton_cycle_of_prime
