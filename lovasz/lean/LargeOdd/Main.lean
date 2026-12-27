import LargeOdd.Growth
import LargeOdd.Conditions
import FaceAll.Main
import PathTheorem.NonBipartite

/-! Theorems 1, 2 and 3 of `lovasz/large_odd/LARGE_ODD.md`: the loop `(abac)ᵏ` gives a Hamilton cycle when
the average distance of two points is small compared with `|bc|`, or when the loop is short, and Theorem G:
the same if balls of points grow and the points outside the loop are connected. -/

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

lemma mem_loop {p : G ⧸ Subgroup.closure {b, c}}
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
/-- The points outside the loop are connected, by steps between neighbours. (Or there are none.) -/
def OutsideConnected (a b c : G) : Prop :=
  ((pointGraph a (Subgroup.closure {b, c})).induce {p | p ∉ loopPoints a b c (Subgroup.closure {b, c})}).Preconnected

lemma ball_ncard [Fintype G] (D : Subgroup G) (r : ℕ) :
    {p | (pointGraph a D).dist ((1 : G) : G ⧸ D) p ≤ r}.ncard = (ball a D ((1 : G) : G ⧸ D) r).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [ball]

/-- The forest of Theorem G for the points of the loop. -/
lemma forest_of_balls [Fintype G] {m ν : ℕ} (L : Loop a b c χ) (F : Free2 a b c (Subgroup.closure {b, c}) m)
    {Z : Finset (G ⧸ Subgroup.closure {b, c})} (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
    (hZc : Z.card = 2 * orderOf (turn a b c)) (hZ4 : 4 ≤ Z.card)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hn : ∀ p, (Z.filter fun q => Arc a (Subgroup.closure {b, c}) p q).card ≤ ν)
    {r : ℕ} (hr : 2 ≤ r) (hm : 15 ≤ m) (hmr : 15 * r ≤ 2 * m) (hν : 2 * r * ν ≤ m) (hU : OutsideConnected a b c)
    (hb : 20 * (2 * r + 1) * m ≤
        {p | (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ r}.ncard ∨
      ∀ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ r) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ Subgroup.closure {b, c})) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c}) := by
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hZ' : ∀ p, p ∈ Z ↔ ∃ e ∈ loopGroup a b c, p = (e : G) ∨ p = (e * a : G) := fun p =>
    (hZ p).trans (L.mem_loopPoints hbD)
  rw [ball_ncard] at hb
  refine forest_of_growth F (E := loopGroup a b c) (fun e he p hp => ?_) ?_ (fun p hp => ?_) hr hm hmr hν (by omega)
    (hZc ▸ even_two_mul _) hv hn (fun A hA h0 h x hx => ?_) hb
  · obtain ⟨e', he', h⟩ := (hZ' p).1 hp
    refine (hZ' _).2 ⟨e * e', Subgroup.mul_mem _ he he', ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [mul_assoc]; rfl)
  · rw [odd_sq L.xc (Par.c_mem (a := a) (b := b)), L.toPar.even_loopGroup, Nat.card_zpowers, hZc]
  · -- two neighbours on the loop
    obtain ⟨e, he, h⟩ := (hZ' p).1 hp
    have two : ∀ x ∈ Subgroup.closure ({b, c} : Set G), x ≠ 1 → ∀ g : G, (g : G ⧸ Subgroup.closure {b, c}) = p →
        ((g * a : G) : G ⧸ Subgroup.closure {b, c}) ∈ Z → ((g * x * a : G) : G ⧸ Subgroup.closure {b, c}) ∈ Z →
        2 ≤ (Z.filter fun q => Arc a (Subgroup.closure {b, c}) p q).card := by
      intro x hx hx1 g hg h1 h2
      have hne : ((g * a : G) : G ⧸ Subgroup.closure {b, c}) ≠ (g * x * a : G) := fun h => by
        have h3 := QuotientGroup.eq.1 h
        have e1 : (g * a)⁻¹ * (g * x * a) = a * x * a := by rw [mul_inv_rev, L.toPar.ia]; group
        rw [e1] at h3
        exact hx1 (F.free x hx h3)
      rw [← card_pair hne]
      refine card_le_card (insert_subset (mem_filter.2 ⟨h1, g, hg, rfl⟩) (singleton_subset_iff.2
        (mem_filter.2 ⟨h2, g * x, ?_, rfl⟩)))
      rw [QuotientGroup.mk_mul_of_mem _ hx, hg]
    rcases h with rfl | rfl
    · exact two c hcD L.I.c1 e rfl ((hZ' _).2 ⟨e, he, Or.inr rfl⟩)
        ((hZ' _).2 ⟨e * c, Subgroup.mul_mem _ he Par.c_mem, Or.inr rfl⟩)
    · refine two b hbD L.I.b1 (e * a) rfl ((hZ' _).2 ⟨e, he, Or.inl ?_⟩)
        ((hZ' _).2 ⟨e * (a * b * a), Subgroup.mul_mem _ he Par.s_mem, Or.inl ?_⟩)
      · rw [mul_assoc, L.I.a2, mul_one]
      · simp only [mul_assoc]
  · -- a set without edges to other points outside the loop
    obtain ⟨y, hy⟩ := h0
    have step : ∀ p q, p ∈ A → q ∉ Z → Arc a (Subgroup.closure {b, c}) p q → q ∈ A := by
      rintro p q hp hq ⟨g, rfl, rfl⟩
      by_contra hqA
      have : g ∈ (∅ : Finset G) := by
        rw [← card_eq_zero.1 h]
        exact mem_filter.2 ⟨mem_univ _, hp, mem_compl.2 fun h => (mem_union.1 h).elim hqA hq⟩
      exact absurd this (notMem_empty _)
    have hy' : y ∉ loopPoints a b c (Subgroup.closure {b, c}) := fun h => disjoint_left.1 hA hy ((hZ y).2 h)
    have hx' : x ∉ loopPoints a b c (Subgroup.closure {b, c}) := fun h => hx ((hZ x).2 h)
    obtain ⟨w⟩ := hU ⟨y, hy'⟩ ⟨x, hx'⟩
    have walk : ∀ p q, ((pointGraph a (Subgroup.closure {b, c})).induce
        {p | p ∉ loopPoints a b c (Subgroup.closure {b, c})}).Walk p q → p.1 ∈ A → q.1 ∈ A := by
      intro p q w
      induction w with
      | nil => exact id
      | @cons p q _ h _ ih =>
        exact fun hp => ih (step p.1 q.1 hp (fun h => q.2 ((hZ _).1 h)) ((adj_iff L.I.a2).1 h).2)
    exact walk _ _ w hy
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

lemma card_near {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {m n : ℕ} (F : Free2 a b c D m)
    {Z : Finset (G ⧸ D)} {S : Set (G ⧸ D)} (hZ : ∀ p, p ∈ Z ↔ p ∈ S)
    (hn : ∀ p, {q | q ∈ S ∧ (pointGraph a D).Adj p q}.ncard ≤ n) (p : G ⧸ D) :
    (Z.filter fun q => Arc a D p q).card ≤ n := by
  refine le_trans (le_of_eq ?_) (hn p)
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp only [coe_filter, Set.mem_ofPred_eq, hZ]
  refine and_congr_right fun _ => ⟨fun h => (adj_iff F.a2).2 ⟨?_, h⟩, fun h => ((adj_iff F.a2).1 h).2⟩
  obtain ⟨g, rfl, rfl⟩ := h
  exact F.ne1 g

/-- **Theorem N** of `LARGE_ODD.md`. Let the Cayley graph be bipartite and the number of points even, let
`D ∩ aDa = 1`, and let the `2k` points of the loop be different. If no point with a neighbour on the loop is
fixed by more than `h` powers of `t = abac`, every point has at most `4h(1 + Σ c_p)` neighbours on the loop. -/
theorem neighbours_le {G : Type u} [Group G] [Fintype G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hpts : Odd (orderOf (a * c)) ∨
      (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (a * b * a * c)) (h : ℕ)
    (hh : ∀ p : G ⧸ Subgroup.closure {b, c}, (∃ q ∈ loopPoints a b c (Subgroup.closure {b, c}),
        (pointGraph a (Subgroup.closure {b, c})).Adj p q) →
      {r | r ∈ Subgroup.zpowers (a * b * a * c) ∧ r • p = p}.ncard ≤ h) (p : G ⧸ Subgroup.closure {b, c}) :
    {q | q ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
      (pointGraph a (Subgroup.closure {b, c})).Adj p q}.ncard ≤ 4 * h * (1 + cSum a b c) := by
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have h2k := hpts.elim (fun h => distinct_of_odd L h hfree) id
  obtain ⟨x1, x2⟩ := powers_of_distinct L h2k
  have haD : a ∉ Subgroup.closure {b, c} := fun h => by
    have := L.toPar.lemma1 L.even (Subgroup.one_mem _)
    rw [one_mul] at this; exact this h
  have hadj : ∀ p q, Arc a (Subgroup.closure {b, c}) p q → (pointGraph a (Subgroup.closure {b, c})).Adj p q := by
    rintro p q ⟨g, rfl, rfl⟩
    refine (adj_iff L.I.a2).2 ⟨fun h => haD ?_, g, rfl, rfl⟩
    have := QuotientGroup.eq.1 h
    rwa [inv_mul_cancel_left] at this
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) := univ.filter fun p => p ∈ loopPoints a b c (Subgroup.closure {b, c})
  have hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}) := fun p => by simp [Z]
  refine le_trans (le_of_eq ?_) (near_le L.toPar x1 x2 hfree (Z := Z) (h := h) (fun p hp => mem_loop ((hZ p).1 hp))
    (fun g ⟨q, hq, hq'⟩ => ?_) p)
  · rw [← Set.ncard_coe_finset]
    congr 1; ext q
    simp only [coe_filter, Set.mem_ofPred_eq, hZ]
    exact and_congr_right fun _ => ⟨fun h => ((adj_iff L.I.a2).1 h).2, hadj p q⟩
  · refine le_trans (le_of_eq ?_) (hh g ⟨q, (hZ q).1 hq, hadj _ _ hq'⟩)
    rw [← Set.ncard_coe_finset]
    congr 1; ext r
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    change _ ↔ ((r * g : G) : G ⧸ Subgroup.closure {b, c}) = g
    rw [eq_comm, QuotientGroup.eq, mul_assoc]

/-- **Lemma P** of `LARGE_ODD.md`: if `|bc|` is an odd prime, the Cayley graph is bipartite and (C) holds,
the number of points is odd. -/
theorem odd_points {G : Type u} [Group G] [Fintype G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hmp : (orderOf (b * c)).Prime) (hmo : Odd (orderOf (b * c))) (hC : CondC a b c) :
    Odd (Nat.card (G ⧸ Subgroup.closure {b, c})) := by
  by_contra hv
  rw [Nat.not_odd_iff_even] at hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  refine odd_of_condC L.toPar hmp hmo hC ?_
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c}), card_dihedral L.I]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j * orderOf (b * c), by rw [hj]; ring⟩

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
  refine forest_of_expansion F hm hnm (by omega) (hZc ▸ even_two_mul _) hv (card_near F hZ hn)
    (expansion_of_dist F (by omega) hdist)

/-- **Theorem G** of `lovasz/large_odd/LARGE_ODD.md`. The group and the loop are as in Theorem 1. Let `r ≥ 2`,
`m = |bc| ≥ 15` and `m ≥ 7.5 r`, let every point have at most `n ≤ m/2r` neighbours on the loop, and let the
points outside the loop be connected. If at least `20(2r + 1)m` points have distance at most `r` from a
point, or all of them, then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_growth {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hpts : Odd (orderOf (a * c)) ∨
      (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (a * b * a * c))
    (r : ℕ) (hr : 2 ≤ r) (hm : 15 ≤ orderOf (b * c)) (hmr : 15 * r ≤ 2 * orderOf (b * c))
    (n : ℕ) (hnm : 2 * r * n ≤ orderOf (b * c))
    (hn : ∀ p, {q | q ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
      (pointGraph a (Subgroup.closure {b, c})).Adj p q}.ncard ≤ n)
    (hU : OutsideConnected a b c)
    (hball : 20 * (2 * r + 1) * orderOf (b * c) ≤
        {p | (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ r}.ncard ∨
      ∀ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ r) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  cycle_of_forest a b c ha hb hc hab hac hbc hgen h3 hfree hpts fun _ L F _ hv _ hZ hZc hZ4 =>
    forest_of_balls L F hZ hZc hZ4 hv (card_near F hZ hn) hr hm hmr hnm hU hball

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
    rw [← prod_const]; exact prod_le_prod h7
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
  have hZ' := fun p hp => mem_loop ((hZ p).1 hp)
  have h1 := near_le L.toPar x1 x2 hfree hZ' (stab_le_one L.toPar hfree hR hZ') p
  have h2 := cSum_le (orderOf_pos (b * c)) hC
  omega

/-- **Theorem 3** of `LARGE_ODD.md`. `|ac|` is odd, `m = |bc| ≥ 36` is odd with `ω` prime factors,
`D ∩ aDa = 1`, and neither (C) nor (R) holds. There is a Hamilton cycle if one of the following holds: the
average distance of two points is at most `m/(4ω + 8)`; or `m ≥ 16(ω + 1)`, the points outside the loop are
connected, and at least `100m` points have distance at most `2` from a point; or `2|abac| ≤ m`. -/
theorem hamilton_cycle_of_odd_order {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hl : Odd (orderOf (a * c))) (hm : 36 ≤ orderOf (b * c)) (hmo : Odd (orderOf (b * c)))
    (hC : ¬ CondC a b c) (hR : ¬ CondR a b c)
    (h : (4 * (orderOf (b * c)).primeFactors.card + 8) *
        ∑ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤
          orderOf (b * c) * Nat.card (G ⧸ Subgroup.closure {b, c}) ∨
      (16 * ((orderOf (b * c)).primeFactors.card + 1) ≤ orderOf (b * c) ∧ OutsideConnected a b c ∧
        100 * orderOf (b * c) ≤
          {p | (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ 2}.ncard) ∨
      2 * orderOf (a * b * a * c) ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine cycle_of_forest a b c ha hb hc hab hac hbc hgen h3 hfree (Or.inl hl) fun χ L F h2k hv Z hZ hZc hZ4 => ?_
  rcases h with h | ⟨h, hU, hball⟩ | h
  · have := omega_le hm hmo
    exact forest_of_expansion F (by omega) (by omega) (by omega) (hZc ▸ even_two_mul _) hv
      (near_of_not L hfree h2k hC hR hZ) (expansion_of_dist F (by omega) h)
  · exact forest_of_balls L F hZ hZc hZ4 hv (near_of_not L hfree h2k hC hR hZ) le_rfl (by omega) (by omega)
      (by omega) hU (Or.inl hball)
  · refine FaceAll.forest F.toPts hv (hZc ▸ even_two_mul _) hZ4 ?_
    rw [F.deg_two_m, hZc]
    exact Nat.mul_le_mul_left _ h

/-- **Theorem 2** of `LARGE_ODD.md`. `|ac|` is odd, `m = |bc| ≥ 29` is prime,
`D ∩ aDa = 1`, and `m` does not divide `|abac|` or (R) does not hold. There are `v` points in all and `b`
points at distance at most `2` from a point. There is a Hamilton cycle if one of the following holds: the
average distance of two points is at most `m/12`; or `5v ≤ b(m/12 + 1)`; or `m ≥ 32`, the points outside the
loop are connected and `b ≥ 100m`; or `2|abac| ≤ m`. -/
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
      (32 ≤ orderOf (b * c) ∧ OutsideConnected a b c ∧ 100 * orderOf (b * c) ≤
        {p | (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤ 2}.ncard) ∨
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
  have hn := near_of_not L hfree h2k hC hR' hZ
  rw [hmp.primeFactors, card_singleton] at hn
  have key : 12 * ∑ p, (pointGraph a (Subgroup.closure {b, c})).dist ((1 : G) : G ⧸ Subgroup.closure {b, c}) p ≤
          orderOf (b * c) * Nat.card (G ⧸ Subgroup.closure {b, c}) →
      ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ Subgroup.closure {b, c})) S ∧
        2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c}) := by
    intro h
    exact forest_of_expansion F (by omega) (by omega) (by omega) (hZc ▸ even_two_mul _) hv hn
      (expansion_of_dist F (by omega) h)
  rcases h with h | h | ⟨h, hU, hball⟩ | h
  · exact key h
  · rw [ball_ncard] at h
    exact key (sum_dist_le F.toPts h)
  · exact forest_of_balls L F hZ hZc hZ4 hv hn le_rfl (by omega) (by omega) (by omega) hU (Or.inl hball)
  · refine FaceAll.forest F.toPts hv (hZc ▸ even_two_mul _) hZ4 ?_
    rw [F.deg_two_m, hZc]
    exact Nat.mul_le_mul_left _ h

end LargeOdd

#print axioms LargeOdd.neighbours_le
#print axioms LargeOdd.odd_points
#print axioms LargeOdd.stab_le_one
#print axioms LargeOdd.condC_of_cSum
#print axioms LargeOdd.forest_of_growth
#print axioms LargeOdd.forest_of_expansion
#print axioms LargeOdd.hamilton_cycle_of_average
#print axioms LargeOdd.hamilton_cycle_of_growth
#print axioms LargeOdd.hamilton_cycle_of_odd_order
#print axioms LargeOdd.hamilton_cycle_of_prime
