import HardCase.TheoremL

/-! The Corollary in section 2 of `lovasz/LOOP.md`: the loop `(abac)ᵏ` with `2k` different points
and no small cut outside it gives a Hamilton cycle. -/

namespace HardCase

universe u

open TheoremD hiding Good Good.const Good.connected

variable {G : Type u} [Group G] {a b c : G}

namespace Loop
variable {χ : G →* ℤˣ} [Finite G] (L : Loop a b c χ)
include L

/-- the points `tⁱD` and `tⁱaD` of the loop, `i < k` -/
def pt (a b c : G) (D : Subgroup G) (x : Fin (orderOf (turn a b c)) × Bool) : G ⧸ D :=
  ((turn a b c ^ (x.1 : ℕ) * if x.2 then a else 1 : G) : G ⧸ D)

omit L in
lemma range_pt {D : Subgroup G} (hb : b ∈ D) (hc : c ∈ D) :
    Set.range (pt a b c D) = loopPoints a b c D := by
  have hk := orderOf_pos (turn a b c)
  have key : ∀ (i : ℕ) (s : Bool), ((turn a b c ^ i * if s then a else 1 : G) : G ⧸ D) ∈
      Set.range (pt a b c D) := fun i s =>
    ⟨(⟨i % orderOf (turn a b c), Nat.mod_lt _ hk⟩, s), by simp only [pt, pow_mod_orderOf]⟩
  ext p
  constructor
  · rintro ⟨⟨i, s⟩, rfl⟩
    cases s
    · exact ⟨i, Or.inl (by simp [pt])⟩
    · exact ⟨i, Or.inr (Or.inl (by simp [pt]))⟩
  · rintro ⟨i, h | h | h | h⟩
    · simpa [h] using key i false
    · simpa [h] using key i true
    · rw [QuotientGroup.mk_mul_of_mem _ hb] at h
      simpa [h] using key i true
    · have := key (i + 1) false
      rw [Par.turn_succ] at this
      simp only [Bool.false_eq_true, ite_false, mul_one] at this
      rw [QuotientGroup.mk_mul_of_mem _ hc] at this
      rwa [h]

omit L in
/-- If the `2k` points of the loop are different, a power of `t` that fixes `D` or `aD` is `1`. -/
lemma dvd_of_distinct
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (s : Bool) (n : ℤ)
    (h : ((turn a b c ^ n * if s then a else 1 : G) : G ⧸ Subgroup.closure {b, c}) =
      ((if s then a else 1 : G) : G ⧸ Subgroup.closure {b, c})) :
    (orderOf (turn a b c) : ℤ) ∣ n := by
  classical
  set D := Subgroup.closure {b, c} with hD
  have hb : b ∈ D := Subgroup.subset_closure (by simp)
  have hc : c ∈ D := Subgroup.subset_closure (by simp)
  have hk := orderOf_pos (turn a b c)
  have hinj : Function.Injective (pt a b c D) := by
    rw [← Set.injOn_univ, ← Finset.coe_univ, ← Finset.card_image_iff, ← Set.ncard_coe_finset,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, range_pt hb hc, h2k]
    simp [mul_comm]
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2
    (Subgroup.zpow_mem_zpowers _ n)
  simp only at hi
  rw [← hi, ← pow_mod_orderOf] at h
  have := hinj (a₁ := (⟨i % orderOf (turn a b c), Nat.mod_lt _ hk⟩, s)) (a₂ := (⟨0, hk⟩, s))
    (by simpa [pt] using h)
  have h3 : i % orderOf (turn a b c) = 0 := congrArg (fun x => (x.1 : ℕ)) this
  rw [orderOf_dvd_iff_zpow_eq_one, ← hi, ← pow_mod_orderOf, h3, pow_zero]

/-- If the `2k` points of the loop are different, toggling the loop leaves one cycle. -/
lemma one_cycle_of_distinct
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c)) :
    (loopCycles a b c (Subgroup.closure {b, c})).ncard = 1 := by
  classical
  set D := Subgroup.closure {b, c} with hD
  have hb : b ∈ D := Subgroup.subset_closure (by simp)
  have hc : c ∈ D := Subgroup.subset_closure (by simp)
  have h1 := dvd_of_distinct h2k
  obtain ⟨j, j', u, u', X, hu, hu'⟩ := L.exists_exps
  have h2 : (orderOf (turn a b c) : ℤ) ∣ u := h1 false u (by
    simp only [Bool.false_eq_true, ite_false, mul_one]
    rw [hu, QuotientGroup.eq, mul_one]
    exact D.inv_mem (Subgroup.pow_mem _ bcD _))
  have h3 : (orderOf (turn a b c) : ℤ) ∣ u' := h1 true u' (by
    simp only [ite_true]
    rw [hu', mul_assoc _ a a, L.I.a2, mul_one]
    exact QuotientGroup.mk_mul_of_mem _ (Subgroup.pow_mem _ cbD _))
  rw [L.ncard_eq_gcd X hu hu']
  have h4 := Int.gcd_dvd_left (orderOf (turn a b c) : ℤ) (1 + u' - u)
  have h5 := Int.gcd_dvd_right (orderOf (turn a b c) : ℤ) (1 + u' - u)
  have h6 := (h5.sub (h4.trans h3)).add (h4.trans h2)
  rw [show 1 + u' - u - u' + u = 1 by ring] at h6
  exact Nat.dvd_one.1 (by exact_mod_cast h6)

end Loop

open Classical in
/-- What the hypotheses of the Corollaries of `LOOP.md` give: the set of points of the loop, with
(Z1) and an even number of points. -/
lemma loop_setup [Fintype G] {χ : G →* ℤˣ} (L : Loop a b c χ)
    {D : Subgroup G} (hD : D = Subgroup.closure {b, c})
    (hd : 6 ≤ (nbrs a D).ncard)
    (h2k : (loopPoints a b c D).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b D g,
        ∃ q ∈ tri a b D g, p ≠ q ∧
          p ∈ loopPoints a b c D ∧
          q ∈ loopPoints a b c D) →
      ∃ i : ℕ, tri a b D g =
        tri a b D (turn a b c ^ i))
    {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c D) :
    Pts a b c D ∧ Even Z.card ∧ 4 ≤ Z.card ∧
      Z1 a b D Z := by
  have hb : b ∈ D := hD ▸ Subgroup.subset_closure (by simp)
  have hc : c ∈ D := hD ▸ Subgroup.subset_closure (by simp)
  have ha : a ∉ D := by
    intro ha
    have : nbrs a D ⊆ {((1 : G) : G ⧸ D)} := by
      rintro p ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq.2 (by simpa using D.mul_mem hx ha)).symm
    have := Set.ncard_le_ncard this
    rw [Set.ncard_singleton] at this
    omega
  have H : Pts a b c D := ⟨⟨L.I.a2, L.I.b2, L.braid, hb⟩, L.I.c2, hD, L.gen, ha⟩
  have hcard : Z.card = 2 * orderOf (turn a b c) := by
    rw [← h2k, ← Set.ncard_coe_finset]; congr 1; ext p; simp [hZ]
  have h2 := L.two_mul_le
  have h3 : 0 < Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) :
    Subgroup G) := Nat.card_pos
  refine ⟨H, ⟨_, hcard.trans (two_mul _)⟩, by omega, fun g hg => ?_⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < _ by rw [hg]; omega)
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
  obtain ⟨i, hi⟩ := hring g ⟨p, hp1, q, hq1, hpq, (hZ p).1 hp2, (hZ q).1 hq2⟩
  have h4 : (tri a b D g).filter (fun p => p ∈ Z) = tri a b D g := by
    refine Finset.filter_true_of_mem fun r hr => (hZ r).2 ?_
    rw [hi] at hr
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr (Or.inl rfl)⟩
    · refine ⟨i, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [H.paba]
  rw [h4, H.tri_card] at hg
  omega

/-- **Corollary of Theorem L** (`LOOP.md`, section 2). `G` is a finite group generated by distinct
involutions `a, b, c` with `(ab)³ = 1` and a bipartite Cayley graph, `v = |G/D|` is even for
`D = ⟨b, c⟩`, and a point has `d ≥ 6` neighbours. Suppose the walk `(abac)ᵏ` visits `2k` different
points, only the ring triples (those of `tⁱ`, `t = abac`) have more than one point on it, and every
proper nonempty set `B` of the points outside it is crossed by at least `|bc|` triples. Then there is
a Hamilton cycle. -/
theorem corollaryL {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : 6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b (Subgroup.closure {b, c}) g,
        ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q ∧
          p ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
          q ∈ loopPoints a b c (Subgroup.closure {b, c})) →
      ∃ i : ℕ, tri a b (Subgroup.closure {b, c}) g =
        tri a b (Subgroup.closure {b, c}) (turn a b c ^ i))
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
    (h2 : ∀ B : Finset (G ⧸ Subgroup.closure {b, c}), Disjoint B Z → B.Nonempty →
      (∃ p, p ∉ B ∧ p ∉ Z) → Z2 a b (Subgroup.closure {b, c}) Z B) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  obtain ⟨H, hZe, hZ4, h1⟩ := loop_setup L rfl hd h2k hring hZ
  obtain ⟨S, hS, hcard⟩ := theoremL H hd hv hZe hZ4 h1 h2
  have hZc : (Z : Set (G ⧸ Subgroup.closure {b, c})) = loopPoints a b c _ := by
    ext p; simp [hZ]
  rw [hZc] at hS
  rw [← Set.ncard_coe_finset Z, hZc] at hcard
  exact L.hamiltonian (L.one_cycle_of_distinct h2k) S hS hcard

end HardCase

#print axioms HardCase.theoremLplus
#print axioms HardCase.theoremL
#print axioms HardCase.corollaryL
