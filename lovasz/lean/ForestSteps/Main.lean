import ForestSteps.Outside
import ForestSteps.SmallSets

/-! The results of `lovasz/FOREST_STEPS.md` for the Cayley graph, and the Corollary that gives a
Hamilton cycle when the loop is short compared with the degree of the point graph. -/

open Finset HardCase HardCase.Pts

namespace ForestSteps

universe u
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

lemma odd3_of_loop (L : Loop a b c χ) : ShortestLoop.Odd3 a b c χ :=
  ⟨L.I.a2, L.I.b2, L.I.c2, L.I.ab, L.I.ac, L.I.bc, L.xa, L.xb, L.xc⟩

variable [Fintype G] [DecidableEq G]

/-- **Lemma K** with the hypotheses on the graph written out. -/
theorem lemma_K_graph (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h3 : (a * b) ^ 3 = 1) (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hl : Odd (orderOf (a * c))) (hm : Odd (orderOf (b * c)))
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    {α : Type*} (T : G ⧸ Subgroup.closure {a, b} → α) (L : G ⧸ Subgroup.closure {a, c} → α)
    (hTL : ∀ g : G, g ∉ loopGroup a b c → g * a ∉ loopGroup a b c → T g = L g) :
    ∃ x, (∀ p, T p = x) ∧ ∀ p, L p = x := by
  obtain ⟨χ, L'⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have h3' : orderOf (a * b) = 3 := orderOf_eq_prime h3 fun h => hab (by
    rw [mul_eq_one_iff_eq_inv.1 h]; exact inv_eq_of_mul_eq_one_left L'.I.b2)
  exact lemma_K (odd3_of_loop L') (dist_of_card h2k) ⟨h3' ▸ by decide, hl, hm⟩ T L hTL hgen

/-- **Corollary of Lemma K**, with the hypotheses on the graph written out. -/
theorem crossing_graph (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h3 : (a * b) ^ 3 = 1) (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hl : Odd (orderOf (a * c))) (hm : Odd (orderOf (b * c)))
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
    (hring : ∀ g, (∃ p ∈ tri a b (Subgroup.closure {b, c}) g,
        ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q ∧ p ∈ Z ∧ q ∈ Z) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure ({a, b} : Set G))
    (hcons : ∀ g : G, ∃ j n : ℕ, 0 < n ∧ ∀ i < orderOf (a * c),
      (((g * (a * c) ^ (j + i) : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ∉ Z ↔ i < n))
    (B : Finset (G ⧸ Subgroup.closure {b, c})) (hBZ : Disjoint B Z) (hB : B.Nonempty)
    (hB' : ∃ p, p ∉ B ∧ p ∉ Z) : 0 < cut a b (Subgroup.closure {b, c}) Z B := by
  obtain ⟨χ, L'⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have h3' : orderOf (a * b) = 3 := orderOf_eq_prime h3 fun h => hab (by
    rw [mul_eq_one_iff_eq_inv.1 h]; exact inv_eq_of_mul_eq_one_left L'.I.b2)
  obtain ⟨g, hg⟩ := crossing (odd3_of_loop L') (dist_of_card h2k) ⟨h3' ▸ by decide, hl, hm⟩ h3 hgen
    Z hring hcons B hBZ hB hB'
  classical
  unfold cut
  refine card_pos.2 ⟨g, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  exact hg

omit [Fintype G] [DecidableEq G] in
/-- The points of the loop are the points of the arcs `e – ea`, `e ∈ E`. -/
lemma mem_loopPoints [Finite G] (P : ShortestLoop.Odd3 a b c χ) {D : Subgroup G} (p : G ⧸ D) :
    p ∈ loopPoints a b c D ↔ ∃ g : G, OnW a b c g ∧ (g : G ⧸ D) = p := by
  have hp : ∀ i : ℕ, turn a b c ^ i ∈ Subgroup.zpowers (turn a b c) := fun i =>
    pow_mem (Subgroup.mem_zpowers _) i
  have hn : ∀ τ ∈ Subgroup.zpowers (turn a b c), ∃ i : ℕ, turn a b c ^ i = τ := fun τ hτ =>
    (mem_powers_iff_mem_zpowers (x := turn a b c)).2 hτ
  constructor
  · rintro ⟨i, rfl | rfl | rfl | rfl⟩
    · exact ⟨_, (onW_iff P).2 (Or.inl (hp i)), rfl⟩
    · exact ⟨_, (onW_iff P).2 (Or.inr (Or.inr (Or.inl (by rw [aa P]; exact hp i)))), rfl⟩
    · exact ⟨_, (onW_iff P).2 (Or.inr (Or.inr (Or.inr (by rw [bb P, aa P]; exact hp i)))), rfl⟩
    · exact ⟨_, (onW_iff P).2 (Or.inr (Or.inl (by rw [aa P, bb P, aa P]; exact hp i))), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    rcases (onW_iff P).1 hg with h | h | h | h <;> obtain ⟨i, hi⟩ := hn _ h <;> refine ⟨i, ?_⟩
    · exact Or.inl (by rw [hi])
    · exact Or.inr (Or.inr (Or.inr (by rw [hi, aa P, bb P, aa P])))
    · exact Or.inr (Or.inl (by rw [hi, aa P]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hi, aa P, bb P])))

omit [DecidableEq G] in
/-- The group `E = ⟨aba, c⟩` maps the points of the loop to themselves. -/
lemma loop_invariant (P : ShortestLoop.Odd3 a b c χ) {D : Subgroup G} {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c D) : ∀ x ∈ loopGroup a b c, tr x Z = Z := by
  have h : ∀ x ∈ loopGroup a b c, ∀ p ∈ Z, x • p ∈ Z := by
    intro x hx p hp
    rw [hZ, mem_loopPoints P] at hp ⊢
    obtain ⟨g, hg, rfl⟩ := hp
    refine ⟨x * g, ?_, rfl⟩
    exact hg.imp (fun h => mul_mem hx h) fun h => by rw [mul_assoc]; exact mul_mem hx h
  intro x hx
  ext p
  constructor
  · intro hp
    have := h x hx (x⁻¹ • p) (by rw [← mem_tr (x := x), smul_inv_smul]; exact hp)
    rwa [smul_inv_smul] at this
  · intro hp
    have := (mem_tr (x := x)).2 (h _ (inv_mem hx) p hp)
    rwa [smul_inv_smul] at this

/-- **Corollary of section 2.** `G` is a finite group generated by different involutions `a, b, c`
with `(ab)³ = 1` and a bipartite Cayley graph, and `v = |G/D|` is even, `D = ⟨b, c⟩`. The loop
`(abac)ᵏ` has `2k` different points, no triple has exactly two points on it (Z1), and
`2k ≤ 2d/9 - 1`, where `d` is the degree of the point graph. Then (Z2) holds, and there is a Hamilton
cycle. -/
theorem corollary_short (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h3 : (a * b) ^ 3 = 1) (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
    (h1 : Z1 a b (Subgroup.closure {b, c}) Z)
    (hd : 9 * (2 * orderOf (turn a b c) + 1) ≤ 2 * (nbrs a (Subgroup.closure {b, c})).ncard) :
    (∀ B : Finset (G ⧸ Subgroup.closure {b, c}), Disjoint B Z → B.Nonempty →
      (∃ p, p ∉ B ∧ p ∉ Z) → Z2 a b (Subgroup.closure {b, c}) Z B) ∧
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have P := odd3_of_loop L
  have hk := orderOf_pos (turn a b c)
  have h2 := L.two_mul_le
  have h4 : 0 < Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) :
    Subgroup G) := Nat.card_pos
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have haD : a ∉ Subgroup.closure ({b, c} : Set G) := fun h =>
    (dist_of_card h2k).x3 1 (one_mem _) (by rwa [one_mul])
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨L.I.a2, L.I.b2, L.braid, hbD⟩, L.I.c2, rfl, L.gen, haD⟩
  have hcard : Z.card = 2 * orderOf (turn a b c) := by
    rw [← h2k, ← Set.ncard_coe_finset]; congr 1; ext p; simp [hZ]
  have hEc : Nat.card (loopGroup a b c) = 2 * orderOf (turn a b c) := by
    rw [odd_sq L.xc (Par.c_mem (a := a) (b := b)), L.toPar.even_loopGroup, Nat.card_zpowers]
  have hz2 : ∀ B : Finset (G ⧸ Subgroup.closure {b, c}), Disjoint B Z → B.Nonempty →
      (∃ p, p ∉ B ∧ p ∉ Z) → Z2 a b (Subgroup.closure {b, c}) Z B := fun B b1 b2 b3 =>
    z2_of_small H h1 (loopGroup a b c) (loop_invariant P hZ) (by rw [hcard, hEc])
      (by rw [hEc]; exact hd) B ⟨b1, b2, b3⟩
  refine ⟨hz2, ?_⟩
  obtain ⟨S, hS, hcS⟩ := theoremL H (by omega) hv ⟨_, hcard.trans (two_mul _)⟩ (by omega) h1 hz2
  have hZc : (Z : Set (G ⧸ Subgroup.closure {b, c})) = loopPoints a b c _ := by
    ext p; simp [hZ]
  rw [hZc] at hS
  rw [← Set.ncard_coe_finset Z, hZc] at hcS
  exact L.hamiltonian (L.one_cycle_of_distinct h2k) S hS hcS

end ForestSteps
