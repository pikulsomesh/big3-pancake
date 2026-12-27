import ShortChains.Main
import FewCommon.Tree

/-! Closed chains of 4 hexagons and no 3-chain (`SMALL_M.md`, 9.1): bags as in `FewCommon.Tree` if
`400 J ≤ |bc|`. The curve and the bags are those of `ShortChains`. -/

namespace FewCommon

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding Bags Nb bags_of_clu bags_of_curve exists_bags hamilton_cycle_of_trees
open BagTree (Nb)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (hZ : Fintype.card Z ≤ 2)
  (K : Clu a b c D g i neg f e)

include H xb xc T B hZ K in
/-- **The bags of a 4-chain**, if `400 J ≤ m`. -/
theorem bags_of_clu [Finite G] {J : ℕ} (hJ : Common a D J) (hm : 400 * J ≤ orderOf (c * b)) :
    Bags a D (Set.toFinite (X0 a b c D g i neg e)).toFinset (bagOf a b c D g i neg f e)
      (orderOf (c * b)) := by
  have J2 := two_le_J H xb xc B hJ
  have cX := card_X0 H xb xc T B hZ (e := e)
  have ct := card_tp (a := a) (b := b) (D := D) (e := e) hZ
  have m0 := orderOf_pos (c * b)
  refine ⟨?_, fun x => ?_, fun p hp => ?_, ?_, ?_⟩
  · have hmem : ∀ q, tp a b D e q ∉ X0 a b c D g i neg e := by
      rintro q (h | ⟨q', h1, h2⟩)
      · exact K.off q h
      · exact h2 (by rw [K.sep _ _ h1])
    rintro ⟨_, p, rfl⟩
    simp only [Set.Finite.mem_toFinset]
    by_cases hp : p ∈ X0 a b c D g i neg e
    · rcases hp with hp | ⟨q, h1, -⟩
      · refine ⟨tp a b D e (f p, true), hmem _, Subtype.ext ?_⟩
        simp only [bagOf]
        rw [ShortChains.lab_off f (K.off _), con_true K, ShortChains.lab_on f hp]
        rfl
      · refine ⟨tp a b D e q, hmem _, Subtype.ext ?_⟩
        simp only [bagOf]
        by_cases h2 : OnC a b c D g i neg p
        · -- a point of the curve is in no band
          exfalso
          rcases (bs_iff H xb xc T B).1 h1 with h3 | h3 | ⟨r, h3, -⟩
          · exact K.off q (h3 ▸ h2)
          · exact Bnd.off H xb xc T B h3 h2
          · exact Bnd.off H xb xc T B h3 h2
        · rw [ShortChains.lab_off f (K.off _), ShortChains.lab_off f h2]
          congr 2
          exact (Quotient.sound h1).symm
    · exact ⟨p, hp, rfl⟩
  · simp only [Set.Finite.mem_toFinset]
    by_cases h : ∃ p, (p ∉ X0 a b c D g i neg e ∧ bagOf a b c D g i neg f e p = x) ∧
        p ∉ Set.range (tp a b D e)
    · obtain ⟨p, ⟨h1, h2⟩, h3⟩ := h
      refine ((Set.ncard_le_ncard (fun q hq => ?_) (Set.toFinite _)).trans
        (three_points H xb xc T B p)).trans (by norm_num)
      exact (bag_eq K h1 hq.1 (h2.trans hq.2.symm)).resolve_left fun h => h3 h.1
    · push Not at h
      exact (Set.ncard_le_ncard (fun q hq => h q hq) (Set.toFinite _)).trans ct
  · simp only [Set.Finite.mem_toFinset] at hp ⊢
    have h : {q | Nb a D p q ∧ (q ∈ X0 a b c D g i neg e ∨ ∃ r, r ∉ X0 a b c D g i neg e ∧ r ≠ q ∧
        bagOf a b c D g i neg f e r = bagOf a b c D g i neg f e q)} ⊆
        (X0 a b c D g i neg e ∪ Set.range (tp a b D e)) ∪
          ⋃ k, {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q} := by
      rintro q ⟨h1, h2⟩
      by_cases hq : q ∈ X0 a b c D g i neg e
      · exact Or.inl (Or.inl hq)
      obtain ⟨r, hr, hrq, hb⟩ := h2.resolve_left hq
      rcases bag_eq K hq hr hb.symm with h3 | h3
      · exact Or.inl (Or.inr h3.1)
      · have : ∃ s, Bnd a b c D g i q s := by
          rcases (bs_iff H xb xc T B).1 h3 with h4 | h4 | ⟨s, h4, -⟩
          exacts [absurd h4.symm hrq, ⟨_, h4⟩, ⟨_, h4⟩]
        obtain ⟨s, k, h4⟩ := this
        exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, BK.nbr H xb xc T B h4⟩)
    have h1 := Set.ncard_le_ncard h (Set.toFinite _)
    have h2 := h1.trans (Set.ncard_union_le _ _)
    have h3 := Set.ncard_union_le (X0 a b c D g i neg e) (Set.range (tp a b D e))
    have h4 := ncard_iUnion_le' (n := J)
      (s := fun k => {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q})
      fun k => hJ _ _ fun h => hp (Or.inl (Or.inl ⟨k, h⟩))
    rw [ZMod.card] at h4
    omega
  · rw [← Set.ncard_eq_toFinset_card (X0 a b c D g i neg e)]; omega
  · simp only [Set.Finite.mem_toFinset]
    -- the second end of the band at `P_k`
    let F : ZMod 4 → G ⧸ D → G ⧸ D := fun k p =>
      if h : ∃ q, BK a b c D g i k p q then h.choose else p
    have hF : ∀ {k p q}, BK a b c D g i k p q → F k p = q := by
      intro k p q h
      have h1 : ∃ q, BK a b c D g i k p q := ⟨q, h⟩
      simp only [F]
      rw [dite_eq_left h1]
      rcases BK.k H xb xc T B h1.choose_spec h with h2 | h2
      · exact h2.2
      · exact absurd h2.symm (s1 _).2.1
    have h : {s : (G ⧸ D) × (G ⧸ D) | s.1 ∉ X0 a b c D g i neg e ∧ s.2 ∉ X0 a b c D g i neg e ∧
        s.1 ≠ s.2 ∧ bagOf a b c D g i neg f e s.1 = bagOf a b c D g i neg f e s.2} ⊆
        (Set.range (fun t : (Z × Bool) × (Z × Bool) => (tp a b D e t.1, tp a b D e t.2)) ∪
          Set.range fun t : (ZMod 4 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D))) ∪
          ⋃ t : ZMod 4 × ZMod 4, (fun r => (F t.1 r, F t.2 r)) ''
            {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r} := by
      rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
      rcases bag_eq K h1 h2 h4 with ⟨⟨t, h5⟩, ⟨t', h6⟩⟩ | h5
      · exact Or.inl (Or.inl ⟨(t, t'), Prod.ext h5 h6⟩)
      rcases (bs_iff H xb xc T B).1 h5 with h5 | ⟨k, j, s, h0, hj, h5, h6⟩ | ⟨r, ⟨k, h5⟩, ⟨k', h6⟩⟩
      · exact absurd h5 h3
      · exact Or.inl (Or.inr ⟨((k, ⟨j, by have := B.turn k; omega⟩), s),
          Prod.ext h5.symm h6.symm⟩)
      · have h5' : BK a b c D g i k r p := by
          obtain ⟨j, s, x1, x2, x3, x4⟩ := h5
          exact ⟨j, !s, x1, x2, x4, by rw [Bool.not_not]; exact x3⟩
        refine Or.inr (Set.mem_iUnion.2 ⟨(k, k'), r, ⟨fun hk => ?_, BK.nbr H xb xc T B h5',
          BK.nbr H xb xc T B h6⟩, Prod.ext (hF h5') (hF h6)⟩)
        simp only at hk
        subst hk
        exact h3 ((hF h5').symm.trans (hF h6))
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_union_le
      (Set.range (fun t : (Z × Bool) × (Z × Bool) => (tp a b D e t.1, tp a b D e t.2)))
      (Set.range fun t : (ZMod 4 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D)))
    have h3 := ncard_range_le
      (fun t : (Z × Bool) × (Z × Bool) => (tp a b D e t.1, tp a b D e t.2))
    have h4 := ncard_range_le fun t : (ZMod 4 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D))
    have h5 := ncard_iUnion_le' (n := J) (s := fun t : ZMod 4 × ZMod 4 =>
      (fun r => (F t.1 r, F t.2 r)) ''
        {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r}) fun t => by
      refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
      by_cases ht : t.1 = t.2
      · have : {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r} = ∅ :=
          Set.eq_empty_of_forall_notMem fun r hr => hr.1 ht
        rw [this, Set.ncard_empty]; exact Nat.zero_le _
      · exact (Set.ncard_le_ncard (fun r hr => hr.2) (Set.toFinite _)).trans
          (hJ _ _ ((B.ch4 H xb xc).pne ht))
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fin] at h3 h4 h5
    have h6 : (Fintype.card Z * 2) * (Fintype.card Z * 2) ≤ 4 * 4 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

include H I xa xb xc T B in
/-- **From the curve to a tree on bags**, for a closed chain of 4 hexagons. -/
theorem bags_of_curve [Fintype G] {J : ℕ} (hJ : Common a D J)
    (hm : 400 * J ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D)))
    (hs : (∃ k, neg k) ∧ (∃ k, i k + 3 ≤ orderOf (c * b)) ∨ (∀ k, ¬ neg k) ∧ ∀ k, i k = 0) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J2 := two_le_J H xb xc B hJ
  -- one vertex for the long cycle
  have unit : ∀ {e : Unit → G}, Clu a b c D g i neg (fun _ => ()) e →
      Odd (Nat.card (VT a b c D g i neg fun _ => ())) →
      ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
    intro e K hodd
    refine ⟨BagT a b c D g i neg (fun _ => ()) e, Set.finite_range _, _, _,
      bags_of_clu H xb xc T B (by simp) K hJ hm, ?_, fun S h1 h2 h3 => ?_⟩
    · rw [card_bags K, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hodd
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - 1, by omega⟩
    · exact hamilton_unit H I xa xb xc T B K
        (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3
  rcases hs with ⟨⟨k', hk'⟩, k, hk⟩ | ⟨h1, h2⟩
  · obtain ⟨j, u1, u2⟩ := clu_U H xb xc T B hk' hJ
      (Set.range fun s => ((nb a b (g k * (c * b) ^ (i k + 2)) s : G) : G ⧸ D))
      ((ncard_range_le _).trans (by simp)) (by omega)
    have cU := clu_unit_U H xb xc T B hk' u1 fun s => ⟨(u2 s).1, (u2 s).2.1⟩
    rcases Nat.even_or_odd (Nat.card (VT a b c D g i neg fun _ => ())) with hp | hp
    · have cB := clu_bool H xb xc T B hk hk' u1 u2
      have e1 := card_VT cU
      have e2 := card_VT cB
      rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1
      rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
      have e3 := card_bags cB
      refine ⟨BagT a b c D g i neg _ _, Set.finite_range _, _, _,
        bags_of_clu H xb xc T B (by simp) cB hJ hm, ?_, fun S h1 h2 h3 => ?_⟩
      · rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e3
        obtain ⟨n, hn⟩ := hp
        exact ⟨n - 2, by omega⟩
      · exact hamilton_bool H I xa xb xc T B cB
          (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3
    · exact unit cU hp
  · -- nothing is exploded and all steps are positive: the number of cycles is `v - 3`
    have cP := clu_unit_P H xb xc T B (k := 0) (by rw [h2]; omega)
    refine unit cP ?_
    have hno : ∀ p q, ¬ Bnd a b c D g i p q := by
      rintro p q ⟨k, j, s, h0, hj, -⟩
      rw [h2] at hj; omega
    have hinj : Function.Injective (Quotient.mk (Bs a b c D g i)) := by
      intro p q h
      rcases (bs_iff H xb xc T B).1 (Quotient.exact h) with h | h | ⟨r, h, -⟩
      exacts [h, absurd h (hno _ _), absurd h (hno _ _)]
    have e1 := card_VT cP
    rw [Set.ncard_image_of_injective _ hinj, Nat.card_eq_fintype_card (α := Unit),
      Fintype.card_unit] at e1
    have e2 : {p | OnC a b c D g i neg p} = Set.range fun k => (g k : G ⧸ D) := by
      ext p
      constructor
      · rintro (⟨k, h⟩ | ⟨k, h, -⟩)
        exacts [⟨k, h.symm⟩, absurd h (h1 k)]
      · rintro ⟨k, h⟩; exact Or.inl ⟨k, h.symm⟩
    have e3 : {p | OnC a b c D g i neg p}.ncard = 4 := by
      rw [e2, ← Set.image_univ, Set.ncard_image_of_injective _ fun k l h => B.inj k l h,
        Set.ncard_univ, Nat.card_zmod]
    have e4 := Set.ncard_add_ncard_compl {p | OnC a b c D g i neg p}
    rw [show {p | OnC a b c D g i neg p}ᶜ = {p | ¬ OnC a b c D g i neg p} from rfl, e3] at e4
    obtain ⟨n, hn⟩ := hv
    exact ⟨n - 2, by omega⟩

end

/-- **Closed chains of 4 hexagons, reduced to a tree on bags**: there is no closed chain of at most 3
hexagons, there is one of 4, and `400 J ≤ |bc|`. As `ShortChains.exists_bags`. -/
theorem exists_bags {G : Type u} [Group G] [Fintype G] {a b c : G} (I : Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (braid : a * b * a = b * a * b)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hN : NoChain 3 a b (Subgroup.closure {b, c})) (hC : ¬ NoChain 4 a b (Subgroup.closure {b, c}))
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 400 * J ≤ orderOf (b * c)) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ Subgroup.closure {b, c}))
      (bag : G ⧸ Subgroup.closure {b, c} → W),
      Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c)) ∧ Odd (Nat.card W) ∧
      800 ≤ orderOf (b * c) ∧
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
  have T := lin_of_noChain H hN
  -- the relation
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2, h3, h4, h⟩ : ∃ x₁ x₂ x₃ x₄ : G, (x₁ ∈ D ∧ x₁ ≠ 1 ∧ x₁ ≠ b) ∧
      (x₂ ∈ D ∧ x₂ ≠ 1 ∧ x₂ ≠ b) ∧ (x₃ ∈ D ∧ x₃ ≠ 1 ∧ x₃ ≠ b) ∧ (x₄ ∈ D ∧ x₄ ≠ 1 ∧ x₄ ≠ b) ∧
      a * x₁ * (a * x₂) * (a * x₃) * (a * x₄) = 1 := by
    unfold NoChain at hC
    push Not at hC
    obtain ⟨l, l1, l2, l3, l4⟩ := hC
    have l5 : l.length = 4 := by
      by_contra h
      exact hN l l1 (by omega) l3 l4
    match l, l5 with
    | [x₁, x₂, x₃, x₄], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l3
      exact ⟨x₁, x₂, x₃, x₄, l3.1, l3.2.1, l3.2.2.1, l3.2.2.2, by simpa [mul_assoc] using l4⟩
  obtain ⟨y, adj, hne⟩ := exists_steps H h1 h2 h3 h4 h
  -- `m ≥ 800`
  obtain ⟨g₀, i₀, neg₀, B₀⟩ := exists_bas H xa xb xc T adj hne
  have J2 := two_le_J H xb xc B₀ hJ
  obtain ⟨g, i, neg, B, hs⟩ := exists_sense H xa xb xc T adj hne (by omega)
  obtain ⟨W, hW, X₀, bag, k1, k2, k3⟩ := bags_of_curve H I xa xb xc T B hJ hm hv hs
  exact ⟨W, hW, X₀, bag, k1, k2, by omega, k3⟩

/-- **The case without 3-chains**: `D ∩ aDa = 1`, there is a closed chain of 4 hexagons and none of 3,
two different points have at most `J` common neighbours, and `400 J ≤ |bc|`. -/
theorem hamilton_cycle_of_four_chain {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hN : NoChain 3 a b (Subgroup.closure {b, c})) (hC : ¬ NoChain 4 a b (Subgroup.closure {b, c}))
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 400 * J ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨W, hW, X₀, bag, k1, k2, k3, k4⟩ := exists_bags I hgen braid hbip hv hN hC hJ hm
  obtain ⟨S, s1, s2, s3⟩ := exists_tree_on_bags a b c ha hb hc hab hac hbc hgen h3 hF k3 X₀ bag k1 k2
  obtain ⟨col, h1, h2⟩ := k4 S (fun e he => (s1 e he).1) s2 s3.le
  exact I.hamiltonian h1 h2

end FewCommon
