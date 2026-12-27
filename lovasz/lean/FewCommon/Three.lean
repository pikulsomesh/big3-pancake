import SmallTurns.Main
import FewCommon.Tree

/-! Closed chains of 3 hexagons (`SMALL_M.md`, 9.1): bags as in `FewCommon.Tree` if `400 J ≤ |bc|`.
The curve and the bags are those of `SmallTurns`; the dirty points are counted more sharply. -/

namespace FewCommon

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding Bags Nb card_dirty two_le_J bags3 bags_of_curve3 exists_bags_three Wt cv wz
  ph bag3 ph_false ph_other card_bags3 bag3_eq joins3 hamilton3 vt_surj bag3_ph
open SmallTurns hiding bags3 bags_of_curve3 exists_bags_three
open BagTree (Nb)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)

section
variable [Finite G]
include H xb xc B T

/-- Two points of the chain have two common neighbours: the third point of the chain, and the third
point of their hexagon. -/
lemma two_le_J {J : ℕ} (hJ : Common a D J) : 2 ≤ J := by
  have n01 := pne3 H xb xc B (show (0 : ZMod 3) ≠ 1 by decide)
  -- the third point of the hexagon
  obtain ⟨q, hq, q0, q1⟩ : ∃ q, On a b D q (hk a b c g i 0) ∧ q ≠ (g 0 : G ⧸ D) ∧
      q ≠ (g 1 : G ⧸ D) := by
    have e := hk_eq H (i := i) (g := g) 0
    set x := g 0 * (c * b) ^ (i 0 + 1) with hx
    have hp : ((x : G) : G ⧸ D) = g 0 := p_pow H _ _
    rw [e]
    by_cases h : ((nb a b x false : G) : G ⧸ D) = g 1
    · refine ⟨_, On.nb H x true, hp ▸ nb_ne H x true, fun h' => nb_ne' H x false (h.trans h'.symm)⟩
    · exact ⟨_, On.nb H x false, hp ▸ nb_ne H x false, h⟩
  have q2 : q ≠ (g 2 : G ⧸ D) := by
    rintro rfl
    exact absurd (onhk H xb xc T B hq) (by decide)
  refine le_trans ?_ (hJ (g 0) (g 1) n01)
  rw [← Set.ncard_pair q2]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro p (rfl | rfl)
  · exact ⟨nb_of_on H q0.symm (on3 H xb xc B 0) hq, nb_of_on H q1.symm (on3' H xb xc B 0) hq⟩
  · exact ⟨nb_of_on H (pne3 H xb xc B (by decide)) (on3'' H xb xc B 0) (on3 H xb xc B (0 + 2)),
      nb_of_on H (pne3 H xb xc B (by decide)) (on3 H xb xc B 1) (on3' H xb xc B 1)⟩

/-- The number of dirty points. -/
theorem card_dirty {J : ℕ} (hJ : Common a D J) :
    {p | Dirty a b c D g i neg p}.ncard ≤ 12 * J + 24 := by
  let X : Set (G ⧸ D) := {p | OnC a b c D g i neg p} ∪
    ⋃ t : ZMod 3, {r | Nb a D (g t : G ⧸ D) r ∧ Nb a D (g (t + 1) : G ⧸ D) r}
  have hX : X.ncard ≤ 6 + 3 * J := by
    have h1 := Set.ncard_union_le {p | OnC a b c D g i neg p}
      (⋃ t : ZMod 3, {r | Nb a D (g t : G ⧸ D) r ∧ Nb a D (g (t + 1) : G ⧸ D) r})
    have h2 := card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h3 := ncard_iUnion_le' (n := J) (s := fun t : ZMod 3 =>
        {r | Nb a D (g t : G ⧸ D) r ∧ Nb a D (g (t + 1) : G ⧸ D) r}) fun t =>
      hJ _ _ (pne3 H xb xc B (t1 t).1.symm)
    rw [ZMod.card] at h3
    exact h1.trans (by omega)
  have two : ∀ {p q r}, Bd a b c D g i p q → Bd a b c D g i p r → r ≠ q → p ∈ X := by
    rintro p q r ⟨k, h1⟩ ⟨k', h2⟩ hne
    have n1 := BK3.nbr H xb xc T B h1
    have n2 := BK3.nbr H xb xc T B h2
    rcases t3 k k' with rfl | rfl | rfl
    · exact absurd (BK3.uniq H xb xc T B h2 h1) hne
    · exact Or.inr (Set.mem_iUnion.2 ⟨k, n1, n2⟩)
    · refine Or.inr (Set.mem_iUnion.2 ⟨k + 2, n2, ?_⟩)
      rwa [(t1 k).2.2.2.2]
  have h : {p | Dirty a b c D g i neg p} ⊆ X ∪ ⋃ k, oth a b c D g i k '' X := by
    have other : ∀ {p q}, Bd a b c D g i p q → q ∈ X → p ∈ ⋃ k, oth a b c D g i k '' X := by
      rintro p q ⟨k, h1⟩ h2
      exact Set.mem_iUnion.2 ⟨k, q, h2, oth_eq H xb xc T B h1.symm⟩
    rintro p (h | ⟨q, hq, h | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (other hq (Or.inl h))
    · exact Or.inl (two hq h1 h2)
    · exact Or.inr (other hq (two hq.symm h1 h2))
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le X (⋃ k, oth a b c D g i k '' X)
  have h3 := ncard_iUnion_le' (s := fun k => oth a b c D g i k '' X)
    fun k => (Set.ncard_image_le (Set.toFinite _) : (oth a b c D g i k '' X).ncard ≤ X.ncard)
  rw [ZMod.card] at h3
  omega

end

variable {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)

include H xb xc T B in
/-- **The bags of a 3-chain**, if `400 J ≤ m`. -/
theorem bags3 [Finite G] {J : ℕ} (hJ : Common a D J)
    (hm : 400 * J ≤ orderOf (c * b)) (z₀ : Sp a b c D g i neg l₀ σ)
    (cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ 12 * J + 25) :
    Bags a D (Set.toFinite {p | Dirty a b c D g i neg p}).toFinset (bag3 K H z₀)
      (orderOf (c * b)) := by
  have J1 := two_le_J H xb xc T B hJ
  have cX := card_dirty H xb xc T B hJ
  have hSf : Finite (Sp a b c D g i neg l₀ σ) := inferInstance
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
  rw [Nat.card_eq_fintype_card] at cS
  -- a clean point has at most one partner
  have two : ∀ {p}, ¬ Dirty a b c D g i neg p → (cl a b c D g i p).ncard ≤ 2 := by
    intro p hp
    have hs : ∃ q₀, cl a b c D g i p ⊆ {p, q₀} := by
      by_cases h1 : ∃ q₀, Bd a b c D g i p q₀
      · obtain ⟨q₀, h1⟩ := h1
        exact ⟨q₀, fun q hq => hq.imp id fun h => (((clean_iff.1 hp).2 q₀ h1).2.1 q h)⟩
      · push Not at h1
        exact ⟨p, fun q hq => Or.inl (hq.resolve_right (h1 q))⟩
    obtain ⟨q₀, hs⟩ := hs
    have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
    have h2 := Set.ncard_insert_le p {q₀}
    rw [Set.ncard_singleton] at h2
    omega
  have cln : ∀ z s {q}, q ∈ cl a b c D g i (nb a b (e z) s : G) →
      cl a b c D g i q = cl a b c D g i (nb a b (e z) s : G) := by
    rintro z s q (rfl | h)
    · rfl
    · exact (cl_band h ((K.ho z).cln s)).symm
  refine ⟨?_, fun x => ?_, fun p hp => ?_, ?_, ?_⟩
  · rintro ⟨⟨_, p, hp, rfl⟩, hA⟩
    simp only [Set.Finite.mem_toFinset]
    refine ⟨p, hp, ?_⟩
    unfold bag3
    rw [dite_eq_right hp, ph_other K H hA]
  · simp only [Set.Finite.mem_toFinset]
    by_cases h0 : ∃ p, ¬ Dirty a b c D g i neg p ∧ bag3 K H z₀ p = x
    swap
    · have : {p | p ∉ {p | Dirty a b c D g i neg p} ∧ bag3 K H z₀ p = x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => h0 ⟨p, hp⟩
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
    obtain ⟨p, hp, hpx⟩ := h0
    by_cases hz : ∃ z s, p ∈ cl a b c D g i (nb a b (e z) s : G)
    · obtain ⟨z, s, hz⟩ := hz
      have h1 : {p | p ∉ {p | Dirty a b c D g i neg p} ∧ bag3 K H z₀ p = x} ⊆
          cl a b c D g i (nb a b (e z) false : G) ∪ cl a b c D g i (nb a b (e z) true : G) := by
        intro q hq
        have : ∃ s, q ∈ cl a b c D g i (nb a b (e z) s : G) := by
          rcases bag3_eq K H hp hq.1 (hpx.trans hq.2.symm) with ⟨z', s₁, s₂, h1, h2⟩ | h
          · obtain rfl := (K.inj ((cln z s hz).symm.trans (cln z' s₁ h1))).1
            exact ⟨s₂, h2⟩
          · exact ⟨s, by rw [← cln z s hz, h]; exact Or.inl rfl⟩
        obtain ⟨s', h⟩ := this
        cases s'
        exacts [Or.inl h, Or.inr h]
      have h2 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h3 := two ((K.ho z).cln false)
      have h4 := two ((K.ho z).cln true)
      exact h2.trans (by omega)
    · refine (Set.ncard_le_ncard (t := cl a b c D g i p) (fun q hq => ?_) (Set.toFinite _)).trans
        ((two hp).trans (by omega))
      rcases bag3_eq K H hp hq.1 (hpx.trans hq.2.symm) with ⟨z', s₁, s₂, h1, h2⟩ | h
      · exact absurd ⟨z', s₁, h1⟩ hz
      · exact cl_eq h
  · simp only [Set.Finite.mem_toFinset] at hp ⊢
    have h : {q | Nb a D p q ∧ (q ∈ {p | Dirty a b c D g i neg p} ∨
        ∃ r, r ∉ {p | Dirty a b c D g i neg p} ∧ r ≠ q ∧ bag3 K H z₀ r = bag3 K H z₀ q)} ⊆
        ({p | Dirty a b c D g i neg p} ∪
          Set.range fun t : Sp a b c D g i neg l₀ σ × Bool => ((nb a b (e t.1) t.2 : G) : G ⧸ D)) ∪
          ⋃ k, {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q} := by
      rintro q ⟨h1, h2⟩
      by_cases hq : Dirty a b c D g i neg q
      · exact Or.inl (Or.inl hq)
      obtain ⟨r, hr, hrq, hb⟩ := h2.resolve_left hq
      rcases bag3_eq K H hq hr hb.symm with ⟨z, s, s', h3 | ⟨k, h4⟩, -⟩ | h3
      · exact Or.inl (Or.inr ⟨(z, s), h3.symm⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, BK3.nbr H xb xc T B h4.symm⟩)
      · obtain ⟨k, h4⟩ := (cl_eq h3).resolve_left hrq
        exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, BK3.nbr H xb xc T B h4⟩)
    have h1 := Set.ncard_le_ncard h (Set.toFinite _)
    have h2 := h1.trans (Set.ncard_union_le _ _)
    have h3 := Set.ncard_union_le {p | Dirty a b c D g i neg p}
      (Set.range fun t : Sp a b c D g i neg l₀ σ × Bool => ((nb a b (e t.1) t.2 : G) : G ⧸ D))
    have h5 := ncard_range_le
      fun t : Sp a b c D g i neg l₀ σ × Bool => ((nb a b (e t.1) t.2 : G) : G ⧸ D)
    have h4 := ncard_iUnion_le' (n := J)
      (s := fun k => {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q})
      fun k => hJ _ _ fun h => hp (Or.inl (Or.inl ⟨k, h⟩))
    rw [ZMod.card] at h4
    rw [Fintype.card_prod, Fintype.card_bool] at h5
    omega
  · rw [← Set.ncard_eq_toFinset_card {p | Dirty a b c D g i neg p}]; omega
  · simp only [Set.Finite.mem_toFinset]
    -- the points of the clusters
    let pt : (Sp a b c D g i neg l₀ σ × Bool) → Option (ZMod 3) → G ⧸ D := fun t k => match k with
      | none => (nb a b (e t.1) t.2 : G)
      | some k => oth a b c D g i k (nb a b (e t.1) t.2 : G)
    have hpt : ∀ z s q, q ∈ cl a b c D g i (nb a b (e z) s : G) → ∃ k, q = pt (z, s) k := by
      rintro z s q (rfl | ⟨k, h⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some k, (oth_eq H xb xc T B h).symm⟩
    have h : {s : (G ⧸ D) × (G ⧸ D) | s.1 ∉ {p | Dirty a b c D g i neg p} ∧
        s.2 ∉ {p | Dirty a b c D g i neg p} ∧
        s.1 ≠ s.2 ∧ bag3 K H z₀ s.1 = bag3 K H z₀ s.2} ⊆
        (Set.range fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 3) ×
            Option (ZMod 3))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)) ∪
          Set.range fun t : (ZMod 3 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D)) := by
      rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
      rcases bag3_eq K H h1 h2 h4 with ⟨z, s, s', h5, h6⟩ | h5
      · obtain ⟨k, h5⟩ := hpt z s p h5
        obtain ⟨k', h6⟩ := hpt z s' q h6
        exact Or.inl ⟨(z, ((s, s'), (k, k'))), Prod.ext h5.symm h6.symm⟩
      · obtain ⟨k, j, s, h0, hj, h5, h6⟩ := (cl_eq h5).resolve_left (Ne.symm h3)
        exact Or.inr ⟨((k, ⟨j, by have := B.turn k; omega⟩), s), Prod.ext h5.symm h6.symm⟩
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h3 := ncard_range_le fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 3) ×
            Option (ZMod 3))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)
    have h4 := ncard_range_le fun t : (ZMod 3 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D))
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fin,
      Fintype.card_option] at h3 h4
    omega

include H I xa xb xc T B in
/-- **From the chosen 3-chain to a tree on bags**, with no condition on the turns. -/
theorem bags_of_curve3 [Fintype G] {sg : ZMod 3 → Bool}
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hE : ∀ k, neg k ↔ sg k = false)
    (hB : Best a b c (fun k => i k + 1) sg)
    (hx : (∀ k, sg k = false) → ∀ k, i k + 3 ≤ orderOf (c * b)) {J : ℕ} (hJ : Common a D J)
    (hm : 400 * J ≤ orderOf (c * b)) (hn : ∃ l, neg l) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J1 := two_le_J H xb xc T B hJ
  obtain ⟨l₀, hl⟩ := hn
  have main : ∀ σ : Prop, Odd (Nat.card (Vt a b c D g i neg l₀ σ)) →
      ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
    intro σ hodd
    have cS := (card_sp' (l₀ := l₀) (σ := σ) H hF xa xb xc T B hE hB I ⟨l₀, hl⟩).trans
      (Nat.succ_le_succ (card_dirty H xb xc T B hJ))
    obtain ⟨e, K⟩ := exists_chx (l₀ := l₀) (σ := σ) H hF xa xb xc T B hE hB I hJ hl hx (by omega)
    have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
      rw [rep_not (not_inner H xb xc T B fun k => third3 H xb xc T B hl)]
      exact dirtyU H xb xc T B hl
    let z₀ : Sp a b c D g i neg l₀ σ := ⟨_, _, dU, rfl⟩
    refine ⟨Wt a b c D g i neg l₀ σ e, inferInstance, _, bag3 K H z₀,
      bags3 H xb xc T B K hJ hm z₀ cS, ?_, fun S h1 h2 h3 => ?_⟩
    · have h1 := card_bags3 K H
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - Nat.card (Sp a b c D g i neg l₀ σ), by omega⟩
    · exact hamilton3 H I xa xb xc T B K hl z₀
        (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3
  have h1 := SmallTurns.card_split H I xa xb xc T B hl
  rcases Nat.even_or_odd (Nat.card (Vt a b c D g i neg l₀ False)) with h | h
  · exact main True (by rw [h1]; exact h.add_one)
  · exact main False h

end

/-- **Closed chains of 3 hexagons, reduced to a tree on bags**: the order of `ac` is 3, or there are
bags. As `SmallTurns.exists_bags_three`. -/
theorem exists_bags_three {G : Type u} [Group G] [Fintype G] {a b c : G} (I : Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (braid : a * b * a = b * a * b)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hC : ¬ NoChain 3 a b (Subgroup.closure {b, c}))
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 400 * J ≤ orderOf (b * c)) :
    (a * c) ^ 3 = 1 ∨
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ Subgroup.closure {b, c}))
      (bag : G ⧸ Subgroup.closure {b, c} → W),
      Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c)) ∧ Odd (Nat.card W) ∧
      800 ≤ orderOf (b * c) ∧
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
  have J1 := two_le_J H xb xc (two_of_noChain H hN) B hJ
  obtain ⟨W, hW, X₀, bag, k1, k2, k3⟩ :=
    bags_of_curve3 H I xa xb xc T B hF (fun _ => Iff.rfl) hB' hx hJ hm hn
  exact ⟨W, hW, X₀, bag, k1, k2, by omega, k3⟩

end FewCommon
