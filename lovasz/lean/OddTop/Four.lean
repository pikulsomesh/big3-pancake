import OddLow.Four
import Reflection.TheoremB

/-! The bags for a closed chain of 4 hexagons in `G/K`, with a better count of the dirty points: an
end of two bands is a common neighbour of two opposite points of the chain. So
`16000 J + 26000 ≤ m'` is enough in `OddShort.bags_four`. -/

namespace OddTop

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (OddNormal Ker NoShortMod)
open TheoremD hiding Good Good.const Good.connected
open OddShort OddShort.Four
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop} {l₀ : ZMod 4} {σ : Prop}

section
variable (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc T B

lemma off_bd {p q : G ⧸ D} (h : Four.Bd a b c D g i p q) : ¬ OnC a b c D g i neg p := by
  obtain ⟨k, h⟩ := h
  exact ShortChains.BK.off H xb xc T B (k := k) h

/-- Two bands at one point belong to opposite points of the chain. -/
lemma opp {p q r : G ⧸ D} {k k' : ZMod 4} (h : BK3 a b c D g i k p q)
    (h' : BK3 a b c D g i k' p r) (hne : r ≠ q) : k' = k + 2 :=
  (ShortChains.BK.k H xb xc T B (k := k) (k' := k') h h').resolve_left fun h => hne h.2.symm

/-- A dirty point is on the curve or a neighbour of a point `P_k`. -/
lemma dirty_nbr {p : G ⧸ D} (h : Four.Dirty a b c D g i neg p) :
    OnC a b c D g i neg p ∨ ∃ k, Nb a D (g k : G ⧸ D) p := by
  rcases h with h | ⟨q, ⟨k, hq⟩, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, BK3.nbr H xb xc T B hq⟩

/-- **Few dirty points.** -/
theorem card_dirty_le [Finite G] {J : ℕ} (hJ : Common a D J) :
    {p | Four.Dirty a b c D g i neg p}.ncard ≤ 6 * J + 8 := by
  let M : ZMod 4 → Set (G ⧸ D) := fun k =>
    {r | Nb a D (g k : G ⧸ D) r ∧ Nb a D (g (k + 2) : G ⧸ D) r}
  have hM : ∀ k, (M k).ncard ≤ J := fun k => hJ _ _ (pne3 H xb xc B (by revert k; decide))
  have two : ∀ {p q r}, Four.Bd a b c D g i p q → Four.Bd a b c D g i p r → r ≠ q →
      (p ∈ M 0 ∪ M 1) ∧ ∀ k, BK3 a b c D g i k p q → p ∈ M k := by
    rintro p q r ⟨k, h1⟩ ⟨k', h2⟩ hne
    obtain rfl := opp H xb xc T B h1 h2 hne
    have n1 := BK3.nbr H xb xc T B h1
    have n2 := BK3.nbr H xb xc T B h2
    have e : k + 2 + 2 = k := (by decide : ∀ k : ZMod 4, k + 2 + 2 = k) k
    refine ⟨?_, fun l hl => ?_⟩
    · have := (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k + 2 = 0 ∨ k + 2 = 1) k
      rcases this with h | h | h | h
      · exact Or.inl (h ▸ ⟨n1, n2⟩)
      · exact Or.inr (h ▸ ⟨n1, n2⟩)
      · exact Or.inl (h ▸ ⟨n2, by rw [e]; exact n1⟩)
      · exact Or.inr (h ▸ ⟨n2, by rw [e]; exact n1⟩)
    · obtain rfl : k = l := add_right_cancel (opp H xb xc T B hl h2 hne)
      exact ⟨n1, n2⟩
  have h : {p | Four.Dirty a b c D g i neg p} ⊆ ({p | OnC a b c D g i neg p} ∪ (M 0 ∪ M 1)) ∪
      ⋃ k, Four.oth a b c D g i k '' M k := by
    rintro p (h | ⟨q, hq, h | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact absurd h (off_bd H xb xc T B hq.symm)
    · exact Or.inl (Or.inr (two hq h1 h2).1)
    · obtain ⟨k, hk⟩ := hq
      exact Or.inr (Set.mem_iUnion.2 ⟨k, q, (two ⟨k, hk.symm⟩ h1 h2).2 k hk.symm,
        oth_eq H xb xc T B hk.symm⟩)
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ (M 0 ∪ M 1))
    (⋃ k, Four.oth a b c D g i k '' M k)
  have h3 := ncard_iUnion_le' (n := J) (s := fun k => Four.oth a b c D g i k '' M k)
    fun k => (Set.ncard_image_le (Set.toFinite _)).trans (hM k)
  have h4 := Set.ncard_union_le {p | OnC a b c D g i neg p} (M 0 ∪ M 1)
  have h5 := Set.ncard_union_le (M 0) (M 1)
  have h6 := card_onC (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  have h7 := hM 0
  have h8 := hM 1
  rw [ZMod.card] at h3
  omega

end

variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)

include xa xb xc T B I in
/-- **(B1) and (B2) hold for the bags of a 4-chain** (`OddShort.Four.bags3` for smaller `m`). -/
theorem bags3 [Finite G] {J : ℕ} (hJ : Common a D J)
    (hm : 16000 * J + 26000 ≤ orderOf (c * b)) (z₀ : Sp a b c D g i neg l₀ σ)
    (cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ 6 * J + 9) :
    Bags a D (Set.toFinite {p | Dirty a b c D g i neg p}).toFinset (Four.bag3 K H z₀)
      (orderOf (c * b)) := by
  have J1 := one_le_common H hJ
  have cX := card_dirty_le H xb xc T B hJ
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
    unfold Four.bag3
    rw [dite_eq_right hp, ph_other K H hA]
  · simp only [Set.Finite.mem_toFinset]
    by_cases h0 : ∃ p, ¬ Dirty a b c D g i neg p ∧ Four.bag3 K H z₀ p = x
    swap
    · have : {p | p ∉ {p | Dirty a b c D g i neg p} ∧ Four.bag3 K H z₀ p = x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => h0 ⟨p, hp⟩
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
    obtain ⟨p, hp, hpx⟩ := h0
    by_cases hz : ∃ z s, p ∈ cl a b c D g i (nb a b (e z) s : G)
    · obtain ⟨z, s, hz⟩ := hz
      have h1 : {p | p ∉ {p | Dirty a b c D g i neg p} ∧ Four.bag3 K H z₀ p = x} ⊆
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
        ∃ r, r ∉ {p | Dirty a b c D g i neg p} ∧ r ≠ q ∧ Four.bag3 K H z₀ r = Four.bag3 K H z₀ q)} ⊆
        ({p | OnC a b c D g i neg p} ∪
          Set.range fun t : Sp a b c D g i neg l₀ σ × Bool => ((nb a b (e t.1) t.2 : G) : G ⧸ D)) ∪
          ⋃ k, {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q} := by
      rintro q ⟨h1, h2⟩
      by_cases hq : Dirty a b c D g i neg q
      · rcases dirty_nbr H xb xc T B hq with hq | ⟨k, hq⟩
        · exact Or.inl (Or.inl hq)
        · exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, hq⟩)
      obtain ⟨r, hr, hrq, hb⟩ := h2.resolve_left hq
      rcases bag3_eq K H hq hr hb.symm with ⟨z, s, s', h3 | ⟨k, h4⟩, -⟩ | h3
      · exact Or.inl (Or.inr ⟨(z, s), h3.symm⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, BK3.nbr H xb xc T B h4.symm⟩)
      · obtain ⟨k, h4⟩ := (cl_eq h3).resolve_left hrq
        exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, BK3.nbr H xb xc T B h4⟩)
    have h1 := Set.ncard_le_ncard h (Set.toFinite _)
    have h2 := h1.trans (Set.ncard_union_le _ _)
    have h6 := card_onC (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h3 := Set.ncard_union_le {p | OnC a b c D g i neg p}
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
    let pt : (Sp a b c D g i neg l₀ σ × Bool) → Option (ZMod 4) → G ⧸ D := fun t k => match k with
      | none => (nb a b (e t.1) t.2 : G)
      | some k => oth a b c D g i k (nb a b (e t.1) t.2 : G)
    have hpt : ∀ z s q, q ∈ cl a b c D g i (nb a b (e z) s : G) → ∃ k, q = pt (z, s) k := by
      rintro z s q (rfl | ⟨k, h⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some k, (oth_eq H xb xc T B h).symm⟩
    have h : {s : (G ⧸ D) × (G ⧸ D) | s.1 ∉ {p | Dirty a b c D g i neg p} ∧
        s.2 ∉ {p | Dirty a b c D g i neg p} ∧
        s.1 ≠ s.2 ∧ Four.bag3 K H z₀ s.1 = Four.bag3 K H z₀ s.2} ⊆
        (Set.range fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 4) ×
            Option (ZMod 4))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)) ∪
          Set.range fun t : (ZMod 4 × Fin (orderOf (c * b))) × Bool =>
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
    have h3 := ncard_range_le fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 4) ×
            Option (ZMod 4))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)
    have h4 := ncard_range_le fun t : (ZMod 4 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D))
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fin,
      Fintype.card_option] at h3 h4
    omega

end

section
variable {G Q : Type u} [Group G] [Group Q] [Fintype G] [Fintype Q] {a b c : G} {D : Subgroup G}
  {n : ℕ} {π : G →* Q} {χ : G →* ℤˣ} {χq : Q →* ℤˣ}
  (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
  (hker : π.ker = Ker b c n)
  (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
include O H I xa xb xc hπ hker Hq Iq ya yb yc

/-- From a curve of the quotient with hexagons for the special vertices to a tree on bags. -/
theorem bags_of_chx {g : ZMod 4 → Q} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop} {l₀ : ZMod 4} {σ : Prop}
    (T : Lin (On (π a) (π b) (D.map π))) (Bq : Bas (π a) (π b) (π c) (D.map π) χq 4 g i neg)
    {e : Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ → Q}
    (K : Four.Chx (π a) (π b) (π c) (D.map π) g i neg l₀ σ e) (hn : σ → neg l₀)
    {J : ℕ} (hJ : Common (π a) (D.map π) J) (hm : 16000 * J + 26000 ≤ orderOf (π c * π b))
    (cS : Nat.card (Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ) ≤ 6 * J + 9)
    (hodd : Odd (Nat.card (Four.Vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ))) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
      Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (π c * π b) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J1 := one_le_common Hq hJ
  obtain ⟨x, hx⟩ : ∃ x : Q, Four.Dirty (π a) (π b) (π c) (D.map π) g i neg
      (rep (π a) (π b) (π c) (D.map π) g i x) := by
    refine ⟨g 0, ?_⟩
    rw [Four.rep_not]
    · exact Four.dirtyP Hq yb yc T Bq 0
    · rintro ⟨k', j, h0, hj, h2⟩
      have h3 : hx (π a) (π b) (g 0) = hx (π a) (π b) (g k' * (π c * π b) ^ j) := by
        rcases h2 with h2 | h2 <;> rw [h2]
        rw [hx_b Hq]
      have h4 := on_self Hq (g 0)
      have t := Bq.turn k'
      rw [h3] at h4
      obtain rfl := Four.exP Hq yb yc T Bq h0 (by omega) (by omega) h4
      have := hx_num0 Hq yb yc (by omega) h3.symm
      omega
  let z₀ : Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ := ⟨_, x, hx, rfl⟩
  refine ⟨Four.Wt (π a) (π b) (π c) (D.map π) g i neg l₀ σ e, inferInstance, _, Four.bag3 K Hq z₀,
    OddTop.bags3 Hq Iq ya yb yc T Bq K hJ hm z₀ cS, ?_, by omega, fun S h1 h2 h3 => ?_⟩
  · have h1 := Four.card_bags3 K Hq
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n - Nat.card (Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ), by omega⟩
  · exact Four.lift4 O H I xa xb xc hπ hker Hq Iq ya yb yc T Bq K hn z₀
      (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3

/-- The bags for a 4-chain of the quotient (`OddShort.bags_four` for smaller `m`). -/
theorem bags_four (hv : Even (Nat.card (Q ⧸ D.map π)))
    (hN : NoChain 3 (π a) (π b) (D.map π)) (hC : ¬ NoChain 4 (π a) (π b) (D.map π))
    {J : ℕ} (hJ : Common (π a) (D.map π) J) (hm : 16000 * J + 26000 ≤ orderOf (π c * π b)) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
      Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (π c * π b) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J1 := one_le_common Hq hJ
  have T := lin_of_noChain Hq hN
  -- the relation
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2, h3, h4, h⟩ : ∃ x₁ x₂ x₃ x₄ : Q,
      (x₁ ∈ D.map π ∧ x₁ ≠ 1 ∧ x₁ ≠ π b) ∧ (x₂ ∈ D.map π ∧ x₂ ≠ 1 ∧ x₂ ≠ π b) ∧
      (x₃ ∈ D.map π ∧ x₃ ≠ 1 ∧ x₃ ≠ π b) ∧ (x₄ ∈ D.map π ∧ x₄ ≠ 1 ∧ x₄ ≠ π b) ∧
      π a * x₁ * (π a * x₂) * (π a * x₃) * (π a * x₄) = 1 := by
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
  obtain ⟨y, adj, hne⟩ := exists_steps Hq h1 h2 h3 h4 h
  obtain ⟨g, i, neg, Bq, hs⟩ := exists_sense Hq ya yb yc T adj hne (by omega)
  rcases hs with ⟨⟨l₀, hl⟩, k, hk⟩ | ⟨p1, p2⟩
  · have main : ∀ σ : Prop, Odd (Nat.card (Four.Vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ)) →
        ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
          Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
          30000 ≤ orderOf (π c * π b) ∧
          ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
            JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
            ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x :=
      fun σ hodd => by
        have cS := (Four.card_sp (l₀ := l₀) (σ := σ) Hq Iq ya yb yc T Bq ⟨l₀, hl⟩).trans
          (Nat.succ_le_succ (card_dirty_le Hq yb yc T Bq hJ))
        obtain ⟨e, K⟩ := Four.exists_chx (l₀ := l₀) (σ := σ) Hq Iq ya yb yc T Bq hJ hl hk (by omega)
        exact bags_of_chx O H I xa xb xc hπ hker Hq Iq ya yb yc T Bq K (fun _ => hl) hJ hm cS hodd
    have h1 := Four.card_split Hq Iq ya yb yc T Bq hl
    rcases Nat.even_or_odd (Nat.card (Four.Vt (π a) (π b) (π c) (D.map π) g i neg l₀ False)) with
      h | h
    · exact main True (by rw [h1]; exact h.add_one)
    · exact main False h
  · -- nothing is exploded and all steps are positive: the number of cycles is `v - 3`
    obtain ⟨e, K⟩ := Four.exists_chx_pos (l₀ := 0) (σ := False) Hq Iq ya yb yc T Bq id p1 p2
      (by omega)
    have nb0 : ∀ p q, ¬ Four.Bd (π a) (π b) (π c) (D.map π) g i p q := by
      rintro p q ⟨k, j, s, h0, hj, -⟩; rw [p2] at hj; omega
    have hdi : ∀ p, Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p ↔ ∃ k, p = (g k : Q ⧸ D.map π) := by
      intro p
      constructor
      · rintro ((h | ⟨k, h, -⟩) | ⟨q, h, -⟩)
        exacts [h, absurd h (p1 k), absurd h (nb0 _ _)]
      · exact fun h => Or.inl (Or.inl h)
    have hcl : ∀ p : Q ⧸ D.map π, Four.cl (π a) (π b) (π c) (D.map π) g i p = {p} := by
      intro p; ext q
      exact ⟨fun h => h.resolve_right (nb0 _ _), Or.inl⟩
    -- one special vertex
    have cS : Nat.card (Four.Sp (π a) (π b) (π c) (D.map π) g i neg 0 False) = 1 := by
      obtain ⟨z, hz⟩ : ∃ z, ∀ z' : Four.Sp (π a) (π b) (π c) (D.map π) g i neg 0 False, z' = z :=
        Four.sp_pos Hq Iq ya yb yc T Bq id p1 p2
      exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => (hz x).trans (hz y).symm⟩, ⟨z⟩⟩
    have cC : Nat.card (Four.Cl (π a) (π b) (π c) (D.map π) g i neg) + 4 =
        Nat.card (Q ⧸ D.map π) := by
      have e2 : {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p} =
          Set.range fun k => (g k : Q ⧸ D.map π) := by
        ext p; rw [Set.mem_ofPred_eq, hdi]; exact exists_congr fun k => eq_comm
      have e3 : {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p}.ncard = 4 := by
        rw [e2, ← Set.image_univ, Set.ncard_image_of_injective _ fun k l h => Bq.inj k l h,
          Set.ncard_univ, Nat.card_zmod]
      have e4 := Set.ncard_add_ncard_compl {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p}
      have e5 : Nat.card (Four.Cl (π a) (π b) (π c) (D.map π) g i neg) =
          {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p}ᶜ.ncard := by
        rw [← Nat.card_coe_set_eq]
        symm
        refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨{p.1}, p.1, p.2, (hcl _).symm⟩) ⟨?_, ?_⟩)
        · intro p q h
          exact Subtype.ext (Set.singleton_injective (Subtype.ext_iff.1 h))
        · rintro ⟨_, p, hp, rfl⟩
          exact ⟨⟨p, hp⟩, Subtype.ext (hcl p).symm⟩
      omega
    refine bags_of_chx O H I xa xb xc hπ hker Hq Iq ya yb yc T Bq K (fun h => h.elim) hJ hm
      (by omega) ?_
    rw [Nat.card_sum, cS]
    obtain ⟨t, ht⟩ := hv
    exact ⟨t - 2, by omega⟩

end

end OddTop
