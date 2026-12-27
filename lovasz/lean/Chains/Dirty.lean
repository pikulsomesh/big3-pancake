import DenseSharp.TreeSpecial

/-! The points in two bands and the dirty points of a chosen 3-chain. If all 3-chains are pure, only the
points of the curve are dirty. For a mixed 3-chain the numbers are linear in the pair value. -/

namespace Chains

set_option linter.unusedSectionVars false

open Dense DenseSharp HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {e : ZMod 3 → Bool}

variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : Best a b c (fun k => i k + 1) e) [Finite G]
include H hF xa xb xc T B hE hB

/-- A point of a band is not on the curve. -/
lemma band_off {q r : G ⧸ D} (h : Bd a b c D g i q r) : ¬ OnC a b c D g i neg q := by
  obtain ⟨k, h⟩ := h
  rintro (⟨l, hl⟩ | ⟨l, hl, h2⟩)
  · exact BK3.notP H xb xc T B h l hl
  · obtain ⟨j, s, h0, hj, h1, -⟩ := h
    have t := B.turn k
    refine no_U H hF xa xb xc T B hE hB h0 (by omega) (by omega) (Or.inl hj) hl (s := s) ?_
    rw [pt_W H, ← h1, h2]

/-- All chains are pure: no point is in two bands. -/
lemma dbl_pure (he : ∀ k, e k = false) : (Dbl a b c D g i).ncard ≤ 0 := by
  have : Dbl a b c D g i = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro p ⟨q, r, h1, h2, h3⟩
    exact clean_pure H hF xa xb xc T B hE hB he (band_off H hF xa xb xc T B hE hB h1)
      (Or.inr ⟨q, h1, Or.inr ⟨r, Or.inl ⟨h2, h3⟩⟩⟩)
  rw [this, Set.ncard_empty]

/-- All chains are pure: only the points of the curve are dirty. -/
lemma dn_pure (he : ∀ k, e k = false) : dn a b c D g i neg ≤ 6 := by
  refine le_trans (Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _))
    (card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg))
  by_contra h
  exact clean_pure H hF xa xb xc T B hE hB he h hp

/-- The points in two bands are ends of bands of `P_0`, `P_1`, at most one of each band. -/
lemma dbl_mixed : (Dbl a b c D g i).ncard ≤ i 0 + i 1 := by
  obtain ⟨s₀, h0⟩ := solo_end H hF xa xb xc T B hE hB (k := 0) (by decide)
  obtain ⟨s₁, h1⟩ := solo_end H hF xa xb xc T B hE hB (k := 1) (by decide)
  let F : Fin (i 0) ⊕ Fin (i 1) → G ⧸ D := Sum.elim
    (fun j => ((nb a b (g 0 * (c * b) ^ (j.1 + 1)) (!s₀) : G) : G ⧸ D))
    (fun j => ((nb a b (g 1 * (c * b) ^ (j.1 + 1)) (!s₁) : G) : G ⧸ D))
  have key : ∀ {k k' p q r} {s₂ : Bool}, k ≠ k' →
      (∀ j, 0 < j → j ≤ i k → Solo a b c D g i neg (g k * (c * b) ^ j * W a b s₂)) →
      BK3 a b c D g i k p q → BK3 a b c D g i k' p r →
      ∃ j : Fin (i k), p = ((nb a b (g k * (c * b) ^ (j.1 + 1)) (!s₂) : G) : G ⧸ D) := by
    rintro k k' p q r s₂ hk hs ⟨j, s, j0, hj, e1, -⟩ ⟨j', s', j0', hj', e1', -⟩
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    simp only [Nat.sub_add_cancel j0]
    by_cases hss : s = s₂
    · exfalso
      subst hss
      have h2 := hs j j0 hj _ (cut_W.2 (Or.inl ⟨k', j', s', j0', hj', rfl⟩))
        (by rw [pt_W H, pt_W H, ← e1, ← e1'])
      have h3 := congrArg (hx a b) h2
      rw [hx_W H, hx_W H] at h3
      exact hk (ex_inj H xb xc T B j0' hj' hj h3).1.symm
    · rw [e1, bool_not (fun h => hss h.symm)]
  have h : Dbl a b c D g i ⊆ Set.range F := by
    have half : ∀ {k k' p q r}, k ≠ k' → k ≠ 2 → BK3 a b c D g i k p q → BK3 a b c D g i k' p r →
        p ∈ Set.range F := by
      intro k k' p q r hk hk2 h2 h3
      rcases z3b k with rfl | rfl | rfl
      · obtain ⟨j, hj⟩ := key hk h0 h2 h3
        exact ⟨Sum.inl j, hj.symm⟩
      · obtain ⟨j, hj⟩ := key hk h1 h2 h3
        exact ⟨Sum.inr j, hj.symm⟩
      · exact absurd rfl hk2
    rintro p ⟨q, r, ⟨k, h2⟩, ⟨k', h3⟩, hne⟩
    have hk : k ≠ k' := by
      rintro rfl
      exact hne (BK3.uniq H xb xc T B h3 h2)
    by_cases hk2 : k = 2
    · exact half hk.symm (fun h => hk (hk2.trans h.symm)) h3 h2
    · exact half hk hk2 h2 h3
  have h3 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (ncard_range_le F)
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h3

/-- The number of dirty points of a mixed chain. -/
lemma dn_mixed : dn a b c D g i neg ≤ 6 + 3 * (i 0 + i 1) := by
  let F : (Fin (i 0) ⊕ Fin (i 1)) × Bool → G ⧸ D := fun t => Sum.elim
    (fun j => ((nb a b (g 0 * (c * b) ^ (j.1 + 1)) t.2 : G) : G ⧸ D))
    (fun j => ((nb a b (g 1 * (c * b) ^ (j.1 + 1)) t.2 : G) : G ⧸ D)) t.1
  have key : ∀ {k p q}, k ≠ 2 → BK3 a b c D g i k p q → p ∈ Set.range F := by
    rintro k p q hk ⟨j, s, h0, hj, e1, -⟩
    rcases z3b k with rfl | rfl | rfl
    · exact ⟨(Sum.inl ⟨j - 1, by omega⟩, s), by
        simp only [F, Sum.elim_inl, Nat.sub_add_cancel h0]; exact e1.symm⟩
    · exact ⟨(Sum.inr ⟨j - 1, by omega⟩, s), by
        simp only [F, Sum.elim_inr, Nat.sub_add_cancel h0]; exact e1.symm⟩
    · exact absurd rfl hk
  have two : ∀ {p q r}, Bd a b c D g i p q → Bd a b c D g i p r → r ≠ q → p ∈ Set.range F := by
    rintro p q r ⟨k, h1⟩ ⟨k', h2⟩ hne
    by_cases hk : k = 2
    · refine key (fun hk' => ?_) h2
      subst hk; subst hk'
      exact hne (BK3.uniq H xb xc T B h2 h1)
    · exact key hk h1
  have h : {p | Dirty a b c D g i neg p} ⊆ ({p | OnC a b c D g i neg p} ∪ Set.range F) ∪
      oth a b c D g i 2 '' Dbl a b c D g i := by
    rintro p (h | ⟨q, hq, h | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact absurd h (band_off H hF xa xb xc T B hE hB hq.symm)
    · exact Or.inl (Or.inr (two hq h1 h2))
    · obtain ⟨k, hq'⟩ := hq
      by_cases hk : k = 2
      · subst hk
        exact Or.inr ⟨q, ⟨p, r, ⟨2, hq'.symm⟩, h1, h2⟩, oth_eq H xb xc T B hq'.symm⟩
      · exact Or.inl (Or.inr (key hk hq'))
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ Set.range F)
    (oth a b c D g i 2 '' Dbl a b c D g i)
  have h3 := Set.ncard_union_le {p | OnC a b c D g i neg p} (Set.range F)
  have h4 := card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  have h5 := ncard_range_le F
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_bool] at h5
  have h6 := Set.ncard_image_le (f := oth a b c D g i 2) (Set.toFinite (Dbl a b c D g i))
  have h7 := dbl_mixed H hF xa xb xc T B hE hB
  unfold dn
  omega

end Chains
