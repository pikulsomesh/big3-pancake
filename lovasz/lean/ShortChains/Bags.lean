import ShortChains.Clusters

/-! The bags satisfy (B1) and (B2) (`SHORT_CHAINS.md`, step 3 of Proposition 1, for 4-chains). -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

/-- `q` is a neighbour of the point `p`: the points are on a common `a`-edge. (For `p ≠ q` this is
the same as being on a common hexagon.) The same text as `BagTree.Nb`. -/
def Nb (a : G) (D : Subgroup G) (p q : G ⧸ D) : Prop :=
  ∃ x : G, (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) = q

/-- **Bags**, the hypotheses of Proposition 3; the same text as `BagTree.Bags`. The points outside
`X₀` are partitioned into bags of at most 4 points: `bag p` is the bag of `p`; its values on `X₀`
play no role. `near` is (B1) with `ξ = 1/1000`; `small` and `pairs` are (B2). -/
structure Bags {V : Type v} (a : G) (D : Subgroup G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V)
    (m : ℕ) : Prop where
  surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x
  four : ∀ x, {p | p ∉ X₀ ∧ bag p = x}.ncard ≤ 4
  near : ∀ p, p ∉ X₀ → 1000 * {q | Nb a D p q ∧
    (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)}.ncard ≤ m
  small : 1000 * X₀.card ≤ m
  pairs : {s : (G ⧸ D) × (G ⧸ D) |
    s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2}.ncard ≤ 10 * m

/-- Two different points have at most `J` common neighbours. -/
def Common (a : G) (D : Subgroup G) (J : ℕ) : Prop :=
  ∀ p q : G ⧸ D, p ≠ q → {r | Nb a D p r ∧ Nb a D q r}.ncard ≤ J

lemma ncard_range_le {ι α : Type*} [Fintype ι] (f : ι → α) :
    (Set.range f).ncard ≤ Fintype.card ι := by
  rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_image_le

lemma ncard_iUnion_le' {ι α : Type*} [Fintype ι] [Finite α] {s : ι → Set α} {n : ℕ}
    (h : ∀ x, (s x).ncard ≤ n) : (⋃ x, s x).ncard ≤ Fintype.card ι * n := by
  refine (Set.ncard_iUnion_le_of_fintype s).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ n fun x _ => h x).trans ?_
  rw [smul_eq_mul]; rfl

/-- A band at `P_k`. -/
def BK (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (k : ZMod 4)
    (p q : G ⧸ D) : Prop :=
  ∃ j s, 0 < j ∧ j ≤ i k ∧ p = (nb a b (g k * (c * b) ^ j) s : G) ∧
    q = (nb a b (g k * (c * b) ^ j) (!s) : G)

lemma bnd_iff {p q : G ⧸ D} : Bnd a b c D g i p q ↔ ∃ k, BK a b c D g i k p q := Iff.rfl

section
variable (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H

lemma nb_of_on {p q : G ⧸ D} {h} (hpq : p ≠ q) (hp : On a b D p h) (hq : On a b D q h) :
    Nb a D p q := by
  obtain ⟨x, -, h1, h2⟩ := flagOn H hpq hp hq
  exact ⟨x, h1, h2⟩

include xb xc T B

lemma BK.off {k : ZMod 4} {p q : G ⧸ D} (h : BK a b c D g i k p q) : ¬ OnC a b c D g i neg p :=
  Bnd.off H xb xc T B (bnd_iff.2 ⟨k, h⟩)

lemma BK.nbr {k : ZMod 4} {p q : G ⧸ D} (h : BK a b c D g i k p q) : Nb a D (g k : G ⧸ D) p := by
  have h1 := BK.off H xb xc T B h
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact nb_of_on H (fun h => h1 (Or.inl ⟨k, h.symm⟩)) (onP H xb xc B k j) (On.nb H _ _)

lemma BK.k {k k' : ZMod 4} {p q q' : G ⧸ D} (h : BK a b c D g i k p q)
    (h' : BK a b c D g i k' p q') : k' = k ∧ q = q' ∨ k' = k + 2 := by
  have h1 := BK.off H xb xc T B h
  obtain ⟨j, s, h0, hj, e1, e2⟩ := h
  obtain ⟨j', s', h0', hj', e1', e2'⟩ := h'
  obtain ⟨m1, m2⟩ := band_num H xb xc T B h0 hj
  rcases (B.ch4 H xb xc).bands T (fun l h => h1 (Or.inl ⟨l, h⟩)) (onP H xb xc B k j) m1 m2
    (by rw [e1]; exact On.nb H _ _) (onP H xb xc B k' j') (by rw [e1']; exact On.nb H _ _) with
    ⟨rfl, h3⟩ | h3
  · refine Or.inl ⟨rfl, ?_⟩
    obtain rfl := hx_num H xb xc (by have := B.turn k'; omega) (by have := B.turn k'; omega) h3
    rw [e1] at e1'
    have : s = s' := by
      by_contra hs
      have : s' = !s := by cases s <;> cases s' <;> simp_all
      rw [this] at e1'
      exact nb_ne' H _ _ e1'
    subst this
    rw [e2, e2']
  · exact Or.inr h3

variable [Finite G]

/-- A point has at most two bands. -/
lemma two_bands (p : G ⧸ D) : {q | Bnd a b c D g i p q}.ncard ≤ 2 := by
  by_contra h
  obtain ⟨x, y, z, ⟨k, hx⟩, ⟨k', hy⟩, ⟨k'', hz⟩, h1, h2, h3⟩ :=
    (Set.two_lt_ncard_iff (Set.toFinite _)).1 (not_le.1 h)
  rcases BK.k H xb xc T B hx hy with ⟨-, h⟩ | rfl
  · exact h1 h
  rcases BK.k H xb xc T B hx hz with ⟨-, h⟩ | rfl
  · exact h2 h
  rcases BK.k H xb xc T B hy hz with ⟨-, h⟩ | h
  · exact h3 h
  · exact absurd h.symm (s1 _).2.1

/-- A component has at most three points. -/
lemma three_points (p : G ⧸ D) : {q | (Bs a b c D g i) p q}.ncard ≤ 3 := by
  obtain ⟨r, hr⟩ : ∃ r, {q | (Bs a b c D g i) p q} ⊆ insert r {q | Bnd a b c D g i r q} := by
    by_cases h : ∃ r s, Bnd a b c D g i p r ∧ Bnd a b c D g i r s ∧ p ≠ s
    · obtain ⟨r, s, h1, h2, h3⟩ := h
      refine ⟨r, fun q hq => ?_⟩
      rcases (bs_iff H xb xc T B).1 hq with rfl | h4 | ⟨t, h4, h5⟩
      · exact Or.inr h1.symm
      · rcases no_three H xb xc T B h4.symm h1 h2 with h5 | h5
        · exact Or.inl h5
        · exact absurd h5 h3
      · by_cases h6 : t = r
        · subst h6; exact Or.inr h5
        · rcases no_three H xb xc T B h4.symm h1 h2 with h7 | h7
          · exact absurd h7 h6
          · exact absurd h7 h3
    · push Not at h
      refine ⟨p, fun q hq => ?_⟩
      rcases (bs_iff H xb xc T B).1 hq with rfl | h4 | ⟨t, h4, h5⟩
      · exact Or.inl rfl
      · exact Or.inr h4
      · exact Or.inl (h _ _ h4 h5).symm
  have h1 := Set.ncard_le_ncard hr (Set.toFinite _)
  have h2 := Set.ncard_insert_le r {q | Bnd a b c D g i r q}
  have h3 := two_bands H xb xc T B r
  omega

omit H xb xc T B in
lemma card_onC : {p | OnC a b c D g i neg p}.ncard ≤ 8 := by
  have h : {p | OnC a b c D g i neg p} ⊆ (Set.range fun k => (g k : G ⧸ D)) ∪
      Set.range fun k => ((nxt a b c g i k : G) : G ⧸ D) := by
    rintro p (⟨k, h⟩ | ⟨k, -, h⟩)
    · exact Or.inl ⟨k, h.symm⟩
    · exact Or.inr ⟨k, h.symm⟩
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le (Set.range fun k => (g k : G ⧸ D))
    (Set.range fun k => ((nxt a b c g i k : G) : G ⧸ D))
  have h3 := ncard_range_le fun k => (g k : G ⧸ D)
  have h4 := ncard_range_le fun k => ((nxt a b c g i k : G) : G ⧸ D)
  rw [ZMod.card] at h3 h4
  omega

variable {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (hZ : Fintype.card Z ≤ 2)

omit H xb xc T B [Finite G] in
include hZ in
lemma card_tp : (Set.range (tp a b D e)).ncard ≤ 4 := by
  have := ncard_range_le (tp a b D e)
  rw [Fintype.card_prod, Fintype.card_bool] at this
  omega

include hZ in
lemma card_X0 : (X0 a b c D g i neg e).ncard ≤ 16 := by
  have h : X0 a b c D g i neg e ⊆ {p | OnC a b c D g i neg p} ∪
      ⋃ q, ({p | (Bs a b c D g i) (tp a b D e q) p} \ {tp a b D e q}) := by
    rintro p (h | ⟨q, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2 ⟨q, (Bs a b c D g i).symm h1, h2⟩)
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := h1.trans (Set.ncard_union_le _ _)
  have h3 := card_onC (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  have h4 := ncard_iUnion_le' (n := 2)
    (s := fun q => {p | (Bs a b c D g i) (tp a b D e q) p} \ {tp a b D e q}) fun q => by
      have h5 := three_points H xb xc T B (tp a b D e q)
      have h6 := Set.ncard_sdiff_singleton_add_one
        (show tp a b D e q ∈ {p | (Bs a b c D g i) (tp a b D e q) p} from (Bs a b c D g i).refl _)
        (Set.toFinite _)
      omega
  rw [Fintype.card_prod, Fintype.card_bool] at h4
  omega

variable (K : Clu a b c D g i neg f e)
include K

omit H xb xc T B [Fintype Z] in
/-- Two points of one bag lie in one component, or both are cluster points. -/
lemma bag_eq {p q : G ⧸ D} (hp : p ∉ X0 a b c D g i neg e) (hq : q ∉ X0 a b c D g i neg e)
    (h : bagOf a b c D g i neg f e p = bagOf a b c D g i neg f e q) :
    (p ∈ Set.range (tp a b D e) ∧ q ∈ Set.range (tp a b D e)) ∨ (Bs a b c D g i) p q := by
  have h1 : con a b c D g i e (lab a b c D g i neg f p) = con a b c D g i e (lab a b c D g i neg f q) :=
    Subtype.ext_iff.1 h
  have mem : ∀ {p}, p ∉ X0 a b c D g i neg e → ∀ t, (Quotient.mk (Bs a b c D g i) p) =
      Quotient.mk _ (tp a b D e t) → p = tp a b D e t := by
    intro p hp t ht
    by_contra hne
    exact hp (Or.inr ⟨t, Quotient.exact ht, hne⟩)
  rw [lab_off f fun h => hp (Or.inl h), lab_off f fun h => hq (Or.inl h)] at h1
  by_cases c1 : ∃ z, (Quotient.mk (Bs a b c D g i) p) = Quotient.mk _ (tp a b D e (z, false)) <;>
    by_cases c2 : ∃ z, (Quotient.mk (Bs a b c D g i) q) = Quotient.mk _ (tp a b D e (z, false))
  · obtain ⟨z, c1⟩ := c1
    obtain ⟨z', c2⟩ := c2
    exact Or.inl ⟨⟨_, (mem hp _ c1).symm⟩, ⟨_, (mem hq _ c2).symm⟩⟩
  · obtain ⟨z, c1⟩ := c1
    push Not at c2
    rw [c1, con_false K, con_other c2] at h1
    exact Or.inl ⟨⟨_, (mem hp _ c1).symm⟩, ⟨_, (mem hq _ h1.symm).symm⟩⟩
  · obtain ⟨z, c2⟩ := c2
    push Not at c1
    rw [c2, con_false K, con_other c1] at h1
    exact Or.inl ⟨⟨_, (mem hp _ h1).symm⟩, ⟨_, (mem hq _ c2).symm⟩⟩
  · push Not at c1 c2
    rw [con_other c1, con_other c2] at h1
    exact Or.inr (Quotient.exact h1)

omit xb xc T B K [Finite G] [Fintype Z] in
/-- The points of the curve have two common neighbours. -/
lemma two_le_J [Finite G] (xb : χ b = -1) (xc : χ c = -1) (B : Bas a b c D χ 4 g i neg) {J : ℕ}
    (hJ : Common a D J) : 2 ≤ J := by
  have C4 := B.ch4 H xb xc
  have hn : ∀ k, Nb a D (g k : G ⧸ D) (g (k + 1) : G) ∧ Nb a D (g (k + 1) : G ⧸ D) (g k : G) :=
    fun k => ⟨nb_of_on H (C4.pne (by revert k; decide)) (C4.on k) (C4.on' k),
      nb_of_on H (C4.pne (by revert k; decide)) (C4.on' k) (C4.on k)⟩
  refine le_trans ?_ (hJ (g 0) (g 2) (C4.pne (by decide)))
  rw [← Set.ncard_pair (C4.pne (show (1 : ZMod 4) ≠ 3 by decide))]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro p (rfl | rfl)
  · exact ⟨(hn 0).1, (hn 1).2⟩
  · exact ⟨(hn 3).2, (hn 2).1⟩

include hZ in
/-- **(B1) and (B2) hold**, if `15000 J ≤ m`. -/
theorem bags_of_clu {J : ℕ} (hJ : Common a D J) (hm : 15000 * J ≤ orderOf (c * b)) :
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
        rw [lab_off f (K.off _), con_true K, lab_on f hp]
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
        · rw [lab_off f (K.off _), lab_off f h2]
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

end

end ShortChains
