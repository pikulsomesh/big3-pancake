import ShortChains.Choice

/-! The number of dirty points and of special vertices for a 3-chain (`SHORT_CHAINS.md`, Lemma 5,
with larger constants). -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

/-- The other end of the band at `P_k`. -/
noncomputable def oth (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (k : ZMod 3)
    (p : G ⧸ D) : G ⧸ D := if h : ∃ q, BK3 a b c D g i k p q then h.choose else p

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
include H xb xc B T

lemma oth_eq {k : ZMod 3} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) : oth a b c D g i k p = q := by
  have h1 : ∃ q, BK3 a b c D g i k p q := ⟨q, h⟩
  unfold oth
  rw [dite_eq_left h1]
  exact BK3.uniq H xb xc T B h1.choose_spec h

variable [Finite G]

omit T in
lemma one_le_J {J : ℕ} (hJ : Common a D J) : 1 ≤ J := by
  refine le_trans ?_ (hJ (g 0) (g 1) (pne3 H xb xc B (by decide)))
  rw [← Set.ncard_singleton ((g 2 : G) : G ⧸ D)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro p rfl
  exact ⟨nb_of_on H (pne3 H xb xc B (by decide)) (on3'' H xb xc B 0) (on3 H xb xc B (0 + 2)),
    nb_of_on H (pne3 H xb xc B (by decide)) (on3 H xb xc B 1) (on3' H xb xc B 1)⟩

theorem card_dirty {J : ℕ} (hJ : Common a D J) :
    {p | Dirty a b c D g i neg p}.ncard ≤ 36 * J + 24 := by
  let X : Set (G ⧸ D) := {p | OnC a b c D g i neg p} ∪
    ⋃ t : ZMod 3 × ZMod 3, {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r}
  have hX : X.ncard ≤ 6 + 9 * J := by
    have h1 := Set.ncard_union_le {p | OnC a b c D g i neg p}
      (⋃ t : ZMod 3 × ZMod 3, {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r})
    have h2 := card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h3 := ncard_iUnion_le' (n := J) (s := fun t : ZMod 3 × ZMod 3 =>
        {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r}) fun t => by
      by_cases ht : t.1 = t.2
      · have : {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r} = ∅ :=
          Set.eq_empty_of_forall_notMem fun r hr => hr.1 ht
        rw [this, Set.ncard_empty]; exact Nat.zero_le _
      · exact (Set.ncard_le_ncard (fun r hr => hr.2) (Set.toFinite _)).trans
          (hJ _ _ (pne3 H xb xc B ht))
    rw [Fintype.card_prod, ZMod.card] at h3
    exact h1.trans (by omega)
  have two : ∀ {p q r}, Bd a b c D g i p q → Bd a b c D g i p r → r ≠ q → p ∈ X := by
    rintro p q r ⟨k, h1⟩ ⟨k', h2⟩ hne
    refine Or.inr (Set.mem_iUnion.2 ⟨(k, k'), fun hk => ?_, BK3.nbr H xb xc T B h1,
      BK3.nbr H xb xc T B h2⟩)
    simp only at hk
    subst hk
    exact hne (BK3.uniq H xb xc T B h2 h1)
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

include xa

/-- There are at most 6 cut edges at each point. -/
lemma card_cuts : {v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D)}.ncard ≤
    {p | Dirty a b c D g i neg p}.ncard * 6 := by
  have h1 : ∀ v : {v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D)},
      ∃ t : ZMod 3 ⊕ ZMod 3, match t with
        | Sum.inl k => ∃ j, 0 < j ∧ j ≤ i k ∧ hx a b v.1 = hx a b (g k * (c * b) ^ j)
        | Sum.inr l => v.1 = nxt a b c g i l := by
    rintro ⟨v, hv, -⟩
    rcases cut_hx H hv with ⟨k, j, h⟩ | ⟨l, -, h⟩
    exacts [⟨Sum.inl k, j, h⟩, ⟨Sum.inr l, h⟩]
  choose t ht using h1
  let F : {v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D)} →
      {p | Dirty a b c D g i neg p} × (ZMod 3 ⊕ ZMod 3) := fun v => (⟨_, v.2.2⟩, t v)
  have hF : Function.Injective F := by
    intro v w h
    have h1 : (v.1 : G ⧸ D) = w.1 := Subtype.ext_iff.1 (congrArg Prod.fst h)
    have h2 : t v = t w := congrArg Prod.snd h
    have hv := ht v
    have hw := ht w
    rw [← h2] at hw
    refine Subtype.ext ?_
    rcases hT : t v with k | l <;> rw [hT] at hv hw
    · obtain ⟨j, h0, hj, e⟩ := hv
      obtain ⟨j', h0', hj', e'⟩ := hw
      refine cut_same H xa xb xc T B v.2.1 w.2.1 h1 ?_
      rw [e, e']
      exact T (Cut.not_P H (B.cv3 H xb xc T) v.2.1 k) ⟨v.1, e, rfl⟩ (onP3 H xb xc B k j)
        ⟨w.1, e', h1.symm⟩ (onP3 H xb xc B k j')
    · exact hv.trans hw.symm
  have h2 := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_sum, Nat.card_zmod, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h2
  exact h2

include I

theorem card_sp {J : ℕ} (hJ : Common a D J) (hn : ∃ l, neg l) :
    Nat.card (Sp a b c D g i neg l₀ σ) ≤ 432 * J + 289 := by
  let F : Option ({v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D)} × Bool) →
      Cyl a b c g i neg × Bool := fun t => match t with
    | none => (cyl a b c g i neg (nxt a b c g i l₀), true)
    | some (v, s) => (cyl a b c g i neg (if s then v.1 * b else v.1), false)
  have hF : ∀ z : Sp a b c D g i neg l₀ σ, ∃ t, F t = z.1 := by
    rintro ⟨⟨C₀, β⟩, x, h1, h2⟩
    have hC₀ : C₀ = cyl a b c g i neg x := congrArg Prod.fst h2
    have hβ : β = spl a b c D g i neg l₀ σ x := congrArg Prod.snd h2
    subst hC₀
    cases β with
    | true =>
      unfold spl at hβ
      have := of_decide_eq_true hβ.symm
      exact ⟨none, Prod.ext (SimpleGraph.ConnectedComponent.sound this.2.1.symm) rfl⟩
    | false =>
      obtain ⟨v, hv, hvd, h | h⟩ := dirty_cut H I xa xb xc T B hn h1
      · exact ⟨some (⟨v, hv, hvd⟩, false),
          Prod.ext (SimpleGraph.ConnectedComponent.sound h.symm) rfl⟩
      · exact ⟨some (⟨v, hv, hvd⟩, true),
          Prod.ext (SimpleGraph.ConnectedComponent.sound h.symm) rfl⟩
  choose t ht using hF
  have hinj : Function.Injective t := fun z z' h => Subtype.ext (by rw [← ht, ← ht, h])
  have h1 := Nat.card_le_card_of_injective t hinj
  rw [Finite.card_option, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at h1
  have h2 := card_cuts H xa xb xc T B
  have h3 := card_dirty H xb xc T B hJ
  omega

end

end ShortChains
