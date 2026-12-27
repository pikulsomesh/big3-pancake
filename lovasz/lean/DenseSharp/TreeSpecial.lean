import Dense.TreeChoice

/-! The number of dirty points and of special vertices of a 3-chain, counted by the points in two
bands. -/

namespace DenseSharp

set_option linter.unusedSectionVars false

open Dense HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}
  {e : ZMod 3 → Bool}

/-- the points in two bands -/
def Dbl (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) : Set (G ⧸ D) :=
  {p | ∃ q r, Bd a b c D g i p q ∧ Bd a b c D g i p r ∧ r ≠ q}

lemma z3_pair : ∀ k k' : ZMod 3, k ≠ k' → ∃ t, (k = t ∧ k' = t + 1) ∨ (k = t + 1 ∧ k' = t) := by
  decide

section
variable (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) [Finite G]
include H xb xc T B

/-- A point in two bands is a common neighbour of two points `P_k`. -/
lemma dbl_col {k k' : ZMod 3} {p q r : G ⧸ D} (h1 : BK3 a b c D g i k p q)
    (h2 : BK3 a b c D g i k' p r) (hne : r ≠ q) :
    ∃ t, (Nb a D (g t : G ⧸ D) p ∧ Nb a D (g (t + 1) : G ⧸ D) p) ∧ (k = t ∨ k = t + 1) := by
  have hk : k ≠ k' := by
    rintro rfl
    exact hne (BK3.uniq H xb xc T B h2 h1)
  have n1 := BK3.nbr H xb xc T B h1
  have n2 := BK3.nbr H xb xc T B h2
  obtain ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := z3_pair k k' hk
  · exact ⟨k, ⟨n1, n2⟩, Or.inl rfl⟩
  · exact ⟨k', ⟨n2, n1⟩, Or.inr rfl⟩

lemma col_card {L : ℕ} (hL : ColCommon a D L) (t : ZMod 3) :
    {p | Nb a D (g t : G ⧸ D) p ∧ Nb a D (g (t + 1) : G ⧸ D) p}.ncard ≤ L := by
  have ht : t ≠ t + 1 := by revert t; decide
  obtain ⟨n, h1, h2⟩ := join3 H xb xc B ht
  exact hL _ _ (nb_of_on H (pne3 H xb xc B ht) h1 h2)

/-- The points in two bands, from common neighbours. -/
lemma dbl_le_col {L : ℕ} (hL : ColCommon a D L) : (Dbl a b c D g i).ncard ≤ 3 * L := by
  have h : Dbl a b c D g i ⊆
      ⋃ t : ZMod 3, {p | Nb a D (g t : G ⧸ D) p ∧ Nb a D (g (t + 1) : G ⧸ D) p} := by
    rintro p ⟨q, r, ⟨k, h1⟩, ⟨k', h2⟩, hne⟩
    obtain ⟨t, h3, -⟩ := dbl_col H xb xc T B h1 h2 hne
    exact Set.mem_iUnion.2 ⟨t, h3⟩
  have h2 := (Set.ncard_le_ncard h (Set.toFinite _)).trans
    (ncard_iUnion_le' (col_card H xb xc T B hL))
  rwa [ZMod.card] at h2

/-- The number of dirty points, from common neighbours. -/
theorem dn_le_nine {L : ℕ} (hL : ColCommon a D L) : dn a b c D g i neg ≤ 9 * L + 24 := by
  let E : ZMod 3 → Set (G ⧸ D) := fun t =>
    {p | Nb a D (g t : G ⧸ D) p ∧ Nb a D (g (t + 1) : G ⧸ D) p}
  let O : Set (G ⧸ D) := {p | OnC a b c D g i neg p}
  have hO : O.ncard ≤ 6 := card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  have h : {p | Dirty a b c D g i neg p} ⊆ (O ∪ ⋃ k, oth a b c D g i k '' O) ∪
      ⋃ t, ((E t ∪ oth a b c D g i t '' E t) ∪ oth a b c D g i (t + 1) '' E t) := by
    rintro p (h | ⟨q, ⟨k, hq⟩, h | ⟨r, ⟨⟨k', h1⟩, h2⟩ | ⟨⟨k', h1⟩, h2⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨k, q, h, oth_eq H xb xc T B hq.symm⟩))
    · obtain ⟨t, h3, -⟩ := dbl_col H xb xc T B hq h1 h2
      exact Or.inr (Set.mem_iUnion.2 ⟨t, Or.inl (Or.inl h3)⟩)
    · obtain ⟨t, h3, h4⟩ := dbl_col H xb xc T B hq.symm h1 h2
      refine Or.inr (Set.mem_iUnion.2 ⟨t, ?_⟩)
      have h5 := oth_eq H xb xc T B hq.symm
      rcases h4 with rfl | rfl
      · exact Or.inl (Or.inr ⟨q, h3, h5⟩)
      · exact Or.inr ⟨q, h3, h5⟩
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le (O ∪ ⋃ k, oth a b c D g i k '' O)
    (⋃ t, ((E t ∪ oth a b c D g i t '' E t) ∪ oth a b c D g i (t + 1) '' E t))
  have h3 := Set.ncard_union_le O (⋃ k, oth a b c D g i k '' O)
  have h4 := ncard_iUnion_le' (s := fun k => oth a b c D g i k '' O) (n := 6)
    fun k => (Set.ncard_image_le (Set.toFinite _)).trans hO
  have h5 := ncard_iUnion_le' (n := 3 * L)
    (s := fun t => (E t ∪ oth a b c D g i t '' E t) ∪ oth a b c D g i (t + 1) '' E t) fun t => by
      have k1 : (E t).ncard ≤ L := col_card H xb xc T B hL t
      have k2 := Set.ncard_union_le (E t ∪ oth a b c D g i t '' E t) (oth a b c D g i (t + 1) '' E t)
      have k3 := Set.ncard_union_le (E t) (oth a b c D g i t '' E t)
      have k4 : (oth a b c D g i t '' E t).ncard ≤ (E t).ncard :=
        Set.ncard_image_le (Set.toFinite _)
      have k5 : (oth a b c D g i (t + 1) '' E t).ncard ≤ (E t).ncard :=
        Set.ncard_image_le (Set.toFinite _)
      omega
  rw [ZMod.card] at h4 h5
  unfold dn
  omega

/-- The points in two bands, from small turns at `P_0` and `P_1`. -/
lemma dbl_le_turn {x : ℕ} (h0 : i 0 < x) (h1 : i 1 < x) : (Dbl a b c D g i).ncard ≤ 4 * x := by
  let F : (Bool × Fin x) × Bool → G ⧸ D := fun t =>
    ((nb a b (g (if t.1.1 then 0 else 1) * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D)
  have key : ∀ {k p q}, k ≠ 2 → BK3 a b c D g i k p q → p ∈ Set.range F := by
    rintro k p q hk ⟨j, s, -, hj, e1, -⟩
    rcases z3b k with rfl | rfl | rfl
    · exact ⟨((true, ⟨j, by omega⟩), s), e1.symm⟩
    · exact ⟨((false, ⟨j, by omega⟩), s), e1.symm⟩
    · exact absurd rfl hk
  have h : Dbl a b c D g i ⊆ Set.range F := by
    rintro p ⟨q, r, ⟨k, h1⟩, ⟨k', h2⟩, hne⟩
    by_cases hk : k = 2
    · refine key (fun hk' => ?_) h2
      subst hk; subst hk'
      exact hne (BK3.uniq H xb xc T B h2 h1)
    · exact key hk h1
  have h3 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (ncard_range_le F)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h3
  omega

end

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : Best a b c (fun k => i k + 1) e) (I : Invs a b c) [Finite G]

include H xb xc T B hF xa hE hB I

/-- The two ends of a band are on one cycle. -/
lemma reach_ends {x y : G} (h : Bd a b c D g i (x : G ⧸ D) (y : G ⧸ D)) :
    Re a b c g i neg x y := by
  have n1 : ∀ k, (x : G ⧸ D) ≠ g k := by obtain ⟨k, h⟩ := h; exact BK3.notP H xb xc T B h
  have n2 : ∀ k, (y : G ⧸ D) ≠ g k := by obtain ⟨k, h⟩ := h; exact BK3.notP H xb xc T B h.symm
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
  obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (B.cv3 H xb xc T) h0 hj
  have e1 := full3 H hF xa xb xc T B hE I hB n1 h1.symm
  have e2 := full3 H hF xa xb xc T B hE I hB n2 h2.symm
  cases s
  · exact (e1.trans b1).trans e2.symm
  · exact (e1.trans b1.symm).trans e2.symm

/-- **Few special vertices.** Each special vertex, except the split one, contains a point in two bands
or one of the three third points of the curve. -/
theorem card_sp_dbl (hn : ∃ l, neg l) :
    Nat.card (Sp a b c D g i neg l₀ σ) ≤ (Dbl a b c D g i).ncard + 4 := by
  have C := B.cv3 H xb xc T
  let W : Set (G ⧸ D) := Dbl a b c D g i ∪ Set.range fun k => ((nxt a b c g i k : G) : G ⧸ D)
  have hW : W.ncard ≤ (Dbl a b c D g i).ncard + 3 := by
    have h2 := ncard_range_le fun k => ((nxt a b c g i k : G) : G ⧸ D)
    rw [ZMod.card] at h2
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left h2 _)
  -- from a dirty point with a cut edge to a point of `W`
  have mv : ∀ v : G, (∀ k, (v : G ⧸ D) ≠ g k) → Dirty a b c D g i neg (v : G ⧸ D) →
      ∃ u : G, (u : G ⧸ D) ∈ W ∧ (∀ k, (u : G ⧸ D) ≠ g k) ∧ Re a b c g i neg v u := by
    intro v hv hd
    have onW : ∀ {q : G ⧸ D}, (∀ k, q ≠ g k) → OnC a b c D g i neg q → q ∈ W := by
      rintro q hq (⟨k, h⟩ | ⟨k, -, h⟩)
      · exact absurd h (hq k)
      · exact Or.inr ⟨k, h.symm⟩
    have other : ∀ {q : G ⧸ D}, Bd a b c D g i (v : G ⧸ D) q → ((∀ k, q ≠ g k) → q ∈ W) →
        ∃ u : G, (u : G ⧸ D) ∈ W ∧ (∀ k, (u : G ⧸ D) ≠ g k) ∧ Re a b c g i neg v u := by
      intro q hq h
      have n2 : ∀ k, q ≠ g k := by obtain ⟨k, h⟩ := hq; exact BK3.notP H xb xc T B h.symm
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨u, h n2, n2, reach_ends H hF xa xb xc T B hE hB I hq⟩
    rcases hd with h | ⟨q, hq, h | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · exact ⟨v, onW hv h, hv, .refl _⟩
    · exact other hq fun hq' => onW hq' h
    · exact ⟨v, Or.inl ⟨q, r, hq, h1, h2⟩, hv, .refl _⟩
    · exact other hq fun _ => Or.inl ⟨_, r, hq.symm, h1, h2⟩
  have h1 : ∀ z : Sp a b c D g i neg l₀ σ, ∃ t : Option W,
      match t with
      | none => z.1 = (cyl a b c g i neg (nxt a b c g i l₀), true)
      | some p => ∃ v : G, (v : G ⧸ D) = p.1 ∧ (∀ k, (v : G ⧸ D) ≠ g k) ∧
          z.1 = (cyl a b c g i neg v, false) := by
    rintro ⟨⟨C₀, β⟩, y, h1, h2⟩
    have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst h2
    have hβ : β = spl a b c D g i neg l₀ σ y := congrArg Prod.snd h2
    subst hC₀
    cases β with
    | true =>
      exact ⟨none, Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 hβ.symm).2.1) rfl⟩
    | false =>
      obtain ⟨v, hv, hvd, hvx⟩ := dirty_cut H I xa xb xc T B hn h1
      obtain ⟨u, hu, huP, hvu⟩ := mv v (Cut.not_P H C hv) hvd
      refine ⟨some ⟨_, hu⟩, u, rfl, huP, Prod.ext
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Reachable.trans ?_ hvu)) rfl⟩
      exact hvx.elim id fun h => h.trans (heal3 H hF xa xb xc T B hE I hB hv).symm
  choose t ht using h1
  have hinj : Function.Injective t := by
    intro z z' h
    have h2 := ht z
    have h3 := ht z'
    rw [← h] at h3
    refine Subtype.ext ?_
    rcases hp : t z with _ | p <;> rw [hp] at h2 h3
    · exact h2.trans h3.symm
    · obtain ⟨v, h4, h5, h6⟩ := h2
      obtain ⟨v', h4', -, h6'⟩ := h3
      rw [h6, h6']
      exact Prod.ext (SimpleGraph.ConnectedComponent.sound
        (full3 H hF xa xb xc T B hE I hB h5 (h4'.trans h4.symm))) rfl
  have h2 := Nat.card_le_card_of_injective t hinj
  rw [Finite.card_option, Nat.card_coe_set_eq] at h2
  omega

end

end DenseSharp
