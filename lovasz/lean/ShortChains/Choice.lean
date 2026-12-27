import ShortChains.Special

/-! Each special vertex gets a hexagon (`SHORT_CHAINS.md`, step 2 of Proposition 1, for 3-chains). -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- Choosing one after another. -/
lemma greedy {Z α P : Type*} [Fintype Z] [Finite P] (tq : α → Bool → P) (A : Z → α → Prop)
    (h : ∀ z, ∀ Y : Set P, Y.ncard ≤ 2 * Fintype.card Z → ∃ x, A z x ∧ ∀ s, tq x s ∉ Y) :
    ∃ e : Z → α, (∀ z, A z (e z)) ∧ ∀ z z' s s', z ≠ z' → tq (e z) s ≠ tq (e z') s' := by
  have key : ∀ S : Finset Z, ∃ e : Z → α, (∀ z ∈ S, A z (e z)) ∧
      ∀ z ∈ S, ∀ z' ∈ S, ∀ s s', z ≠ z' → tq (e z) s ≠ tq (e z') s' := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      by_cases hz : Nonempty Z
      · obtain ⟨z⟩ := hz
        obtain ⟨x, -⟩ := h z ∅ (by simp)
        exact ⟨fun _ => x, by simp, by simp⟩
      · exact ⟨fun z => absurd ⟨z⟩ hz, by simp, by simp⟩
    | insert z₀ S hz₀ ih =>
      obtain ⟨e, h1, h2⟩ := ih
      obtain ⟨x, h3, h4⟩ := h z₀ (Set.range fun q : Z × Bool => tq (e q.1) q.2) (by
        refine (ncard_range_le _).trans ?_
        rw [Fintype.card_prod, Fintype.card_bool]; omega)
      have hne : ∀ {z}, z ∈ S → z ≠ z₀ := fun hz h => hz₀ (h ▸ hz)
      refine ⟨Function.update e z₀ x, fun z hz => ?_, fun z hz z' hz' s s' hzz => ?_⟩
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [Function.update_self]; exact h3
        · rw [Function.update_of_ne (hne hz)]; exact h1 z hz
      · rcases Finset.mem_insert.1 hz with rfl | kz <;> rcases Finset.mem_insert.1 hz' with rfl | kz'
        · exact absurd rfl hzz
        · rw [Function.update_self, Function.update_of_ne (hne kz')]
          exact fun h => h4 s ⟨(z', s'), h.symm⟩
        · rw [Function.update_self, Function.update_of_ne (hne kz)]
          exact fun h => h4 s' ⟨(z, s), h⟩
        · rw [Function.update_of_ne (hne kz), Function.update_of_ne (hne kz')]
          exact h2 z kz z' kz' s s' hzz
  obtain ⟨e, h1, h2⟩ := key Finset.univ
  exact ⟨e, fun z => h1 z (Finset.mem_univ _), fun z z' => h2 z (Finset.mem_univ _) z' (Finset.mem_univ _)⟩

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

/-- A **free** point: off the curve and in no band. -/
def Fr (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (p : G ⧸ D) : Prop := ¬ OnC a b c D g i neg p ∧ ∀ q, ¬ Bd a b c D g i p q

lemma Fr.clean {p : G ⧸ D} (h : Fr a b c D g i neg p) : ¬ Dirty a b c D g i neg p :=
  clean_iff.2 ⟨h.1, fun q hq => absurd hq (h.2 q)⟩

/-- What the hexagon `e` has to satisfy for the special vertex `z`. -/
structure Ho (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (l₀ : ZMod 3) (σ : Prop) (z : Sp a b c D g i neg l₀ σ) (e : G) : Prop where
  val : vt a b c D g i neg l₀ σ e = Sum.inr z
  free : ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a
  atP : ∀ k, (e : G ⧸ D) = g k → z.1.2 = true
  fr : ∀ s, Fr a b c D g i neg (nb a b e s : G)

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
include H xb xc B

omit xb xc in
/-- A hexagon that is neither exploded nor on the chain is untouched. -/
lemma untouched3 {e : G} (h1 : ∀ k, hx a b e ≠ hk a b c g i k)
    (h2 : ∀ k j, 0 < j → j ≤ i k → hx a b e ≠ hx a b (g k * (c * b) ^ j)) :
    ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a := by
  intro x hx0
  rw [hx_iff H] at hx0
  refine col_a ?_ ?_
  · rintro ⟨k, j, hj, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | h0
      · have h3 := hk_next H B (k + 2)
        rw [(t1 k).2.2.2.2] at h3
        rw [pow_zero, mul_one, h3] at hx0
        exact h1 _ hx0.symm
      · exact h2 k j h0 hj hx0.symm
    · rw [← pow_b H, hx_b H] at hx0
      rcases Nat.lt_or_ge j (i k) with h3 | h3
      · exact h2 k (j + 1) (by omega) h3 hx0.symm
      · obtain rfl : j = i k := le_antisymm hj h3
        rw [← hk_eq H] at hx0
        exact h1 _ hx0.symm
  · rintro ⟨u, hu, h⟩
    have h3 : hx a b u = hx a b e := by
      rcases h with rfl | rfl
      · exact hx0
      · rwa [hx_b H] at hx0
    rcases cut_hx H hu with ⟨k, j, h0, hj, h4⟩ | ⟨k, -, rfl⟩
    · exact h2 k j h0 hj (h3.symm.trans h4)
    · exact h1 k h3.symm

omit xb xc B in
lemma on_nb {e : G} {p : G ⧸ D} (hp : On a b D p (hx a b e)) (hne : p ≠ e) :
    ∃ s, p = (nb a b e s : G) := by
  obtain ⟨y, h1, rfl⟩ := hp
  rcases hx_pts H h1 with (h | h) | h
  · exact absurd (by rw [h]) hne
  · exact absurd (by rw [h, H.pb]) hne
  · exact h

variable [Finite G]

omit H xb xc B in
lemma card_onC3 : {p | OnC a b c D g i neg p}.ncard ≤ 6 := by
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

include T

/-- One of the hexagons with numbers in `N` at the point of `u` has two free points outside `Y`. -/
lemma pick {J : ℕ} (hJ : Common a D J) {u : G} {N : Finset ℕ} (hlt : ∀ j ∈ N, j < orderOf (c * b))
    (hex : ∀ j ∈ N, ∀ k j', 0 < j' → j' ≤ i k →
      hx a b (u * (c * b) ^ j) ≠ hx a b (g k * (c * b) ^ j'))
    (Y : Set (G ⧸ D)) (hN : 6 + Y.ncard + 3 * J < N.card) :
    ∃ j ∈ N, (∀ x ∈ hexagon a b (u * (c * b) ^ j), col0 a b c g i neg x = a) ∧
      ∀ s, Fr a b c D g i neg (nb a b (u * (c * b) ^ j) s : G) ∧
        ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∉ Y := by
  let X : Set (G ⧸ D) := ({p | OnC a b c D g i neg p} ∪ Y) ∪
    ⋃ l, {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q}
  have hX : X.ncard ≤ 6 + Y.ncard + 3 * J := by
    have h1 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ Y)
      (⋃ l, {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q})
    have h2 := Set.ncard_union_le {p | OnC a b c D g i neg p} Y
    have h3 := card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h4 := ncard_iUnion_le' (n := J)
      (s := fun l => {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q})
      fun l => by
        by_cases h : (g l : G ⧸ D) = u
        · have : {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q} = ∅ :=
            Set.eq_empty_of_forall_notMem fun q hq => hq.1 h
          rw [this, Set.ncard_empty]; exact Nat.zero_le _
        · exact (Set.ncard_le_ncard (fun q hq => hq.2) (Set.toFinite _)).trans (hJ _ _ h)
    rw [ZMod.card] at h4
    exact h1.trans (by omega)
  have hon : ∀ j s, On a b D (nb a b (u * (c * b) ^ j) s : G) (hx a b (u * (c * b) ^ j)) :=
    fun j s => On.nb H _ _
  have hne : ∀ j s, (u : G ⧸ D) ≠ (nb a b (u * (c * b) ^ j) s : G) := fun j s h => by
    refine nb_ne H (u * (c * b) ^ j) s ?_
    rw [← h, p_pow H]
  have hou : ∀ j, On a b D (u : G ⧸ D) (hx a b (u * (c * b) ^ j)) := fun j => ⟨_, rfl, p_pow H _ _⟩
  by_contra hcon
  have hbad : ∀ t : N, ∃ s, ((nb a b (u * (c * b) ^ t.1) s : G) : G ⧸ D) ∈ X := by
    rintro ⟨j, hj⟩
    by_contra ht
    push Not at ht
    refine hcon ⟨j, hj, untouched3 H B (fun k h => ?_) (hex j hj), fun s =>
      ⟨⟨fun h => ht s (Or.inl (Or.inl h)), ?_⟩, fun h => ht s (Or.inl (Or.inr h))⟩⟩
    · -- a hexagon of the chain has another point of the curve
      have key : ∀ k', On a b D (g k' : G ⧸ D) (hx a b (u * (c * b) ^ j)) →
          (g k' : G ⧸ D) = u := by
        intro k' h1
        by_contra h2
        obtain ⟨s, hs⟩ := on_nb H h1 (by rw [p_pow H]; exact h2)
        exact ht s (Or.inl (Or.inl (Or.inl ⟨k', hs.symm⟩)))
      have h1 := key k (by rw [h]; exact on3 H xb xc B k)
      have h2 := key (k + 1) (by rw [h]; exact on3' H xb xc B k)
      exact pne3 H xb xc B (t1 k).1 (h2.trans h1.symm)
    · rintro q ⟨k, hq⟩
      by_cases hk : (g k : G ⧸ D) = u
      · obtain ⟨j', s', h0', hj', h1, -⟩ := hq
        refine hex j hj k j' h0' hj' (T (hne j s) (hou j) (hon j s) ?_ ?_)
        · rw [← hk]; exact onP3 H xb xc B k j'
        · rw [h1]; exact On.nb H _ _
      · exact ht s (Or.inr (Set.mem_iUnion.2 ⟨k, hk, BK3.nbr H xb xc T B hq,
          nb_of_on H (hne _ s) (hou _) (hon _ s)⟩))
  choose s hs using hbad
  have hinj : Function.Injective fun t : N => (⟨_, hs t⟩ : X) := by
    intro t t' h
    have h1 : ((nb a b (u * (c * b) ^ t.1) (s t) : G) : G ⧸ D) =
      (nb a b (u * (c * b) ^ t'.1) (s t') : G) := Subtype.ext_iff.1 h
    have h2 := T (hne t.1 (s t)) (hou _) (hon _ _) (hou t'.1) (by rw [h1]; exact hon _ _)
    exact Subtype.ext (hx_num H xb xc (hlt _ t.2) (hlt _ t'.2) h2)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at h1
  omega

include I xa

/-- **Step 2.** The hexagons for one special vertex. -/
lemma exists_ho {τ J : ℕ} (hT : Turn a b c D τ) (hJ : Common a D J) (hn : neg l₀)
    (z : Sp a b c D g i neg l₀ σ) (Y : Set (G ⧸ D)) (hτ : 6 + Y.ncard + 3 * J + 1 < τ) :
    ∃ e, Ho a b c D g i neg l₀ σ z e ∧ ∀ s, ((nb a b e s : G) : G ⧸ D) ∉ Y := by
  have C := B.cv3 H xb xc T
  have tk := fun k => turn3 H xb xc T B hT k
  obtain ⟨⟨C₀, β⟩, x, hx1, hx2⟩ := z
  have hC₀ : C₀ = cyl a b c g i neg x := congrArg Prod.fst hx2
  have hβ : β = spl a b c D g i neg l₀ σ x := congrArg Prod.snd hx2
  subst hC₀
  cases β with
  | true =>
    -- the split vertex: hexagons at `P_{l₀}`
    have h1 : σ ∧ Re a b c g i neg x (nxt a b c g i l₀) := by
      unfold spl at hβ
      have := of_decide_eq_true hβ.symm
      exact ⟨this.1, this.2.1⟩
    set N := Finset.Ico (i l₀ + 2) (orderOf (c * b)) with hNd
    have hNc : N.card = orderOf (c * b) - (i l₀ + 2) := Nat.card_Ico _ _
    have t := tk l₀
    obtain ⟨j, hj, f1, f2⟩ := pick H xb xc T B (neg := neg) hJ (u := g l₀) (N := N)
      (fun j hj => (Finset.mem_Ico.1 hj).2) (fun j hj k j' h0' hj' h => by
        have h3 := Finset.mem_Ico.1 hj
        have := ex_inj H xb xc T B h0' hj' (k := k) (j := j') (k' := l₀) (j' := j)
        have h4 := onP3 H xb xc B l₀ j
        have t' := B.turn k
        rw [h] at h4
        obtain rfl := exP H xb xc T B h0' (by omega) (by omega) h4
        have := hx_num H xb xc h3.2 (by omega) h
        omega) Y (by omega)
    have h3 := Finset.mem_Ico.1 hj
    have hI : ¬ Inner b c g i (g l₀ * (c * b) ^ j) := by
      rintro ⟨k', j', h0', hj', h⟩
      have h4 : hx a b (g l₀ * (c * b) ^ j) = hx a b (g k' * (c * b) ^ j') := by
        rcases h with h | h <;> rw [h]
        rw [hx_b H]
      have h5 := onP3 H xb xc B l₀ j
      have t' := B.turn k'
      rw [h4] at h5
      obtain rfl := exP H xb xc T B h0' (by omega) (by omega) h5
      have := hx_num H xb xc h3.2 (by omega) h4
      omega
    have hr : Re a b c g i neg (g l₀ * (c * b) ^ j) (nxt a b c g i l₀) :=
      (full_P H I xa xb xc C (p_pow H _ _) hI).symm.trans (to_nxt H I xa xb xc C l₀)
    refine ⟨_, ⟨inr_vt ?_ ?_, f1, fun _ _ => rfl, fun s => (f2 s).1⟩, fun s => (f2 s).2⟩
    · rw [rep_not hI, p_pow H]; exact dirtyP H xb xc T B l₀
    · refine Prod.ext (SimpleGraph.ConnectedComponent.sound (h1.2.trans hr.symm)) ?_
      unfold spl
      exact (decide_eq_true ⟨h1.1, hr, l₀, p_pow H _ _⟩).symm
  | false =>
    obtain ⟨v, hv, hvd, hvx⟩ := dirty_cut H I xa xb xc T B ⟨l₀, hn⟩ hx1
    have t := tk 0
    obtain ⟨m1, m2, m3⟩ := many H I xa xb xc T B hT (by omega) hv
    have nP := fun k => Cut.not_P H C hv k
    -- the numbers
    obtain ⟨N, hNc, hN1, hN2⟩ : ∃ N : Finset ℕ, τ - 1 ≤ N.card ∧
        (∀ j ∈ N, (0 < j ∧ j < τ ∨ orderOf (c * b) - τ < j ∧ j < orderOf (c * b))) ∧
        ∀ j ∈ N, Re a b c g i neg x (v * (c * b) ^ j) := by
      rcases hvx with h | h
      · refine ⟨Finset.Ico 1 τ, by rw [Nat.card_Ico], fun j hj => ?_, fun j hj => ?_⟩ <;>
          have := Finset.mem_Ico.1 hj
        · exact Or.inl ⟨by omega, this.2⟩
        · exact h.trans (m1 j (by omega) this.2)
      · refine ⟨Finset.Ico (orderOf (c * b) - τ + 1) (orderOf (c * b)), by rw [Nat.card_Ico]; omega,
          fun j hj => ?_, fun j hj => ?_⟩ <;> have := Finset.mem_Ico.1 hj
        · exact Or.inr ⟨by omega, this.2⟩
        · exact h.trans (m2 j (by omega) this.2)
    obtain ⟨j, hj, f1, f2⟩ := pick H xb xc T B (neg := neg) hJ (u := v) (N := N)
      (fun j hj => by have := hN1 j hj; omega) (fun j hj k j' h0' hj' h => by
        -- the `b`-edge of an exploded hexagon at an outer point is cut
        refine m3 j (hN1 j hj) ?_
        rcases hx_pts H h with (h1 | h1) | ⟨s, h1⟩
        · exact absurd (by rw [← p_pow H v j, h1, p_pow H]) (nP k)
        · exact absurd (by rw [← p_pow H v j, h1, H.pb, p_pow H]) (nP k)
        · rcases same H (x := nb a b (g k * (c * b) ^ j') s) (y := v * (c * b) ^ j)
            (by rw [hx_nb H, h]) h1.symm with h2 | h2
          · cases s
            · exact ⟨_, Or.inl ⟨k, j', h0', hj', Or.inr rfl⟩, Or.inr (by rw [h2, H.bb]; rfl)⟩
            · exact ⟨_, Or.inl ⟨k, j', h0', hj', Or.inl rfl⟩, Or.inl h2⟩
          · cases s
            · exact ⟨_, Or.inl ⟨k, j', h0', hj', Or.inr rfl⟩, Or.inl h2⟩
            · exact ⟨_, Or.inl ⟨k, j', h0', hj', Or.inl rfl⟩, Or.inr h2⟩) Y (by omega)
    have hI : ¬ Inner b c g i (v * (c * b) ^ j) :=
      not_inner H xb xc T B fun k => by rw [p_pow H]; exact nP k
    refine ⟨_, ⟨inr_vt ?_ ?_, f1, fun k hk => absurd (by rw [← hk, p_pow H]) (nP k),
      fun s => (f2 s).1⟩, fun s => (f2 s).2⟩
    · rw [rep_not hI, p_pow H]; exact hvd
    · refine Prod.ext (SimpleGraph.ConnectedComponent.sound (hN2 j hj)) ?_
      unfold spl
      refine (decide_eq_false ?_).symm
      rintro ⟨-, -, k, hk⟩
      exact nP k (by rw [← hk, p_pow H])

/-- **All special vertices get disjoint hexagons.** -/
theorem exists_choice {τ J : ℕ} (hT : Turn a b c D τ) (hJ : Common a D J) (hn : neg l₀)
    (hτ : 6 + 2 * Nat.card (Sp a b c D g i neg l₀ σ) + 3 * J + 1 < τ) :
    ∃ e : Sp a b c D g i neg l₀ σ → G, (∀ z, Ho a b c D g i neg l₀ σ z (e z)) ∧
      ∀ z z' s s', z ≠ z' → ((nb a b (e z) s : G) : G ⧸ D) ≠ (nb a b (e z') s' : G) := by
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
  rw [Nat.card_eq_fintype_card] at hτ
  exact greedy (fun e s => ((nb a b e s : G) : G ⧸ D)) (Ho a b c D g i neg l₀ σ)
    fun z Y hY => exists_ho H I xa xb xc T B hT hJ hn z Y (by omega)

end

end ShortChains
