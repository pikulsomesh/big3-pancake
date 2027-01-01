import ReflDenseEven.Choice

/-! The special cycles. All elements of a point other than `P_0`, `P_1` are on one cycle, and the two ends of
a band are on one cycle. Hence there is at most one special cycle for each point that is in a band at `P_0`
and in one at `P_1`, and the long cycle. -/

namespace ReflTop

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0 exists_choice2 exists_red
open ReflDense (nb_P)
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H R xb xc E
variable [Finite G]

lemma card_dirty {J : ℕ} (hC : {p | Cm a b c D g i p}.ncard ≤ J) :
    {p | Dirty a b c D g i neg p}.ncard ≤ 4 + 3 * J := by
  let o : ZMod 2 → G ⧸ D → G ⧸ D := fun k p =>
    if h : ∃ q, BK a b c D g i k p q then h.choose else p
  have ho : ∀ {k p q}, BK a b c D g i k p q → o k p = q := fun {k p q} h => by
    have h1 : ∃ q, BK a b c D g i k p q := ⟨q, h⟩
    simp only [o]
    rw [dite_eq_left h1]
    exact BK.uniq H xb xc E R h1.choose_spec h
  have h : {p | Dirty a b c D g i neg p} ⊆ ({p | OnC a b c D g i neg p} ∪ {p | Cm a b c D g i p}) ∪
      ⋃ k, o k '' {p | Cm a b c D g i p} := by
    rintro p (h | h | ⟨q, ⟨k, hq⟩, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Set.mem_iUnion.2 ⟨k, q, h, ho hq.symm⟩)
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ {p | Cm a b c D g i p})
    (⋃ k, o k '' {p | Cm a b c D g i p})
  have h3 := Set.ncard_union_le {p | OnC a b c D g i neg p} {p | Cm a b c D g i p}
  have h4 := ncard_iUnion_le' (s := fun k => o k '' {p | Cm a b c D g i p})
    fun k => (Set.ncard_image_le (Set.toFinite _) : _ ≤ {p | Cm a b c D g i p}.ncard)
  have h6 := card_onC2 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  rw [ZMod.card] at h4
  omega

include I xa

/-- The two ends of a band are on one cycle. -/
lemma reach_bd {x y : G} (h : Bd a b c D g i (x : G ⧸ D) (y : G ⧸ D)) : Re a b c g i neg x y := by
  have nP : ∀ {p q : G ⧸ D}, Bd a b c D g i p q → ∀ k, p ≠ g k := fun h k e =>
    h.choose_spec.off H xb xc E R (Or.inl ⟨k, e⟩)
  have hx' := nP h
  have hy := nP h.symm
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
  obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (cv H xb xc E R) h0 hj
  have e1 := full_off2 H I xa xb xc E R hx' h1.symm
  have e2 := full_off2 H I xa xb xc E R hy h2.symm
  cases s
  · exact (e1.trans b1).trans e2.symm
  · exact (e1.trans b1.symm).trans e2.symm

/-- **The number of special cycles.** -/
theorem card_spc {J : ℕ} (hC : {p | Cm a b c D g i p}.ncard ≤ J) :
    Nat.card {z // Spc a b c D g i neg z} ≤ 1 + J := by
  let F : Option {p | Cm a b c D g i p} → Cyl a b c g i neg := fun t => match t with
    | none => cyl a b c g i neg (g 0)
    | some p => cyl a b c g i neg p.1.out
  have hF : ∀ z : {z // Spc a b c D g i neg z}, ∃ t, F t = z.1 := by
    rintro ⟨_, x, rfl, h1⟩
    rcases dirty_cut H I xa xb xc E R h1 with h | ⟨v, -, hvd, hvo, h⟩
    · exact ⟨none, cyl_eq.2 h⟩
    have nP : ∀ k, (v : G ⧸ D) ≠ g k := fun k e => hvo (Or.inl ⟨k, e⟩)
    have hxv : Re a b c g i neg x v := h.elim id fun h =>
      h.trans (full_off2 H I xa xb xc E R nP (H.pb v)).symm
    rcases hvd with h2 | h2 | ⟨q, h2, h3⟩
    · exact absurd h2 hvo
    · refine ⟨some ⟨_, h2⟩, cyl_eq.2 ?_⟩
      exact (hxv.trans (full_off2 H I xa xb xc E R nP (QuotientGroup.out_eq' _))).symm
    · refine ⟨some ⟨q, h3⟩, cyl_eq.2 ?_⟩
      exact (hxv.trans (reach_bd H I xa xb xc E R (by rwa [QuotientGroup.out_eq']))).symm
  choose t ht using hF
  have hinj : Function.Injective t := fun z z' h => Subtype.ext (by rw [← ht, ← ht, h])
  have h1 := Nat.card_le_card_of_injective t hinj
  rw [Finite.card_option, Nat.card_coe_set_eq] at h1
  omega

/-- A hexagon for a special cycle that is not the long one. -/
lemma exists_he {L : ℕ} (hL : ColCommon a D L)
    {z : Cyl a b c g i neg} (hz : Spc a b c D g i neg z) (hz0 : z ≠ cyl a b c g i neg (g 0))
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + 2 * L + Y.ncard) < orderOf (c * b)) :
    ∃ e, cyl a b c g i neg e = z ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y :=
  ReflDense.exists_he H I xa xb xc E R hL hz hz0 Y hm

/-- A hexagon for the long cycle. -/
lemma exists_h0 {L J : ℕ} (hL : ColCommon a D L) (hC : {p | Cm a b c D g i p}.ncard ≤ J)
    (hm : 20 * (J + L + 2) ≤ orderOf (c * b)) :
    ∃ e : G, (e : G ⧸ D) = g 0 ∧ ¬ Inner b c g i e ∧ cyl a b c g i neg e = cyl a b c g i neg (g 0) ∧
      (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      (∀ s, ¬ Dirty a b c D g i neg (nb a b e s : G)) ∧
      ∀ s s', Sm a b c D g i (nb a b e s : G) (nb a b e s' : G) → s = s' := by
  have w := R.wide 0
  have n2 := E.n2
  have nm := E.nm
  have h00 := E.n0
  let X : Set (G ⧸ D) := {p | Dirty a b c D g i neg p} ∪
    {q | Nb a D (g (0 + 1) : G ⧸ D) q ∧ Nb a D (g 0 : G ⧸ D) q}
  have hX : X.ncard ≤ 4 + 3 * J + L := by
    have h1 := Set.ncard_union_le {p | Dirty a b c D g i neg p}
      {q | Nb a D (g (0 + 1) : G ⧸ D) q ∧ Nb a D (g 0 : G ⧸ D) q}
    have h2 := card_dirty H xb xc E R hC
    have h3 := hL _ _ (nb_P H R 0)
    exact h1.trans (by omega)
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := g 0)
    (N := Finset.Ico (i 0 + 2) (orderOf (c * b))) (fun j hj => (Finset.mem_Ico.1 hj).2) X
    (by rw [Nat.card_Ico]; omega)
  have hj := Finset.mem_Ico.1 hj
  -- the hexagon is none of the changed ones
  have key : ∀ k l, l ≤ i k + 1 → hx a b (g k * (c * b) ^ l) ≠ hx a b (g 0 * (c * b) ^ j) := by
    intro k l hl h
    have t := R.turn k
    rcases t2 0 k with rfl | rfl
    · have := hx_num H xb xc (by omega) hj.2 h
      omega
    · have h1 := onP2 (a := a) (b := b) (c := c) (g := g) H (0 + 1) l
      rw [h] at h1
      rcases both H xb xc E R hj.2 h1 with h2 | h2 <;> omega
  have hI : ¬ Inner b c g i (g 0 * (c * b) ^ j) := by
    rintro ⟨k, l, h0, hl, h⟩
    refine key k l (by omega) ?_
    rcases h with h | h <;> rw [h]
    rw [hx_b H]
  refine ⟨g 0 * (c * b) ^ j, p_pow H _ _, hI, cyl_eq.2 ?_, ?_, fun s h => f s (Or.inl h), ?_⟩
  · refine (long_reach H I xa xb xc E R ?_ 0).symm
    rw [rep_not hI, p_pow H]; exact Or.inl ⟨0, rfl⟩
  · intro x hx0
    rw [hx_iff H] at hx0
    refine ShortChains.col_a ?_ ?_
    · rintro ⟨k, l, hl, rfl | rfl⟩
      · exact key k l (by omega) hx0
      · rw [← pow_b H, hx_b H] at hx0
        exact key k (l + 1) (by omega) hx0
    · rintro ⟨u, hu, h⟩
      have h3 : hx a b u = hx a b (g 0 * (c * b) ^ j) := by
        rcases h with rfl | rfl
        · exact hx0
        · rwa [hx_b H] at hx0
      rcases cut_form H hu with ⟨k, -, rfl⟩ | ⟨k, l, -, h0, hl, -, h4, -⟩
      · rw [nxt, hx_a H, hx_b H] at h3
        exact key k _ le_rfl h3
      · exact key k l (by omega) (h4.symm.trans h3)
  · intro s s' h
    by_contra hs
    obtain rfl := bnot_of_ne hs
    rcases h with h | ⟨k, hB⟩
    · exact nb_ne' H _ s h.symm
    · rcases t2 0 k with rfl | rfl
      · obtain ⟨l, t, h0, hl, e1, e2⟩ := hB
        by_cases hst : s = t
        · subst hst
          have := E.num H xb xc hj.2 (by omega) _ e1
          omega
        · obtain rfl := bnot_of_ne hst
          have hl' : l < orderOf (c * b) := by omega
          cases s
          · have h1 := E.flip H xb xc hj.2 hl' e1
            have h2 := E.flip H xb xc hl' hj.2 e2.symm
            omega
          · have h1 := E.flip H xb xc hl' hj.2 e1.symm
            have h2 := E.flip H xb xc hj.2 hl' e2
            omega
      · refine f s (Or.inr ⟨hB.nbr H xb xc E R, ?_⟩)
        refine nb_of_on H (fun h => ?_) (onP2 H 0 j) (On.nb H _ _)
        exact nb_neP H 0 j s h.symm

end

end ReflTop
