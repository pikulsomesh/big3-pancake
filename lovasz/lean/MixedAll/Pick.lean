import MixedAll.Bags

/-! The hexagons of the one or two vertices of the curve, avoiding the components with a point in two
bands instead of the low points. -/

namespace MixedAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open ChainsQ.Mix
open DenseSharp (Dbl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop}

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (R : Nice a b c D g i neg)
include H xb xc T B

/-- One of the hexagons with numbers in `N` at the point of `u` is fine. -/
lemma pick_dbl {u : G} {N : Finset ℕ} (hlt : ∀ j ∈ N, j < orderOf (c * b))
    (hex : ∀ j ∈ N, ∀ k j', 0 < j' → j' ≤ i k →
      hx a b (u * (c * b) ^ j) ≠ hx a b (g k * (c * b) ^ j'))
    (Y : Set (G ⧸ D)) (hN : 6 + (YF a b c D g i).card + Y.ncard < N.card) :
    ∃ j ∈ N, Fine a b c D g i neg Y (u * (c * b) ^ j) := by
  let X : Set (G ⧸ D) := ({p | OnC a b c D g i neg p} ∪ (YF a b c D g i : Set (G ⧸ D))) ∪ Y
  have hX : X.ncard ≤ 6 + (YF a b c D g i).card + Y.ncard := by
    show (({p | OnC a b c D g i neg p} ∪ (YF a b c D g i : Set (G ⧸ D))) ∪ Y).ncard ≤ _
    have h1 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ (YF a b c D g i : Set (G ⧸ D))) Y
    have h2 := Set.ncard_union_le {p | OnC a b c D g i neg p} (YF a b c D g i : Set (G ⧸ D))
    have h3 := card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    rw [Set.ncard_coe_finset] at h2
    omega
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
      ⟨fun h => ht s (Or.inl (Or.inl h)), fun h => ht s (Or.inr h)⟩, fun h => ?_⟩
    · have key : ∀ k', On a b D (g k' : G ⧸ D) (hx a b (u * (c * b) ^ j)) →
          (g k' : G ⧸ D) = u := by
        intro k' h1
        by_contra h2
        obtain ⟨s, hs⟩ := on_nb H h1 (by rw [p_pow H]; exact h2)
        exact ht s (Or.inl (Or.inl (Or.inl ⟨k', hs.symm⟩)))
      have h1 := key k (by rw [h]; exact on3 H xb xc B k)
      have h2 := key (k + 1) (by rw [h]; exact on3' H xb xc B k)
      exact pne3 H xb xc B (t1 k).1 (h2.trans h1.symm)
    · have hD : ∀ d, (Bs a b c D g i) (nb a b (u * (c * b) ^ j) false : G) d →
          d ∉ Dbl a b c D g i := fun d h1 h2 =>
        ht false (Or.inl (Or.inr (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, d, h2, h1⟩))))
      rcases bs_cases h hD with h1 | ⟨k, j', s', h0', hj', h2, h3⟩
      · exact nb_ne' H _ false h1.symm
      refine hex j hj k j' h0' hj' (T (nb_ne' H (u * (c * b) ^ j) false)
        (On.nb H _ _) (On.nb H _ _) ?_ ?_)
      · rw [h2]; exact On.nb H _ _
      · rw [Bool.not_false, h3]; exact On.nb H _ _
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

/-- A fine hexagon at `P_0`. -/
lemma pick_P_dbl (hm : i 0 + (YF a b c D g i).card + 9 ≤ orderOf (c * b)) :
    ∃ x : G, (x : G ⧸ D) = g 0 ∧ Fine a b c D g i neg ∅ x := by
  obtain ⟨j, -, h⟩ := pick_dbl H xb xc T B (u := g 0)
      (N := Finset.Ico (i 0 + 2) (orderOf (c * b)))
      (fun j hj => (Finset.mem_Ico.1 hj).2) (fun j hj k j' h0' hj' => by
        have h3 := Finset.mem_Ico.1 hj
        exact behind H xb xc T B (by omega) h3.2 h0' hj') ∅ (by
        rw [Set.ncard_empty, Nat.card_Ico]; omega)
  exact ⟨_, p_pow H _ _, h⟩

include R in
/-- A fine hexagon at `U_l`. -/
lemma pick_U_dbl {l : ZMod 3} (hn : neg l) (Y : Set (G ⧸ D))
    (hm : 6 + (YF a b c D g i).card + Y.ncard < orderOf (c * b)) :
    ∃ x : G, (x : G ⧸ D) = (nxt a b c g i l : G) ∧ Fine a b c D g i neg Y x := by
  obtain ⟨j, -, h⟩ := pick_dbl H xb xc T B (u := nxt a b c g i l)
      (N := Finset.range (orderOf (c * b)))
      (fun j hj => Finset.mem_range.1 hj) (fun j hj k j' h0' hj' h => by
        have h1 : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hx a b (g k * (c * b) ^ j')) := by
          rw [← h]; exact ⟨_, rfl, p_pow H _ _⟩
        obtain ⟨s, hs⟩ := on_nb H h1 (by rw [p_pow H]; exact third3 H xb xc T B hn)
        exact R.off k j' s h0' hj' (hs ▸ Or.inr ⟨l, hn, rfl⟩)) Y (by
        rw [Finset.card_range]; omega)
  exact ⟨_, p_pow H _ _, h⟩

end

end MixedAll
