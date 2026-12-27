import ChainsQ.Low

/-! The hexagons of the one or two vertices of the curve, for a mixed 3-chain. -/

namespace ChainsQ.Mix

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open SmallTurns hiding Hx
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

section
variable (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg) [Finite G]
include H xb xc T B S

/-- What a hexagon of a cluster has to satisfy; `Y` is a set of points to avoid. -/
def Fine (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (Y : Set (G ⧸ D)) (x : G) : Prop :=
  (∀ y ∈ hexagon a b x, col0 a b c g i neg y = a) ∧
    (∀ s, ¬ OnC a b c D g i neg (nb a b x s : G) ∧ ((nb a b x s : G) : G ⧸ D) ∉ Y) ∧
    ¬ (Bs a b c D g i) (nb a b x false : G) (nb a b x true : G)

/-- One of the hexagons with numbers in `N` at the point of `u` is fine. -/
lemma pick3 {u : G} {N : Finset ℕ} (hlt : ∀ j ∈ N, j < orderOf (c * b))
    (hex : ∀ j ∈ N, ∀ k j', 0 < j' → j' ≤ i k →
      hx a b (u * (c * b) ^ j) ≠ hx a b (g k * (c * b) ^ j'))
    (Y : Set (G ⧸ D)) (hN : 6 + {p | Low a b c D g i s p}.ncard + Y.ncard < N.card) :
    ∃ j ∈ N, Fine a b c D g i neg Y (u * (c * b) ^ j) := by
  let X : Set (G ⧸ D) := ({p | OnC a b c D g i neg p} ∪ {p | Low a b c D g i s p}) ∪ Y
  have hX : X.ncard ≤ 6 + {p | Low a b c D g i s p}.ncard + Y.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i)
        (neg := neg)) _)) _)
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
    · obtain ⟨j', s', h0', hj', h2, h3⟩ := bs_two H xb xc T B S h (nb_ne' H _ false)
        (fun h => ht false (Or.inl (Or.inr h))) fun h => ht true (Or.inl (Or.inr h))
      refine hex j hj 2 j' h0' hj' (T (nb_ne' H (u * (c * b) ^ j) false)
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
lemma pick_P (hm : 2 * i 0 + i 1 + 9 ≤ orderOf (c * b)) (hl : {p | Low a b c D g i s p}.ncard ≤ i 0 + i 1) :
    ∃ x : G, (x : G ⧸ D) = g 0 ∧ Fine a b c D g i neg ∅ x := by
  obtain ⟨j, -, h⟩ := pick3 H xb xc T B S (u := g 0)
      (N := Finset.Ico (i 0 + 2) (orderOf (c * b)))
      (fun j hj => (Finset.mem_Ico.1 hj).2) (fun j hj k j' h0' hj' => by
        have h3 := Finset.mem_Ico.1 hj
        exact behind H xb xc T B (by omega) h3.2 h0' hj') ∅ (by
        rw [Set.ncard_empty, Nat.card_Ico]; omega)
  exact ⟨_, p_pow H _ _, h⟩

include R in
/-- A fine hexagon at `U_l`. -/
lemma pick_U {l : ZMod 3} (hn : neg l) (Y : Set (G ⧸ D))
    (hm : 6 + (i 0 + i 1) + Y.ncard < orderOf (c * b))
    (hl : {p | Low a b c D g i s p}.ncard ≤ i 0 + i 1) :
    ∃ x : G, (x : G ⧸ D) = (nxt a b c g i l : G) ∧ Fine a b c D g i neg Y x := by
  obtain ⟨j, -, h⟩ := pick3 H xb xc T B S (u := nxt a b c g i l)
      (N := Finset.range (orderOf (c * b)))
      (fun j hj => Finset.mem_range.1 hj) (fun j hj k j' h0' hj' h => by
        have h1 : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hx a b (g k * (c * b) ^ j')) := by
          rw [← h]; exact ⟨_, rfl, p_pow H _ _⟩
        obtain ⟨s, hs⟩ := on_nb H h1 (by rw [p_pow H]; exact third3 H xb xc T B hn)
        exact R.off k j' s h0' hj' (hs ▸ Or.inr ⟨l, hn, rfl⟩)) Y (by
        rw [Finset.card_range]; omega)
  exact ⟨_, p_pow H _ _, h⟩

omit H xb xc T B S in
lemma bs_ne {x : G} (h : ¬ (Bs a b c D g i) (nb a b x false : G) (nb a b x true : G)) (s s' : Bool)
    (h' : (Bs a b c D g i) (nb a b x s : G) (nb a b x s' : G)) : s = s' := by
  cases s <;> cases s'
  exacts [rfl, absurd h' h, absurd ((Bs a b c D g i).symm h') h, rfl]

omit H xb xc T B S in
/-- One cluster. -/
lemma clu_unit {x : G} {Y : Set (G ⧸ D)} (h : OnC a b c D g i neg (x : G ⧸ D))
    (F : Fine a b c D g i neg Y x) :
    Clu a b c D g i neg (fun _ => ()) fun _ : Unit => x := by
  refine ⟨fun _ => h, fun _ => rfl, fun _ => F.1, fun q => (F.2.1 q.2).1, ?_⟩
  rintro ⟨_, s⟩ ⟨_, s'⟩ h
  rw [bs_ne F.2.2 s s' h]

omit xb xc S in
/-- Two clusters. -/
lemma clu_bool (xb : χ b = -1) (xc : χ c = -1) {x y : G} {l : ZMod 3} (hn : neg l)
    (hx' : (x : G ⧸ D) = g 0) (hy : (y : G ⧸ D) = (nxt a b c g i l : G)) (Fx : Fine a b c D g i neg ∅ x)
    (Fy : Fine a b c D g i neg {q | ∃ s, (Bs a b c D g i) (nb a b x s : G) q} y) :
    Clu a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D)))
      fun z : Bool => if z then y else x := by
  have cP := clu_unit (Or.inl ⟨0, hx'⟩) Fx
  have cU := clu_unit (Or.inr ⟨l, hn, hy⟩) Fy
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun q => ?_, ?_⟩
  · cases z
    · exact cP.onC ()
    · exact cU.onC ()
  · cases z
    · simp only [Bool.false_eq_true, ite_false, hx']
      simpa using ⟨0, rfl⟩
    · simp only [ite_true, hy]
      simpa using fun l => third3 H xb xc T B (l := l) hn
  · cases z
    · exact cP.free ()
    · exact cU.free ()
  · obtain ⟨z, s⟩ := q
    cases z
    · exact cP.off ((), s)
    · exact cU.off ((), s)
  · rintro ⟨z, s⟩ ⟨z', s'⟩ h
    cases z <;> cases z'
    · have := cP.sep ((), s) ((), s') h
      rw [(Prod.mk.inj this).2]
    · exact absurd ⟨s, h⟩ (Fy.2.1 s').2
    · exact absurd ⟨s', (Bs a b c D g i).symm h⟩ (Fy.2.1 s).2
    · have := cU.sep ((), s) ((), s') h
      rw [(Prod.mk.inj this).2]

omit H xb xc T B S in
/-- The number of vertices: those on the curve, and the components off the curve. -/
lemma card_VT {Z : Type} [Finite Z] {f : G ⧸ D → Z} {e : Z → G}
    (K : Clu a b c D g i neg f e) : Nat.card (VT a b c D g i neg f) =
      Nat.card Z + ((Quotient.mk (Bs a b c D g i)) '' {p | ¬ OnC a b c D g i neg p}).ncard := by
  have h : Set.range (lab a b c D g i neg f) = Sum.inl '' Set.univ ∪
      Sum.inr '' ((Quotient.mk (Bs a b c D g i)) '' {p | ¬ OnC a b c D g i neg p}) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      by_cases h : OnC a b c D g i neg p
      · rw [lab_on f h]; exact Or.inl ⟨_, trivial, rfl⟩
      · rw [lab_off f h]; exact Or.inr ⟨_, ⟨p, h, rfl⟩, rfl⟩
    · rintro (⟨z, -, rfl⟩ | ⟨_, ⟨p, h, rfl⟩, rfl⟩)
      · exact ⟨_, by rw [lab_on f (K.onC z), K.val z]⟩
      · exact ⟨p, lab_off f h⟩
  have : Finite (Quotient (Bs a b c D g i)) := inferInstance
  rw [Nat.card_coe_set_eq, h, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]
  rw [Set.disjoint_left]
  rintro _ ⟨z, -, rfl⟩ ⟨q, -, h⟩
  cases h

end

end ChainsQ.Mix
