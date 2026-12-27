import ManyNeighbours.Group
import ChainsQ.Lines

/-! The bags of a closed chain of 4 hexagons (`ManyNeighbours.Group`), with more bags of 3 points. -/

namespace ChainsQ

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ManyNeighbours
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

section
variable {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (hZ : Fintype.card Z ≤ 2)
  (K : Clu a b c D g i neg f e)

include H xb xc T B hZ K

/-- **The bags of the curve satisfy the hypotheses of the tree theorem.** -/
theorem bags (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 1000000 ≤ orderOf (c * b)) {k₀ k₁ : ZMod 4} (hkk : k₀ ≠ k₁)
    (hk : ∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁)
    (h2 : ∑ k, i k ≤ 2 * orderOf (c * b))
    (h3 : 1000 * (i k₀ + i k₁ + 4) ≤ 688 * orderOf (c * b)) :
    Bags (fun t : {t : Hx a b // Usable (trh a b D) (Xf a b c D g i neg e)
      (bagOf a b c D g i neg f e) t} => trh a b D t.1) (Xf a b c D g i neg e)
      (bagOf a b c D g i neg f e) (orderOf (c * b)) := by
  have cX : (Xf a b c D g i neg e).card ≤ 16 := by
    rw [Xf, ← Set.ncard_eq_toFinset_card (X0 a b c D g i neg e)]; exact card_X0 H xb xc T B hZ
  have hsz := bag_size H xb xc T B K hk
  have s1 : ∑ x, clb a b c D g i neg f e x ≤ 4 := by rw [sum_clb]; omega
  have G0 := geo H xb xc T
  have hmem : ∀ q, tp a b D e q ∉ X0 a b c D g i neg e := by
    rintro q (h | ⟨q', h1, h2⟩)
    · exact K.off q h
    · exact h2 (by rw [K.sep _ _ h1])
  refine toBags G0 hm (deg_hx H xb xc) ?_ (cut_hx H hF hD) cX ?_ (fun x => ?_) (fun p hp => ?_)
    ?_ ?_ ?_
  · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rwa [BagTree.nbrs_card' H hF hD] at h1
  · -- every bag has a point
    rintro ⟨_, p, rfl⟩
    simp only [mem_Xf]
    by_cases hp : p ∈ X0 a b c D g i neg e
    · rcases hp with hp | ⟨q, h1, -⟩
      · refine ⟨tp a b D e (f p, true), hmem _, Subtype.ext ?_⟩
        simp only [bagOf]
        rw [lab_off f (K.off _), con_true K, ShortChains.lab_on f hp]
        rfl
      · refine ⟨tp a b D e q, hmem _, Subtype.ext ?_⟩
        simp only [bagOf]
        by_cases h2 : OnC a b c D g i neg p
        · exfalso
          rcases (bs_iff H xb xc T B).1 h1 with h3 | h3 | ⟨r, h3, -⟩
          · exact K.off q (h3 ▸ h2)
          · exact Bnd.off H xb xc T B h3 h2
          · exact Bnd.off H xb xc T B h3 h2
        · rw [lab_off f (K.off _), lab_off f h2]
          congr 2
          exact (Quotient.sound h1).symm
    · exact ⟨p, hp, rfl⟩
  · rcases hsz x with h | ⟨-, -, h⟩
    · exact h.trans ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans s1)
    · omega
  · -- lines that are not usable
    set Y := (Xf a b c D g i neg e ∪ (Finset.univ.image (tp a b D e))).erase p with hY
    have hYc : Y.card ≤ 20 := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ((Finset.card_union_le _ _).trans ?_)
      have := (Finset.card_image_le (s := (Finset.univ : Finset (Z × Bool))) (f := tp a b D e))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at this
      omega
    have h1 : (Finset.univ.filter fun t => p ∈ trh a b D t ∧ ¬ Usable (trh a b D)
        (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) t) ⊆
        Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨-, hpt, hu⟩ := Finset.mem_filter.1 ht
      have key : ∀ q ∈ trh a b D t, q ≠ p → (q ∈ Xf a b c D g i neg e ∨ q ∈ Set.range (tp a b D e)) →
          t ∈ Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
        intro q hq hqp h
        refine Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hqp, Finset.mem_union.2 (h.imp id ?_)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt, hq⟩⟩
        rintro ⟨r, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      by_cases hx : ∃ q ∈ trh a b D t, q ∈ Xf a b c D g i neg e
      · obtain ⟨q, hq, h⟩ := hx
        exact key q hq (fun h' => hp (h' ▸ h)) (Or.inl h)
      push Not at hx
      have hxn := hx
      clear hx
      obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
          bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e r ∧ q ≠ r := by
        by_contra hcon
        push Not at hcon
        exact hu ⟨hxn, hcon⟩
      rcases bag_eq K (fun h => hxn q hq (mem_Xf.2 h)) (fun h => hxn r hr (mem_Xf.2 h)) hqr with
        ⟨h2, h3⟩ | h2
      · by_cases hqp : q = p
        · exact key r hr (fun h => hne (hqp.trans h.symm)) (Or.inr h3)
        · exact key q hq hqp (Or.inr h2)
      · -- an exploded hexagon contains a point of the curve
        exfalso
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
        refine sep H xb xc T B (e := x) (fun k j h0 hj h4 => ?_) hne (mem_trh.1 hq) (mem_trh.1 hr) h2
        refine hxn (g k : G ⧸ D) (mem_trh.2 ?_) (mem_Xf.2 (Or.inl (Or.inl ⟨k, rfl⟩)))
        change On a b D _ (hx a b x)
        rw [h4]; exact onP H xb xc B k j
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ 1 fun q hq => ?_)).trans (by rw [smul_eq_mul]; omega))
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, a3, a4⟩ := Finset.mem_filter.1 ht'
    exact G0.two (Finset.mem_erase.1 hq).1.symm a1 a2 a3 a4
  · have h4 := sum_nbd (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f)
      (e := e) Finset.univ
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      ((Finset.sum_add_distrib (f := fun x => nbd a b c D g i neg f e Finset.univ x)
        (g := fun x => clb a b c D g i neg f e x)).trans_le (Nat.add_le_add (h4.trans_le h2) s1))
    rcases hsz x with h | ⟨h, -, -⟩ <;> omega
  · have h4 := sum_nbd (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f)
      (e := e) {k₀, k₁}
    rw [Finset.sum_pair hkk] at h4
    refine le_trans (Nat.mul_le_mul_left 1000 ?_) h3
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      ((Finset.sum_add_distrib (f := fun x => nbd a b c D g i neg f e {k₀, k₁} x)
        (g := fun x => clb a b c D g i neg f e x)).trans_le (Nat.add_le_add h4.le s1))
    rcases hsz x with h | ⟨-, h, -⟩ <;> omega
  · refine le_trans (Finset.sum_le_sum fun x _ => ?_) s1
    rcases hsz x with h | ⟨-, -, h⟩ <;> omega

end

end ChainsQ
