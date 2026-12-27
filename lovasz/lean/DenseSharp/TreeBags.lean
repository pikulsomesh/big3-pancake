import Dense.TreeBags
import DenseSharp.TreeLines
import DenseSharp.TreeIface

/-! The bags of a 3-chain with few dirty points and few special vertices, with separate numbers. -/

namespace DenseSharp

set_option linter.unusedSectionVars false

open Dense HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)
  (z₀ : Sp a b c D g i neg l₀ σ)

/-- the points of one cluster -/
noncomputable def Cz (e : Sp a b c D g i neg l₀ σ → G) (z : Sp a b c D g i neg l₀ σ) :
    Finset (G ⧸ D) := Finset.univ.filter fun p => ∃ s, p ∈ cl a b c D g i (nb a b (e z) s : G)

include H xb xc T B

lemma card_Cz (z : Sp a b c D g i neg l₀ σ) : (Cz e z).card ≤ 8 := by
  have h1 : (Cz e z).card ≤ (⋃ s : Bool, cl a b c D g i (nb a b (e z) s : G)).ncard := by
    rw [Cz, ← BagTree.ncard_setOf]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro p ⟨s, h⟩
    exact Set.mem_iUnion.2 ⟨s, h⟩
  have h2 := h1.trans (ncard_iUnion_le' (n := 4) fun s => card_cl H xb xc T B _)
  rwa [Fintype.card_bool] at h2

include K

/-- A line off the dirty points that is not usable contains two points of a cluster. -/
lemma two_cluster {t : ManyNeighbours.Hx a b} (hoff : ∀ q ∈ trh a b D t, q ∉ Xd a b c D g i neg)
    (hu : ¬ Usable (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀) t) :
    ∃ z, ∃ q ∈ Cz e z, ∃ r ∈ Cz e z, q ≠ r ∧ q ∈ trh a b D t ∧ r ∈ trh a b D t := by
  obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
      bag3 K H z₀ q = bag3 K H z₀ r ∧ q ≠ r := by
    by_contra hcon
    push Not at hcon
    exact hu ⟨hoff, hcon⟩
  rcases bag3_eq K H (fun h => hoff q hq (mem_Xd.2 h)) (fun h => hoff r hr (mem_Xd.2 h)) hqr with
    ⟨z, s, s', h2, h3⟩ | h2
  · exact ⟨z, q, Finset.mem_filter.2 ⟨Finset.mem_univ _, s, h2⟩, r,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, s', h3⟩, hne, hq, hr⟩
  · -- an exploded hexagon contains a point of the curve
    exfalso
    obtain ⟨k, j, s, h0, hj, e1, e2⟩ := (cl_eq h2).resolve_left hne.symm
    have h3 : t = hx a b (g k * (c * b) ^ j) := T hne (mem_trh.1 hq) (mem_trh.1 hr)
      (by rw [e1]; exact On.nb H _ _) (by rw [e2]; exact On.nb H _ _)
    refine hoff (g k : G ⧸ D) (mem_trh.2 ?_) (mem_Xd.2 (dirtyP H xb xc T B k))
    rw [h3]; exact onP3 H xb xc B k j

/-- Few lines off the dirty points are not usable. -/
lemma bad_clean {S : ℕ} (cS : Fintype.card (Sp a b c D g i neg l₀ σ) ≤ S) :
    (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xd a b c D g i neg) ∧
      ¬ Usable (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀) t).card ≤ 64 * S := by
  have Γ := geoL H xb xc T
  have h1 : (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xd a b c D g i neg) ∧
      ¬ Usable (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀) t) ⊆
      (Finset.univ : Finset (Sp a b c D g i neg l₀ σ)).biUnion fun z =>
        (Cz e z ×ˢ Cz e z).biUnion fun s =>
          Finset.univ.filter fun t => s.1 ≠ s.2 ∧ s.1 ∈ trh a b D t ∧ s.2 ∈ trh a b D t := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨z, q, hq, r, hr, h⟩ := two_cluster H xb xc T B K z₀ h1 h2
    exact Finset.mem_biUnion.2 ⟨z, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨(q, r),
      Finset.mem_product.2 ⟨hq, hr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul _ _ 64 fun z _ => ?_)).trans ?_)
  · refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 1 fun s _ => ?_)).trans ?_
    · rw [Finset.card_le_one]
      intro t ht t' ht'
      obtain ⟨-, a0, a1, a2⟩ := Finset.mem_filter.1 ht
      obtain ⟨-, -, a3, a4⟩ := Finset.mem_filter.1 ht'
      exact Γ.two a0 a1 a2 a3 a4
    · have h2 := card_Cz H xb xc T B (e := e) z
      rw [Finset.card_product, smul_eq_mul, mul_one]
      exact Nat.mul_le_mul h2 h2
  · rw [Finset.card_univ, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ cS

/-- **The lines and bags of a 3-chain with few dirty points.** `d` bounds the number of dirty points,
`S` the number of special vertices. -/
theorem bagS_curve (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b)) {d S : ℕ}
    (hd : dn a b c D g i neg ≤ d) (cS : Fintype.card (Sp a b c D g i neg l₀ σ) ≤ S)
    (h6 : 1000000 ≤ orderOf (c * b)) (hm : 1000 * d + 800 * S ≤ orderOf (c * b))
    (hrS : 300 * (4 * (d + 1) + 2 * S + 2000) ≤ orderOf (c * b)) :
    BagS (fun t : {t : ManyNeighbours.Hx a b // Usable (trh a b D) (Xd a b c D g i neg)
      (bag3 K H z₀) t} => trh a b D t.1) (Xd a b c D g i neg) (bag3 K H z₀)
      (lo (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀)) (orderOf (c * b))
      (d + 8 * S) (∑ k, i k) (d + 1) S ∧
    (Finset.univ.filter fun t => ¬ Usable (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀) t).card ≤
      (d + 1) * orderOf (c * b) := by
  have Γ := geoL H xb xc T
  have hcX : (Xd a b c D g i neg).card ≤ d := by rw [card_Xd]; exact hd
  obtain ⟨l1, l2⟩ := sum_lo Γ (bad_clean H xb xc T B K z₀ cS)
  have hdm : (Xd a b c D g i neg).card * orderOf (c * b) ≤ d * orderOf (c * b) :=
    Nat.mul_le_mul_right _ hcX
  have er : (d + 1) * orderOf (c * b) = d * orderOf (c * b) + orderOf (c * b) := by ring
  have er2 : 2 * (d + 1) * orderOf (c * b) = 2 * (d * orderOf (c * b)) + 2 * orderOf (c * b) := by
    ring
  refine ⟨?_, by rw [er]; omega⟩
  have cY := card_Yc H xb xc T B (e := e)
  have four := bag_four H xb xc T B K z₀
  -- the clusters
  let nc : Wt a b c D g i neg l₀ σ e → ℕ := fun x => (Finset.univ.filter fun z => wz K H z = x).card
  have hnc : ∑ x, nc x = Fintype.card (Sp a b c D g i neg l₀ σ) := by
    simp only [nc]
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.card_univ]
  let nl : Wt a b c D g i neg l₀ σ e → ℕ := fun x =>
    (Finset.univ.filter fun q : Σ k, Fin (i k) => lbd K z₀ H q = x).card
  have hnl : ∑ x, nl x = ∑ k, i k := by
    simp only [nl]
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.card_univ, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun k _ => Fintype.card_fin _
  have hsz : ∀ x, (bp (Xd a b c D g i neg) (bag3 K H z₀) x).card ≤ 1 + nl x + 3 * nc x ∧
      (bp (Xd a b c D g i neg) (bag3 K H z₀) x).card ≤ 2 + 2 * nc x := by
    intro x
    by_cases hx : ∃ z, wz K H z = x
    · obtain ⟨z, hz⟩ := hx
      have : 0 < nc x := Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩⟩
      have := four x
      omega
    · push Not at hx
      have h1 := bag_small H xb xc T B K z₀ hx
      change _ ≤ 1 + nl x ∧ _ at h1
      omega
  refine toBagS Γ (deg_hx H xb xc) ?_ (ManyNeighbours.cut_hx H hF hD) h6 (by omega) hrS (by omega)
    ?_ (by omega) ?_ four (fun p hp => ?_) (by rw [er2]; omega) ?_ ?_
  · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rwa [BagTree.nbrs_card' H hF hD] at h1
  · refine (Finset.sum_le_card_nsmul _ _ (orderOf (c * b)) fun k _ => ?_).trans ?_
    · have := B.turn k; omega
    · rw [Finset.card_univ, ZMod.card, smul_eq_mul]
  · rintro ⟨⟨_, p, hp, rfl⟩, hA⟩
    refine ⟨p, fun h => hp (mem_Xd.1 h), ?_⟩
    unfold bag3
    rw [dite_eq_right hp, ph_other K H hA]
  · -- lines that are not usable
    set Y := (Xd a b c D g i neg ∪ Yc e).erase p with hY
    have hYc : Y.card ≤ d + 8 * S := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans
        ((Finset.card_union_le _ _).trans ?_)
      omega
    have h1 : (Finset.univ.filter fun t => p ∈ trh a b D t ∧ ¬ Usable (trh a b D)
        (Xd a b c D g i neg) (bag3 K H z₀) t) ⊆
        Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨-, hpt, hu⟩ := Finset.mem_filter.1 ht
      have key : ∀ q ∈ trh a b D t, q ≠ p → q ∈ Xd a b c D g i neg ∪ Yc e →
          t ∈ Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t :=
        fun q hq hqp h => Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hqp, h⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt, hq⟩⟩
      by_cases hx : ∃ q ∈ trh a b D t, q ∈ Xd a b c D g i neg
      · obtain ⟨q, hq, h⟩ := hx
        exact key q hq (fun h' => hp (h' ▸ h)) (Finset.mem_union_left _ h)
      push Not at hx
      have inY : ∀ {q z}, q ∈ Cz e z → q ∈ Xd a b c D g i neg ∪ Yc e := fun {q z} h => by
        obtain ⟨s, h⟩ := (Finset.mem_filter.1 h).2
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, z, s, h⟩)
      obtain ⟨z, q, hq, r, hr, hne, h2, h3⟩ := two_cluster H xb xc T B K z₀ hx hu
      by_cases hqp : q = p
      · exact key r h3 (fun h => hne (hqp.trans h.symm)) (inY hr)
      · exact key q h2 hqp (inY hq)
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ 1 fun q hq => ?_)).trans (by rw [smul_eq_mul]; omega))
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, a3, a4⟩ := Finset.mem_filter.1 ht'
    exact Γ.two (Finset.mem_erase.1 hq).1.symm a1 a2 a3 a4
  · refine (Finset.sum_le_sum (g := fun x => nl x + 3 * nc x) fun x _ => ?_).trans ?_
    · have := (hsz x).1; omega
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnl, hnc]; omega
  · refine (Finset.sum_le_sum (g := fun x => 2 * nc x) fun x _ => ?_).trans ?_
    · have := (hsz x).2; omega
    · rw [← Finset.mul_sum, hnc]; omega

end

end DenseSharp
