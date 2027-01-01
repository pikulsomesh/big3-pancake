import EvenEight.Count
import EvenEight.Local
import EvenSmall.Tree

/-! The tree of hexagons away from the exploded point when there are two cycles over each pair of
neighbours, a point has 8 neighbours, and small sets of points have large cuts. -/

namespace EvenEight

universe u

open Finset HardCase TheoremD Explode ExplodeSharp EvenSmall
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- What the count needs about small sets of points: large cuts, and either at most two common neighbours
or only 12 points. -/
def Small (a b : G) (D : Subgroup G) : Prop :=
  (∀ A : Finset (G ⧸ D), (A.card = 4 → FaceSmall.unit a D * 11 ≤ cr a b D A) ∧
    (5 ≤ A.card → 5 ≤ Aᶜ.card → FaceSmall.unit a D * 12 ≤ cr a b D A)) ∧ (Two a b D ∨ Nat.card (G ⧸ D) = 12)

section
variable (H : Pts a b c D) (hK : BNorm a b D) (hd : (nbrs a D).ncard = 2 * 4)
include H hK

local notation "un" => FaceSmall.unit a D

/-- The points and the vertices of a triple in a set of vertices. -/
lemma card_meet (t : TT a b D) (F : Finset (VV a b D)) :
    (tv t ∩ F).card = (tri a b D t.1 ∩ F.biUnion VV.pts).card := by
  have hmem : ∀ A : VV a b D, A ∈ tv t ↔ ∃ p ∈ tri a b D t.1, p ∈ A.1 := fun A => by simp [tv]
  choose! q hq using fun A (h : A ∈ tv t) => (hmem A).1 h
  refine card_bij (fun A _ => q A) (fun A hA => ?_) (fun A hA B hB h => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_inter.1 hA
    exact mem_inter.2 ⟨(hq A h1).1, mem_biUnion.2 ⟨A, h2, (hq A h1).2⟩⟩
  · refine V_eq H hK (hq A (mem_inter.1 hA).1).2 ?_
    have h' : q A = q B := h
    rw [h']; exact (hq B (mem_inter.1 hB).1).2
  · obtain ⟨h1, h2⟩ := mem_inter.1 hp
    obtain ⟨A, h3, h4⟩ := mem_biUnion.1 h2
    have h5 : A ∈ tv t := (hmem A).2 ⟨p, h1, h4⟩
    exact ⟨A, mem_inter.2 ⟨h5, h3⟩, V_inj H hK t.2 (hq A h5).1 h1 (hq A h5).2 h4⟩

include hd in
/-- The conditions of the abstract theorem. -/
lemma toSysE (hS : Small a b D) (hv : 2 * 4 + 4 ≤ Nat.card (G ⧸ D)) :
    SysE (tv (a := a) (b := b) (D := D)) ww un := by
  obtain ⟨hcut, hT⟩ := hS
  have S := toSysB H hK hd le_rfl hv
  have two : ∀ F : Finset (VV a b D), (univ.filter fun t => (tv t ∩ F).card = 2).card ≤
      (univ.filter fun g => (tri a b D g ∩ F.biUnion VV.pts).card = 2).card := fun F => by
    refine card_le_card_of_injOn TT.fl (fun t ht => ?_) fun _ _ _ _ h => TT.ext h
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [← card_meet H hK]
    exact (mem_filter.1 (mem_coe.1 ht)).2
  have hsum : ∀ F : Finset (VV a b D), (∀ x ∈ F, ww x = 1) → (F.biUnion VV.pts).card = F.card :=
    fun F hF => by rw [card_union_V H hK, sum_congr rfl hF, card_eq_sum_ones]
  -- with 12 points only three vertices are single points
  have three : Nat.card (G ⧸ D) = 12 → ∀ F : Finset (VV a b D), (∀ x ∈ F, ww x = 1) → F.card ≤ 3 := by
    intro h12 F hF
    have h1 := sum_ww H hK
    have h2 := wt_eq S.toSysC univ
    have h3 := S.two'
    have h4 : F.card ≤ ow (ww (a := a) (b := b) (D := D)) univ :=
      card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, hF x hx⟩
    omega
  refine ⟨S, fun A h1 => ?_, fun A h1 h2 => ?_, fun F hF h => ?_, fun F hF h => ?_⟩
  · have h3 := (hcut _).1 ((card_union_V H hK A).trans h1)
    have h4 := cut_V' H hK hd A
    exact h3.trans (h4.trans (le_of_eq (add_comm _ _)))
  · have h3 := (hcut _).2 ((card_union_V H hK A).symm ▸ h1)
      ((Nat.add_le_add_right h2 1).trans (compl_V' H hK A))
    have h4 := cut_V' H hK hd A
    exact h3.trans (h4.trans (le_of_eq (add_comm _ _)))
  · rcases hT with hT | h12
    · exact (two F).trans ((two_in H hK hT _).1 ((hsum F hF).trans h))
    · have := three h12 F hF; omega
  · rcases hT with hT | h12
    · exact (two F).trans ((two_in H hK hT _).2 ((hsum F hF).trans h))
    · have := three h12 F hF; omega

include hd in
/-- The tree on a double cover of the vertices. -/
theorem exists_tree_dbl {π : Cy a b c D → VV a b D} {κ : Cy a b c D → Cy a b c D}
    {kT : TT a b D → TT a b D}
    (E : Dbl (tv (a := a) (b := b) (D := D)) ww (tcy (c := c)) π κ kT) (hT : Small a b D)
    (hv : Even (Nat.card (G ⧸ D))) (hv' : 2 * 4 + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have S := toSysE H hK hd hT hv'
  refine exists_forest E S ?_
  have h1 := sum_ww H hK
  rw [E.card S.w12]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - 1, by omega⟩

end

section
variable (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
include H I xb xc

/-- **The tree**, for `D ∩ aDa` a group of rotations of even order. -/
theorem exists_tree_rot {k : ℕ} (R : Rots a b c D k) (he : Even (orderOf ((c * b) ^ k)))
    (hd : (nbrs a D).ncard = 2 * 4) (hT : Small a b D) (hv : Even (Nat.card (G ⧸ D)))
    (hv' : 2 * 4 + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) :=
  exists_tree_dbl H (bnorm H R) hd (Explode.dbl H I xb xc R he) hT hv hv'

/-- **The tree**, for a central reflection in `D ∩ aDa`. -/
theorem exists_tree_ref {k : ℤ} (R : EvenOverlap.Ref a b c D k)
    (hd : (nbrs a D).ncard = 2 * 4) (hT : Small a b D) (hv : Even (Nat.card (G ⧸ D)))
    (hv' : 2 * 4 + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) :=
  exists_tree_dbl H (R.bnorm H) hd (EvenOverlap.dbl H I R xb xc) hT hv hv'

end

end EvenEight
