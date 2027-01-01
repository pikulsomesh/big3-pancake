import Straight.Three
import EvenEight.Odd
import EvenFour.Main

/-! Trees for a straight walk with two or four hexagons on a point (`STRAIGHT.md`). Put `t = aba`. Then
`(at)³ = 1`, and the points of the straight walk for `a, b, c` are the cosets of `⟨t, c⟩`, that is the points
of the exploded point for `a, t, c`. So the trees for `a, t, c` can be used for `a, b, c`. -/

namespace StraightFour

universe u

open Finset HardCase Straight
open TheoremD (Invs)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- A forest stays a forest when the vertices and the triples are renamed. -/
lemma forest_equiv {V V' T T' : Type u} [Fintype V] [Fintype V'] {τ : T → Finset V}
    {τ' : T' → Finset V'} (e : V ≃ V') (ρ : T ≃ T') (h : ∀ t x, e x ∈ τ' (ρ t) ↔ x ∈ τ t)
    {R : Finset T} (hR : IsForest τ R) :
    IsForest τ' (R.image ρ) ∧ (R.image ρ).card = R.card := by
  have hc := card_image_of_injective R ρ.injective
  refine ⟨?_, hc⟩
  have h1 : ∀ x y, (joinS τ' ((R.image ρ : Finset T') : Set T')) (e x) (e y) ↔ (joinS τ (R : Set T)) x y := by
    intro x y
    constructor
    · intro hxy
      have h2 : ∀ u v, (joinS τ' ((R.image ρ : Finset T') : Set T')) u v →
          (joinS τ (R : Set T)) (e.symm u) (e.symm v) := by
        intro u v huv
        induction huv with
        | rel u v huv =>
          obtain ⟨t, ht, hu, hv⟩ := huv
          obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 ht)
          refine Relation.EqvGen.rel _ _ ⟨s, mem_coe.2 hs, ?_, ?_⟩
          · rw [← h, e.apply_symm_apply]; exact hu
          · rw [← h, e.apply_symm_apply]; exact hv
        | refl u => exact Relation.EqvGen.refl _
        | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      simpa using h2 _ _ hxy
    · intro hxy
      induction hxy with
      | rel u v huv =>
        obtain ⟨t, ht, hu, hv⟩ := huv
        exact Relation.EqvGen.rel _ _ ⟨ρ t, mem_coe.2 (mem_image_of_mem _ (mem_coe.1 ht)),
          (h t u).2 hu, (h t v).2 hv⟩
      | refl u => exact Relation.EqvGen.refl _
      | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have h2 : classes (joinS τ' ((R.image ρ : Finset T') : Set T')) = classes (joinS τ (R : Set T)) :=
    (Nat.card_congr (Quotient.congr e fun x y => (h1 x y).symm)).symm
  rw [IsForest, hc, h2, ← Nat.card_congr e]
  exact hR

variable {G : Type u} [Group G] {a b c : G}

/-- The three involutions `a, aba, c`. -/
lemma invs_t (I : Invs a b c) (h3 : a * b * a = b * a * b) (hne : a * b * a ≠ c) :
    Invs a (a * b * a) c ∧ a * (a * b * a) * a = a * b * a * a * (a * b * a) ∧
      a * (a * b * a) * a = b := by
  have e1 : a * (a * b * a) * a = b := by
    calc _ = a * a * b * (a * a) := by simp only [mul_assoc]
      _ = b := by rw [I.a2, one_mul, mul_one]
  have e2 : a * b * a * (a * b * a) = 1 := by
    calc _ = a * (b * (a * a) * b) * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, I.b2, mul_one, I.a2]
  have e3 : a * b * a * a * (a * b * a) = b := by
    calc a * b * a * a * (a * b * a) = a * b * (a * a) * (a * b * a) := by simp only [mul_assoc]
      _ = a * (b * a * b) * a := by rw [I.a2, mul_one]; simp only [mul_assoc]
      _ = a * (a * b * a) * a := by rw [h3]
      _ = b := e1
  have h1 : a * b * a ≠ 1 := fun h => I.b1 (by rw [← e1, h, mul_one, I.a2])
  have h2 : a ≠ a * b * a := fun h => I.ab (by
    have := e1; rw [← h, I.a2, one_mul] at this; exact this)
  refine ⟨⟨I.a2, e2, I.c2, I.a1, h1, I.c1, h2, I.ac, hne⟩, e1.trans e3.symm, e1⟩

section
variable (I : Invs a b c) (h3 : a * b * a = b * a * b) {D : Subgroup G} (ht : a * b * a ∈ D)
include I h3 ht

lemma mk_third (x : G) : ((x * (a * b * a) * a : G) : G ⧸ D) = ((x * b : G) : G ⧸ D) := by
  refine QuotientGroup.eq.2 ?_
  have e : x * (a * b * a) * a = x * (a * b) := by
    calc _ = x * (a * b * (a * a)) := by simp only [mul_assoc]
      _ = _ := by rw [I.a2, mul_one]
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have e' : (x * (a * b) )⁻¹ * (x * b) = a * b * a := by
    rw [h3]; simp only [mul_inv_rev, ia, ib]; group
  rw [e, e']; exact ht

lemma tri_eq (x : G) : HardCase.tri a (a * b * a) D x =
    Straight.tri (hexes3 I h3) (fun x => (x : G ⧸ D)) x := by
  ext p
  simp only [HardCase.tri, Straight.tri, mem_insert, mem_singleton, mk_third I h3 ht]
  rfl

lemma pr_iff (p q : G ⧸ D) : Explode.Pr a (a * b * a) D p q ↔
    Straight.Pr (hexes3 I h3) (fun x => (x : G ⧸ D)) ((1 : G) : G ⧸ D) p q := by
  refine exists_congr fun x => and_congr ?_ (and_congr Iff.rfl ?_)
  · change _ ↔ (x : G ⧸ D) = ((1 : G) : G ⧸ D)
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
  · rw [mk_third I h3 ht]; rfl

/-- **The trees for `a, aba, c` are trees of free hexagons for `a, b, c`.** -/
theorem tree_transfer [Fintype G]
    (h : ∃ S : Finset (Explode.TT a (a * b * a) D), IsForest Explode.tv S ∧
      2 * S.card + 1 = Fintype.card (Explode.VV a (a * b * a) D)) :
    ∃ S : Finset (Straight.TT (hexes3 I h3) (fun x => (x : G ⧸ D)) ((1 : G) : G ⧸ D)),
      IsForest Straight.tv S ∧ 2 * S.card + 1 =
        Fintype.card (Straight.VV (hexes3 I h3) (fun x => (x : G ⧸ D)) ((1 : G) : G ⧸ D)) := by
  obtain ⟨S, hS, hc⟩ := h
  have hcls : ∀ p, Explode.cls a (a * b * a) D p =
      Straight.cls (hexes3 I h3) (fun x => (x : G ⧸ D)) ((1 : G) : G ⧸ D) p := fun p => by
    ext q; rw [Explode.mem_cls, Straight.mem_cls, pr_iff I h3 ht]
  let e : Explode.VV a (a * b * a) D ≃
      Straight.VV (hexes3 I h3) (fun x => (x : G ⧸ D)) ((1 : G) : G ⧸ D) :=
    { toFun := fun A => ⟨A.1, by obtain ⟨p, h1, h2⟩ := A.2; exact ⟨p, h1, h2.trans (hcls p)⟩⟩
      invFun := fun A => ⟨A.1, by obtain ⟨p, h1, h2⟩ := A.2; exact ⟨p, h1, h2.trans (hcls p).symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ρ : Explode.TT a (a * b * a) D ≃
      Straight.TT (hexes3 I h3) (fun x => (x : G ⧸ D)) ((1 : G) : G ⧸ D) :=
    { toFun := fun t => ⟨t.1, by rw [← tri_eq I h3 ht]; exact t.2⟩
      invFun := fun t => ⟨t.1, by rw [tri_eq I h3 ht]; exact t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hm : ∀ t x, e x ∈ Straight.tv (ρ t) ↔ x ∈ Explode.tv t := fun t x => by
    simp only [Straight.tv, Explode.tv, mem_filter, mem_univ, true_and]
    exact exists_congr fun p => and_congr (by rw [tri_eq I h3 ht]; exact Iff.rfl) Iff.rfl
  obtain ⟨h1, h2⟩ := forest_equiv e ρ hm hS
  exact ⟨S.image ρ, h1, by rw [h2, hc, Fintype.card_congr e]⟩

end

section
variable [Fintype G] {t : G} {D : Subgroup G}

/-- The tree for eight neighbours, from `EvenEight`. -/
lemma tree_eight (H : Pts a t c D) (I : Invs a t c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xt : χ t = -1) (xc : χ c = -1) (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (t * c))
    (hn8 : (nbrs a D).ncard = 2 * 4) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (Explode.TT a t D), IsForest Explode.tv S ∧
      2 * S.card + 1 = Fintype.card (Explode.VV a t D) := by
  have hfar1 := FewOuter.points_le I (H.D_eq ▸ hrot)
  rw [← H.D_eq] at hfar1
  have hfar2 := FewOuter.nbrs_add_far (a := a) (D := D)
  obtain ⟨k, R, -⟩ := Explode.exists_rots H hrot
  have hK := Explode.bnorm H R
  have hv' : 2 * 4 + 4 ≤ Nat.card (G ⧸ D) := by
    obtain ⟨j, hj⟩ := hv
    by_contra h
    have h4 : FewOuter.far a D ≤ 2 := by omega
    obtain ⟨t, ht⟩ := EvenEight.three_dvd_points H I xa xt xc hrot hn8
    generalize FewOuter.far a D = f at *
    interval_cases f <;> omega
  have hS : EvenEight.Small a t D := by
    by_cases h12 : Nat.card (G ⧸ D) = 12
    · exact ⟨EvenEight.cr_twelve H I xa xt xc hrot h12 hn8, Or.inr h12⟩
    · have hT := EvenEight.two_of_points H I xa xt xc hrot (by omega) hn8
      exact ⟨EvenEight.cr_points H hK hn8 hT, Or.inl hT⟩
  have hoddV : Odd (Fintype.card (Explode.VV a t D)) := by
    have := Explode.card_V H hK hn8
    obtain ⟨j, hj⟩ := hv
    exact ⟨j - 3, by omega⟩
  exact EvenEight.exists_forestO (EvenEight.toSysE H hK hn8 hS hv') hoddV

/-- The tree for four neighbours, from `EvenFour`. -/
lemma tree_four (H : Pts a t c D) (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (t * c))
    (h2 : a * (c * t) ^ 2 * a ∈ D) (hn4 : (nbrs a D).ncard = 4) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (Explode.TT a t D), IsForest Explode.tv S ∧
      2 * S.card + 1 = Fintype.card (Explode.VV a t D) := by
  obtain ⟨k, R, -⟩ := Explode.exists_rots H hrot
  have hK := Explode.bnorm H R
  exact EvenFour.tree_odd ⟨H, hK, EvenFour.turn_of_rot2 H hK h2, hn4⟩ hv

end

end StraightFour
