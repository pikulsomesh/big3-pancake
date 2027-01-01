import EvenFour.System
import EvenSmall.Tree

/-! The tree for the cycles after a point with four neighbours is exploded. -/

namespace EvenFour

universe u

open Finset HardCase TheoremD PathTheorem Explode VertexLink
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- A forest for some of the triples. -/
lemma forest_map {V T T' : Type u} [Fintype V] {τ : T → Finset V} {τ' : T' → Finset V} (ρ : T' → T)
    (hρ : Function.Injective ρ) (h : ∀ t, τ' t = τ (ρ t)) {R : Finset T'} (hR : IsForest τ' R) :
    IsForest τ (R.image ρ) ∧ (R.image ρ).card = R.card := by
  have hc := card_image_of_injective R hρ
  refine ⟨?_, hc⟩
  have e : joinS τ ((R.image ρ : Finset T) : Set T) = joinS τ' (R : Set T') := by
    unfold joinS
    congr 1
    funext x y
    refine propext ⟨?_, ?_⟩
    · rintro ⟨t, ht, h1⟩
      obtain ⟨t', ht', rfl⟩ := mem_image.1 (mem_coe.1 ht)
      exact ⟨t', mem_coe.2 ht', by rwa [h]⟩
    · rintro ⟨t, ht, h1⟩
      exact ⟨ρ t, mem_coe.2 (mem_image_of_mem _ ht), by rwa [← h]⟩
  rw [IsForest, hc, e]; exact hR

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

variable (H : Four a b c D)
include H

/-- the vertex of a point -/
noncomputable def vx (p : G ⧸ D) : VV a b D :=
  if h : p ≠ ((1 : G) : G ⧸ D) then vt h else vt (H.ne1 1).symm

lemma vx_iff {p : G ⧸ D} {A : VV a b D} : p ∈ A.1 ↔ p ≠ ((1 : G) : G ⧸ D) ∧ vx H p = A := by
  constructor
  · intro h
    have h1 := (mem_V H.toPts H.nrm h).1
    refine ⟨h1, ?_⟩
    rw [vx, dif_pos h1]; exact V_eq H.toPts H.nrm (mem_vt h1) h
  · rintro ⟨h1, rfl⟩
    rw [vx, dif_pos h1]; exact mem_vt h1

lemma tv_vx (t : TT a b D) : tv t = (tri a b D t.1).image (vx H) := by
  ext A
  simp only [tv, mem_filter, mem_univ, true_and, mem_image, vx_iff H]
  exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1, h2.2⟩, fun ⟨p, h1, h2⟩ => ⟨p, h1, fun h => t.2 (h ▸ h1), h2⟩⟩

/-- a flag of a hexagon -/
lemma T0_flag (t : T0 a b D) : ∃ s : TT a b D, tri a b D s.1 = t.1.1 := by
  obtain ⟨⟨f, g, rfl⟩, h⟩ := t
  exact ⟨⟨g, h⟩, rfl⟩

lemma deg22 : (nbrs a D).ncard = 2 * 2 := H.deg4

/-- **The tree for `|D ∩ aDa|` odd.** -/
theorem tree_odd (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TT a b D), IsForest tv S ∧ 2 * S.card + 1 = Fintype.card (VV a b D) := by
  choose ρ hρ using T0_flag H
  have hσ : ∀ t, tv (ρ t) = t.1.1.image (vx H) := fun t => by rw [tv_vx H, hρ]
  have S := sys_of H (σ := fun t => tv (ρ t)) (vx H) hσ (fun t => tv_card H.toPts H.nrm _) (fun A => by
    obtain ⟨p, hp⟩ := V_nonempty H.toPts H.nrm A
    exact ⟨p, (vx_iff H).1 hp⟩) fun p q hp hq h hne => by
      have h1 : q ∈ (vx H p).1 := (vx_iff H).2 ⟨hq, h.symm⟩
      have h2 : p ∈ (vx H p).1 := (vx_iff H).2 ⟨hp, rfl⟩
      rw [(mem_V H.toPts H.nrm h2).2] at h1
      exact (mem_cls.1 h1).resolve_left hne.symm
  have hodd : Odd (Fintype.card (VV a b D)) := by
    have := card_V H.toPts H.nrm (deg22 H)
    obtain ⟨j, hj⟩ := hv
    exact ⟨j - 2, by omega⟩
  obtain ⟨R, hR, hc⟩ := S.exists_forest hodd
  have hinj : Function.Injective ρ := fun t t' h =>
    Subtype.ext (Subtype.ext (by rw [← hρ t, ← hρ t', h]))
  obtain ⟨h1, h2⟩ := forest_map (τ := tv (a := a) (b := b) (D := D)) ρ hinj (fun _ => rfl) hR
  exact ⟨_, h1, by rw [h2]; exact hc⟩

/-- A hexagon that does not meet `P` has only one neighbour of `P`, if there are at least eight points. -/
lemma one_nbr (hv : 8 ≤ Nat.card (G ⧸ D)) (t : T0 a b D) {p q p' q' : G ⧸ D} (hp : p ∈ t.1.1) (hq : q ∈ t.1.1)
    (h1 : Pr a b D p p') (h2 : Pr a b D q q') : p = q := by
  by_contra hne
  obtain ⟨g, hg⟩ := h1.exTri H.toPts
  obtain ⟨g', hg'⟩ := h2.exTri H.toPts
  have o1 : ((1 : G) : G ⧸ D) ∈ (fc a b D g).1 := by change _ ∈ tri a b D g; rw [hg]; simp
  have o2 : ((1 : G) : G ⧸ D) ∈ (fc a b D g').1 := by change _ ∈ tri a b D g'; rw [hg']; simp
  have p1 : p ∈ (fc a b D g).1 := by change _ ∈ tri a b D g; rw [hg]; simp
  have q1 : q ∈ (fc a b D g').1 := by change _ ∈ tri a b D g'; rw [hg']; simp
  have n1 : t.1 ≠ fc a b D g := fun h => t.2 (h ▸ o1)
  have n2 : t.1 ≠ fc a b D g' := fun h => t.2 (h ▸ o2)
  have n3 : fc a b D g ≠ fc a b D g' := fun h => by
    have hq' : q ∈ (fc a b D g).1 := h ▸ q1
    obtain ⟨⟨f, e, rfl⟩, ho⟩ := t
    exact n1 (Subtype.ext (tri_unique H.toPts H.nrm hne hp hq p1 hq'))
  have e1 : Ed a b D t.1 (fc a b D g) := ⟨n1, p, hp, p1⟩
  have e2 : Ed a b D t.1 (fc a b D g') := ⟨n2, q, hq, q1⟩
  have e3 : Ed a b D (fc a b D g) (fc a b D g') := ⟨n3, _, o1, o2⟩
  let R : Finset (Fc a b D) := {t.1, fc a b D g, fc a b D g'}
  have hR : R.card = 3 := card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩
  have hc : 2 ≤ Rᶜ.card := by
    have h3 := card_T0 H
    have h4 : Fintype.card (T0 a b D) + 2 ≤ Fintype.card (Fc a b D) := by
      have h5 : (univ.image (T0.pr (a := a) (b := b) (D := D))) ⊆ univ \ {fc a b D g, fc a b D g'} := by
        intro f hf
        obtain ⟨s, -, rfl⟩ := mem_image.1 hf
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
        exact ⟨fun h => s.2 (show _ ∈ s.pr.1 from h ▸ o1), fun h => s.2 (show _ ∈ s.pr.1 from h ▸ o2)⟩
      have h6 := card_le_card h5
      rw [card_image_of_injective _ T0.pr_inj, card_sdiff_of_subset (subset_univ _), card_pair n3, card_univ,
        card_univ] at h6
      have : 2 ≤ Fintype.card (Fc a b D) := by
        rw [← card_pair n3]; exact card_le_univ _
      omega
    have h5 := card_add_card_compl R
    omega
  have h4 := (cubic H).cut_four R (by omega) hc
  have h5 := (cubic H).out_add_ins R
  have two : ∀ f f' f'' : Fc a b D, f' ∈ R → f'' ∈ R → f' ≠ f'' → Ed a b D f f' → Ed a b D f f'' →
      2 ≤ (nb (Ed a b D) f ∩ R).card := fun f f' f'' m1 m2 hne h h' => by
    rw [← card_pair hne]
    refine card_le_card fun x hx => ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.2 ⟨mem_nb.2 h, m1⟩
    · exact mem_inter.2 ⟨mem_nb.2 h', m2⟩
  have m1 : t.1 ∈ R := by simp [R]
  have m2 : fc a b D g ∈ R := by simp [R]
  have m3 : fc a b D g' ∈ R := by simp [R]
  have h6 : ∑ _f ∈ R, 2 ≤ ins (Ed a b D) R := by
    refine sum_le_sum fun f hf => ?_
    simp only [R, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact two _ _ _ m2 m3 n3 e1 e2
    · exact two _ _ _ m1 m3 n2 (ed_symm H _ _ e1) e3
    · exact two _ _ _ m1 m2 n1 (ed_symm H _ _ e2) (ed_symm H _ _ e3)
  rw [sum_const, hR, smul_eq_mul] at h6
  rw [hR] at h5
  omega

variable {π : Cy a b c D → VV a b D} {κ : Cy a b c D → Cy a b c D} {kT : TT a b D → TT a b D}

/-- **The tree for `|D ∩ aDa|` even.** -/
theorem tree_even (E : Dbl (tv (a := a) (b := b) (D := D)) ww (tcy (c := c)) π κ kT)
    (hk : ∀ t, tri a b D (kT t).1 = tri a b D t.1) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have hw : ∀ A : VV a b D, ww A = 1 ∨ ww A = 2 := fun A =>
    (V_cases H.toPts H.nrm A).imp (·.1) (·.1)
  have h3 : ∀ t, (tcy (c := c) t).card = 3 := E.card3 (tv_card H.toPts H.nrm)
  have hcard : Fintype.card (Cy a b c D) + 1 = Nat.card (G ⧸ D) := by
    rw [E.card hw]; exact sum_ww H.toPts H.nrm
  have hV := card_V H.toPts H.nrm (deg22 H)
  have hT := card_T0 H
  have hv6 : 6 ≤ Nat.card (G ⧸ D) := by
    obtain ⟨j, hj⟩ := hv
    have h1 : ((1 : G) : G ⧸ D) ∉ nbrs a D := by
      rintro ⟨x, hx, h⟩
      exact H.ne1 x (by rw [← h]; exact mk_one H.toPts hx)
    have h2 := Set.ncard_insert_of_notMem h1 (Set.toFinite _)
    have h3 : (insert ((1 : G) : G ⧸ D) (nbrs a D)).ncard ≤ Nat.card (G ⧸ D) := Set.ncard_le_card _
    rw [h2, H.deg4] at h3
    omega
  rcases (by obtain ⟨j, hj⟩ := hv; omega : Nat.card (G ⧸ D) = 6 ∨ 8 ≤ Nat.card (G ⧸ D)) with h6 | h8
  · -- six points
    obtain ⟨t0⟩ : Nonempty (T0 a b D) := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨t, -⟩ := T0_flag H t0
    have huniv : tv t = univ := eq_univ_of_card _ (by rw [tv_card H.toPts H.nrm]; omega)
    have hall : ∀ C : Cy a b c D, ∃ x ∈ tcy (c := c) t, C = x ∨ C = κ x := fun C => by
      have h1 : π C ∈ tv t := by rw [huniv]; exact mem_univ _
      rw [E.im] at h1
      obtain ⟨x, hx, h2⟩ := mem_image.1 h1
      refine ⟨x, hx, ?_⟩
      rcases hw (π x) with h | h
      · exact Or.inl (E.one x C h h2)
      · exact (E.two x C h h2).2
    -- the vertex that is one point
    obtain ⟨A, hA⟩ : ∃ A : VV a b D, ww A = 1 := by
      by_contra hcon
      push Not at hcon
      have h1 := sum_ww H.toPts H.nrm
      have h2 : ∑ A : VV a b D, ww A = ∑ _A : VV a b D, 2 :=
        sum_congr rfl fun A _ => (hw A).resolve_left (hcon A)
      rw [h2, sum_const, card_univ, smul_eq_mul] at h1
      omega
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ tcy (c := c) t, π x = A := by
      have h1 : A ∈ tv t := by rw [huniv]; exact mem_univ _
      rw [E.im] at h1
      obtain ⟨x, hx, h2⟩ := mem_image.1 h1
      exact ⟨x, hx, h2⟩
    have hxk : κ x = x := E.one x (κ x) hA (E.pk x).symm
    have hne : t ≠ kT t := by
      intro h
      obtain ⟨B, hB⟩ : ∃ B : VV a b D, ww B = 2 := by
        by_contra hcon
        push Not at hcon
        have h1 := sum_ww H.toPts H.nrm
        have h2 : ∑ A : VV a b D, ww A = ∑ _A : VV a b D, 1 :=
          sum_congr rfl fun A _ => (hw A).resolve_right (hcon A)
        rw [h2, sum_const, card_univ, smul_eq_mul] at h1
        omega
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ tcy (c := c) t, π y = B := by
        have h1 : B ∈ tv t := by rw [huniv]; exact mem_univ _
        rw [E.im] at h1
        obtain ⟨x, hx, h2⟩ := mem_image.1 h1
        exact ⟨x, hx, h2⟩
      have h1 : κ y ∈ tcy (c := c) t := by rw [h, E.tk]; exact mem_image_of_mem _ hy
      have h2 : ((tcy (c := c) t).image π).card = (tcy (c := c) t).card := by
        rw [← E.im, tv_card H.toPts H.nrm, h3]
      exact (E.two y (κ y) hB (E.pk y).symm).1 (card_image_iff.1 h2 (mem_coe.2 h1) (mem_coe.2 hy) (E.pk y))
    have hS : ({t, kT t} : Finset (TT a b D)).card = 2 := card_pair hne
    refine ⟨{t, kT t}, ?_, by rw [hS]; omega⟩
    have hjoin : ∀ C, (joinS (tcy (a := a) (b := b) (c := c) (D := D))
        (({t, kT t} : Finset (TT a b D)) : Set (TT a b D))) x C := fun C => by
      obtain ⟨y, hy, rfl | rfl⟩ := hall C
      · exact Relation.EqvGen.rel _ _ ⟨t, by simp, hx, hy⟩
      · refine Relation.EqvGen.rel _ _ ⟨kT t, by simp, ?_, ?_⟩
        · rw [E.tk]; exact mem_image.2 ⟨x, hx, hxk⟩
        · rw [E.tk]; exact mem_image_of_mem _ hy
    have h1 : classes (joinS (tcy (a := a) (b := b) (c := c) (D := D))
        (({t, kT t} : Finset (TT a b D)) : Set (TT a b D))) = 1 := by
      rw [classes, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun p q => Quotient.inductionOn₂' p q fun p q =>
        Quotient.sound' (Setoid.trans' _ (Setoid.symm' _ (hjoin p)) (hjoin q))⟩, ⟨Quotient.mk'' x⟩⟩
    rw [IsForest, h1, hS, Nat.card_eq_fintype_card]; omega
  · -- at least eight points
    choose C hC using E.surj
    choose s hs using V_nonempty H.toPts H.nrm
    let χ : G ⧸ D → Cy a b c D := fun p => if p = s (vx H p) then C (vx H p) else κ (C (vx H p))
    have hπ : ∀ p, π (χ p) = vx H p := fun p => by
      simp only [χ]; split_ifs
      · exact hC _
      · rw [E.pk, hC]
    have hinj : ∀ p q, p ≠ ((1 : G) : G ⧸ D) → q ≠ ((1 : G) : G ⧸ D) → χ p = χ q → p = q := by
      intro p q hp hq h
      have hA : vx H p = vx H q := by rw [← hπ, ← hπ, h]
      have mp : p ∈ (vx H p).1 := (vx_iff H).2 ⟨hp, rfl⟩
      have mq : q ∈ (vx H p).1 := (vx_iff H).2 ⟨hq, hA.symm⟩
      have ms := hs (vx H p)
      simp only [χ, ← hA] at h
      by_contra hne
      have h2 : ww (vx H p) = 2 := (hw _).resolve_left fun h1 => by
        have := card_le_one.1 (show (vx H p).1.card ≤ 1 from h1.le) p mp q mq
        exact hne this
      have h2' : ww (π (C (vx H p))) = 2 := by rw [hC]; exact h2
      have hk := (E.two _ (κ (C (vx H p))) h2' (E.pk _).symm).1
      by_cases i1 : p = s (vx H p) <;> by_cases i2 : q = s (vx H p)
      · exact hne (i1.trans i2.symm)
      · rw [ite_eq_left i1, ite_eq_right i2] at h; exact hk h.symm
      · rw [ite_eq_right i1, ite_eq_left i2] at h; exact hk h
      · have h4 : ({p, q, s (vx H p)} : Finset (G ⧸ D)).card = 3 :=
          card_eq_three.2 ⟨_, _, _, hne, i1, i2, rfl⟩
        have h5 : ({p, q, s (vx H p)} : Finset (G ⧸ D)) ⊆ (vx H p).1 := by
          intro r hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl <;> assumption
        have h6 := card_le_card h5
        have : (vx H p).1.card = 2 := h2
        omega
    -- a flag of every hexagon with the right cycles
    have hflag : ∀ t : T0 a b D, ∃ r : TT a b D, tri a b D r.1 = t.1.1 ∧ tcy (c := c) r = t.1.1.image χ := by
      intro t
      have ne1 : ∀ p ∈ t.1.1, p ≠ ((1 : G) : G ⧸ D) := fun p hp h => t.2 (h ▸ hp)
      have htc : t.1.1.card = 3 := by obtain ⟨⟨f, g, rfl⟩, h⟩ := t; exact H.tri_card g
      have good : ∀ r : TT a b D, (∀ p ∈ t.1.1, χ p ∈ tcy (c := c) r) → tcy (c := c) r = t.1.1.image χ := by
        intro r h
        symm
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact h p hp
        · rw [h3, card_image_of_injOn fun p hp q hq h => hinj p q (ne1 p hp) (ne1 q hq) h, htc]
      have ovr : ∀ r : TT a b D, tri a b D r.1 = t.1.1 → ∀ p ∈ t.1.1, ∃ x ∈ tcy (c := c) r, π x = vx H p := by
        intro r hr p hp
        have h1 : vx H p ∈ tv r := by rw [tv_vx H, hr]; exact mem_image_of_mem _ hp
        rw [E.im] at h1
        obtain ⟨x, hx, h2⟩ := mem_image.1 h1
        exact ⟨x, hx, h2⟩
      have single : ∀ r : TT a b D, tri a b D r.1 = t.1.1 → ∀ p ∈ t.1.1, (¬ ∃ q, Pr a b D p q) →
          χ p ∈ tcy (c := c) r := by
        intro r hr p hp hn
        obtain ⟨x, hx, h1⟩ := ovr r hr p hp
        have h2 : ww (π x) = 1 := by
          rw [h1]
          refine ((V_cases H.toPts H.nrm (vx H p)).resolve_right fun h => ?_).1
          exact hn (h.2 p ((vx_iff H).2 ⟨ne1 p hp, rfl⟩))
        rwa [E.one x (χ p) h2 (by rw [h1, hπ])]
      obtain ⟨r, hr⟩ := T0_flag H t
      by_cases hn : ∃ p ∈ t.1.1, ∃ q, Pr a b D p q
      · obtain ⟨p, hp, q, hpq⟩ := hn
        have others : ∀ r : TT a b D, tri a b D r.1 = t.1.1 → χ p ∈ tcy (c := c) r →
            ∀ p' ∈ t.1.1, χ p' ∈ tcy (c := c) r := fun r hr h p' hp' => by
          by_cases h' : ∃ q, Pr a b D p' q
          · obtain ⟨q', h'⟩ := h'
            rwa [one_nbr H h8 t hp' hp h' hpq]
          · exact single r hr p' hp' h'
        obtain ⟨x, hx, h1⟩ := ovr r hr p hp
        have h2 : ww (π x) = 2 := by
          rw [h1]
          refine ((V_cases H.toPts H.nrm (vx H p)).resolve_left fun h => ?_).1
          exact h.2 p ((vx_iff H).2 ⟨ne1 p hp, rfl⟩) ⟨q, hpq⟩
        rcases (E.two x (χ p) h2 (by rw [h1, hπ])).2 with h | h
        · exact ⟨r, hr, good r (others r hr (h ▸ hx))⟩
        · have hr' : tri a b D (kT r).1 = t.1.1 := (hk r).trans hr
          exact ⟨kT r, hr', good _ (others _ hr' (by rw [h, E.tk]; exact mem_image_of_mem _ hx))⟩
      · push Not at hn
        exact ⟨r, hr, good r fun p hp => single r hr p hp fun ⟨q, h⟩ => hn p hp q h⟩
    choose ρ hρ hσ using hflag
    have S := sys_of H (σ := fun t => tcy (c := c) (ρ t)) χ hσ (fun t => h3 _) (fun x => by
      have hA := hs (π x)
      obtain ⟨h1, h2⟩ := (vx_iff H).1 hA
      have e1 : χ (s (π x)) = C (π x) := by simp only [χ, h2, ite_true]
      rcases hw (π x) with h | h
      · exact ⟨_, h1, e1.trans (E.one x _ h (hC _).symm)⟩
      · rcases (E.two x (C (π x)) h (hC _).symm).2 with h4 | h4
        · exact ⟨_, h1, e1.trans h4⟩
        · obtain ⟨p, hp, hps⟩ := exists_mem_ne (show 1 < (π x).1.card from by
            have : (π x).1.card = 2 := h
            omega) (s (π x))
          obtain ⟨h5, h6⟩ := (vx_iff H).1 hp
          refine ⟨p, h5, ?_⟩
          have e2 : χ p = κ (C (π x)) := by simp only [χ, h6, hps, ite_false]
          rw [e2]
          have h7 : ww (π (C (π x))) = 2 := by rw [hC]; exact h
          have h8 := (E.two (C (π x)) x h7 (hC _)).2
          rcases h8 with h8 | h8
          · exact absurd (h4.symm.trans h8.symm) (E.two x _ h (E.pk x).symm).1
          · exact h8.symm) fun p q hp hq h hne => absurd (hinj p q hp hq h) hne
    have hodd : Odd (Fintype.card (Cy a b c D)) := by
      obtain ⟨j, hj⟩ := hv
      exact ⟨j - 1, by omega⟩
    obtain ⟨R, hR, hc⟩ := S.exists_forest hodd
    have hρi : Function.Injective ρ := fun t t' h =>
      Subtype.ext (Subtype.ext (by rw [← hρ t, ← hρ t', h]))
    obtain ⟨h1, h2⟩ := forest_map (τ := tcy (a := a) (b := b) (c := c) (D := D)) ρ hρi (fun _ => rfl) hR
    exact ⟨_, h1, by rw [h2]; exact hc⟩

end EvenFour
