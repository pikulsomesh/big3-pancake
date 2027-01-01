import EvenSix.Cuts
import EvenSix.Count
import EvenSix.Group
import EvenFour.Tree

/-! The tree for the cycles after a point with six neighbours is exploded. -/

namespace EvenSix

universe u

open Finset HardCase TheoremD PathTheorem Explode VertexLink
open EvenFour (Fc fc fc_eq fc_surj T0 T0.pr T0.pr_inj forest_map)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}
variable (H : Pts a b c D) (hK : BNorm a b D)
include H hK

/-- the vertex of a point -/
noncomputable def vx (p : G ⧸ D) : VV a b D :=
  if h : p ≠ ((1 : G) : G ⧸ D) then vt h else vt (H.ne1 1).symm

lemma vx_iff {p : G ⧸ D} {A : VV a b D} : p ∈ A.1 ↔ p ≠ ((1 : G) : G ⧸ D) ∧ vx H p = A := by
  constructor
  · intro h
    have h1 := (mem_V H hK h).1
    refine ⟨h1, ?_⟩
    rw [vx, dif_pos h1]; exact V_eq H hK (mem_vt h1) h
  · rintro ⟨h1, rfl⟩
    rw [vx, dif_pos h1]; exact mem_vt h1

lemma tv_vx (t : TT a b D) : tv t = (tri a b D t.1).image (vx H) := by
  ext A
  simp only [tv, mem_filter, mem_univ, true_and, mem_image, vx_iff H hK]
  exact ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1, h2.2⟩, fun ⟨p, h1, h2⟩ => ⟨p, h1, fun h => t.2 (h ▸ h1), h2⟩⟩

omit hK in
lemma nbr_iff {p : G ⧸ D} : (∃ q, Pr a b D p q) ↔ p ∈ nbrs a D :=
  ⟨fun ⟨_, x, hx, h, _⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨_, x, hx, h, rfl⟩⟩

omit H hK in
lemma T0_flag (t : T0 a b D) : ∃ s : TT a b D, tri a b D s.1 = t.1.1 := by
  obtain ⟨⟨f, g, rfl⟩, h⟩ := t
  exact ⟨⟨g, h⟩, rfl⟩

/-- hexagons off `P` with two neighbours of `P` -/
def Sp (t : T0 a b D) : Prop := ∃ p ∈ t.1.1, ∃ q ∈ t.1.1, p ∈ nbrs a D ∧ q ∈ nbrs a D ∧ p ≠ q

/-- There are at most three of them. -/
lemma card_Sp (h6 : (nbrs a D).ncard = 6) (h1 : One a b D) : (univ.filter fun t : T0 a b D => Sp t).card ≤ 3 := by
  have e1 : ∀ p ∈ (nbrs a D).toFinset, (univ.filter fun t : T0 a b D => Sp t ∧ p ∈ t.1.1).card ≤ 1 := by
    intro p hp
    have hp := Set.mem_toFinset.1 hp
    refine card_le_one.2 fun t ht t' ht' => ?_
    obtain ⟨⟨r, m1, s, m2, n1, n2, hne⟩, hpt⟩ := (mem_filter.1 ht).2
    obtain ⟨⟨r', m1', s', m2', n1', n2', hne'⟩, hpt'⟩ := (mem_filter.1 ht').2
    obtain ⟨q, hq, hqn, hqp⟩ : ∃ q ∈ t.1.1, q ∈ nbrs a D ∧ p ≠ q := by
      by_cases h : p = r
      · exact ⟨s, m2, n2, h ▸ hne⟩
      · exact ⟨r, m1, n1, h⟩
    obtain ⟨q', hq', hqn', hqp'⟩ : ∃ q ∈ t'.1.1, q ∈ nbrs a D ∧ p ≠ q := by
      by_cases h : p = r'
      · exact ⟨s', m2', n2', h ▸ hne'⟩
      · exact ⟨r', m1', n1', h⟩
    obtain ⟨⟨f, g, rfl⟩, h⟩ := t
    obtain ⟨⟨f', g', rfl⟩, h'⟩ := t'
    obtain rfl := h1 p q q' g g' hp hqn hqn' h h' hpt hq hpt' hq' hqp hqp'
    exact Subtype.ext (Subtype.ext (tri_unique H hK hqp hpt hq hpt' hq'))
  have e2 : ∑ t ∈ univ.filter (fun t : T0 a b D => Sp t), 2 ≤
      ∑ p ∈ (nbrs a D).toFinset, (univ.filter fun t : T0 a b D => Sp t ∧ p ∈ t.1.1).card := by
    have e3 : ∀ p, (univ.filter fun t : T0 a b D => Sp t ∧ p ∈ t.1.1).card =
        ∑ t ∈ univ.filter (fun t : T0 a b D => Sp t), if p ∈ t.1.1 then 1 else 0 := fun p => by
      rw [← card_filter, filter_filter]
    rw [sum_congr rfl fun p _ => e3 p, sum_comm]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨p, hp, q, hq, n1, n2, hne⟩ := (mem_filter.1 ht).2
    rw [← card_filter, ← card_pair hne]
    refine card_le_card fun r hr => ?_
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact mem_filter.2 ⟨Set.mem_toFinset.2 n1, hp⟩
    · exact mem_filter.2 ⟨Set.mem_toFinset.2 n2, hq⟩
  have e4 := e2.trans (sum_le_card_nsmul _ _ 1 e1)
  rw [sum_const, ← Set.ncard_eq_toFinset_card', h6, smul_eq_mul, smul_eq_mul] at e4
  omega

/-- A hexagon off `P` has at most two neighbours of `P`. -/
lemma not_three (h1 : One a b D) (t : T0 a b D) {p q r : G ⧸ D} (hp : p ∈ t.1.1) (hq : q ∈ t.1.1)
    (hr : r ∈ t.1.1) (np : p ∈ nbrs a D) (nq : q ∈ nbrs a D) (nr : r ∈ nbrs a D) (hpq : p ≠ q) (hpr : p ≠ r) :
    q = r := by
  obtain ⟨⟨f, g, rfl⟩, h⟩ := t
  exact h1 p q r g g np nq nr h h hp hq hp hr hpq hpr

omit H hK in
/-- Some choice of signs is wrong at most once, if at most three places can be wrong and at each place one of
the two choices that differ at a given vertex is right. -/
lemma choose_signs {V T : Type u} [Fintype V] [Fintype T] (S : Finset T) (hS : S.card ≤ 3)
    (bad : (V → Bool) → T → Prop) (at_ : T → V)
    (h : ∀ t ∈ S, ∀ β, bad β t → ¬ bad (Function.update β (at_ t) (!β (at_ t))) t) :
    ∃ β, (S.filter fun t => bad β t).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ t ∈ S, 2 * (univ.filter fun β => bad β t).card ≤ Fintype.card (V → Bool) := fun t ht => by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (fun β : V → Bool => bad β t), two_mul]
    refine Nat.add_le_add_left ?_ _
    refine card_le_card_of_injOn (fun β => Function.update β (at_ t) (!β (at_ t)))
      (fun β hβ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, h t ht β (mem_filter.1 (mem_coe.1 hβ)).2⟩)) ?_
    intro β _ β' _ e
    funext x
    have e1 := congrFun e x
    by_cases hx : x = at_ t
    · subst hx; simpa using e1
    · simpa [hx] using e1
  have h2 : ∑ β : V → Bool, 2 ≤ ∑ β : V → Bool, (S.filter fun t => bad β t).card :=
    sum_le_sum fun β _ => hcon β
  have h3 : ∑ β : V → Bool, (S.filter fun t => bad β t).card = ∑ t ∈ S, (univ.filter fun β => bad β t).card := by
    simp only [card_filter]; exact sum_comm
  have h4 := sum_le_card_nsmul S _ _ h1
  rw [← mul_sum, ← h3, smul_eq_mul] at h4
  rw [sum_const, card_univ, smul_eq_mul] at h2
  have h5 : 0 < Fintype.card (V → Bool) := Fintype.card_pos
  have h6 := Nat.mul_le_mul_right (Fintype.card (V → Bool)) hS
  omega

variable {π : Cy a b c D → VV a b D} {κ : Cy a b c D → Cy a b c D} {kT : TT a b D → TT a b D}

/-- **The tree for six neighbours.** -/
theorem tree_six (h6 : (nbrs a D).ncard = 6) (h1 : One a b D)
    (E : Dbl (tv (a := a) (b := b) (D := D)) ww (tcy (c := c)) π κ kT)
    (hk : ∀ t, tri a b D (kT t).1 = tri a b D t.1) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have hw : ∀ A : VV a b D, ww A = 1 ∨ ww A = 2 := fun A => (V_cases H hK A).imp (·.1) (·.1)
  have h3 : ∀ t, (tcy (c := c) t).card = 3 := E.card3 (tv_card H hK)
  have hcard : Fintype.card (Cy a b c D) + 1 = Nat.card (G ⧸ D) := by
    rw [E.card hw]; exact sum_ww H hK
  have hT := card_T6 H hK h6
  have hv7 : 7 ≤ Nat.card (G ⧸ D) := by
    have h1 : ((1 : G) : G ⧸ D) ∉ nbrs a D := by
      rintro ⟨x, hx, h⟩
      exact H.ne1 x (by rw [← h]; exact mk_one H hx)
    have h2 := Set.ncard_insert_of_notMem h1 (Set.toFinite _)
    have h3 : (insert ((1 : G) : G ⧸ D) (nbrs a D)).ncard ≤ Nat.card (G ⧸ D) := Set.ncard_le_card _
    rw [h2, h6] at h3
    exact h3
  choose C hC using E.surj
  choose s hs using V_nonempty H hK
  let v := vx H
  let χ : (VV a b D → Bool) → G ⧸ D → Cy a b c D := fun β p =>
    if (p = s (v p)) = (β (v p) = true) then C (v p) else κ (C (v p))
  have hπ : ∀ β p, π (χ β p) = v p := fun β p => by
    simp only [χ]; split_ifs
    · exact hC _
    · rw [E.pk, hC]
  have mv : ∀ {p}, p ≠ ((1 : G) : G ⧸ D) → p ∈ (v p).1 := fun h => (vx_iff H hK).2 ⟨h, rfl⟩
  have w1 : ∀ {p}, p ≠ ((1 : G) : G ⧸ D) → p ∉ nbrs a D → ww (v p) = 1 := fun {p} h hn =>
    ((V_cases H hK (v p)).resolve_right fun h' => hn ((nbr_iff H).1 (h'.2 p (mv h)))).1
  have w2 : ∀ {p}, p ≠ ((1 : G) : G ⧸ D) → p ∈ nbrs a D → ww (v p) = 2 := fun {p} h hn =>
    ((V_cases H hK (v p)).resolve_left fun h' => h'.2 p (mv h) ((nbr_iff H).2 hn)).1
  have hinj : ∀ β p q, p ≠ ((1 : G) : G ⧸ D) → q ≠ ((1 : G) : G ⧸ D) → χ β p = χ β q → p = q := by
    intro β p q hp hq h
    have hA : v p = v q := by rw [← hπ β, ← hπ β q, h]
    have mp : p ∈ (v p).1 := mv hp
    have mq : q ∈ (v p).1 := hA ▸ mv hq
    have ms := hs (v p)
    simp only [χ, ← hA] at h
    by_contra hne
    have h2 : ww (v p) = 2 := (hw _).resolve_left fun h1 =>
      hne (card_le_one.1 (show (v p).1.card ≤ 1 from h1.le) p mp q mq)
    have h2' : ww (π (C (v p))) = 2 := by rw [hC]; exact h2
    have hk := (E.two _ (κ (C (v p))) h2' (E.pk _).symm).1
    have hthree : ¬ (p ≠ s (v p) ∧ q ≠ s (v p)) := by
      rintro ⟨i1, i2⟩
      have h4 : ({p, q, s (v p)} : Finset (G ⧸ D)).card = 3 := card_eq_three.2 ⟨_, _, _, hne, i1, i2, rfl⟩
      have h5 : ({p, q, s (v p)} : Finset (G ⧸ D)) ⊆ (v p).1 := by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> assumption
      have h6 := card_le_card h5
      have : (v p).1.card = 2 := h2
      omega
    by_cases i1 : p = s (v p) <;> by_cases i2 : q = s (v p)
    · exact hne (i1.trans i2.symm)
    · rw [eq_true i1, eq_false i2] at h
      cases hb : β (v p) <;> simp [hb] at h
      · exact hk h
      · exact hk h.symm
    · rw [eq_false i1, eq_true i2] at h
      cases hb : β (v p) <;> simp [hb] at h
      · exact hk h.symm
      · exact hk h
    · exact hthree ⟨i1, i2⟩
  have hflip : ∀ β p, p ≠ ((1 : G) : G ⧸ D) → p ∈ nbrs a D → ∀ x, π x = v p → x ≠ χ β p →
      x = χ (Function.update β (v p) (!β (v p))) p := by
    intro β p hp hn x hx hne
    have h2 : ww (π (C (v p))) = 2 := by rw [hC]; exact w2 hp hn
    have h4 := (E.two _ x h2 (by rw [hC, hx])).2
    simp only [χ, Function.update_self] at hne ⊢
    by_cases i1 : p = s (v p)
    · rw [eq_true i1] at hne ⊢
      cases hb : β (v p) <;> simp [hb] at hne ⊢ <;> tauto
    · rw [eq_false i1] at hne ⊢
      cases hb : β (v p) <;> simp [hb] at hne ⊢ <;> tauto
  have hsame : ∀ β p A, A ≠ v p → χ (Function.update β A (!β A)) p = χ β p := by
    intro β p A h
    simp only [χ, Function.update_of_ne h.symm]
  have ne1 : ∀ (t : T0 a b D), ∀ p ∈ t.1.1, p ≠ ((1 : G) : G ⧸ D) := fun t p hp h => t.2 (h ▸ hp)
  have ovr : ∀ (t : T0 a b D) (r : TT a b D), tri a b D r.1 = t.1.1 → ∀ p ∈ t.1.1,
      ∃ x ∈ tcy (c := c) r, π x = v p := by
    intro t r hr p hp
    have h1 : v p ∈ tv r := by rw [tv_vx H hK, hr]; exact mem_image_of_mem _ hp
    rw [E.im] at h1
    obtain ⟨x, hx, h2⟩ := mem_image.1 h1
    exact ⟨x, hx, h2⟩
  have single : ∀ β (t : T0 a b D) (r : TT a b D), tri a b D r.1 = t.1.1 → ∀ p ∈ t.1.1, p ∉ nbrs a D →
      χ β p ∈ tcy (c := c) r := by
    intro β t r hr p hp hn
    obtain ⟨x, hx, h1⟩ := ovr t r hr p hp
    rwa [E.one x (χ β p) (by rw [h1]; exact w1 (ne1 t p hp) hn) (by rw [h1, hπ])]
  -- a flag that is right at one given neighbour
  have right1 : ∀ β (t : T0 a b D), ∀ p ∈ t.1.1, ∃ r : TT a b D, tri a b D r.1 = t.1.1 ∧
      χ β p ∈ tcy (c := c) r := by
    intro β t p hp
    obtain ⟨r, hr⟩ := T0_flag t
    by_cases hn : p ∈ nbrs a D
    · obtain ⟨x, hx, h1⟩ := ovr t r hr p hp
      rcases (E.two x (χ β p) (by rw [h1]; exact w2 (ne1 t p hp) hn) (by rw [h1, hπ])).2 with h | h
      · exact ⟨r, hr, h ▸ hx⟩
      · exact ⟨kT r, (hk r).trans hr, by rw [h, E.tk]; exact mem_image_of_mem _ hx⟩
    · exact ⟨r, hr, single β t r hr p hp hn⟩
  let bad : (VV a b D → Bool) → T0 a b D → Prop := fun β t =>
    ¬ ∃ r : TT a b D, tri a b D r.1 = t.1.1 ∧ ∀ p ∈ t.1.1, χ β p ∈ tcy (c := c) r
  have vne : ∀ (t : T0 a b D), ∀ p ∈ t.1.1, ∀ q ∈ t.1.1, p ≠ q → v p ≠ v q := by
    intro t p hp q hq hne h
    obtain ⟨⟨f, g, rfl⟩, ho⟩ := t
    exact hne (V_inj H hK ho hp hq (mv (ne1 _ p hp)) (h ▸ mv (ne1 _ q hq)))
  have hbadSp : ∀ β t, bad β t → Sp t := by
    intro β t hb
    by_contra hS
    refine hb ?_
    by_cases hn : ∃ p ∈ t.1.1, p ∈ nbrs a D
    · obtain ⟨p, hp, hpn⟩ := hn
      obtain ⟨r, hr, h⟩ := right1 β t p hp
      refine ⟨r, hr, fun q hq => ?_⟩
      by_cases hqn : q ∈ nbrs a D
      · have : p = q := by
          by_contra hne
          exact hS ⟨p, hp, q, hq, hpn, hqn, hne⟩
        exact this ▸ h
      · exact single β t r hr q hq hqn
    · push Not at hn
      obtain ⟨r, hr⟩ := T0_flag t
      exact ⟨r, hr, fun q hq => single β t r hr q hq (hn q hq)⟩
  let at_ : T0 a b D → VV a b D := fun t => if h : Sp t then v h.choose else v ((1 : G) : G ⧸ D)
  obtain ⟨β, hβ⟩ := choose_signs (univ.filter fun t : T0 a b D => Sp t) (card_Sp H hK h6 h1) bad at_ (by
    intro t ht β hb hb'
    have hS := (mem_filter.1 ht).2
    have e : at_ t = v hS.choose := by simp only [at_, dif_pos hS]
    rw [e] at hb'
    obtain ⟨hp, q, hq, np, nq, hpq⟩ := hS.choose_spec
    generalize hS.choose = p at *
    obtain ⟨r, hr, hrq⟩ := right1 β t q hq
    obtain ⟨x, hx, hxp⟩ := ovr t r hr p hp
    have rest : ∀ o ∈ t.1.1, o ≠ p → o ≠ q → o ∉ nbrs a D := fun o ho o1 o2 no =>
      o2 (not_three H hK h1 t hp hq ho np nq no hpq (Ne.symm o1)).symm
    by_cases hxx : x = χ β p
    · refine hb ⟨r, hr, fun o ho => ?_⟩
      by_cases o1 : o = p
      · rw [o1, ← hxx]; exact hx
      by_cases o2 : o = q
      · rw [o2]; exact hrq
      · exact single β t r hr o ho (rest o ho o1 o2)
    · refine hb' ⟨r, hr, fun o ho => ?_⟩
      by_cases o1 : o = p
      · rw [o1, ← hflip β p (ne1 t p hp) np x hxp hxx]; exact hx
      by_cases o2 : o = q
      · rw [o2, hsame β q _ (vne t p hp q hq hpq)]; exact hrq
      · exact single _ t r hr o ho (rest o ho o1 o2))
  -- the one bad hexagon
  obtain ⟨t0⟩ : Nonempty (T0 a b D) := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨f, hf⟩ : ∃ f : T0 a b D, ∀ t, t ≠ f → ¬ bad β t := by
    by_cases h : ∃ f, bad β f
    · obtain ⟨f, hf⟩ := h
      refine ⟨f, fun t ht hb => ht (card_le_one.1 hβ t ?_ f ?_)⟩ <;>
        simp only [mem_filter, mem_univ, true_and]
      exacts [⟨hbadSp β t hb, hb⟩, ⟨hbadSp β f hf, hf⟩]
    · push Not at h; exact ⟨t0, fun t _ => h t⟩
  have hflag : ∀ t : T0 a b D, ∃ r : TT a b D, tri a b D r.1 = t.1.1 ∧
      (t ≠ f → tcy (c := c) r = t.1.1.image (χ β)) ∧
      ∀ A : Finset (Cy a b c D), ((tcy (c := c) r).filter fun x => x ∈ A).card ≤
        (t.1.1.filter fun p => χ β p ∈ A).card + 1 := by
    intro t
    have htc : t.1.1.card = 3 := fc_card H t.1
    have himg : (t.1.1.image (χ β)).card = 3 := by
      rw [card_image_of_injOn fun p hp q hq h => hinj β p q (ne1 t p hp) (ne1 t q hq) h, htc]
    by_cases hb : bad β t
    · obtain ⟨p, hp, q, hq, np, nq, hpq⟩ := hbadSp β t hb
      obtain ⟨r, hr, hrp⟩ := right1 β t p hp
      refine ⟨r, hr, fun h => absurd hb (hf t h), fun A => ?_⟩
      have rest : ∀ o ∈ t.1.1.erase q, χ β o ∈ tcy (c := c) r := fun o ho => by
        obtain ⟨o2, ho⟩ := mem_erase.1 ho
        by_cases o1 : o = p
        · rw [o1]; exact hrp
        · exact single β t r hr o ho fun no => o2 (not_three H hK h1 t hp hq ho np nq no hpq (Ne.symm o1)).symm
      let I := (t.1.1.erase q).image (χ β)
      have hI : I.card = 2 := by
        rw [card_image_of_injOn fun p hp q hq h =>
          hinj β p q (ne1 t p (mem_erase.1 hp).2) (ne1 t q (mem_erase.1 hq).2) h, card_erase_of_mem hq, htc]
      have hsub : I ⊆ tcy (c := c) r := fun x hx => by
        obtain ⟨o, ho, rfl⟩ := mem_image.1 hx; exact rest o ho
      have hd : (tcy (c := c) r \ I).card = 1 := by rw [card_sdiff_of_subset hsub, h3, hI]
      have h4 : (tcy (c := c) r).filter (fun x => x ∈ A) ⊆
          (t.1.1.filter fun p => χ β p ∈ A).image (χ β) ∪ (tcy (c := c) r \ I) := by
        intro x hx
        obtain ⟨x1, x2⟩ := mem_filter.1 hx
        by_cases h : x ∈ I
        · obtain ⟨o, ho, rfl⟩ := mem_image.1 h
          exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨(mem_erase.1 ho).2, x2⟩))
        · exact mem_union_right _ (mem_sdiff.2 ⟨x1, h⟩)
      refine (card_le_card h4).trans ((card_union_le _ _).trans ?_)
      rw [hd]; exact Nat.add_le_add_right card_image_le _
    · obtain ⟨r, hr, h⟩ := not_not.1 hb
      have hI : tcy (c := c) r = t.1.1.image (χ β) := by
        symm
        refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [h3, himg])
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact h p hp
      refine ⟨r, hr, fun _ => hI, fun A => ?_⟩
      rw [hI, filter_image]
      exact card_image_le.trans (Nat.le_succ _)
  choose ρ hρ hσ hσ' using hflag
  have hsurj : ∀ x, ∃ p, p ≠ ((1 : G) : G ⧸ D) ∧ χ β p = x := by
    have hc : ((univ.erase ((1 : G) : G ⧸ D)).image (χ β)).card = Fintype.card (Cy a b c D) := by
      rw [card_image_of_injOn fun p hp q hq h => hinj β p q (mem_erase.1 hp).1 (mem_erase.1 hq).1 h,
        card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card]
      omega
    intro x
    have h := eq_univ_of_card _ hc
    obtain ⟨p, hp, h2⟩ := mem_image.1 (h ▸ mem_univ x : x ∈ (univ.erase ((1 : G) : G ⧸ D)).image (χ β))
    exact ⟨p, (mem_erase.1 hp).1, h2⟩
  -- hexagons off `P` at a point
  have deg0 : ∀ p, (univ.filter fun t : T0 a b D => p ∈ t.1.1).card + (if p ∈ nbrs a D then 1 else 0) ≤ 3 := by
    intro p
    rw [← three H hK h6 p, ← card_filter_add_card_filter_not (s := univ.filter fun f : Fc a b D => p ∈ f.1)
      (fun f => ((1 : G) : G ⧸ D) ∉ f.1), filter_filter, filter_filter]
    refine Nat.add_le_add ?_ ?_
    · exact card_le_card_of_injOn T0.pr (fun t ht => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 (mem_coe.1 ht)).2, t.2⟩)) T0.pr_inj.injOn
    · split_ifs with h
      · obtain ⟨q, hq⟩ := (nbr_iff H).2 h
        obtain ⟨g, hg⟩ := hq.exTri H
        exact card_pos.2 ⟨fc a b D g, mem_filter.2 ⟨mem_univ _, by
          change p ∈ tri a b D g ∧ ¬ ((1 : G) : G ⧸ D) ∉ tri a b D g; rw [hg]; simp⟩⟩
      · exact Nat.zero_le _
  have mσ : ∀ {t p}, t ≠ f → p ≠ ((1 : G) : G ⧸ D) → (χ β p ∈ tcy (c := c) (ρ t) ↔ p ∈ t.1.1) := by
    intro t p ht hp
    rw [hσ t ht, mem_image]
    exact ⟨fun ⟨q, hq, h⟩ => hinj β q p (ne1 t q hq) hp h ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  have S : Sys6 (fun t => tcy (c := c) (ρ t)) f := by
    refine ⟨fun t => h3 _, fun x => ?_, fun x y hxy => ?_, fun A R hA => ?_, by omega⟩
    · obtain ⟨p, hp, rfl⟩ := hsurj x
      have hd := deg0 p
      by_cases hpf : p ∈ f.1.1
      · refine (card_le_card fun t ht => ?_).trans ((Nat.le_add_right _ _).trans hd)
        by_cases htf : t = f
        · rw [htf]; exact mem_filter.2 ⟨mem_univ _, hpf⟩
        · exact mem_filter.2 ⟨mem_univ _, (mσ htf hp).1 (mem_filter.1 ht).2⟩
      · by_cases hx : χ β p ∈ tcy (c := c) (ρ f)
        · -- then `p` is a neighbour of `P`
          have hn : p ∈ nbrs a D := by
            by_contra hn
            have h4 : v p ∈ tv (ρ f) := by rw [E.im, ← hπ β p]; exact mem_image_of_mem _ hx
            rw [tv_vx H hK, hρ] at h4
            obtain ⟨q, hq, hqv⟩ := mem_image.1 h4
            have h5 := card_le_one.1 (show (v p).1.card ≤ 1 from (w1 hp hn).le) p (mv hp) q
              ((vx_iff H hK).2 ⟨ne1 f q hq, hqv⟩)
            exact hpf (h5 ▸ hq)
          rw [if_pos hn] at hd
          refine le_trans ?_ hd
          refine (card_le_card (t := insert f (univ.filter fun t : T0 a b D => p ∈ t.1.1)) fun t ht => ?_).trans
            (card_insert_le _ _)
          by_cases htf : t = f
          · rw [htf]; exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, (mσ htf hp).1 (mem_filter.1 ht).2⟩)
        · refine (card_le_card fun t ht => ?_).trans ((Nat.le_add_right _ _).trans hd)
          have htf : t ≠ f := fun h => hx (h ▸ (mem_filter.1 ht).2)
          exact mem_filter.2 ⟨mem_univ _, (mσ htf hp).1 (mem_filter.1 ht).2⟩
    · obtain ⟨p, hp, rfl⟩ := hsurj x
      obtain ⟨q, hq, rfl⟩ := hsurj y
      have hpq : p ≠ q := fun h => hxy (h ▸ rfl)
      refine card_le_one.2 fun t ht t' ht' => ?_
      obtain ⟨t1, t2, t3⟩ := (mem_filter.1 ht).2
      obtain ⟨t1', t2', t3'⟩ := (mem_filter.1 ht').2
      refine Subtype.ext (card_le_one.1 (one_face H hK hpq) t.1 (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩) t'.1
        (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩))
      exacts [(mσ t1 hp).1 t2, (mσ t1 hq).1 t3, (mσ t1' hp).1 t2', (mσ t1' hq).1 t3']
    · let B : Finset (G ⧸ D) := univ.filter fun p => p ≠ ((1 : G) : G ⧸ D) ∧ χ β p ∈ A
      have hB : B.card = A.card := by
        refine card_bij (fun p _ => χ β p) (fun p hp => (mem_filter.1 hp).2.2)
          (fun p hp q hq h => hinj β p q (mem_filter.1 hp).2.1 (mem_filter.1 hq).2.1 h) fun x hx => ?_
        obtain ⟨p, hp, rfl⟩ := hsurj x
        exact ⟨p, mem_filter.2 ⟨mem_univ _, hp, hx⟩, rfl⟩
      have h4 := cut_pts H hK h6 B (fun h => (mem_filter.1 h).2.1 rfl) (by omega) (R.image T0.pr) (fun g hg => by
        obtain ⟨t, -, rfl⟩ := mem_image.1 hg; exact t.2)
      rw [card_image_of_injective _ T0.pr_inj, sum_image fun _ _ _ _ h => T0.pr_inj h, hB] at h4
      have h5 : ∀ t : T0 a b D, (t.pr.1.filter fun p => p ∈ B).card = (t.1.1.filter fun p => χ β p ∈ A).card := by
        intro t
        change (t.1.1.filter fun p => p ∈ B).card = _
        congr 1
        refine filter_congr fun p hp => ?_
        exact ⟨fun h => (mem_filter.1 h).2.2, fun h => mem_filter.2 ⟨mem_univ _, ne1 t p hp, h⟩⟩
      rw [sum_congr rfl fun t _ => h5 t] at h4
      have h7 : ∑ t ∈ R, ((tcy (c := c) (ρ t)).filter fun x => x ∈ A).card ≤
          ∑ t ∈ R, ((t.1.1.filter fun p => χ β p ∈ A).card + if t = f then 1 else 0) := by
        refine sum_le_sum fun t _ => ?_
        split_ifs with htf
        · exact hσ' t A
        · rw [hσ t htf, filter_image]; exact card_image_le
      rw [sum_add_distrib, sum_ite_eq' R f] at h7
      split_ifs at h7 ⊢ <;> omega
  have hodd : Odd (Fintype.card (Cy a b c D)) := by
    obtain ⟨j, hj⟩ := hv
    exact ⟨j - 1, by omega⟩
  obtain ⟨R, hR, hc⟩ := S.exists_forest hodd
  have hρi : Function.Injective ρ := fun t t' h => Subtype.ext (Subtype.ext (by rw [← hρ t, ← hρ t', h]))
  obtain ⟨k1, k2⟩ := forest_map (τ := tcy (a := a) (b := b) (c := c) (D := D)) ρ hρi (fun _ => rfl) hR
  exact ⟨_, k1, by rw [k2]; exact hc⟩

end EvenSix
