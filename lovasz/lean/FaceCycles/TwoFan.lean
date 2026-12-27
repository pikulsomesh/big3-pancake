import FaceCycles.Half
import FaceCycles.Reflection
import FaceCycles.TwoGroup

/-! Theorem C (2) of `lovasz/FACE_CYCLES.md` for two cycles: `M₂` is perfect if `D` and `aDa` share a reflection. -/

namespace FaceCycles

universe u

open Finset HardCase FaceAny
open Face (nZ)
open FaceSmall (faceNbrs card_face_nbrs)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

namespace Bad
variable {V : Type*} [Fintype V] {d : ℕ} {U : Umb V d} {S : Finset V}
open Umb

/-- a point of `wb` lies between the two neighbours of `s` in `S` -/
lemma wb_eq {s w : V} (h2 : (U.nb s ∩ S).card ≤ 2) (hw : w ∈ wb U S s) :
    (univ.filter fun z => U.L s w z) = U.nb s ∩ S := by
  obtain ⟨h3, -, h4⟩ := mem_filter.1 hw
  obtain ⟨z, hz⟩ := mem_nb.1 h3
  refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [U.two hz]; exact h2)
  have hy := (mem_filter.1 hy).2
  exact mem_inter.2 ⟨nb_right hy, h4 y hy⟩

lemma wb_card (hd : 5 ≤ d) {s : V} (hs : s ∈ S) (h1 : ∀ s ∈ S, ∀ y ∈ U.nb s, ∃ y' ∈ S, y' ∈ U.um s (U.u s y))
    (h2 : (U.nb s ∩ S).card ≤ 2) : (wb U S s).card ≤ 1 := by
  refine card_le_one.2 fun w hw w' hw' => ?_
  by_contra hne
  have e := wb_eq h2 hw
  have e' := wb_eq h2 hw'
  have k : ∀ z ∈ U.nb s ∩ S, U.L s z w ∧ U.L s z w' := fun z hz => by
    constructor
    · rw [← e] at hz; exact U.sym (mem_filter.1 hz).2
    · rw [← e'] at hz; exact U.sym (mem_filter.1 hz).2
  have hsub : U.nb s ⊆ (U.nb s ∩ S) ∪ {w, w'} := fun y hy => by
    obtain ⟨y', a1, a2⟩ := h1 s hs y hy
    have a3 : y' ∈ U.nb s ∩ S := mem_inter.2 ⟨(mem_um.1 a2).1, a1⟩
    refine um_conn (U := U) _ a2 (mem_union_left _ a3) (fun x _ z hl hx => ?_) (mem_um.2 ⟨hy, rfl⟩)
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨b1, b2⟩ := k x hx
      have b3 : ({w, w'} : Finset V) = univ.filter fun z => U.L s x z := by
        refine eq_of_subset_of_card_le (fun v hv => ?_) (by rw [U.two hl, card_pair hne])
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_filter.2 ⟨mem_univ _, b1⟩
        · exact mem_filter.2 ⟨mem_univ _, b2⟩
      exact mem_union_right _ (b3 ▸ mem_filter.2 ⟨mem_univ _, hl⟩)
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_union_left _ (e ▸ mem_filter.2 ⟨mem_univ _, hl⟩)
      · exact mem_union_left _ (e' ▸ mem_filter.2 ⟨mem_univ _, hl⟩)
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  have h4 := card_le_two (a := w) (b := w')
  have h5 : (U.nb s).card = d := U.deg s
  omega

/-- then there is one umbrella at `s` -/
lemma wb_um {s w : V} (hs : s ∈ S) (h1 : ∀ s ∈ S, ∀ y ∈ U.nb s, ∃ y' ∈ S, y' ∈ U.um s (U.u s y))
    (h2 : (U.nb s ∩ S).card ≤ 2) (hw : w ∈ wb U S s) {y : V} (hy : y ∈ U.nb s) : U.u s y = U.u s w := by
  obtain ⟨y', a1, a2⟩ := h1 s hs y hy
  have a3 : y' ∈ U.nb s ∩ S := mem_inter.2 ⟨(mem_um.1 a2).1, a1⟩
  rw [← wb_eq h2 hw] at a3
  rw [← (mem_um.1 a2).2, U.cls (mem_filter.1 a3).2]

end Bad

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {r : G}

/-- all points have the same number of umbrellas -/
lemma uu_const (H : Pts a b c D) {p : G ⧸ D} (h : ∀ q q', Arc a D p q → Arc a D p q' → uu a b D p q = uu a b D p q')
    {p' q q' : G ⧸ D} (hq : Arc a D p' q) (hq' : Arc a D p' q') : uu a b D p' q = uu a b D p' q' := by
  have key : ∀ t ∈ D, t ∈ turn a b D := fun t ht => by
    have ha : ∀ x ∈ D, Arc a D p ((p.out * x * a : G) : G ⧸ D) := fun x hx =>
      ⟨p.out * x, by rw [QuotientGroup.mk_mul_of_mem _ hx]; exact QuotientGroup.out_eq' p, rfl⟩
    have := h _ _ (ha 1 D.one_mem) (ha t ht)
    rw [Bool.eq_iff_iff, uu_iff H D.one_mem, uu_iff H ht] at this
    exact this.1 (turn a b D).one_mem
  obtain ⟨x, hx, rfl⟩ := arc_rep hq
  obtain ⟨y, hy, rfl⟩ := arc_rep hq'
  rw [(uu_iff H hx).2 (key x hx), (uu_iff H hy).2 (key y hy)]

variable [Fintype G]

/-- the condition on the umbrellas at the points of `Z`, for the abstract system -/
lemma umb_cond (H : Pts a b c D) (F : Fan a b D r) (hd : 5 ≤ (nbrs a D).ncard) {Z : Finset (G ⧸ D)}
    (h1 : ∀ g : G, (g : G ⧸ D) ∈ Z → ∃ x ∈ turn a b D, ((g * x * a : G) : G ⧸ D) ∈ Z) :
    ∀ z ∈ Z, ∀ y ∈ (umb H F hd).nb z, ∃ y' ∈ Z, y' ∈ (umb H F hd).um z ((umb H F hd).u z y) := by
  intro z hz y hy
  have hy' : Arc a D z y := (lk_arc).1 (Umb.mem_nb.1 hy)
  obtain ⟨g, rfl, rfl⟩ := hy'
  obtain ⟨x, hx, h⟩ := h1 g hz
  refine ⟨_, h, Umb.mem_um.2 ⟨Umb.mem_nb.2 ((lk_arc).2 ⟨g * x, QuotientGroup.mk_mul_of_mem g (turn_le H hx), rfl⟩), ?_⟩⟩
  change uu a b D _ _ = uu a b D _ _
  set p : G ⧸ D := (g : G ⧸ D) with hp
  have hy : p.out⁻¹ * g ∈ D := QuotientGroup.eq.1 (QuotientGroup.out_eq' p)
  rw [show g * a = p.out * (p.out⁻¹ * g) * a by group, show g * x * a = p.out * (p.out⁻¹ * g * x) * a by group,
    Bool.eq_iff_iff, uu_iff H hy, uu_iff H (D.mul_mem hy (turn_le H hx))]
  exact (turn a b D).mul_mem_cancel_right hx

/-- **Theorem C (2) for two cycles, the forest.** `d ≥ 8`, `D ∩ aDa` contains a reflection, and there are at most two
umbrellas at a point. `Z` is a set of fewer than `d` points; each has at most two neighbours in `Z`, and one in each
of its umbrellas. If `Z` is replaced by two points and the number of all points and `|Z|` have different parity,
unblocked triples that form a forest join all points. -/
theorem forest_two_of_fan (H : Pts a b c D) (F : Fan a b D r) (hd : 8 ≤ (nbrs a D).ncard) {Z : Finset (G ⧸ D)}
    (hZ : Z.Nonempty) (hv : Odd (Nat.card (G ⧸ D) + Z.card))
    (h1 : ∀ g : G, (g : G ⧸ D) ∈ Z → ∃ x ∈ turn a b D, ((g * x * a : G) : G ⧸ D) ∈ Z)
    (h2 : ∀ z ∈ Z, (Z.filter fun y => Arc a D z y).card ≤ 2) (hZd : Z.card < (nbrs a D).ncard) :
    ∃ S : Finset ({g // nZ (tri a b D) Z g ≤ 1} × Bool), (∀ x y, joinS (tr2 (tri a b D) Z) (S : Set _) x y) ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) + 1 := by
  obtain ⟨s, hs⟩ := hZ
  have hcond := umb_cond H F (by omega) h1
  set U := umb H F (by omega) with hU
  have hnb : ∀ z ∈ Z, (U.nb z ∩ Z).card ≤ 2 := fun z hz => (card_le_card fun y hy => by
    obtain ⟨h3, h4⟩ := mem_inter.1 hy
    exact mem_filter.2 ⟨h4, (lk_arc).1 (Umb.mem_nb.1 h3)⟩).trans (h2 z hz)
  have hsum : ∑ z ∈ Z, (U.nb z ∩ Z).card < 2 * (nbrs a D).ncard := by
    have := sum_le_card_nsmul Z _ 2 hnb
    rw [smul_eq_mul] at this; omega
  have hwb : ∑ z ∈ Z, (Bad.wb U Z z).card < (nbrs a D).ncard := by
    have := sum_le_card_nsmul Z _ 1 fun z hz => Bad.wb_card (by omega) hz hcond (hnb z hz)
    rw [smul_eq_mul] at this; omega
  have hone : ∀ s ∈ Z, ∀ w ∈ Bad.wb U Z s, ∀ y ∈ U.nb w, ∀ y' ∈ U.nb w, U.u w y = U.u w y' := fun s hs w hw y hy y' hy' =>
    uu_const H (p := s) (fun q q' hq hq' => (Bad.wb_um hs hcond (hnb s hs) hw (Umb.mem_nb.2 ((lk_arc).2 hq))).trans
      (Bad.wb_um hs hcond (hnb s hs) hw (Umb.mem_nb.2 ((lk_arc).2 hq'))).symm)
      ((lk_arc).1 (Umb.mem_nb.1 hy)) ((lk_arc).1 (Umb.mem_nb.1 hy'))
  have hV := V2_card (Z := Z)
  rw [Nat.card_eq_fintype_card] at hv ⊢
  suffices hno : Normal (tr2 (tri a b D) Z) → False by
    obtain ⟨S, h3, h4⟩ := FaceOverlap.forest_or (tr2_card H.tri_card) (by rw [Nat.odd_iff] at hv ⊢; omega) hno
    exact ⟨S, h3, by omega⟩
  intro N
  rcases two_cases H.tri_card hs N with ⟨M, hM⟩ | ⟨M, hM, h⟩
  · let _ := M.fin
    exact Bad.no_bad hd ⟨s, hs⟩ hcond hsum (toBad H F (by omega) M hM) (by
      have := M.count; unfold Bad.Cnt; convert this; rfl)
  · let _ := M.fin
    -- an unblocked triple with a point of `Z`
    have hl : ∀ z ∈ Z, ∀ w v, U.L z w v → w ∉ Z → v ∉ Z →
        ∃ g, nZ (tri a b D) Z g = 1 ∧ w ∈ tri a b D g ∧ v ∈ tri a b D g := fun z hz w v hl hw hv => by
      obtain ⟨g, h3, h4, h5⟩ := hl
      refine ⟨g, card_eq_one.2 ⟨z, ?_⟩, by simp [tri, h4], by simp [tri, h5]⟩
      ext x
      simp only [mem_filter, tri, mem_insert, mem_singleton, h3, h4, h5]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · rfl
        · exact absurd h hw
        · exact absurd h hv
      · rintro rfl; exact ⟨Or.inl rfl, hz⟩
    have hcnt : (toBad H F (by omega) M hM).Cnt 3 := by
      have := M.count; unfold Bad.Cnt; convert this; rfl
    rcases h with ⟨Q, q1, q2, q3, q4⟩ | hsame
    · refine Bad.no_half hd ⟨s, hs⟩ hcond hsum hwb hone hcnt (Q := Q) q1 q2 q3 fun z hz w v h hw hv hsg => ?_
      obtain ⟨g, g1, g2, -⟩ := hl z hz w v h hw hv
      exact q4 w (mem_filter.2 ⟨mem_univ _, hw, g, g1, g2⟩) hsg
    · refine Bad.no_half hd ⟨s, hs⟩ hcond hsum hwb hone hcnt (Q := {M.π s}) (mem_singleton_self _) (by simp) (Or.inr rfl)
        fun z hz w v h hw hv hsg => ?_
      obtain ⟨g, g1, g2, g3⟩ := hl z hz w v h hw hv
      exact absurd hsg (Bad.not_sg (Umb.ne' h).symm (hsame g g1 v g3 w g2 hv hw))

/-- The same for the points of a face `⟨a, c⟩`. -/
theorem face_forest_two_fan (H : Pts a b c D) (F : Fan a b D r) (hd : 8 ≤ (nbrs a D).ncard) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p)
    (hv : Odd (Nat.card (G ⧸ D) + Z.card)) (hJ : (faceNbrs a c D).ncard ≤ 2) (hZd : Z.card < (nbrs a D).ncard) :
    ∃ S : Finset ({g // nZ (tri a b D) Z g ≤ 1} × Bool), (∀ x y, joinS (tr2 (tri a b D) Z) (S : Set _) x y) ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) + 1 :=
  forest_two_of_fan H F hd ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩ hv (face_umb H F hZ)
    (fun _ hz => (card_face_nbrs hZ hz).le.trans hJ) hZd

end FaceCycles
#print axioms FaceCycles.face_forest_two_fan
#print axioms FaceCycles.face_forest_two
