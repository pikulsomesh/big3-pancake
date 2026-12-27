import ChainsQ.Pick
import DenseSharp.TreeBags

/-! The bags of a mixed 3-chain: whole components of the band graph. The points in three bands are
exceptional, so that a bag has at most 4 other points. -/

namespace ChainsQ.Mix

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open SmallTurns hiding Hx
open Dense
open DenseSharp
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

/-- The exceptional points: those that the tree has to avoid, and the points in three bands. -/
noncomputable def Xm [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) {Z : Type} (e : Z → G) : Finset (G ⧸ D) :=
  Finset.univ.filter fun p => p ∈ X0 a b c D g i neg e ∨
    Tri (oth a b c D g i) p ∧ ∀ q, p ≠ tp a b D e q

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)

lemma mem_Xm {p : G ⧸ D} : p ∈ Xm a b c D g i neg e ↔ p ∈ X0 a b c D g i neg e ∨
    Tri (oth a b c D g i) p ∧ ∀ q, p ≠ tp a b D e q := by simp [Xm]

include K

/-- The cluster points are not exceptional. -/
lemma tp_not (q : Z × Bool) : tp a b D e q ∉ Xm a b c D g i neg e := by
  rw [mem_Xm]
  rintro ((h | ⟨q', h1, h2⟩) | ⟨-, h⟩)
  · exact K.off q h
  · exact h2 (by rw [K.sep _ _ h1])
  · exact h q rfl

/-- Two points of one bag lie in one component, or both are points of one cluster. -/
lemma bag_eq {p q : G ⧸ D} (hp : p ∉ Xm a b c D g i neg e) (hq : q ∉ Xm a b c D g i neg e)
    (h : bagOf a b c D g i neg f e p = bagOf a b c D g i neg f e q) :
    (∃ z s s', p = tp a b D e (z, s) ∧ q = tp a b D e (z, s')) ∨
      (∀ t, p ≠ tp a b D e t) ∧ (∀ t, q ≠ tp a b D e t) ∧ (Bs a b c D g i) p q := by
  have hp0 : p ∉ X0 a b c D g i neg e := fun h => hp (mem_Xm.2 (Or.inl h))
  have hq0 : q ∉ X0 a b c D g i neg e := fun h => hq (mem_Xm.2 (Or.inl h))
  have h1 : con a b c D g i e (lab a b c D g i neg f p) = con a b c D g i e (lab a b c D g i neg f q) :=
    Subtype.ext_iff.1 h
  have mem : ∀ {p}, p ∉ X0 a b c D g i neg e → ∀ t, (Quotient.mk (Bs a b c D g i) p) =
      Quotient.mk _ (tp a b D e t) → p = tp a b D e t := by
    intro p hp t ht
    by_contra hne
    exact hp (Or.inr ⟨t, Quotient.exact ht, hne⟩)
  have cT : ∀ z s, con a b c D g i e (Sum.inr (Quotient.mk _ (tp a b D e (z, s)))) =
      Quotient.mk _ (tp a b D e (z, true)) := by
    intro z s
    cases s
    exacts [con_false K z, con_true K z]
  rw [lab_off f fun h => hp0 (Or.inl h), lab_off f fun h => hq0 (Or.inl h)] at h1
  -- a point in the bag of a cluster is a cluster point
  have key : ∀ {q}, q ∉ X0 a b c D g i neg e → ∀ z, con a b c D g i e (Sum.inr (Quotient.mk _ q)) =
      Quotient.mk _ (tp a b D e (z, true)) → ∃ s, q = tp a b D e (z, s) := by
    intro q hq z h
    by_cases c1 : ∃ z', (Quotient.mk (Bs a b c D g i) q) = Quotient.mk _ (tp a b D e (z', false))
    · obtain ⟨z', c1⟩ := c1
      rw [c1, con_false K] at h
      have h2 := K.sep _ _ (Quotient.exact h)
      obtain rfl : z' = z := congrArg Prod.fst h2
      exact ⟨false, mem hq _ c1⟩
    · push Not at c1
      rw [con_other c1] at h
      exact ⟨true, mem hq _ h⟩
  by_cases c1 : ∃ t, p = tp a b D e t
  · obtain ⟨⟨z, s⟩, rfl⟩ := c1
    rw [cT] at h1
    obtain ⟨s', h2⟩ := key hq0 z h1.symm
    exact Or.inl ⟨z, s, s', rfl, h2⟩
  by_cases c2 : ∃ t, q = tp a b D e t
  · obtain ⟨⟨z, s⟩, rfl⟩ := c2
    rw [cT] at h1
    obtain ⟨s', h2⟩ := key hp0 z h1
    exact Or.inl ⟨z, s', s, h2, rfl⟩
  push Not at c1 c2
  refine Or.inr ⟨c1, c2, ?_⟩
  rw [con_other fun z h => c1 _ (mem hp0 _ h), con_other fun z h => c2 _ (mem hq0 _ h)] at h1
  exact Quotient.exact h1

include H xb xc T B

/-- The hexagon of a cluster is the only line through both cluster points; it meets the curve. -/
lemma clu_line {z : Z} {s s' : Bool} {t : ManyNeighbours.Hx a b}
    (hne : tp a b D e (z, s) ≠ tp a b D e (z, s'))
    (h1 : tp a b D e (z, s) ∈ trh a b D t) (h2 : tp a b D e (z, s') ∈ trh a b D t) :
    (e z : G ⧸ D) ∈ trh a b D t := by
  have h3 : t = hx a b (e z) := T hne (mem_trh.1 h1) (mem_trh.1 h2) (On.nb H _ _) (On.nb H _ _)
  rw [h3]; exact mem_trh.2 (on_self H _)

include S

/-- Two points of one bag on a line off the exceptional points: one of them is low. -/
lemma two_low_of {t : ManyNeighbours.Hx a b} (hoff : ∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e)
    {p q : G ⧸ D} (hp : p ∈ trh a b D t) (hq : q ∈ trh a b D t) (hne : p ≠ q)
    (h : bagOf a b c D g i neg f e p = bagOf a b c D g i neg f e q) :
    Low a b c D g i s p ∨ Low a b c D g i s q := by
  rcases bag_eq K (hoff p hp) (hoff q hq) h with ⟨z, s₁, s₂, rfl, rfl⟩ | ⟨-, -, h1⟩
  · exact absurd (mem_Xm.2 (Or.inl (Or.inl (K.onC z)))) (hoff _ (clu_line H xb xc T B K hne hp hq))
  · by_contra hcon
    push Not at hcon
    obtain ⟨j, s', h0, hj, e1, e2⟩ := bs_two H xb xc T B S h1 hne hcon.1 hcon.2
    have h3 : t = hx a b (g 2 * (c * b) ^ j) := T hne (mem_trh.1 hp) (mem_trh.1 hq)
      (by rw [e1]; exact On.nb H _ _) (by rw [e2]; exact On.nb H _ _)
    refine hoff (g 2 : G ⧸ D) (mem_trh.2 ?_) (mem_Xm.2 (Or.inl (Or.inl (Or.inl ⟨2, rfl⟩))))
    rw [h3]; exact onP3 H xb xc B 2 j

omit K in
/-- The number of exceptional points. -/
lemma card_Xm (hZ : Fintype.card Z ≤ 2) : (Xm a b c D g i neg e).card ≤ 30 + i 0 := by
  have h : (Xm a b c D g i neg e : Set (G ⧸ D)) ⊆ ({p | OnC a b c D g i neg p} ∪
      ⋃ q : Z × Bool, {p | (Bs a b c D g i) (tp a b D e q) p}) ∪ {p | Tri (oth a b c D g i) p} := by
    intro p hp
    rcases mem_Xm.1 (Finset.mem_coe.1 hp) with (h | ⟨q, h, -⟩) | ⟨h, -⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨q, (Bs a b c D g i).symm h⟩))
    · exact Or.inr h
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪
      ⋃ q : Z × Bool, {p | (Bs a b c D g i) (tp a b D e q) p}) {p | Tri (oth a b c D g i) p}
  have h3 := Set.ncard_union_le {p | OnC a b c D g i neg p}
      (⋃ q : Z × Bool, {p | (Bs a b c D g i) (tp a b D e q) p})
  have h4 := card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  have h5 := ncard_iUnion_le' (n := 6) (s := fun q : Z × Bool => {p | (Bs a b c D g i) (tp a b D e q) p})
    fun q => card_comp H xb xc T B S _
  have h6 := card_tri H xb xc T B S
  rw [Fintype.card_prod, Fintype.card_bool] at h5
  omega

include R in
/-- **The sizes of the bags.** -/
lemma bag_size (x : BagT a b c D g i neg f e) :
    (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤ 4 ∧
    (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤
      2 + ((Finset.univ.filter (Low a b c D g i s)).filter fun p => bagOf a b c D g i neg f e p = x).card ∧
    (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤
      1 + ((Finset.univ.filter (Low a b c D g i s)).filter fun p => bagOf a b c D g i neg f e p = x).card +
        ((Finset.univ.filter (Fst a b c D g i)).filter fun p => bagOf a b c D g i neg f e p = x).card +
        (Finset.univ.filter fun z : Z => bagOf a b c D g i neg f e (tp a b D e (z, true)) = x).card := by
  set C := bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x with hC
  by_cases hx' : ∃ z, bagOf a b c D g i neg f e (tp a b D e (z, true)) = x
  · obtain ⟨z, hz⟩ := hx'
    have h1 : C ⊆ {tp a b D e (z, false), tp a b D e (z, true)} := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_bp.1 hp
      rcases bag_eq K h1 (tp_not K _) (h2.trans hz.symm) with ⟨z', s₁, s₂, rfl, h4⟩ | ⟨-, h, -⟩
      · have h5 := K.sep _ _ (Quotient.exact (congrArg (Quotient.mk (Bs a b c D g i)) h4))
        obtain rfl : z = z' := congrArg Prod.fst h5
        cases s₁ <;> simp
      · exact absurd rfl (h _)
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    have h3 : 0 < (Finset.univ.filter fun z : Z =>
        bagOf a b c D g i neg f e (tp a b D e (z, true)) = x).card :=
      Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩⟩
    omega
  push Not at hx'
  -- the component of a point of the bag
  rcases C.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · rw [h0, Finset.card_empty]; omega
  obtain ⟨p1, p2⟩ := mem_bp.1 hp
  have F := inv3 H xb xc T B S
  have same : ∀ q ∈ C, (Bs a b c D g i) p q ∧ ¬ Tri (oth a b c D g i) q := by
    intro q hq
    obtain ⟨q1, q2⟩ := mem_bp.1 hq
    rcases bag_eq K p1 q1 (p2.trans q2.symm) with ⟨z, s₁, s₂, rfl, h4⟩ | ⟨-, h, h1⟩
    · exfalso
      refine hx' z (Eq.trans (Subtype.ext ?_) p2)
      simp only [bagOf]
      rw [lab_off f (K.off _), lab_off f (K.off _), con_true K]
      cases s₁
      exacts [(con_false K z).symm, (con_true K z).symm]
    · exact ⟨h1, fun h2 => q1 (mem_Xm.2 (Or.inr ⟨h2, h⟩))⟩
  let C' := Finset.univ.filter fun q => (Bs a b c D g i) p q
  have hC' : ∀ x ∈ C', ∀ y ∈ C', root (oth a b c D g i) (Low a b c D g i s) y =
      root (oth a b c D g i) (Low a b c D g i s) x ∨ root (oth a b c D g i) (Low a b c D g i s) y =
        oth a b c D g i 2 (root (oth a b c D g i) (Low a b c D g i s) x) := fun x hx y hy =>
    bs_root H xb xc T B S ((Bs a b c D g i).trans ((Bs a b c D g i).symm
      (Finset.mem_filter.1 hx).2) (Finset.mem_filter.1 hy).2)
  have sub : C ⊆ C' := fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (same q hq).1⟩
  have hbag : ∀ q ∈ C', bagOf a b c D g i neg f e q = x := by
    intro q hq
    have h1 := (Finset.mem_filter.1 hq).2
    have hp0 : ¬ OnC a b c D g i neg p := fun h => p1 (mem_Xm.2 (Or.inl (Or.inl h)))
    refine Eq.trans (Subtype.ext ?_) p2
    simp only [bagOf]
    rw [lab_off f hp0, lab_off f (bs_off R h1 hp0)]
    congr 2
    exact (Quotient.sound h1).symm
  have fil : ∀ E : G ⧸ D → Prop, (C'.filter E).card ≤
      ((Finset.univ.filter E).filter fun p => bagOf a b c D g i neg f e p = x).card := fun E =>
    Finset.card_le_card fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, hbag q h1⟩
  have c0 := Finset.card_le_card sub
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.card_le_card fun q hq => Finset.mem_filter.2 ⟨sub hq, (same q hq).2⟩).trans
      (comp_four F hC')
  · have h1 := comp_low F hC'
    have h2 := fil (Low a b c D g i s)
    omega
  · have h1 := comp_one F hC' (E := Fst a b c D g i) (fst_or H xb xc T B)
    have h2 := fil (Low a b c D g i s)
    have h3 := fil (Fst a b c D g i)
    omega

end

end ChainsQ.Mix
