import ChainsQ.MixAcc

/-! The bags of a mixed 3-chain, counted by the points in two bands instead of the turns. A component
of the band graph without a point in two bands is one point or one band. -/

namespace MixedAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ChainsQ.Mix
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

/-- The points in two bands, as a finite set. -/
noncomputable def DF [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) :
    Finset (G ⧸ D) :=
  Finset.univ.filter fun p => p ∈ Dbl a b c D g i

/-- The points of the components that contain a point in two bands. -/
noncomputable def YF [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) :
    Finset (G ⧸ D) :=
  Finset.univ.filter fun p => ∃ d ∈ Dbl a b c D g i, (Bs a b c D g i) p d

/-- A component without a point in two bands: one point or one band. -/
lemma bs_cases {p q : G ⧸ D} (h : (Bs a b c D g i) p q)
    (hD : ∀ d, (Bs a b c D g i) p d → d ∉ Dbl a b c D g i) : q = p ∨ Bd a b c D g i p q := by
  have key : ∀ p q, Relation.EqvGen (Bd a b c D g i) p q →
      (∀ d, Relation.EqvGen (Bd a b c D g i) p d → d ∉ Dbl a b c D g i) →
      q = p ∨ Bd a b c D g i p q := by
    intro p q h
    induction h with
    | rel x y h => exact fun _ => Or.inr h
    | refl x => exact fun _ => Or.inl rfl
    | symm x y h ih =>
      intro hy
      rcases ih fun d hd => hy d (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hd) with
        h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr h1.symm
    | trans x y z h1 h2 ih1 ih2 =>
      intro hx
      have hy : ∀ d, Relation.EqvGen (Bd a b c D g i) y d → d ∉ Dbl a b c D g i :=
        fun d hd => hx d (Relation.EqvGen.trans _ _ _ h1 hd)
      rcases ih1 hx with rfl | e1 <;> rcases ih2 hy with rfl | e2
      · exact Or.inl rfl
      · exact Or.inr e2
      · exact Or.inr e1
      · by_cases hzx : z = x
        · exact Or.inl hzx
        · exact absurd ⟨x, z, e1.symm, e2, hzx⟩ (hy y (Relation.EqvGen.refl _))
  exact key p q h hD

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)

include H xb xc T B S

/-- The non-`Tri` points of a component. -/
lemma comp_nt (p : G ⧸ D) :
    ((Finset.univ.filter fun q => (Bs a b c D g i) p q).filter
      fun q => ¬ Tri (oth a b c D g i) q).card ≤ 4 :=
  comp_four (inv3 H xb xc T B S) fun x hx y hy => bs_root H xb xc T B S ((Bs a b c D g i).trans
    ((Bs a b c D g i).symm (Finset.mem_filter.1 hx).2) (Finset.mem_filter.1 hy).2)

lemma card_YF : (YF a b c D g i).card ≤ 6 * (DF a b c D g i).card := by
  have h : YF a b c D g i ⊆ (DF a b c D g i).biUnion fun d =>
      Finset.univ.filter fun q => (Bs a b c D g i) d q := by
    intro p hp
    obtain ⟨d, hd, h⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_biUnion.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Bs a b c D g i).symm h⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ 6 fun d _ => ?_
  have := card_comp H xb xc T B S d
  rwa [BagTree.ncard_setOf] at this

/-- The points in three bands, from common neighbours. -/
lemma card_tri_col {L : ℕ} (hL : ColCommon a D L) : {p | Tri (oth a b c D g i) p}.ncard ≤ L := by
  have h1 := col_card H xb xc T B hL 0
  rw [show (0 : ZMod 3) + 1 = 1 by decide] at h1
  refine le_trans (Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _)) h1
  exact ⟨BK3.nbr H xb xc T B (oth_ne H xb xc T B (hp 0)),
    BK3.nbr H xb xc T B (oth_ne H xb xc T B (hp 1))⟩

lemma card_Xm_col {L : ℕ} (hL : ColCommon a D L) (hZ : Fintype.card Z ≤ 2) :
    (Xm a b c D g i neg e).card ≤ 30 + L := by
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
  have h6 := card_tri_col H xb xc T B S hL
  rw [Fintype.card_prod, Fintype.card_bool] at h5
  omega

include K

/-- Two points of one bag on a line off the exceptional points: both lie in a component with a point
in two bands, and neither is in three bands. -/
lemma two_dbl {t : ManyNeighbours.Hx a b} (hoff : ∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e)
    {p q : G ⧸ D} (hp : p ∈ trh a b D t) (hq : q ∈ trh a b D t) (hne : p ≠ q)
    (h : bagOf a b c D g i neg f e p = bagOf a b c D g i neg f e q) :
    ∃ d ∈ Dbl a b c D g i, (Bs a b c D g i) p d ∧ (Bs a b c D g i) q d ∧
      ¬ Tri (oth a b c D g i) p ∧ ¬ Tri (oth a b c D g i) q := by
  rcases bag_eq K (hoff p hp) (hoff q hq) h with ⟨z, s₁, s₂, rfl, rfl⟩ | ⟨c1, c2, h1⟩
  · exact absurd (mem_Xm.2 (Or.inl (Or.inl (K.onC z)))) (hoff _ (clu_line H xb xc T B K hne hp hq))
  by_cases hD : ∀ d, (Bs a b c D g i) p d → d ∉ Dbl a b c D g i
  · exfalso
    rcases bs_cases h1 hD with h2 | ⟨k, j, s', h0, hj, e1, e2⟩
    · exact hne h2.symm
    · have h3 : t = hx a b (g k * (c * b) ^ j) := T hne (mem_trh.1 hp) (mem_trh.1 hq)
        (by rw [e1]; exact On.nb H _ _) (by rw [e2]; exact On.nb H _ _)
      refine hoff (g k : G ⧸ D) (mem_trh.2 ?_) (mem_Xm.2 (Or.inl (Or.inl (Or.inl ⟨k, rfl⟩))))
      rw [h3]; exact onP3 H xb xc B k j
  push Not at hD
  obtain ⟨d, h2, h3⟩ := hD
  exact ⟨d, h3, h2, (Bs a b c D g i).trans ((Bs a b c D g i).symm h1) h2,
    fun h4 => hoff p hp (mem_Xm.2 (Or.inr ⟨h4, c1⟩)), fun h4 => hoff q hq (mem_Xm.2 (Or.inr ⟨h4, c2⟩))⟩

/-- Few lines off the exceptional points are not usable. -/
lemma bad_off_dbl :
    (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e) ∧
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) t).card ≤
        16 * (DF a b c D g i).card := by
  have Γ := geoL H xb xc T
  let C : G ⧸ D → Finset (G ⧸ D) := fun d =>
    (Finset.univ.filter fun q => (Bs a b c D g i) d q).filter fun q => ¬ Tri (oth a b c D g i) q
  have h1 : (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e) ∧
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) t) ⊆
      (DF a b c D g i).biUnion fun d => (C d ×ˢ C d).biUnion fun x =>
        Finset.univ.filter fun t => x.1 ≠ x.2 ∧ x.1 ∈ trh a b D t ∧ x.2 ∈ trh a b D t := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
        bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e r ∧ q ≠ r := by
      by_contra hcon
      push Not at hcon
      exact h2 ⟨h1, hcon⟩
    obtain ⟨d, hd, e1, e2, n1, n2⟩ := two_dbl H xb xc T B S K h1 hq hr hne hqr
    refine Finset.mem_biUnion.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩,
      Finset.mem_biUnion.2 ⟨(q, r), Finset.mem_product.2 ⟨?_, ?_⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hq, hr⟩⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Bs a b c D g i).symm e1⟩, n1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Bs a b c D g i).symm e2⟩, n2⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ 16 fun d _ => ?_
  refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ?_)).trans ?_
  · rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a0, a1, a2⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, -, a3, a4⟩ := Finset.mem_filter.1 ht'
    exact Γ.two a0 a1 a2 a3 a4
  · have h2 := comp_nt H xb xc T B S d
    rw [Finset.card_product, smul_eq_mul, mul_one]
    exact (Nat.mul_le_mul h2 h2).trans (by norm_num)

include R in
/-- A bag with more than two points contains a point in two bands. -/
lemma bag_dbl (x : BagT a b c D g i neg f e)
    (h3 : 3 ≤ (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card) :
    ∃ d ∈ DF a b c D g i, bagOf a b c D g i neg f e d = x := by
  set C := bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x with hC
  obtain ⟨p, hp⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨p1, p2⟩ := mem_bp.1 hp
  -- all points of the bag are in the component of `p`
  have same : ∀ q ∈ C, (Bs a b c D g i) p q := by
    intro q hq
    obtain ⟨q1, q2⟩ := mem_bp.1 hq
    rcases bag_eq K p1 q1 (p2.trans q2.symm) with ⟨z, s₁, s₂, rfl, rfl⟩ | ⟨-, -, h1⟩
    · exfalso
      have h4 : C ⊆ {tp a b D e (z, false), tp a b D e (z, true)} := by
        intro r hr
        obtain ⟨r1, r2⟩ := mem_bp.1 hr
        rcases bag_eq K p1 r1 (p2.trans r2.symm) with ⟨z', s₃, s₄, h5, rfl⟩ | ⟨h5, -, -⟩
        · have h6 := K.sep _ _ (Quotient.exact (congrArg (Quotient.mk (Bs a b c D g i)) h5))
          obtain rfl : z = z' := congrArg Prod.fst h6
          cases s₄ <;> simp
        · exact absurd rfl (h5 (z, s₁))
      have := (Finset.card_le_card h4).trans Finset.card_le_two
      omega
    · exact h1
  have hp0 : ¬ OnC a b c D g i neg p := fun h => p1 (mem_Xm.2 (Or.inl (Or.inl h)))
  by_cases hD : ∀ d, (Bs a b c D g i) p d → d ∉ Dbl a b c D g i
  · exfalso
    obtain ⟨q, hq, r, hr, hqr, hq', hr'⟩ : ∃ q ∈ C, ∃ r ∈ C, q ≠ r ∧ q ≠ p ∧ r ≠ p := by
      obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.1 (by
        rw [Finset.card_erase_of_mem hp]; omega : 1 < (C.erase p).card)
      exact ⟨q, Finset.mem_of_mem_erase hq, r, Finset.mem_of_mem_erase hr, hqr,
        Finset.ne_of_mem_erase hq, Finset.ne_of_mem_erase hr⟩
    have e1 := (bs_cases (same q hq) hD).resolve_left hq'
    have e2 := (bs_cases (same r hr) hD).resolve_left hr'
    exact hD p (Setoid.refl' _ p) ⟨q, r, e1, e2, hqr.symm⟩
  push Not at hD
  obtain ⟨d, h1, h2⟩ := hD
  refine ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, Eq.trans (Subtype.ext ?_) p2⟩
  simp only [ChainsQ.Mix.bagOf]
  rw [lab_off f hp0, lab_off f (bs_off R h1 hp0)]
  congr 2
  exact (Quotient.sound h1).symm

end

end MixedAll
