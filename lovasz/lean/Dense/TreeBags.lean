import Dense.TreeLines
import Dense.TreeChoice
import Dense.TreeIface

/-! The bags of a 3-chain with few dirty points. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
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
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
include H xb xc T

/-- The hexagons are lines with three points. -/
theorem geoL : GeoL (trh a b D) (orderOf (c * b)) := by
  refine ⟨fun h => ?_, fun p => (deg_hx H xb xc p).le, fun h1 h2 h3 h4 h5 =>
    T h1 (mem_trh.1 h2) (mem_trh.1 h3) (mem_trh.1 h4) (mem_trh.1 h5)⟩
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
  exact (congrArg Finset.card (trh_hx H e)).trans (H.tri_card e)

omit xb xc T in
/-- Common neighbours of two points of a hexagon. -/
lemma com_le {L : ℕ} (hL : ColCommon a D L) (t : ManyNeighbours.Hx a b) :
    ∀ p ∈ trh a b D t, ∀ q ∈ trh a b D t, p ≠ q → (com (trh a b D) p q).card ≤ L := by
  intro p hp q hq hpq
  refine le_trans ?_ (hL p q (nb_of_on H hpq (mem_trh.1 hp) (mem_trh.1 hq)))
  rw [BagTree.ncard_setOf]
  refine Finset.card_le_card fun r hr => ?_
  obtain ⟨⟨t1, h1, h2, h3⟩, t2, h4, h5, h6⟩ := mem_com.1 hr
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, nb_of_on H h3.symm (mem_trh.1 h1) (mem_trh.1 h2),
    nb_of_on H h6.symm (mem_trh.1 h4) (mem_trh.1 h5)⟩

end

/-- the points to avoid -/
noncomputable def Xd [Finite G] (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) : Finset (G ⧸ D) :=
  (Set.toFinite {p | Dirty a b c D g i neg p}).toFinset

lemma mem_Xd [Finite G] {p : G ⧸ D} : p ∈ Xd a b c D g i neg ↔ Dirty a b c D g i neg p := by
  simp [Xd]

lemma card_Xd [Finite G] : (Xd a b c D g i neg).card = dn a b c D g i neg := by
  rw [Xd, ← Set.ncard_eq_toFinset_card {p | Dirty a b c D g i neg p}]; rfl

section
variable {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)
include K

/-- Points of one class have one bag. -/
lemma bag3_of_cl (H : Pts a b c D) (z₀ : Sp a b c D g i neg l₀ σ) {p q : G ⧸ D}
    (hp : ¬ Dirty a b c D g i neg p) (hq : ¬ Dirty a b c D g i neg q)
    (h : cl a b c D g i p = cl a b c D g i q) : bag3 K H z₀ p = bag3 K H z₀ q := by
  unfold bag3
  rw [dite_eq_right hp, dite_eq_right hq]
  exact congrArg _ (congrArg Sum.inl (Subtype.ext h))

/-- The bag of the points of a cluster. -/
lemma bag3_cluster (H : Pts a b c D) (z₀ : Sp a b c D g i neg l₀ σ) {p : G ⧸ D}
    (hp : ¬ Dirty a b c D g i neg p) {z : Sp a b c D g i neg l₀ σ} {s : Bool}
    (h : cl a b c D g i p = cl a b c D g i (nb a b (e z) s : G)) :
    bag3 K H z₀ p = wz K H z := by
  unfold bag3
  rw [dite_eq_right hp]
  cases s
  · exact ph_false K H h
  · rw [ph_other K H fun z' h' => by have := (K.inj (h.symm.trans h')).2; cases this]
    exact Subtype.ext (Subtype.ext h)

lemma cl_of_mem {z : Sp a b c D g i neg l₀ σ} {s : Bool} {q : G ⧸ D}
    (h : q ∈ cl a b c D g i (nb a b (e z) s : G)) :
    cl a b c D g i q = cl a b c D g i (nb a b (e z) s : G) := by
  rcases h with rfl | h
  · rfl
  · exact (cl_band h ((K.ho z).cln s)).symm

end

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)
  (z₀ : Sp a b c D g i neg l₀ σ)

noncomputable instance : Fintype (Sp a b c D g i neg l₀ σ) := Fintype.ofFinite _

noncomputable instance : Fintype (Wt a b c D g i neg l₀ σ e) := Fintype.ofFinite _

/-- the points of the clusters -/
noncomputable def Yc (e : Sp a b c D g i neg l₀ σ → G) : Finset (G ⧸ D) :=
  Finset.univ.filter fun p => ∃ z s, p ∈ cl a b c D g i (nb a b (e z) s : G)

/-- the bag of a band -/
noncomputable def lbd (H : Pts a b c D) (q : Σ k, Fin (i k)) : Wt a b c D g i neg l₀ σ e :=
  bag3 K H z₀ ((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) true : G) : G ⧸ D)

include H xb xc T B

lemma card_Yc : (Yc e).card ≤ Fintype.card (Sp a b c D g i neg l₀ σ) * 8 := by
  have h1 : (Yc e).card ≤ (⋃ t : Sp a b c D g i neg l₀ σ × Bool,
      cl a b c D g i (nb a b (e t.1) t.2 : G)).ncard := by
    rw [Yc, ← BagTree.ncard_setOf]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro p ⟨z, s, h⟩
    exact Set.mem_iUnion.2 ⟨(z, s), h⟩
  have h2 := h1.trans (ncard_iUnion_le' (n := 4) fun t => card_cl H xb xc T B _)
  rw [Fintype.card_prod, Fintype.card_bool] at h2
  omega

include K

/-- The size of a bag that is no cluster: at most two, and two only for a band. -/
lemma bag_small {x : Wt a b c D g i neg l₀ σ e} (hx : ∀ z, wz K H z ≠ x) :
    (bp (Xd a b c D g i neg) (bag3 K H z₀) x).card ≤ 1 +
        (Finset.univ.filter fun q : Σ k, Fin (i k) => lbd K z₀ H q = x).card ∧
      (bp (Xd a b c D g i neg) (bag3 K H z₀) x).card ≤ 2 := by
  set Q := bp (Xd a b c D g i neg) (bag3 K H z₀) x with hQ
  have mQ : ∀ {p}, p ∈ Q → ¬ Dirty a b c D g i neg p ∧ bag3 K H z₀ p = x :=
    fun {p} hp => ⟨fun h => (mem_bp.1 hp).1 (mem_Xd.2 h), (mem_bp.1 hp).2⟩
  have hB : ∀ p ∈ Q, ∀ q ∈ Q, q = p ∨ Bd a b c D g i p q := by
    intro p hp q hq
    rcases bag3_eq K H (mQ hp).1 (mQ hq).1 ((mQ hp).2.trans (mQ hq).2.symm) with
      ⟨z, s, -, h1, -⟩ | h
    · exact absurd ((bag3_cluster K H z₀ (mQ hp).1 (cl_of_mem K h1)).symm.trans (mQ hp).2) (hx z)
    · exact cl_eq h
  have h2 : Q.card ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3⟩ := Finset.two_lt_card.1 hcon
    have b1 := (hB p hp q hq).resolve_left h1.symm
    have b2 := (hB p hp r hr).resolve_left h2.symm
    exact h3 (((clean_iff.1 (mQ hp).1).2 q b1).2.1 r b2).symm
  refine ⟨?_, h2⟩
  rcases (by omega : Q.card ≤ 1 ∨ Q.card = 2) with h | h
  · omega
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.1 h
  have hp : p ∈ Q := by rw [he]; simp
  have hq : q ∈ Q := by rw [he]; simp
  obtain ⟨k, j, s, h0, hj, e1, e2⟩ := (hB p hp q hq).resolve_left hpq.symm
  have : 0 < (Finset.univ.filter fun q : Σ k, Fin (i k) => lbd K z₀ H q = x).card := by
    refine Finset.card_pos.2 ⟨⟨k, ⟨j - 1, by omega⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [lbd, Nat.sub_add_cancel h0]
    cases s
    · rw [← (mQ hq).2, e2]; rfl
    · rw [← (mQ hp).2, e1]
  omega

lemma bag_four (x : Wt a b c D g i neg l₀ σ e) :
    (bp (Xd a b c D g i neg) (bag3 K H z₀) x).card ≤ 4 := by
  by_cases hx : ∃ z, wz K H z = x
  swap
  · push Not at hx
    have := (bag_small H xb xc T B K z₀ hx).2
    omega
  obtain ⟨z, rfl⟩ := hx
  have h1 : bp (Xd a b c D g i neg) (bag3 K H z₀) (wz K H z) ⊆ Finset.univ.filter fun p =>
      p ∈ cl a b c D g i (nb a b (e z) false : G) ∪ cl a b c D g i (nb a b (e z) true : G) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_bp.1 hp
    rw [mem_Xd] at h1
    have h3 : bag3 K H z₀ p = bag3 K H z₀ (nb a b (e z) true : G) := by
      rw [h2, bag3_cluster K H z₀ ((K.ho z).cln true) rfl]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases bag3_eq K H h1 ((K.ho z).cln true) h3 with ⟨z', s, s', h4, h5⟩ | h
    · have h6 := (K.inj ((cl_of_mem K h5))).1
      subst h6
      cases s
      exacts [Or.inl h4, Or.inr h4]
    · exact Or.inr (by rw [← h]; exact Or.inl rfl)
  refine (Finset.card_le_card h1).trans ?_
  rw [← BagTree.ncard_setOf]
  have two : ∀ s, (cl a b c D g i (nb a b (e z) s : G)).ncard ≤ 2 := by
    intro s
    by_contra hcon
    push Not at hcon
    obtain ⟨p, q, r, hp, hq, hr, h1, h2, h3⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).1 hcon
    have key := fun q hq => ((clean_iff.1 ((K.ho z).cln s)).2 q hq).2.1
    rcases hp with rfl | hp
    · exact h3 (key r (hr.resolve_left h2.symm) q (hq.resolve_left h1.symm))
    · rcases hq with rfl | hq
      · exact h2 (key r (hr.resolve_left h3.symm) p hp)
      · exact h1 (key q hq p hp)
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (two false) (two true))

/-- **The lines and bags of a 3-chain with few dirty points.** -/
theorem bagL_curve (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b))
    (cS : Fintype.card (Sp a b c D g i neg l₀ σ) ≤ dn a b c D g i neg + 1) {n : ℕ}
    (hn : 20 * dn a b c D g i neg ≤ n) (hm : 10 ^ 30 * n ≤ orderOf (c * b)) :
    BagL (fun t : {t : ManyNeighbours.Hx a b // Usable (trh a b D) (Xd a b c D g i neg)
      (bag3 K H z₀) t} => trh a b D t.1) (Xd a b c D g i neg) (bag3 K H z₀) (orderOf (c * b))
      n (∑ k, i k) := by
  have d1 := dn_pos H xb xc T B
  have Γ := geoL H xb xc T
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
  refine toBagL Γ (deg_hx H xb xc) ?_ (ManyNeighbours.cut_hx H hF hD) (by omega) hm ?_ ?_ ?_ four
    (fun p hp => ?_) ?_ ?_
  · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rwa [BagTree.nbrs_card' H hF hD] at h1
  · refine (Finset.sum_le_card_nsmul _ _ (orderOf (c * b)) fun k _ => ?_).trans ?_
    · have := B.turn k; omega
    · rw [Finset.card_univ, ZMod.card, smul_eq_mul]
  · rw [card_Xd]; omega
  · rintro ⟨⟨_, p, hp, rfl⟩, hA⟩
    refine ⟨p, fun h => hp (mem_Xd.1 h), ?_⟩
    unfold bag3
    rw [dite_eq_right hp, ph_other K H hA]
  · -- lines that are not usable
    set Y := (Xd a b c D g i neg ∪ Yc e).erase p with hY
    have hYc : Y.card ≤ 20 * dn a b c D g i neg := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans
        ((Finset.card_union_le _ _).trans ?_)
      rw [card_Xd]; omega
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
      have hxn := hx
      clear hx
      obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
          bag3 K H z₀ q = bag3 K H z₀ r ∧ q ≠ r := by
        by_contra hcon
        push Not at hcon
        exact hu ⟨hxn, hcon⟩
      have inY : ∀ {q z s}, q ∈ cl a b c D g i (nb a b (e z) s : G) →
          q ∈ Xd a b c D g i neg ∪ Yc e := fun {q z s} h =>
        Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, z, s, h⟩)
      rcases bag3_eq K H (fun h => hxn q hq (mem_Xd.2 h)) (fun h => hxn r hr (mem_Xd.2 h)) hqr with
        ⟨z, s, s', h2, h3⟩ | h2
      · by_cases hqp : q = p
        · exact key r hr (fun h => hne (hqp.trans h.symm)) (inY h3)
        · exact key q hq hqp (inY h2)
      · -- an exploded hexagon contains a point of the curve
        exfalso
        obtain ⟨k, j, s, h0, hj, e1, e2⟩ := (cl_eq h2).resolve_left hne.symm
        have h3 : t = hx a b (g k * (c * b) ^ j) := T hne (mem_trh.1 hq) (mem_trh.1 hr)
          (by rw [e1]; exact On.nb H _ _) (by rw [e2]; exact On.nb H _ _)
        refine hxn (g k : G ⧸ D) (mem_trh.2 ?_) (mem_Xd.2 (dirtyP H xb xc T B k))
        rw [h3]; exact onP3 H xb xc B k j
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

end Dense
