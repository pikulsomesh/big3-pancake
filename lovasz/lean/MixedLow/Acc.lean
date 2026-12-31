import MixedAll.Pick
import MixedLow.Bands
import MixedLow.Bags

/-! The account of the bags of a mixed 3-chain, with losses bounded by the number `L` of points in three
bands and the number `M` of points in two bands. -/

namespace MixedLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ChainsQ.Mix
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open MixedAll
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)
include H xb xc T B S

lemma card_Xm {L : ℕ} (hL : {p | Tri (oth a b c D g i) p}.ncard ≤ L) (hZ : Fintype.card Z ≤ 2) :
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
  rw [Fintype.card_prod, Fintype.card_bool] at h5
  omega

include R K

/-- **The account of the bags**, with at most `L` points in three bands and at most `M` in two
bands. -/
theorem bagS_low (hZ : Fintype.card Z ≤ 2) (hF : BagTree.Free a D)
    (hD : Nat.card D = 2 * orderOf (c * b)) {L M : ℕ} (hL : {p | Tri (oth a b c D g i) p}.ncard ≤ L)
    (hM : (DF a b c D g i).card ≤ M) (h6 : 1000000 ≤ orderOf (c * b))
    (hm : 1200 * L + 300 * M + 650000 ≤ orderOf (c * b)) :
    BagS (fun t : {t : ManyNeighbours.Hx a b // Usable (trh a b D) (Xm a b c D g i neg e)
      (ChainsQ.Mix.bagOf a b c D g i neg f e) t} => trh a b D t.1) (Xm a b c D g i neg e)
      (ChainsQ.Mix.bagOf a b c D g i neg f e)
      (lo (trh a b D) (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e)) (orderOf (c * b))
      (L + 3 * M + 34) (∑ k, i k + 2) (L + 31) ((M + 1) / 2) ∧
    (Finset.univ.filter fun t =>
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e) t).card ≤
        (L + 31) * orderOf (c * b) ∧
    (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e) ∧
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e) t).card ≤
        16 * M := by
  have Γ := geoL H xb xc T
  have hsz := bag_size H xb xc T B S R K
  have hM2 : 2 * ((M + 1) / 2) ≤ M + 1 := by omega
  have hcX : (Xm a b c D g i neg e).card ≤ 30 + L := card_Xm H xb xc T B S hL hZ
  have hYF := card_YF_off H xb xc T B S R K
  have hL0 := card_low (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (s := s)
  have hE := card_fst (a := a) (b := b) (c := c) (D := D) (g := g) (i := i)
  have off : (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e) ∧
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e) t).card ≤
        16 * M := (bad_off_dbl H xb xc T B S K).trans (by omega)
  obtain ⟨l1, l2⟩ := sum_lo Γ off
  have hdm : (Xm a b c D g i neg e).card * orderOf (c * b) ≤ (30 + L) * orderOf (c * b) :=
    Nat.mul_le_mul_right _ hcX
  have er : (L + 31) * orderOf (c * b) = (30 + L) * orderOf (c * b) + orderOf (c * b) := by ring
  have er2 : 2 * (L + 31) * orderOf (c * b) =
      2 * ((30 + L) * orderOf (c * b)) + 2 * orderOf (c * b) := by ring
  refine ⟨?_, by rw [er]; omega, off⟩
  have hsum : ∑ k, i k = i 0 + i 1 + i 2 := Fin.sum_univ_three _
  have t0 := B.turn 0
  have t1 := B.turn 1
  have t2 := B.turn 2
  have fib : ∀ E : Finset (G ⧸ D), ∑ y, (E.filter fun p =>
      ChainsQ.Mix.bagOf a b c D g i neg f e p = y).card = E.card := fun E =>
    (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm
  have fibZ : ∑ y, (Finset.univ.filter fun z : Z =>
      ChainsQ.Mix.bagOf a b c D g i neg f e (tp a b D e (z, true)) = y).card = Fintype.card Z := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.card_univ]
  refine toBagS Γ (deg_hx H xb xc) ?_ (ManyNeighbours.cut_hx H hF hD) h6 (by omega) (by linarith)
    (by omega) (by omega) (by omega) ?_ (fun x => (hsz x).1) (fun p hp => ?_) (by rw [er2]; omega) ?_ ?_
  · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rwa [BagTree.nbrs_card' H hF hD] at h1
  · -- every bag has a point
    have F := inv3 H xb xc T B S
    have base : ∀ p, p ∉ X0 a b c D g i neg e →
        ∃ q, q ∉ Xm a b c D g i neg e ∧ ChainsQ.Mix.bagOf a b c D g i neg f e q =
          ChainsQ.Mix.bagOf a b c D g i neg f e p := by
      intro p hp
      by_cases h : p ∈ Xm a b c D g i neg e
      swap
      · exact ⟨p, h, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_Xm.1 h).resolve_left hp
      have hb := oth_ne H xb xc T B (h1 0)
      set q := oth a b c D g i 0 p
      have hpq : (Bs a b c D g i) p q := .rel _ _ ⟨0, hb⟩
      have hp0 : ¬ OnC a b c D g i neg p := fun h => hp (Or.inl h)
      have hlp : ¬ Low a b c D g i s p := fun h => absurd (F.one p 0 1 h (h1 0) (h1 1)) (by decide)
      have hlq : Low a b c D g i s q := by
        by_contra h3; exact hlp ((F.low 0 p (by decide) (h1 0)).2 h3)
      refine ⟨q, fun h3 => ?_, Subtype.ext ?_⟩
      · rcases mem_Xm.1 h3 with (h3 | ⟨t, h3, -⟩) | ⟨h3, -⟩
        · exact bs_off R hpq hp0 h3
        · exact hp (Or.inr ⟨t, (Bs a b c D g i).trans hpq h3, h2 t⟩)
        · exact absurd (F.one q 0 1 hlq (h3 0) (h3 1)) (by decide)
      · simp only [ChainsQ.Mix.bagOf]
        rw [ChainsQ.Mix.lab_off f hp0, lab_off f (bs_off R hpq hp0)]
        congr 2
        exact (Quotient.sound hpq).symm
    rintro ⟨_, p, rfl⟩
    by_cases hp : p ∈ X0 a b c D g i neg e
    · rcases hp with hp | ⟨q, h1, -⟩
      · refine ⟨tp a b D e (f p, true), tp_not K _, Subtype.ext ?_⟩
        simp only [ChainsQ.Mix.bagOf]
        rw [ChainsQ.Mix.lab_off f (K.off _), con_true K, ChainsQ.Mix.lab_on f hp]
        rfl
      · refine ⟨tp a b D e q, tp_not K _, Subtype.ext ?_⟩
        simp only [ChainsQ.Mix.bagOf]
        have h2 := bs_off R ((Bs a b c D g i).symm h1) (K.off q)
        rw [ChainsQ.Mix.lab_off f (K.off _), lab_off f h2]
        congr 2
        exact (Quotient.sound h1).symm
    · exact base p hp
  · -- lines at `p` that are not usable
    set Y := ((Xm a b c D g i neg e ∪ (YF a b c D g i).filter fun p => p ∉ Xm a b c D g i neg e) ∪
      bp (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e)
        (ChainsQ.Mix.bagOf a b c D g i neg f e p)).erase p with hY
    have hYc : Y.card ≤ L + 3 * M + 34 := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans
        ((Finset.card_union_le _ _).trans ?_)
      have h1 := Finset.card_union_le (Xm a b c D g i neg e)
        ((YF a b c D g i).filter fun p => p ∉ Xm a b c D g i neg e)
      have h2 := (hsz (ChainsQ.Mix.bagOf a b c D g i neg f e p)).1
      omega
    have h1 : (Finset.univ.filter fun t => p ∈ trh a b D t ∧ ¬ Usable (trh a b D)
        (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e) t) ⊆
        Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨-, hpt, hu⟩ := Finset.mem_filter.1 ht
      have key : ∀ q ∈ trh a b D t, q ≠ p → (q ∈ Xm a b c D g i neg e ∨ q ∈ YF a b c D g i) ∨
          q ∈ bp (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e)
            (ChainsQ.Mix.bagOf a b c D g i neg f e p) →
          t ∈ Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t :=
        fun q hq hqp h => Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hqp, Finset.mem_union.2
          (h.imp (fun h => Finset.mem_union.2 ((Classical.em (q ∈ Xm a b c D g i neg e)).imp id fun h' =>
            Finset.mem_filter.2 ⟨h.resolve_left h', h'⟩)) id)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt, hq⟩⟩
      by_cases hx : ∃ q ∈ trh a b D t, q ∈ Xm a b c D g i neg e
      · obtain ⟨q, hq, h⟩ := hx
        exact key q hq (fun h' => hp (h' ▸ h)) (Or.inl (Or.inl h))
      push Not at hx
      obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
          ChainsQ.Mix.bagOf a b c D g i neg f e q = ChainsQ.Mix.bagOf a b c D g i neg f e r ∧ q ≠ r := by
        by_contra hcon
        push Not at hcon
        exact hu ⟨hx, hcon⟩
      by_cases hqp : q = p
      · exact key r hr (fun h => hne (hqp.trans h.symm))
          (Or.inr (mem_bp.2 ⟨hx r hr, by rw [← hqr, hqp]⟩))
      by_cases hrp : r = p
      · exact key q hq hqp (Or.inr (mem_bp.2 ⟨hx q hq, by rw [hqr, hrp]⟩))
      obtain ⟨d, hd, e1, -, -, -⟩ := two_dbl H xb xc T B S K hx hq hr hne hqr
      exact key q hq hqp (Or.inl (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, e1⟩)))
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ 1 fun q hq => ?_)).trans (by rw [smul_eq_mul]; omega))
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, a3, a4⟩ := Finset.mem_filter.1 ht'
    exact Γ.two (Finset.mem_erase.1 hq).1.symm a1 a2 a3 a4
  · refine (Finset.sum_le_sum fun y _ => Nat.sub_le_iff_le_add'.2
      (((hsz y).2.2).trans_eq (by rw [add_assoc, add_assoc]))).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, fib, fib, fibZ]
    omega
  · refine (Finset.sum_le_sum fun y _ => sub_two_le H xb xc T B S R K y).trans ?_
    unfold dbs
    rw [fib]; omega

end

end MixedLow
