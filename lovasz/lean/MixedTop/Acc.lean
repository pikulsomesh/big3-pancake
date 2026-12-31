import MixedLow.Acc
import MixedTop.Near

/-! The account of the bags of a mixed 3-chain with weaker conditions, and the cut bounds that it
needs. -/

namespace MixedTop

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ChainsQ.Mix
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open MixedAll MixedLow
open HardCase.Pts (cr)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

/-- The cut bound for lines, from the one for triples. -/
lemma cr_lines [Fintype G] (H : Pts a b c D) (C : Finset (G ⧸ D)) :
    cr a b D C ≤ (Finset.univ.filter fun t : ManyNeighbours.Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C).card * 6 := by
  set L := Finset.univ.filter fun t : ManyNeighbours.Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C
  have h5 : cr a b D C = (Finset.univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧
      ∃ p ∈ tri a b D e, p ∉ C).card := by rw [Explode.cr_def]
  rw [h5, Finset.card_eq_sum_card_fiberwise (f := fun e => hx a b e) (t := L)]
  · refine Finset.sum_le_card_nsmul _ _ 6 fun h _ => ?_
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
    refine (Finset.card_le_card fun x hx' => ?_).trans (card_hx H e)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx').2⟩
  · intro e he
    have := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [trh_hx H]; exact this

/-- If a set and its complement both have at least `2 m / 3` points, then at least `4 m² / 9` lines
cross. -/
lemma cut_third [Fintype G] (H : Pts a b c D) (hF : BagTree.Free a D)
    (hD : Nat.card D = 2 * orderOf (c * b)) (C : Finset (G ⧸ D))
    (h1 : 2 * orderOf (c * b) ≤ 3 * C.card) (h2 : 2 * orderOf (c * b) ≤ 3 * Cᶜ.card) :
    4 * (orderOf (c * b) * orderOf (c * b)) ≤ 9 * (Finset.univ.filter fun t : ManyNeighbours.Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C).card := by
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have hd := BagTree.nbrs_card' H hF hD
  have h3 := H.cut_ninth (by omega) C (by omega) (by rw [hd]; exact h2.trans (le_of_eq (by congr!)))
  rw [hd, hD] at h3
  have h4 := cr_lines H C
  have h6 : 2 * (2 * orderOf (c * b)) * (3 * (2 * orderOf (c * b))) =
    24 * (orderOf (c * b) * orderOf (c * b)) := by ring
  omega

/-- If a set and its complement both have at least `m / 50` points, then at least `m² / 100` lines
cross. -/
lemma cut_small [Fintype G] (H : Pts a b c D) (hF : BagTree.Free a D)
    (hD : Nat.card D = 2 * orderOf (c * b)) (C : Finset (G ⧸ D))
    (h1 : orderOf (c * b) ≤ 50 * C.card) (h2 : orderOf (c * b) ≤ 50 * Cᶜ.card) :
    orderOf (c * b) * orderOf (c * b) ≤ 100 * (Finset.univ.filter fun t : ManyNeighbours.Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C).card := by
  have hd := BagTree.nbrs_card' H hF hD
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have h9 := cut_third H hF hD C
  have h4 := cr_lines H C
  have hge := fun B => H.cr_ge (A := B)
  rw [hd] at hge
  rw [show 3 * Nat.card D = orderOf (c * b) * 6 by omega] at hge
  set n := orderOf (c * b)
  have hco : cr a b D Cᶜ = cr a b D C := by
    rw [← HardCase.Pts.cr_compl C]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 50 * B.card → B.card ≤ n → n * (n * 6) ≤ 100 * cr a b D B := by
    intro B h1 h2
    have h3 := hge B
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk, Nat.add_sub_cancel] at h3
    have h4 : (k + 1) * k * (n * 6) ≤ (k + 1) * n * (n * 6) := by
      gcongr; omega
    have h5 : (k + 1) * (n * 6) * (2 * n) = 2 * ((k + 1) * n * (n * 6)) := by ring
    have h6 : (k + 1) * n * (n * 6) ≤ 2 * n * cr a b D B := by
      have : cr a b D B * (2 * n) = 2 * n * cr a b D B := by ring
      omega
    have h7 : n * ((k + 1) * (n * 6)) ≤ n * (2 * cr a b D B) := by
      calc _ = (k + 1) * n * (n * 6) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
    have h9 : n * (n * 6) ≤ 50 * (k + 1) * (n * 6) := Nat.mul_le_mul_right _ (by omega)
    have h10 : 50 * (k + 1) * (n * 6) = 50 * ((k + 1) * (n * 6)) := by ring
    omega
  have e6 : n * (n * 6) = 6 * (n * n) := by ring
  by_cases h3 : C.card ≤ n
  · have := key C h1 h3; omega
  by_cases h5 : Cᶜ.card ≤ n
  · have := key Cᶜ h2 h5
    rw [hco] at this; omega
  have := h9 (by omega) (by omega)
  omega

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)
include H xb xc T B S

include R K

/-- **The account of the bags**, with at most `L` points in three bands and at most `M` in two
bands. -/
theorem bagT_low (hZ : Fintype.card Z ≤ 2) (hF : BagTree.Free a D)
    (hD : Nat.card D = 2 * orderOf (c * b)) {L M : ℕ} (hL : {p | Tri (oth a b c D g i) p}.ncard ≤ L)
    (hM : (DF a b c D g i).card ≤ M) (h6 : 1000000 ≤ orderOf (c * b))
    (hL1 : 149 * (L + 32) ≤ orderOf (c * b)) (hM1 : 14 * (M + 1) ≤ orderOf (c * b))
    (hm : 40 * L + 10 * M + 21300 ≤ orderOf (c * b))
    (hn : 1000 * (L + 3 * M + 34) ≤ 213 * orderOf (c * b)) :
    BagW (fun t : {t : ManyNeighbours.Hx a b // Usable (trh a b D) (Xm a b c D g i neg e)
      (ChainsQ.Mix.bagOf a b c D g i neg f e) t} => trh a b D t.1) (Xm a b c D g i neg e)
      (ChainsQ.Mix.bagOf a b c D g i neg f e)
      (lo (trh a b D) (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e)) (orderOf (c * b))
      (L + 3 * M + 34) (∑ k, i k + 2) (L + 32) ((M + 1) / 2) ∧
    (Finset.univ.filter fun t =>
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (ChainsQ.Mix.bagOf a b c D g i neg f e) t).card ≤
        (L + 32) * orderOf (c * b) ∧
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
  have er : (L + 32) * orderOf (c * b) = (30 + L) * orderOf (c * b) + 2 * orderOf (c * b) := by ring
  have er2 : 2 * (L + 32) * orderOf (c * b) =
      2 * ((30 + L) * orderOf (c * b)) + 4 * orderOf (c * b) := by ring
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
  refine toBagW Γ (deg_hx H xb xc) ?_ (cut_small H hF hD) h6 hn (by linarith) hL1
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

end MixedTop
