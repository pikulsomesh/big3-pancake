import ChainsQ.MixBags
import ChainsQ.Almost
import DenseSharp.TreeMain
import Chains.Main

/-! A mixed 3-chain with a small pair value: a Hamilton cycle or an almost exact set. -/

namespace ChainsQ.Mix

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)
include H xb xc T B S K

/-- Few lines off the exceptional points are not usable. -/
lemma bad_off {u : ℕ} (four : ∀ x, (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤ 4)
    (hu : 4 * (i 0 + i 1) ≤ u) :
    (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e) ∧
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) t).card ≤ u := by
  have Γ := geoL H xb xc T
  have h1 : (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e) ∧
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) t) ⊆
      (Finset.univ.filter (Low a b c D g i s)).biUnion fun p =>
        (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) (bagOf a b c D g i neg f e p)).biUnion
          fun q => Finset.univ.filter fun t => p ≠ q ∧ p ∈ trh a b D t ∧ q ∈ trh a b D t := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
        bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e r ∧ q ≠ r := by
      by_contra hcon
      push Not at hcon
      exact h2 ⟨h1, hcon⟩
    rcases two_low_of H xb xc T B S K h1 hq hr hne hqr with h | h
    · exact Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        Finset.mem_biUnion.2 ⟨r, mem_bp.2 ⟨h1 r hr, hqr.symm⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, hq, hr⟩⟩⟩
    · exact Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        Finset.mem_biUnion.2 ⟨q, mem_bp.2 ⟨h1 q hq, hqr⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hne.symm, hr, hq⟩⟩⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul _ _ 4 fun p _ => ?_)).trans ?_)
  · refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 1 fun q _ => ?_)).trans
      (by rw [smul_eq_mul, mul_one]; exact four _)
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a0, a1, a2⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, -, a3, a4⟩ := Finset.mem_filter.1 ht'
    exact Γ.two a0 a1 a2 a3 a4
  · have := card_low (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (s := s)
    rw [smul_eq_mul]; omega

include R

/-- **The account of the bags.** `x` bounds the turns at `P_0` and `P_1`. -/
theorem bagS_mix (hZ : Fintype.card Z ≤ 2) (hF : BagTree.Free a D)
    (hD : Nat.card D = 2 * orderOf (c * b)) {x : ℕ} (x0 : i 0 + 1 ≤ x) (x1 : i 1 + 1 ≤ x)
    (hm : 3500 * x + 1100000 ≤ orderOf (c * b)) :
    BagS (fun t : {t : ManyNeighbours.Hx a b // Usable (trh a b D) (Xm a b c D g i neg e)
      (bagOf a b c D g i neg f e) t} => trh a b D t.1) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e)
      (lo (trh a b D) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e)) (orderOf (c * b))
      (3 * x + 40) (∑ k, i k) (x + 30) x ∧
    (Finset.univ.filter fun t =>
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) t).card ≤
        (x + 30) * orderOf (c * b) ∧
    (Finset.univ.filter fun t => (∀ q ∈ trh a b D t, q ∉ Xm a b c D g i neg e) ∧
      ¬ Usable (trh a b D) (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) t).card ≤ 8 * x := by
  have Γ := geoL H xb xc T
  have hsz := bag_size H xb xc T B S R K
  have hcX : (Xm a b c D g i neg e).card ≤ x + 29 := (card_Xm H xb xc T B S hZ).trans (by omega)
  have hL := card_low (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (s := s)
  have hE := card_fst (a := a) (b := b) (c := c) (D := D) (g := g) (i := i)
  have off := bad_off H xb xc T B S K (u := 8 * x) (fun x => (hsz x).1) (by omega)
  obtain ⟨l1, l2⟩ := sum_lo Γ off
  have hdm : (Xm a b c D g i neg e).card * orderOf (c * b) ≤ (x + 29) * orderOf (c * b) :=
    Nat.mul_le_mul_right _ hcX
  have er : (x + 30) * orderOf (c * b) = (x + 29) * orderOf (c * b) + orderOf (c * b) := by ring
  have er2 : 2 * (x + 30) * orderOf (c * b) =
      2 * ((x + 29) * orderOf (c * b)) + 2 * orderOf (c * b) := by ring
  refine ⟨?_, by rw [er]; omega, off⟩
  have hsum : ∑ k, i k = i 0 + i 1 + i 2 := Fin.sum_univ_three _
  have t0 := B.turn 0
  have t1 := B.turn 1
  have t2 := B.turn 2
  have fib : ∀ E : Finset (G ⧸ D), ∑ y, (E.filter fun p => bagOf a b c D g i neg f e p = y).card =
      E.card := fun E =>
    (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))).symm
  have fibZ : ∑ y, (Finset.univ.filter fun z : Z =>
      bagOf a b c D g i neg f e (tp a b D e (z, true)) = y).card = Fintype.card Z := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      Finset.card_univ]
  refine toBagS Γ (deg_hx H xb xc) ?_ (ManyNeighbours.cut_hx H hF hD) (by omega) (by omega) (by linarith)
    (by omega) (by omega) (by omega) ?_ (fun x => (hsz x).1) (fun p hp => ?_) (by rw [er2]; omega) ?_ ?_
  · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rwa [BagTree.nbrs_card' H hF hD] at h1
  · -- every bag has a point
    have F := inv3 H xb xc T B S
    have base : ∀ p, p ∉ X0 a b c D g i neg e →
        ∃ q, q ∉ Xm a b c D g i neg e ∧ bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e p := by
      intro p hp
      by_cases h : p ∈ Xm a b c D g i neg e
      swap
      · exact ⟨p, h, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_Xm.1 h).resolve_left hp
      -- the low partner of a point in three bands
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
      · simp only [bagOf]
        rw [lab_off f hp0, lab_off f (bs_off R hpq hp0)]
        congr 2
        exact (Quotient.sound hpq).symm
    rintro ⟨_, p, rfl⟩
    by_cases hp : p ∈ X0 a b c D g i neg e
    · rcases hp with hp | ⟨q, h1, -⟩
      · refine ⟨tp a b D e (f p, true), tp_not K _, Subtype.ext ?_⟩
        simp only [bagOf]
        rw [lab_off f (K.off _), con_true K, lab_on f hp]
        rfl
      · refine ⟨tp a b D e q, tp_not K _, Subtype.ext ?_⟩
        simp only [bagOf]
        have h2 := bs_off R ((Bs a b c D g i).symm h1) (K.off q)
        rw [lab_off f (K.off _), lab_off f h2]
        congr 2
        exact (Quotient.sound h1).symm
    · exact base p hp
  · -- lines that are not usable
    set Y := ((Xm a b c D g i neg e ∪ Finset.univ.filter (Low a b c D g i s)) ∪
      bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) (bagOf a b c D g i neg f e p)).erase p with hY
    have hYc : Y.card ≤ 3 * x + 40 := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans
        ((Finset.card_union_le _ _).trans ?_)
      have h1 := Finset.card_union_le (Xm a b c D g i neg e) (Finset.univ.filter (Low a b c D g i s))
      have h2 := (hsz (bagOf a b c D g i neg f e p)).1
      omega
    have h1 : (Finset.univ.filter fun t => p ∈ trh a b D t ∧ ¬ Usable (trh a b D)
        (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) t) ⊆
        Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨-, hpt, hu⟩ := Finset.mem_filter.1 ht
      have key : ∀ q ∈ trh a b D t, q ≠ p → (q ∈ Xm a b c D g i neg e ∨ Low a b c D g i s q) ∨
          q ∈ bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) (bagOf a b c D g i neg f e p) →
          t ∈ Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t :=
        fun q hq hqp h => Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hqp, Finset.mem_union.2
          (h.imp (fun h => Finset.mem_union.2 (h.imp id fun h =>
            Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) id)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt, hq⟩⟩
      by_cases hx : ∃ q ∈ trh a b D t, q ∈ Xm a b c D g i neg e
      · obtain ⟨q, hq, h⟩ := hx
        exact key q hq (fun h' => hp (h' ▸ h)) (Or.inl (Or.inl h))
      push Not at hx
      have hxn := hx
      clear hx
      obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
          bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e r ∧ q ≠ r := by
        by_contra hcon
        push Not at hcon
        exact hu ⟨hxn, hcon⟩
      by_cases hqp : q = p
      · exact key r hr (fun h => hne (hqp.trans h.symm))
          (Or.inr (mem_bp.2 ⟨hxn r hr, by rw [← hqr, hqp]⟩))
      by_cases hrp : r = p
      · exact key q hq hqp (Or.inr (mem_bp.2 ⟨hxn q hq, by rw [hqr, hrp]⟩))
      rcases two_low_of H xb xc T B S K hxn hq hr hne hqr with h | h
      · exact key q hq hqp (Or.inl (Or.inr h))
      · exact key r hr hrp (Or.inl (Or.inr h))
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
  · refine (Finset.sum_le_sum fun y _ => Nat.sub_le_iff_le_add'.2 (hsz y).2.1).trans ?_
    rw [fib]; omega

end

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
include H I hF xa xb xc T B S R

/-- **A Hamilton cycle or an almost exact set**, for a mixed chain with turns at most `x` at `P_0` and
`P_1`. -/
theorem ham_or_almost (hn : ∃ l, neg l) (hD : Nat.card D = 2 * orderOf (c * b)) {x : ℕ}
    (x0 : i 0 + 1 ≤ x) (x1 : i 1 + 1 ≤ x) (hm : 3500 * x + 1100000 ≤ orderOf (c * b)) :
    (∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) ∨
    ∃ Z : Finset (G ⧸ D), 45 * Chains.err a b D Z ≤ (346 * x + 107381) * orderOf (c * b) ∧
      5 * Fintype.card (G ⧸ D) < 18 * orderOf (c * b) := by
  have hsum : ∑ k, i k = i 0 + i 1 + i 2 := Fin.sum_univ_three _
  have t2 := B.turn 2
  -- the end, for clusters with an odd number of bags
  have main : ∀ {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)
      (hZ : Fintype.card Z ≤ 2) (hodd : Odd (Nat.card (BagT a b c D g i neg f e)))
      (ham : ∀ S : Finset G, (∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e) →
        JoinsV a b (fun x : G => bagOf a b c D g i neg f e (x : G ⧸ D)) S →
        2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg f e) →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x),
      (∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) ∨
      ∃ Z : Finset (G ⧸ D), 45 * Chains.err a b D Z ≤ (346 * x + 107381) * orderOf (c * b) ∧
        5 * Fintype.card (G ⧸ D) < 18 * orderOf (c * b) := by
    intro Z _ f e K hZ hodd ham
    obtain ⟨BB, bU, bO⟩ := bagS_mix H xb xc T B S R K hZ hF hD x0 x1 hm
    rw [Nat.card_eq_fintype_card] at hodd
    rcases forest_or_normal Graphic.graphicParity
      (bagsOf (fun t : {t : ManyNeighbours.Hx a b // Usable (trh a b D) (Xm a b c D g i neg e)
        (bagOf a b c D g i neg f e) t} => trh a b D t.1) (bagOf a b c D g i neg f e)) BB.H.card3 hodd with
      ⟨S', s1, s2⟩ | ⟨⟨N⟩⟩
    · left
      obtain ⟨S'', t1, t2, t3⟩ := ManyNeighbours.joins_of_forest H s1 s2
      exact ham S'' (fun s hs p hp h => t1 s hs p hp (mem_Xm.2 (Or.inl h))) t2 t3
    · right
      obtain ⟨Z, A, -, -, z2, z3, z4, z5, z6, z7, z8⟩ := almost (geoL H xb xc T) (deg_hx H xb xc)
        (ManyNeighbours.cut_hx H hF hD) BB N bU (by omega) bO (Q := 6 * x + 2120)
        (K := 346 * x + 107380) (by ring) (by ring) (by linarith)
      refine ⟨Z, ?_, by omega⟩
      unfold Chains.err
      exact_mod_cast z2
  have hlow : {p | Low a b c D g i s p}.ncard ≤ i 0 + i 1 := by
    have := card_low (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (s := s)
    rwa [← BagTree.ncard_setOf] at this
  obtain ⟨l, hl⟩ := hn
  obtain ⟨u, hu, Fu⟩ := pick_P H xb xc T B S (by omega) hlow
  have hY : {q | ∃ s, (Bs a b c D g i) (nb a b u s : G) q}.ncard ≤ 12 := by
    have h : {q | ∃ s, (Bs a b c D g i) (nb a b u s : G) q} =
        ⋃ s : Bool, {q | (Bs a b c D g i) (nb a b u s : G) q} := by ext q; simp
    have h1 := ncard_iUnion_le' (n := 6) (s := fun t : Bool => {q | (Bs a b c D g i) (nb a b u t : G) q})
      fun t => card_comp H xb xc T B S _
    rw [Fintype.card_bool] at h1
    rw [h]; omega
  obtain ⟨y, hy, Fy⟩ := pick_U H xb xc T B S R hl
    {q | ∃ s, (Bs a b c D g i) (nb a b u s : G) q} (by omega) hlow
  have cU := clu_unit (Or.inr ⟨l, hl, hy⟩) Fy
  have cB := clu_bool H T B xb xc hl hu hy Fu Fy
  have e1 := card_VT cU
  have e2 := card_VT cB
  have e3 := card_bags cU
  have e4 := card_bags cB
  rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1 e3
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2 e4
  rcases Nat.even_or_odd (Nat.card (BagT a b c D g i neg (fun _ => ()) fun _ : Unit => y)) with hp | hp
  · refine main cB (by simp) ?_ fun S' h1 h2 h3 => hamilton_bool H I xa xb xc T B R cB h1 h2 h3
    obtain ⟨n, hn⟩ := hp
    exact ⟨n - 1, by omega⟩
  · exact main cU (by simp) hp fun S' h1 h2 h3 => hamilton_unit H I xa xb xc T B R cU h1 h2 h3

end

end ChainsQ.Mix
