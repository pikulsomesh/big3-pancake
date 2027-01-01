import MixedLow.Acc
import MixedLow.Good
import MixedAll.Pick

/-! A mixed 3-chain with at most `L` points in three bands and at most `M` points in two bands: a
Hamilton cycle or an almost exact set. -/

namespace MixedLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ChainsQ.Mix hiding almost
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open MixedAll
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
include H I hF xa xb xc T B S R

/-- **A Hamilton cycle or an almost exact set**, for a mixed chain with at most `L` points in three
bands and at most `M` points in two bands. `X` is a small set that contains the other end of every band at a point
of `Z`. -/
theorem ham_or_almost_low (hn : ∃ l, neg l) (hD : Nat.card D = 2 * orderOf (c * b)) {L M : ℕ}
    (hL : {p | Tri (oth a b c D g i) p}.ncard ≤ L) (hDF : (DF a b c D g i).card ≤ M) (x0 : 2 * (i 0 + 1) ≤ orderOf (c * b))
    (hm : 1640 * L + 334 * M + 1000000 ≤ orderOf (c * b)) :
    (∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) ∨
    ∃ Z X : Finset (G ⧸ D), X.card ≤ 30 + L ∧ (∀ p q, Bd a b c D g i p q → p ∈ Z → q ∈ X) ∧
      45 * Chains.err a b D Z ≤ (246 * L + 50 * M + 107683) * orderOf (c * b) ∧
      44 * Fintype.card (G ⧸ D) ≤ 132 * (∑ k, i k + 2) + 940 * L + 410 * M + 450000 := by
  have hYF := card_YF H xb xc T B S
  -- the end, for clusters with an odd number of bags
  have main : ∀ {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)
      (hZ : Fintype.card Z ≤ 2) (hodd : Odd (Nat.card (BagT a b c D g i neg f e)))
      (ham : ∀ S : Finset G, (∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e) →
        JoinsV a b (fun x : G => ChainsQ.Mix.bagOf a b c D g i neg f e (x : G ⧸ D)) S →
        2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg f e) →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x),
      (∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) ∨
      ∃ Z X : Finset (G ⧸ D), X.card ≤ 30 + L ∧ (∀ p q, Bd a b c D g i p q → p ∈ Z → q ∈ X) ∧
        45 * Chains.err a b D Z ≤ (246 * L + 50 * M + 107683) * orderOf (c * b) ∧
        44 * Fintype.card (G ⧸ D) ≤ 132 * (∑ k, i k + 2) + 940 * L + 410 * M + 450000 := by
    intro Z _ f e K hZ hodd ham
    have hM2 : 2 * ((M + 1) / 2) ≤ M + 1 := by omega
    obtain ⟨BB, bU, bO⟩ := bagS_low H xb xc T B S R K hZ hF hD hL hDF (by omega)
      (by omega)
    rw [Nat.card_eq_fintype_card] at hodd
    rcases forest_or_normal Graphic.graphicParity
      (bagsOf (fun t : {t : ManyNeighbours.Hx a b // Usable (trh a b D) (Xm a b c D g i neg e)
        (ChainsQ.Mix.bagOf a b c D g i neg f e) t} => trh a b D t.1)
        (ChainsQ.Mix.bagOf a b c D g i neg f e)) BB.H.card3 hodd with
      ⟨S', s1, s2⟩ | ⟨⟨N⟩⟩
    · left
      obtain ⟨S'', t1, t2, t3⟩ := ManyNeighbours.joins_of_forest H s1 s2
      exact ham S'' (fun s hs p hp h => t1 s hs p hp (mem_Xm.2 (Or.inl h))) t2 t3
    · right
      obtain ⟨Z, A, z1, -, z2, z3, -, z5, -, -, z8⟩ := MixedLow.almost (geoL H xb xc T)
        (deg_hx H xb xc) (ManyNeighbours.cut_hx H hF hD) BB N bU (by omega) bO
        (Q := 4 * (L + 31) + 2 * ((M + 1) / 2) + 2000)
        (K := 246 * (L + 31) + 100 * ((M + 1) / 2) + 100000) rfl rfl (by linarith [hM2])
      refine ⟨Z, Xm a b c D g i neg e, card_Xm H xb xc T B S hL hZ, fun p q h hp => ?_, ?_, ?_⟩
      · by_contra hq
        obtain ⟨h1, h2⟩ := z1 p hp
        have hp0 := Bd_off R h
        have hq0 := Bd_off R h.symm
        have hpq : (Bs a b c D g i) p q := .rel _ _ h
        have e1 : ChainsQ.Mix.bagOf a b c D g i neg f e q = ChainsQ.Mix.bagOf a b c D g i neg f e p := by
          refine Subtype.ext ?_
          simp only [ChainsQ.Mix.bagOf]
          rw [ChainsQ.Mix.lab_off f hp0, ChainsQ.Mix.lab_off f hq0]
          congr 2
          exact (Quotient.sound hpq).symm
        exact Bd.ne H xb xc T B h (Finset.card_le_one.1 h2.le p (mem_bp.2 ⟨h1, rfl⟩) q
          (mem_bp.2 ⟨hq, e1⟩))
      · unfold Chains.err
        have h1 : 100 * ((M + 1) / 2) ≤ 50 * M + 50 := by omega
        have h2 : (246 * (L + 31) + 100 * ((M + 1) / 2) + 100000 + 7) * orderOf (c * b) ≤
            (246 * L + 50 * M + 107683) * orderOf (c * b) := Nat.mul_le_mul_right _ (by omega)
        refine z2.trans ?_
        exact_mod_cast h2
      · omega
  have hlow : {p | Low a b c D g i s p}.ncard ≤ i 0 + i 1 := by
    have := card_low (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (s := s)
    rwa [← BagTree.ncard_setOf] at this
  obtain ⟨l, hl⟩ := hn
  obtain ⟨u, hu, Fu⟩ := pick_P_dbl H xb xc T B (neg := neg) (by omega)
  have hY : {q | ∃ s, (Bs a b c D g i) (nb a b u s : G) q}.ncard ≤ 12 := by
    have h : {q | ∃ s, (Bs a b c D g i) (nb a b u s : G) q} =
        ⋃ s : Bool, {q | (Bs a b c D g i) (nb a b u s : G) q} := by ext q; simp
    have h1 := ncard_iUnion_le' (n := 6) (s := fun t : Bool => {q | (Bs a b c D g i) (nb a b u t : G) q})
      fun t => card_comp H xb xc T B S _
    rw [Fintype.card_bool] at h1
    rw [h]; omega
  obtain ⟨y, hy, Fy⟩ := pick_U_dbl H xb xc T B R hl
    {q | ∃ s, (Bs a b c D g i) (nb a b u s : G) q} (by omega)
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

end MixedLow
