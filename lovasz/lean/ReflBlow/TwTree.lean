import ReflDense.Bags
import OddSharp.ReflBags
import ReflBlow.TwLines
import ReflBlow.TwShort
import ReflSharp.TwCut
import ManyNeighbours.Group

/-! The tree of hexagons on the cycles of the 2-factor, if points on a common hexagon have few common
neighbours, as in `OddSharp` with the lines lost by all points together. -/

namespace ReflBlow.Odd.Tw

set_option linter.unusedSectionVars false

open ReflDense hiding nbr mem_nbr GeoL BagL geoL toBagL contra tree_col tree_of_red_col
open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open OddSharp (geoL nbr mem_nbr)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R

/-- **The tree on bags.** A bag is a clean point, or the two ends of a band; at most `T` hexagons at
a point outside `X₀` are over a band. -/
theorem tree_col {V : Type u} [Fintype V] {X₀ : Finset (G ⧸ D)} {bag : G ⧸ D → V}
    (surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x) (hP : ∀ k, (g k : G ⧸ D) ∈ X₀)
    (hsm : ∀ p q, p ∉ X₀ → q ∉ X₀ → bag p = bag q → Sm a b c D g i p q)
    (huniq : ∀ p q q', p ∉ X₀ → Bd a b c D g i p q → Bd a b c D g i p q' → q' = q)
    {L T M N : ℕ} (hL : ColCommon a D L) (hX : X₀.card ≤ M)
    (hT : ∀ v : G, (v : G ⧸ D) ∉ X₀ → (Nn a b c D g i v).card ≤ T)
    (hN : 2 * M + 2 + T ≤ N) (hMd : 70 * (2 * M + 164) ≤ orderOf (c * b))
    (hLN : 70 * (2 * M + 164) + 160 * L ≤ orderOf (c * b) ∨ ∀ k, 400 * i k ≤ 90 * orderOf (c * b))
    (hm6 : 24000 ≤ orderOf (c * b)) (hm : 8 * N ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      JoinsV a b (fun x : G => bag (x : G ⧸ D)) S ∧ 2 * S.card + 1 ≤ Nat.card V := by
  set m := orderOf (c * b) with hmdef
  let tr : {t : Hx a b // Usable (trh a b D) X₀ bag t} → Finset (G ⧸ D) := fun t => trh a b D t.1
  let Np : ZMod 2 → Finset (G ⧸ D) := fun k => Finset.univ.filter fun p => Nb a D (g k : G ⧸ D) p
  have cNp : ∀ k, (Np k).card ≤ m := fun k => nbs_card H E (g k)
  have mNp : ∀ {k p}, p ∈ Np k ↔ Nb a D (g k : G ⧸ D) p := fun {k p} => by simp [Np]
  -- the points of a bag
  have bag2 : ∀ {p q}, p ∉ X₀ → q ∉ X₀ → bag p = bag q → q ≠ p → ∃ k, p ∈ Np k := by
    intro p q hp hq h hne
    obtain ⟨k, hk⟩ := (hsm p q hp hq h).resolve_left hne
    exact ⟨k, mNp.2 (hk.nbr H xb xc E R)⟩
  have two : ∀ x, (bp X₀ bag x).card ≤ 2 := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, q, hq, s, hs, h1, h2, h3⟩ := Finset.two_lt_card.1 hcon
    obtain ⟨p1, p2⟩ := mem_bp.1 hp
    obtain ⟨q1, q2⟩ := mem_bp.1 hq
    obtain ⟨s1, s2⟩ := mem_bp.1 hs
    have b1 := (hsm p q p1 q1 (p2.trans q2.symm)).resolve_left h1.symm
    have b2 := (hsm p s p1 s1 (p2.trans s2.symm)).resolve_left h2.symm
    exact h3 (huniq p q s p1 b1 b2).symm
  -- the lines that are not usable
  have near : ∀ p, p ∉ X₀ → (Finset.univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t).card ≤ N := by
    intro p hp
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective p
    let Q := X₀ ∪ (bp X₀ bag (bag (v : G ⧸ D))).erase (v : G ⧸ D)
    have hvb : (v : G ⧸ D) ∈ bp X₀ bag (bag (v : G ⧸ D)) := mem_bp.2 ⟨hp, rfl⟩
    have cQ : Q.card ≤ M + 1 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add hX ?_)
      rw [Finset.card_erase_of_mem hvb]
      have := two (bag (v : G ⧸ D)); omega
    have h : (Finset.univ.filter fun t : Hx a b =>
        (v : G ⧸ D) ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t) ⊆
        (Q.biUnion fun q => Finset.univ.filter fun t : Hx a b => (v : G ⧸ D) ≠ q ∧
          ((v : G ⧸ D) ∈ trh a b D t ∧ q ∈ trh a b D t)) ∪
          (Nn a b c D g i v).image fun j => hx a b (v * (c * b) ^ j) := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ht
      have key : ∀ q ∈ Q, (v : G ⧸ D) ≠ q → q ∈ trh a b D t → t ∈
          (Q.biUnion fun q => Finset.univ.filter fun t : Hx a b => (v : G ⧸ D) ≠ q ∧
            ((v : G ⧸ D) ∈ trh a b D t ∧ q ∈ trh a b D t)) ∪
            (Nn a b c D g i v).image fun j => hx a b (v * (c * b) ^ j) := fun q hq hne h =>
        Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨q, hq,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, h1, h⟩⟩)
      by_cases h3 : ∃ q ∈ trh a b D t, q ∈ X₀
      · obtain ⟨q, h3, h4⟩ := h3
        exact key q (Finset.mem_union_left _ h4) (fun h => hp (by rw [h]; exact h4)) h3
      push Not at h3
      obtain ⟨p, hpt, q, hqt, hpq, hne⟩ : ∃ p ∈ trh a b D t, ∃ q ∈ trh a b D t,
          bag p = bag q ∧ p ≠ q := by
        by_contra hcon
        push Not at hcon
        exact h2 ⟨h3, hcon⟩
      by_cases e1 : (v : G ⧸ D) = p
      · refine key q (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by rw [e1]; exact hne.symm,
          mem_bp.2 ⟨h3 q hqt, by rw [e1]; exact hpq.symm⟩⟩)) (by rw [e1]; exact hne) hqt
      by_cases e2 : (v : G ⧸ D) = q
      · refine key p (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by rw [e2]; exact hne,
          mem_bp.2 ⟨h3 p hpt, by rw [e2]; exact hpq⟩⟩)) (by rw [e2]; exact hne.symm) hpt
      obtain ⟨j, hj, rfl⟩ := hx_at H xb xc (mem_trh.1 h1)
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_filter.2
        ⟨Finset.mem_range.2 hj, ?_⟩, rfl⟩)
      obtain ⟨s, hs⟩ := on_nb H (mem_trh.1 hpt) (by rw [p_pow H]; exact Ne.symm e1)
      obtain ⟨s', hs'⟩ := on_nb H (mem_trh.1 hqt) (by rw [p_pow H]; exact Ne.symm e2)
      have hB := (hsm p q (h3 p hpt) (h3 q hqt) hpq).resolve_left hne.symm
      rw [hs, hs'] at hB
      cases s <;> cases s'
      · exact absurd (hs.trans hs'.symm) hne
      · exact hB
      · exact hB.symm
      · exact absurd (hs.trans hs'.symm) hne
    refine ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans ?_
    have h4 : (Q.biUnion fun q => Finset.univ.filter fun t : Hx a b => (v : G ⧸ D) ≠ q ∧
          ((v : G ⧸ D) ∈ trh a b D t ∧ q ∈ trh a b D t)).card ≤ Q.card * 2 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 2 fun q _ => ?_)
      by_cases h : (v : G ⧸ D) = q
      · simp [h]
      · refine (Finset.card_le_card fun t ht => ?_).trans (two_lines H E h)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.2⟩
    have h5 := (Finset.card_image_le (s := Nn a b c D g i v)
      (f := fun j => hx a b (v * (c * b) ^ j))).trans (hT v hp)
    omega
  -- the number of pairs
  have c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ 2 * m := by
    have h1 : ∀ x, (bp X₀ bag x).card - 1 ≤ ((Np 0 ∪ Np 1).filter fun p => bag p = x).card := by
      intro x
      rcases Nat.lt_or_ge 1 (bp X₀ bag x).card with h | h
      · refine (Nat.sub_le _ _).trans (Finset.card_le_card fun p hp => ?_)
        obtain ⟨q, hq, hne⟩ := Finset.exists_mem_ne h p
        obtain ⟨p1, p2⟩ := mem_bp.1 hp
        obtain ⟨q1, q2⟩ := mem_bp.1 hq
        refine Finset.mem_filter.2 ⟨?_, p2⟩
        obtain ⟨k, hk⟩ := bag2 p1 q1 (p2.trans q2.symm) hne
        rcases t2 0 k with rfl | rfl
        exacts [Finset.mem_union_left _ hk, Finset.mem_union_right _ hk]
      · omega
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.card_eq_sum_card_fiberwise (f := bag) fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)]
    have := Finset.card_union_le (Np 0) (Np 1)
    have := cNp 0
    have := cNp 1
    omega
  have hPc : m ≤ Fintype.card (G ⧸ D) := by
    rw [hmdef, ← nbrs_card2 H E hD, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have a1 : 2 * X₀.card + 24 ≤ 2 * M + 24 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hX) 24
  have a2 : 70 * (2 * M + 24 + 140) ≤ m := le_of_eq_of_le (by ring) hMd
  have B : BagL tr X₀ bag m N (2 * M + 24) (2 * m) :=
    toBagL (geoL H xb xc E) (deg_hx H xb xc) hPc (ReflSharp.Tw.cut_sixteen H E hD) hm6 hm a1 a2 surj
      two near c2
  rcases forest_or_normal Graphic.graphicParity (fun t => (tr t).image bag) B.H.card3 hodd with
    ⟨S, s1, s2⟩ | hNm
  · exact ManyNeighbours.joins_of_forest H s1 s2
  obtain ⟨Nm⟩ := hNm
  exfalso
  have adj : ∀ {p q}, q ∈ nbr tr p → Nb a D p q := by
    intro p q h
    obtain ⟨h1, t, h2, h3⟩ := mem_nbr.1 h
    exact nb_of_on H h1.symm (mem_trh.1 h2) (mem_trh.1 h3)
  have cL : ∀ (p q : G ⧸ D) (S : Finset (G ⧸ D)), Nb a D p q →
      (∀ s ∈ S, Nb a D p s ∧ Nb a D q s) → S.card ≤ L := by
    intro p q S h h'
    refine le_trans ?_ (hL p q h)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun s hs => h' s hs) (Set.toFinite _)
  have hNN : ∀ k, ∀ S ∈ Np k, (Np k ∩ nbr tr S).card ≤ L := fun k S hS =>
    cL (g k) S _ (mNp.1 hS) fun s hs => ⟨mNp.1 (Finset.mem_inter.1 hs).1,
      adj (Finset.mem_inter.1 hs).2⟩
  have hLL : ∀ p q, q ∈ nbr tr p → (nbr tr p ∩ nbr tr q).card ≤ L := fun p q h => cL p q _ (adj h)
    fun s hs => ⟨adj (Finset.mem_inter.1 hs).1, adj (Finset.mem_inter.1 hs).2⟩
  have sup : ∀ p, p ∉ X₀ → p ∉ Np 0 → p ∉ Np 1 → wt' X₀ bag (bag p) = 1 := by
    intro p hp h0 h1
    have hpb : p ∈ bp X₀ bag (bag p) := mem_bp.2 ⟨hp, rfl⟩
    refine le_antisymm (Finset.card_le_one.2 fun q hq q' hq' => ?_) (Finset.card_pos.2 ⟨p, hpb⟩)
    have key : ∀ q ∈ bp X₀ bag (bag p), q = p := by
      intro q hq
      obtain ⟨q1, q2⟩ := mem_bp.1 hq
      by_contra hne
      obtain ⟨k, hk⟩ := bag2 hp q1 q2.symm hne
      rcases t2 0 k with rfl | rfl
      exacts [h0 hk, h1 hk]
    rw [key q hq, key q' hq']
  rcases hLN with hLN | hLN
  · have hadj : Nb a D (g 0 : G ⧸ D) (g (0 + 1) : G ⧸ D) := by
      by_cases h : neg 0
      · refine ⟨g 0 * (c * b) ^ (i 0 + 1), p_pow H _ _, ?_⟩
        rw [R.next' 0 h, nxt, ← H.pb (g 0 * (c * b) ^ (i 0 + 1) * a)]
        congr 1
        have h1 : a * b = b * a * b * a := by
          rw [← H.braid, mul_assoc, H.a2, mul_one]
        simp only [mul_assoc] at h1 ⊢
        rw [h1]
      · refine ⟨g 0 * (c * b) ^ (i 0 + 1) * b, by rw [H.pb, p_pow H], ?_⟩
        rw [R.next 0 h, nxt]
    exact contra B Nm (Np := Np 0) (Nq := Np 1) (L := L) hLL sup (hNN 0) (hNN 1) (cNp 0) (cNp 1)
      (cL (g 0) (g (0 + 1)) _ hadj fun s hs => ⟨mNp.1 (Finset.mem_inter.1 hs).1,
        mNp.1 (Finset.mem_inter.1 hs).2⟩) (le_of_eq_of_le (by ring) hLN)
  -- the points of the bands
  let Bk : ZMod 2 → Finset (G ⧸ D) := fun k => (Finset.Icc 1 (i k) ×ˢ (Finset.univ : Finset Bool)).image
    fun t => ((nb a b (g k * (c * b) ^ t.1) t.2 : G) : G ⧸ D)
  have cBk : ∀ k, (Bk k).card ≤ 2 * i k := fun k => by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.card_Icc]
    omega
  have sup' : ∀ p, p ∉ X₀ → p ∉ Bk 0 → p ∉ Bk 1 → wt' X₀ bag (bag p) = 1 := by
    intro p hp h0 h1
    have hpb : p ∈ bp X₀ bag (bag p) := mem_bp.2 ⟨hp, rfl⟩
    refine le_antisymm (Finset.card_le_one.2 fun q hq q' hq' => ?_) (Finset.card_pos.2 ⟨p, hpb⟩)
    have key : ∀ q ∈ bp X₀ bag (bag p), q = p := by
      intro q hq
      obtain ⟨q1, q2⟩ := mem_bp.1 hq
      by_contra hne
      obtain ⟨k, j, s, j0, hj, e1, -⟩ := (hsm p q hp q1 q2.symm).resolve_left hne
      have hk : p ∈ Bk k := Finset.mem_image.2 ⟨(j, s), Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨j0, hj⟩, Finset.mem_univ _⟩, e1.symm⟩
      rcases t2 0 k with rfl | rfl
      exacts [h0 hk, h1 hk]
    rw [key q hq, key q' hq']
  refine contra_short B Nm sup' ?_ a2
  have b0 := cBk 0
  have b1 := cBk 1
  have b2 := hLN 0
  have b3 := hLN 1
  omega

end

end ReflBlow.Odd.Tw
