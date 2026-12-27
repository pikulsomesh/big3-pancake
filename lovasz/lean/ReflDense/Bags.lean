import ReflDense.Extend
import ManyNeighbours.Group

/-! The tree of hexagons on the cycles of the 2-factor, if points on a common hexagon have few common
neighbours. -/

namespace ReflDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H E

/-- Two points are on at most two hexagons. -/
lemma two_lines {p q : G ⧸ D} (h : p ≠ q) :
    (Finset.univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ q ∈ trh a b D t).card ≤ 2 := by
  rcases (Finset.univ.filter fun t : Hx a b =>
    p ∈ trh a b D t ∧ q ∈ trh a b D t).eq_empty_or_nonempty with h0 | ⟨t, ht⟩
  · rw [h0]; simp
  have key : ∀ t ∈ Finset.univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ q ∈ trh a b D t,
      ∃ x : G, hx a b x = t ∧ (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) = q := fun t ht =>
    flagOn H h (mem_trh.1 (Finset.mem_filter.1 ht).2.1) (mem_trh.1 (Finset.mem_filter.1 ht).2.2)
  obtain ⟨x, -, x1, x2⟩ := key t ht
  refine (Finset.card_le_card (t := {hx a b x, hx a b (x * r)}) fun t' ht' => ?_).trans
    Finset.card_le_two
  obtain ⟨y, rfl, y1, y2⟩ := key t' ht'
  rcases E.flag H (x1.trans y1.symm) (x2.trans y2.symm) with h | h <;> rw [h] <;> simp

include xb xc

/-- The hexagons are lines with three points. -/
theorem geoL : GeoL (trh a b D) (orderOf (c * b)) := by
  refine ⟨fun h => ?_, fun p => (deg_hx H xb xc p).le, fun h => two_lines H E h⟩
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
  exact (congrArg Finset.card (trh_hx H e)).trans (H.tri_card e)

omit E in
/-- The hexagons at a point. -/
lemma hx_at {v : G} {t : Hx a b} (h : On a b D (v : G ⧸ D) t) :
    ∃ j < orderOf (c * b), t = hx a b (v * (c * b) ^ j) := by
  have h1 : t ∈ (Finset.range (orderOf (c * b))).image fun j => hx a b (v * (c * b) ^ j) := by
    have h2 : (Finset.range (orderOf (c * b))).image (fun j => hx a b (v * (c * b) ^ j)) ⊆
        Finset.univ.filter fun h : Hx a b => (v : G ⧸ D) ∈ trh a b D h := by
      intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_trh.2 ⟨_, rfl, p_pow H _ _⟩⟩
    rw [Finset.eq_of_subset_of_card_le h2 (le_of_eq ?_)]
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_trh.2 h⟩
    · rw [deg_hx H xb xc, Finset.card_image_of_injOn, Finset.card_range]
      exact fun j hj l hl h => hx_num H xb xc (Finset.mem_range.1 (Finset.mem_coe.1 hj))
        (Finset.mem_range.1 (Finset.mem_coe.1 hl)) h
  obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h1
  exact ⟨j, Finset.mem_range.1 hj, h.symm⟩

omit xb xc in
/-- The number of neighbours of a point. -/
lemma nbs_card (u : G) :
    (Finset.univ.filter fun p : G ⧸ D => Nb a D (u : G ⧸ D) p).card ≤ orderOf (c * b) := by
  have h : (Finset.univ.filter fun p : G ⧸ D => Nb a D (u : G ⧸ D) p) ⊆
      (Finset.range (orderOf (c * b))).image fun j => ((u * (c * b) ^ j * a : G) : G ⧸ D) := by
    intro p hp
    obtain ⟨z, h1, h2⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨e, he⟩ := E.pt H (u := u) (QuotientGroup.eq.1 h1.symm)
    rw [mul_inv_cancel_left, h2] at he
    have m0 : (0 : ℤ) < orderOf (c * b) := by exact_mod_cast orderOf_pos (c * b)
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg e m0.ne')
    refine Finset.mem_image.2 ⟨y, Finset.mem_range.2 ?_, ?_⟩
    · have := Int.emod_lt_of_pos e m0; omega
    · rw [he, ← zpow_mod_orderOf (c * b) e, hy, zpow_natCast]
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

omit xb xc in
/-- The cut bound. -/
lemma cut_hx (hD : Nat.card D = 2 * orderOf (c * b)) (C : Finset (G ⧸ D))
    (h1 : orderOf (c * b) ≤ 100 * C.card) (h2 : orderOf (c * b) ≤ 100 * Cᶜ.card) :
    orderOf (c * b) * orderOf (c * b) ≤ 200 * (Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C).card := by
  have h3 := cr_big2 H E hD C h1 (h2.trans (le_of_eq (by congr!)))
  set L := Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C
  have h4 : cr a b D C ≤ L.card * 6 := by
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
  have h6 : orderOf (c * b) * (orderOf (c * b) * 6) = 6 * (orderOf (c * b) * orderOf (c * b)) := by
    ring
  omega

end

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
    (hN : 2 * M + 2 + T ≤ N) (hLN : L ≤ N) (hm : 10 ^ 30 * N ≤ orderOf (c * b))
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
  have N1 : 1 ≤ N := by omega
  -- the number of pairs
  have c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ 2 * m + N := by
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
  have B : BagL tr X₀ bag m N (2 * m) :=
    toBagL (geoL H xb xc E) (deg_hx H xb xc) hPc (cut_hx H E hD) N1 hm (by omega) (by omega) surj
      two near c2 (by
        rw [Finset.sum_eq_zero fun x _ => by have := two x; omega]; exact Nat.zero_le _)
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
  refine contra B Nm (Np := Np 0) (Nq := Np 1) (L := L) (fun p q h => cL p q _ (adj h) fun s hs =>
    ⟨adj (Finset.mem_inter.1 hs).1, adj (Finset.mem_inter.1 hs).2⟩) (fun p hp h0 h1 => ?_)
    (hNN 0) (hNN 1) (cNp 0) (cNp 1) hLN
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

include I xa

/-- **The tree on the cycles.** -/
theorem tree_of_red_col {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)}
    (K : Red a b c D g i neg E₀ Rm) {L T M N : ℕ} (hL : ColCommon a D L)
    (hM : {p | Av a b c D g i neg Rm p}.ncard ≤ M)
    (hT : ∀ v : G, ¬ Av a b c D g i neg Rm (v : G ⧸ D) → (Nn a b c D g i v).card ≤ T)
    (hN : 2 * M + 2 + T ≤ N) (hLN : L ≤ N) (hm : 10 ^ 30 * N ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, E₀ ⊆ S ∧ (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) := by
  have hodd := odd_cycles H I xa xb xc E R hv
  let W : Type u := {z : Cyl a b c g i neg // z ∉ Rm}
  have hW : Nat.card W + 2 * E₀.card = Nat.card (Cyl a b c g i neg) := by
    rw [← K.card, add_comm]
    have := Set.ncard_add_ncard_compl Rm
    rwa [← Nat.card_coe_set_eq Rmᶜ] at this
  have hWodd : Odd (Nat.card W) := by
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n - E₀.card, by omega⟩
  have hWne : Nonempty W := by
    by_contra h
    have : IsEmpty W := not_nonempty_iff.1 h
    rw [Nat.card_of_isEmpty] at hWodd
    exact absurd hWodd (by decide)
  obtain ⟨w₀⟩ := hWne
  let bag : G ⧸ D → W := fun p => if h : cy a b c D g i neg p ∉ Rm then ⟨_, h⟩ else w₀
  let X₀ : Finset (G ⧸ D) := (Set.toFinite {p | Av a b c D g i neg Rm p}).toFinset
  have hX : ∀ p, p ∉ X₀ ↔ ¬ Dirty a b c D g i neg p ∧ cy a b c D g i neg p ∉ Rm := fun p => by
    simp only [X₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Av, not_or]
  have hbag : ∀ p, p ∉ X₀ → (bag p).1 = cy a b c D g i neg p := fun p hp => by
    simp only [bag]; rw [dite_eq_left ((hX p).1 hp).2]
  have hsm : ∀ p q, p ∉ X₀ → q ∉ X₀ → bag p = bag q → Sm a b c D g i p q := fun p q hp hq h => by
    have := congrArg Subtype.val h
    rw [hbag p hp, hbag q hq] at this
    exact (cy_iff H I xa xb xc E R ((hX p).1 hp).1 ((hX q).1 hq).1).1 this
  have hXc : X₀.card ≤ M := by
    rwa [Set.ncard_eq_toFinset_card {p | Av a b c D g i neg Rm p}] at hM
  have : Fintype W := Fintype.ofFinite _
  obtain ⟨S, s1, s2, s3⟩ := tree_col H xb xc E R (V := W) (X₀ := X₀) (bag := bag) (fun w => by
      obtain ⟨p, h1, h2⟩ := exists_clean H I xa xb xc E R fun h => w.2 (K.spc _ h)
      have h3 : p ∉ X₀ := (hX p).2 ⟨h1, by rw [h2]; exact w.2⟩
      exact ⟨p, h3, Subtype.ext (by rw [hbag p h3, h2])⟩)
    (fun k => by
      by_contra h; exact ((hX _).1 h).1 (dirtyP k)) hsm
    (fun p q q' hp h h' => clean_uniq H xb xc E R ((hX p).1 hp).1 h h') hL hXc
    (fun v hv => hT v fun h => ((hX _).1 hv).2 (h.resolve_left ((hX _).1 hv).1)) hN hLN hm hD
    (by rwa [← Nat.card_eq_fintype_card])
  have hcl : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (x : G ⧸ D) ∉ X₀ := fun e he x hx' =>
    s1 e he _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩)
  refine ⟨E₀ ∪ S, Finset.subset_union_left, fun e he => ?_, fun Q hQ => ?_, ?_⟩
  · rcases Finset.mem_union.1 he with he | he
    · exact K.free e he
    · refine untouched_of H R fun k hk => ?_
      obtain ⟨y, h1, h2⟩ := hk
      have := (hX _).1 (hcl e he y h1)
      rw [h2] at this
      exact this.1 (dirtyP k)
  · have key : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (bag (x : G ⧸ D)).1 = cyl a b c g i neg x :=
      fun e he x hx' => by
        have := hcl e he x hx'
        rw [hbag _ this, cy_eq H I xa xb xc E R ((hX _).1 this).1]
    have j1 := s2 (Q.comap Subtype.val) (fun e he => by
      have h1 := hQ e (Finset.mem_union_right _ he)
      rw [← key e he e rfl, ← key e he (e * a) (hx_a H e),
        ← key e he (e * b * a) (by rw [hx_a H, hx_b H])] at h1
      exact h1)
    have j2 : ∀ z : Cyl a b c g i neg, ∃ w, w ∉ Rm ∧ Q z w := fun z => by
      by_cases hz : z ∈ Rm
      · exact K.join Q (fun e he => hQ e (Finset.mem_union_left _ he)) z hz
      · exact ⟨z, hz, Q.refl z⟩
    intro x y
    obtain ⟨x', h1, h2⟩ := j2 x
    obtain ⟨y', h3, h4⟩ := j2 y
    exact Q.trans h2 (Q.trans (j1 ⟨x', h1⟩ ⟨y', h3⟩) (Q.symm h4))
  · have := Finset.card_union_le E₀ S
    omega

end

end ReflDense
