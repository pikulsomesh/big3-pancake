import EvenRefl.Flag
import EvenRefl.Cycle
import ReflDense.Numbers
import ReflDense.Bags
import EvenRefl.Paired
import ReflEvenCore.Tree

/-! The tree of hexagons on all points but a few, a few of them joined in pairs, for
`D ∩ aDa = {1, r}`, `r = (cb)ⁿb`, where `2n = |bc|` is allowed. -/

namespace EvenFull

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open HardCase.Pts (cr)
open EvenRefl (Fl nbrs_card2)
open ReflDense (toBagL GeoL numbers BagL)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable (H : Pts a b c D) (E : Fl a b c D χ r n)
include H E
variable (hD : Nat.card D = 2 * orderOf (c * b))
include hD

/-- The cut bound. -/
lemma cr_big2 [Fintype G] (B : Finset (G ⧸ D)) (h1 : orderOf (c * b) ≤ 100 * B.card)
    (h2 : orderOf (c * b) ≤ 100 * Bᶜ.card) :
    orderOf (c * b) * (orderOf (c * b) * 6) ≤ 200 * cr a b D B := by
  have hd := nbrs_card2 H E hD
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have hge := fun B => H.cr_ge (A := B)
  have hni := H.cut_ninth (by omega) B
  rw [hd] at hge hni
  rw [show 3 * Nat.card D = orderOf (c * b) * 6 by omega] at hge hni
  set n := orderOf (c * b)
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 100 * B.card → 2 * B.card ≤ n + 2 →
      n * (n * 6) ≤ 200 * cr a b D B := by
    intro B h1 h2
    have h3 := hge B
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk, Nat.add_sub_cancel] at h3
    have h4 : (k + 1) * (2 * k) * (n * 6) ≤ (k + 1) * n * (n * 6) := by
      gcongr; omega
    have h5 : (k + 1) * (n * 6) * n = (k + 1) * n * (n * 6) := by ring
    have h5' : (k + 1) * (2 * k) * (n * 6) = 2 * ((k + 1) * k * (n * 6)) := by ring
    have h6 : (k + 1) * n * (n * 6) ≤ 2 * (cr a b D B * n) := by omega
    have h7 : n * ((k + 1) * (n * 6)) ≤ n * (2 * cr a b D B) := by
      calc _ = (k + 1) * n * (n * 6) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
    have h9 : n * (n * 6) ≤ 100 * (k + 1) * (n * 6) := Nat.mul_le_mul_right _ (by omega)
    have h10 : 100 * (k + 1) * (n * 6) = 100 * ((k + 1) * (n * 6)) := by ring
    omega
  by_cases h3 : 2 * B.card ≤ n + 2
  · exact key B h1 h3
  by_cases h4 : 2 * Bᶜ.card ≤ n + 2
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := hni (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  have h6 : 2 * n * (n * 6) = 2 * (n * (n * 6)) := by ring
  omega

end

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

lemma tree_bag [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
    (hD : Nat.card D = 2 * orderOf (c * b)) {X₀ : Finset (G ⧸ D)} {V : Type u} [Fintype V]
    {bag : G ⧸ D → V} (surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x) (two : ∀ x, (bp X₀ bag x).card ≤ 2)
    {n' e : ℕ} (near : ∀ p, p ∉ X₀ → (univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t).card ≤ n')
    (c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ e + n') (hsz : 10 ^ 30 * n' ≤ orderOf (c * b))
    (hX : X₀.card + 2 ≤ n') (he : e ≤ n') (hPc : orderOf (c * b) ≤ Fintype.card (G ⧸ D))
    (hodd : Odd (Fintype.card V)) :
    ∃ S' : Finset G, (∀ e ∈ S', ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      JoinsV a b (fun x : G => bag (x : G ⧸ D)) S' ∧ 2 * S'.card + 1 = Nat.card V := by
  have B : BagL (fun t : {t : Hx a b // Usable (trh a b D) X₀ bag t} => trh a b D t.1) X₀ bag
      (orderOf (c * b)) n' e :=
    toBagL (geoL H xb xc E) (deg_hx H xb xc) hPc (cut_hx H E hD) (by omega) hsz (by omega) (by omega)
      surj two near c2 (by
        rw [sum_eq_zero fun x _ => by have := two x; omega]; exact Nat.zero_le _)
  rcases forest_or_normal Graphic.graphicParity
    (fun t : {t : Hx a b // Usable (trh a b D) X₀ bag t} => (trh a b D t.1).image bag) B.H.card3 hodd with
    ⟨S, s1, s2⟩ | hNm
  · exact ReflEvenCore.joins_eq H s1 s2
  · obtain ⟨Nm⟩ := hNm
    exfalso
    obtain ⟨n1, -, -, -, -, n6, -⟩ := numbers B Nm
    omega

/-- **The tree.** `X₀` is a set of few points; the points `z t false` and `z t true` are joined. -/
theorem tree_few [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
    (hD : Nat.card D = 2 * orderOf (c * b)) {X₀ : Finset (G ⧸ D)}
    {σ : Type*} (R : Finset σ) (z : σ → Bool → G ⧸ D) (hz : ∀ t ∈ R, ∀ s, z t s ∉ X₀)
    (hdis : ∀ t ∈ R, ∀ t' ∈ R, ∀ s s', z t s = z t' s' → t = t' ∧ s = s')
    (hsz : 10 ^ 30 * (2 * X₀.card + 2 * R.card + 2) ≤ orderOf (c * b))
    (hodd : Odd (Nat.card {p // p ∉ X₀} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      2 * S.card + 1 = Nat.card {p // p ∉ X₀} - R.card ∧
      ∀ Q : Setoid (G ⧸ D), (∀ e ∈ S, Q (e : G ⧸ D) (e * a : G) ∧ Q (e : G ⧸ D) (e * b * a : G)) →
        (∀ t ∈ R, Q (z t false) (z t true)) → ∀ p q, p ∉ X₀ → q ∉ X₀ → Q p q := by
  set m := orderOf (c * b) with hm
  let V : Type u := {p // p ∉ X₀ ∧ ∀ t ∈ R, p ≠ z t true}
  have cV : Nat.card V = Nat.card {p // p ∉ X₀} - R.card := by
    have h1 : Nat.card {p // p ∉ X₀} = (univ.filter fun p => p ∉ X₀).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Nat.card V = ((univ.filter fun p => p ∉ X₀) \ R.image fun t => z t true).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext p
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and]
      exact and_congr_right fun _ => ⟨fun h t ht h' => h t ht h'.symm, fun h t ht h' => h t ht h'.symm⟩
    rw [h1, h2, card_sdiff_of_subset, card_image_of_injOn]
    · exact fun t ht t' ht' h => (hdis t ht t' ht' _ _ h).1
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
      exact mem_filter.2 ⟨mem_univ _, hz t ht _⟩
  rw [← cV] at hodd ⊢
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Nat.card_of_isEmpty] at hodd
    exact absurd hodd (by decide)
  obtain ⟨w₀⟩ := hne
  have zf : ∀ t ∈ R, z t false ∉ X₀ ∧ ∀ t' ∈ R, z t false ≠ z t' true := fun t ht =>
    ⟨hz t ht _, fun t' ht' h => absurd (hdis t ht t' ht' _ _ h).2 (by simp)⟩
  let bag : G ⧸ D → V := fun p => if h : p ∉ X₀ ∧ ∀ t ∈ R, p ≠ z t true then ⟨p, h⟩ else
    if h : ∃ t ∈ R, p = z t true then ⟨z h.choose false, zf _ h.choose_spec.1⟩ else w₀
  have b1 : ∀ p, p ∉ X₀ → (∀ t ∈ R, p ≠ z t true) → (bag p).1 = p := fun p h h' => by
    simp only [bag, dite_eq_left (show p ∉ X₀ ∧ ∀ t ∈ R, p ≠ z t true from ⟨h, h'⟩)]
  have b2 : ∀ t ∈ R, (bag (z t true)).1 = z t false := fun t ht => by
    have h : ∃ t' ∈ R, z t true = z t' true := ⟨t, ht, rfl⟩
    have h1 : ¬ (z t true ∉ X₀ ∧ ∀ t' ∈ R, z t true ≠ z t' true) := fun h => h.2 t ht rfl
    simp only [bag, dite_eq_right h1, dite_eq_left h]
    rw [← (hdis t ht _ h.choose_spec.1 _ _ h.choose_spec.2).1]
  have b3 : ∀ t ∈ R, (bag (z t false)).1 = z t false := fun t ht => b1 _ (zf t ht).1 (zf t ht).2
  -- two points of a bag
  have key : ∀ p q, p ∉ X₀ → q ∉ X₀ → p ≠ q → bag p = bag q →
      ∃ t ∈ R, ∃ s, p = z t s ∧ q = z t (!s) := by
    intro p q hp hq hne h
    have h := congrArg Subtype.val h
    by_cases h1 : ∃ t ∈ R, p = z t true
    · obtain ⟨t, ht, rfl⟩ := h1
      rw [b2 t ht] at h
      refine ⟨t, ht, true, rfl, ?_⟩
      by_cases h2 : ∃ t ∈ R, q = z t true
      · obtain ⟨t', ht', rfl⟩ := h2
        rw [b2 t' ht'] at h
        exact absurd (by rw [(hdis t ht t' ht' _ _ h).1]) hne
      · push Not at h2
        rw [b1 q hq h2] at h; exact h.symm
    · push Not at h1
      rw [b1 p hp h1] at h
      by_cases h2 : ∃ t ∈ R, q = z t true
      · obtain ⟨t', ht', rfl⟩ := h2
        rw [b2 t' ht'] at h
        exact ⟨t', ht', false, h, rfl⟩
      · push Not at h2
        rw [b1 q hq h2] at h; exact absurd h hne
  have fV : Fintype V := Fintype.ofFinite _
  have two : ∀ x, (bp X₀ bag x).card ≤ 2 := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, q, hq, s, hs, h1, h2, h3⟩ := Finset.two_lt_card.1 hcon
    obtain ⟨p1, p2⟩ := mem_bp.1 hp
    obtain ⟨q1, q2⟩ := mem_bp.1 hq
    obtain ⟨s1, s2⟩ := mem_bp.1 hs
    obtain ⟨t, ht, i, e1, e2⟩ := key p q p1 q1 h1 (p2.trans q2.symm)
    obtain ⟨t', ht', i', e3, e4⟩ := key p s p1 s1 h2 (p2.trans s2.symm)
    obtain ⟨rfl, rfl⟩ := hdis t ht t' ht' _ _ (e1.symm.trans e3)
    exact h3 (e2.trans e4.symm)
  set N := 2 * X₀.card + 2 * R.card + 2 with hN
  -- the lines at a point that are not usable
  have near : ∀ p, p ∉ X₀ → (univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t).card ≤ N := by
    intro p hp
    -- a point of a bag with two points, for each pair
    let Y := X₀ ∪ R.image fun t => if p = z t false then z t true else z t false
    have cY : Y.card ≤ X₀.card + R.card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h : (univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t) ⊆
        Y.biUnion fun q => univ.filter fun t : Hx a b => p ≠ q ∧ (p ∈ trh a b D t ∧ q ∈ trh a b D t) := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      have mk : ∀ q ∈ Y, p ≠ q → q ∈ trh a b D t → t ∈ Y.biUnion fun q =>
          univ.filter fun t : Hx a b => p ≠ q ∧ (p ∈ trh a b D t ∧ q ∈ trh a b D t) := fun q hq hne h =>
        mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, hne, h1, h⟩⟩
      by_cases h3 : ∃ q ∈ trh a b D t, q ∈ X₀
      · obtain ⟨q, h3, h4⟩ := h3
        exact mk q (mem_union_left _ h4) (fun h => hp (by rw [h]; exact h4)) h3
      push Not at h3
      obtain ⟨q, hq, q', hq', hqq, hne⟩ : ∃ q ∈ trh a b D t, ∃ q' ∈ trh a b D t,
          bag q = bag q' ∧ q ≠ q' := by
        by_contra hcon
        push Not at hcon
        exact h2 ⟨h3, hcon⟩
      obtain ⟨t', ht', s, e1, e2⟩ := key q q' (h3 q hq) (h3 q' hq') hne hqq
      have hf : z t' false ∈ trh a b D t := by cases s; exacts [e1 ▸ hq, e2 ▸ hq']
      have htr : z t' true ∈ trh a b D t := by cases s; exacts [e2 ▸ hq', e1 ▸ hq]
      by_cases h4 : p = z t' false
      · refine mk (z t' true) (mem_union_right _ (mem_image.2 ⟨t', ht', by rw [ite_eq_left h4]⟩))
          (fun h5 => ?_) htr
        have := (hdis t' ht' t' ht' _ _ (h4.symm.trans h5)).2
        exact absurd this (by simp)
      · exact mk (z t' false) (mem_union_right _ (mem_image.2 ⟨t', ht', by rw [ite_eq_right h4]⟩)) h4 hf
    refine (card_le_card h).trans ((card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q _ => ?_)).trans ?_)
    · by_cases h : p = q
      · simp [h]
      · refine (card_le_card fun t ht => ?_).trans (two_lines H E h)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩
    · rw [smul_eq_mul]; omega
  -- the number of pairs
  have c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ R.card + N := by
    have h1 : ∀ x, (bp X₀ bag x).card - 1 ≤ (R.filter fun t => bag (z t true) = x).card := by
      intro x
      rcases Nat.lt_or_ge 1 (bp X₀ bag x).card with h | h
      · obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.1 h
        obtain ⟨p1, p2⟩ := mem_bp.1 hp
        obtain ⟨q1, q2⟩ := mem_bp.1 hq
        obtain ⟨t, ht, s, e1, e2⟩ := key p q p1 q1 hne (p2.trans q2.symm)
        have : 0 < (R.filter fun t => bag (z t true) = x).card :=
          card_pos.2 ⟨t, mem_filter.2 ⟨ht, by cases s; exacts [e2 ▸ q2, e1 ▸ p2]⟩⟩
        have := two x
        omega
      · omega
    refine (sum_le_sum fun x _ => h1 x).trans ?_
    rw [← card_eq_sum_card_fiberwise (f := fun t => bag (z t true)) fun _ _ => mem_coe.2 (mem_univ _)]
    omega
  have hPc : m ≤ Fintype.card (G ⧸ D) := by
    rw [hm, ← nbrs_card2 H E hD, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, s1, s2, s3⟩ := tree_bag H xb xc E hD
    (fun w => ⟨w.1, w.2.1, Subtype.ext (b1 _ w.2.1 w.2.2)⟩) two (n' := N) (e := R.card) near c2
    hsz (by omega) (by omega) hPc hodd
  refine ⟨S, s1, s3, fun Q hQ hQ' p q hp hq => ?_⟩
  have b4 : ∀ p, p ∉ X₀ → Q p (bag p).1 := by
    intro p hp
    by_cases h1 : ∃ t ∈ R, p = z t true
    · obtain ⟨t, ht, rfl⟩ := h1
      rw [b2 t ht]; exact Q.symm (hQ' t ht)
    · push Not at h1
      rw [b1 p hp h1]
  have h := s2 (Q.comap Subtype.val) (fun e he => by
    have k : ∀ p ∈ tri a b D e, Q p (bag p).1 := fun p hp => b4 p (s1 e he p hp)
    have k1 := k (e : G ⧸ D) (by simp [tri])
    have k2 := k ((e * a : G) : G ⧸ D) (by simp [tri])
    have k3 := k ((e * b * a : G) : G ⧸ D) (by simp [tri])
    exact ⟨Q.trans (Q.symm k1) (Q.trans (hQ e he).1 k2),
      Q.trans (Q.symm k1) (Q.trans (hQ e he).2 k3)⟩) (bag p) (bag q)
  exact Q.trans (b4 p hp) (Q.trans h (Q.symm (b4 q hq)))


/-- The tree on the untouched points, found in a quotient. -/
theorem tree_quot {Q : Type u} [Group Q] {π : G →* Q} [Fintype G] [Fintype Q] (hπ : Function.Surjective π) (hK : π.ker ≤ D)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) {χq : Q →* ℤˣ} (yb : χq (π b) = -1) (yc : χq (π c) = -1)
    {r : Q} {n : ℕ} (E : Fl (π a) (π b) (π c) (D.map π) χq r n)
    (hD : Nat.card (D.map π) = 2 * orderOf (π c * π b)) {X₀ : Finset (G ⧸ D)}
    {σ : Type*} (R : Finset σ) (z : σ → Bool → G ⧸ D) (hz : ∀ t ∈ R, ∀ s, z t s ∉ X₀)
    (hdis : ∀ t ∈ R, ∀ t' ∈ R, ∀ s s', z t s = z t' s' → t = t' ∧ s = s')
    (hsz : 10 ^ 30 * (2 * X₀.card + 2 * R.card + 2) ≤ orderOf (π c * π b))
    (hodd : Odd (Nat.card {p // p ∉ X₀} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      2 * S.card + 1 = Nat.card {p // p ∉ X₀} - R.card ∧
      ∀ Z : Setoid (G ⧸ D), (∀ e ∈ S, Z (e : G ⧸ D) (e * a : G) ∧ Z (e : G ⧸ D) (e * b * a : G)) →
        (∀ t ∈ R, Z (z t false) (z t true)) → ∀ p q, p ∉ X₀ → q ∉ X₀ → Z p q := by
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points (D := D) hπ hK
  obtain ⟨l, hl⟩ := hπ.hasRightInverse
  have li : Function.Injective l := hl.injective
  have hX : ∀ p, φ p ∈ X₀.image φ ↔ p ∉ X₀ → False := fun p => by
    rw [mem_image]
    constructor
    · rintro ⟨q, h, e⟩; rw [← φ.injective e]; exact fun h' => h' h
    · exact fun h => ⟨p, by_contra h, rfl⟩
  have hX' : ∀ p, φ p ∉ X₀.image φ ↔ p ∉ X₀ := fun p => by rw [hX]; tauto
  have cX : (X₀.image φ).card = X₀.card := card_image_of_injective _ φ.injective
  have cO : Nat.card {p // p ∉ X₀.image φ} = Nat.card {p // p ∉ X₀} :=
    (Nat.card_congr (φ.subtypeEquiv fun p => (hX' p).symm)).symm
  obtain ⟨S, s1, s2, s3⟩ := tree_few Hq yb yc E hD (X₀ := X₀.image φ) R (fun t s => φ (z t s))
    (fun t ht s => (hX' _).2 (hz t ht s))
    (fun t ht t' ht' s s' h => hdis t ht t' ht' s s' (φ.injective h)) (by rwa [cX]) (by rwa [cO])
  rw [cO] at s2
  refine ⟨S.image l, fun e he p hp => ?_, by rw [card_image_of_injective _ li]; exact s2,
    fun Z h1 h2 p q hp hq => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 he
    have key : ∀ y : G, ((π y : Q) : Q ⧸ D.map π) ∈ tri (π a) (π b) (D.map π) g → (y : G ⧸ D) ∉ X₀ :=
      fun y hy => (hX' _).1 (by rw [hφ]; exact s1 g hg _ hy)
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact key _ (by rw [hl g]; simp [tri])
    · exact key _ (by rw [map_mul, hl g]; simp [tri])
    · exact key _ (by rw [map_mul, map_mul, hl g]; simp [tri])
  · have hs : ∀ x : G, φ.symm (π x : Q ⧸ D.map π) = (x : G ⧸ D) := fun x => by
      rw [← hφ, φ.symm_apply_apply]
    have h3 := s3 (Z.comap φ.symm) (fun g hg => by
      have h4 := h1 (l g) (mem_image_of_mem _ hg)
      simp only [Setoid.comap_rel]
      rw [← hs, ← hs, ← hs, map_mul, map_mul, map_mul, hl g] at h4
      exact h4) (fun t ht => by
      simp only [Setoid.comap_rel, φ.symm_apply_apply]
      exact h2 t ht) (φ p) (φ q) ((hX' p).2 hp) ((hX' q).2 hq)
    simpa only [Setoid.comap_rel, φ.symm_apply_apply] using h3


end EvenFull
