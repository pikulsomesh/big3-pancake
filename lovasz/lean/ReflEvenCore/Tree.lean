import ReflDense.Numbers
import ReflDense.Bags
import EvenRefl.Paired

/-! The tree of hexagons on all points but a few, a few of them joined in pairs. Nothing is asked of
the common neighbours of two points. -/

namespace ReflEvenCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open Reflection (Fl nbrs_card2)
open ReflDense (toBagL geoL cut_hx numbers BagL two_lines)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable [Fintype G] (H : Pts a b c D)
include H

/-- A tree of usable lines gives a set of elements that joins the bags. -/
lemma joins_eq {V : Type u} [Fintype V] {X : Finset (G ⧸ D)} {bag : G ⧸ D → V}
    {S : Finset {t : Hx a b // Usable (trh a b D) X bag t}}
    (hS : IsForest (fun t : {t : Hx a b // Usable (trh a b D) X bag t} =>
      (trh a b D t.1).image bag) S) (hc : 2 * S.card + 1 = Fintype.card V) :
    ∃ S' : Finset G, (∀ e ∈ S', ∀ p ∈ tri a b D e, p ∉ X) ∧
      JoinsV a b (fun x : G => bag (x : G ⧸ D)) S' ∧ 2 * S'.card + 1 = Nat.card V := by
  have hrep : ∀ t : {t : Hx a b // Usable (trh a b D) X bag t}, hx a b t.1.out = t.1 :=
    fun t => QuotientGroup.out_eq' t.1
  have htri : ∀ t : {t : Hx a b // Usable (trh a b D) X bag t}, trh a b D t.1 = tri a b D t.1.out :=
    fun t => by rw [← trh_hx H, hrep]
  refine ⟨S.image fun t => t.1.out, ?_, ?_, ?_⟩
  · intro x hx' p hp
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← htri] at hp
    exact t.2.1 p hp
  · intro Q hQ
    have h1 : classes (joinS (fun t : {t : Hx a b // Usable (trh a b D) X bag t} =>
        (trh a b D t.1).image bag) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (fun t : {t : Hx a b // Usable (trh a b D) X bag t} =>
        (trh a b D t.1).image bag) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ t.1.out (Finset.mem_image_of_mem _ he)
      have key : ∀ x ∈ (trh a b D t.1).image bag, Q (bag (t.1.out : G ⧸ D)) x := by
        intro x hxe
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hxe
        rw [htri] at hp
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [Q.refl _, q1, q2]
      exact Q.trans (Q.symm (key x hxe)) (key y hye)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · rw [Nat.card_eq_fintype_card, ← hc, Finset.card_image_of_injective]
    intro t t' h
    exact Subtype.ext (by rw [← hrep t, ← hrep t']; exact congrArg _ h)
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
  · exact joins_eq H s1 s2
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

end ReflEvenCore
