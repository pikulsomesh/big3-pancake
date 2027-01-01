import ReflChain.Pick

/-! The tree for the 2-factor of a closed curve with two turns, if neighbours have few common neighbours. No condition
on the turns. -/

namespace ReflChain

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open ManyNeighbours (bp mem_bp Usable)
open OddSharp (GeoL nbr mem_nbr)
open Classical

attribute [-instance] Subtype.instDecidableEq

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]

/-- The points, bags and lines of the 2-factor of a closed curve. `C`: points of the curve; `M₀`, `M₁`: points of the
bands. -/
structure SyC (tr : T → Finset P) (bag : P → V) (C M₀ M₁ : Finset P) (P₀ : P) (m L : ℕ) : Prop where
  geo : GeoL tr m
  deg : ∀ p, (At tr p).card = m
  surj : Function.Surjective bag
  h0 : P₀ ∈ C
  C4 : C.card ≤ 4
  fbC : ∀ p ∈ C, ∀ q, bag q = bag p ↔ q ∈ C
  dis : ∀ p ∈ M₀ ∪ M₁, p ∉ C
  sg : ∀ p q, p ∉ C → p ∉ M₀ ∪ M₁ → bag q = bag p → q = p
  bagW : ∀ p, p ∈ M₀ ∪ M₁ → ((univ.filter fun q => bag q = bag p) \ (M₀ ∩ M₁)).card = 2
  bagJ : ∀ p ∈ M₀ ∩ M₁, ∀ q ∈ M₀ ∩ M₁, bag p = bag q → p = q
  cJ : (M₀ ∩ M₁).card ≤ L
  c0 : M₀.card ≤ m
  c1 : M₁.card ≤ m
  n0 : ∀ S ∈ M₀, (M₀ ∩ nbr tr S).card ≤ L
  n1 : ∀ S ∈ M₁, (M₁ ∩ nbr tr S).card ≤ L
  com : ∀ p q, q ∈ nbr tr p → (nbr tr p ∩ nbr tr q).card ≤ L
  ov : ∀ p, 2 * ovr tr bag p ≤ m + 3 * L + 4
  tot : ∑ p ∈ Cᶜ, ovr tr bag p ≤ m + 2 * L + 12
  pole : 2 * un tr bag P₀ ≤ m + 4 * L + 12
  cut : ∀ A : Finset P, m ≤ 16 * A.card → m ≤ 16 * Aᶜ.card → m * m ≤ 18 * (univ.filter fun t =>
    (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A).card
  hP : m ≤ Fintype.card P

variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ : P} {m L : ℕ}

/-- **The tree.** -/
theorem exists_tree (H : SyC tr bag C M₀ M₁ P₀ m L) (hm : 60000 ≤ m) (hL : 14280 + 88 * L ≤ m)
    (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset (TU tr bag), (∀ x y, joinS (ta tr bag) (S : Set (TU tr bag)) x y) ∧ 2 * S.card + 1 ≤ Fintype.card V := by
  have two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2 := fun p q h => H.geo.two h
  set J := M₀ ∩ M₁ with hJ
  have cJ : J.card ≤ L := H.cJ
  -- the size of a bag
  have fb : ∀ v, v ≠ bag P₀ → (univ.filter fun p => bag p = v).card ≤ 3 := by
    intro v hv
    obtain ⟨p, rfl⟩ := H.surj v
    have hC : p ∉ C := fun h => hv ((H.fbC P₀ H.h0 p).2 h)
    by_cases hM : p ∈ M₀ ∪ M₁
    · have h1 : ((univ.filter fun q => bag q = bag p) \ J).card = 2 := H.bagW p hM
      have h2 : ((univ.filter fun q => bag q = bag p) ∩ J).card ≤ 1 := card_le_one.2 fun x hx y hy => by
        obtain ⟨x1, x2⟩ := mem_inter.1 hx
        obtain ⟨y1, y2⟩ := mem_inter.1 hy
        exact H.bagJ x x2 y y2 ((mem_filter.1 x1).2.trans (mem_filter.1 y1).2.symm)
      have h3 := card_sdiff_add_card_inter (univ.filter fun q => bag q = bag p) J
      omega
    · refine (card_le_card (t := {p}) fun q hq => mem_singleton.2 (H.sg p q hC hM (mem_filter.1 hq).2)).trans (by simp)
  have fb0 : (univ.filter fun p => bag p = bag P₀).card ≤ 4 := by
    refine (card_le_card fun q hq => ?_).trans H.C4
    exact (H.fbC P₀ H.h0 q).1 (mem_filter.1 hq).2
  have fb4 : ∀ v, (univ.filter fun p => bag p = v).card ≤ 4 := fun v => by
    by_cases h : v = bag P₀
    · rw [h]; exact fb0
    · exact (fb v h).trans (by omega)
  -- the lines that are not usable
  have unle : ∀ p, un tr bag p ≤ 6 + ovr tr bag p := by
    intro p
    have h1 : ((At tr p).filter fun t => ¬ Us tr bag t) ⊆
        (((univ.filter fun q => bag q = bag p).erase p).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t) ∪
        ((At tr p).filter fun t => ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ bag q = bag q' ∧ bag q ≠ bag p) := by
      intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      unfold Us at h2
      push Not at h2
      obtain ⟨q, hq, q', hq', e, hne⟩ := h2
      have key : ∀ q ∈ tr t, q ≠ p → bag q = bag p → t ∈ ((univ.filter fun q => bag q = bag p).erase p).biUnion
          fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := fun q hq h h' =>
        mem_biUnion.2 ⟨q, mem_erase.2 ⟨h, mem_filter.2 ⟨mem_univ _, h'⟩⟩, mem_filter.2 ⟨mem_univ _, mem_At.1 h1, hq⟩⟩
      by_cases h3 : bag q = bag p
      · by_cases h4 : q = p
        · exact mem_union_left _ (key q' hq' (fun h => hne (h4.trans h.symm)) (e.symm.trans h3))
        · exact mem_union_left _ (key q hq h4 h3)
      · exact mem_union_right _ (mem_filter.2 ⟨h1, q, hq, q', hq', hne, e, h3⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : (((univ.filter fun q => bag q = bag p).erase p).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤
        ((univ.filter fun q => bag q = bag p).erase p).card * 2 :=
      card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q hq => two p q (mem_erase.1 hq).1.symm)
    have h4 : ((univ.filter fun q => bag q = bag p).erase p).card = _ := card_erase_of_mem (mem_filter.2 ⟨mem_univ _, rfl⟩)
    have h5 := fb4 (bag p)
    unfold un ovr
    omega
  -- the points with many lines over bands
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ, m + 2 * L + 12 < 9 * θ ∧ 8 * (θ + 116) ≤ m :=
    ⟨(m + 2 * L + 12) / 9 + 1, by omega, by omega⟩
  let Ex₁ := Cᶜ.filter fun p => θ ≤ ovr tr bag p
  have cEx : Ex₁.card ≤ 8 := by
    by_contra hcon
    push Not at hcon
    have h1 : Ex₁.card * θ ≤ ∑ p ∈ Ex₁, ovr tr bag p := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun p hp => (mem_filter.1 hp).2
    have h2 : ∑ p ∈ Ex₁, ovr tr bag p ≤ ∑ p ∈ Cᶜ, ovr tr bag p := sum_le_sum_of_subset (filter_subset _ _)
    have h3 := Nat.mul_le_mul_right θ hcon
    have := H.tot
    have h4 : (8 + 1) * θ = 9 * θ := by ring
    omega
  obtain ⟨R, S₀, k, K, hk, hR, cX⟩ := exists_rem (F := 9) H.geo.card3 two H.deg fb fb0 (insert P₀ Ex₁)
    ((card_insert_le _ _).trans (by omega)) (fun p hp => by
      rcases mem_insert.1 hp with rfl | hp
      · have := H.pole; omega
      · have := H.ov p; have := unle p; omega)
  set X := Xs bag R with hX
  have hC : ∀ p, p ∉ X → p ∉ C := fun p hp h => hp (mem_Xs.2 (by
    rw [(H.fbC P₀ H.h0 p).2 h]; exact hR _ (mem_insert_self _ _)))
  have hov : ∀ p, p ∉ X → ovr tr bag p < θ := fun p hp => by
    by_contra h
    exact hp (mem_Xs.2 (hR p (mem_insert_of_mem (mem_filter.2 ⟨mem_compl.2 (hC p hp), not_lt.1 h⟩))))
  -- the bags that stay
  let W := {v : V // v ∉ R}
  have cW : Fintype.card W + 2 * k = Fintype.card V := by
    have h1 : Fintype.card W = Rᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    have h2 := card_add_card_compl R
    rw [K.cR] at h2
    omega
  have hWodd : Odd (Fintype.card W) := by
    rw [← cW, Nat.odd_add] at hodd
    exact hodd.2 (even_two_mul k)
  obtain ⟨v₁⟩ : Nonempty W := Fintype.card_pos_iff.1 hWodd.pos
  let β : P → W := fun p => if h : bag p ∉ R then ⟨bag p, h⟩ else v₁
  have hβ : ∀ p, p ∉ X → (β p).1 = bag p := fun p hp => by
    have h : bag p ∉ R := fun h => hp (mem_Xs.2 h)
    simp only [β]; rw [dite_eq_left h]
  have hbp : ∀ {q : P} {x : W}, q ∈ bp X β x ↔ bag q = x.1 := by
    intro q x
    rw [mem_bp]
    constructor
    · rintro ⟨h1, rfl⟩; exact (hβ q h1).symm
    · intro h
      have h1 : q ∉ X := fun h' => x.2 (h ▸ mem_Xs.1 h')
      exact ⟨h1, Subtype.ext ((hβ q h1).trans h)⟩
  have hbpJ : ∀ x : W, bp (X ∪ J) β x = (univ.filter fun q => bag q = x.1) \ J := by
    intro x; ext q
    have h := @hbp q x
    rw [mem_bp] at h
    rw [mem_bp, mem_union, not_or, mem_sdiff, mem_filter]
    have := mem_univ q
    tauto
  have hJx : ∀ x : W, ((J \ X).filter fun p => β p = x) = (univ.filter fun q => bag q = x.1) ∩ J := by
    intro x; ext q
    have h := @hbp q x
    rw [mem_bp] at h
    rw [mem_filter, mem_sdiff, mem_inter (s₁ := univ.filter _), mem_filter]
    have := mem_univ q
    tauto
  have rep : ∀ x : W, ∃ p, bag p = x.1 ∧ p ∉ X := fun x => by
    obtain ⟨p, hp⟩ := H.surj x.1
    exact ⟨p, hp, fun h => x.2 (hp ▸ mem_Xs.1 h)⟩
  have kinds : ∀ x : W, (bp (X ∪ J) β x).card = 2 ∨ ((bp (X ∪ J) β x).card = 1 ∧ ((J \ X).filter fun p => β p = x).card = 0) := by
    intro x
    obtain ⟨p, hp, hpX⟩ := rep x
    rw [hbpJ, hJx, ← hp]
    by_cases hM : p ∈ M₀ ∪ M₁
    · exact Or.inl (H.bagW p hM)
    · right
      have h1 : (univ.filter fun q => bag q = bag p) = {p} := by
        ext q
        rw [mem_filter, mem_singleton]
        exact ⟨fun h => H.sg p q (hC p hpX) hM h.2, fun h => ⟨mem_univ _, by rw [h]⟩⟩
      have h2 : p ∉ J := fun h => hM (mem_union_left _ (mem_inter.1 h).1)
      rw [h1, sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 h2), singleton_inter_of_notMem h2]
      exact ⟨by simp, by simp⟩
  have one : ∀ x : W, ((J \ X).filter fun p => β p = x).card ≤ 1 := fun x => by
    rw [hJx]
    exact card_le_one.2 fun a ha b hb => H.bagJ a (mem_inter.1 ha).2 b (mem_inter.1 hb).2
      ((mem_filter.1 (mem_inter.1 ha).1).2.trans (mem_filter.1 (mem_inter.1 hb).1).2.symm)
  have usb : ∀ t, (∀ q ∈ tr t, q ∉ X) → (Usable tr X β t ↔ Us tr bag t) := by
    intro t ht
    constructor
    · rintro ⟨-, h⟩ p hp q hq e
      exact h p hp q hq (Subtype.ext (by rw [hβ p (ht p hp), hβ q (ht q hq), e]))
    · intro h
      refine ⟨ht, fun p hp q hq e => h p hp q hq ?_⟩
      rw [← hβ p (ht p hp), ← hβ q (ht q hq), e]
  have B : BagJ (fun t : {t // Usable tr X β t} => tr t.1) X J β m (θ + 116) 134 := by
    refine toBagJ H.geo H.deg H.hP H.cut hm hθ2 (by omega) (by omega) (by omega) (fun x => ?_) (fun x => ?_) one
      (fun x => ?_) (fun p hp => ?_) ?_
    · have h : 0 < (bp (X ∪ J) β x).card := by rcases kinds x with h | h <;> omega
      obtain ⟨p, hp⟩ := card_pos.1 h
      exact ⟨p, mem_bp.1 hp⟩
    · rcases kinds x with h | h <;> omega
    · have := one x
      rcases kinds x with h | h <;> omega
    · have hpX : p ∉ X := fun h => hp (mem_union_left _ h)
      have h1 : (univ.filter fun t => p ∈ tr t ∧ ¬ Usable tr X β t) ⊆ ((At tr p).filter fun t => ¬ Us tr bag t) ∪
          X.biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
        intro t ht
        obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
        by_cases h3 : ∀ q ∈ tr t, q ∉ X
        · exact mem_union_left _ (mem_filter.2 ⟨mem_At.2 h1, fun h => h2 ((usb t h3).2 h)⟩)
        · push Not at h3
          obtain ⟨q, hq, hqX⟩ := h3
          exact mem_union_right _ (mem_biUnion.2 ⟨q, hqX, mem_filter.2 ⟨mem_univ _, h1, hq⟩⟩)
      have h2 := (card_le_card h1).trans (card_union_le _ _)
      have h3 : (X.biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ X.card * 2 :=
        card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q hq => two p q fun h => hpX (h ▸ hq))
      have h4 := unle p
      have h5 := hov p hpX
      unfold un at h4
      omega
    · have h1 : ((univ : Finset W).biUnion fun x => (bp X β x).offDiag) ⊆ (M₀ ∪ M₁).biUnion fun p =>
          ((univ.filter fun q => bag q = bag p).erase p).image fun q => (p, q) := by
        rintro ⟨p, q⟩ h
        obtain ⟨x, -, h⟩ := mem_biUnion.1 h
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 h
        have e1 := hbp.1 h1
        have e2 := hbp.1 h2
        have hpM : p ∈ M₀ ∪ M₁ := by
          by_contra hM
          exact h3 (H.sg p q (hC p (mem_bp.1 h1).1) hM (e2.trans e1.symm)).symm
        exact mem_biUnion.2 ⟨p, hpM, mem_image.2 ⟨q, mem_erase.2 ⟨fun h => h3 h.symm,
          mem_filter.2 ⟨mem_univ _, e2.trans e1.symm⟩⟩, rfl⟩⟩
      refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun p hp => ?_).trans ?_))
      · refine card_image_le.trans ?_
        have e1 : ((univ.filter fun q => bag q = bag p).erase p).card = _ :=
          card_erase_of_mem (mem_filter.2 ⟨mem_univ _, rfl⟩)
        have := fb (bag p) fun h => H.dis p hp ((H.fbC P₀ H.h0 p).1 h)
        omega
      · have := card_union_le M₀ M₁
        have := H.c0
        have := H.c1
        rw [smul_eq_mul]
        omega
  have sub : ∀ p, nbr (fun t : {t // Usable tr X β t} => tr t.1) p ⊆ nbr tr p := fun p q hq => by
    obtain ⟨h1, t, h2, h3⟩ := mem_nbr.1 hq
    exact mem_nbr.2 ⟨h1, t.1, h2, h3⟩
  rcases forest_or_normal Graphic.graphicParity (fun t : {t // Usable tr X β t} => (tr t.1).image β) B.H.card3 hWodd with
    ⟨S, s1, s2⟩ | ⟨⟨N⟩⟩
  swap
  · exfalso
    refine contra B N (Np := M₀) (Nq := M₁) (L := L) (fun p q hq => ?_) (fun p hp h0 h1 => ?_) (fun S hS => ?_)
      (fun S hS => ?_) H.c0 H.c1 subset_union_right inter_subset_left inter_subset_right H.cJ (by omega) (by omega)
    · exact (card_le_card (inter_subset_inter (sub p) (sub q))).trans (H.com p q (sub p hq))
    · have hpX : p ∉ X := fun h => hp (mem_union_left _ h)
      refine le_antisymm (card_le_one.2 fun q hq q' hq' => ?_) (card_pos.2 ⟨p, mem_bp.2 ⟨hp, rfl⟩⟩)
      have key : ∀ q ∈ bp (X ∪ J) β (β p), q = p := fun q hq => by
        rw [hbpJ, mem_sdiff, mem_filter, hβ p hpX] at hq
        exact H.sg p q (hC p hpX) (by rw [mem_union, not_or]; exact ⟨h0, h1⟩) hq.1.2
      rw [key q hq, key q' hq']
    · exact (card_le_card (inter_subset_inter_left (sub S))).trans (H.n0 S hS)
    · exact (card_le_card (inter_subset_inter_left (sub S))).trans (H.n1 S hS)
  -- the two parts of the tree
  let φ : {t // Usable tr X β t} → TU tr bag := fun t => ⟨t.1, (usb t.1 t.2.1).1 t.2⟩
  refine ⟨S₀ ∪ S.image φ, ?_, ?_⟩
  · set Q := joinS (ta tr bag) ((S₀ ∪ S.image φ : Finset (TU tr bag)) : Set (TU tr bag)) with hQ
    have q1 : joinS (ta tr bag) (S₀ : Set (TU tr bag)) ≤ Q := joinS_mono (by
      rw [coe_union]; exact Set.subset_union_left)
    have h1 : classes (joinS (fun t : {t // Usable tr X β t} => (tr t.1).image β) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at s1; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (fun t : {t // Usable tr X β t} => (tr t.1).image β) (S : Set _) ≤ Q.comap Subtype.val := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, ht, hx, hy⟩
      have key : ∀ x ∈ (tr t.1).image β, x.1 ∈ ta tr bag (φ t) := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        rw [hβ p (t.2.1 p hp)]; exact mem_image_of_mem _ hp
      exact joinS_of (by rw [coe_union]; exact Or.inr (mem_coe.2 (mem_image_of_mem _ (mem_coe.1 ht)))) (key x hx) (key y hy)
    have h4 : ∀ x y : W, Q x.1 y.1 := fun x y =>
      h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
    intro x y
    obtain ⟨x', hx, ex⟩ := K.con x
    obtain ⟨y', hy, ey⟩ := K.con y
    exact Q.trans (q1 ex) (Q.trans (h4 ⟨x', hx⟩ ⟨y', hy⟩) (Q.symm (q1 ey)))
  · have h1 := card_union_le S₀ (S.image φ)
    have h2 := card_image_le (s := S) (f := φ)
    have h3 := K.cS
    omega

end ReflChain
