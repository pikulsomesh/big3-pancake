import Reflection.Assemble
import EvenRefl.Flag
import Dense.AlgCount

/-! The tree on bags of one or two points when the set `X₀` of points without a bag may be as large as
the set of neighbours of a point, if two points have few common neighbours. -/

namespace EvenRefl

open HardCase PathTheorem CoreLoop OddOrders Finset BagTree

open ShortChains (Common)
open HardCase.Pts (cod cr)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section count
variable [Fintype G]

/-- The number of pairs of neighbours in `A`. -/
noncomputable def inn (a : G) (D : Subgroup G) (A : Finset (G ⧸ D)) : ℕ :=
  ∑ q ∈ A, (A.filter fun p => BagTree.Nb a D p q).card

/-- Counting common neighbours. -/
lemma inn_sq {J : ℕ} (hJ : Common a D J) (A : Finset (G ⧸ D)) :
    inn a D A ^ 2 ≤ A.card * (J * A.card ^ 2 + inn a D A) := by
  refine (Dense.sq_sum_le_card _ _).trans (Nat.mul_le_mul_left _ ?_)
  have h1 : ∀ q ∈ A, (A.filter fun p => BagTree.Nb a D p q).card ^ 2 =
      ∑ x ∈ A ×ˢ A, if BagTree.Nb a D x.1 q ∧ BagTree.Nb a D x.2 q then 1 else 0 := by
    intro q _
    rw [← card_filter, sq, ← card_product, ← filter_product]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ x ∈ A ×ˢ A, (∑ q ∈ A, if BagTree.Nb a D x.1 q ∧ BagTree.Nb a D x.2 q then 1 else 0) ≤
      J + if x.1 = x.2 then (A.filter fun q => BagTree.Nb a D x.1 q).card else 0 := by
    rintro ⟨p, p'⟩ _
    rw [← card_filter]
    by_cases h : p = p'
    · subst h
      simp only [and_self, ite_true]; omega
    · simp only [h, ite_false, add_zero]
      refine le_trans ?_ (hJ p p' h)
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun q hq => (mem_filter.1 (mem_coe.1 hq)).2) (Set.toFinite _)
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_const, card_product, smul_eq_mul, sum_product]
  have h3 : ∀ p ∈ A, (∑ y ∈ A, if (p, y).1 = (p, y).2 then
      (A.filter fun q => BagTree.Nb a D (p, y).1 q).card else 0) =
        (A.filter fun q => BagTree.Nb a D p q).card := fun p hp => by
    simp only [sum_ite_eq, hp, ite_true]
  rw [sum_congr rfl h3]
  have h4 : ∑ p ∈ A, (A.filter fun q => BagTree.Nb a D p q).card = inn a D A := by
    simp only [inn, card_filter]; exact sum_comm
  rw [h4]
  apply le_of_eq; ring

/-- A point has `|bc|` neighbours. -/
lemma nb_card (H : Pts a b c D) (E : Fl a b c D χ r n) (hD : Nat.card D = 2 * orderOf (c * b))
    (p : G ⧸ D) : (univ.filter fun q => BagTree.Nb a D p q).card = orderOf (c * b) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  rw [← nbrs_card2 H E hD, ← Set.ncard_coe_finset]
  have : ((univ.filter fun q => BagTree.Nb a D (u : G ⧸ D) q : Finset (G ⧸ D)) : Set (G ⧸ D)) =
      (fun q => u • q) '' nbrs a D := by
    ext q
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨x, h1, rfl⟩
      refine ⟨((u⁻¹ * x * a : G) : G ⧸ D), ⟨_, QuotientGroup.eq.1 h1.symm, rfl⟩, ?_⟩
      change ((u * (u⁻¹ * x * a) : G) : G ⧸ D) = _
      congr 1; group
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨u * x, QuotientGroup.mk_mul_of_mem _ hx, by
        change _ = ((u * (x * a) : G) : G ⧸ D); rw [mul_assoc]⟩
  rw [this, Set.ncard_image_of_injective _ (MulAction.injective u)]

/-- The number of points. -/
lemma pts_card (H : Pts a b c D) (E : Fl a b c D χ r n) (hD : Nat.card D = 2 * orderOf (c * b))
    {J : ℕ} (hJ : Common a D J) :
    orderOf (c * b) ^ 2 ≤ J * Fintype.card (G ⧸ D) + orderOf (c * b) := by
  have h1 := inn_sq hJ (univ : Finset (G ⧸ D))
  have h2 : inn a D (univ : Finset (G ⧸ D)) = Fintype.card (G ⧸ D) * orderOf (c * b) := by
    have h4 : inn a D (univ : Finset (G ⧸ D)) =
        ∑ p : G ⧸ D, (univ.filter fun q => BagTree.Nb a D p q).card := by
      simp only [inn, card_filter]; exact sum_comm
    rw [h4, sum_congr rfl fun p _ => nb_card H E hD p, sum_const, smul_eq_mul, card_univ]
  rw [h2, card_univ] at h1
  have hv : 0 < Fintype.card (G ⧸ D) := Fintype.card_pos
  set v := Fintype.card (G ⧸ D)
  set m := orderOf (c * b)
  refine Nat.le_of_mul_le_mul_left (c := v ^ 2) ?_ (by positivity)
  calc v ^ 2 * m ^ 2 = (v * m) ^ 2 := by ring
    _ ≤ _ := h1
    _ = _ := by ring

lemma cod_nb (H : Pts a b c D) (E : Fl a b c D χ r n) {p q : G ⧸ D} (hne : p ≠ q) :
    cod a b D p q ≤ if BagTree.Nb a D p q then 12 else 0 := by
  have hc : cod a b D p q = (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card := by
    unfold cod; congr!
  rw [hc]
  split_ifs with h
  · exact card_two2 H E hne
  · rw [Nat.le_zero, card_eq_zero]
    exact eq_empty_of_forall_notMem fun g hg =>
      h (nb_of_tri H (mem_filter.1 hg).2.1 (mem_filter.1 hg).2.2 hne)

/-- The cut bound for sets that are not too large. -/
lemma cr_small (H : Pts a b c D) (E : Fl a b c D χ r n) (hD : Nat.card D = 2 * orderOf (c * b))
    {J : ℕ} (hJ : Common a D J) (hm : 100 ≤ orderOf (c * b)) (A : Finset (G ⧸ D))
    (hA : 16 * (J * A.card) ≤ orderOf (c * b) ^ 2) : 4 * orderOf (c * b) * A.card ≤ cr a b D A := by
  have h1 : 2 * cr a b D A + ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q =
      2 * (A.card * (3 * Nat.card D)) := by convert H.cr_pairs A
  have h2 := inn_sq hJ A
  set m := orderOf (c * b)
  have h3 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q ≤ 12 * inn a D A := by
    have h4 : inn a D A = ∑ p ∈ A, (A.filter fun q => BagTree.Nb a D p q).card := by
      simp only [inn, card_filter]; exact sum_comm
    rw [h4, mul_sum]
    refine sum_le_sum fun p _ => ?_
    refine (sum_le_sum fun q hq => cod_nb H E (ne_of_mem_erase hq).symm).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  have h4 : 3 * inn a D A ≤ m * A.card := by
    by_contra h
    push Not at h
    set x := A.card
    set e := inn a D A
    -- `e² ≤ J x³ + x e`, `16 J x ≤ m²`, `3 e > m x`
    have k1 : 16 * e ^ 2 ≤ m ^ 2 * x ^ 2 + 16 * (x * e) := by
      calc 16 * e ^ 2 ≤ 16 * (x * (J * x ^ 2 + e)) := Nat.mul_le_mul_left _ h2
        _ = 16 * (J * x) * x ^ 2 + 16 * (x * e) := by ring
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _
    have k2 : m ^ 2 * x ^ 2 ≤ 9 * e ^ 2 := by
      calc m ^ 2 * x ^ 2 = (m * x) ^ 2 := by ring
        _ ≤ (3 * e) ^ 2 := Nat.pow_le_pow_left h.le 2
        _ = _ := by ring
    have k3 : 100 * x ≤ 3 * e := (Nat.mul_le_mul_right _ hm).trans h.le
    have k4 : 100 * (x * e) ≤ 3 * e ^ 2 := by
      calc 100 * (x * e) = 100 * x * e := by ring
        _ ≤ 3 * e * e := Nat.mul_le_mul_right _ k3
        _ = _ := by ring
    have k5 : 0 < e := by omega
    have k6 : 0 < e ^ 2 := by positivity
    omega
  have h5 : 2 * (A.card * (3 * Nat.card D)) = 12 * (m * A.card) := by rw [hD]; ring
  have h6 : 4 * m * A.card = 4 * (m * A.card) := by ring
  omega

end count

variable [Fintype G] {V : Type v} {X₀ : Finset (G ⧸ D)} {bag : G ⧸ D → V} {m : ℕ}

/-- **Bags** of at most 2 points; `X₀` may have `2m` points. -/
structure Bags3 (a : G) (D : Subgroup G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V) (m : ℕ) :
    Prop where
  surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x
  two : ∀ x, {p | p ∉ X₀ ∧ bag p = x}.ncard ≤ 2
  near : ∀ p, p ∉ X₀ → 2000 * {q | BagTree.Nb a D p q ∧
    (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)}.ncard ≤ m
  small : X₀.card ≤ 2 * m
  pairs : {s : (G ⧸ D) × (G ⧸ D) |
    s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2}.ncard ≤ 10 * m

lemma Bags3.two' (B : Bags3 a D X₀ bag m) (x : V) : (bpts X₀ bag x).card ≤ 2 := by
  have := B.two x
  rwa [ncard_setOf] at this

lemma Bags3.near' (B : Bags3 a D X₀ bag m) (p : G ⧸ D) (hp : p ∉ X₀) :
    2000 * (nearS a X₀ bag p).card ≤ m := by
  have := B.near p hp
  rwa [ncard_setOf] at this

lemma card_bpts3 (B : Bags3 a D X₀ bag m) (A : Finset V) : A.card ≤ (A.biUnion (bpts X₀ bag)).card := by
  choose g hg using B.surj
  refine card_le_card_of_injOn g (fun x hx => mem_coe.2 (mem_biUnion.2 ⟨x, mem_coe.1 hx,
    mem_bpts.2 (hg x)⟩)) fun x _ y _ h => ?_
  rw [← (hg x).2, h, (hg y).2]

section
variable [Fintype (TB a b D X₀ bag)] (H : Pts a b c D) (E : Fl a b c D χ r n)
  (B : Bags3 a D X₀ bag m)
include H E B

/-- The hexagons at `p` with a point of `nearS`. -/
lemma near_deg3 {p : G ⧸ D} (hp : p ∉ X₀) :
    1000 * ((nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
      p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ m * 6 := by
  have h1 : ((nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
      p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ (nearS a X₀ bag p).card * 12 := by
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ 12 fun q _ => ?_)
    by_cases h : p = q
    · simp [h]
    · refine le_trans (card_le_card fun e he => ?_) (card_two2 H E h)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2⟩
  have h2 := B.near' p hp
  omega

/-- (F1): the usable hexagons at a point. -/
lemma ub_deg3 (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) {p : G ⧸ D}
    (hp : p ∉ X₀) : 999 * (m * 6) ≤
      1000 * (univ.filter fun e => Ub a b D X₀ bag e ∧ p ∈ tri a b D e).card := by
  have h0 := deg_six H hD p
  rw [← hm] at h0
  have h1 : (univ.filter fun e => p ∈ tri a b D e) ⊆
      (univ.filter fun e => Ub a b D X₀ bag e ∧ p ∈ tri a b D e) ∪
        (nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
          p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e := by
    intro e he
    have he := (mem_filter.1 he).2
    by_cases hu : Ub a b D X₀ bag e
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hu, he⟩)
    refine mem_union_right _ ?_
    have key : ∀ q ∈ tri a b D e, p ≠ q → (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q) →
        e ∈ (nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
          p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e := fun q hq hpq h =>
      mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, nb_of_tri H he hq hpq, h⟩,
        mem_filter.2 ⟨mem_univ _, hpq, he, hq⟩⟩
    by_cases hx : ∃ q ∈ tri a b D e, q ∈ X₀
    · obtain ⟨q, hq, h⟩ := hx
      exact key q hq (fun h' => hp (h' ▸ h)) (Or.inl h)
    push Not at hx
    obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ tri a b D e, ∃ r ∈ tri a b D e, bag q = bag r ∧ q ≠ r := by
      by_contra hcon
      push Not at hcon
      exact hu ⟨hx, hcon⟩
    by_cases hpq : p = q
    · exact key r hr (hpq ▸ hne) (Or.inr ⟨q, hx q hq, hne, hqr⟩)
    · exact key q hq hpq (Or.inr ⟨r, hx r hr, hne.symm, hqr.symm⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := near_deg3 (b := b) H E B hp
  omega

/-- The usable hexagons at a bag with another bag of two or more points. -/
lemma few_bv3 (x : V) : 1000 * (univ.filter fun t : TB a b D X₀ bag =>
    x ∈ bv t ∧ ∃ y ∈ bv t, y ≠ x ∧ 2 ≤ (bpts X₀ bag y).card).card ≤
      m * 6 * (bpts X₀ bag x).card := by
  have h1 : (univ.filter fun t : TB a b D X₀ bag =>
      x ∈ bv t ∧ ∃ y ∈ bv t, y ≠ x ∧ 2 ≤ (bpts X₀ bag y).card).card ≤
      ∑ p ∈ bpts X₀ bag x, ((nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
        p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e).card := by
    refine le_trans ?_ card_biUnion_le
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
    obtain ⟨-, h1, y, hy, hyx, hy2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨p, hp, h1⟩ := mem_bv.1 h1
    obtain ⟨q, hq, h2⟩ := mem_bv.1 hy
    have hpq : p ≠ q := fun h => hyx (by rw [← (mem_bpts.1 hq).2, ← h, (mem_bpts.1 hp).2])
    obtain ⟨r, hr, hrq⟩ := exists_mem_ne (by omega : 1 < (bpts X₀ bag y).card) q
    obtain ⟨r1, r2⟩ := mem_bpts.1 hr
    exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _,
      nb_of_tri H h1 h2 hpq, Or.inr ⟨r, r1, hrq, r2.trans (mem_bpts.1 hq).2.symm⟩⟩,
      mem_filter.2 ⟨mem_univ _, hpq, h1, h2⟩⟩⟩)
  refine (Nat.mul_le_mul_left _ h1).trans ?_
  rw [mul_sum, mul_comm (m * 6), ← smul_eq_mul (bpts X₀ bag x).card]
  exact sum_le_card_nsmul _ _ _ fun p hp => near_deg3 H E B (mem_bpts.1 hp).1

variable [Fintype V] {J : ℕ} (hJ : Common a D J) (hJm : 10 ^ 6 * J ≤ m)
  (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 10 ^ 6 ≤ m)
include hJ hJm hD hm hm0

omit [Fintype (TB a b D X₀ bag)] in
/-- The number of bags. -/
lemma tot_bv3 : m ≤ 25 * Fintype.card V := by
  have h1 := pts_card H E hD hJ
  rw [← hm, ← card_univ] at h1
  have h2 : (univ : Finset (G ⧸ D)) ⊆ X₀ ∪ (univ : Finset V).biUnion (bpts X₀ bag) := by
    intro p _
    by_cases h : p ∈ X₀
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.2 ⟨bag p, mem_univ _, mem_bpts.2 ⟨h, rfl⟩⟩)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := B.small
  have h6 : ((univ : Finset V).biUnion (bpts X₀ bag)).card ≤ Fintype.card V * 2 := by
    rw [← card_univ]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun x _ => B.two' x)
  by_contra hcon
  push Not at hcon
  have h7 : (univ : Finset (G ⧸ D)).card ≤ 3 * m := by omega
  have h8 : 10 ^ 6 * m ^ 2 ≤ m * (3 * m) + 10 ^ 6 * m := by
    calc 10 ^ 6 * m ^ 2 ≤ 10 ^ 6 * (J * (univ : Finset (G ⧸ D)).card + m) := Nat.mul_le_mul_left _ h1
      _ = 10 ^ 6 * J * (univ : Finset (G ⧸ D)).card + 10 ^ 6 * m := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul hJm h7) _
  have h9 : 10 ^ 6 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm0
  have h10 : m * (3 * m) = 3 * m ^ 2 := by ring
  have h11 : 0 < m ^ 2 := by positivity
  omega

/-- The usable hexagons that meet a set of bags and its complement; `L` bounds the hexagons lost at
`X₀`. -/
lemma cut_loss (A : Finset V) {L : ℕ}
    (hL : (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ A.biUnion (bpts X₀ bag)) ∧
      ∃ q ∈ tri a b D e, q ∈ X₀).card ≤ L) :
    cr a b D (A.biUnion (bpts X₀ bag)) ≤ (univ.filter fun t : TB a b D X₀ bag =>
      (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A).card + L + 10 * m * 12 := by
  set C := A.biUnion (bpts X₀ bag)
  set F := univ.filter fun t : TB a b D X₀ bag => (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A
  set W := univ.filter fun s : (G ⧸ D) × (G ⧸ D) =>
    s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2
  have h6 : (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧ ∃ p ∈ tri a b D e, p ∉ C) ⊆
      (F.image Subtype.val ∪ univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧
        ∃ q ∈ tri a b D e, q ∈ X₀) ∪
        W.biUnion fun s => univ.filter fun e => s.1 ∈ tri a b D e ∧ s.2 ∈ tri a b D e := by
    intro e he
    obtain ⟨-, ⟨p, hp, hpC⟩, q, hq, hqC⟩ := mem_filter.1 he
    by_cases h : ∃ q ∈ tri a b D e, q ∈ X₀
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨p, hp, hpC⟩, h⟩))
    push Not at h
    by_cases h' : ∃ p ∈ tri a b D e, ∃ q ∈ tri a b D e, bag p = bag q ∧ p ≠ q
    · obtain ⟨p, hp, q, hq, h1, h2⟩ := h'
      exact mem_union_right _ (mem_biUnion.2 ⟨(p, q), mem_filter.2 ⟨mem_univ _, h p hp, h q hq,
        h2, h1⟩, mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩)
    push Not at h'
    refine mem_union_left _ (mem_union_left _ (mem_image.2 ⟨⟨e, h, h'⟩,
      mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, rfl⟩))
    · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpC
      exact ⟨x, mem_bv.2 ⟨p, hpx, hp⟩, hx⟩
    · exact ⟨bag q, mem_image_of_mem _ hq, fun h' => hqC
        (mem_biUnion.2 ⟨_, h', mem_bpts.2 ⟨h q hq, rfl⟩⟩)⟩
  have h5 : W.card ≤ 10 * m := by have := B.pairs; rwa [ncard_setOf] at this
  have h7 : (W.biUnion fun s => univ.filter fun e => s.1 ∈ tri a b D e ∧ s.2 ∈ tri a b D e).card ≤
      W.card * 12 := card_biUnion_le.trans (sum_le_card_nsmul _ _ 12 fun s hs =>
        card_two2 H E (mem_filter.1 hs).2.2.2.1)
  rw [Explode.cr_def]
  have h8 := (card_le_card h6).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le hL)) h7))
  have h9 := Nat.mul_le_mul_right 12 h5
  refine (le_of_eq (by congr!)).trans (h8.trans ?_)
  omega

/-- The cut bound for bags. -/
lemma cut_bv3 (A : Finset V) (h1 : m ≤ 100 * A.card) (h2 : m ≤ 100 * Aᶜ.card) :
    100 * (m * 6) ≤ (univ.filter fun t : TB a b D X₀ bag =>
      (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A).card := by
  have hsm : ∀ A : Finset V, m ≤ 100 * A.card →
      16 * (J * (A.biUnion (bpts X₀ bag)).card) ≤ m ^ 2 →
      100 * (m * 6) ≤ (univ.filter fun t : TB a b D X₀ bag =>
        (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A).card := by
    intro A h1 h3
    set C := A.biUnion (bpts X₀ bag)
    have k1 : A.card ≤ C.card := card_bpts3 B A
    have h4 := cr_small H E hD hJ (by omega) C (by rw [← hm]; exact h3)
    rw [← hm] at h4
    have h5 : (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧ ∃ q ∈ tri a b D e, q ∈ X₀).card ≤
        C.card * m := by
      have h6 : (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧ ∃ q ∈ tri a b D e, q ∈ X₀) ⊆
          C.biUnion fun p => (nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
            p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e := by
        intro e he
        obtain ⟨-, ⟨p, hp, hpC⟩, q, hq, hqX⟩ := mem_filter.1 he
        obtain ⟨x, -, hx⟩ := mem_biUnion.1 hpC
        have hpq : p ≠ q := fun h => (mem_bpts.1 hx).1 (h ▸ hqX)
        exact mem_biUnion.2 ⟨p, hpC, mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _,
          nb_of_tri H hp hq hpq, Or.inl hqX⟩, mem_filter.2 ⟨mem_univ _, hpq, hp, hq⟩⟩⟩
      refine (card_le_card h6).trans (card_biUnion_le.trans ?_)
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      obtain ⟨x, -, hx⟩ := mem_biUnion.1 hp
      have := near_deg3 (b := b) H E B (mem_bpts.1 hx).1
      omega
    have h7 := cut_loss H E B hJ hJm hD hm hm0 A h5
    rw [show A.biUnion (bpts X₀ bag) = C from rfl] at h7
    have h8 : 4 * m * C.card = 3 * (C.card * m) + C.card * m := by ring
    have h9 : 10 ^ 4 * m ≤ C.card * m := Nat.mul_le_mul_right _ (by omega)
    omega
  set C := A.biUnion (bpts X₀ bag) with hC
  by_cases c1 : 16 * (J * C.card) ≤ m ^ 2
  · exact hsm A h1 c1
  by_cases c2 : 16 * (J * (Aᶜ.biUnion (bpts X₀ bag)).card) ≤ m ^ 2
  · refine (hsm Aᶜ h2 c2).trans (card_le_card fun t ht => ?_)
    obtain ⟨-, ⟨x, h3, h4⟩, y, h5, h6⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, ⟨y, h5, not_not.1 fun h => h6 (mem_compl.2 h)⟩, x, h3,
      mem_compl.1 h4⟩
  push Not at c1 c2
  have k2 : (Aᶜ.biUnion (bpts X₀ bag)).card ≤ Cᶜ.card := by
    refine card_le_card fun p hp => ?_
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    rw [mem_compl, mem_biUnion]
    rintro ⟨y, hy, hpy⟩
    refine mem_compl.1 hx ?_
    rwa [← (mem_bpts.1 hpx).2, (mem_bpts.1 hpy).2]
  have J0 : 0 < J := Nat.pos_of_ne_zero fun h => by rw [h] at c1; simp at c1
  -- the bound for all large sets
  set k := m ^ 2 / (32 * J) with hk
  have k3 : k * (32 * J) ≤ m ^ 2 := Nat.div_mul_le_self _ _
  have k4 : m ^ 2 < k * (32 * J) + 32 * J := Nat.lt_div_mul_add (by omega)
  have sm : 10 ^ 6 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm0
  have k5 : 30000 * m ≤ k := by
    by_contra h
    push Not at h
    have h3 : k * (32 * J) + 32 * J ≤ 30000 * m * (32 * J) := by
      calc _ = (k + 1) * (32 * J) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h
    have h4 : 30000 * m * (32 * J) = 960000 * (m * J) := by ring
    have h5 : 10 ^ 6 * (m * J) ≤ m ^ 2 := by
      calc 10 ^ 6 * (m * J) = m * (10 ^ 6 * J) := by ring
        _ ≤ m * m := Nat.mul_le_mul_left _ hJm
        _ = _ := by ring
    omega
  have big : ∀ C : Finset (G ⧸ D), m ^ 2 < 16 * (J * C.card) → k ≤ C.card := by
    intro C h
    by_contra h'
    push Not at h'
    have : C.card * (32 * J) ≤ k * (32 * J) := Nat.mul_le_mul_right _ h'.le
    have h3 : C.card * (32 * J) = 32 * (J * C.card) := by ring
    omega
  have h3 : 4 * m * k ≤ cr a b D C := by
    refine H.cut_general (k := k) (by omega) ?_ (fun B b1 _ b3 => ?_) C (big C c1)
      ((big _ c2).trans (k2.trans (le_of_eq (by congr!))))
    · rw [hD, ← hm]
      calc 4 * m * k ≤ 6 * (m * k) := by have : 4 * m * k = 4 * (m * k) := by ring
                                         omega
        _ = _ := by ring
    · have h4 := cr_small H E hD hJ (by omega) B (by
        rw [← hm]
        refine le_trans ?_ k3
        calc 16 * (J * B.card) ≤ 16 * (J * (2 * k)) := by gcongr; omega
          _ = _ := by ring)
      rw [← hm] at h4
      exact (Nat.mul_le_mul_left _ b1).trans h4
  have h5 := cut_loss H E B hJ hJm hD hm hm0 A (L := 2 * m * (m * 6)) (by
    have h6 : (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧ ∃ q ∈ tri a b D e, q ∈ X₀) ⊆
        X₀.biUnion fun p => univ.filter fun e => p ∈ tri a b D e := by
      intro e he
      obtain ⟨-, -, q, hq, hqX⟩ := mem_filter.1 he
      exact mem_biUnion.2 ⟨q, hqX, mem_filter.2 ⟨mem_univ _, hq⟩⟩
    refine (card_le_card h6).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (m * 6)
      fun q _ => ?_).trans ?_))
    · rw [hm]; exact (deg_six H hD q).le
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ B.small)
  rw [show A.biUnion (bpts X₀ bag) = C from rfl] at h5
  have h6 : 4 * m * (30000 * m) ≤ 4 * m * k := Nat.mul_le_mul_left _ k5
  have h7 : 4 * m * (30000 * m) = 120000 * m ^ 2 := by ring
  have h8 : 2 * m * (m * 6) = 12 * m ^ 2 := by ring
  omega

end

/-- **The conditions of the abstract theorem.** -/
theorem toSysB3 {J : ℕ} {V : Type u} [Fintype V] {bag : G ⧸ D → V} [Fintype (TB a b D X₀ bag)]
    (H : Pts a b c D) (E : Fl a b c D χ r n) (B : Bags3 a D X₀ bag m)
    (hJ : Common a D J) (hJm : 10 ^ 6 * J ≤ m)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 10 ^ 6 ≤ m) :
    SysB (bv (a := a) (b := b) (D := D) (X₀ := X₀) (bag := bag))
      (fun x => (bpts X₀ bag x).card) (m * 6) m := by
  refine ⟨bv_card H, by omega, by omega, fun x => ⟨?_, (B.two' x).trans (by norm_num)⟩, fun x => ?_, fun x => ?_,
    fun x y hxy => ?_, few_bv3 H E B, tot_bv3 (b := b) H E B hJ hJm hD hm hm0, cut_bv3 H E B hJ hJm hD hm hm0⟩
  · obtain ⟨p, hp⟩ := B.surj x
    exact card_pos.2 ⟨p, mem_bpts.2 hp⟩
  · rw [bv_deg, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p _ => ?_
    rw [hm, ← deg_six H hD p]
    exact card_le_card fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2⟩
  · rw [bv_deg, mul_sum, show 999 * (m * 6 * (bpts X₀ bag x).card) =
      (bpts X₀ bag x).card * (999 * (m * 6)) by ring, ← smul_eq_mul (bpts X₀ bag x).card]
    exact card_nsmul_le_sum _ _ _ fun p hp => ub_deg3 H E B hD hm (mem_bpts.1 hp).1
  · -- (F2)
    have h1 : (univ.filter fun t : TB a b D X₀ bag => x ∈ bv t ∧ y ∈ bv t).card ≤
        ∑ p ∈ bpts X₀ bag x, ∑ q ∈ bpts X₀ bag y,
          (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card := by
      refine le_trans ?_ (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
      refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨p, hp, h1⟩ := mem_bv.1 h1
      obtain ⟨q, hq, h2⟩ := mem_bv.1 h2
      exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨q, hq,
        mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩⟩)
    have h2 : ∑ p ∈ bpts X₀ bag x, ∑ q ∈ bpts X₀ bag y,
          (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ 2 * (2 * 12) := by
      refine (sum_le_card_nsmul _ _ (2 * 12) fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (B.two' x))
      refine (sum_le_card_nsmul _ _ 12 fun q hq => ?_).trans (Nat.mul_le_mul_right _ (B.two' y))
      exact card_two2 H E fun h => hxy (by rw [← (mem_bpts.1 hp).2, h, (mem_bpts.1 hq).2])
    calc _ ≤ m * (2 * (2 * 12)) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ ≤ _ := by omega

/-- **The tree on bags** when `X₀` may have about as many points as a point has neighbours. -/
theorem exists_tree3 {J : ℕ} {V : Type u} [Finite V] {bag : G ⧸ D → V}
    (H : Pts a b c D) (E : Fl a b c D χ r n) (B : Bags3 a D X₀ bag m)
    (hJ : Common a D J) (hJm : 10 ^ 6 * J ≤ m)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 10 ^ 6 ≤ m)
    (hodd : Odd (Nat.card V)) :
    ∃ S : Finset G, (∀ e ∈ S, Ub a b D X₀ bag e) ∧
      JoinsV a b (fun g : G => bag (g : G ⧸ D)) S ∧ 2 * S.card + 1 = Nat.card V := by
  have : Fintype V := Fintype.ofFinite _
  have : Fintype (TB a b D X₀ bag) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨S, hS, hcard⟩ := SysB.exists_forest (toSysB3 H E B hJ hJm hD hm hm0) hodd
  refine ⟨S.image Subtype.val, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact t.2
  · intro Q hQ
    have h1 : classes (joinS (bv (a := a) (b := b) (D := D) (X₀ := X₀) (bag := bag))
        (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (bv (a := a) (b := b) (D := D) (X₀ := X₀) (bag := bag)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨e, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ e.1 (mem_image_of_mem _ he)
      have key : ∀ x ∈ bv e, Q (bag (e.1 : G ⧸ D)) x := by
        intro x hxe
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hxe
        simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [Q.refl _, q1, q2]
      exact Q.trans (Q.symm (key x hxe)) (key y hye)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · rw [card_image_of_injective _ Subtype.val_injective]; exact hcard

end EvenRefl
