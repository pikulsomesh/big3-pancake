import Reflection.Curve
import BagTree.Tree

/-! The tree on bags if `D ∩ aDa = {1, r}` (`ODD_OVERLAP.md`, Proposition 6): the point graph has
degree `|bc|`, and two points are on at most two common hexagons. The bags have at most 2 points; the
abstract count is the one of `BagTree`. -/

namespace Reflection

open HardCase PathTheorem CoreLoop OddOrders Finset BagTree
open HardCase.Pts (cod cr)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable (H : Pts a b c D) (E : Fl a b c D χ r n)
include H E

/-- Two points are on at most two hexagons, by elements. -/
lemma card_two2 [Fintype G] {p q : G ⧸ D} (h : p ≠ q) :
    (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ 12 := by
  by_cases h0 : ∃ e, p ∈ tri a b D e ∧ q ∈ tri a b D e
  swap
  · rw [filter_eq_empty_iff.2 fun e _ he => h0 ⟨e, he⟩]; simp
  obtain ⟨e, h1, h2⟩ := h0
  obtain ⟨x, -, x2, x3⟩ := step_tri H h1 h2 h
  have : (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e) ⊆
      (univ.filter fun y => hx a b y = hx a b x) ∪ univ.filter fun y => hx a b y = hx a b (x * r) := by
    intro e' he'
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 he'
    obtain ⟨y, y1, y2, y3⟩ := step_tri H h1' h2' h
    rcases E.flag H (x2.trans y2.symm) (x3.trans y3.symm) with rfl | rfl
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, y1.symm⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y1.symm⟩)
  have h3 := (card_le_card this).trans (card_union_le _ _)
  have h4 := card_hx (a := a) (b := b) H x
  have h5 := card_hx (a := a) (b := b) H (x * r)
  omega

variable (hD : Nat.card D = 2 * orderOf (c * b))
include hD

lemma nbrs_card2 [Fintype G] : (nbrs a D).ncard = orderOf (c * b) := by
  have h1 := Explode.card_nbrs (D := D) H.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have hr : r ≠ 1 := fun h => by
    have := E.sg; rw [h, map_one] at this; exact absurd this (by decide)
  have h2 : ((D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) = {1, r} := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      refine E.only x hx ?_
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx'
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      rwa [show a * (a * y * a) * a = (a * a) * y * (a * a) by simp only [mul_assoc], H.a2, one_mul,
        mul_one]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · refine ⟨E.mem, Subgroup.mem_map.2 ⟨x, E.mem, ?_⟩⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
        rw [E.com, mul_assoc, H.a2, mul_one]
  have h3 : Nat.card (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, h2, Set.ncard_pair hr.symm]
  rw [h3, hD] at h1
  omega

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

variable [Fintype G] {V : Type v} {X₀ : Finset (G ⧸ D)} {bag : G ⧸ D → V} {m : ℕ}

/-- **Bags** of at most 2 points: (B1) and (B2) of `ODD_OVERLAP.md`, 5.6, with other constants. -/
structure Bags2 (a : G) (D : Subgroup G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V) (m : ℕ) :
    Prop where
  surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x
  two : ∀ x, {p | p ∉ X₀ ∧ bag p = x}.ncard ≤ 2
  near : ∀ p, p ∉ X₀ → 2000 * {q | Nb a D p q ∧
    (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)}.ncard ≤ m
  small : 1000 * X₀.card ≤ m
  pairs : {s : (G ⧸ D) × (G ⧸ D) |
    s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2}.ncard ≤ 10 * m

omit [Fintype G] in
lemma Bags2.old (B : Bags2 a D X₀ bag m) : Bags a D X₀ bag m :=
  ⟨B.surj, fun x => (B.two x).trans (by norm_num), fun p hp => by have := B.near p hp; omega,
    B.small, B.pairs⟩

lemma Bags2.two' (B : Bags2 a D X₀ bag m) (x : V) : (bpts X₀ bag x).card ≤ 2 := by
  have := B.two x
  rwa [ncard_setOf] at this

lemma Bags2.near' (B : Bags2 a D X₀ bag m) (p : G ⧸ D) (hp : p ∉ X₀) :
    2000 * (nearS a X₀ bag p).card ≤ m := by
  have := B.near p hp
  rwa [ncard_setOf] at this

section
variable [Fintype (TB a b D X₀ bag)] (H : Pts a b c D) (E : Fl a b c D χ r n)
  (B : Bags2 a D X₀ bag m)
include H E B

/-- The hexagons at `p` with a point of `nearS`. -/
lemma near_deg2 {p : G ⧸ D} (hp : p ∉ X₀) :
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
lemma ub_deg2 (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) {p : G ⧸ D}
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
  have h3 := near_deg2 (b := b) H E B hp
  omega

/-- The usable hexagons at a bag with another bag of two or more points. -/
lemma few_bv2 (x : V) : 1000 * (univ.filter fun t : TB a b D X₀ bag =>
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
  exact sum_le_card_nsmul _ _ _ fun p hp => near_deg2 H E B (mem_bpts.1 hp).1

variable [Fintype V] (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b))
  (hm0 : 30000 ≤ m)
include hD hm hm0

omit [Fintype (TB a b D X₀ bag)] in
/-- The number of bags. -/
lemma tot_bv2 : m ≤ 25 * Fintype.card V := by
  have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
    rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
  rw [nbrs_card2 H E hD, ← hm, ← card_univ] at h1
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
  omega

/-- The cut bound for bags. -/
lemma cut_bv2 (A : Finset V) (h1 : m ≤ 100 * A.card) (h2 : m ≤ 100 * Aᶜ.card) :
    100 * (m * 6) ≤ (univ.filter fun t : TB a b D X₀ bag =>
      (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A).card := by
  set C := A.biUnion (bpts X₀ bag)
  have k1 : A.card ≤ C.card := card_bpts B.old A
  have k2 : Aᶜ.card ≤ Cᶜ.card := by
    refine (card_bpts B.old Aᶜ).trans (card_le_card fun p hp => ?_)
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    rw [mem_compl, mem_biUnion]
    rintro ⟨y, hy, hpy⟩
    refine mem_compl.1 hx ?_
    rwa [← (mem_bpts.1 hpx).2, (mem_bpts.1 hpy).2]
  have h3 := cr_big2 H E hD C (by omega) (by omega)
  rw [← hm] at h3
  set F := univ.filter fun t : TB a b D X₀ bag => (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A
  set W := univ.filter fun s : (G ⧸ D) × (G ⧸ D) =>
    s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2
  have h4 : cr a b D C ≤ F.card + X₀.card * (m * 6) + W.card * 12 := by
    have h6 : (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧ ∃ p ∈ tri a b D e, p ∉ C) ⊆
        (F.image Subtype.val ∪ X₀.biUnion fun p => univ.filter fun e => p ∈ tri a b D e) ∪
          W.biUnion fun s => univ.filter fun e => s.1 ∈ tri a b D e ∧ s.2 ∈ tri a b D e := by
      intro e he
      obtain ⟨-, ⟨p, hp, hpC⟩, q, hq, hqC⟩ := mem_filter.1 he
      by_cases h : ∃ q ∈ tri a b D e, q ∈ X₀
      · obtain ⟨q, hq, h⟩ := h
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨q, h,
          mem_filter.2 ⟨mem_univ _, hq⟩⟩))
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
    rw [Explode.cr_def]
    refine (le_of_eq (by congr!)).trans ((card_le_card h6).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)) ?_)))
    · refine card_biUnion_le.trans (sum_le_card_nsmul _ _ (m * 6) fun q _ => ?_)
      rw [hm]; exact (deg_six H hD q).le
    · exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 12 fun s hs =>
        card_two2 H E (mem_filter.1 hs).2.2.2.1)
  have h5 : W.card ≤ 10 * m := by have := B.pairs; rwa [ncard_setOf] at this
  have h6 := B.small
  have h7 : (24000 + 200 * X₀.card) * (m * 6) ≤ m * (m * 6) := Nat.mul_le_mul_right _ (by omega)
  have h8 : (24000 + 200 * X₀.card) * (m * 6) = 24000 * (m * 6) + 200 * (X₀.card * (m * 6)) := by
    ring
  omega

end

/-- **The conditions of the abstract theorem.** -/
theorem toSysB2 {V : Type u} [Fintype V] {bag : G ⧸ D → V} [Fintype (TB a b D X₀ bag)]
    (H : Pts a b c D) (E : Fl a b c D χ r n) (B : Bags2 a D X₀ bag m)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 30000 ≤ m) :
    SysB (bv (a := a) (b := b) (D := D) (X₀ := X₀) (bag := bag))
      (fun x => (bpts X₀ bag x).card) (m * 6) m := by
  refine ⟨bv_card H, by omega, by omega, fun x => ⟨?_, B.old.four' x⟩, fun x => ?_, fun x => ?_,
    fun x y hxy => ?_, few_bv2 H E B, tot_bv2 (b := b) H E B hD hm hm0, cut_bv2 H E B hD hm hm0⟩
  · obtain ⟨p, hp⟩ := B.surj x
    exact card_pos.2 ⟨p, mem_bpts.2 hp⟩
  · rw [bv_deg, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p _ => ?_
    rw [hm, ← deg_six H hD p]
    exact card_le_card fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2⟩
  · rw [bv_deg, mul_sum, show 999 * (m * 6 * (bpts X₀ bag x).card) =
      (bpts X₀ bag x).card * (999 * (m * 6)) by ring, ← smul_eq_mul (bpts X₀ bag x).card]
    exact card_nsmul_le_sum _ _ _ fun p hp => ub_deg2 H E B hD hm (mem_bpts.1 hp).1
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

/-- **The tree on bags** (`ODD_OVERLAP.md`, Proposition 6). -/
theorem exists_tree2 {V : Type u} [Finite V] {bag : G ⧸ D → V}
    (H : Pts a b c D) (E : Fl a b c D χ r n) (B : Bags2 a D X₀ bag m)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 30000 ≤ m)
    (hodd : Odd (Nat.card V)) :
    ∃ S : Finset G, (∀ e ∈ S, Ub a b D X₀ bag e) ∧
      JoinsV a b (fun g : G => bag (g : G ⧸ D)) S ∧ 2 * S.card + 1 = Nat.card V := by
  have : Fintype V := Fintype.ofFinite _
  have : Fintype (TB a b D X₀ bag) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨S, hS, hcard⟩ := SysB.exists_forest (toSysB2 H E B hD hm hm0) hodd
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

end Reflection
