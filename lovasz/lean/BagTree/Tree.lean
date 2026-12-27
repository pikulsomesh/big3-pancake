import BagTree.Points

/-! The spanning tree on bags (`SHORT_CHAINS.md`, Proposition 3), for the points `gD` and the
hexagons of a group with `D ∩ aDa = 1`. -/

namespace BagTree

open HardCase PathTheorem CoreLoop OddOrders Finset
open HardCase.Pts (cod cr)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {V : Type v}
  {X₀ : Finset (G ⧸ D)} {bag : G ⧸ D → V} {m : ℕ}

/-- **Bags.** The points outside `X₀` are partitioned into bags of at most 4 points: `bag p` is the
bag of `p`; its values on `X₀` play no role. `near` is (B1) of `SHORT_CHAINS.md` with `ξ = 1/1000`:
a point outside `X₀` has at most `m / 1000` neighbours that lie in `X₀` or in a bag of two or more
points. `small` and `pairs` are (B2); `pairs` counts ordered pairs. The numbers are `Set.ncard`, so
that no instances occur; `ncard_setOf` changes them to filters. -/
structure Bags (a : G) (D : Subgroup G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V) (m : ℕ) :
    Prop where
  surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x
  four : ∀ x, {p | p ∉ X₀ ∧ bag p = x}.ncard ≤ 4
  near : ∀ p, p ∉ X₀ → 1000 * {q | Nb a D p q ∧
    (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)}.ncard ≤ m
  small : 1000 * X₀.card ≤ m
  pairs : {s : (G ⧸ D) × (G ⧸ D) |
    s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2}.ncard ≤ 10 * m

omit [Fintype G] in
lemma ncard_setOf {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = (univ.filter P).card := by
  rw [← Set.ncard_coe_finset, coe_filter]; simp

/-- Usable hexagons: no point in `X₀`, and three different bags. -/
def Ub (a b : G) (D : Subgroup G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V) (e : G) : Prop :=
  (∀ p ∈ tri a b D e, p ∉ X₀) ∧ ∀ p ∈ tri a b D e, ∀ q ∈ tri a b D e, bag p = bag q → p = q

/-- The usable hexagons, by their elements. -/
abbrev TB (a b : G) (D : Subgroup G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V) : Type u :=
  {e : G // Ub a b D X₀ bag e}

/-- The bags of a usable hexagon. -/
noncomputable def bv (t : TB a b D X₀ bag) : Finset V := (tri a b D t.1).image bag

/-- The points of a bag. -/
noncomputable def bpts (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V) (x : V) : Finset (G ⧸ D) :=
  univ.filter fun p => p ∉ X₀ ∧ bag p = x

/-- The neighbours of `p` in `X₀` or in bags of two or more points. -/
noncomputable def nearS (a : G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → V) (p : G ⧸ D) :
    Finset (G ⧸ D) :=
  univ.filter fun q => Nb a D p q ∧ (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)

lemma Bags.four' (B : Bags a D X₀ bag m) (x : V) : (bpts X₀ bag x).card ≤ 4 := by
  have := B.four x
  rwa [ncard_setOf] at this

lemma Bags.near' (B : Bags a D X₀ bag m) (p : G ⧸ D) (hp : p ∉ X₀) :
    1000 * (nearS a X₀ bag p).card ≤ m := by
  have := B.near p hp
  rwa [ncard_setOf] at this

lemma mem_bpts {x : V} {p : G ⧸ D} : p ∈ bpts X₀ bag x ↔ p ∉ X₀ ∧ bag p = x := by
  unfold bpts; rw [mem_filter]; exact and_iff_right (mem_univ _)

lemma mem_bv {t : TB a b D X₀ bag} {x : V} :
    x ∈ bv t ↔ ∃ p ∈ bpts X₀ bag x, p ∈ tri a b D t.1 := by
  rw [bv, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, mem_bpts.2 ⟨t.2.1 p hp, rfl⟩, hp⟩
  · rintro ⟨p, hp, h⟩; exact ⟨p, h, (mem_bpts.1 hp).2⟩

lemma cardB [Fintype (TB a b D X₀ bag)] (P : G → Prop)
    [DecidablePred fun t : TB a b D X₀ bag => P t.1]
    [DecidablePred fun e : G => Ub a b D X₀ bag e ∧ P e] :
    (univ.filter fun t : TB a b D X₀ bag => P t.1).card =
      (univ.filter fun e : G => Ub a b D X₀ bag e ∧ P e).card :=
  card_bij (fun t _ => t.1) (fun t ht => mem_filter.2 ⟨mem_univ _, t.2, (mem_filter.1 ht).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    fun g hg => ⟨⟨g, (mem_filter.1 hg).2.1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩, rfl⟩

section
variable [Fintype (TB a b D X₀ bag)] (H : Pts a b c D) (hF : Free a D)

include H in
lemma bv_card (t : TB a b D X₀ bag) : (bv t).card = 3 := by
  rw [bv, card_image_of_injOn, H.tri_card]
  exact fun p hp q hq h => t.2.2 p hp q hq h

/-- The degree of a bag is the sum over its points. -/
lemma bv_deg (x : V) : (univ.filter fun t : TB a b D X₀ bag => x ∈ bv t).card =
    ∑ p ∈ bpts X₀ bag x, (univ.filter fun e => Ub a b D X₀ bag e ∧ p ∈ tri a b D e).card := by
  have h1 : (univ.filter fun t : TB a b D X₀ bag => x ∈ bv t) =
      univ.filter fun t : TB a b D X₀ bag => ∃ p ∈ bpts X₀ bag x, p ∈ tri a b D t.1 :=
    filter_congr fun t _ => mem_bv
  rw [h1, cardB (fun e => ∃ p ∈ bpts X₀ bag x, p ∈ tri a b D e), ← card_biUnion]
  · congr 1; ext e
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h1, h, h2⟩, fun ⟨p, h1, h, h2⟩ => ⟨h, p, h1, h2⟩⟩
  · intro p hp q hq hpq
    refine disjoint_left.2 fun e h1 h2 => hpq ?_
    obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
    exact h3.2 p h4 q (mem_filter.1 h2).2.2 ((mem_bpts.1 hp).2.trans (mem_bpts.1 hq).2.symm)

include H in
lemma nb_of_tri {e : G} {p q : G ⧸ D} (hp : p ∈ tri a b D e) (hq : q ∈ tri a b D e) (h : p ≠ q) :
    Nb a D p q := by
  obtain ⟨x, -, h1, h2⟩ := step_tri H hp hq h
  exact ⟨x, h1, h2⟩

variable (B : Bags a D X₀ bag m)
include B

/-- A set of bags has at least as many points as bags. -/
lemma card_bpts (A : Finset V) : A.card ≤ (A.biUnion (bpts X₀ bag)).card := by
  refine (card_le_card (t := (A.biUnion (bpts X₀ bag)).image bag) fun x hx => ?_).trans
    card_image_le
  obtain ⟨p, hp⟩ := B.surj x
  exact mem_image.2 ⟨p, mem_biUnion.2 ⟨x, hx, mem_bpts.2 hp⟩, hp.2⟩

include H hF

/-- The hexagons at `p` with a point of `nearS`. -/
lemma near_deg {p : G ⧸ D} (hp : p ∉ X₀) :
    1000 * ((nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
      p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ m * 6 := by
  have h1 : ((nearS a X₀ bag p).biUnion fun q => univ.filter fun e =>
      p ≠ q ∧ p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ (nearS a X₀ bag p).card * 6 := by
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ 6 fun q _ => ?_)
    by_cases h : p = q
    · simp [h]
    · refine le_trans (card_le_card fun e he => ?_) (card_two' H hF h)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2⟩
  have h2 : 1000 * (nearS a X₀ bag p).card ≤ m := B.near' p hp
  omega

/-- (F1): the usable hexagons at a point. -/
lemma ub_deg (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) {p : G ⧸ D}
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
  have h3 := near_deg (b := b) H hF B hp
  omega

/-- The usable hexagons at a bag with another bag of two or more points. -/
lemma few_bv (x : V) : 1000 * (univ.filter fun t : TB a b D X₀ bag =>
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
  exact sum_le_card_nsmul _ _ _ fun p hp => near_deg H hF B (mem_bpts.1 hp).1

variable [Fintype V] (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b))
  (hm0 : 30000 ≤ m)
include hD hm hm0

omit [Fintype (TB a b D X₀ bag)] in
/-- The number of bags. -/
lemma tot_bv : m ≤ 25 * Fintype.card V := by
  have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
    rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
  rw [nbrs_card' H hF hD, ← hm, ← card_univ] at h1
  have h2 : (univ : Finset (G ⧸ D)) ⊆ X₀ ∪ (univ : Finset V).biUnion (bpts X₀ bag) := by
    intro p _
    by_cases h : p ∈ X₀
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.2 ⟨bag p, mem_univ _, mem_bpts.2 ⟨h, rfl⟩⟩)
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := B.small
  have h6 : ((univ : Finset V).biUnion (bpts X₀ bag)).card ≤ Fintype.card V * 4 := by
    rw [← card_univ]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 4 fun x _ => B.four' x)
  omega

/-- The cut bound for bags. -/
lemma cut_bv (A : Finset V) (h1 : m ≤ 100 * A.card) (h2 : m ≤ 100 * Aᶜ.card) :
    100 * (m * 6) ≤ (univ.filter fun t : TB a b D X₀ bag =>
      (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A).card := by
  set C := A.biUnion (bpts X₀ bag)
  have k1 : A.card ≤ C.card := card_bpts B A
  have k2 : Aᶜ.card ≤ Cᶜ.card := by
    refine (card_bpts B Aᶜ).trans (card_le_card fun p hp => ?_)
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    rw [mem_compl, mem_biUnion]
    rintro ⟨y, hy, hpy⟩
    refine mem_compl.1 hx ?_
    rwa [← (mem_bpts.1 hpx).2, (mem_bpts.1 hpy).2]
  have h3 := cr_big' H hF hD C (by omega) (by omega)
  rw [← hm] at h3
  set F := univ.filter fun t : TB a b D X₀ bag => (∃ x ∈ bv t, x ∈ A) ∧ ∃ x ∈ bv t, x ∉ A
  set W := univ.filter fun s : (G ⧸ D) × (G ⧸ D) =>
    s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2
  have h4 : cr a b D C ≤ F.card + X₀.card * (m * 6) + W.card * 6 := by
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
    · exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 6 fun s hs =>
        card_two' H hF (mem_filter.1 hs).2.2.2.1)
  have h5 : W.card ≤ 10 * m := by have := B.pairs; rwa [ncard_setOf] at this
  have h6 := B.small
  have h7 : (22000 + 200 * X₀.card) * (m * 6) ≤ m * (m * 6) := Nat.mul_le_mul_right _ (by omega)
  have h8 : (22000 + 200 * X₀.card) * (m * 6) = 22000 * (m * 6) + 200 * (X₀.card * (m * 6)) := by
    ring
  omega

end

/-- **The conditions of the abstract theorem.** -/
theorem toSysB {V : Type u} [Fintype V] {bag : G ⧸ D → V} [Fintype (TB a b D X₀ bag)]
    (H : Pts a b c D) (hF : Free a D) (B : Bags a D X₀ bag m)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 30000 ≤ m) :
    SysB (bv (a := a) (b := b) (D := D) (X₀ := X₀) (bag := bag))
      (fun x => (bpts X₀ bag x).card) (m * 6) m := by
  refine ⟨bv_card H, by omega, by omega, fun x => ⟨?_, B.four' x⟩, fun x => ?_, fun x => ?_,
    fun x y hxy => ?_, few_bv H hF B, tot_bv (b := b) H hF B hD hm hm0, cut_bv H hF B hD hm hm0⟩
  · obtain ⟨p, hp⟩ := B.surj x
    exact card_pos.2 ⟨p, mem_bpts.2 hp⟩
  · rw [bv_deg, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p _ => ?_
    rw [hm, ← deg_six H hD p]
    exact card_le_card fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2⟩
  · rw [bv_deg, mul_sum, show 999 * (m * 6 * (bpts X₀ bag x).card) =
      (bpts X₀ bag x).card * (999 * (m * 6)) by ring, ← smul_eq_mul (bpts X₀ bag x).card]
    exact card_nsmul_le_sum _ _ _ fun p hp => ub_deg H hF B hD hm (mem_bpts.1 hp).1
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
          (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ 4 * (4 * 6) := by
      refine (sum_le_card_nsmul _ _ (4 * 6) fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (B.four' x))
      refine (sum_le_card_nsmul _ _ 6 fun q hq => ?_).trans (Nat.mul_le_mul_right _ (B.four' y))
      exact card_two' H hF fun h => hxy (by rw [← (mem_bpts.1 hp).2, h, (mem_bpts.1 hq).2])
    calc _ ≤ m * (4 * (4 * 6)) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = _ := by ring

/-- The tree, for a type of bags in the universe of `G`. -/
lemma exists_tree_aux {V : Type u} [Fintype V] {bag : G ⧸ D → V}
    (H : Pts a b c D) (hF : Free a D) (B : Bags a D X₀ bag m)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 30000 ≤ m)
    (hodd : Odd (Nat.card V)) :
    ∃ S : Finset G, (∀ e ∈ S, Ub a b D X₀ bag e) ∧
      JoinsV a b (fun g : G => bag (g : G ⧸ D)) S ∧ 2 * S.card + 1 = Nat.card V := by
  have : Fintype (TB a b D X₀ bag) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨S, hS, hcard⟩ := SysB.exists_forest (toSysB H hF B hD hm hm0) hodd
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

/-- Bags may be renamed. -/
lemma Bags.map (B : Bags a D X₀ bag m) {W : Type*} (e : V ≃ W) :
    Bags a D X₀ (fun p => e (bag p)) m := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, B.small, ?_⟩
  · obtain ⟨p, h, h'⟩ := B.surj (e.symm x)
    exact ⟨p, h, by rw [h', e.apply_symm_apply]⟩
  · simpa only [← e.eq_symm_apply] using B.four (e.symm x)
  · simpa only [e.apply_eq_iff_eq] using B.near
  · simpa only [e.apply_eq_iff_eq] using B.pairs

/-- **The tree on bags** (`SHORT_CHAINS.md`, Proposition 3), in the setting `Pts`. -/
theorem exists_tree [Finite V] (H : Pts a b c D) (hF : Free a D) (B : Bags a D X₀ bag m)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : m = orderOf (c * b)) (hm0 : 30000 ≤ m)
    (hodd : Odd (Nat.card V)) :
    ∃ S : Finset G, (∀ e ∈ S, Ub a b D X₀ bag e) ∧
      JoinsV a b (fun g : G => bag (g : G ⧸ D)) S ∧ 2 * S.card + 1 = Nat.card V := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let f : V ≃ ULift.{u} (Fin n) := e.trans Equiv.ulift.symm
  obtain ⟨S, h1, h2, h3⟩ := exists_tree_aux H hF (B.map f) hD hm hm0 (by rwa [← Nat.card_congr f])
  refine ⟨S, fun s hs => ⟨(h1 s hs).1, fun p hp q hq h => (h1 s hs).2 p hp q hq (congrArg f h)⟩,
    fun R hR x y => ?_, by rw [h3, ← Nat.card_congr f]⟩
  have := h2 (R.comap f.symm) (fun s hs => by
    simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using hR s hs) (f x) (f y)
  simpa only [Setoid.comap_rel, Equiv.symm_apply_apply] using this

omit [Fintype G] in
/-- Only the values outside `X₀` matter for the conclusion. -/
lemma joinsV_congr {S : Finset G} {v : G → V} (h1 : ∀ e ∈ S, Ub a b D X₀ bag e)
    (hv : ∀ g : G, (g : G ⧸ D) ∉ X₀ → v g = bag (g : G ⧸ D))
    (h : JoinsV a b (fun g : G => bag (g : G ⧸ D)) S) : JoinsV a b v S := by
  refine fun R hR => h R fun e he => ?_
  have h2 := (h1 e he).1
  simp only [tri, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h2
  have := hR e he
  rwa [hv _ h2.1, hv _ h2.2.1, hv _ h2.2.2] at this

/-- **The tree on bags**, from the bare hypotheses on the group. `G` is finite, generated by
different involutions `a, b, c` with `(ab)³ = 1`, `D = ⟨b, c⟩`, `D ∩ aDa = 1` and `|bc| ≥ 30000`.
For bags as in `Bags`, an odd number of them, there is a set `S` of hexagons without a point in
`X₀`, each with three different bags, that joins all bags, with `2|S| + 1` equal to the number of
bags. -/
theorem exists_tree_on_bags [Finite V] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 30000 ≤ orderOf (b * c))
    (X₀ : Finset (G ⧸ Subgroup.closure {b, c})) (bag : G ⧸ Subgroup.closure {b, c} → V)
    (B : Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c))) (hodd : Odd (Nat.card V)) :
    ∃ S : Finset G,
      (∀ e ∈ S, (∀ p ∈ tri a b (Subgroup.closure {b, c}) e, p ∉ X₀) ∧
        ∀ p ∈ tri a b (Subgroup.closure {b, c}) e, ∀ q ∈ tri a b (Subgroup.closure {b, c}) e,
          bag p = bag q → p = q) ∧
      JoinsV a b (fun g : G => bag (g : G ⧸ Subgroup.closure {b, c})) S ∧
      2 * S.card + 1 = Nat.card V := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen,
      notMem_of_free I.a2 I.a1 hF⟩
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  exact exists_tree H hF B (by rw [card_dihedral I, hcb]) hcb hm hodd

end BagTree
