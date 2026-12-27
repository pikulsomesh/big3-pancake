import FaceOverlap.Many
import FaceSmall.Group

/-! The abstract system of `System.lean` for a group. The points outside a set `Z` stay as they are, and
the points of `Z` are merged to one or more new points. A map `ρ` on the flags says to which new point
a flag belongs. -/

namespace FaceOverlap

universe u

open Finset HardCase
open HardCase.Pts (Kept card_kept)
open FaceAny (np μ K μ_card np_pos Arc)
open FaceSmall (unit unit_mul)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {Z : Finset (G ⧸ D)}
  {V : Type u} {ρ : G → V}

/-- `ρ` merges the points of `Z` in some way and keeps the others. -/
structure Merge (Z : Finset (G ⧸ D)) (ρ : G → V) : Prop where
  out : ∀ g g' : G, (g : G ⧸ D) ∉ Z → (ρ g = ρ g' ↔ (g : G ⧸ D) = g')
  surj : Function.Surjective ρ

/-- the unblocked triples on the new points -/
noncomputable def trip (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (ρ : G → V)
    (t : {g : G // Kept a b D Z g}) : Finset V := {ρ t.1, ρ (t.1 * a), ρ (t.1 * b * a)}

/-- the new points that come from `Z` -/
noncomputable def new [Fintype V] (Z : Finset (G ⧸ D)) (ρ : G → V) : Finset V :=
  univ.filter fun x => ∃ g : G, (g : G ⧸ D) ∈ Z ∧ ρ g = x

/-- the number of neighbours in `Z` -/
noncomputable def zeta (a : G) (Z : Finset (G ⧸ D)) (p : G ⧸ D) : ℕ := (Z.filter fun z => Arc a D p z).card

/-- the number of flags of triples that meet both `A` and `B` -/
noncomputable def meets [Fintype G] (a b : G) (D : Subgroup G) (A B : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ A) ∧ ∃ p ∈ tri a b D g, p ∈ B).card

namespace Merge
variable (M : Merge Z ρ)
include M

/-- the old point of a new point -/
noncomputable def pnt (x : V) : G ⧸ D := ((Function.surjInv M.surj x : G) : G ⧸ D)

lemma mem_new [Fintype V] {g : G} : ρ g ∈ new Z ρ ↔ (g : G ⧸ D) ∈ Z := by
  simp only [new, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨g', h1, h2⟩ => ?_, fun h => ⟨g, h, rfl⟩⟩
  by_contra h
  exact h (((M.out g g' h).1 h2.symm) ▸ h1)

lemma pnt_eq {g : G} (h : (g : G ⧸ D) ∉ Z) : M.pnt (ρ g) = g := by
  have := (M.out g (Function.surjInv M.surj (ρ g)) h).1 (Function.surjInv_eq M.surj _).symm
  exact this.symm

lemma pnt_notMem [Fintype V] {x : V} (h : x ∉ new Z ρ) : M.pnt x ∉ Z := by
  obtain ⟨g, rfl⟩ := M.surj x
  rw [M.mem_new] at h
  rwa [M.pnt_eq h]

lemma eq_iff [Fintype V] {x : V} (h : x ∉ new Z ρ) {g : G} : ρ g = x ↔ (g : G ⧸ D) = M.pnt x := by
  obtain ⟨g', rfl⟩ := M.surj x
  rw [M.mem_new] at h
  rw [M.pnt_eq h, eq_comm, M.out _ _ h, eq_comm]

lemma pnt_inj [Fintype V] {x y : V} (h : x ∉ new Z ρ) (h' : y ∉ new Z ρ) (e : M.pnt x = M.pnt y) : x = y := by
  obtain ⟨g, rfl⟩ := M.surj x
  rw [M.eq_iff h', ← e, M.pnt_eq (fun h1 => h (M.mem_new.2 h1))]

lemma mem_trip [Fintype V] {x : V} (h : x ∉ new Z ρ) {t : {g : G // Kept a b D Z g}} :
    x ∈ trip a b D Z ρ t ↔ M.pnt x ∈ tri a b D t.1 := by
  simp only [trip, tri, mem_insert, mem_singleton, eq_comm (a := x), M.eq_iff h, eq_comm (a := M.pnt x)]

/-- the old points of a set -/
noncomputable def back (A : Finset V) : Finset (G ⧸ D) := A.image M.pnt

lemma back_card [Fintype V] {A : Finset V} (h : Disjoint A (new Z ρ)) : (M.back A).card = A.card :=
  card_image_of_injOn fun _ hx _ hy e => M.pnt_inj (disjoint_left.1 h hx) (disjoint_left.1 h hy) e

lemma back_disj [Fintype V] {A : Finset V} (h : Disjoint A (new Z ρ)) : Disjoint (M.back A) Z :=
  disjoint_left.2 fun p hp => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact M.pnt_notMem (disjoint_left.1 h hx)

lemma mem_back [Fintype V] {A : Finset V} (h : Disjoint A (new Z ρ)) {g : G} :
    (g : G ⧸ D) ∈ M.back A ↔ ρ g ∈ A := by
  constructor
  · intro hg
    obtain ⟨x, hx, e⟩ := mem_image.1 hg
    rwa [(M.eq_iff (disjoint_left.1 h hx)).2 e.symm]
  · intro hg
    have := disjoint_left.1 h hg
    exact mem_image.2 ⟨_, hg, M.pnt_eq fun h' => this (M.mem_new.2 h')⟩

lemma back_compl [Fintype V] [Fintype G] {A : Finset V} (h : Disjoint A (new Z ρ)) :
    M.back (A ∪ new Z ρ)ᶜ = (M.back A ∪ Z)ᶜ := by
  ext p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  rw [M.mem_back (disjoint_left.2 fun x hx => fun h' => mem_compl.1 hx (mem_union_right _ h')),
    mem_compl, mem_compl, mem_union, mem_union, M.mem_back h, M.mem_new]

end Merge

lemma ex_tri {Q : G ⧸ D → Prop} {g : G} : (∃ p ∈ tri a b D g, Q p) ↔
    Q (g : G) ∨ Q (g * a : G) ∨ Q (g * b * a : G) := by simp [tri]

lemma ex_trip {Q : V → Prop} {t : {g : G // Kept a b D Z g}} : (∃ x ∈ trip a b D Z ρ t, Q x) ↔
    Q (ρ t.1) ∨ Q (ρ (t.1 * a)) ∨ Q (ρ (t.1 * b * a)) := by simp [trip]

lemma kept_def {g : G} : Kept a b D Z g ↔ ((tri a b D g).filter fun p => p ∈ Z).card ≤ 1 := by
  unfold Kept; congr!

section
variable (H : Pts a b c D)
include H

lemma kept_iff {g : G} : Kept a b D Z g ↔ ¬ ((g : G ⧸ D) ∈ Z ∧ ((g * a : G) : G ⧸ D) ∈ Z) ∧
    ¬ ((g : G ⧸ D) ∈ Z ∧ ((g * b * a : G) : G ⧸ D) ∈ Z) ∧
    ¬ (((g * a : G) : G ⧸ D) ∈ Z ∧ ((g * b * a : G) : G ⧸ D) ∈ Z) := by
  have n1 := H.ne1 g
  have n2 := H.ne2 g
  have n3 := H.ne3 g
  unfold Kept tri
  simp only [filter_insert, filter_singleton]
  by_cases h1 : (g : G ⧸ D) ∈ Z <;> by_cases h2 : ((g * a : G) : G ⧸ D) ∈ Z <;>
    by_cases h3 : ((g * b * a : G) : G ⧸ D) ∈ Z <;>
    simp [h1, h2, h3, n1, n2, n3]

omit H in
/-- the values of `ρ` at the three points of an unblocked triple are different -/
lemma Merge.ne (M : Merge Z ρ) {g g' : G} (h : (g : G ⧸ D) ≠ g') (h' : ¬ ((g : G ⧸ D) ∈ Z ∧ (g' : G ⧸ D) ∈ Z)) :
    ρ g ≠ ρ g' := by
  by_cases h1 : (g : G ⧸ D) ∈ Z
  · intro e
    exact h ((M.out g' g fun h2 => h' ⟨h1, h2⟩).1 e.symm).symm
  · exact fun e => h ((M.out g g' h1).1 e)

lemma Merge.ne3 (M : Merge Z ρ) (t : {g : G // Kept a b D Z g}) :
    ρ t.1 ≠ ρ (t.1 * a) ∧ ρ t.1 ≠ ρ (t.1 * b * a) ∧ ρ (t.1 * a) ≠ ρ (t.1 * b * a) := by
  obtain ⟨h1, h2, h3⟩ := (kept_iff H).1 t.2
  exact ⟨M.ne (H.ne1 t.1) h1, M.ne (H.ne2 t.1) h2, M.ne (H.ne3 t.1) h3⟩

lemma Merge.trip_card (M : Merge Z ρ) (t : {g : G // Kept a b D Z g}) : (trip a b D Z ρ t).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := M.ne3 H t
  exact card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩

lemma Merge.trip_new [Fintype V] (M : Merge Z ρ) (t : {g : G // Kept a b D Z g}) :
    np (trip a b D Z ρ) (new Z ρ) t ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := (kept_iff H).1 t.2
  rw [np, card_le_one]
  simp only [mem_filter, trip, mem_insert, mem_singleton]
  rintro x ⟨rfl | rfl | rfl, hx⟩ y ⟨rfl | rfl | rfl, hy⟩ <;> rw [M.mem_new] at hx hy <;>
    first | rfl | exact (h1 ⟨hx, hy⟩).elim | exact (h1 ⟨hy, hx⟩).elim | exact (h2 ⟨hx, hy⟩).elim |
      exact (h2 ⟨hy, hx⟩).elim | exact (h3 ⟨hx, hy⟩).elim | exact (h3 ⟨hy, hx⟩).elim

omit H in
lemma kept_of_two {p : G ⧸ D} (H : Pts a b c D) {g : G} (h1 : p ∈ tri a b D g)
    (h2 : p ∉ Z) {q : G ⧸ D} (h3 : q ∈ tri a b D g) (h4 : q ∉ Z) (h : p ≠ q) : Kept a b D Z g := by
  rw [kept_def]
  have h5 := card_filter_add_card_filter_not (s := tri a b D g) (fun p => p ∈ Z)
  have h6 : 1 < ((tri a b D g).filter fun p => ¬ p ∈ Z).card :=
    one_lt_card.2 ⟨p, mem_filter.2 ⟨h1, h2⟩, q, mem_filter.2 ⟨h3, h4⟩, h⟩
  rw [H.tri_card] at h5
  omega

variable [Fintype G]

/-- flags on a pair of points -/
lemma cod_arc (p q : G ⧸ D) (h : p ≠ q) :
    (univ.filter fun g => p ∈ tri a b D g ∧ q ∈ tri a b D g).card = if Arc a D p q then unit a D else 0 := by
  split_ifs with hA
  · obtain ⟨g, rfl, rfl⟩ := hA
    have := FaceSmall.cod_eq H g
    unfold Pts.cod at this
    convert this
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro g - ⟨h1, h2⟩
    refine hA ?_
    simp only [tri, mem_insert, mem_singleton] at h1 h2
    have e : ((g * a * (a * b * a) : G) : G ⧸ D) = (g * b * a : G) := by
      congr 1; rw [← mul_assoc, ← mul_assoc, H.aa]
    have e2 : ((g * a * b * a : G) : G ⧸ D) = (g * b * a : G) := H.paba g
    have e3 := H.pb g
    have e4 := H.pb (g * a)
    have s := fun {p q : G ⧸ D} => FaceAny.arc_symm H (p := p) (q := q)
    have a1 : Arc a D (g : G ⧸ D) (g * a : G) := ⟨g, rfl, rfl⟩
    have a2 : Arc a D (g : G ⧸ D) (g * b * a : G) := ⟨g * b, e3, rfl⟩
    have a3 : Arc a D ((g * a : G) : G ⧸ D) (g * b * a : G) := ⟨g * a * b, e4, e2⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      first | exact absurd rfl h | assumption | exact s a1 | exact s a2 | exact s a3

/-- At a point outside `Z`: the triples with one point in `Z`, and twice the blocked ones. -/
lemma zeta_eq {p : G ⧸ D} (hp : p ∉ Z) :
    (univ.filter fun g => p ∈ tri a b D g ∧ Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card +
      2 * (univ.filter fun g => p ∈ tri a b D g ∧ ¬ Kept a b D Z g).card = unit a D * zeta a Z p := by
  have h1 : ∑ z ∈ Z, (univ.filter fun g => p ∈ tri a b D g ∧ z ∈ tri a b D g).card =
      unit a D * zeta a Z p := by
    rw [sum_congr rfl fun z hz => cod_arc H p z fun h => hp (h ▸ hz), ← sum_filter, sum_const,
      smul_eq_mul, mul_comm]
    rfl
  rw [← h1]
  simp only [card_filter]
  rw [mul_sum, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases hpg : p ∈ tri a b D g
  swap
  · simp [hpg]
  have h2 : ∑ z ∈ Z, (if p ∈ tri a b D g ∧ z ∈ tri a b D g then 1 else 0) =
      ((tri a b D g).filter fun p => p ∈ Z).card := by
    rw [← card_filter]; congr 1; ext z; simp only [mem_filter, hpg, true_and]; exact and_comm
  have h3 : ((tri a b D g).filter fun p => p ∈ Z).card < 3 := by
    rw [← H.tri_card g]; exact card_lt_card (filter_ssubset.2 ⟨p, hpg, hp⟩)
  have h4 : (∃ q ∈ tri a b D g, q ∈ Z) ↔ 0 < ((tri a b D g).filter fun p => p ∈ Z).card := by
    rw [card_pos, filter_nonempty_iff]
  rw [h2]
  simp only [h4, kept_def]
  generalize ((tri a b D g).filter fun p => p ∈ Z).card = i at *
  interval_cases i <;> simp [hpg]

end

section
variable [Fintype G] [Fintype V] (H : Pts a b c D) (M : Merge Z ρ)
include H M

omit H in
lemma dg_eq {x : V} (hx : x ∉ new Z ρ) (w : ℚ) : dg (trip a b D Z ρ) w x =
    w * (univ.filter fun g => M.pnt x ∈ tri a b D g ∧ Kept a b D Z g).card := by
  rw [dg, μ_card]
  congr 2
  rw [← card_kept (Z := Z) fun g hg => hg.2]
  refine congrArg card (filter_congr fun t _ => ?_)
  rw [M.mem_trip hx]; exact ⟨fun h => ⟨h, t.2⟩, fun h => h.1⟩

omit H in
lemma np_new_pos {t : {g : G // Kept a b D Z g}} :
    0 < np (trip a b D Z ρ) (new Z ρ) t ↔ ∃ q ∈ tri a b D t.1, q ∈ Z := by
  rw [np_pos, ex_trip, ex_tri, M.mem_new, M.mem_new, M.mem_new]

omit H in
lemma zt_eq {x : V} (hx : x ∉ new Z ρ) (w : ℚ) : zt (trip a b D Z ρ) w (new Z ρ) x =
    w * (univ.filter fun g => M.pnt x ∈ tri a b D g ∧ Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card := by
  rw [zt, μ_card]
  congr 2
  rw [← card_kept (Z := Z) fun g hg => hg.2.1]
  refine congrArg card (filter_congr fun t _ => ?_)
  rw [M.mem_trip hx, np_new_pos M]; exact ⟨fun h => ⟨h.1, t.2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

lemma cod_le {x y : V} (hx : x ∉ new Z ρ) (hy : y ∉ new Z ρ) (h : x ≠ y) :
    (univ.filter fun t => x ∈ trip a b D Z ρ t ∧ y ∈ trip a b D Z ρ t).card ≤ unit a D := by
  have h1 : M.pnt x ≠ M.pnt y := fun e => h (M.pnt_inj hx hy e)
  have h2 := cod_arc H _ _ h1
  refine le_trans (le_of_eq ?_) (h2.le.trans (by split_ifs <;> omega))
  rw [← card_kept (Z := Z) fun g hg => kept_of_two H hg.1 (M.pnt_notMem hx) hg.2 (M.pnt_notMem hy) h1]
  refine congrArg card (filter_congr fun t _ => ?_)
  rw [M.mem_trip hx, M.mem_trip hy]

/-- crossing triples that do not use `Z` for the crossing -/
lemma K_eq {A B : Finset V} (hA : Disjoint A (new Z ρ)) (hB : Disjoint B (new Z ρ)) (hAB : Disjoint A B) (w : ℚ) :
    K (trip a b D Z ρ) w A B = w * meets a b D (M.back A) (M.back B) := by
  rw [K, μ_card, meets]
  congr 2
  have hd : ∀ p ∈ M.back A, p ∉ M.back B := fun p h1 h2 => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact disjoint_left.1 hAB ((M.mem_back hA).1 h1) ((M.mem_back hB).1 h2)
  rw [← card_kept (Z := Z) fun g hg => by
    obtain ⟨⟨p, h1, h2⟩, q, h3, h4⟩ := hg
    exact kept_of_two H h1 (disjoint_left.1 (M.back_disj hA) h2) h3
      (disjoint_left.1 (M.back_disj hB) h4) fun e => hd p h2 (e ▸ h4)]
  refine congrArg card (filter_congr fun t _ => ?_)
  rw [np_pos, np_pos, ex_trip, ex_trip, ex_tri, ex_tri]
  simp only [M.mem_back hA, M.mem_back hB]

omit H in
lemma card_new : Fintype.card V + Z.card = Nat.card (G ⧸ D) + (new Z ρ).card := by
  have h1 := M.back_card (A := (new Z ρ)ᶜ) disjoint_compl_left
  have h2 := M.back_compl (A := ∅) (disjoint_empty_left _)
  rw [empty_union, show M.back ∅ = ∅ from image_empty _, empty_union] at h2
  rw [h2, card_compl, card_compl] at h1
  have := card_le_univ Z
  have := card_le_univ (new Z ρ)
  rw [Nat.card_eq_fintype_card]
  omega

/-- **The system of a group.** `n = d/2`, a unit is the number of flags on a pair of neighbours. -/
lemma toSys {m : ℚ} (hd : 40 ≤ (nbrs a D).ncard) (hm0 : 0 ≤ m) (hm : m ≤ (nbrs a D).ncard / 2 - 4)
    (h1 : ∀ p ∉ Z, (zeta a Z p : ℚ) ≤ m)
    (cut : ∀ W : Finset V, Disjoint W (new Z ρ) → 2 * ((nbrs a D).ncard / 2 : ℚ) ≤ 3 * W.card →
      2 * ((nbrs a D).ncard / 2 : ℚ) ≤ 3 * (W ∪ new Z ρ)ᶜ.card →
      11 / 5 * ((nbrs a D).ncard / 2 : ℚ) ≤ K (trip a b D Z ρ) (1 / unit a D) W Wᶜ)
    (h3 : ∃ g, Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z) :
    Sys (trip a b D Z ρ) (1 / unit a D) ((nbrs a D).ncard / 2) m (new Z ρ) := by
  have hum := unit_mul (a := a) (D := D)
  have hD : 0 < Nat.card D := Nat.card_pos
  have hu : 0 < unit a D := by
    rcases Nat.eq_zero_or_pos (unit a D) with h | h
    · rw [h, mul_zero] at hum; omega
    · exact h
  have huq : (0 : ℚ) < unit a D := by exact_mod_cast hu
  have hdq : (40 : ℚ) ≤ (nbrs a D).ncard := by exact_mod_cast hd
  have humq : (2 * (3 * Nat.card D) : ℚ) = (nbrs a D).ncard * unit a D := by exact_mod_cast hum
  have hdeg : ∀ p : G ⧸ D, (univ.filter fun g => p ∈ tri a b D g ∧ Kept a b D Z g).card +
      (univ.filter fun g => p ∈ tri a b D g ∧ ¬ Kept a b D Z g).card = 3 * Nat.card D := fun p => by
    rw [← H.deg_eq p, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not]
    congr!
  exact
    { card3 := M.trip_card H
      wpos := by positivity
      hn := by linarith
      m0 := hm0
      hm := hm
      one := M.trip_new H
      cod := fun x hx y hy hxy => by
        have : ((univ.filter fun t => x ∈ trip a b D Z ρ t ∧ y ∈ trip a b D Z ρ t).card : ℚ) ≤ unit a D := by
          exact_mod_cast cod_le H M hx hy hxy
        rw [one_div, inv_mul_le_iff₀ huq, mul_one]
        exact this
      deg_le := fun x hx => by
        rw [dg_eq M hx, one_div, inv_mul_le_iff₀ huq]
        have : ((univ.filter fun g => M.pnt x ∈ tri a b D g ∧ Kept a b D Z g).card : ℚ) ≤ 3 * Nat.card D := by
          exact_mod_cast (by have := hdeg (M.pnt x); omega)
        linarith
      deg_ge := fun x hx => by
        have e1 := hdeg (M.pnt x)
        have e2 := zeta_eq H (M.pnt_notMem hx)
        have e3 := h1 _ (M.pnt_notMem hx)
        rw [dg_eq M hx, zt_eq M hx]
        generalize (univ.filter fun g => M.pnt x ∈ tri a b D g ∧ Kept a b D Z g).card = A at *
        generalize (univ.filter fun g => M.pnt x ∈ tri a b D g ∧ ¬ Kept a b D Z g).card = B at *
        generalize (univ.filter fun g => M.pnt x ∈ tri a b D g ∧ Kept a b D Z g ∧
          ∃ q ∈ tri a b D g, q ∈ Z).card = C at *
        have e1 : (A + B : ℚ) = 3 * Nat.card D := by exact_mod_cast e1
        have e2 : (C + 2 * B : ℚ) = unit a D * zeta a Z (M.pnt x) := by exact_mod_cast e2
        have e4 := mul_le_mul_of_nonneg_left e3 huq.le
        rw [← mul_le_mul_iff_of_pos_left huq]
        have : (unit a D : ℚ) * (1 / unit a D) = 1 := by field_simp
        calc (unit a D : ℚ) * (2 * ((nbrs a D).ncard / 2) + 1 / unit a D * C) =
              (nbrs a D).ncard * unit a D + (unit a D * (1 / unit a D)) * C := by ring
          _ ≤ 2 * ((unit a D * (1 / unit a D)) * A) + unit a D * m := by rw [this]; linarith
          _ = _ := by ring
      cut := cut
      ex := by
        obtain ⟨g, hg, h⟩ := h3
        exact ⟨⟨g, hg⟩, (np_new_pos M).2 h⟩ }

/-- (H2) for the group gives the cut condition. -/
lemma strong_cut (h2 : ∀ W : Finset (G ⧸ D), Disjoint W Z → (nbrs a D).ncard ≤ 3 * W.card →
      (nbrs a D).ncard ≤ 3 * (W ∪ Z)ᶜ.card →
      11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D W (W ∪ Z)ᶜ)
    (W : Finset V) (hW : Disjoint W (new Z ρ)) (k1 : 2 * ((nbrs a D).ncard / 2 : ℚ) ≤ 3 * W.card)
    (k2 : 2 * ((nbrs a D).ncard / 2 : ℚ) ≤ 3 * (W ∪ new Z ρ)ᶜ.card) :
    11 / 5 * ((nbrs a D).ncard / 2 : ℚ) ≤ K (trip a b D Z ρ) (1 / unit a D) W (W ∪ new Z ρ)ᶜ := by
  have hum := unit_mul (a := a) (D := D)
  have hD : 0 < Nat.card D := Nat.card_pos
  have hu : 0 < unit a D := by
    rcases Nat.eq_zero_or_pos (unit a D) with h | h
    · rw [h, mul_zero] at hum; omega
    · exact h
  have huq : (0 : ℚ) < unit a D := by exact_mod_cast hu
  have hdis : Disjoint (W ∪ new Z ρ)ᶜ (new Z ρ) :=
    disjoint_left.2 fun x hx h' => mem_compl.1 hx (mem_union_right _ h')
  have e1 := M.back_card hW
  have e2 := M.back_card hdis
  have k1' : (nbrs a D).ncard ≤ 3 * W.card := by
    have : ((nbrs a D).ncard : ℚ) ≤ 3 * W.card := by linarith
    exact_mod_cast this
  have k2' : (nbrs a D).ncard ≤ 3 * (W ∪ new Z ρ)ᶜ.card := by
    have : ((nbrs a D).ncard : ℚ) ≤ 3 * (W ∪ new Z ρ)ᶜ.card := by linarith
    exact_mod_cast this
  rw [M.back_compl hW] at e2
  have h := h2 (M.back W) (M.back_disj hW) (e1 ▸ k1') (e2 ▸ k2')
  rw [K_eq H M hW hdis (disjoint_left.2 fun x hx h' => mem_compl.1 h' (mem_union_left _ hx)), M.back_compl hW]
  have h : (11 * (nbrs a D).ncard * unit a D : ℚ) ≤ 10 * meets a b D (M.back W) (M.back W ∪ Z)ᶜ := by
    exact_mod_cast h
  rw [one_div, le_inv_mul_iff₀ huq]
  linarith

end

end FaceOverlap
