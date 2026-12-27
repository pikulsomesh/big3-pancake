import ManyNeighbours.Extremal
import ManyNeighbours.Arith

/-! From the account to the extremal structure (`MANY_NEIGHBOURS.md`, sections 2.2 and 3). -/

namespace ManyNeighbours

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt)
open Classical

/-- the points of a bag -/
noncomputable def bp {P V : Type u} [Fintype P] (X : Finset P) (bag : P → V) (x : V) : Finset P :=
  univ.filter fun p => p ∉ X ∧ bag p = x

/-- **Bags of points**, with the lines that meet three different bags and avoid `X`. The last three
conditions bound the number of bags with 2, 3 and 4 points. -/
structure Bagged {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] (tr : T → Finset P)
    (X : Finset P) (bag : P → V) (m : ℕ) : Prop where
  Γ : Geo tr m
  avoid : ∀ t, ∀ p ∈ tr t, p ∉ X
  inj : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, bag p = bag q → p = q
  deg : ∀ p, p ∉ X → m ≤ (univ.filter fun t => p ∈ tr t).card + 50
  H : SysN (fun t => (tr t).image bag) (fun x => (bp X bag x).card) m
  c2 : ∑ x, ((bp X bag x).card - 1) ≤ 2 * m + 4
  c3 : 1000 * ∑ x, ((bp X bag x).card - 2) ≤ 514 * m
  c4 : ∑ x, ((bp X bag x).card - 3) ≤ 4

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m : ℕ}

section
variable (B : Bagged tr X bag m) (N : Normal fun t => (tr t).image bag)

/-- the part of a point -/
def pa (p : P) : N.P := N.π (bag p)

/-- the points in huge parts -/
noncomputable def hA (X : Finset P) (m : ℕ) : Finset P := univ.filter fun p => p ∉ X ∧ Hg N m (pa N p)
/-- the lines hosted by huge parts -/
noncomputable def hF (m : ℕ) : Finset T := univ.filter fun t => ∃ Y, Hg N m Y ∧ ct N Y t = 2
/-- the host pair -/
noncomputable def hp (t : T) : Finset P := (tr t).filter fun p => ct N (pa N p) t = 2
/-- a point of a line in a part of the kind `Z0`, if there is one -/
def outer (w : V → ℕ) (t : T) (p : P) : Prop := p ∈ tr t ∧ Z0 N w (pa N p)
/-- the good lines -/
noncomputable def hG (w : V → ℕ) (m : ℕ) : Finset T := (hF N m).filter fun t => ∃ p, outer N w t p
/-- the lines hosted by other parts -/
noncomputable def hN (m : ℕ) : Finset T := univ.filter fun t => ∃ Y, ¬ Hg N m Y ∧ ct N Y t = 2

include B

lemma ct_eq (Y : N.P) (t : T) : ct N Y t = ((tr t).filter fun p => pa N p = Y).card := by
  rw [ct, filter_image, card_image_of_injOn]
  · rfl
  · exact fun p hp q hq h => B.inj t p (mem_filter.1 hp).1 q (mem_filter.1 hq).1 h

lemma ct_mem {t : T} {p : P} (hp : p ∈ tr t) : 0 < ct N (pa N p) t := by
  rw [ct_eq B N]; exact card_pos.2 ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩

/-- Two different parts of a triple. -/
lemma ct_two {Y Y' : N.P} (h : Y ≠ Y') (t : T) : ct N Y t + ct N Y' t ≤ 3 := by
  rw [ct_eq B N, ct_eq B N, ← card_union_of_disjoint]
  · exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
      (B.Γ.card3 t).le
  · exact disjoint_filter.2 fun p _ h1 h2 => h (h1.symm.trans h2)

lemma host_unique {Y Y' : N.P} {t : T} (h : ct N Y t = 2) (h' : ct N Y' t = 2) : Y = Y' := by
  by_contra hne
  have := ct_two B N hne t
  omega

lemma hp_eq {Y : N.P} {t : T} (h : ct N Y t = 2) : hp N t = (tr t).filter fun p => pa N p = Y := by
  refine filter_congr fun p _ => ⟨fun h' => host_unique B N h' h, fun h' => by rw [h', h]⟩

lemma host_hF : Host tr (hA N X m) (hF N m) (hp N) := by
  refine ⟨fun t _ => filter_subset _ _, fun t ht p hp => ?_, fun t ht => ?_⟩
  · obtain ⟨-, Y, h1, h2⟩ := mem_filter.1 ht
    rw [hp_eq B N h2] at hp
    obtain ⟨h3, h4⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, B.avoid t p h3, h4 ▸ h1⟩
  · obtain ⟨-, Y, h1, h2⟩ := mem_filter.1 ht
    rw [hp_eq B N h2, ← ct_eq B N, h2]

variable {w : V → ℕ}

/-- The point of a hosted line in a part `Z0` is the only one. -/
lemma outer_unique {t : T} {Y : N.P} (h : ct N Y t = 2) {p q : P} (hp : outer N w t p)
    (hq : outer N w t q) : p = q := by
  have key : ∀ {p}, outer N w t p → pa N p ≠ Y := fun {p} hp h' => by
    have h1 := ct_le_sz' N (pa N p) t
    rw [h', h, ← h', hp.2.1] at h1
    omega
  by_contra hne
  have h1 : ({p, q} : Finset P) ⊆ (tr t).filter fun p => ¬ pa N p = Y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_filter.2 ⟨hp.1, key hp⟩, mem_filter.2 ⟨hq.1, key hq⟩]
  have h2 := card_le_card h1
  rw [card_pair hne] at h2
  have h3 : (tr t).card = ((tr t).filter fun p => pa N p = Y).card +
      ((tr t).filter fun p => ¬ pa N p = Y).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  rw [← ct_eq B N, h, B.Γ.card3] at h3
  omega

/-- All lines at a point of a part `Z0` are hosted by another part. -/
lemma hosted {t : T} {p : P} (h : outer N w t p) : ∃ Y, ct N Y t = 2 := by
  obtain ⟨hp, hZ⟩ := h
  have h1 := ct_mem B N hp
  have h2 := ct_le_sz' N (pa N p) t
  rw [hZ.1] at h2
  have h3 : pa N p ∈ im N t := (ct_pos N).1 h1
  have h4 := sum_ct (τ := fun t => (tr t).image bag) B.H.card3 N t
  rw [← add_sum_erase _ _ h3] at h4
  have h5 : ((im N t).erase (pa N p)).card = 1 := by
    have h6 : ((im N t).erase (pa N p)).card ≤ ∑ Y ∈ (im N t).erase (pa N p), ct N Y t := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun Y hY => (ct_pos N).2 (mem_erase.1 hY).2
    have h7 := card_erase_of_mem h3
    have h8 : (im N t).card ≠ 3 := fun h8 => by
      obtain ⟨C, hC, hCt⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
      refine hZ.2.2 C (mem_filter.2 ⟨hC, ?_⟩) (hCt h3)
      exact h8.symm.le.trans (card_le_card hCt)
    have h9 : ((im N t).erase (pa N p)).card ≠ 0 := fun h9 => by
      rw [card_eq_zero.1 h9, sum_empty] at h4; omega
    omega
  obtain ⟨Y, hY⟩ := card_eq_one.1 h5
  rw [hY, sum_singleton] at h4
  exact ⟨Y, by omega⟩

lemma sum_hosts (Q : N.P → Prop) : ∑ Y ∈ univ.filter Q, cQ N Y =
    (univ.filter fun t => ∃ Y, Q Y ∧ ct N Y t = 2).card := by
  simp only [cQ, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · obtain ⟨Y, h1, h2⟩ := h
    rw [sum_eq_single Y, ite_eq_left h2]
    · intro Y' _ hne
      exact ite_eq_right fun h' => hne (host_unique B N h' h2)
    · intro h'; exact absurd (mem_filter.2 ⟨mem_univ _, h1⟩) h'
  · push Not at h
    exact sum_eq_zero fun Y hY => ite_eq_right (h Y (mem_filter.1 hY).2)

/-- The hosted lines that are not good are seen from parts that are not `Z0`. -/
lemma not_good : (hF N m).card ≤ (hG N w m).card + ∑ Y ∈ univ.filter (fun Y => ¬ Z0 N w Y), cL N Y := by
  have h1 : (hF N m).card = (hG N w m).card +
      ((hF N m).filter fun t => ¬ ∃ p, outer N w t p).card := by
    rw [hG, ← card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  rw [h1]
  refine Nat.add_le_add_left ?_ _
  simp only [cL]
  rw [sum_comm, card_eq_sum_ones]
  refine (sum_le_sum fun t ht => ?_).trans (sum_le_sum_of_subset (subset_univ _))
  obtain ⟨h2, h3⟩ := mem_filter.1 ht
  obtain ⟨-, Y, -, h4⟩ := mem_filter.1 h2
  -- the third point
  obtain ⟨p, hp, hpY⟩ : ∃ p ∈ tr t, pa N p ≠ Y := by
    by_contra hcon
    push Not at hcon
    rw [ct_eq B N, filter_true_of_mem hcon, B.Γ.card3] at h4
    omega
  have h5 := ct_mem B N hp
  have h6 := ct_two B N hpY t
  have h7 : ct N (pa N p) t = 1 := by omega
  have h8 : im N t = {Y, pa N p} := by
    ext Z
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hZ
      by_contra hcon
      push Not at hcon
      have h9 : ({Y, pa N p, Z} : Finset N.P) ⊆ im N t := by
        intro W hW
        simp only [mem_insert, mem_singleton] at hW
        rcases hW with rfl | rfl | rfl
        exacts [(ct_pos N).1 (by omega), (ct_pos N).1 h5, hZ]
      have h10 := sum_le_sum_of_subset (f := fun W => ct N W t) h9
      rw [sum_ct (τ := fun t => (tr t).image bag) B.H.card3 N t, sum_insert (by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hpY.symm, hcon.1.symm⟩),
        sum_pair hcon.2.symm] at h10
      have := (ct_pos N).2 hZ
      omega
    · rintro (rfl | rfl)
      exacts [(ct_pos N).1 (by omega), (ct_pos N).1 h5]
  refine le_trans ?_ (single_le_sum (f := fun Y => if ct N Y t = 1 ∧ (im N t).card = 2 then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ (pa N p), fun h => h3 ⟨p, hp, h⟩⟩))
  exact le_of_eq (ite_eq_left ⟨h7, by rw [h8, card_pair hpY.symm]⟩).symm

/-- The points of the parts. -/
lemma hA_card : (hA N X m).card =
    ∑ Y ∈ univ.filter (Hg N m), ∑ x ∈ univ.filter (fun x => N.π x = Y), (bp X bag x).card := by
  rw [hA, card_eq_sum_card_fiberwise (f := fun p => pa N p) (t := univ.filter (Hg N m))
    fun p hp => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hp)).2.2⟩)]
  refine sum_congr rfl fun Y hY => ?_
  refine (card_eq_sum_card_fiberwise (f := bag) (t := univ.filter fun x => N.π x = Y)
    fun p hp => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hp)).2⟩)).trans ?_
  refine sum_congr rfl fun x hx => ?_
  congr 1; ext p
  constructor
  · intro h
    obtain ⟨h1, h4⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 h1).1).2.1, h4⟩
  · intro h
    obtain ⟨-, h1, h4⟩ := mem_filter.1 h
    have h5 : pa N p = Y := by rw [pa, h4]; exact (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1, h5 ▸ (mem_filter.1 hY).2⟩, h5⟩, h4⟩

include N in
/-- **There is no normal partition**, if `m` is large. -/
theorem no_normal (hm : 1000000000000000000 ≤ m) : False := by
  have hμ : (1000000000000000000 : ℚ) ≤ m := by exact_mod_cast hm
  have hM : (0 : ℚ) < m := by linarith
  set w : V → ℕ := fun x => (bp X bag x).card with hw
  have acc := account B.H N
  have Γ := B.Γ
  have K := host_hF B N
  have hGF : hG N w m ⊆ hF N m := filter_subset _ _
  -- the outer points
  have hne : ∀ t, ∃ p, p ∈ tr t := fun t => card_pos.1 (by rw [Γ.card3]; omega)
  let zz : T → P := fun t => if h : ∃ p, outer N w t p then h.choose else (hne t).choose
  have hzz : ∀ {t}, t ∈ hG N w m → outer N w t (zz t) := fun {t} ht => by
    have h := (mem_filter.1 ht).2
    simp only [zz]; rw [dite_eq_left h]; exact h.choose_spec
  have hZH : ∀ {Y}, Z0 N w Y → ¬ Hg N m Y := fun {Y} h h' => by
    have := h.1; have := h'.1; omega
  have hz : ∀ t ∈ hG N w m, zz t ∈ tr t ∧ zz t ∉ hA N X m := fun t ht =>
    ⟨(hzz ht).1, fun h => hZH (hzz ht).2 (mem_filter.1 h).2.2⟩
  -- the integers
  set HH := univ.filter (Hg N m) with hHH
  set ka := ∑ Y ∈ HH, sz N Y with hka
  set qa := ∑ Y ∈ HH, cQ N Y with hqa
  set ta := ∑ Y ∈ HH, tt N Y with hta
  set la := ∑ Y ∈ univ.filter (fun Y => ¬ Z0 N w Y), cL N Y with hla
  set na := ∑ Y ∈ univ.filter (fun Y => ¬ Hg N m Y), cQ N Y with hna
  have e1 : qa = (hF N m).card := sum_hosts B N _
  have e2 : na = (hN N m).card := by
    rw [hna, hN]; convert sum_hosts B N (fun Y => ¬ Hg N m Y)
  -- the account
  have h1 : (ka : ℚ) - 2 * HH.card - (1 + 100 / m) * (qa / m) - ta / m / 100 + 2 / 5 * (la / m) +
      na / m ≤ ∑ Y, keep N w m Y := by
    have h2 : ∀ Y, (if Hg N m Y then (sz N Y : ℚ) - 2 - (1 + 100 / m) * ((cQ N Y : ℚ) / m) -
        (tt N Y : ℚ) / m / 100 else 0) + (if ¬ Z0 N w Y then 2 / 5 * ((cL N Y : ℚ) / m) else 0) +
        (if ¬ Hg N m Y then (cQ N Y : ℚ) / m else 0) ≤ keep N w m Y := by
      intro Y
      have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
      have hθ : (0 : ℚ) ≤ 100 / m * ((cL N Y : ℚ) / m) := by positivity
      rw [keep]
      by_cases h : Hg N m Y
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_not.2 h)]
        have : (if ¬ Z0 N w Y then 2 / 5 * ((cL N Y : ℚ) / m) else 0) ≤
            2 / 5 * ((cL N Y : ℚ) / m) := by split_ifs <;> linarith
        linarith
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_left h]
        by_cases h' : Z0 N w Y
        · rw [ite_eq_right (not_not.2 h'), ite_eq_left h']; linarith
        · rw [ite_eq_left h', ite_eq_right h']; linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun Y _ => h2 Y)
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
      sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← mul_sum, ← sum_div, ← sum_div, ← sum_div, ← sum_div, ← sum_div]
    simp only [hka, hqa, hta, hla, hna]
    push_cast; ring
  -- there is a huge part, and huge parts are huge
  have hhuge : ∀ Y ∈ HH, m ≤ 120 * sz N Y := by
    intro Y hY
    obtain ⟨h2, h3⟩ := (mem_filter.1 hY).2
    have h4 := q_cod B.H N Y
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    rw [hk] at h3 h4 ⊢
    rw [show 3 + k - 2 = k + 1 by omega] at h3
    rw [show 3 + k - 1 = k + 2 by omega] at h4
    by_contra hcon
    push Not at hcon
    have h5 : 120 * (3 + k) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hcon.le
    have e3 : (3 + k) * ((k + 2) * 16) = 16 * (k * k) + 80 * k + 96 := by ring
    have e4 : 120 * (3 + k) * (k + 1) = 120 * (k * k) + 480 * k + 360 := by ring
    omega
  have hHne : HH.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h2 : 0 ≤ ∑ Y, keep N w m Y := by
      refine sum_nonneg fun Y _ => ?_
      have : ¬ Hg N m Y := fun h' => by
        have : Y ∈ HH := mem_filter.2 ⟨mem_univ _, h'⟩
        rw [h] at this; simp at this
      rw [keep, ite_eq_right this]
      split_ifs <;> positivity
    linarith
  have hK1 : m ≤ 120 * ka := by
    obtain ⟨Y, hY⟩ := hHne
    refine (hhuge Y hY).trans (Nat.mul_le_mul_left _ ?_)
    exact single_le_sum (f := fun Y => sz N Y) (fun _ _ => Nat.zero_le _) hY
  have hH1 : HH.card * m ≤ 120 * ka := by
    rw [hka, mul_sum, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hhuge
  -- degrees
  have hac := hA_card B N
  set A := hA N X m with hAdef
  have hdeg : 2 * qa + ta ≤ m * A.card := by
    rw [hac, hqa, hta, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun Y _ => ?_
    have h2 := split_deg B.H.card3 N Y
    have h3 : ∑ t, ct N Y t ≤ m * ∑ x ∈ univ.filter (fun x => N.π x = Y), (bp X bag x).card := by
      rw [← sum_deg N Y, mul_sum]
      exact sum_le_sum fun x _ => B.H.deg_le x
    simp only [tt]; omega
  -- the bags
  set 𝓢 := univ.filter (fun x : V => Hg N m (N.π x)) with h𝓢
  have hfib : ∀ f : V → ℕ, ∑ Y ∈ HH, ∑ x ∈ univ.filter (fun x => N.π x = Y), f x = ∑ x ∈ 𝓢, f x := by
    intro f
    rw [← sum_fiberwise_of_maps_to (s := 𝓢) (t := HH) (g := N.π)
      fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩]
    refine sum_congr rfl fun Y hY => sum_congr ?_ fun _ _ => rfl
    ext x; simp only [h𝓢, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (mem_filter.1 hY).2, h⟩, fun h => h.2⟩
  have eA : A.card = ∑ x ∈ 𝓢, w x := by rw [hac, hfib]
  have eK : ka = ∑ x ∈ 𝓢, 1 := by
    rw [← hfib, hka]; exact sum_congr rfl fun Y _ => by rw [sz, card_eq_sum_ones]
  have hw1 : ∀ x, 1 ≤ w x ∧ w x ≤ 4 := B.H.w14
  have b2 : A.card ≤ ka + (2 * m + 4) := by
    refine le_trans ?_ (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ 𝓢)).trans B.c2) _)
    rw [eA, eK, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := hw1 x; change w x ≤ 1 + (w x - 1); omega
  have b3 : 1000 * A.card ≤ 2000 * ka + 514 * m := by
    have h2 := (Nat.mul_le_mul_left 1000 (sum_le_sum_of_subset (f := fun x => (bp X bag x).card - 2)
      (subset_univ 𝓢))).trans B.c3
    have h3 : A.card ≤ 2 * ka + ∑ x ∈ 𝓢, ((bp X bag x).card - 2) := by
      rw [eA, eK, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun x _ => by have := hw1 x; change w x ≤ 2 * 1 + (w x - 2); omega
    omega
  have b4 : A.card ≤ 3 * ka + 4 := by
    refine le_trans ?_ (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ 𝓢)).trans B.c4) _)
    rw [eA, eK, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := hw1 x; change w x ≤ 3 * 1 + (w x - 3); omega
  -- (6)
  let Zs : Finset P := univ.filter fun p => Z0 N w (pa N p)
  let n : P → ℕ := fun z => ((hN N m).filter fun t => z ∈ tr t).card
  have hZs : ∀ t ∈ hG N w m, zz t ∈ Zs := fun t ht => mem_filter.2 ⟨mem_univ _, (hzz ht).2⟩
  have hn : ∑ z ∈ Zs, n z ≤ na := by
    simp only [n, card_filter]
    rw [sum_comm, e2, card_eq_sum_ones]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨-, Y, -, h2⟩ := mem_filter.1 ht
    rw [← card_filter, card_le_one]
    intro p hp q hq
    obtain ⟨p1, p2⟩ := mem_filter.1 hp
    obtain ⟨q1, q2⟩ := mem_filter.1 hq
    exact outer_unique B N h2 ⟨p2, (mem_filter.1 p1).2⟩ ⟨q2, (mem_filter.1 q1).2⟩
  have hd : ∀ t ∈ hG N w m, m ≤ gz (hG N w m) zz (zz t) + n (zz t) + 50 := by
    intro t ht
    have h2 := hzz ht
    have h3 := B.deg (zz t) (B.avoid t _ h2.1)
    have h4 : (univ.filter fun t' => zz t ∈ tr t') ⊆
        ((hG N w m).filter fun t' => zz t' = zz t) ∪ (hN N m).filter fun t' => zz t ∈ tr t' := by
      intro t' ht'
      have ht' := (mem_filter.1 ht').2
      have ho : outer N w t' (zz t) := ⟨ht', h2.2⟩
      obtain ⟨Y, hY⟩ := hosted B N ho
      by_cases h : Hg N m Y
      · have h5 : t' ∈ hG N w m := mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Y, h, hY⟩, _, ho⟩
        exact mem_union_left _ (mem_filter.2 ⟨h5, outer_unique B N hY (hzz h5) ho⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Y, h, hY⟩, ht'⟩)
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    simp only [gz, n]; omega
  have h6 := six Γ K hGF hz hZs hn hd
  have h7 : (hF N m).card ≤ (hG N w m).card + la := not_good B N
  have hgq := card_le_card hGF
  -- units
  set g := (hG N w m).card with hg
  rw [← e1] at h6 h7 hgq
  have m0 : (m : ℚ) ≠ 0 := hM.ne'
  have c1 : (120 * ka : ℚ) ≥ m := by exact_mod_cast hK1
  have c2 : (HH.card * m : ℚ) ≤ 120 * ka := by exact_mod_cast hH1
  have c3 : (2 * qa + ta : ℚ) ≤ m * A.card := by exact_mod_cast hdeg
  have c4 : (A.card : ℚ) ≤ ka + (2 * m + 4) := by exact_mod_cast b2
  have c5 : (1000 * A.card : ℚ) ≤ 2000 * ka + 514 * m := by exact_mod_cast b3
  have c6 : (A.card : ℚ) ≤ 3 * ka + 4 := by exact_mod_cast b4
  have c7 : (qa : ℚ) ≤ g + la := by exact_mod_cast h7
  have c8 : (g : ℚ) ≤ qa := by exact_mod_cast hgq
  obtain ⟨f1, f2, f3⟩ := units hμ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) c1 c2 c3 c4 c5 c6 c7 c8 (by linarith) h6
  -- the extremal structure
  refine no_extremal Γ (host_sub K hGF) hz (by omega) f1 f2 ?_
  · -- lines at outer points with many lines hosted by other parts
    have h8 : ((hG N w m).filter fun t => 1000 * gz (hG N w m) zz (zz t) < 999 * m).card ≤
        2000 * na := by
      refine le_trans ?_ (Nat.mul_le_mul_left 2000 hn)
      rw [mul_sum, card_eq_sum_card_fiberwise (f := zz) (t := Zs)
        fun t ht => mem_coe.2 (hZs t (mem_filter.1 (mem_coe.1 ht)).1)]
      refine sum_le_sum fun z _ => ?_
      rcases (((hG N w m).filter fun t => 1000 * gz (hG N w m) zz (zz t) < 999 * m).filter
        fun t => zz t = z).eq_empty_or_nonempty with h9 | ⟨t, h9⟩
      · rw [h9, card_empty]; exact Nat.zero_le _
      · obtain ⟨h9o, rfl⟩ := mem_filter.1 h9
        have h9' := (mem_filter.1 h9o).1
        have h10 : 1000 * gz (hG N w m) zz (zz t) < 999 * m := (mem_filter.1 h9o).2
        have h11 := hd t h9'
        have h12 := gz_le Γ hz (zz t)
        refine le_trans (card_le_card (t := (hG N w m).filter fun t' => zz t' = zz t)
          fun t' ht' => ?_) ?_
        · obtain ⟨h13, h14⟩ := mem_filter.1 ht'
          exact mem_filter.2 ⟨(mem_filter.1 h13).1, h14⟩
        · change gz (hG N w m) zz (zz t) ≤ _
          omega
    have h9 : (((hG N w m).filter fun t => 1000 * gz (hG N w m) zz (zz t) < 999 * m).card : ℚ) ≤
        2000 * na := by exact_mod_cast h8
    linarith

end

/-- **The tree on bags**, without (B1). -/
theorem Bagged.exists_forest (B : Bagged tr X bag m) (hm : 1000000000000000000 ≤ m)
    (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest (fun t => (tr t).image bag) S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity _ B.H.card3 hodd).resolve_right
    fun ⟨N⟩ => no_normal B N hm

end ManyNeighbours
