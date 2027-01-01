import ReflMap.Parts
import ReflFine.Sys

/-! Points and lines with three points, in which the lines at a point form one closed chain: two points on a common
line are on exactly two common lines. A set of points that is removed leaves at most half as many regions. -/

namespace ReflCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open ReflFine (fb)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]

/-- the lines that meet `A` and its complement -/
noncomputable def crs (tr : T → Finset P) (A : Finset P) : Finset T :=
  univ.filter fun t => (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A

/-- the lines with one point in `A` -/
noncomputable def one (tr : T → Finset P) (A : Finset P) : Finset T := univ.filter fun t => (tr t ∩ A).card = 1

/-- The conditions on points and lines. -/
structure Map (tr : T → Finset P) (m : ℕ) : Prop where
  card3 : ∀ t, (tr t).card = 3
  deg : ∀ p, (At tr p).card = m
  m0 : 0 < m
  two : ∀ p q t, p ≠ q → p ∈ tr t → q ∈ tr t → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card = 2
  lk : ∀ p, ∀ S ⊆ At tr p, S.Nonempty →
    (∀ t ∈ S, ∀ t' ∈ At tr p, ∀ q, q ≠ p → q ∈ tr t → q ∈ tr t' → t' ∈ S) → S = At tr p
  cut : ∀ A : Finset P, 2 ≤ A.card → 2 ≤ Aᶜ.card → 2 * m ≤ (crs tr A).card + 2

/-- `A` is a region of the complement of `Y`. -/
def Reg (tr : T → Finset P) (Y A : Finset P) : Prop := ∀ t, (∃ p ∈ tr t, p ∈ A) → tr t ⊆ A ∪ Y

variable {tr : T → Finset P} {m : ℕ}

lemma mem_crs {A : Finset P} {t : T} : t ∈ crs tr A ↔ (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A := by simp [crs]
lemma mem_one {A : Finset P} {t : T} : t ∈ one tr A ↔ (tr t ∩ A).card = 1 := by simp [one]

section
variable (H : Map tr m)
include H

/-- a third point -/
lemma Map.third (t : T) {p q : P} (hp : p ∈ tr t) (hq : q ∈ tr t) (h : p ≠ q) :
    ∃ w, w ≠ p ∧ w ≠ q ∧ tr t = {p, q, w} := by
  have h1 : ((tr t).erase p).erase q = ((tr t).erase p).erase q := rfl
  have h2 : (((tr t).erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, hq⟩), card_erase_of_mem hp, H.card3]
  obtain ⟨w, hw⟩ := card_eq_one.1 h2
  have h3 : w ∈ ((tr t).erase p).erase q := by rw [hw]; simp
  simp only [mem_erase] at h3
  refine ⟨w, h3.2.1, h3.1, ?_⟩
  rw [← insert_erase hp, ← insert_erase (mem_erase.2 ⟨h.symm, hq⟩), hw]

lemma Map.ex_line (p : P) : ∃ t, p ∈ tr t := by
  have h : (At tr p).Nonempty := card_pos.1 (by rw [H.deg]; exact H.m0)
  exact ⟨_, mem_At.1 h.choose_spec⟩

/-- **Connected.** -/
lemma Map.conn {U : Finset P} (h0 : U.Nonempty) (h : ∀ t, (∃ p ∈ tr t, p ∈ U) → tr t ⊆ U) : U = univ := by
  by_contra hne
  have hc : Uᶜ.Nonempty := by rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
  have key : ∀ W : Finset P, W.Nonempty → (∀ t, (∃ p ∈ tr t, p ∈ W) → tr t ⊆ W) → 2 ≤ W.card := by
    rintro W ⟨p, hp⟩ hW
    obtain ⟨t, ht⟩ := H.ex_line p
    have := card_le_card (hW t ⟨p, ht, hp⟩)
    rw [H.card3] at this; omega
  have h1 := H.cut U (key U h0 h) (key _ hc fun t ⟨p, hp, hp'⟩ q hq => mem_compl.2 fun hq' =>
    mem_compl.1 hp' (h t ⟨q, hq, hq'⟩ hp))
  have h2 : crs tr U = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro t ht
    obtain ⟨h3, q, hq, hq'⟩ := mem_crs.1 ht
    exact hq' (h t h3 hq)
  rw [h2, card_empty] at h1
  have hm := H.m0
  obtain ⟨p, -⟩ := h0
  obtain ⟨t, ht⟩ := H.ex_line p
  obtain ⟨q, hq, hpq⟩ := exists_mem_ne (by rw [H.card3]; norm_num : 1 < (tr t).card) p
  have h4 := H.two p q t hpq.symm ht hq
  have h5 : (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t) = At tr p := by
    refine eq_of_subset_of_card_le (fun t ht => mem_At.2 (mem_filter.1 ht).2.1) ?_
    rw [H.deg, h4]; omega
  -- with `m ≤ 1` a point is on one line, but on two with `q`
  have h6 := card_le_card h5.le
  rw [h4, H.deg] at h6
  omega

/-- An incidence count at a point: pairs of a line of `S` at `p` and another point with a property are even in number,
if `S` is closed for these points. -/
lemma Map.even_count (p : P) (S : Finset T) (hS : S ⊆ At tr p) (W : Finset P) (hp : p ∉ W)
    (hcl : ∀ t ∈ S, ∀ q ∈ tr t, q ∈ W → ∀ t', p ∈ tr t' → q ∈ tr t' → t' ∈ S) :
    Even (∑ t ∈ S, (tr t ∩ W).card) := by
  have h1 : ∑ t ∈ S, (tr t ∩ W).card = ∑ q ∈ W, (S.filter fun t => q ∈ tr t).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
  rw [h1]
  refine even_sum _ fun q hq => ?_
  rcases (S.filter fun t => q ∈ tr t).eq_empty_or_nonempty with h | ⟨t, ht⟩
  · rw [h]; simp
  · obtain ⟨h2, h3⟩ := mem_filter.1 ht
    have h4 : (S.filter fun t => q ∈ tr t) = univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
      ext t'
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨mem_At.1 (hS h.1), h.2⟩, fun h => ⟨hcl t h2 q h3 hq t' h.1 h.2, h.2⟩⟩
    rw [h4, H.two p q t (fun h => hp (h ▸ hq)) (mem_At.1 (hS h2)) h3]
    exact even_two

/-- A point outside a region with a line that meets it and one that does not has two lines with one point in it, both
with another point of `Y`; one of them avoids a given neighbour. -/
lemma Map.turn {Y A : Finset P} (hA : Reg tr Y A) (hd : Disjoint A Y) {w : P} (hw : w ∉ A)
    {s s' : T} (h1 : w ∈ tr s) (h2 : ∃ x ∈ tr s, x ∈ A) (h3 : w ∈ tr s') (h4 : ¬ ∃ x ∈ tr s', x ∈ A) :
    ∃ q ∈ Y, q ≠ w ∧ ∃ t ∈ one tr A, w ∈ tr t ∧ q ∈ tr t ∧ ∃ t' ∈ one tr A, w ∈ tr t' ∧ q ∉ tr t' := by
  set S := (At tr w).filter fun t => ∃ x ∈ tr t, x ∈ A with hS
  have hne : S ≠ At tr w := fun h => h4 (mem_filter.1 (h ▸ mem_At.2 h3 : s' ∈ S)).2
  have h5 : ¬ ∀ t ∈ S, ∀ t' ∈ At tr w, ∀ q, q ≠ w → q ∈ tr t → q ∈ tr t' → t' ∈ S :=
    fun h => hne (H.lk w S (filter_subset _ _) ⟨s, mem_filter.2 ⟨mem_At.2 h1, h2⟩⟩ h)
  push Not at h5
  obtain ⟨t, ht, t₁, ht1, q, hqw, hq, hq1, hn⟩ := h5
  obtain ⟨ht, x, hx, hxA⟩ := mem_filter.1 ht
  have hwt := mem_At.1 ht
  have hwt1 := mem_At.1 ht1
  have hn1 : ¬ ∃ x ∈ tr t₁, x ∈ A := fun h => hn (mem_filter.2 ⟨ht1, h⟩)
  have hqA : q ∉ A := fun h => hn1 ⟨q, hq1, h⟩
  have hqY : q ∈ Y := by
    have := hA t ⟨x, hx, hxA⟩ hq
    rw [mem_union] at this; exact this.resolve_left hqA
  -- lines with one point in `A`
  have one_of : ∀ t, w ∈ tr t → (∃ x ∈ tr t, x ∈ A) → ∀ q ∈ tr t, q ≠ w → q ∉ A → t ∈ one tr A := by
    intro t ht ⟨x, hx, hxA⟩ q hq hqw hqA
    have hxw : x ≠ w := fun h => hw (h ▸ hxA)
    have hxq : x ≠ q := fun h => hqA (h ▸ hxA)
    obtain ⟨z, hz1, hz2, e⟩ := H.third t ht hq hqw.symm
    have : x = z := by
      rw [e] at hx; simp only [mem_insert, mem_singleton] at hx; tauto
    subst this
    rw [mem_one, card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    rw [e]; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [absurd h hw, absurd h hqA, rfl]
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hxA⟩
  have ho := one_of t hwt ⟨x, hx, hxA⟩ q hq hqw hqA
  refine ⟨q, hqY, hqw, t, ho, hwt, hq, ?_⟩
  by_contra hno
  push Not at hno
  -- all other lines of `S` have two points in `A`
  have h6 := H.even_count w S (filter_subset _ _) A hw fun t _ q _ hqA t' h h' =>
    mem_filter.2 ⟨mem_At.2 h, q, h', hqA⟩
  have h7 : ∀ t' ∈ S.erase t, (tr t' ∩ A).card = 2 := by
    intro t' ht'
    obtain ⟨hne', ht'⟩ := mem_erase.1 ht'
    obtain ⟨hw', hx'⟩ := mem_filter.1 ht'
    have hw' := mem_At.1 hw'
    have hqt' : q ∉ tr t' := by
      intro h
      have h8 : ({t, t', t₁} : Finset T) ⊆ univ.filter fun t => w ∈ tr t ∧ q ∈ tr t := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [mem_filter.2 ⟨mem_univ _, hwt, hq⟩, mem_filter.2 ⟨mem_univ _, hw', h⟩,
          mem_filter.2 ⟨mem_univ _, hwt1, hq1⟩]
      have h9 := card_le_card h8
      rw [H.two w q t hqw.symm hwt hq, card_insert_of_notMem, card_pair] at h9
      · omega
      · rintro rfl; exact hn1 hx'
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne'.symm, by rintro rfl; exact hn1 ⟨x, hx, hxA⟩⟩
    have hsub : tr t' ∩ A = (tr t').erase w := by
      ext y
      simp only [mem_inter, mem_erase]
      refine ⟨fun h => ⟨fun h' => hw (h' ▸ h.2), h.1⟩, fun h => ⟨h.2, ?_⟩⟩
      by_contra hy
      exact hno t' (one_of t' hw' hx' y h.2 h.1 hy) hw' |> hqt'
    rw [hsub, card_erase_of_mem hw', H.card3]
  have htS : t ∈ S := mem_filter.2 ⟨ht, x, hx, hxA⟩
  rw [← add_sum_erase _ _ htS, mem_one.1 ho, sum_congr rfl h7, sum_const, smul_eq_mul] at h6
  rw [Nat.even_add, Nat.even_mul] at h6
  simp at h6

/-- **A region with two points** has at least three lines with one point, if there are points outside it and `Y`. -/
lemma Map.one_three {Y A : Finset P} (hA : Reg tr Y A) (hd : Disjoint A Y) (h0 : A.Nonempty)
    {z : P} (hz : z ∉ A) (hz' : z ∉ Y) : 3 ≤ (one tr A).card := by
  set U := A ∪ Y.filter fun y => ∀ t, y ∈ tr t → ∃ x ∈ tr t, x ∈ A with hU
  have hzU : z ∉ U := by
    rw [hU, mem_union, mem_filter]; tauto
  have h1 : ¬ ∀ t, (∃ p ∈ tr t, p ∈ U) → tr t ⊆ U := fun h => by
    have := H.conn (h0.mono subset_union_left) h
    exact hzU (by rw [hU, this]; exact mem_univ _)
  push Not at h1
  obtain ⟨s, ⟨p, hp, hpU⟩, hs⟩ := h1
  have hsA : ∃ x ∈ tr s, x ∈ A := by
    rcases mem_union.1 hpU with h | h
    · exact ⟨p, hp, h⟩
    · exact (mem_filter.1 h).2 s hp
  obtain ⟨w, hw, hwU⟩ := not_subset.1 hs
  have hwA : w ∉ A := fun h => hwU (mem_union_left _ h)
  have hwY : w ∈ Y := (mem_union.1 (hA s hsA hw)).resolve_left hwA
  have h2 : ∃ s', w ∈ tr s' ∧ ¬ ∃ x ∈ tr s', x ∈ A := by
    by_contra h
    push Not at h
    exact hwU (mem_union_right _ (mem_filter.2 ⟨hwY, h⟩))
  obtain ⟨s', hs', hs''⟩ := h2
  obtain ⟨q, hqY, hqw, t, t1, t2, t3, t', t1', t2', t3'⟩ := H.turn hA hd hwA hw hsA hs' hs''
  have hqA : q ∉ A := fun h => disjoint_left.1 hd h hqY
  have hst : ∃ x ∈ tr t, x ∈ A := by
    obtain ⟨x, hx⟩ := card_pos.1 (by rw [mem_one.1 t1]; norm_num : 0 < (tr t ∩ A).card)
    exact ⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
  -- a third line, at `q`
  have h3 : ∃ t'' ∈ one tr A, q ∈ tr t'' ∧ t'' ≠ t := by
    by_cases h : ∃ s₁, q ∈ tr s₁ ∧ ¬ ∃ x ∈ tr s₁, x ∈ A
    · obtain ⟨s₁, h5, h6⟩ := h
      obtain ⟨y, -, -, u, u1, u2, u3, u', u1', u2', u3'⟩ := H.turn hA hd hqA t3 hst h5 h6
      by_cases h7 : u = t
      · exact ⟨u', u1', u2', fun h => u3' (by rw [h, ← h7]; exact u3)⟩
      · exact ⟨u, u1, u2, h7⟩
    · have hqA' := hqA
      push Not at h
      -- all lines at `q` meet `A`: the other line through `q` and `w`
      have h8 := H.two w q t hqw.symm t2 t3
      obtain ⟨u, hu, hut⟩ := exists_mem_ne (by rw [h8]; norm_num : 1 <
        (univ.filter fun t => w ∈ tr t ∧ q ∈ tr t).card) t
      obtain ⟨-, hu1, hu2⟩ := mem_filter.1 hu
      obtain ⟨x, hx, hxA⟩ := h u hu2
      refine ⟨u, ?_, hu2, hut⟩
      obtain ⟨y, y1, y2, e⟩ := H.third u hu1 hu2 hqw.symm
      have : x = y := by
        rw [e] at hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | h
        exacts [absurd hxA hwA, absurd hxA hqA, h]
      subst this
      rw [mem_one, card_eq_one]
      refine ⟨x, ?_⟩
      ext v
      rw [e]; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h' | h' | h', h9⟩
        exacts [absurd (h' ▸ h9) hwA, absurd (h' ▸ h9) hqA', h']
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hxA⟩
  obtain ⟨t'', h4, h5, h6⟩ := h3
  have h7 : ({t, t', t''} : Finset T) ⊆ one tr A := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [t1, t1', h4]
  refine le_trans (le_of_eq ?_) (card_le_card h7)
  rw [card_insert_of_notMem, card_pair]
  · rintro rfl; exact t3' h5
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by rintro rfl; exact t3' t3, h6.symm⟩

/-- **The weight of a region.** -/
lemma Map.weight {Y A : Finset P} (hA : Reg tr Y A) (hd : Disjoint A Y) (h0 : A.Nonempty)
    {z : P} (hz : z ∉ A) (hz' : z ∉ Y) :
    2 * m + (if A.card = 1 then 0 else 1) ≤ (crs tr A).card + (one tr A).card := by
  split_ifs with h1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    have e1 : ∀ t ∈ At tr x, t ∈ crs tr {x} ∧ t ∈ one tr {x} := by
      intro t ht
      have ht := mem_At.1 ht
      obtain ⟨q, hq, hqx⟩ := exists_mem_ne (by rw [H.card3]; norm_num : 1 < (tr t).card) x
      refine ⟨mem_crs.2 ⟨⟨x, ht, by simp⟩, q, hq, by simpa using hqx⟩, ?_⟩
      rw [mem_one, inter_singleton_of_mem ht, card_singleton]
    have h2 := card_le_card fun t ht => (e1 t ht).1
    have h3 := card_le_card fun t ht => (e1 t ht).2
    rw [H.deg] at h2 h3
    omega
  · have h2 : 2 ≤ A.card := by have := h0.card_pos; omega
    have h3 := H.one_three hA hd h0 hz hz'
    have h4 : 2 ≤ Aᶜ.card := by
      -- `z` and a point of `Y`
      have : ∃ y, y ∉ A ∧ y ≠ z := by
        by_contra h
        push Not at h
        have h5 : univ = A := by
          refine (H.conn h0 fun t ht p hp => ?_).symm
          by_contra hpA
          have h6 := (mem_union.1 (hA t ht hp)).resolve_left hpA
          exact hz' (h p hpA ▸ h6)
        exact hz (h5 ▸ mem_univ _)
      obtain ⟨y, y1, y2⟩ := this
      refine le_trans (le_of_eq (card_pair y2).symm) (card_le_card fun v hv => ?_)
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [mem_compl.2 y1, mem_compl.2 hz]
    have := H.cut A h2 h4
    omega

/-- **Few regions.** -/
theorem Map.tough {ι : Type*} {Y : Finset P} (I : Finset ι) (A : ι → Finset P)
    (hA : ∀ i ∈ I, Reg tr Y (A i)) (hd : ∀ i ∈ I, Disjoint (A i) Y) (h0 : ∀ i ∈ I, (A i).Nonempty)
    (hdd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) (h2 : 2 ≤ I.card) :
    2 * m * I.card + (I.filter fun i => (A i).card ≠ 1).card +
      3 * (univ.filter fun t => tr t ⊆ Y).card ≤ m * Y.card := by
  have e1 : m * Y.card = ∑ t, (tr t ∩ Y).card := by
    have : ∀ t, (tr t ∩ Y).card = ∑ y ∈ Y, if y ∈ tr t then 1 else 0 := fun t => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, inter_comm]
    simp only [this]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y _ => ?_
    rw [← H.deg y, At, card_filter]
  have e2 : 2 * m * I.card + (I.filter fun i => (A i).card ≠ 1).card ≤
      ∑ i ∈ I, ((crs tr (A i)).card + (one tr (A i)).card) := by
    have h3 : 2 * m * I.card + (I.filter fun i => (A i).card ≠ 1).card =
        ∑ i ∈ I, (2 * m + if (A i).card = 1 then 0 else 1) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_filter, mul_comm I.card]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      by_cases h : (A i).card = 1 <;> simp [h]
    rw [h3]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < I.card) i
    obtain ⟨z, hz⟩ := h0 j hj
    exact H.weight (hA i hi) (hd i hi) (h0 i hi) (disjoint_left.1 (hdd j hj i hi hji) hz)
      (disjoint_left.1 (hd j hj) hz)
  refine (Nat.add_le_add_right e2 _).trans ?_
  rw [e1]
  have e3 : ∑ i ∈ I, ((crs tr (A i)).card + (one tr (A i)).card) = ∑ t, ∑ i ∈ I,
      ((if t ∈ crs tr (A i) then 1 else 0) + if t ∈ one tr (A i) then 1 else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_add_distrib]
    congr 1 <;> rw [← card_filter] <;> congr 1 <;> ext t <;> simp
  rw [e3, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases hm : ∃ i ∈ I, ∃ p ∈ tr t, p ∈ A i
  · obtain ⟨i, hi, p, hp, hpi⟩ := hm
    have h3 := hA i hi t ⟨p, hp, hpi⟩
    have h4 : ¬ tr t ⊆ Y := fun h => disjoint_left.1 (hd i hi) hpi (h hp)
    rw [ite_eq_right h4, sum_eq_single_of_mem i hi]
    · have h5 : (tr t ∩ A i).card + (tr t ∩ Y).card = 3 := by
        rw [← H.card3 t, ← card_union_of_disjoint, ← inter_union_distrib_left, inter_eq_left.2 h3]
        exact (hd i hi).mono inter_subset_right inter_subset_right
      have h6 : t ∈ crs tr (A i) → 0 < (tr t ∩ Y).card := by
        intro h
        obtain ⟨-, q, hq, hqA⟩ := mem_crs.1 h
        exact card_pos.2 ⟨q, mem_inter.2 ⟨hq, (mem_union.1 (h3 hq)).resolve_left hqA⟩⟩
      have h7 : t ∈ one tr (A i) → (tr t ∩ A i).card = 1 := mem_one.1
      split_ifs with h8 h9 h9
      · have := h6 h8; have := h7 h9; omega
      · have := h6 h8; omega
      · have := h7 h9; omega
      · omega
    · intro j hj hji
      have h5 : ¬ ∃ p ∈ tr t, p ∈ A j := by
        rintro ⟨q, hq, hqj⟩
        rcases mem_union.1 (h3 hq) with h | h
        · exact disjoint_left.1 (hdd i hi j hj hji.symm) h hqj
        · exact disjoint_left.1 (hd j hj) hqj h
      have h6 : t ∉ crs tr (A j) := fun h => h5 (mem_crs.1 h).1
      have h7 : t ∉ one tr (A j) := fun h => by
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [mem_one.1 h]; norm_num : 0 < (tr t ∩ A j).card)
        exact h5 ⟨x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
      simp [h6, h7]
  · have h3 : ∑ i ∈ I, ((if t ∈ crs tr (A i) then 1 else 0) + if t ∈ one tr (A i) then 1 else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have h6 : t ∉ crs tr (A i) := fun h => hm ⟨i, hi, (mem_crs.1 h).1⟩
      have h7 : t ∉ one tr (A i) := fun h => by
        obtain ⟨x, hx⟩ := card_pos.1 (by rw [mem_one.1 h]; norm_num : 0 < (tr t ∩ A i).card)
        exact hm ⟨i, hi, x, (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩
      simp [h6, h7]
    rw [h3, zero_add]
    split_ifs with h
    · rw [inter_eq_left.2 h, H.card3]; norm_num
    · simp

end

end ReflCubic
