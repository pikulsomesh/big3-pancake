import ReflShift.FAccount

/-! From the account to the numbers of the huge parts, and the good lines, as in `ReflBlow.TwBags`, if the lines through
the points of a small set `J` are kept. -/

namespace ReflShift.F

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp)
open OddOrders (tt sng ExcO cT_zero' tt_eq' cT_le_deg one_inj)
open OddSharp (GeoL)
open ReflBlow.Odd (Hg Z0 keep gN ShN wP)
open Classical

/-- **Bags of points**, with the lines that meet three different bags and avoid `X`. The points of `J` are additional
points. A point outside `X ∪ J` loses at most `n` lines; all these points together lose at most `d * m` lines. -/
structure BagJ {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] (tr : T → Finset P)
    (X J : Finset P) (bag : P → V) (m n d : ℕ) : Prop where
  Γ : GeoL tr m
  avoid : ∀ t, ∀ p ∈ tr t, p ∉ X
  inj : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, bag p = bag q → p = q
  deg : ∀ p, p ∉ X ∪ J → m ≤ (univ.filter fun t => p ∈ tr t).card + n
  los : ∑ p ∈ (X ∪ J)ᶜ, (m - (univ.filter fun t => p ∈ tr t).card) ≤ d * m
  H : SysJ (fun t => (tr t).image bag) (fun x => (bp (X ∪ J) bag x).card)
    (fun x => ((J \ X).filter fun p => bag p = x).card) m n

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X J : Finset P} {bag : P → V} {m n d : ℕ}

/-- the size of the bag of a point -/
noncomputable abbrev wt' (Z : Finset P) (bag : P → V) (x : V) : ℕ := (bp Z bag x).card

section
variable (B : BagJ tr X J bag m n d) (N : Normal fun t => (tr t).image bag)

/-- the part of a point -/
def pa (p : P) : N.P := N.π (bag p)

/-- the points in huge parts -/
noncomputable def hA (X : Finset P) (m : ℕ) : Finset P := univ.filter fun p => p ∉ X ∧ Hg N m (pa N p)
/-- the lines hosted by huge parts -/
noncomputable def hF (m : ℕ) : Finset T := univ.filter fun t => ∃ Y, Hg N m Y ∧ ct N Y t = 2
/-- the lines hosted by huge parts that avoid `J` -/
noncomputable def hO (J : Finset P) (m : ℕ) : Finset T := (hF N m).filter fun t => ∀ p ∈ tr t, p ∉ J
/-- the lines hosted by huge parts that meet `J` -/
noncomputable def hJ (J : Finset P) (m : ℕ) : Finset T := (hF N m).filter fun t => ¬ ∀ p ∈ tr t, p ∉ J
/-- the host pair -/
noncomputable def hp (t : T) : Finset P := (tr t).filter fun p => ct N (pa N p) t = 2
/-- a point of a line in a part of the kind `Z0`, if there is one -/
def outer (w : V → ℕ) (t : T) (p : P) : Prop := p ∈ tr t ∧ Z0 N w (pa N p)
/-- the good lines -/
noncomputable def hG (J : Finset P) (w : V → ℕ) (m : ℕ) : Finset T := (hO N J m).filter fun t => ∃ p, outer N w t p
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

lemma host_hF : Host tr (hA N (X ∪ J) m) (hO N J m) (hp N) := by
  refine ⟨fun t _ => filter_subset _ _, fun t ht p hp => ?_, fun t ht => ?_⟩
  · obtain ⟨ht, hJ'⟩ := mem_filter.1 ht
    obtain ⟨-, Y, h1, h2⟩ := mem_filter.1 ht
    rw [hp_eq B N h2] at hp
    obtain ⟨h3, h4⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, fun h => (mem_union.1 h).elim (B.avoid t p h3) (hJ' p h3), h4 ▸ h1⟩
  · obtain ⟨-, Y, h1, h2⟩ := mem_filter.1 (mem_filter.1 ht).1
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

lemma hF_eq : (hF N m).card = (hO N J m).card + (hJ N J m).card := by
  rw [hO, hJ, card_filter_add_card_filter_not]

/-- The hosted lines that are not good are seen from parts that are not `Z0`. -/
lemma not_good : (hO N J m).card ≤ (hG N J w m).card + ∑ Y ∈ univ.filter (fun Y => ¬ Z0 N w Y), cL N Y := by
  have h1 : (hO N J m).card = (hG N J w m).card +
      ((hO N J m).filter fun t => ¬ ∃ p, outer N w t p).card := by
    rw [hG, card_filter_add_card_filter_not]
  rw [h1]
  refine Nat.add_le_add_left ?_ _
  simp only [cL]
  rw [sum_comm, card_eq_sum_ones]
  refine (sum_le_sum fun t ht => ?_).trans (sum_le_sum_of_subset (subset_univ _))
  obtain ⟨h2, h3⟩ := mem_filter.1 ht
  obtain ⟨-, Y, -, h4⟩ := mem_filter.1 (mem_filter.1 h2).1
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
lemma hA_card : (hA N (X ∪ J) m).card =
    ∑ Y ∈ univ.filter (Hg N m), ∑ x ∈ univ.filter (fun x => N.π x = Y), (bp (X ∪ J) bag x).card := by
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

end

end ReflShift.F
