import ReflMap.Bag
import ReflMap.Sys

/-! The hexagons at the points of the curve and at the ends of the bands. -/

namespace ReflMap

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- the ends of the bands at `P_k` -/
noncomputable def Mf (a b c : G) (D : Subgroup G) [Fintype (G ⧸ D)] (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (k : ZMod 2) : Finset (G ⧸ D) := univ.filter fun p => ∃ q, BK a b c D g i k p q

/-- the points of the curve -/
noncomputable def Cf (a b c : G) (D : Subgroup G) [Fintype (G ⧸ D)] (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) : Finset (G ⧸ D) := univ.filter fun p => OnC a b c D g i neg p

section
variable [Fintype G]

lemma mem_Mf {k : ZMod 2} {p : G ⧸ D} : p ∈ Mf a b c D g i k ↔ ∃ q, BK a b c D g i k p q := by
  simp [Mf]
lemma mem_Cf {p : G ⧸ D} : p ∈ Cf a b c D g i neg ↔ OnC a b c D g i neg p := by simp [Cf]

lemma mem_J {p : G ⧸ D} : p ∈ Mf a b c D g i 0 ∩ Mf a b c D g i 1 ↔ Cm a b c D g i p := by
  rw [mem_inter, mem_Mf, mem_Mf]
  constructor
  · rintro ⟨h0, h1⟩ k
    rcases t2 0 k with rfl | rfl
    exacts [h0, h1]
  · exact fun h => ⟨h 0, h 1⟩

lemma mem_M {p : G ⧸ D} : p ∈ Mf a b c D g i 0 ∪ Mf a b c D g i 1 ↔ ∃ q, Bd a b c D g i p q := by
  rw [mem_union, mem_Mf, mem_Mf]
  constructor
  · rintro (⟨q, h⟩ | ⟨q, h⟩); exacts [⟨q, 0, h⟩, ⟨q, 1, h⟩]
  · rintro ⟨q, k, h⟩
    rcases t2 0 k with rfl | rfl
    exacts [Or.inl ⟨q, h⟩, Or.inr ⟨q, h⟩]

variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E

lemma mem_hx {p : G ⧸ D} {e : G} : p ∈ trh a b D (hx a b e) ↔ p = e ∨ ∃ s, p = (nb a b e s : G) := by
  rw [mem_trh]
  constructor
  · intro h
    by_cases h1 : p = e
    · exact Or.inl h1
    · exact Or.inr (on_nb H h h1)
  · rintro (rfl | ⟨s, rfl⟩)
    exacts [on_self H _, On.nb H _ _]

/-- The hexagon number `j + n` at a point. -/
lemma nb_shift (u : G) (j : ℕ) : ((nb a b (u * (c * b) ^ (j + n)) true : G) : G ⧸ D) =
    (nb a b (u * (c * b) ^ j) false : G) := by
  change ((u * (c * b) ^ (j + n) * b * a : G) : G ⧸ D) = (u * (c * b) ^ j * a : G)
  have : u * (c * b) ^ (j + n) * b * a = u * (c * b) ^ j * a * r := by
    rw [mul_assoc _ a r, E.com, E.eq, pow_add]; simp only [mul_assoc]
  rw [this]; exact QuotientGroup.mk_mul_of_mem _ E.mem

/-- Two hexagons do not have three common points. -/
lemma line_ne {t t' : Hx a b} {p q q' : G ⧸ D} (h1 : p ≠ q) (h2 : p ≠ q') (h3 : q ≠ q')
    (hp : p ∈ trh a b D t) (hq : q ∈ trh a b D t) (hq' : q' ∈ trh a b D t)
    (kp : p ∈ trh a b D t') (kq : q ∈ trh a b D t') (kq' : q' ∈ trh a b D t') : t = t' := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨j, hj, rfl⟩ := ReflDense.hx_at H xb xc (mem_trh.1 hp)
  obtain ⟨l, hl, rfl⟩ := ReflDense.hx_at H xb xc (mem_trh.1 kp)
  have key : ∀ {q : G ⧸ D} {j : ℕ}, (u : G ⧸ D) ≠ q → q ∈ trh a b D (hx a b (u * (c * b) ^ j)) →
      ∃ s, q = (nb a b (u * (c * b) ^ j) s : G) := fun h h' => by
    rcases (mem_hx H xb xc E).1 h' with h'' | h''
    · rw [p_pow H] at h''; exact absurd h''.symm h
    · exact h''
  obtain ⟨s, e1⟩ := key h1 hq
  obtain ⟨s', e2⟩ := key h2 hq'
  obtain ⟨t, e3⟩ := key h1 kq
  obtain ⟨t', e4⟩ := key h2 kq'
  have hs : s' = !s := bnot_of_ne fun h => h3 (by rw [e1, e2, h])
  have ht : t' = !t := bnot_of_ne fun h => h3 (by rw [e3, e4, h])
  subst hs ht
  by_cases hst : s = t
  · subst hst
    rw [E.num H xb xc hj hl s (e1.symm.trans e3)]
  · obtain rfl := bnot_of_ne hst
    exfalso
    have n2 := E.n2
    have nm := E.nm
    have n0 := E.n0
    cases s
    · have f1 := E.flip H xb xc hj hl (e1.symm.trans e3)
      have f2 := E.flip H xb xc hl hj (e4.symm.trans e2)
      omega
    · have f1 := E.flip H xb xc hl hj (e3.symm.trans e1)
      have f2 := E.flip H xb xc hj hl (e2.symm.trans e4)
      omega

/-- Two points on a hexagon are on a second one. -/
lemma line_two {p q : G ⧸ D} (hpq : p ≠ q) (h : Nb a D p q) :
    2 ≤ (univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ q ∈ trh a b D t).card := by
  obtain ⟨z, rfl, rfl⟩ := h
  have hz : hx a b z ≠ hx a b (z * r) := by
    intro h
    rcases same H h (QuotientGroup.mk_mul_of_mem z E.mem).symm with h1 | h1
    · have : r = 1 := by simpa using h1
      have h2 := E.sg
      rw [this, map_one] at h2; exact absurd h2 (by decide)
    · have h2 : r = b := mul_left_cancel h1
      rw [E.eq] at h2
      have h3 : (c * b) ^ n = 1 := by simpa using h2
      have := orderOf_dvd_of_pow_eq_one h3
      have := Nat.le_of_dvd E.n0 this
      have := E.nm
      omega
  rw [← card_pair hz]
  refine card_le_card fun t ht => ?_
  rw [mem_insert, mem_singleton] at ht
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases ht with rfl | rfl
  · exact ⟨mem_trh.2 (on_self H _), mem_trh.2 ⟨z * a, hx_a H _, rfl⟩⟩
  · refine ⟨mem_trh.2 ⟨z * r, rfl, QuotientGroup.mk_mul_of_mem z E.mem⟩,
      mem_trh.2 ⟨z * r * a, hx_a H _, ?_⟩⟩
    rw [mul_assoc, ← E.com, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ E.mem

include xa R

lemma card_Mf (k : ZMod 2) : (Mf a b c D g i k).card = 2 * i k := by
  have h : Mf a b c D g i k = ((Icc 1 (i k)) ×ˢ (univ : Finset Bool)).image fun x =>
      ((nb a b (g k * (c * b) ^ x.1) x.2 : G) : G ⧸ D) := by
    ext p
    rw [mem_Mf, mem_image]
    constructor
    · rintro ⟨q, j, s, h0, hj, h1, h2⟩
      exact ⟨(j, s), by simp; omega, h1.symm⟩
    · rintro ⟨⟨j, s⟩, h1, rfl⟩
      simp only [mem_product, mem_Icc, mem_univ, and_true] at h1
      exact ⟨_, j, s, h1.1, h1.2, rfl, rfl⟩
  rw [h, card_image_of_injOn, card_product, Nat.card_Icc, card_univ, Fintype.card_bool]
  · omega
  · rintro ⟨j, s⟩ h1 ⟨l, t⟩ h2 h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_univ, and_true] at h1 h2
    obtain ⟨rfl, rfl⟩ := mid' H xb xc E R h1.1 h1.2 h2.1 h2.2 h
    rfl

lemma Mf_nbr {k : ZMod 2} {p : G ⧸ D} (h : p ∈ Mf a b c D g i k) : Nb a D (g k : G ⧸ D) p := by
  obtain ⟨q, h⟩ := mem_Mf.1 h
  exact h.nbr H xb xc E R

lemma Mf_off {k : ZMod 2} {p : G ⧸ D} (h : p ∈ Mf a b c D g i k) : ¬ OnC a b c D g i neg p := by
  obtain ⟨q, h⟩ := mem_Mf.1 h
  exact h.off H xb xc E R

omit xa xb xc E R in
lemma nb_symm {p q : G ⧸ D} (h : Nb a D p q) : Nb a D q p := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z * a, h2, by rw [H.aa]; exact h1⟩

omit xa R in
/-- The lines at `p` with a neighbour of a neighbour. -/
lemma lnk_nb {L : ℕ} (hL : ColCommon a D L) {p q : G ⧸ D} (h : Nb a D p q) (X : Finset (G ⧸ D))
    (hX : ∀ x ∈ X, Nb a D q x) : lnk (trh a b D) X p ≤ 2 * L := by
  have h1 : lnk (trh a b D) X p ≤ lnk (trh a b D) (univ.filter fun x => Nb a D p x ∧ Nb a D q x) p := by
    refine card_le_card fun t ht => ?_
    obtain ⟨h1, x, h2, h3, h4⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨h1, x, h2, h3, mem_filter.2 ⟨mem_univ _, ?_, hX x h4⟩⟩
    exact nb_of_on H h3.symm (mem_trh.1 (mem_At.1 h1)) (mem_trh.1 h2)
  refine h1.trans ?_
  have h2 : ((univ.filter fun x => Nb a D p x ∧ Nb a D q x).erase p).card ≤ L := by
    refine (card_le_card (erase_subset _ _)).trans ?_
    have := hL p q h
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
  have h3 : ((At (trh a b D) p).filter fun t => ∃ q_1 ∈ trh a b D t, q_1 ≠ p ∧ q_1 ∈ univ.filter fun x => Nb a D p x ∧ Nb a D q x) ⊆
      ((univ.filter fun x => Nb a D p x ∧ Nb a D q x).erase p).biUnion fun q =>
        univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
    intro t ht
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_biUnion.2 ⟨q, mem_erase.2 ⟨h3, h4⟩, mem_filter.2 ⟨mem_univ _, mem_At.1 h1, h2⟩⟩
  refine (card_le_card h3).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun q hq =>
    ReflDense.two_lines H E (ne_of_mem_erase hq).symm).trans ?_))
  rw [smul_eq_mul]; omega

/-- The other hexagons with two points of one component. -/
lemma chain_cases {p q : G ⧸ D} (h : Ch a b c D g i p q) (hne : q ≠ p) :
    Bd a b c D g i p q ∨ ∃ s k, Cm a b c D g i s ∧ BK a b c D g i k s p ∧ BK a b c D g i (k + 1) s q := by
  rcases h with h | h | ⟨s, hs, ⟨k, h1⟩, k', h2⟩
  · exact absurd h hne
  · exact Or.inl h
  · right
    rcases t2 k k' with rfl | rfl
    · exact absurd (h1.symm.uniq H xb xc E R h2).symm hne
    · exact ⟨s, k, hs, h1.symm, h2⟩

/-- A component with three points. -/
lemma three_dirty {p q q' : G ⧸ D} (h : Ch a b c D g i p q) (h' : Ch a b c D g i p q') (h1 : q ≠ p)
    (h2 : q' ≠ p) (h3 : q ≠ q') : Dirty a b c D g i neg p := by
  rcases h with h | h | ⟨s, hs, h4, -⟩
  · exact absurd h h1
  · rcases h' with h' | h' | ⟨s, hs, h4, -⟩
    · exact absurd h' h2
    · exact Or.inr (Or.inl (cm_of H xb xc E R h h' h3.symm))
    · exact Or.inr (Or.inr ⟨s, h4, hs⟩)
  · exact Or.inr (Or.inr ⟨s, h4, hs⟩)

end

end ReflMap
