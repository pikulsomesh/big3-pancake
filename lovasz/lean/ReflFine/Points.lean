import ReflFine.Cut
import ReflFine.Sys

/-! Common neighbours of the two poles, and of a pole and a point in both bands. -/

namespace ReflFine

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)

/-- the common neighbours of two points -/
noncomputable def cnb (a : G) (D : Subgroup G) (p q : G ⧸ D) : Finset (G ⧸ D) :=
  univ.filter fun x => Nb a D p x ∧ Nb a D q x

omit [Fintype G] in
lemma mem_cnb [Fintype G] {p q x : G ⧸ D} : x ∈ cnb a D p q ↔ Nb a D p x ∧ Nb a D q x := by simp [cnb]

lemma cnb_le {L : ℕ} (hL : ColCommon a D L) {p q : G ⧸ D} (h : Nb a D p q) : (cnb a D p q).card ≤ L := by
  have h4 := hL p q h
  rw [Set.ncard_eq_toFinset_card'] at h4
  refine le_trans (card_le_card fun x hx => ?_) h4
  rw [Set.mem_toFinset]; exact mem_cnb.1 hx

include H E

/-- **Pairs.** Each point is counted once, and the common neighbours once more. -/
lemma pair_lnk {L : ℕ} (hL : ColCommon a D L) {p q : G ⧸ D} (h : Nb a D p q) (X : Finset (G ⧸ D)) :
    lnk (trh a b D) X p + lnk (trh a b D) X q ≤ 2 * X.card + 2 * L := by
  have h1 : ∀ p, lnk (trh a b D) X p ≤ 2 * (X.filter (Nb a D p)).card := by
    intro p
    have h3 : ((At (trh a b D) p).filter fun t => ∃ q ∈ trh a b D t, q ≠ p ∧ q ∈ X) ⊆
        ((X.filter (Nb a D p)).erase p).biUnion fun q =>
          univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
      refine mem_biUnion.2 ⟨q, mem_erase.2 ⟨h3, mem_filter.2 ⟨h4, ?_⟩⟩,
        mem_filter.2 ⟨mem_univ _, mem_At.1 h1, h2⟩⟩
      exact nb_of_on H h3.symm (mem_trh.1 (mem_At.1 h1)) (mem_trh.1 h2)
    refine (card_le_card h3).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun q hq =>
      ReflDense.two_lines H E (ne_of_mem_erase hq).symm).trans ?_))
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))
  have h2 := card_union_add_card_inter (X.filter (Nb a D p)) (X.filter (Nb a D q))
  have h3 : (X.filter (Nb a D p) ∪ X.filter (Nb a D q)).card ≤ X.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h4 : (X.filter (Nb a D p) ∩ X.filter (Nb a D q)).card ≤ L := by
    refine (card_le_card fun x hx => ?_).trans (cnb_le hL h)
    rw [mem_inter, mem_filter, mem_filter] at hx
    exact mem_cnb.2 ⟨hx.1.2, hx.2.2⟩
  have := h1 p
  have := h1 q
  omega

omit E in
/-- The points of the hexagons at a point are its neighbours. -/
lemma nb_nb (u : G) (l : ℕ) (s : Bool) : Nb a D (u : G ⧸ D) (nb a b (u * (c * b) ^ l) s : G) := by
  cases s
  · exact ⟨u * (c * b) ^ l, p_pow H _ _, rfl⟩
  · exact ⟨u * (c * b) ^ l * b, by rw [H.pb, p_pow H], rfl⟩

include I xa xb xc R

/-- The first and the last hexagon at `P_k` have no ends of bands at `P_k`. -/
lemma ends_off (k : ZMod 2) {l : ℕ} (hl : l = 0 ∨ l = i k + 1) (s : Bool) :
    ((nb a b (g k * (c * b) ^ l) s : G) : G ⧸ D) ∉ Mf a b c D g i k := by
  intro h
  obtain ⟨q, j, t, h0, hj, h1, -⟩ := mem_Mf.1 h
  have w := R.wide k
  cases s <;> cases t
  · have := E.num H xb xc (by omega) (by omega) _ h1; omega
  · rcases R.far k _ _ (by omega) (by omega) h1 with h | h <;> omega
  · rcases R.far k _ _ (by omega) (by omega) h1.symm with h | h <;> omega
  · have := E.num H xb xc (by omega) (by omega) _ h1; omega

/-- **The poles.** They have two common neighbours that are not in both bands. -/
lemma card_J2 {L : ℕ} (hL : ColCommon a D L) :
    (Mf a b c D g i 0 ∩ Mf a b c D g i 1).card + 2 ≤ L := by
  obtain ⟨u, u', hne, hu, hu', k1, k2⟩ : ∃ u u', u ≠ u' ∧ u ∉ Mf a b c D g i 0 ∧ u' ∉ Mf a b c D g i 0 ∧
      u ∈ cnb a D (g 0 : G ⧸ D) (g 1 : G ⧸ D) ∧ u' ∈ cnb a D (g 0 : G ⧸ D) (g 1 : G ⧸ D) := by
    have key : ∀ l s, ((nb a b (g 0 * (c * b) ^ l) s : G) : G ⧸ D) = g 1 →
        ((nb a b (g 0 * (c * b) ^ l) (!s) : G) : G ⧸ D) ∈ cnb a D (g 0 : G ⧸ D) (g 1 : G ⧸ D) := by
      intro l s h
      refine mem_cnb.2 ⟨nb_nb H _ _ _, ?_⟩
      rw [← h]
      exact nb_of_on H (nb_ne' H _ _) (On.nb H _ _) (On.nb H _ _)
    by_cases h : neg 0
    · refine ⟨_, _, fun e => ?_, ends_off H I xa xb xc E R 0 (Or.inl rfl) false,
        ends_off H I xa xb xc E R 0 (Or.inr rfl) true, key _ true (prev_n H R h).1, key _ false (next_n H R h)⟩
      rcases R.far 0 _ _ (by omega) (by omega) e with ⟨-, h1, -⟩ | ⟨h1, -⟩
      · omega
      · exact h1 h
    · refine ⟨_, _, fun e => ?_, ends_off H I xa xb xc E R 0 (Or.inl rfl) true,
        ends_off H I xa xb xc E R 0 (Or.inr rfl) false, key _ false (prev_p H R h), key _ true (next_p H R h)⟩
      rcases R.far 0 _ _ (by omega) (by omega) e.symm with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · exact h h1
      · omega
  have h1 := cnb_le hL (nb_symm H (ReflDense.nb_P H R 0))
  rw [zero_add] at h1
  refine le_trans ?_ h1
  have e := card_pair hne
  refine (Nat.add_le_add_left e.ge _).trans ?_
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset (fun p hp => ?_) fun p hp => ?_)
    · obtain ⟨h2, h3⟩ := mem_inter.1 hp
      exact mem_cnb.2 ⟨Mf_nbr H xa xb xc E R h2, Mf_nbr H xa xb xc E R h3⟩
    · rw [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
  · refine disjoint_left.2 fun p hp hp' => ?_
    have := (mem_inter.1 hp).1
    rw [mem_insert, mem_singleton] at hp'
    rcases hp' with rfl | rfl
    exacts [hu this, hu' this]

/-- The usable lines at a point in both bands, to one band. -/
lemma uln_J {L : ℕ} (hL : ColCommon a D L) {p : G ⧸ D} (hp : Cm a b c D g i p) (k : ZMod 2) :
    uln (trh a b D) (bagC a b c D g i neg) (Mf a b c D g i k) p + 4 ≤ 2 * L := by
  obtain ⟨q, hq⟩ := hp k
  have hoff := hq.off H xb xc E R
  have hqoff := hq.symm.off H xb xc E R
  have hpk : Nb a D (g k : G ⧸ D) p := Mf_nbr H xa xb xc E R (mem_Mf.2 ⟨q, hq⟩)
  have hpk' : Nb a D (g (k + 1) : G ⧸ D) p := Mf_nbr H xa xb xc E R (mem_Mf.2 (hp (k + 1)))
  have hqk : Nb a D (g k : G ⧸ D) q := Mf_nbr H xa xb xc E R (mem_Mf.2 ⟨p, hq.symm⟩)
  have hpq : Nb a D p q := by
    have hne := Bd.ne (g := g) (i := i) H ⟨k, hq⟩
    obtain ⟨j, s, h0, hj, rfl, rfl⟩ := hq
    exact nb_of_on H hne (On.nb H _ _) (On.nb H _ _)
  have hbq : bagC a b c D g i neg q = bagC a b c D g i neg p :=
    (ch_iff H I xa xb xc E R hoff).2 (Or.inr (Or.inl ⟨k, hq⟩))
  set Q := cnb a D p (g k : G ⧸ D) with hQ
  have hne : q ≠ g (k + 1) := fun h => hqoff (Or.inl ⟨k + 1, h⟩)
  have hsub : ({q, (g (k + 1) : G ⧸ D)} : Finset (G ⧸ D)) ⊆ Q := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_cnb.2 ⟨hpq, hqk⟩
    · exact mem_cnb.2 ⟨nb_symm H hpk', nb_symm H (ReflDense.nb_P H R k)⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  rw [card_pair hne] at h1
  have h2 : Q.card ≤ L := cnb_le hL (nb_symm H hpk)
  have h3 : uln (trh a b D) (bagC a b c D g i neg) (Mf a b c D g i k) p ≤
      2 * (Q \ {q, (g (k + 1) : G ⧸ D)}).card := by
    have h4 : ((At (trh a b D) p).filter fun t => Us (trh a b D) (bagC a b c D g i neg) t ∧
        ∃ x ∈ trh a b D t, x ≠ p ∧ x ∈ Mf a b c D g i k) ⊆
        (Q \ {q, (g (k + 1) : G ⧸ D)}).biUnion fun q =>
          univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨l1, hu, x, h2, h3, h4⟩ := mem_filter.1 ht
      refine mem_biUnion.2 ⟨x, mem_sdiff.2 ⟨mem_cnb.2 ⟨?_, Mf_nbr H xa xb xc E R h4⟩, fun hx => ?_⟩,
        mem_filter.2 ⟨mem_univ _, mem_At.1 l1, h2⟩⟩
      · exact nb_of_on H h3.symm (mem_trh.1 (mem_At.1 l1)) (mem_trh.1 h2)
      · rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h3 (hu _ h2 _ (mem_At.1 l1) hbq)
        · exact Mf_off H xa xb xc E R h4 (Or.inl ⟨k + 1, rfl⟩)
    refine (card_le_card h4).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun x hx =>
      ReflDense.two_lines H E fun h => ?_).trans ?_))
    · subst h
      have hp' := (mem_cnb.1 (mem_sdiff.1 hx).1).1
      obtain ⟨z, z1, z2⟩ := hp'
      exact H.ne1 z (z1.trans z2.symm)
    · rw [smul_eq_mul, mul_comm]
  omega

end

end ReflFine
