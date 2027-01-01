import ReflMap.Lines

/-! The numbers of lines at the points, for the 2-factor of the curve through `P₀` and `P₁`. -/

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

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

lemma fib_cm {p : G ⧸ D} (h : Cm a b c D g i p) :
    ((univ.filter fun q => bagC a b c D g i neg q = bagC a b c D g i neg p) \
      (Mf a b c D g i 0 ∩ Mf a b c D g i 1)).card = 2 := by
  obtain ⟨q, hq⟩ := h 0
  obtain ⟨q', hq'⟩ := h 1
  have hoff := hq.off H xb xc E R
  have hne : q ≠ q' := by
    rintro rfl
    refine no_rg H xa xb xc E R ⟨0, hq⟩ h fun k => ?_
    rcases t2 0 k with rfl | rfl
    exacts [⟨p, hq.symm⟩, ⟨p, hq'.symm⟩]
  refine Eq.trans ?_ (card_pair hne)
  congr 1
  ext x
  rw [mem_sdiff, mem_filter, mem_J, ch_iff H I xa xb xc E R hoff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rcases h1 with rfl | ⟨k, h1⟩ | ⟨s, hs, h1, -⟩
    · exact absurd h h2
    · rcases t2 0 k with rfl | rfl
      · exact Or.inl (h1.uniq H xb xc E R hq)
      · exact Or.inr (h1.uniq H xb xc E R hq')
    · exact absurd hs (no_rg H xa xb xc E R h1 h)
  · rintro (rfl | rfl)
    · exact ⟨⟨mem_univ _, Or.inr (Or.inl ⟨0, hq⟩)⟩, no_rg H xa xb xc E R ⟨0, hq⟩ h⟩
    · exact ⟨⟨mem_univ _, Or.inr (Or.inl ⟨1, hq'⟩)⟩, no_rg H xa xb xc E R ⟨1, hq'⟩ h⟩

lemma fib_M {p : G ⧸ D} (h : p ∈ Mf a b c D g i 0 ∪ Mf a b c D g i 1) :
    ((univ.filter fun q => bagC a b c D g i neg q = bagC a b c D g i neg p) \
      (Mf a b c D g i 0 ∩ Mf a b c D g i 1)).card = 2 := by
  by_cases hp : Cm a b c D g i p
  · exact fib_cm H I xa xb xc E R hp
  obtain ⟨q, hq⟩ := mem_M.1 h
  have hoff := hq.choose_spec.off H xb xc E R
  by_cases hq' : Cm a b c D g i q
  · refine Eq.trans ?_ (fib_cm H I xa xb xc E R hq')
    rw [(ch_iff H I xa xb xc E R hoff).2 (Or.inr (Or.inl hq))]
  refine Eq.trans ?_ (card_pair (hq.ne H))
  congr 1
  ext x
  rw [mem_sdiff, mem_filter, mem_J, ch_iff H I xa xb xc E R hoff, mem_insert, mem_singleton]
  have hu : ∀ x, Bd a b c D g i p x → x = q := fun x hx => by
    by_contra hne
    exact hp (cm_of H xb xc E R hq hx hne)
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    rcases h1 with rfl | h1 | ⟨s, hs, h1, -⟩
    · exact Or.inl rfl
    · exact Or.inr (hu _ h1)
    · exact absurd (hu _ h1 ▸ hs) hq'
  · rintro (rfl | rfl)
    · exact ⟨⟨mem_univ _, Or.inl rfl⟩, hp⟩
    · exact ⟨⟨mem_univ _, Or.inr (Or.inl hq)⟩, hq'⟩

lemma card_J {L : ℕ} (hL : ColCommon a D L) : (Mf a b c D g i 0 ∩ Mf a b c D g i 1).card ≤ L := by
  have h := ReflDense.card_cm H xb xc E R hL
  rw [Set.ncard_eq_toFinset_card'] at h
  refine le_trans (card_le_card fun p hp => ?_) h
  rw [Set.mem_toFinset]; exact mem_J.1 hp

lemma card_C : (Cf a b c D g i neg).card ≤ 4 := by
  have h := card_onC2 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  rw [Set.ncard_eq_toFinset_card'] at h
  refine le_trans (card_le_card fun p hp => ?_) h
  rw [Set.mem_toFinset]; exact mem_Cf.1 hp

local notation "bg" => bagC a b c D g i neg
local notation "tr" => trh a b D
local notation "M0" => Mf a b c D g i 0
local notation "M1" => Mf a b c D g i 1
local notation "CC" => Cf a b c D g i neg

lemma tr3 (t : Hx a b) : (tr t).card = 3 := (ReflDense.geoL H xb xc E).card3 t

lemma two' {p q : G ⧸ D} (h : p ≠ q) : (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2 :=
  ReflDense.two_lines H E h

/-- The exploded hexagons at `P_k` are not usable. -/
lemma expl {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) :
    ¬ Us tr bg (hx a b (g k * (c * b) ^ j)) := by
  intro h
  have h1 : Bd a b c D g i (nb a b (g k * (c * b) ^ j) false : G) (nb a b (g k * (c * b) ^ j) true : G) :=
    ⟨k, j, false, h0, hj, rfl, rfl⟩
  refine nb_ne' H (g k * (c * b) ^ j) false (h _ ?_ _ ?_ ?_)
  · exact (mem_hx H xb xc E).2 (Or.inr ⟨_, rfl⟩)
  · exact (mem_hx H xb xc E).2 (Or.inr ⟨_, rfl⟩)
  · exact ((ch_iff H I xa xb xc E R (exOff H xb xc E R h0 hj false)).2 (Or.inr (Or.inl h1))).symm

lemma P_on (k : ZMod 2) (j : ℕ) : (g k : G ⧸ D) ∈ tr (hx a b (g k * (c * b) ^ j)) :=
  (mem_hx H xb xc E).2 (Or.inl (p_pow H _ _).symm)

lemma un_ge (k : ZMod 2) : i k ≤ un tr bg (g k : G ⧸ D) := by
  have h : ((Icc 1 (i k)).image fun j => hx a b (g k * (c * b) ^ j)).card = i k := by
    rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro j hj l hl h
    have t := R.turn k
    have hj := mem_Icc.1 (mem_coe.1 hj)
    have hl := mem_Icc.1 (mem_coe.1 hl)
    exact hx_num H xb xc (by omega) (by omega) h
  rw [← h]
  refine card_le_card fun t ht => ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
  have hj := mem_Icc.1 hj
  exact mem_filter.2 ⟨mem_At.2 (P_on H I xa xb xc E R k j), expl H I xa xb xc E R hj.1 hj.2⟩

/-- A line with both ends of a band and `P_k`. -/
lemma expl_eq {k : ZMod 2} {p q : G ⧸ D} (h : BK a b c D g i k p q) {t : Hx a b}
    (hP : (g k : G ⧸ D) ∈ tr t) (hp : p ∈ tr t) (hq : q ∈ tr t) :
    t ∈ (Icc 1 (i k)).image fun j => hx a b (g k * (c * b) ^ j) := by
  have hne := Bd.ne (g := g) (i := i) H ⟨k, h⟩
  have n1 : (g k : G ⧸ D) ≠ p := fun e => h.off H xb xc E R (Or.inl ⟨k, e.symm⟩)
  have n2 : (g k : G ⧸ D) ≠ q := fun e => h.symm.off H xb xc E R (Or.inl ⟨k, e.symm⟩)
  obtain ⟨j, s, h0, hj, rfl, rfl⟩ := h
  refine mem_image.2 ⟨j, mem_Icc.2 ⟨h0, hj⟩, ?_⟩
  exact line_ne H xb xc E n1 n2 hne (P_on H I xa xb xc E R k j) ((mem_hx H xb xc E).2 (Or.inr ⟨_, rfl⟩))
    ((mem_hx H xb xc E).2 (Or.inr ⟨_, rfl⟩)) hP hp hq

lemma un_le' {L : ℕ} (hL : ColCommon a D L) (k : ZMod 2) : un tr bg (g k : G ⧸ D) ≤ i k + 6 + 2 * L := by
  have hk1 : ∀ x ∈ Mf a b c D g i (k + 1), Nb a D (g (k + 1) : G ⧸ D) x := fun x hx =>
    Mf_nbr H xa xb xc E R hx
  set S₁ := (Icc 1 (i k)).image fun j => hx a b (g k * (c * b) ^ j) with hS₁
  set S₂ := (At tr (g k : G ⧸ D)).filter fun t => ∃ q ∈ tr t, q ≠ (g k : G ⧸ D) ∧ q ∈ CC with hS₂
  set S₃ := (At tr (g k : G ⧸ D)).filter fun t => ∃ q ∈ tr t, q ≠ (g k : G ⧸ D) ∧ q ∈ Mf a b c D g i (k + 1) with hS₃
  have hs : ((At tr (g k : G ⧸ D)).filter fun t => ¬ Us tr bg t) ⊆
      (S₁ ∪ S₂) ∪ S₃ := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    have hP := mem_At.1 h1
    have hPC : OnC a b c D g i neg (g k : G ⧸ D) := Or.inl ⟨k, rfl⟩
    by_contra hn
    simp only [mem_union, not_or, hS₂, hS₃, mem_filter, h1, true_and] at hn
    obtain ⟨⟨n1, n2⟩, n3⟩ := hn
    refine h2 fun p hp q hq e => ?_
    by_contra hne
    have key : ∀ p ∈ tr t, OnC a b c D g i neg p → p = g k := fun p hp h => by
      by_contra h'; exact n2 ⟨p, hp, h', mem_Cf.2 h⟩
    have hpC : ¬ OnC a b c D g i neg p := fun h => hne
      ((key p hp h).trans (key q hq ((bagC_on H I xa xb xc E R h).1 e.symm)).symm)
    have hqC : ¬ OnC a b c D g i neg q := fun h => hpC ((bagC_on H I xa xb xc E R h).1 e)
    have m1 : ∀ p ∈ tr t, ¬ OnC a b c D g i neg p → p ∉ Mf a b c D g i (k + 1) := fun p hp h h' =>
      n3 ⟨p, hp, fun e => h (e ▸ hPC), h'⟩
    have m1p := m1 p hp hpC
    have m1q := m1 q hq hqC
    rcases chain_cases H xa xb xc E R ((ch_iff H I xa xb xc E R hpC).1 e.symm) (Ne.symm hne) with
      ⟨l, h⟩ | ⟨s, l, hs, h3, h4⟩
    · rcases t2 k l with rfl | rfl
      · exact n1 (expl_eq H I xa xb xc E R h hP hp hq)
      · exact m1p (mem_Mf.2 ⟨_, h⟩)
    · rcases t2 k l with rfl | rfl
      · exact m1q (mem_Mf.2 ⟨_, h4.symm⟩)
      · exact m1p (mem_Mf.2 ⟨_, h3.symm⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have h1 := card_union_le S₁ S₂
  have h2 : S₁.card ≤ i k := card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have h3 : S₂.card ≤ 6 := by
    have h4 : S₂ ⊆
        ((CC).erase (g k : G ⧸ D)).biUnion fun q => univ.filter fun t => (g k : G ⧸ D) ∈ tr t ∧ q ∈ tr t := by
      intro t ht
      obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨q, mem_erase.2 ⟨h3, h4⟩, mem_filter.2 ⟨mem_univ _, mem_At.1 h1, h2⟩⟩
    refine (card_le_card h4).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun q hq =>
      ReflDense.two_lines H E (ne_of_mem_erase hq).symm).trans ?_))
    have := card_C H I xa xb xc E R
    rw [smul_eq_mul, card_erase_of_mem (mem_Cf.2 (Or.inl ⟨k, rfl⟩))]; omega
  have h4 : S₃.card ≤ 2 * L :=
    lnk_nb H xb xc E hL (nb_symm H (ReflDense.nb_P H R k)) _ hk1
  omega

/-- Lines over a component, at any point. -/
lemma ov_le {L : ℕ} (hL : ColCommon a D L) (p : G ⧸ D) : 2 * ovr tr bg p ≤ orderOf (c * b) + 3 * L + 4 := by
  set O := (At tr p).filter fun t => ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ bg q = bg q' ∧ bg q ≠ bg p with hO
  change 2 * O.card ≤ _
  set X := univ.filter fun q : G ⧸ D => Nb a D p q with hX
  set Y := univ.filter fun q : G ⧸ D => Dirty a b c D g i neg q with hY
  have hXc : X.card ≤ orderOf (c * b) := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
    exact ReflDense.nbs_card H E u
  have hYc : Y.card ≤ 4 + 3 * L := by
    have h := ReflTop.card_dirty H xb xc E R (ReflDense.card_cm H xb xc E R hL)
    rw [Set.ncard_eq_toFinset_card'] at h
    refine le_trans (card_le_card fun p hp => ?_) h
    rw [Set.mem_toFinset]; exact (mem_filter.1 hp).2
  have h1 : 2 * O.card = ∑ t ∈ O, ((tr t).erase p).card := by
    rw [sum_congr rfl fun t ht => show ((tr t).erase p).card = 2 by
      rw [card_erase_of_mem (mem_At.1 (mem_filter.1 ht).1), tr3 H I xa xb xc E R], sum_const, smul_eq_mul,
      mul_comm]
  have h2 : ∑ t ∈ O, ((tr t).erase p).card = ∑ q, if q ≠ p then (O.filter fun t => q ∈ tr t).card else 0 := by
    have : ∀ t ∈ O, ((tr t).erase p).card = ∑ q, if q ≠ p ∧ q ∈ tr t then 1 else 0 := by
      intro t _
      rw [← card_filter]; congr 1; ext q; simp only [mem_erase, mem_filter, mem_univ, true_and]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : q = p
    · simp [h]
    · rw [ite_eq_left h, card_filter]
      exact sum_congr rfl fun t _ => by simp only [ne_eq, h, not_false_eq_true, true_and]
  have h3 : ∀ q, (if q ≠ p then (O.filter fun t => q ∈ tr t).card else 0) ≤
      (if q ∈ X then 1 else 0) + if q ∈ Y then 1 else 0 := by
    intro q
    by_cases hqp : q = p
    · simp [hqp]
    rw [ite_eq_left hqp]
    set F := O.filter fun t => q ∈ tr t with hF
    have hF2 : F.card ≤ 2 := by
      refine (card_le_card fun t ht => ?_).trans (two' H I xa xb xc E R (Ne.symm hqp))
      obtain ⟨h4, h5⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, mem_At.1 (mem_filter.1 h4).1, h5⟩
    rcases F.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
    · rw [h0]; simp
    have hqX : q ∈ X := by
      obtain ⟨h4, h5⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, nb_of_on H (Ne.symm hqp) (mem_trh.1 (mem_At.1 (mem_filter.1 h4).1))
        (mem_trh.1 h5)⟩
    rw [ite_eq_left hqX]
    by_cases hc : F.card ≤ 1
    · omega
    obtain ⟨t, ht, t', ht', hne⟩ := one_lt_card.1 (not_le.1 hc)
    -- a mate of `q` on each line
    have mate : ∀ t ∈ F, ∃ x ∈ tr t, x ≠ p ∧ x ≠ q ∧ bg x = bg q := by
      intro t ht
      obtain ⟨h4, h5⟩ := mem_filter.1 ht
      obtain ⟨h6, x, hx, y, hy, hxy, e, he⟩ := mem_filter.1 h4
      have hxp : x ≠ p := fun h => he (by rw [h])
      have hyp : y ≠ p := fun h => he (by rw [e, h])
      by_cases hxq : x = q
      · exact ⟨y, hy, hyp, fun h => hxy (hxq.trans h.symm), by rw [← e, hxq]⟩
      by_cases hyq : y = q
      · exact ⟨x, hx, hxp, hxq, by rw [e, hyq]⟩
      exfalso
      have h7 : ({p, q, x, y} : Finset (G ⧸ D)).card ≤ 3 := by
        rw [← tr3 H I xa xb xc E R t]
        refine card_le_card fun z hz => ?_
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        exacts [mem_At.1 h6, h5, hx, hy]
      rw [card_insert_of_notMem (by simp [Ne.symm hqp, Ne.symm hxp, Ne.symm hyp]),
        card_insert_of_notMem (by simp [Ne.symm hxq, Ne.symm hyq]), card_pair hxy] at h7
      omega
    obtain ⟨x, hx, x1, x2, x3⟩ := mate t ht
    obtain ⟨y, hy, y1, y2, y3⟩ := mate t' ht'
    have mm : ∀ t ∈ F, p ∈ tr t ∧ q ∈ tr t := fun t ht =>
      ⟨mem_At.1 (mem_filter.1 (mem_filter.1 ht).1).1, (mem_filter.1 ht).2⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact hne (line_ne H xb xc E (Ne.symm hqp) (Ne.symm x1) (Ne.symm x2) (mm t ht).1 (mm t ht).2 hx
        (mm t' ht').1 (mm t' ht').2 hy)
    have hqY : q ∈ Y := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_cases hqC : OnC a b c D g i neg q
      · exact Or.inl hqC
      · exact three_dirty H xa xb xc E R ((ch_iff H I xa xb xc E R hqC).1 x3)
          ((ch_iff H I xa xb xc E R hqC).1 y3) x2 y2 hxy
    rw [ite_eq_left hqY]; omega
  have h4 := sum_le_sum fun q (_ : q ∈ (univ : Finset (G ⧸ D))) => h3 q
  rw [sum_add_distrib, ← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter,
    univ_inter, univ_inter] at h4
  omega

/-- All lines over a component. -/
lemma tot_le {L : ℕ} (hL : ColCommon a D L) :
    ∑ p ∈ CCᶜ, ovr tr bg p ≤ i 0 + i 1 + 2 * L + 12 := by
  -- the partner in a band
  let o : ZMod 2 → G ⧸ D → G ⧸ D := fun k p =>
    if h : ∃ q, BK a b c D g i k p q then h.choose else p
  have ho : ∀ {k p q}, BK a b c D g i k p q → o k p = q := fun {k p q} h => by
    have h1 : ∃ q, BK a b c D g i k p q := ⟨q, h⟩
    simp only [o]
    rw [dite_eq_left h1]
    exact BK.uniq H xb xc E R h1.choose_spec h
  set 𝓣 := univ.filter fun t : Hx a b => ∃ p ∈ tr t, p ∉ CC ∧ ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧
    bg q = bg q' ∧ bg q ≠ bg p with h𝓣
  have h1 : ∑ p ∈ CCᶜ, ovr tr bg p ≤ 𝓣.card := by
    have e : ∀ p ∈ CCᶜ, ovr tr bg p = ∑ t, if p ∈ tr t ∧ ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧
        bg q = bg q' ∧ bg q ≠ bg p then 1 else 0 := by
      intro p _
      rw [← card_filter, ovr, At, filter_filter]
    rw [sum_congr rfl e, sum_comm, h𝓣, card_filter]
    refine sum_le_sum fun t _ => ?_
    rw [← card_filter]
    by_cases h : ∃ p ∈ tr t, p ∉ CC ∧ ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ bg q = bg q' ∧ bg q ≠ bg p
    swap
    · rw [filter_eq_empty_iff.2 fun p hp h' => h ⟨p, h'.1, mem_compl.1 hp, h'.2⟩]; simp
    rw [ite_eq_left h, card_le_one]
    intro p hp p' hp'
    obtain ⟨-, h1, q, hq, q', hq', hne, e, he⟩ := mem_filter.1 hp
    obtain ⟨-, k1, x, hx, x', hx', kne, ke, khe⟩ := mem_filter.1 hp'
    by_contra hpp
    -- `p'` is one of `q`, `q'`
    have four : ∀ {p q q' z : G ⧸ D}, p ∈ tr t → q ∈ tr t → q' ∈ tr t → z ∈ tr t → p ≠ q → p ≠ q' →
        q ≠ q' → z = p ∨ z = q ∨ z = q' := by
      intro p q q' z hp hq hq' hz h1 h2 h3
      have : ({p, q, q'} : Finset (G ⧸ D)) = tr t := by
        refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        · rw [tr3 H I xa xb xc E R, card_eq_three.2 ⟨p, q, q', h1, h2, h3, rfl⟩]
      rw [← this] at hz; simpa using hz
    have hpq : p ≠ q := fun h => he (by rw [h])
    have hpq' : p ≠ q' := fun h => he (by rw [e, h])
    have hx1 : x ≠ p' := fun h => khe (by rw [h])
    have hx1' : x' ≠ p' := fun h => khe (by rw [ke, h])
    have f1 := four h1 hq hq' k1 hpq hpq' hne
    have f2 := four h1 hq hq' hx hpq hpq' hne
    have f3 := four h1 hq hq' hx' hpq hpq' hne
    rcases f1 with rfl | rfl | rfl
    · exact hpp rfl
    · rcases f2 with rfl | rfl | rfl
      · rcases f3 with rfl | rfl | rfl
        exacts [kne rfl, hx1' rfl, khe (ke.trans e.symm)]
      · exact hx1 rfl
      · exact khe e.symm
    · rcases f2 with rfl | rfl | rfl
      · rcases f3 with rfl | rfl | rfl
        exacts [kne rfl, khe (ke.trans e), hx1' rfl]
      · exact khe e
      · exact hx1 rfl
  refine h1.trans ?_
  -- the three kinds of lines
  let F₁ := (powersetCard 2 CC).biUnion fun s => univ.filter fun t : Hx a b => s ⊆ tr t
  let F₂ : ZMod 2 → Finset (Hx a b) := fun k => (Icc 1 (i k)).biUnion fun j =>
    (univ.filter fun t : Hx a b => ((nb a b (g k * (c * b) ^ j) false : G) : G ⧸ D) ∈ tr t ∧
      ((nb a b (g k * (c * b) ^ j) true : G) : G ⧸ D) ∈ tr t).erase (hx a b (g k * (c * b) ^ j))
  let F₃ := (M0 ∩ M1).biUnion fun s => univ.filter fun t : Hx a b => o 0 s ∈ tr t ∧ o 1 s ∈ tr t
  have c1 : F₁.card ≤ 12 := by
    have h2 : (powersetCard 2 CC).card ≤ 6 := by
      rw [card_powersetCard]
      exact (Nat.choose_le_choose 2 (card_C H I xa xb xc E R)).trans (by decide)
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun s hs => ?_).trans ?_)
    · obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hs).2
      refine (card_le_card fun t ht => ?_).trans (two' H I xa xb xc E R hpq)
      have := (mem_filter.1 ht).2
      exact mem_filter.2 ⟨mem_univ _, this (by simp), this (by simp)⟩
    · rw [smul_eq_mul]; omega
  have c2 : ∀ k, (F₂ k).card ≤ i k := fun k => by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans ?_)
    · rw [card_erase_of_mem]
      · have := two' H I xa xb xc E R (nb_ne' H (g k * (c * b) ^ j) false)
        exact Nat.sub_le_of_le_add this
      · exact mem_filter.2 ⟨mem_univ _, (mem_hx H xb xc E).2 (Or.inr ⟨_, rfl⟩),
          (mem_hx H xb xc E).2 (Or.inr ⟨_, rfl⟩)⟩
    · rw [smul_eq_mul, Nat.card_Icc]; omega
  have c3 : F₃.card ≤ 2 * L := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun s hs => ?_).trans ?_)
    · refine two' H I xa xb xc E R fun h => ?_
      have hs := mem_J.1 hs
      obtain ⟨q, hq⟩ := hs 0
      obtain ⟨q', hq'⟩ := hs 1
      rw [ho hq, ho hq'] at h
      subst h
      refine no_rg H xa xb xc E R ⟨0, hq⟩ hs fun k => ?_
      rcases t2 0 k with rfl | rfl
      exacts [⟨s, hq.symm⟩, ⟨s, hq'.symm⟩]
    · rw [smul_eq_mul]
      have := card_J H I xa xb xc E R hL
      omega
  have hsub : 𝓣 ⊆ ((F₁ ∪ F₂ 0) ∪ F₂ 1) ∪ F₃ := by
    intro t ht
    obtain ⟨-, p, hp, hpC, q, hq, q', hq', hne, e, he⟩ := mem_filter.1 ht
    have hpq : p ≠ q := fun h => he (by rw [h])
    have hpq' : p ≠ q' := fun h => he (by rw [e, h])
    by_cases hqC : OnC a b c D g i neg q
    · have hqC' := (bagC_on H I xa xb xc E R hqC).1 e.symm
      refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨{q, q'}, ?_, ?_⟩)))
      · rw [mem_powersetCard]
        refine ⟨fun x hx => ?_, card_pair hne⟩
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [mem_Cf.2 hqC, mem_Cf.2 hqC']
      · refine mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    rcases chain_cases H xa xb xc E R ((ch_iff H I xa xb xc E R hqC).1 e.symm) (Ne.symm hne) with
      ⟨l, h⟩ | ⟨s, l, hs, h3, h4⟩
    · have hin : t ∈ F₂ l := by
        obtain ⟨j, s, h0, hj, h1, h2⟩ := h
        refine mem_biUnion.2 ⟨j, mem_Icc.2 ⟨h0, hj⟩, mem_erase.2 ⟨fun h => ?_, ?_⟩⟩
        · -- then `p` is a point of the curve
          rw [h] at hp
          rcases (mem_hx H xb xc E).1 hp with h5 | ⟨s', h5⟩
          · rw [p_pow H] at h5
            exact hpC (mem_Cf.2 (Or.inl ⟨l, h5⟩))
          · by_cases hs : s' = s
            · exact hpq (by rw [h5, h1, hs])
            · exact hpq' (by rw [h5, h2, bnot_of_ne (Ne.symm hs)])
        · refine mem_filter.2 ⟨mem_univ _, ?_⟩
          cases s
          · exact ⟨h1 ▸ hq, h2 ▸ hq'⟩
          · exact ⟨h2 ▸ hq', h1 ▸ hq⟩
      rcases t2 0 l with rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hin))
      · exact mem_union_left _ (mem_union_right _ hin)
    · refine mem_union_right _ (mem_biUnion.2 ⟨s, mem_J.2 hs, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
      rcases t2 0 l with rfl | rfl
      · rw [ho h3, show o 1 s = q' from ho h4]; exact ⟨hq, hq'⟩
      · rw [show o 0 s = q' from ho h4, show o 1 s = q from ho h3]; exact ⟨hq', hq⟩
  have u1 := card_union_le ((F₁ ∪ F₂ 0) ∪ F₂ 1) F₃
  have u2 := card_union_le (F₁ ∪ F₂ 0) (F₂ 1)
  have u3 := card_union_le F₁ (F₂ 0)
  have := c2 0
  have := c2 1
  exact (card_le_card hsub).trans (by omega)

end

end ReflMap
