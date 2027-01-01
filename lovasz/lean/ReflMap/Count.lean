import ReflMap.Blocks

/-! A tree of usable lines, if `|M₀| + |M₁| + 8L + 51 ≤ 2m`, or if the lines at each point have a parity
property. -/

namespace ReflMap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

/-- For every set `A` and every point `p` of `M₀` and `M₁` there is a line at `p` with both other points in
`A` or both outside. -/
def Par (tr : T → Finset P) (M₀ M₁ : Finset P) : Prop :=
  ∀ (A : Finset P), ∀ p ∈ M₀ ∪ M₁, ∃ t, p ∈ tr t ∧
    ((∀ q ∈ tr t, q ≠ p → q ∈ A) ∨ ∀ q ∈ tr t, q ≠ p → q ∉ A)

/-- the loss of a large part -/
noncomputable def bl (m : ℕ) (N : Normal (ta tr bag)) (Y : N.P) : ℚ :=
  if 3 ≤ sz N Y then max (hh m N Y) 0 else 0

section
variable (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

lemma lam_eq (Y : N.P) : lam C N Y = if Y = pa N P₀ then 1 else 0 := by
  rw [lam]
  by_cases h : Y = pa N P₀
  · rw [ite_eq_left h, ite_eq_right]
    exact ne_empty_of_mem (mem_filter.2 ⟨(mem_pts N).2 h.symm, H.h0⟩)
  · rw [ite_eq_right h, ite_eq_left]
    refine filter_eq_empty_iff.2 fun p hp hC => h ?_
    rw [← (mem_pts N).1 hp, pa, pa, (H.bagC p hC P₀).2 H.h0]

/-- The loss of all parts. -/
lemma los_sum : ∑ Y, los C L m N Y ≤ (M₀.card + M₁.card) / 2 + 8 * L + 23 + ∑ Y, bl m N Y := by
  have h1 : ∀ Y, los C L m N Y ≤ (∑ p ∈ (pts N Y).filter fun p => p ∉ C, ovr tr bag p : ℕ) +
      lam C N Y * (6 * L + 11) + bl m N Y := by
    intro Y
    have p1 : (0 : ℚ) ≤ (∑ p ∈ (pts N Y).filter fun p => p ∉ C, ovr tr bag p : ℕ) := by positivity
    have p2 : (0 : ℚ) ≤ lam C N Y * (6 * L + 11) := by positivity
    rw [los, bl]
    split_ifs with h h' h'
    · omega
    · linarith
    · linarith
    · linarith
  refine (sum_le_sum fun Y _ => h1 Y).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul]
  have h2 : (∑ Y, (lam C N Y : ℚ)) = 1 := by
    rw [sum_congr rfl fun Y _ => by rw [lam_eq H N Y]]
    push_cast
    rw [sum_ite_eq' univ (pa N P₀)]; simp
  have h3 : ∑ Y, ∑ p ∈ (pts N Y).filter (fun p => p ∉ C), ovr tr bag p = ∑ p ∈ Cᶜ, ovr tr bag p := by
    rw [← sum_fiberwise (s := Cᶜ) (g := pa N)]
    refine sum_congr rfl fun Y _ => sum_congr ?_ fun _ _ => rfl
    ext p; simp [mem_pts, and_comm]
  have h4 := (Nat.cast_le (α := ℚ)).2 H.tot
  rw [h2, ← Nat.cast_sum, h3]
  push_cast at h4 ⊢
  linarith

/-- **No normal form**, if the large parts lose less than `2m - 8L - 23`. -/
lemma no_normal (hb : ∑ Y, bl m N Y + 8 * L + 22 < 2 * m) : False := by
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  choose x hx using fun Y => exists_share H N Y
  have h1 : ∑ Y : N.P, (m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y) ≤
      m * Fintype.card V - 2 * m * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, (m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y) =
        m * ∑ Y : N.P, (sz N Y : ℚ) - 2 * m * Fintype.card N.P +
        (∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ)) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le (ta_card H.card3) N
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤ ∑ Y : N.P, (m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y) +
      m * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, los C L m N Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  have h4 : m * ∑ B ∈ big N, (B.card : ℚ) - m * ∑ B ∈ big N, (wt B.card : ℚ) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [← mul_sum, sum_sub_distrib, mul_sub]
  have h5 := los_sum H N
  have h6 : (M₀.card + M₁.card + 2 : ℚ) ≤ 2 * m := by exact_mod_cast H.cM
  have h7 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ m by linarith)
  linarith

/-- The points of `M₀` and `M₁` in different parts. -/
lemma wp_sum (F : Finset N.P) : ∑ Y ∈ F, (wp M₀ M₁ N Y).card ≤ M₀.card + M₁.card := by
  rw [← card_biUnion]
  · refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
    obtain ⟨Y, -, h⟩ := mem_biUnion.1 hp
    exact (mem_filter.1 h).2.1
  · intro Y _ Z _ hne
    exact disjoint_left.2 fun p h1 h2 => hne
      (((mem_pts N).1 (mem_filter.1 h1).1).symm.trans ((mem_pts N).1 (mem_filter.1 h2).1))

lemma jp_sum {Y Z : N.P} (hne : Y ≠ Z) : (jp M₀ M₁ N Y).card + (jp M₀ M₁ N Z).card ≤ L := by
  rw [← card_union_of_disjoint]
  · refine (card_le_card fun p hp => ?_).trans H.cJ
    rcases mem_union.1 hp with h | h <;> exact (mem_filter.1 h).2
  · exact disjoint_left.2 fun p h1 h2 => hne
      (((mem_pts N).1 (mem_filter.1 h1).1).symm.trans ((mem_pts N).1 (mem_filter.1 h2).1))

/-- the parts that lose something -/
noncomputable def Fb (m : ℕ) (N : Normal (ta tr bag)) : Finset N.P :=
  univ.filter fun Y => 3 ≤ sz N Y ∧ 0 < hh m N Y

omit H in
lemma bl_sum : ∑ Y, bl m N Y = ∑ Y ∈ Fb m N, hh m N Y := by
  rw [Fb, sum_filter]
  refine sum_congr rfl fun Y _ => ?_
  rw [bl]
  by_cases h : 3 ≤ sz N Y
  · by_cases h' : 0 < hh m N Y
    · simp [h, h', h'.le]
    · simp [h, h', not_lt.1 h']
  · simp [h]

lemma Fb_two : (Fb m N).card ≤ 2 := by
  by_contra hc
  obtain ⟨F, hF, hF3⟩ := exists_subset_card_eq (show 3 ≤ (Fb m N).card by omega)
  have h1 : F.card * (m - 4 * L - 25) ≤ ∑ Y ∈ F, (wp M₀ M₁ N Y).card := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun Y hY => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (hF hY)
    have := big_part H N h1 h2
    omega
  have h2 := wp_sum H N F
  have := H.cM; have := H.mL; have := H.m8
  rw [hF3] at h1
  omega

lemma one_part (h : (Fb m N).card ≤ 1) : ∑ Y, bl m N Y ≤ 5 / 4 * m + 4 * L + 25 := by
  rw [bl_sum]
  rcases (by omega : (Fb m N).card = 0 ∨ (Fb m N).card = 1) with h0 | h0
  · rw [card_eq_zero.1 h0, sum_empty]; positivity
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h0
    rw [hY, sum_singleton]
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (show Y ∈ Fb m N by rw [hY]; simp)
    have h3 : (m : ℚ) ≤ (wp M₀ M₁ N Y).card + 4 * L + 25 := by exact_mod_cast big_part H N h1 h2
    have := big_le H N Y
    linarith

lemma small_ok (hs : M₀.card + M₁.card + 8 * L + 51 ≤ 2 * m) :
    ∑ Y, bl m N Y + 8 * L + 22 < 2 * m := by
  obtain ⟨m0, -, -, -, f3⟩ := facs H
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  have h : (Fb m N).card ≤ 1 := by
    by_contra hc
    obtain ⟨F, hF, hF3⟩ := exists_subset_card_eq (show 2 ≤ (Fb m N).card by omega)
    have h1 : F.card * (m - 4 * L - 25) ≤ ∑ Y ∈ F, (wp M₀ M₁ N Y).card := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun Y hY => ?_
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (hF hY)
      have := big_part H N h1 h2
      omega
    have h2 := wp_sum H N F
    have := H.mL; have := H.m8
    rw [hF3] at h1
    omega
  have := one_part H N h
  linarith

/-! ### The parity property -/

/-- **The gain.** -/
lemma gain (hP : Par tr M₀ M₁) {Y : N.P} (hl : lam C N Y = 0) :
    (wp M₀ M₁ N Y).card ≤ 3 * (∑ p ∈ sg' C M₀ M₁ N Y, ovr tr bag p +
      ∑ p ∈ wp M₀ M₁ N Y, (ovr tr bag p + lr N p)) + (jp M₀ M₁ N Y).card * (8 * L + 2) := by
  have hCY : ∀ p ∈ pts N Y, p ∉ C := by
    intro p hp hC
    rw [lam] at hl
    split_ifs at hl with h
    exact filter_eq_empty_iff.1 h hp hC
  -- the points with a point of `J` in the bag
  set E := (jp M₀ M₁ N Y).biUnion fun y => (univ.filter fun p => bag p = bag y) \ (M₀ ∩ M₁)
  have hE : E.card ≤ (jp M₀ M₁ N Y).card * 2 := by
    rw [← smul_eq_mul]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun y hy =>
      (H.bagW y (mem_union_left _ (mem_inter.1 (mem_filter.1 hy).2).1)).le)
  -- the points on a line with a third point in the part
  set K := fun x => (((At tr x).filter fun t => ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ bag q = bag q' ∧
    bag q ≠ bag x)).biUnion fun t => (tr t).erase x
  have hK : ∀ x, (K x).card ≤ ovr tr bag x * 2 := fun x => by
    rw [ovr, ← smul_eq_mul]
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun t ht => ?_)
    rw [card_erase_of_mem (mem_At.1 (mem_filter.1 ht).1), H.card3]
  set K' := fun x => ((At tr x).filter fun t => ∃ q ∈ tr t, q ≠ x ∧ q ∈ M₀ ∪ M₁).biUnion fun t =>
    (tr t).erase x
  have hK' : ∀ x ∈ jp M₀ M₁ N Y, (K' x).card ≤ 8 * L := fun x hx => by
    have h1 : (K' x).card ≤ lnk tr (M₀ ∪ M₁) x * 2 := by
      rw [lnk, ← smul_eq_mul]
      refine card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun t ht => ?_)
      rw [card_erase_of_mem (mem_At.1 (mem_filter.1 ht).1), H.card3]
    have hJ := (mem_filter.1 hx).2
    have h2 := lnk_union (tr := tr) M₀ M₁ x
    have h3 := H.nr₀ x (mem_inter.1 hJ).1
    have h4 := H.nr₁ x (mem_inter.1 hJ).2
    omega
  set G := (wp M₀ M₁ N Y).filter fun p => 1 ≤ ovr tr bag p + lr N p
  have key : wp M₀ M₁ N Y ⊆ ((G ∪ (sg' C M₀ M₁ N Y).biUnion K) ∪ (wp M₀ M₁ N Y).biUnion K) ∪
      ((jp M₀ M₁ N Y).biUnion K' ∪ E) := by
    intro p hp
    by_contra hn
    simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at hn
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4, n5⟩ := hn
    obtain ⟨hpY, hM, hJ⟩ := mem_filter.1 hp
    have hpY' := (mem_pts N).1 hpY
    obtain ⟨t, hpt, ht⟩ := hP (pts N Y) p hM
    have n1' : ovr tr bag p = 0 ∧ lr N p = 0 := by
      have : ¬ 1 ≤ ovr tr bag p + lr N p := fun h => n1 (mem_filter.2 ⟨hp, h⟩)
      omega
    by_cases hu : Us tr bag t
    · -- a usable line
      have h1 := filter_eq_empty_iff.1 (card_eq_zero.1 n1'.2)
        (show (⟨t, hu⟩ : TU tr bag) ∈ Lu tr bag p from mem_filter.2 ⟨mem_univ _, hpt⟩)
      rw [not_not, ct_eq, hpY'] at h1
      change ((tr t).filter fun q => pa N q = Y).card = 2 at h1
      rcases ht with ht | ht
      · have : (tr t).filter (fun q => pa N q = Y) = tr t := filter_eq_self.2 fun q hq => by
          by_cases h : q = p
          · rw [h, hpY']
          · exact (mem_pts N).1 (ht q hq h)
        rw [this, H.card3] at h1; omega
      · have : (tr t).filter (fun q => pa N q = Y) ⊆ {p} := fun q hq => by
          obtain ⟨h2, h3⟩ := mem_filter.1 hq
          rw [mem_singleton]
          by_contra h
          exact ht q h2 h ((mem_pts N).2 h3)
        have := card_le_card this
        rw [h1, card_singleton] at this; omega
    · -- a mate of `p` is on the line
      have h2 : ¬ ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ bag q = bag q' ∧ bag q ≠ bag p := fun h =>
        filter_eq_empty_iff.1 (card_eq_zero.1 n1'.1) (mem_At.2 hpt) h
      have h3 : ∃ q ∈ tr t, q ≠ p ∧ bag q = bag p := by
        unfold Us at hu; push Not at hu
        obtain ⟨q, hq, q', hq', e, hne⟩ := hu
        by_cases h4 : bag q = bag p
        · by_cases h5 : q = p
          · exact ⟨q', hq', fun h => hne (h5.trans h.symm), e.symm.trans h4⟩
          · exact ⟨q, hq, h5, h4⟩
        · exact absurd ⟨q, hq, q', hq', hne, e, h4⟩ h2
      obtain ⟨q, hq, hqp, hb⟩ := h3
      have hqY : q ∈ pts N Y := (mem_pts N).2 (by rw [← hpY', pa, pa, hb])
      have ht : ∀ x ∈ tr t, x ≠ p → x ∈ pts N Y := ht.resolve_right fun h => h q hq hqp hqY
      obtain ⟨x, hx, hxp, hxq⟩ : ∃ x ∈ tr t, x ≠ p ∧ x ≠ q := by
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (((tr t).erase p).erase q).card by
          rw [card_erase_of_mem (mem_erase.2 ⟨hqp, hq⟩), card_erase_of_mem hpt, H.card3]; omega)
        obtain ⟨h4, h5⟩ := mem_erase.1 hx
        obtain ⟨h6, h7⟩ := mem_erase.1 h5
        exact ⟨x, h7, h6, h4⟩
      have hxY := ht x hx hxp
      have hpC := hCY p hpY
      -- no point of `J` in the bag of `p`
      have hnoJ : ∀ y, bag y = bag p → y ∉ M₀ ∩ M₁ := fun y hy hyJ => by
        refine n5 (mem_biUnion.2 ⟨y, mem_filter.2 ⟨(mem_pts N).2 (by rw [← hpY', pa, pa, hy]), hyJ⟩, ?_⟩)
        exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hy.symm⟩, hJ⟩
      have hxb : bag x ≠ bag p := by
        intro hx'
        have h4 := H.bagW p hM
        have h5 : ({p, q, x} : Finset P) ⊆ (univ.filter fun r => bag r = bag p) \ (M₀ ∩ M₁) := by
          intro r hr
          simp only [mem_insert, mem_singleton] at hr
          rw [mem_sdiff, mem_filter]
          rcases hr with rfl | rfl | rfl
          exacts [⟨⟨mem_univ _, rfl⟩, hnoJ _ rfl⟩, ⟨⟨mem_univ _, hb⟩, hnoJ _ hb⟩,
            ⟨⟨mem_univ _, hx'⟩, hnoJ _ hx'⟩]
        have h6 := card_le_card h5
        rw [h4, card_insert_of_notMem (by simp [hqp.symm, hxp.symm]), card_pair hxq.symm] at h6
        omega
      have hpK : p ∈ K x := mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_At.2 hx, p, hpt, q, hq, hqp.symm, hb.symm,
        hxb.symm⟩, mem_erase.2 ⟨hxp.symm, hpt⟩⟩
      by_cases hxM : x ∈ M₀ ∪ M₁
      · by_cases hxJ : x ∈ M₀ ∩ M₁
        · exact n4 x (mem_filter.2 ⟨hxY, hxJ⟩) (mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_At.2 hx, p, hpt, hxp.symm, hM⟩,
            mem_erase.2 ⟨hxp.symm, hpt⟩⟩)
        · exact n3 x (mem_filter.2 ⟨hxY, hxM, hxJ⟩) hpK
      · exact n2 x (mem_filter.2 ⟨hxY, hCY x hxY, hxM⟩) hpK
  have h1 := card_le_card key
  have c1 : G.card ≤ ∑ p ∈ wp M₀ M₁ N Y, (ovr tr bag p + lr N p) := by
    rw [card_filter]
    exact sum_le_sum fun p _ => by split_ifs <;> omega
  have c2 : ((sg' C M₀ M₁ N Y).biUnion K).card ≤ (∑ p ∈ sg' C M₀ M₁ N Y, ovr tr bag p) * 2 := by
    rw [sum_mul]; exact card_biUnion_le.trans (sum_le_sum fun x _ => hK x)
  have c3 : ((wp M₀ M₁ N Y).biUnion K).card ≤ (∑ p ∈ wp M₀ M₁ N Y, (ovr tr bag p + lr N p)) * 2 := by
    rw [sum_mul]
    exact card_biUnion_le.trans (sum_le_sum fun x _ => (hK x).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have c4 : ((jp M₀ M₁ N Y).biUnion K').card ≤ (jp M₀ M₁ N Y).card * (8 * L) := by
    rw [← smul_eq_mul]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hK')
  have u1 := card_union_le ((G ∪ (sg' C M₀ M₁ N Y).biUnion K) ∪ (wp M₀ M₁ N Y).biUnion K)
      ((jp M₀ M₁ N Y).biUnion K' ∪ E)
  have u2 := card_union_le (G ∪ (sg' C M₀ M₁ N Y).biUnion K) ((wp M₀ M₁ N Y).biUnion K)
  have u3 := card_union_le G ((sg' C M₀ M₁ N Y).biUnion K)
  have u4 := card_union_le ((jp M₀ M₁ N Y).biUnion K') E
  rw [mul_add ((jp M₀ M₁ N Y).card) (8 * L) 2]
  omega

/-- The loss of a part without `C`, with the parity property. -/
lemma big_par (hP : Par tr M₀ M₁) {Y : N.P} (hl : lam C N Y = 0) :
    hh m N Y ≤ 2 * m - 23 / 20 * (wp M₀ M₁ N Y).card + (jp M₀ M₁ N Y).card * (45 + 16 / 5 * L) := by
  obtain ⟨m0, f0, f1, f2, f3⟩ := facs H
  have h1 := loss H N Y
  have h2 := gain H N hP hl
  have h2' := (Nat.cast_le (α := ℚ)).2 h2
  push_cast at h2'
  rw [hl] at h1
  set τ : ℚ := 40 / m
  have hj : ((jp M₀ M₁ N Y).card : ℚ) ≤ L := by exact_mod_cast (jl_le H N Y).1
  set σ : ℚ := (((sg' C M₀ M₁ N Y).card : ℕ) : ℚ) with hσ
  have h4 : 9 / 20 * ∑ p ∈ sg' C M₀ M₁ N Y, (ovr tr bag p : ℚ) ≤
      ∑ p ∈ sg' C M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    have := mul_nonneg (show 0 ≤ 1 / 2 - τ by linarith) (Nat.cast_nonneg (α := ℚ) (lr N p))
    have h5 : (ovr tr bag p : ℚ) ≤ un tr bag p := by
      rw [un_eq p H.card3]; exact_mod_cast Nat.le_add_left _ _
    have : (0 : ℚ) ≤ ovr tr bag p := by positivity
    linarith
  have h5 : ((wp M₀ M₁ N Y).card : ℚ) + 9 / 20 * ∑ p ∈ wp M₀ M₁ N Y, (ovr tr bag p + lr N p : ℚ) ≤
      ∑ p ∈ wp M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) := by
    rw [← mul_one ((wp M₀ M₁ N Y).card : ℚ), ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨-, k1, k2⟩ := mem_filter.1 hp
    have k3 : (2 + ovr tr bag p : ℚ) ≤ un tr bag p := by
      rw [un_eq p H.card3]; exact_mod_cast Nat.add_le_add_right (H.mt p k1 k2) _
    have := mul_le_mul_of_nonneg_right (show (9 / 20 : ℚ) ≤ 1 / 2 - τ by linarith)
      (Nat.cast_nonneg (α := ℚ) (lr N p))
    have : (0 : ℚ) ≤ ovr tr bag p := by positivity
    linarith
  have σ0 : (0 : ℚ) ≤ σ := by positivity
  have h6 := mul_le_mul_of_nonneg_right hj σ0
  have h7 := mul_le_mul_of_nonneg_right f2 σ0
  have j0 : (0 : ℚ) ≤ (jp M₀ M₁ N Y).card := by positivity
  push_cast at h1
  nlinarith

lemma par_ok (hP : Par tr M₀ M₁) (hL : 11 * (L * L) + 206 * L + 270 ≤ m) :
    ∑ Y, bl m N Y + 8 * L + 22 < 2 * m := by
  obtain ⟨m0, f0, f1, f2, f3⟩ := facs H
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  by_cases h : (Fb m N).card ≤ 1
  · have := one_part H N h
    linarith
  have h2 : (Fb m N).card = 2 := by have := Fb_two H N; omega
  obtain ⟨Y, Z, hne, hF⟩ := card_eq_two.1 h2
  rw [bl_sum, hF, sum_pair hne]
  obtain ⟨-, a1, a2⟩ := mem_filter.1 (show Y ∈ Fb m N by rw [hF]; simp)
  obtain ⟨-, b1, b2⟩ := mem_filter.1 (show Z ∈ Fb m N by rw [hF]; simp)
  have a3 : (m : ℚ) ≤ (wp M₀ M₁ N Y).card + 4 * L + 25 := by exact_mod_cast big_part H N a1 a2
  have b3 : (m : ℚ) ≤ (wp M₀ M₁ N Z).card + 4 * L + 25 := by exact_mod_cast big_part H N b1 b2
  have hj : ((jp M₀ M₁ N Y).card + (jp M₀ M₁ N Z).card : ℚ) ≤ L := by exact_mod_cast jp_sum H N hne
  have hL' : (11 * (L * L) + 206 * L + 270 : ℚ) ≤ m := by exact_mod_cast hL
  have L0 : (0 : ℚ) ≤ L := by positivity
  have hw : ((wp M₀ M₁ N Y).card + (wp M₀ M₁ N Z).card : ℚ) ≤ M₀.card + M₁.card := by
    have := wp_sum H N {Y, Z}
    rw [sum_pair hne] at this
    exact_mod_cast this
  -- one part with `C`
  have key : ∀ Y : N.P, lam C N Y = 1 → hh m N Y ≤ 2 * m - (wp M₀ M₁ N Y).card +
      ((jp M₀ M₁ N Y).card + 2) * (44 + 2 * L) - (M₀.card + M₁.card) / 4 := by
    intro Y hl
    have h1 := loss H N Y
    rw [hl] at h1
    set τ : ℚ := 40 / m
    set σ : ℚ := (((sg' C M₀ M₁ N Y).card : ℕ) : ℚ) with hσ
    have t0 : (0 : ℚ) ≤ 1 / 2 - τ := by linarith
    have h4 : 0 ≤ ∑ p ∈ sg' C M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) :=
      sum_nonneg fun p _ => by have := mul_nonneg t0 (Nat.cast_nonneg (α := ℚ) (lr N p)); positivity
    have h5 : ((wp M₀ M₁ N Y).card : ℚ) ≤
        ∑ p ∈ wp M₀ M₁ N Y, ((un tr bag p : ℚ) / 2 + (1 / 2 - τ) * lr N p) := by
      rw [← mul_one ((wp M₀ M₁ N Y).card : ℚ), ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨-, k1, k2⟩ := mem_filter.1 hp
      have k3 : (2 : ℚ) ≤ un tr bag p := by
        rw [un_eq p H.card3]; exact_mod_cast (H.mt p k1 k2).trans (Nat.le_add_right _ _)
      have := mul_nonneg t0 (Nat.cast_nonneg (α := ℚ) (lr N p))
      linarith
    have hj : ((jp M₀ M₁ N Y).card : ℚ) ≤ L := by exact_mod_cast (jl_le H N Y).1
    have σ0 : (0 : ℚ) ≤ σ := by positivity
    have h6 := mul_le_mul_of_nonneg_right hj σ0
    have h7 := mul_le_mul_of_nonneg_right f2 σ0
    push_cast at h1
    nlinarith
  have hl : ∀ Y : N.P, lam C N Y = 0 ∨ lam C N Y = 1 := fun Y => by
    have := (jl_le H N Y).2; omega
  have hjL := mul_le_mul_of_nonneg_right hj L0
  have jy : (0 : ℚ) ≤ (jp M₀ M₁ N Y).card := by positivity
  have jz : (0 : ℚ) ≤ (jp M₀ M₁ N Z).card := by positivity
  have jyL := mul_nonneg jy L0
  have jzL := mul_nonneg jz L0
  rcases hl Y with h3 | h3 <;> rcases hl Z with h4 | h4
  · have := big_par H N hP h3
    have := big_par H N hP h4
    nlinarith
  · have := big_par H N hP h3
    have := key Z h4
    nlinarith
  · have := key Y h3
    have := big_par H N hP h4
    nlinarith
  · rw [lam_eq H] at h3 h4
    exact absurd ((of_not_not fun h => by rw [ite_eq_right h] at h3; omega : Y = pa N P₀).trans
      (of_not_not fun h => by rw [ite_eq_right h] at h4; omega : Z = pa N P₀).symm) hne

/-- **The tree.** -/
theorem exists_forest (hV : Odd (Fintype.card V)) (h : M₀.card + M₁.card + 8 * L + 51 ≤ 2 * m ∨
    Par tr M₀ M₁ ∧ 11 * (L * L) + 206 * L + 270 ≤ m) :
    ∃ S : Finset (TU tr bag), IsForest (ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity (ta tr bag) (ta_card H.card3) hV).resolve_right fun ⟨N⟩ =>
    no_normal H N (h.elim (small_ok H N) fun h => par_ok H N h.1 h.2)

end

end ReflMap
