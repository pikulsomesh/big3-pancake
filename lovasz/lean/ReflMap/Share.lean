import ReflMap.Huge

/-! What each part gives to its blocks, and the lines between two sets of points. -/

namespace ReflMap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

/-- the lines with points in and outside `A` -/
noncomputable def crs (tr : T → Finset P) (A : Finset P) : ℕ :=
  (univ.filter fun t => (∃ p ∈ tr t, p ∈ A) ∧ ∃ p ∈ tr t, p ∉ A).card

/-- what a part gives to a block -/
structure Sh (tr : T → Finset P) (bag : P → V) (m : ℕ) (N : Normal (ta tr bag)) (B : Finset N.P)
    (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → 0 ≤ x ∧ (m - cT N B Y : ℚ) ≤ x ∧ ((∑ t, ct N Y t : ℕ) - cT N B Y : ℚ) ≤ 4 * x
  two : sz N Y = 2 → (m - 42 : ℚ) ≤ x ∧ (cT N B Y : ℚ) ≤ 7 * m
  three : 3 ≤ sz N Y → m + 40 / m * cT N B Y ≤ x

/-- the loss of a part -/
noncomputable def los (C : Finset P) (L m : ℕ) (N : Normal (ta tr bag)) (Y : N.P) : ℚ :=
  if sz N Y = 1 then (∑ p ∈ (pts N Y).filter fun p => p ∉ C, ovr tr bag p : ℕ) +
    lam C N Y * (6 * L + 11) else if 3 ≤ sz N Y then max (hh m N Y) 0 else 0

section
variable (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

lemma ov' {p : P} (hp : p ∉ C) : un tr bag p ≤ 4 + ovr tr bag p := by
  rw [un_eq p H.card3]
  refine Nat.add_le_add_right ?_ _
  have h1 : mates tr bag p ≤ lnk tr (univ.filter fun q => bag q = bag p) p := by
    refine card_le_card fun t ht => ?_
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, q, h2, h3, mem_filter.2 ⟨mem_univ _, h4⟩⟩
  have h2 := H.lnk_le (univ.filter fun q => bag q = bag p) p
  have h3 := bag_card H (bag p)
  rw [card_erase_of_mem (by simp)] at h2
  rw [ite_eq_right (fun h => hp ((H.bagC P₀ H.h0 p).1 h))] at h3
  omega

lemma poles : un tr bag P₀ + un tr bag P₁ + 0 ≤ m + 6 * L + 11 := by
  have := H.pole; have := H.cM; omega

/-- Every part has a point with many usable lines. -/
lemma good_pt (Y : N.P) : ∃ p ∈ pts N Y, 2 * un tr bag p ≤ m + 8 * L + 16 := by
  obtain ⟨v, rfl⟩ := N.surj Y
  obtain ⟨x, rfl⟩ := H.surj v
  by_cases hx : x ∈ C
  · have h := poles H
    have h0 : ∀ q ∈ C, q ∈ pts N (N.π (bag x)) := fun q hq =>
      (mem_pts N).2 (by rw [pa, (H.bagC x hx q).2 hq])
    rcases le_total (un tr bag P₀) (un tr bag P₁) with h1 | h1
    · exact ⟨P₀, h0 _ H.h0, by omega⟩
    · exact ⟨P₁, h0 _ H.h1, by omega⟩
  · have := ov' H hx
    have := H.ov x
    exact ⟨x, (mem_pts N).2 rfl, by omega⟩

lemma ct_sum (Y : N.P) : ∑ t, ct N Y t = ∑ p ∈ pts N Y, (m - un tr bag p) := by
  have h1 := dc N Y fun _ => 1
  have h2 : ∑ t, ct N Y t = ∑ p ∈ pts N Y, (Lu tr bag p).card := by
    have : (∑ t, (ct N Y t : ℚ) * 1) = ∑ p ∈ pts N Y, ((Lu tr bag p).card : ℚ) := by
      rw [h1]; exact sum_congr rfl fun p _ => by simp
    simp only [mul_one] at this
    exact_mod_cast this
  rw [h2]
  refine sum_congr rfl fun p _ => ?_
  have h3 := card_Lu (tr := tr) (bag := bag) p
  rw [H.deg] at h3; omega

lemma un_le (p : P) : un tr bag p ≤ m := by
  have h3 := card_Lu (tr := tr) (bag := bag) p
  rw [H.deg] at h3; omega

lemma ct_sum_le (Y : N.P) : ∑ t, ct N Y t ≤ m * (3 * sz N Y + 1) := by
  rw [ct_sum H N, mul_comm]
  refine (sum_le_card_nsmul _ _ m fun p _ => Nat.sub_le _ _).trans ?_
  rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (pts_card H N Y)

omit H in
lemma cT_le (B : Finset N.P) (Y : N.P) : cT N B Y ≤ ∑ t, ct N Y t :=
  sum_le_sum fun t _ => by split_ifs <;> simp

/-- The usable lines at a single bag. -/
lemma one_loss {Y : N.P} (h : sz N Y = 1) : (m : ℚ) - (∑ t, ct N Y t : ℕ) ≤ los C L m N Y := by
  rw [los, ite_eq_left h]
  have e : ∀ p, p ∈ pts N Y → ∀ q, q ∈ pts N Y ↔ bag q = bag p := by
    intro p hp q
    rw [mem_pts] at hp ⊢
    constructor
    · intro hq
      exact sz_one_inj N (by rw [show N.π (bag p) = Y from hp, h]) (by
        rw [show N.π (bag p) = Y from hp]; exact hq)
    · intro hq; rw [pa, hq]; exact hp
  have key : ∀ K : Finset P, K ⊆ pts N Y → ∑ p ∈ K, (m - un tr bag p) ≤ ∑ t, ct N Y t := fun K hK => by
    rw [ct_sum H N]; exact sum_le_sum_of_subset hK
  obtain ⟨v, rfl⟩ := N.surj Y
  obtain ⟨x, rfl⟩ := H.surj v
  have hx : x ∈ pts N (N.π (bag x)) := (mem_pts N).2 rfl
  by_cases hC : x ∈ C
  · have hin : ∀ q ∈ C, q ∈ pts N (N.π (bag x)) := fun q hq => (e x hx q).2 ((H.bagC x hC q).2 hq)
    have hl : lam C N (N.π (bag x)) = 1 := by
      rw [lam, ite_eq_right]
      exact ne_empty_of_mem (mem_filter.2 ⟨hx, hC⟩)
    have h1 := key {P₀, P₁} (by
      intro q hq; rw [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl; exacts [hin _ H.h0, hin _ H.h1])
    rw [sum_pair H.h01] at h1
    have h2 := poles H
    have h3 := un_le H P₀
    have h4 := un_le H P₁
    have h5 : (m : ℚ) ≤ (∑ t, ct N (N.π (bag x)) t : ℕ) + (6 * L + 11) := by
      exact_mod_cast (by omega : m ≤ ∑ t, ct N (N.π (bag x)) t + (6 * L + 11))
    rw [hl]
    have : (0 : ℚ) ≤ (∑ p ∈ (pts N (N.π (bag x))).filter fun p => p ∉ C, ovr tr bag p : ℕ) := by positivity
    push_cast at *; linarith
  have hC' : ∀ q ∈ pts N (N.π (bag x)), q ∉ C := fun q hq h =>
    hC ((H.bagC q h x).1 ((e x hx q).1 hq).symm)
  have low : ∀ q ∈ pts N (N.π (bag x)), ovr tr bag q ≤
      ∑ p ∈ (pts N (N.π (bag x))).filter fun p => p ∉ C, ovr tr bag p := fun q hq =>
    single_le_sum (f := ovr tr bag) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hq, hC' q hq⟩)
  suffices m ≤ ∑ t, ct N (N.π (bag x)) t + ∑ p ∈ (pts N (N.π (bag x))).filter fun p => p ∉ C, ovr tr bag p by
    have h1 : (m : ℚ) ≤ (∑ t, ct N (N.π (bag x)) t : ℕ) +
        (∑ p ∈ (pts N (N.π (bag x))).filter fun p => p ∉ C, ovr tr bag p : ℕ) := by exact_mod_cast this
    have h2 : (0 : ℚ) ≤ lam C N (N.π (bag x)) * (6 * L + 11) := by positivity
    linarith
  by_cases hM : x ∈ M₀ ∪ M₁
  · obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 (H.bagW x hM)
    have hp : p ∈ (univ.filter fun q => bag q = bag x) \ (M₀ ∩ M₁) := by rw [he]; simp
    have hq : q ∈ (univ.filter fun q => bag q = bag x) \ (M₀ ∩ M₁) := by rw [he]; simp
    have hp := (e x hx p).2 (mem_filter.1 (mem_sdiff.1 hp).1).2
    have hq := (e x hx q).2 (mem_filter.1 (mem_sdiff.1 hq).1).2
    have h1 := key {p, q} (by
      intro r hr; rw [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl <;> assumption)
    rw [sum_pair hpq] at h1
    have h2 := ov' H (hC' p hp)
    have h3 := ov' H (hC' q hq)
    have h4 := low p hp
    have h5 := H.ov q
    have h6 := un_le H p
    have h7 := un_le H q
    have h8 := H.mL
    have h9 := H.m8
    omega
  · rw [mem_union, not_or] at hM
    have h1 := key {x} (by simpa using hx)
    rw [sum_singleton] at h1
    have h2 : mates tr bag x = 0 := by
      refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
      rintro t - ⟨q, -, h3, h4⟩
      exact h3 (H.sg x q hC hM.1 hM.2 h4)
    have h3 := un_eq (bag := bag) x H.card3
    have h4 := low x hx
    omega

lemma two_q {Y : N.P} (h : sz N Y = 2) : cQ N Y ≤ 42 := by
  obtain ⟨-, h2⟩ := lr_sum N H.card3 Y
  have k := pts_card H N Y
  have a2 : ∑ p ∈ pts N Y, lq N p ≤ (pts N Y).card * 12 := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    have h5 := (lq_le H N p).trans (H.lnk_le _ p)
    rw [(mem_pts N).1 hp, card_erase_of_mem hp] at h5
    omega
  have h2' : ∑ p ∈ pts N Y, lq N p = 2 * cQ N Y := by exact_mod_cast h2
  omega

/-- **The shares.** -/
lemma exists_share (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y +
      m * ((big N).filter fun B => Y ∈ B).card + los C L m N Y ∧ ∀ B, Sh tr bag m N B Y (x B) := by
  have hm : (800 : ℚ) ≤ m := by exact_mod_cast H.m8
  have hT : (tt N Y : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y : ℚ) := by
    rw [tt_eq]; push_cast; rfl
  have hsz := sz_pos N Y
  have hd : ((∑ t, ct N Y t : ℕ) : ℚ) = 2 * cQ N Y + 3 * cE N Y + cL N Y + tt N Y := by
    exact_mod_cast split_deg (ta_card H.card3) N Y
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have hl := one_loss H N h
    have h4 : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ 4 * m := by
      have := ct_sum_le H N Y
      rw [h] at this
      exact_mod_cast (by omega : ∑ t, ct N Y t ≤ 4 * m)
    have hl0 : 0 ≤ los C L m N Y := by
      rw [los, ite_eq_left h]; positivity
    rw [hq, h]
    rw [hq, he] at hd
    push_cast at hd ⊢
    set Δ : ℚ := ∑ t, (ct N Y t : ℚ) with hΔ
    push_cast at hl h4
    rw [← hΔ] at hl h4
    have hTB : ∀ B, (cT N B Y : ℚ) ≤ Δ := fun B => by rw [hΔ]; exact_mod_cast cT_le N B Y
    have hT0 : ∀ B, (0 : ℚ) ≤ cT N B Y := fun B => by positivity
    rcases le_total Δ m with h5 | h5
    · refine ⟨fun B => m - cT N B Y, ?_, fun B => ⟨fun _ => ⟨?_, le_rfl, ?_⟩, by omega, by omega⟩⟩
      · rw [sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]; linarith
      · have := hTB B; linarith
      · push_cast; rw [← hΔ]; have := hTB B; linarith
    · have hΔ0 : 0 < Δ := by linarith
      have hr : m / Δ ≤ 1 := by rw [div_le_one hΔ0]; exact h5
      have hr0 : 0 ≤ m / Δ := by positivity
      have hr1 : m / Δ * Δ = m := by field_simp
      refine ⟨fun B => m - m / Δ * cT N B Y, ?_, fun B => ⟨fun _ => ⟨?_, ?_, ?_⟩, by omega, by omega⟩⟩
      · rw [sum_sub_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
        have h6 : (tt N Y : ℚ) ≤ Δ := by have : (0 : ℚ) ≤ cL N Y := by positivity
                                         linarith
        have h7 := mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 h6)
        nlinarith
      · have := mul_le_mul_of_nonneg_left (hTB B) hr0
        linarith
      · have := mul_le_mul_of_nonneg_right hr (hT0 B)
        linarith
      · push_cast; rw [← hΔ]
        have h6 : 1 / 4 ≤ m / Δ := by rw [le_div_iff₀ hΔ0]; linarith
        have := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 (hTB B))
        nlinarith
  · have hq : (cQ N Y : ℚ) ≤ 42 := by exact_mod_cast two_q H N h
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have hl0 : los C L m N Y = 0 := by rw [los, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨fun B => m - 42, ?_, fun B => ⟨by omega, fun _ => ⟨le_rfl, ?_⟩, by omega⟩⟩
    · rw [hl0, sum_const, nsmul_eq_mul, h]
      push_cast
      have hL0 : (0 : ℚ) ≤ cL N Y := by positivity
      rcases 𝓢.eq_empty_or_nonempty with h6 | h6
      · rw [h6, sum_empty] at hT
        rw [h6, card_empty]
        obtain ⟨p, hp, hu⟩ := good_pt H N Y
        have h7 : 126 ≤ ∑ t, ct N Y t := by
          rw [ct_sum H N]
          refine le_trans ?_ (single_le_sum (f := fun p => m - un tr bag p) (fun _ _ => Nat.zero_le _) hp)
          have := H.mL; have := H.m8
          change 126 ≤ m - un tr bag p
          omega
        have h7' : (126 : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by exact_mod_cast h7
        rw [hd, he, hT] at h7'
        push_cast at *; linarith
      · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
        nlinarith
    · have := (cT_le N B Y).trans (ct_sum_le H N Y)
      rw [h] at this
      exact_mod_cast (by omega : cT N B Y ≤ 7 * m)
  · refine ⟨fun B => m + 40 / m * cT N B Y, ?_, fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    have hl0 : hh m N Y ≤ los C L m N Y := by
      rw [los, ite_eq_right (by omega), ite_eq_left h]; exact le_max_left _ _
    rw [sum_add_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
    rw [hh] at hl0
    linarith

/-! ### Cuts -/

/-- Lines between a set and its complement, counted at the points. -/
lemma cut_direct (A : Finset P) : A.card * m ≤ 2 * crs tr A + A.card * A.card := by
  have h1 : ∀ p ∈ A, m ≤ ((At tr p).filter fun t => ∃ q ∈ tr t, q ∉ A).card + A.card := by
    intro p hp
    rw [← H.deg p, ← card_filter_add_card_filter_not (s := At tr p) fun t => ∃ q ∈ tr t, q ∉ A]
    refine Nat.add_le_add_left ?_ _
    set F := (At tr p).filter fun t => ¬ ∃ q ∈ tr t, q ∉ A with hF
    have h2 : ∑ t ∈ F, ((tr t).erase p).card = ∑ q ∈ A.erase p, (F.filter fun t => q ∈ tr t).card := by
      have : ∀ t ∈ F, ((tr t).erase p).card = ∑ q ∈ A.erase p, if q ∈ tr t then 1 else 0 := by
        intro t ht
        rw [← card_filter]
        congr 1; ext q
        simp only [mem_erase, mem_filter]
        have h3 := (mem_filter.1 ht).2
        push Not at h3
        exact ⟨fun h => ⟨⟨h.1, h3 q h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      rw [sum_congr rfl this, sum_comm]
      exact sum_congr rfl fun q _ => (card_filter _ _).symm
    have h3 : ∑ t ∈ F, ((tr t).erase p).card = F.card * 2 := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun t ht => ?_
      rw [card_erase_of_mem (mem_At.1 (mem_filter.1 ht).1), H.card3]
    have h4 : ∑ q ∈ A.erase p, (F.filter fun t => q ∈ tr t).card ≤ (A.erase p).card * 2 := by
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun q hq => (card_le_card fun t ht => ?_).trans
        (H.two p q (ne_of_mem_erase hq).symm)
      obtain ⟨h5, h6⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, mem_At.1 (mem_filter.1 h5).1, h6⟩
    have := card_le_card (erase_subset p A)
    omega
  have h2 : ∑ p ∈ A, ((At tr p).filter fun t => ∃ q ∈ tr t, q ∉ A).card ≤ crs tr A * 2 := by
    have h3 : ∀ p, ((At tr p).filter fun t => ∃ q ∈ tr t, q ∉ A).card =
        ∑ t, if p ∈ tr t ∧ ∃ q ∈ tr t, q ∉ A then 1 else 0 := by
      intro p
      rw [← card_filter, At, filter_filter]
    rw [sum_congr rfl fun p _ => h3 p, sum_comm, crs, card_filter, sum_mul]
    refine sum_le_sum fun t _ => ?_
    rw [← card_filter]
    by_cases h : ∃ q ∈ tr t, q ∉ A
    swap
    · rw [filter_eq_empty_iff.2 fun p _ h' => h h'.2]; simp
    by_cases h' : ∃ p ∈ tr t, p ∈ A
    · rw [ite_eq_left ⟨h', h⟩]
      obtain ⟨q, hq, hqA⟩ := h
      calc _ ≤ ((tr t).erase q).card := card_le_card fun p hp => by
            obtain ⟨h4, h5, -⟩ := mem_filter.1 hp
            exact mem_erase.2 ⟨fun h => hqA (h ▸ h4), h5⟩
        _ = 1 * 2 := by rw [card_erase_of_mem hq, H.card3]
    · rw [filter_eq_empty_iff.2 fun p hp h4 => h' ⟨p, h4.1, hp⟩]; simp
  have h3 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul] at h3
  omega

end

end ReflMap
