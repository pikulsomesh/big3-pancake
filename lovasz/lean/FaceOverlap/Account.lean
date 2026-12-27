import FaceOverlap.System

/-! What each part of a normal form gives to its blocks. A triple with two points in one part and one in
another is paid by the first part, and the points in no block are paid in addition for their blocked
triples. -/

namespace FaceOverlap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open FaceAny (np μ K μ_add μ_mul μ_sum μ_le μ_nonneg μ_congr μ_card μ_pos np_pos np_add np_mono np_sum
  np_biUnion inc pairs PY mem_PY ct_eq card_PY PY_disj ct_le_sz UP mem_UP UP_eq card_UP np_UP)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m : ℚ} {P : Finset V}

section
variable (N : Normal τ) (w n : ℚ) (P : Finset V)

/-- the parts with a point in `P` -/
noncomputable def Sp : Finset N.P := P.image N.π
/-- triples with two points in `Y` -/
noncomputable def qq (Y : N.P) : ℚ := μ w fun t => if ct N Y t = 2 then 1 else 0
/-- those that avoid `P` -/
noncomputable def q2 (Y : N.P) : ℚ := μ w fun t => if ct N Y t = 2 ∧ np τ P t = 0 then 1 else 0
/-- triples with one point in `Y` and two in another part -/
noncomputable def gg (Y : N.P) : ℚ := μ w fun t => if ct N Y t = 1 ∧ (im N t).card = 2 then 1 else 0
/-- incidences of `Y` with the three-part triples of a block -/
noncomputable def tt (B : Finset N.P) (Y : N.P) : ℚ := μ w fun t => if In3 N B t then ct N Y t else 0
/-- the same without the points of `P` -/
noncomputable def uu (B : Finset N.P) (Y : N.P) : ℚ :=
  μ w fun t => if In3 N B t then np τ (PY N Y \ P) t else 0
/-- the weight of the blocked triples at a part -/
noncomputable def bb (Y : N.P) : ℚ := ∑ x ∈ PY N Y, (n - dg τ w x)
/-- the points that are parts, not in `P` and in no block -/
noncomputable def Fr : Finset N.P :=
  univ.filter fun Y => Y ∉ Sp N P ∧ sz N Y = 1 ∧ ∀ B ∈ big N, Y ∉ B
/-- triples with one point in `S`, two in `Y` and none in `P` -/
noncomputable def hh (S Y : N.P) : ℚ :=
  μ w fun t => if ct N Y t = 2 ∧ ct N S t = 1 ∧ np τ P t = 0 then 1 else 0
/-- triples at a part that avoid `P` -/
noncomputable def ff (S : N.P) : ℚ := μ w fun t => if np τ P t = 0 then ct N S t else 0
/-- what the hosts pay in addition -/
noncomputable def XX (Y : N.P) : ℚ := ∑ S ∈ Fr N P, bb N w n S / ff N w P S * hh N w P S Y
/-- what a part has after the payments of weight one -/
noncomputable def LL (Y : N.P) : ℚ := n * (sz N Y - 2) + gg N w Y - qq N w Y
end

section
variable (H : Sys τ w n m P) (N : Normal τ)
include H

omit H in
variable {N} in
lemma mem_Sp {Y : N.P} : Y ∈ Sp N P ↔ ∃ x ∈ P, N.π x = Y := mem_image

omit H in
variable {N} in
lemma PY_P {Y : N.P} (h : Y ∉ Sp N P) : Disjoint (PY N Y) P :=
  disjoint_left.2 fun x hx hxP => h (mem_Sp.2 ⟨x, hxP, (mem_PY N).1 hx⟩)

lemma ct_sum_le (S : Finset N.P) (t : T) : ∑ Y ∈ S, ct N Y t ≤ 3 := by
  simp only [ct_eq]
  rw [← np_biUnion S (PY N) fun i _ j _ h => PY_disj N h]
  exact H.np_le _ t

lemma ct_pair {Y Y' : N.P} (h : Y ≠ Y') (t : T) : ct N Y t + ct N Y' t ≤ 3 := by
  have := ct_sum_le H N {Y, Y'} t
  rwa [sum_pair h] at this

/-- the block of a three-part triple -/
lemma exists_big {t : T} (h : (im N t).card = 3) : ∃ B ∈ big N, In3 N B t := by
  obtain ⟨B, hB, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
  exact ⟨B, mem_filter.2 ⟨hB, h.symm.le.trans (card_le_card hs)⟩, h, hs⟩

omit H in
variable {N} in
/-- two blocks have at most one part in common -/
lemma big_eq {B C : Finset N.P} (hB : B ∈ big N) (hC : C ∈ big N) {Y Y' : N.P} (hne : Y ≠ Y')
    (h1 : Y ∈ B) (h2 : Y' ∈ B) (h3 : Y ∈ C) (h4 : Y' ∈ C) : B = C := by
  by_contra h
  have h6 := N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 h
  exact hne (card_le_one.1 h6 _ (mem_inter.2 ⟨h1, h3⟩) _ (mem_inter.2 ⟨h2, h4⟩))

omit H in
variable {N} in
lemma In3_unique {B C : Finset N.P} {t : T} (hB : B ∈ big N) (hC : C ∈ big N) (h : In3 N B t)
    (h' : In3 N C t) : B = C := by
  obtain ⟨Y, hY, Y', hY', hne⟩ := one_lt_card.1 (by rw [h.1]; norm_num : 1 < (im N t).card)
  exact big_eq hB hC hne (h.2 hY) (h.2 hY') (h'.2 hY) (h'.2 hY')

lemma sum_In3 (f : T → ℕ) (t : T) :
    ∑ B ∈ big N, (if In3 N B t then f t else 0) = if (im N t).card = 3 then f t else 0 := by
  split_ifs with h
  · obtain ⟨B, hB, hb⟩ := exists_big H N h
    rw [sum_eq_single_of_mem B hB, ite_eq_left hb]
    exact fun C hC hne => ite_eq_right fun hc => hne (In3_unique hC hB hc hb)
  · exact sum_eq_zero fun B _ => ite_eq_right fun h' => h h'.1

/-- the shapes of a triple at a part -/
lemma shape (Y : N.P) (t : T) : ct N Y t = 0 ∨ (ct N Y t = 1 ∧ ((im N t).card = 2 ∨ (im N t).card = 3)) ∨
    (ct N Y t = 2 ∧ (im N t).card = 2) ∨ (ct N Y t = 3 ∧ (im N t).card = 1) := by
  by_cases hY : Y ∈ im N t
  swap
  · exact Or.inl (ct_zero N hY)
  have h2 := (ct_pos N).2 hY
  have h3 := ct_le H.card3 N Y t
  have h4 := ct_add H.card3 N hY
  rcases (by omega : ct N Y t = 1 ∨ ct N Y t = 2 ∨ ct N Y t = 3) with h | h | h
  · have h7 := card_pos.2 ⟨Y, hY⟩
    have : (im N t).card ≠ 1 := by
      intro h8
      obtain ⟨Z, hZ⟩ := card_eq_one.1 h8
      have h9 := sum_ct H.card3 N t
      rw [hZ, mem_singleton] at hY
      rw [hZ, sum_singleton, ← hY, h] at h9
      omega
    omega
  · have := ct_two H.card3 N h; omega
  · have := ct_three H.card3 N h; rw [this]; simp [h]

lemma qq_nonneg (Y : N.P) : 0 ≤ qq N w Y := μ_nonneg H.wpos
lemma q2_nonneg (Y : N.P) : 0 ≤ q2 N w P Y := μ_nonneg H.wpos
lemma gg_nonneg (Y : N.P) : 0 ≤ gg N w Y := μ_nonneg H.wpos
lemma tt_nonneg (B : Finset N.P) (Y : N.P) : 0 ≤ tt N w B Y := μ_nonneg H.wpos
lemma uu_nonneg (B : Finset N.P) (Y : N.P) : 0 ≤ uu N w P B Y := μ_nonneg H.wpos
lemma hh_nonneg (S Y : N.P) : 0 ≤ hh N w P S Y := μ_nonneg H.wpos

omit H in
/-- a part that is in no block has no three-part triples -/
lemma tt_zero {B : Finset N.P} {Y : N.P} (h : Y ∉ B) : tt N w B Y = 0 := by
  rw [tt, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
  intro t _
  split_ifs with h'
  · exact ct_zero N fun h3 => h (h'.2 h3)
  · rfl

omit H in
lemma np_le_ct (Y : N.P) (t : T) : np τ (PY N Y \ P) t ≤ ct N Y t := by
  rw [ct_eq]; exact np_mono sdiff_subset t

lemma uu_zero {B : Finset N.P} {Y : N.P} (h : Y ∉ B) : uu N w P B Y = 0 := by
  refine le_antisymm ?_ (uu_nonneg H N B Y)
  rw [← tt_zero (w := w) N h]
  exact μ_le H.wpos fun t => by have := np_le_ct (P := P) N Y t; split_ifs <;> omega

omit H in
/-- a sum over the blocks at a part -/
lemma sum_at {Y : N.P} {f : Finset N.P → ℚ} (h : ∀ B, Y ∉ B → f B = 0) :
    ∑ B ∈ big N, f B = ∑ B ∈ (big N).filter (fun B => Y ∈ B), f B := by
  rw [sum_filter]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h'
  · rfl
  · exact h B h'

/-- the incidences of an ordinary part -/
lemma part_le {Y : N.P} (hY : Y ∉ Sp N P) : 2 * qq N w Y + ∑ B ∈ big N, tt N w B Y ≤ n * sz N Y := by
  have h1 : ∑ x ∈ PY N Y, dg τ w x ≤ n * sz N Y := by
    rw [← card_PY, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => H.deg_le x (disjoint_left.1 (PY_P hY) hx)
  refine le_trans ?_ h1
  rw [Sys.sum_dg]
  simp only [tt]
  rw [← μ_sum, qq, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  rw [sum_In3 H N (fun t => ct N Y t), ← ct_eq]
  have := shape H N Y t
  split_ifs <;> omega

/-- a part of one point -/
lemma part_one {Y : N.P} (h : sz N Y = 1) : gg N w Y + ∑ B ∈ big N, tt N w B Y = n - bb N w n Y ∧ qq N w Y = 0 := by
  have h2 : bb N w n Y = n - ∑ x ∈ PY N Y, dg τ w x := by
    rw [bb, sum_sub_distrib, sum_const, card_PY, h, one_smul]
  constructor
  · rw [h2, sub_sub_cancel, Sys.sum_dg]
    simp only [tt]
    rw [← μ_sum, gg, ← μ_add]
    refine μ_congr fun t => ?_
    rw [sum_In3 H N (fun t => ct N Y t), ← ct_eq]
    have := shape H N Y t
    have := ct_le_sz N Y t
    split_ifs <;> omega
  · rw [qq, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
    exact fun t _ => ite_eq_right fun h' => by have := ct_le_sz N Y t; omega

/-- pairs of points of a part -/
lemma qq_le {Y : N.P} (hY : Y ∉ Sp N P) : 2 * qq N w Y ≤ sz N Y * (sz N Y - 1) := by
  refine le_trans ?_ (H.pairs_self (PY_P hY))
  rw [qq, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  refine μ_le H.wpos fun t => ?_
  change _ ≤ np τ (PY N Y) t * (np τ (PY N Y) t - 1)
  rw [← ct_eq]
  split_ifs with h
  · rw [h]
  · exact Nat.zero_le _

/-- every two-part triple has a host -/
lemma guests : ∑ Y, gg N w Y ≤ ∑ Y, qq N w Y := by
  simp only [gg, qq]
  rw [← μ_sum, ← μ_sum]
  refine μ_le H.wpos fun t => ?_
  rw [← card_filter, ← card_filter]
  by_cases h : ∃ Y, ct N Y t = 1 ∧ (im N t).card = 2
  swap
  · rw [filter_eq_empty_iff.2 fun Y _ h' => h ⟨Y, h'⟩]; exact Nat.zero_le _
  obtain ⟨A, h1, h2⟩ := h
  have hA : A ∈ im N t := (ct_pos N).1 (by omega)
  obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < (im N t).card) A
  have he : im N t = {A, B} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · rw [h2, card_pair hne.symm]
  have h3 := sum_ct H.card3 N t
  rw [he, sum_pair hne.symm, h1] at h3
  calc _ ≤ ({A} : Finset N.P).card := card_le_card fun Y hY => by
        obtain ⟨-, hY, -⟩ := mem_filter.1 hY
        have := (ct_pos N).1 (by omega : 0 < ct N Y t)
        rw [he, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact mem_singleton_self _
        · omega
    _ = ({B} : Finset N.P).card := by simp
    _ ≤ _ := card_le_card fun Y hY => by
        rw [mem_singleton] at hY; subst hY
        exact mem_filter.2 ⟨mem_univ _, by omega⟩

/-- the count of the normal form -/
lemma base : 3 * n + ∑ Y, LL N w n Y + n * ∑ B ∈ big N, (wt B.card : ℚ) ≤ 0 := by
  have h1 := guests H N
  have h4 : ((Fintype.card V : ℕ) : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * (Fintype.card N.P : ℕ) := by
    have a1 := N.count
    have a2 : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (Nat.add_le_add_left a2 _).trans a1
  have h5 : ∑ Y : N.P, ((sz N Y : ℚ) - 2) = (Fintype.card V : ℕ) - 2 * (Fintype.card N.P : ℕ) := by
    rw [sum_sub_distrib, ← sum_sz N]
    simp; ring
  simp only [LL]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, h5]
  have h7 := mul_le_mul_of_nonneg_left h4 (by linarith [H.hn] : 0 ≤ n)
  linarith

/-! ### The points in no block -/

omit H in
lemma mem_Fr {Y : N.P} : Y ∈ Fr N P ↔ Y ∉ Sp N P ∧ sz N Y = 1 ∧ ∀ B ∈ big N, Y ∉ B := by simp [Fr]

lemma bb_nonneg {Y : N.P} (hY : Y ∉ Sp N P) : 0 ≤ bb N w n Y := sum_nonneg fun x hx =>
  sub_nonneg.2 (H.deg_le x (disjoint_left.1 (PY_P hY) hx))

/-- the pay per triple is at most `m/(2n - m)` -/
lemma rate {S : N.P} (hS : S ∈ Fr N P) : 0 < ff N w P S ∧ 0 ≤ bb N w n S ∧
    bb N w n S / ff N w P S ≤ m / (2 * n - m) := by
  obtain ⟨h1, h2, -⟩ := (mem_Fr N).1 hS
  obtain ⟨x, hx, hY⟩ := FaceAny.single N h2
  have hxP : x ∉ P := disjoint_left.1 (PY_P h1) ((mem_PY N).2 hx)
  have e1 : bb N w n S = n - dg τ w x := by rw [bb, hY, sum_singleton]
  have e2 : ff N w P S + zt τ w P x = dg τ w x := by
    rw [ff, zt, dg, ← μ_add]
    refine μ_congr fun t => ?_
    rw [ct_eq, hY, FaceAny.np_single]
    by_cases h : x ∈ τ t <;> rcases Nat.eq_zero_or_pos (np τ P t) with h' | h' <;> simp [h, h', Nat.pos_iff_ne_zero.1]
  have h3 := H.deg_ge x hxP
  have h4 := H.deg_le x hxP
  have h5 : 0 ≤ zt τ w P x := μ_nonneg H.wpos
  have h6 := H.hm; have h7 := H.m0; have h8 := H.hn
  have h9 : 0 < ff N w P S := by linarith
  refine ⟨h9, by linarith, ?_⟩
  rw [div_le_div_iff₀ h9 (by linarith), e1]
  nlinarith

lemma XX_nonneg (Y : N.P) : 0 ≤ XX N w n P Y := sum_nonneg fun S hS => by
  obtain ⟨h1, h2, -⟩ := rate H N hS
  exact mul_nonneg (div_nonneg h2 h1.le) (hh_nonneg H N S Y)

lemma XX_le (Y : N.P) : XX N w n P Y ≤ m / (2 * n - m) * q2 N w P Y := by
  have h1 : XX N w n P Y ≤ ∑ S ∈ Fr N P, m / (2 * n - m) * hh N w P S Y := sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_right (rate H N hS).2.2 (hh_nonneg H N S Y)
  refine h1.trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg H.m0 (by linarith [H.hm, H.hn]))
  simp only [hh]
  rw [← μ_sum, q2]
  refine μ_le H.wpos fun t => ?_
  by_cases h : ct N Y t = 2 ∧ np τ P t = 0
  swap
  · rw [sum_eq_zero fun S _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩]; exact Nat.zero_le _
  rw [ite_eq_left h]
  have h6 := ct_sum_le H N univ t
  rw [← sum_erase_add _ _ (mem_univ Y), h.1] at h6
  have h7 : ∑ S ∈ Fr N P, (if ct N Y t = 2 ∧ ct N S t = 1 ∧ np τ P t = 0 then 1 else 0) ≤
      ∑ S ∈ univ.erase Y, ct N S t := by
    rw [← sum_filter_add_sum_filter_not (Fr N P) (fun S => S = Y)]
    have : ∑ S ∈ (Fr N P).filter (fun S => S = Y),
        (if ct N Y t = 2 ∧ ct N S t = 1 ∧ np τ P t = 0 then 1 else 0) = 0 :=
      sum_eq_zero fun S hS => ite_eq_right fun h' => by
        rw [(mem_filter.1 hS).2] at h'; omega
    rw [this, zero_add]
    refine (sum_le_sum fun S _ => ?_).trans (sum_le_sum_of_subset (f := fun S => ct N S t) fun S hS =>
      mem_erase.2 ⟨(mem_filter.1 hS).2, mem_univ _⟩)
    split_ifs <;> omega
  omega

lemma LL_free {S : N.P} (hS : S ∈ Fr N P) :
    -∑ Y, bb N w n S / ff N w P S * hh N w P S Y ≤ LL N w n S := by
  obtain ⟨h1, h2, h3⟩ := (mem_Fr N).1 hS
  obtain ⟨r1, r2, -⟩ := rate H N hS
  obtain ⟨a1, a2⟩ := part_one H N (n := n) h2
  rw [sum_eq_zero fun B hB => tt_zero N (h3 B hB), add_zero] at a1
  have key : ff N w P S ≤ ∑ Y, hh N w P S Y := by
    simp only [hh]
    rw [← μ_sum, ff]
    refine μ_le H.wpos fun t => ?_
    by_cases h0 : np τ P t = 0
    swap
    · simp [h0]
    rw [ite_eq_left h0]
    have h4 := ct_le_sz N S t
    rcases shape H N S t with h | ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · omega
    · have hA : S ∈ im N t := (ct_pos N).1 (by omega)
      obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < (im N t).card) S
      have he : im N t = {S, B} := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · rw [h', card_pair hne.symm]
      have h5 := sum_ct H.card3 N t
      rw [he, sum_pair hne.symm, h] at h5
      have h6 := single_le_sum (f := fun Y => if ct N Y t = 2 ∧ ct N S t = 1 ∧ np τ P t = 0 then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ B)
      rw [ite_eq_left ⟨by omega, h, h0⟩] at h6
      omega
    · obtain ⟨B, hB, hb⟩ := exists_big H N h'
      exact absurd (hb.2 ((ct_pos N).1 (by omega))) (h3 B hB)
    · omega
    · omega
  have h5 := mul_le_mul_of_nonneg_left key (div_nonneg r2 r1.le)
  rw [div_mul_cancel₀ _ r1.ne'] at h5
  rw [← mul_sum, LL, h2, a1, a2]
  push_cast
  linarith

/-- **The account.** If each part that is not free gives `x B Y` to its blocks and lacks at most
`e Y`, then the values of the blocks have a small sum. -/
theorem account (x : Finset N.P → N.P → ℚ) (e : N.P → ℚ) (h : ∀ Y, Y ∉ Fr N P →
      ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B Y + XX N w n P Y ≤ LL N w n Y + e Y)
    (he : ∀ Y ∈ Fr N P, 0 ≤ e Y) :
    3 * n + ∑ B ∈ big N, (n * wt B.card + ∑ Y ∈ B, x B Y) ≤ ∑ Y, e Y := by
  have h1 := base H N
  have h2 : ∑ B ∈ big N, ∑ Y ∈ B, x B Y = ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B Y :=
    sum_comm' fun B Y => by simp only [mem_filter, mem_univ, and_true]
  have h0 : ∀ Y ∈ Fr N P, XX N w n P Y = 0 := fun Y hY => sum_eq_zero fun S _ => by
    rw [hh, μ, sum_eq_zero, Nat.cast_zero, mul_zero, mul_zero]
    exact fun t _ => ite_eq_right fun h => by
      have := ct_le_sz N Y t; have := ((mem_Fr N).1 hY).2.1; omega
  have h3 : ∑ Y ∈ Fr N P, -∑ Y', bb N w n Y / ff N w P Y * hh N w P Y Y' = -∑ Y, XX N w n P Y := by
    rw [sum_neg_distrib, sum_comm]; rfl
  have h4 := sum_le_sum fun S hS => LL_free H N (S := S) hS
  rw [h3] at h4
  have h5 : ∑ Y ∈ univ \ Fr N P, (∑ B ∈ (big N).filter (fun B => Y ∈ B), x B Y + XX N w n P Y) ≤
    ∑ Y ∈ univ \ Fr N P, (LL N w n Y + e Y) := sum_le_sum fun Y hY => h Y (mem_sdiff.1 hY).2
  have h6 : ∑ Y ∈ Fr N P, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B Y = 0 := sum_eq_zero fun Y hY =>
    sum_eq_zero fun B hB => absurd (mem_filter.1 hB).2 (((mem_Fr N).1 hY).2.2 B (mem_filter.1 hB).1)
  have h7 : ∑ Y ∈ Fr N P, XX N w n P Y = 0 := sum_eq_zero h0
  have h8 := sum_nonneg he
  have s : ∀ f : N.P → ℚ, ∑ Y, f Y = ∑ Y ∈ univ \ Fr N P, f Y + ∑ Y ∈ Fr N P, f Y := fun f =>
    (sum_sdiff (subset_univ _)).symm
  rw [s, h7] at h4
  rw [sum_add_distrib, sum_add_distrib] at h5
  rw [sum_add_distrib, ← mul_sum, h2, s, h6, s e]
  rw [s] at h1
  linarith

end

end FaceOverlap
