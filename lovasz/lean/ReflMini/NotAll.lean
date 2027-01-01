import ReflMini.Blocks
import ReflMini.Near

/-! Not almost all points are in the single bags of a block. -/

namespace ReflMini

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al Sh
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

/-- Lines at `p` with both other points in `X`. -/
lemma both_nX (X : Finset P) (p : P) :
    ((At tr p).filter fun t => ∀ q ∈ tr t, q ≠ p → q ∈ X).card ≤ (nX tr X p).card := by
  refine le_trans (card_le_card fun t ht => ?_) ((both_le H (nX tr X p) p).trans (card_le_card (erase_subset _ _)))
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨h1, fun q hq hne => mem_filter.2 ⟨h2 q hq hne, t, mem_At.1 h1, hq, hne⟩⟩

/-- The unusable lines at a point that is not in `C`. -/
lemma un_ovr {p : P} (h : p ∉ C) : un tr bag p ≤ ovr tr bag p + 2 := by
  have h1 := mates_le H p
  have hJ := H.cJ
  have hL := H.ok.nums
  have hc : (fb bag (bag p)).card ≤ 2 := by
    rcases H.ty (bag p) with e | h' | h' | h' | h'
    · refine absurd ?_ h
      rw [← H.fC]; exact mem_fb.2 e
    · obtain ⟨y, x, x', y0, y1, -⟩ := h'
      have : 0 < (M₀ ∩ M₁).card := card_pos.2 ⟨y, mem_inter.2 ⟨y0, y1⟩⟩
      omega
    · rw [h'.card.1]
    · rw [h'.card.1]
    · rw [h'.card]; omega
  rw [un_eq p H.card3]
  omega

/-- The unusable lines at points that are not in `C`. -/
lemma sum_un {Z : Finset P} (hZ : ∀ z ∈ Z, z ∉ C) : ∑ z ∈ Z, un tr bag z ≤ m + 9 + 2 * Z.card := by
  have h1 : ∑ z ∈ Z, ovr tr bag z ≤ ∑ z ∈ Cᶜ, ovr tr bag z :=
    sum_le_sum_of_subset fun z hz => mem_compl.2 (hZ z hz)
  have h2 := H.tot
  have h3 := H.cM
  have hL := H.ok.nums
  have h5 := sum_le_sum fun z hz => un_ovr H (hZ z hz)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h5
  omega

/-- The unusable lines at the other points of `C`. -/
lemma un_mid {p : P} (h : p ∈ C) (h0 : p ≠ P₀) (h1 : p ≠ P₁) : un tr bag p + 2 ≤ 2 * C.card + 4 := by
  have hb : bag p = bag P₀ := by rw [← H.fC] at h; exact mem_fb.1 h
  have k1 := mates_le H p
  rw [hb, H.fC] at k1
  have k2 : ovr tr bag p ≤ lnk tr (M₀ ∪ M₁) p := by
    refine card_le_card fun t ht => ?_
    obtain ⟨t1, q, hq, q', hq', hne, e1, e2⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨t1, q, hq, fun e => e2 (by rw [e]), ?_⟩
    have hqb : q ∈ fb bag (bag q) := mem_fb.2 rfl
    have hqb' : q' ∈ fb bag (bag q) := mem_fb.2 e1.symm
    rcases H.ty (bag q) with e | ⟨y, x, x', a1, a2, a3, -, a5, -, e⟩ | ⟨x, x', -, a1, -, a2, -, e, -⟩ |
      ⟨x, x', -, a1, -, a2, -, e, -⟩ | ⟨x, -, -, e⟩
    · exact absurd (e.trans hb.symm) e2
    · rw [e, mem_insert, mem_insert, mem_singleton] at hqb
      rcases hqb with h | h | h <;> rw [h]
      exacts [mem_union_left _ a1, mem_union_left _ a3, mem_union_right _ a5]
    · rw [e, mem_insert, mem_singleton] at hqb
      rcases hqb with h | h <;> rw [h]
      exacts [mem_union_left _ a1, mem_union_left _ a2]
    · rw [e, mem_insert, mem_singleton] at hqb
      rcases hqb with h | h <;> rw [h]
      exacts [mem_union_right _ a1, mem_union_right _ a2]
    · rw [e, mem_singleton] at hqb hqb'
      exact absurd (hqb.trans hqb'.symm) hne
  have k3 := H.low p h h0 h1
  have hL := H.ok.nums
  have hc : 1 ≤ C.card := card_pos.2 ⟨_, h⟩
  rw [un_eq p H.card3]
  omega

/-- The points of a part. -/
lemma pts_sz (Y : N.P) : (pts N Y).card ≤ 2 * sz N Y + 2 * cn N L M₀ M₁ P₀ Y 0 := by
  have h1 := (sizes H N Y).1
  have h2 := sz_eq H N Y
  rw [Fin.sum_univ_five] at h2
  have h3 : (pts N Y).card ≤ 2 * cn N L M₀ M₁ P₀ Y 2 + 2 * cn N L M₀ M₁ P₀ Y 3 +
      3 * cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 4 + 4 * cn N L M₀ M₁ P₀ Y 0 := by exact_mod_cast h1
  have := cn1 H N Y
  have := H.ok.nums
  omega

/-- The parts that are not in a block. -/
lemma out_parts {B : Finset N.P} (hB : B ∈ N.𝓑) :
    ∑ Z ∈ B, (sz N Z - 1) + 1 ≤ (univ.filter fun Z => Z ∉ B).card := by
  have h1 : Fintype.card N.P = B.card + (univ.filter fun Z => Z ∉ B).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset N.P)) fun Z => Z ∈ B
    rw [filter_mem_eq_inter, univ_inter] at this
    rw [← card_univ]; exact this.symm
  have h2 : Fintype.card V = ∑ Z, sz N Z := by rw [sum_sz N]
  have h3 : B.card + ∑ Z ∈ B, (sz N Z - 1) = ∑ Z ∈ B, sz N Z := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun Z _ => by have := sz_pos N Z; omega
  have h4 : (univ.filter fun Z => Z ∉ B).card ≤ ∑ Z ∈ univ.filter (fun Z => Z ∉ B), sz N Z := by
    rw [card_eq_sum_ones]; exact sum_le_sum fun Z _ => sz_pos N Z
  have h5 : ∑ Z ∈ B, sz N Z + ∑ Z ∈ univ.filter (fun Z => Z ∉ B), sz N Z = ∑ Z, sz N Z := by
    rw [← sum_filter_add_sum_filter_not univ (fun Z => Z ∈ B)]
    congr 2; ext; simp
  have h6 : wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
    single_le_sum (f := fun B : Finset N.P => wt B.card) (fun _ _ => Nat.zero_le _) hB
  have h7 := N.count
  have h8 : B.card ≤ wt B.card + 2 := by unfold wt; omega
  omega

/-- The sizes of the bags. -/
lemma fb_two (v : V) : 1 ≤ (fb bag v).card ∧ (v ≠ bag P₀ → (fb bag v).card ≤ 2) := by
  refine ⟨(fb_card H v).2, fun h0 => ?_⟩
  have hL := H.ok.nums
  rcases H.ty v with h | h | h | h | h
  · exact absurd h h0
  · obtain ⟨y, x, x', y0, y1, -⟩ := h
    have : 0 < (M₀ ∩ M₁).card := card_pos.2 ⟨y, mem_inter.2 ⟨y0, y1⟩⟩
    have := H.cJ
    omega
  · rw [h.card.1]
  · rw [h.card.1]
  · rw [h.card]; omega

/-- The neighbours of the points of a part with more bags. -/
lemma nX_part (Z : N.P) (S : Finset P) :
    ∑ u ∈ pts N Z, (nX tr S u).card ≤ (sz N Z + cn N L M₀ M₁ P₀ Z 0) * (S.card + L) := by
  have h1 := sum_ki_le (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Z
    (fun v => ∑ p ∈ fb bag v, ((nX tr S p).card : ℚ))
    ![2 * (S.card + L), S.card + L, S.card + L, S.card + L, S.card + L] (by
    intro v _
    by_cases h : kd tr bag L M₀ M₁ P₀ v = 0
    · rw [h]
      simp only [Matrix.cons_val]
      have e : fb bag v = C := by rw [kd_zero h, H.fC]
      rw [e]; exact_mod_cast nX_C H S
    · have h2 := nX_bag H h S
      have h6 : (![2 * (S.card + L), S.card + L, S.card + L, S.card + L, S.card + L] : Fin 5 → ℚ)
          (kd tr bag L M₀ M₁ P₀ v) = S.card + L := by
        generalize kd tr bag L M₀ M₁ P₀ v = i at h
        fin_cases i
        · exact absurd rfl h
        all_goals rfl
      rw [h6]; exact_mod_cast h2)
  rw [← sum_pts N Z] at h1
  have h2 := sz_eq H N Z
  have h3 : (sz N Z : ℚ) = ∑ i, (cn N L M₀ M₁ P₀ Z i : ℚ) := by exact_mod_cast h2
  rw [Fin.sum_univ_five] at h1 h3
  simp only [Matrix.cons_val] at h1
  have h4 : (∑ u ∈ pts N Z, ((nX tr S u).card : ℚ)) ≤ (sz N Z + cn N L M₀ M₁ P₀ Z 0) * (S.card + L) := by
    rw [h3]; linarith
  exact_mod_cast h4

/-- **Not almost all points are in the single bags of a block.** -/
lemma outside {B S : Finset N.P} (hB : B ∈ N.𝓑) (hSB : S ⊆ B)
    (hS : ∀ Y ∈ S, sz N Y = 1) (hS' : ∀ Y ∈ B, sz N Y = 1 → Y ∈ S) {Y Q : Finset P}
    (hQ : Q = univ.filter fun p => pa N p ∉ B) (hY : Y = univ.filter fun p => pa N p ∈ B ∧ pa N p ∉ S)
    (hc : (25 ≤ m ∧ Y.card + Q.card ≤ 15) ∨ (m = 23 ∧ Y.card + Q.card ≤ 12) ∨ (m = 23 ∧ Y.card ≤ 8 ∧ Q.card ≤ 5) ∨
      (m = 23 ∧ Y.card ≤ 8 ∧ Q.card ≤ 7 ∧ pa N P₀ ∈ B) ∨
      (m = 23 ∧ Y.card ≤ 10 ∧ Q.card ≤ 6 ∧ pa N P₀ ∈ B ∧
        ∑ Z ∈ B \ S, (sz N Z + cn N L M₀ M₁ P₀ Z 0) ≤ 5)) : False := by
  have hnum := H.ok.nums
  obtain ⟨m1, -, hL2, hL2', -⟩ := hnum
  have memQ : ∀ {p}, p ∈ Q ↔ pa N p ∉ B := by simp [hQ]
  have memY : ∀ {p}, p ∈ Y ↔ pa N p ∈ B ∧ pa N p ∉ S := by simp [hY]
  have hdisj : Disjoint Y Q := by
    rw [disjoint_left]; exact fun p h h' => memQ.1 h' (memY.1 h).1
  have h5 : ∀ (t : T) (hu : Us tr bag t), ∀ r ∈ tr t, pa N r ∈ im N (⟨t, hu⟩ : TU tr bag) := fun t hu r hr => by
    rw [im_eq]; exact mem_image_of_mem _ hr
  have hin : ∀ {t : T} (_ : Us tr bag t) {p q q' : P}, p ∈ tr t → q ∈ tr t → q' ∈ tr t → q ≠ q' → pa N p ∉ B →
      pa N q ∈ S → pa N q' ∉ B := by
    intro t hu p q q' hp hq hq' hne hpB hqS hqB
    have h6 : pa N q ≠ pa N q' := fun h => hne (hu q hq q' hq' (sz_one_inj N (hS _ hqS) h.symm).symm)
    exact hpB (two_in N hB (h5 t hu q hq) (h5 t hu q' hq') h6 (hSB hqS) hqB (h5 t hu p hp))
  -- the points outside the block on usable lines with `w`
  let Z : P → Finset P := fun w => Q.filter fun z => z ≠ w ∧ ∃ t, Us tr bag t ∧ w ∈ tr t ∧ z ∈ tr t
  have hZb : ∀ w, ∀ z ∈ Z w, bag z ≠ bag w := fun w z hz => by
    obtain ⟨-, h1, t, hu, h2, h3⟩ := mem_filter.1 hz
    exact fun h => h1 (hu z h3 w h2 h)
  have hZX : ∀ w (X : Finset P), (∀ z ∈ Z w, z ∈ X) → (Z w).card ≤ (nX tr X w).card := fun w X h =>
    card_le_card fun z hz => by
      obtain ⟨-, h1, t, -, h2, h3⟩ := mem_filter.1 hz
      exact mem_nX.2 ⟨h z hz, t, h2, h3, h1⟩
  have other : ∀ w ∈ Q, m ≤ un tr bag w + 2 * (Z w).card + (nX tr Y w).card := by
    intro w hw
    have hw' := memQ.1 hw
    have e1 : (At tr w) ⊆ ((At tr w).filter fun t => ¬ Us tr bag t) ∪
        (((At tr w).filter fun t => ∃ q ∈ tr t, q ≠ w ∧ q ∈ Z w) ∪
          ((At tr w).filter fun t => ∀ q ∈ tr t, q ≠ w → q ∈ Y)) := by
      intro t ht
      have hwt := mem_At.1 ht
      by_cases hu : Us tr bag t
      swap
      · exact mem_union_left _ (mem_filter.2 ⟨ht, hu⟩)
      refine mem_union_right _ ?_
      by_cases ha : ∃ q ∈ tr t, q ≠ w ∧ pa N q ∉ B
      · obtain ⟨q, h1, h2, h3⟩ := ha
        exact mem_union_left _ (mem_filter.2 ⟨ht, q, h1, h2, mem_filter.2 ⟨memQ.2 h3, h2, t, hu, hwt, h1⟩⟩)
      · push Not at ha
        refine mem_union_right _ (mem_filter.2 ⟨ht, fun q hq hne => memY.2 ⟨ha q hq hne, fun hqS => ?_⟩⟩)
        have h4 : 0 < (((tr t).erase w).erase q).card := by
          rw [card_erase_of_mem (mem_erase.2 ⟨hne, hq⟩), card_erase_of_mem hwt, H.card3]; omega
        obtain ⟨q', hq'⟩ := card_pos.1 h4
        obtain ⟨n1, hq'⟩ := mem_erase.1 hq'
        obtain ⟨n2, hq'⟩ := mem_erase.1 hq'
        exact hin hu hwt hq hq' (Ne.symm n1) hw' hqS (ha q' hq' n2)
    have h1 := (card_le_card e1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have h2 := H.lnk_le' (Z w) w
    have h3 := both_nX H Y w
    have h4 := H.deg w
    have h6 : ((At tr w).filter fun t => ¬ Us tr bag t).card = un tr bag w := rfl
    change _ ≤ _ + (lnk tr (Z w) w + _) at h1
    rw [h4, h6] at h1
    omega
  have sY : ∀ X : Finset P, ∑ w ∈ X, (nX tr Y w).card ≤ X.card * Y.card := fun X => by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun w _ => nX_card_le Y w
  by_cases h0 : pa N P₀ ∈ B
  · -- the bag `C` is in the block
    have hCQ : ∀ q ∈ Q, q ∉ C := fun q hq h => memQ.1 hq (by
      rw [← H.fC] at h; rw [pa, mem_fb.1 h]; exact h0)
    have s1 : Q.card * m ≤ ∑ w ∈ Q, un tr bag w + 2 * ∑ w ∈ Q, (nX tr Q w).card + ∑ w ∈ Q, (nX tr Y w).card := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun w hw => ?_
      have := other w hw
      have := hZX w Q fun z hz => (mem_filter.1 hz).1
      omega
    -- the bags outside the block
    set VB := univ.filter fun v => N.π v ∉ B with hVB
    have fib : ∀ f : P → ℕ, ∑ p ∈ Q, f p = ∑ v ∈ VB, ∑ p ∈ fb bag v, f p := fun f => by
      rw [← sum_fiberwise_of_maps_to (g := bag) (t := VB) fun p hp => mem_filter.2 ⟨mem_univ _, memQ.1 hp⟩]
      refine sum_congr rfl fun v hv => sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_fb]
      exact ⟨fun h => h.2, fun h => ⟨memQ.2 (by rw [pa, h]; exact (mem_filter.1 hv).2), h⟩⟩
    have vC : ∀ v ∈ VB, 1 ≤ (fb bag v).card ∧ (fb bag v).card ≤ 2 := fun v hv =>
      ⟨(fb_two H v).1, (fb_two H v).2 fun h => (mem_filter.1 hv).2 (by rw [h]; exact h0)⟩
    have n1 : Q.card = ∑ v ∈ VB, (fb bag v).card := by
      have := fib fun _ => 1
      simpa only [← card_eq_sum_ones] using this
    have n2 : VB.card ≤ Q.card := by
      rw [n1, card_eq_sum_ones]; exact sum_le_sum fun v hv => (vC v hv).1
    have n3 : Q.card ≤ 2 * VB.card := by
      rw [n1, mul_comm, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun v hv => (vC v hv).2
    have n4 : ∑ p ∈ Q, mates tr bag p + 4 * VB.card ≤ 4 * Q.card := by
      rw [fib, n1, mul_sum, mul_comm 4, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun v hv => ?_
      have h1 := vC v hv
      have h2 : ∑ p ∈ fb bag v, mates tr bag p ≤ (fb bag v).card * (2 * ((fb bag v).card - 1)) := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun p hp => by have := mates_le H p; rwa [mem_fb.1 hp] at this
      rcases (by omega : (fb bag v).card = 1 ∨ (fb bag v).card = 2) with h | h <;> rw [h] at h2 ⊢ <;> omega
    have s2 : ∑ p ∈ Q, un tr bag p ≤ m + 9 + ∑ p ∈ Q, mates tr bag p := by
      have h1 : ∑ z ∈ Q, ovr tr bag z ≤ ∑ z ∈ Cᶜ, ovr tr bag z :=
        sum_le_sum_of_subset fun z hz => mem_compl.2 (hCQ z hz)
      have h2 := H.tot
      have h3 := H.cM
      rw [sum_congr rfl fun p _ => un_eq p H.card3, sum_add_distrib]
      omega
    have s3 := nX_sum H Q
    have s4 := sY Q
    -- the parts outside the block
    have u1 := out_parts H N hB
    have u2 : (univ.filter fun Z => Z ∉ B).card ≤ VB.card := by
      refine (card_le_card fun Z hZ => ?_).trans (card_image_le (f := N.π))
      obtain ⟨v, rfl⟩ := N.surj Z
      exact mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hZ).2⟩, rfl⟩
    have eY : ∀ f : P → ℕ, ∑ p ∈ Y, f p = ∑ Z ∈ B \ S, ∑ p ∈ pts N Z, f p := fun f => by
      rw [← sum_fiberwise_of_maps_to (g := pa N) (t := B \ S) fun p hp => mem_sdiff.2 (memY.1 hp)]
      refine sum_congr rfl fun Z hZ => sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_pts, memY]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_sdiff.1 hZ, h⟩⟩
    have s8 : ∑ w ∈ Q, (nX tr Y w).card ≤ (∑ Z ∈ B \ S, (sz N Z + cn N L M₀ M₁ P₀ Z 0)) * (Q.card + L) := by
      rw [nX_swap, eY, sum_mul]
      exact sum_le_sum fun Z _ => nX_part H N Z Q
    have u3 : Y.card ≤ 4 * ∑ Z ∈ B, (sz N Z - 1) + 2 := by
      have e1 : Y.card = ∑ Z ∈ B \ S, (pts N Z).card := by
        have := eY fun _ => 1
        simpa only [← card_eq_sum_ones] using this
      have e2 : ∑ Z ∈ B \ S, (pts N Z).card ≤ ∑ Z ∈ B \ S, (4 * (sz N Z - 1) + 2 * cn N L M₀ M₁ P₀ Z 0) := by
        refine sum_le_sum fun Z hZ => ?_
        obtain ⟨z1, z2⟩ := mem_sdiff.1 hZ
        have := pts_sz H N Z
        have := sz_pos N Z
        have : sz N Z ≠ 1 := fun h => z2 (hS' Z z1 h)
        omega
      have e3 : ∑ Z ∈ B \ S, cn N L M₀ M₁ P₀ Z 0 ≤ 1 :=
        (sum_le_sum_of_subset (subset_univ _)).trans ((sum_cn N 0).le.trans gc0)
      have e4 : ∑ Z ∈ B \ S, (sz N Z - 1) ≤ ∑ Z ∈ B, (sz N Z - 1) := sum_le_sum_of_subset sdiff_subset
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at e2
      omega
    obtain rfl : L = 2 := by omega
    have s5 : ∑ w ∈ Q, (nX tr Q w).card ≤ Q.card * (Q.card - 1) := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun w hw => by have := nX_card_lt (tr := tr) hw; omega
    have s6 : ∑ w ∈ Q, (nX tr Q w).card = 0 ∨
        ∑ w ∈ Q, (nX tr Y w).card ≤ Y.card + 2 + (Q.card - 2) * Y.card := by
      by_contra h
      push Not at h
      obtain ⟨w, hw, h1⟩ := exists_ne_zero_of_sum_ne_zero h.1
      obtain ⟨z, hz⟩ := card_pos.1 (Nat.pos_of_ne_zero h1)
      obtain ⟨hzQ, t, t1, t2, t3⟩ := mem_nX.1 hz
      have hz' : z ∈ Q.erase w := mem_erase.2 ⟨t3, hzQ⟩
      have h2 := nX_two H t1 t2 t3.symm Y
      have h3 := sY ((Q.erase w).erase z)
      have h4 := h.2
      rw [← add_sum_erase _ (fun w => (nX tr Y w).card) hw, ← add_sum_erase _ (fun w => (nX tr Y w).card) hz'] at h4
      beta_reduce at h4
      rw [card_erase_of_mem hz', card_erase_of_mem hw, Nat.sub_sub] at h3
      have h3 : _ ≤ (Q.card - 2) * Y.card := h3
      generalize (Q.card - 2) * Y.card = k at *
      omega
    have s7 : ∑ w ∈ Q, 2 * un tr bag w ≤ Q.card * (m + 8) := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun w hw => by
        have := un_off H (hCQ w hw); rw [if_pos rfl] at this; omega
    rw [← mul_sum] at s7
    have hn : Q.card ≤ 15 := by omega
    have s9 : ∑ Z ∈ B \ S, (sz N Z + cn N 2 M₀ M₁ P₀ Z 0) ≤ 5 →
        ∑ w ∈ Q, (nX tr Y w).card ≤ 5 * (Q.card + 2) := fun h => s8.trans (Nat.mul_le_mul_right _ h)
    clear s8
    simp only [h0, and_true, true_and] at hc
    generalize ∑ Z ∈ B \ S, (sz N Z + cn N 2 M₀ M₁ P₀ Z 0) = k at *
    clear_value VB
    generalize ∑ w ∈ Q, (nX tr Y w).card = a at *
    generalize ∑ w ∈ Q, (nX tr Q w).card = b at *
    generalize Q.card = n at *
    generalize Y.card = y at *
    interval_cases n <;> omega
  · -- the bag `C` is not in the block
    have hCQ : ∀ q ∈ C, q ∈ Q := fun q h => memQ.2 (by
      rw [← H.fC] at h; rw [pa, mem_fb.1 h]; exact h0)
    set R := Q \ C with hR
    have hRC : R.card + C.card = Q.card := card_sdiff_add_card_eq_card hCQ
    have hRQ : ∀ w ∈ R, w ∈ Q := fun w hw => (mem_sdiff.1 hw).1
    have oC : ∀ p ∈ C, m ≤ un tr bag p + 2 * (nX tr R p).card + (nX tr Y p).card := by
      intro p hp
      have := other p (hCQ p hp)
      have := hZX p R fun z hz => mem_sdiff.2 ⟨(mem_filter.1 hz).1, fun h => hZb p z hz (by
        rw [← H.fC] at h hp
        rw [mem_fb.1 h, mem_fb.1 hp])⟩
      omega
    have s1 : R.card * m ≤ ∑ w ∈ R, un tr bag w + 2 * ∑ w ∈ R, (nX tr R w).card +
        2 * ∑ w ∈ R, (nX tr C w).card + ∑ w ∈ R, (nX tr Y w).card := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun w hw => ?_
      have := other w (hRQ w hw)
      have := hZX w (R ∪ C) fun z hz => by
        rw [hR, sdiff_union_self_eq_union]; exact mem_union_left _ (mem_filter.1 hz).1
      have := nX_union (tr := tr) R C w
      omega
    have s2 := sum_un H (Z := R) fun z hz => (mem_sdiff.1 hz).2
    have s3 := nX_sum H R
    have s4 := sY R
    have s5 := nX_C H R
    have s5' : C.card = 2 → ∑ u ∈ C, (nX tr R u).card ≤ R.card + L := fun h2 => by
      obtain ⟨t, t0, t1⟩ := H.adj
      have e : C = {P₀, P₁} := by
        refine (eq_of_subset_of_card_le (fun p hp => ?_) (by rw [card_pair H.h01, h2])).symm
        rcases mem_insert.1 hp with rfl | hp
        · exact H.h0
        · rw [mem_singleton.1 hp]; exact H.h1
      rw [e, sum_pair H.h01]
      exact nX_two H t0 t1 H.h01 R
    rw [nX_swap R C] at s1
    have c4 := H.C4
    have c2 : 2 ≤ C.card := by
      rw [← card_pair H.h01]
      exact card_le_card fun p hp => by
        rcases mem_insert.1 hp with rfl | hp
        · exact H.h0
        · rw [mem_singleton.1 hp]; exact H.h1
    have cm := H.cM
    have k0 := oC _ H.h0
    have k1 := oC _ H.h1
    have p0 := H.pole₀
    have p1 := H.pole₁
    obtain ⟨t, t0, t1⟩ := H.adj
    have hRY : Disjoint R Y := by
      rw [disjoint_left]; exact fun p h h' => disjoint_left.1 hdisj h' (hRQ p h)
    have hRYc : (R ∪ Y).card = R.card + Y.card := card_union_of_disjoint hRY
    have dRY := fun p => nX_disj (tr := tr) hRY p
    have k2 := nX_two H t0 t1 H.h01 R
    have k3 := nX_two H t0 t1 H.h01 (R ∪ Y)
    rw [dRY, dRY, hRYc] at k3
    have k4 : 3 ≤ C.card → 2 * m + 2 ≤ un tr bag P₀ + (2 * C.card + 4) + 2 * R.card + Y.card + 2 := by
      intro hc3
      have h1 : P₁ ∈ C.erase P₀ := mem_erase.2 ⟨H.h01.symm, H.h1⟩
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < ((C.erase P₀).erase P₁).card by
        rw [card_erase_of_mem h1, card_erase_of_mem H.h0]; omega)
      obtain ⟨x1, hx⟩ := mem_erase.1 hx
      obtain ⟨x0, hx⟩ := mem_erase.1 hx
      obtain ⟨⟨t', c0, c1⟩, t'', d0, d1⟩ := H.cn x hx x0 x1
      have g1 : P₁ ∉ R := fun h => (mem_sdiff.1 h).2 H.h1
      have g2 : P₁ ∉ R ∪ Y := fun h => (mem_union.1 h).elim g1 fun h =>
        disjoint_left.1 hdisj h (hCQ _ H.h1)
      have e1 := nX_two' H c0 c1 x0.symm g1 t0 t1 H.h01.symm d1 d0 x1.symm
      have e2 := nX_two' H c0 c1 x0.symm g2 t0 t1 H.h01.symm d1 d0 x1.symm
      rw [dRY, dRY, hRYc] at e2
      have := oC x hx
      have := un_mid H hx x0 x1
      omega
    obtain rfl : L = 2 := by omega
    have hn : R.card ≤ 13 := by omega
    have heM := H.eM
    clear dRY oC
    simp only [h0, and_false, false_and, or_false] at hc
    generalize ∑ w ∈ R, (nX tr Y w).card = a at *
    generalize ∑ w ∈ R, (nX tr R w).card = b at *
    generalize R.card = n at *
    generalize Y.card = y at *
    interval_cases n <;> omega

end

end ReflMini
