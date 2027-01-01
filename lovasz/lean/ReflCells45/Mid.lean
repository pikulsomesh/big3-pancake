import ReflCells45.Blocks

/-! Not almost all points are in the single bags of a block, if `L = 4` and `m = 45`. -/

namespace ReflCells45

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

/-- The points of `X` on a line with `p`. -/
noncomputable def nX (tr : T → Finset P) (X : Finset P) (p : P) : Finset P :=
  X.filter fun x => ∃ t, p ∈ tr t ∧ x ∈ tr t ∧ x ≠ p

lemma nX_two {p q : P} {t : T} (hp : p ∈ tr t) (hq : q ∈ tr t) (hne : p ≠ q) (X : Finset P) :
    (nX tr X p).card + (nX tr X q).card ≤ X.card + L := by
  have h1 := card_union_add_card_inter (nX tr X p) (nX tr X q)
  have h2 : (nX tr X p ∪ nX tr X q).card ≤ X.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h3 : (nX tr X p ∩ nX tr X q).card ≤ L := by
    refine (card_le_card fun x hx => ?_).trans (H.co p q t hp hq hne X)
    obtain ⟨h4, h5⟩ := mem_inter.1 hx
    exact mem_filter.2 ⟨(mem_filter.1 h4).1, (mem_filter.1 h4).2, (mem_filter.1 h5).2⟩
  omega

omit H in
lemma mem_nX {X : Finset P} {p x : P} : x ∈ nX tr X p ↔ x ∈ X ∧ ∃ t, p ∈ tr t ∧ x ∈ tr t ∧ x ≠ p := by
  simp [nX]

omit H in
lemma nX_card_le (X : Finset P) (p : P) : (nX tr X p).card ≤ X.card := card_le_card (filter_subset _ _)

omit H in
lemma nX_card_lt {X : Finset P} {p : P} (h : p ∈ X) : (nX tr X p).card + 1 ≤ X.card := by
  have : nX tr X p ⊆ X.erase p := fun x hx => by
    obtain ⟨h1, t, -, -, h2⟩ := mem_nX.1 hx
    exact mem_erase.2 ⟨h2, h1⟩
  have h1 := card_le_card this
  have h2 := card_erase_add_one h
  omega

/-- **The sum of the degrees in a set.** -/
lemma nX_sum (S : Finset P) : 2 * ∑ p ∈ S, (nX tr S p).card ≤ S.card * (S.card + L) := by
  set d : P → ℕ := fun p => (nX tr S p).card with hd
  have h1 : ∑ p ∈ S, ∑ q ∈ nX tr S p, (d p + d q) ≤ (∑ p ∈ S, d p) * (S.card + L) := by
    rw [sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    obtain ⟨-, t, h1, h2, h3⟩ := mem_nX.1 hq
    exact nX_two H h1 h2 h3.symm S
  have h2 : ∑ p ∈ S, ∑ q ∈ nX tr S p, d q = ∑ p ∈ S, d p * d p := by
    have e : ∀ p ∈ S, ∑ q ∈ nX tr S p, d q = ∑ q ∈ S, if (∃ t, p ∈ tr t ∧ q ∈ tr t ∧ q ≠ p) then d q else 0 :=
      fun p _ => by rw [nX, sum_filter]
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    congr 1
    rw [hd]
    simp only [nX]
    congr 1; ext x
    simp only [mem_filter, and_congr_right_iff]
    intro _
    refine ⟨?_, ?_⟩ <;> rintro ⟨t, h1, h2, h3⟩ <;> exact ⟨t, h2, h1, h3.symm⟩
  have h3 : ∑ p ∈ S, ∑ q ∈ nX tr S p, d p = ∑ p ∈ S, d p * d p :=
    sum_congr rfl fun p _ => by rw [sum_const, smul_eq_mul]
  simp only [sum_add_distrib] at h1
  rw [h2, h3] at h1
  have h4 : (∑ p ∈ S, d p) ^ 2 ≤ S.card * ∑ p ∈ S, d p ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) d
    simpa using this
  simp only [pow_two] at h4
  set D := ∑ p ∈ S, d p
  set E := ∑ p ∈ S, d p * d p
  rcases Nat.eq_zero_or_pos D with h0 | h0
  · rw [h0]; simp
  refine Nat.le_of_mul_le_mul_left (c := D) ?_ h0
  have h5 := Nat.mul_le_mul_left S.card h1
  nlinarith

/-- Lines at `p` with both other points in `X`. -/
lemma both_nX (X : Finset P) (p : P) :
    ((At tr p).filter fun t => ∀ q ∈ tr t, q ≠ p → q ∈ X).card ≤ (nX tr X p).card := by
  refine le_trans (card_le_card fun t ht => ?_) ((both_le H (nX tr X p) p).trans (card_le_card (erase_subset _ _)))
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨h1, fun q hq hne => mem_filter.2 ⟨h2 q hq hne, t, mem_At.1 h1, hq, hne⟩⟩

/-- Some points near `w`: a star. `z` runs through points on lines with `w`. -/
lemma star {X Z : Finset P} {w : P} (hlow : ∀ p ∈ insert w Z, m ≤ un tr bag p + lnk tr X p)
    (hZ : ∀ z ∈ Z, z ≠ w ∧ ∃ t, w ∈ tr t ∧ z ∈ tr t) :
    Z.card * (2 * m) ≤ Z.card * un tr bag w + ∑ z ∈ Z, un tr bag z + Z.card * (2 * X.card + 2 * L) := by
  have h : ∀ z ∈ Z, 2 * m ≤ un tr bag w + un tr bag z + (2 * X.card + 2 * L) := by
    intro z hz
    obtain ⟨h1, t, h2, h3⟩ := hZ z hz
    have := hlow w (mem_insert_self _ _)
    have := hlow z (mem_insert_of_mem hz)
    have := H.pr₂ w z t h2 h3 h1.symm X
    omega
  have := sum_le_sum h
  simp only [sum_const, smul_eq_mul, sum_add_distrib] at this
  linarith

/-- The unusable lines at points that are not in `C`. -/
lemma sum_un {Z : Finset P} (hZ : ∀ z ∈ Z, z ∉ C) : ∑ z ∈ Z, un tr bag z ≤ m + 2 * L + 5 + 4 * Z.card := by
  have h1 : ∑ z ∈ Z, ovr tr bag z ≤ ∑ z ∈ Cᶜ, ovr tr bag z :=
    sum_le_sum_of_subset fun z hz => mem_compl.2 (hZ z hz)
  have h2 := H.tot
  have h3 := H.cM
  have h4 : ∀ z ∈ Z, un tr bag z ≤ ovr tr bag z + 4 := by
    intro z hz
    rw [un_eq z H.card3]
    have h5 := mates_le H z
    have h6 : (fb bag (bag z)).card ≤ 3 := by
      rcases H.ty (bag z) with e | h' | h' | h' | h'
      · refine absurd ?_ (hZ z hz)
        rw [← H.fC]; exact mem_fb.2 e
      · rw [h'.card.1]
      · rw [h'.card.1]; omega
      · rw [h'.card.1]; omega
      · rw [h'.card]; omega
    omega
  have h5 := sum_le_sum h4
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h5
  omega

/-- **Not almost all points are in the single bags of a block.** -/
lemma not_all_mid {B S : Finset N.P} (hB : B ∈ N.𝓑) (hSB : S ⊆ B)
    (hS : ∀ Y ∈ S, sz N Y = 1) (hS' : ∀ Y ∈ B, sz N Y = 1 → Y ∈ S) :
    19 ≤ (univ.filter fun p => pa N p ∈ S)ᶜ.card := by
  obtain ⟨rfl, -, rfl⟩ := H.ok
  by_contra hc
  push Not at hc
  set A := univ.filter fun p => pa N p ∈ S with hA
  set Q := univ.filter fun p => pa N p ∉ B with hQ
  set Y := univ.filter fun p => pa N p ∈ B ∧ pa N p ∉ S with hY
  have memQ : ∀ {p}, p ∈ Q ↔ pa N p ∉ B := by simp [hQ]
  have memY : ∀ {p}, p ∈ Y ↔ pa N p ∈ B ∧ pa N p ∉ S := by simp [hY]
  have memA : ∀ {p}, p ∈ A ↔ pa N p ∈ S := by simp [hA]
  have hX : Y.card + Q.card ≤ Aᶜ.card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun p h => ?_) fun p h => ?_)
      · rw [mem_compl, memA]; exact (memY.1 h).2
      · rw [mem_compl, memA]; exact fun h' => memQ.1 h (hSB h')
    · rw [disjoint_left]; exact fun p h h' => memQ.1 h' (memY.1 h).1
  have h5 : ∀ (t : T) (hu : Us tr bag t), ∀ r ∈ tr t, pa N r ∈ im N (⟨t, hu⟩ : TU tr bag) := fun t hu r hr => by
    rw [im_eq]; exact mem_image_of_mem _ hr
  have hin : ∀ {t : T} (_ : Us tr bag t) {p q q' : P}, p ∈ tr t → q ∈ tr t → q' ∈ tr t → q ≠ q' → pa N p ∉ B →
      pa N q ∈ S → pa N q' ∉ B := by
    intro t hu p q q' hp hq hq' hne hpB hqS hqB
    have h6 : pa N q ≠ pa N q' := fun h => hne (hu q hq q' hq' (sz_one_inj N (hS _ hqS) h.symm).symm)
    exact hpB (two_in N hB (h5 t hu q hq) (h5 t hu q' hq') h6 (hSB hqS) hqB (h5 t hu p hp))
  -- the points outside the block on usable lines with `w`
  let Z : P → Finset P := fun w => Q.filter fun z => z ≠ w ∧ ∃ t, Us tr bag t ∧ w ∈ tr t ∧ z ∈ tr t
  have hZ : ∀ w, ∀ z ∈ Z w, z ≠ w ∧ ∃ t, w ∈ tr t ∧ z ∈ tr t := fun w z hz => by
    obtain ⟨-, h1, t, -, h2, h3⟩ := mem_filter.1 hz
    exact ⟨h1, t, h2, h3⟩
  have hZb : ∀ w, ∀ z ∈ Z w, bag z ≠ bag w := fun w z hz => by
    obtain ⟨-, h1, t, hu, h2, h3⟩ := mem_filter.1 hz
    exact fun h => h1 (hu z h3 w h2 h)
  have other : ∀ w ∈ Q, 45 ≤ un tr bag w + 2 * (Z w).card + (nX tr Y w).card := by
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
  have ZQ : ∀ w, Z w ⊆ Q := fun w => filter_subset _ _
  -- the points that are not in `C` and not in the block
  set Q' := Q \ C with hQ'
  have q3 : Q'.card + Y.card + (Q ∩ C).card ≤ 18 ∧ Q'.card ≤ 3 ∧ ((Q ∩ C).card = 0 → Q'.card ≤ 2) := by
    have e1 : Q'.card + (Q ∩ C).card = Q.card := card_sdiff_add_card_inter Q C
    have h1 := sum_un H (Z := Q') fun z hz => (mem_sdiff.1 hz).2
    have h2 : ∑ w ∈ Q', 45 ≤ ∑ w ∈ Q', (un tr bag w + (2 * (Q.card - 1) + Y.card)) := by
      refine sum_le_sum fun w hw => ?_
      have hw := (mem_sdiff.1 hw).1
      have o := other w hw
      have h3 : (Z w).card ≤ Q.card - 1 := by
        rw [← card_erase_of_mem hw]
        exact card_le_card fun z hz => mem_erase.2 ⟨(hZ w z hz).1, ZQ w hz⟩
      have h4 : (nX tr Y w).card ≤ Y.card := card_le_card (filter_subset _ _)
      omega
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h2
    have hc4 : (Q ∩ C).card ≤ 4 := (card_le_card inter_subset_right).trans H.C4
    refine ⟨by omega, ?_⟩
    by_contra h5
    replace h5 : 4 ≤ Q'.card ∨ ((Q ∩ C).card = 0 ∧ 3 ≤ Q'.card) := by omega
    have h6 : Q'.card ≤ 18 := by omega
    have h7 : 2 * (Q.card - 1) + Y.card ≤ 18 + Q.card - 2 := by omega
    have h8 := Nat.mul_le_mul_left Q'.card h7
    rw [← e1] at h8 h2
    generalize Q'.card = q at *
    generalize (Q ∩ C).card = c at *
    interval_cases q <;> omega
  obtain ⟨q3, q4, q5⟩ := q3
  by_cases h0 : pa N P₀ ∈ B
  · -- the bag `C` is in the block
    have hCQ : ∀ q ∈ Q, q ∉ C := fun q hq h => memQ.1 hq (by
      rw [← H.fC] at h; rw [pa, mem_fb.1 h]; exact h0)
    have eQ : Q' = Q := by rw [hQ', Finset.sdiff_eq_self_iff_disjoint, disjoint_left]; exact hCQ
    have uw : ∀ w ∈ Q, 2 * un tr bag w ≤ 45 + 18 := fun w hw => by
      have := un_off H (hCQ w hw); split_ifs at this <;> omega
    have h1 : Fintype.card N.P = B.card + (univ.filter fun Z => Z ∉ B).card := by
      have := card_filter_add_card_filter_not (s := (univ : Finset N.P)) fun Z => Z ∈ B
      rw [filter_mem_eq_inter, univ_inter] at this
      rw [← card_univ]; exact this.symm
    have h2 : Fintype.card V = ∑ Z, sz N Z := by rw [sum_sz N]
    have h4 : (univ.filter fun Z => Z ∉ B).card ≤ ∑ Z ∈ univ.filter (fun Z => Z ∉ B), sz N Z := by
      rw [card_eq_sum_ones]; exact sum_le_sum fun Z _ => sz_pos N Z
    have h5 : ∑ Z ∈ B, sz N Z + ∑ Z ∈ univ.filter (fun Z => Z ∉ B), sz N Z = ∑ Z, sz N Z := by
      rw [← sum_filter_add_sum_filter_not univ (fun Z => Z ∈ B)]
      congr 2; ext; simp
    have h6 : wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      single_le_sum (f := fun B : Finset N.P => wt B.card) (fun _ _ => Nat.zero_le _) hB
    have h7 := N.count
    have h8 : B.card ≤ wt B.card + 2 := by unfold wt; omega
    have hout : (univ.filter fun Z => Z ∉ B).card ≤ Q.card := by
      refine (card_le_card fun Z hZ => ?_).trans (card_image_le (f := pa N))
      obtain ⟨v, rfl⟩ := N.surj Z
      obtain ⟨p, hp⟩ := card_pos.1 (fb_card H v).2
      refine mem_image.2 ⟨p, memQ.2 ?_, by rw [pa, mem_fb.1 hp]⟩
      rw [pa, mem_fb.1 hp]; exact (mem_filter.1 hZ).2
    have h3 : B.card ≤ ∑ Z ∈ B, sz N Z := by
      rw [card_eq_sum_ones]; exact sum_le_sum fun Z _ => sz_pos N Z
    -- the parts of `Y`
    have hYc : Y.card ≤ 7 ∨ B.card + 2 ≤ ∑ Z ∈ B, sz N Z := by
      by_contra hcon
      push Not at hcon
      obtain ⟨c1, c2⟩ := hcon
      obtain ⟨y, hy⟩ := card_pos.1 (show 0 < Y.card by omega)
      have hyB := (memY.1 hy).1
      have g6 : sz N (pa N y) ≠ 1 := fun h => (memY.1 hy).2 (hS' _ hyB h)
      have g5 := sz_pos N (pa N y)
      rw [← add_sum_erase _ _ hyB, ← card_erase_add_one hyB] at c2
      have g7 : ∀ Z ∈ B.erase (pa N y), sz N Z = 1 := by
        intro Z hZ
        have g8 : ((B.erase (pa N y)).erase Z).card ≤ ∑ Z ∈ (B.erase (pa N y)).erase Z, sz N Z := by
          rw [card_eq_sum_ones]; exact sum_le_sum fun Z _ => sz_pos N Z
        have g9 := sz_pos N Z
        rw [← add_sum_erase _ _ hZ, ← card_erase_add_one hZ] at c2
        omega
      have g8 : (B.erase (pa N y)).card ≤ ∑ Z ∈ B.erase (pa N y), sz N Z := by
        rw [card_eq_sum_ones]; exact sum_le_sum fun Z _ => sz_pos N Z
      have g9 : Y ⊆ pts N (pa N y) := by
        intro z hz
        rw [mem_pts]
        by_contra hne
        exact (memY.1 hz).2 (hS' _ (memY.1 hz).1 (g7 _ (mem_erase.2 ⟨hne, (memY.1 hz).1⟩)))
      have g10 : sz N (pa N y) = 2 := by omega
      have k1 := two_pts H N _ g10
      have k2 := cn0 H N (pa N y)
      have k4 := sz_eq H N (pa N y)
      rw [g10, Fin.sum_univ_five] at k4
      have := card_le_card g9
      omega
    have hY0 : Y.Nonempty → B.card + 1 ≤ ∑ Z ∈ B, sz N Z := by
      rintro ⟨y, hy⟩
      have hyB := (memY.1 hy).1
      rw [← add_sum_erase _ _ hyB, ← card_erase_add_one hyB]
      have h4 : (B.erase (pa N y)).card ≤ ∑ Z ∈ B.erase (pa N y), sz N Z := by
        rw [card_eq_sum_ones]; exact sum_le_sum fun Z _ => sz_pos N Z
      have h5 := sz_pos N (pa N y)
      have h6 : sz N (pa N y) ≠ 1 := fun h => (memY.1 hy).2 (hS' _ hyB h)
      omega
    -- a point that is not in the block
    obtain ⟨w, hw⟩ : Q.Nonempty := card_pos.1 (by omega)
    have o1 := other w hw
    have u1 := uw w hw
    have y1 : (nX tr Y w).card ≤ Y.card := card_le_card (filter_subset _ _)
    have z1 : (Z w).card + 1 ≤ Q.card := by
      have := card_erase_add_one hw
      have := card_le_card (show Z w ⊆ Q.erase w from fun z hz => mem_erase.2 ⟨(hZ w z hz).1, ZQ w hz⟩)
      omega
    have q5 := q5 (card_eq_zero.2 (disjoint_iff_inter_eq_empty.1 (disjoint_left.2 hCQ)))
    rw [eQ] at q3 q4 q5
    rcases Y.eq_empty_or_nonempty with e | e
    · have := card_eq_zero.2 e
      omega
    · have := hY0 e
      omega
  · -- the bag `C` is not in the block
    have hCQ : ∀ q ∈ C, q ∈ Q := fun q h => memQ.2 (by
      rw [← H.fC] at h; rw [pa, mem_fb.1 h]; exact h0)
    have hcM := H.cM
    have heM := H.eM
    have hC4 := H.C4
    have hCc : (Q ∩ C).card = C.card := by rw [inter_eq_right.2 hCQ]
    have zz : ∀ p ∈ C, (Z p).card ≤ Q'.card := fun p hp => card_le_card fun z hz =>
      mem_sdiff.2 ⟨ZQ p hz, fun h => hZb p z hz (by
        rw [← H.fC] at h hp
        rw [mem_fb.1 h, mem_fb.1 hp])⟩
    have p0 := H.pole₀
    have p1 := H.pole₁
    have a0 := zz _ H.h0
    have a1 := zz _ H.h1
    have o0 := other _ (hCQ _ H.h0)
    have o1 := other _ (hCQ _ H.h1)
    obtain ⟨t, t0, t1⟩ := H.adj
    have n2 := nX_two H t0 t1 H.h01 Y
    omega

end

end ReflCells45
