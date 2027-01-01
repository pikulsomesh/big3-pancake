import ReflTiny.Blocks

/-! Not almost all points are in the single bags of a block, if `L = 4` and `51 ≤ m ≤ 58`. -/

namespace ReflTiny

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
lemma not_all_mid (hL : L = 4) (m1 : 51 ≤ m) (m2 : m ≤ 58) {B S : Finset N.P} (hB : B ∈ N.𝓑) (hSB : S ⊆ B)
    (hS : ∀ Y ∈ S, sz N Y = 1) (hS' : ∀ Y ∈ B, sz N Y = 1 → Y ∈ S) :
    19 ≤ (univ.filter fun p => pa N p ∈ S)ᶜ.card := by
  subst hL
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
  have hlow : ∀ w ∈ Q, m ≤ un tr bag w + lnk tr Aᶜ w := by
    intro w hw
    have hw := memQ.1 hw
    rw [← H.deg w, un, lnk]
    refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
    by_cases hu : Us tr bag t
    · refine mem_union_right _ (mem_filter.2 ⟨ht, ?_⟩)
      have hwt := mem_At.1 ht
      have h4 : 1 < ((tr t).erase w).card := by rw [card_erase_of_mem hwt, H.card3]; omega
      obtain ⟨q, hq, q', hq', hne⟩ := one_lt_card.1 h4
      obtain ⟨hq1, hq2⟩ := mem_erase.1 hq
      obtain ⟨hq1', hq2'⟩ := mem_erase.1 hq'
      by_cases hqA : q ∈ A
      · refine ⟨q', hq2', hq1', ?_⟩
        rw [mem_compl]
        intro h
        exact hin hu hwt hq2 hq2' hne hw (mem_filter.1 hqA).2 (hSB (mem_filter.1 h).2)
      · exact ⟨q, hq2, hq1, mem_compl.2 hqA⟩
    · exact mem_union_left _ (mem_filter.2 ⟨ht, hu⟩)
  have ZQ : ∀ w, Z w ⊆ Q := fun w => filter_subset _ _
  have st : ∀ w ∈ Q, ∀ Z' ⊆ Z w, Z'.card * (2 * m) ≤ Z'.card * un tr bag w + ∑ z ∈ Z', un tr bag z +
      Z'.card * (2 * Aᶜ.card + 2 * 4) := fun w hw Z' hZ' =>
    star H (fun p hp => hlow p (by
      rcases mem_insert.1 hp with rfl | hp
      exacts [hw, ZQ w (hZ' hp)])) fun z hz => hZ w z (hZ' hz)
  by_cases h0 : pa N P₀ ∈ B
  · -- the bag `C` is in the block
    have hCQ : ∀ q ∈ Q, q ∉ C := fun q hq h => memQ.1 hq (by
      rw [← H.fC] at h; rw [pa, mem_fb.1 h]; exact h0)
    have uw : ∀ w ∈ Q, 2 * un tr bag w ≤ m + 18 := fun w hw => by
      have := un_off H (hCQ w hw); split_ifs at this <;> omega
    have z1 : ∀ w ∈ Q, (Z w).card ≤ 1 := by
      intro w hw
      by_contra h
      obtain ⟨Z', h1, h2⟩ := exists_subset_card_eq (show 2 ≤ (Z w).card by omega)
      have h3 := st w hw Z' h1
      have hwZ : w ∉ Z' := fun h => (hZ w w (h1 h)).1 rfl
      have h4 := sum_un H (Z := insert w Z') fun z hz => hCQ z (by
        rcases mem_insert.1 hz with rfl | hz
        exacts [hw, ZQ w (h1 hz)])
      rw [sum_insert hwZ, card_insert_of_notMem hwZ, h2] at h4
      rw [h2] at h3
      have := uw w hw
      omega
    -- two parts are not in the block
    have hq2 : Y.Nonempty → 2 ≤ (univ.filter fun Z => Z ∉ B).card := by
      rintro ⟨y, hy⟩
      have h1 : Fintype.card N.P = B.card + (univ.filter fun Z => Z ∉ B).card := by
        have := card_filter_add_card_filter_not (s := (univ : Finset N.P)) fun Z => Z ∈ B
        rw [filter_mem_eq_inter, univ_inter] at this
        rw [← card_univ]; exact this.symm
      have h2 : Fintype.card V = ∑ Z, sz N Z := by rw [sum_sz N]
      have h3 : B.card + 1 ≤ ∑ Z ∈ B, sz N Z := by
        have hyB := (memY.1 hy).1
        rw [← add_sum_erase _ _ hyB, ← card_erase_add_one hyB]
        have h4 : (B.erase (pa N y)).card ≤ ∑ Z ∈ B.erase (pa N y), sz N Z := by
          rw [card_eq_sum_ones]; exact sum_le_sum fun Z _ => sz_pos N Z
        have h5 := sz_pos N (pa N y)
        have h6 : sz N (pa N y) ≠ 1 := fun h => (memY.1 hy).2 (hS' _ hyB h)
        omega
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
    -- a point that is not in the block
    obtain ⟨w, hw⟩ : Q.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have hall : ∀ Z : N.P, Z ∈ B := by
        intro Z
        by_contra hZ
        obtain ⟨v, rfl⟩ := N.surj Z
        obtain ⟨p, hp⟩ := card_pos.1 (fb_card H v).2
        have : p ∈ Q := memQ.2 (by rw [pa, mem_fb.1 hp]; exact hZ)
        rw [hne] at this; simp at this
      have h1 : Fintype.card N.P ≤ B.card := card_le_card fun Y _ => hall Y
      have h2 : Fintype.card N.P ≤ Fintype.card V := Fintype.card_le_of_surjective _ N.surj
      have h3 : wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
        single_le_sum (f := fun B : Finset N.P => wt B.card) (fun _ _ => Nat.zero_le _) hB
      have h4 := N.count
      have h5 : B.card ≤ wt B.card + 2 := by unfold wt; omega
      omega
    have o1 := other w hw
    have u1 := uw w hw
    have y1 : (nX tr Y w).card ≤ Y.card := card_le_card (filter_subset _ _)
    rcases (Z w).eq_empty_or_nonempty with hz | ⟨z, hz⟩
    · rw [hz, card_empty] at o1
      have h1 := hq2 (card_pos.1 (by omega))
      have h2 : (univ.filter fun Z => Z ∉ B).card ≤ Q.card := by
        refine (card_le_card fun Z hZ => ?_).trans (card_image_le (f := pa N))
        obtain ⟨v, rfl⟩ := N.surj Z
        obtain ⟨p, hp⟩ := card_pos.1 (fb_card H v).2
        refine mem_image.2 ⟨p, memQ.2 ?_, by rw [pa, mem_fb.1 hp]⟩
        rw [pa, mem_fb.1 hp]; exact (mem_filter.1 hZ).2
      omega
    · obtain ⟨e1, t, e2, e3⟩ := hZ w z hz
      have o2 := other z (ZQ w hz)
      have u2 := uw z (ZQ w hz)
      have := z1 w hw
      have := z1 z (ZQ w hz)
      have := nX_two H e2 e3 e1.symm Y
      omega
  · -- the bag `C` is not in the block
    have hCQ : ∀ q ∈ C, q ∈ Q := fun q h => memQ.2 (by
      rw [← H.fC] at h; rw [pa, mem_fb.1 h]; exact h0)
    have q0 := hCQ _ H.h0
    have q1 := hCQ _ H.h1
    have hcM := H.cM
    have heM := H.eM
    have hC4 := H.C4
    have uu : ∀ p ∈ C, 2 * un tr bag p ≤ m + 17 → (Z p).card ≤ 3 := by
      intro p hp hu
      by_contra h
      obtain ⟨Z', h1, h2⟩ := exists_subset_card_eq (show 4 ≤ (Z p).card by omega)
      have h3 := st p (hCQ p hp) Z' h1
      have h4 := sum_un H (Z := Z') fun z hz h => hZb p z (h1 hz) (by
        rw [← H.fC] at h hp
        rw [mem_fb.1 h, mem_fb.1 hp])
      rw [h2] at h3 h4
      omega
    have p0 := H.pole₀
    have p1 := H.pole₁
    have a0 := uu _ H.h0 (by omega)
    have a1 := uu _ H.h1 (by omega)
    have o0 := other _ q0
    have o1 := other _ q1
    obtain ⟨t, t0, t1⟩ := H.adj
    have n2 := nX_two H t0 t1 H.h01 Y
    have hQ2 : 2 ≤ Q.card := by
      rw [← card_pair H.h01]
      refine card_le_card fun p hp => ?_
      rcases mem_insert.1 hp with rfl | hp
      · exact q0
      · rw [mem_singleton.1 hp]; exact q1
    omega

end

end ReflTiny
