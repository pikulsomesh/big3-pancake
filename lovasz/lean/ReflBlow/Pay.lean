import ReflBlow.Share

/-! The payments to a block. A single vertex of a block may pay very little, but then it is on many lines with
the large part of the block, which pays more. -/

namespace ReflBlow

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt sng cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {m n e : ℕ}

section
variable (H : SysB τ w m n e) (N : Normal τ)

/-- lines of a block at a part that also meet a large part -/
noncomputable def t1 (B : Finset N.P) (Y : N.P) : ℕ :=
  ∑ t, if In3 N B t ∧ Y ∈ im N t ∧ ∃ Z ∈ im N t, 3 ≤ sz N Z then 1 else 0

/-- the number of points in small parts of a block -/
noncomputable def wS (w : V → ℕ) (B : Finset N.P) : ℕ :=
  ∑ x ∈ univ.filter (fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2), w x

include H

lemma t1_le (B : Finset N.P) (Y : N.P) : t1 N B Y ≤ cT N B Y := by
  rw [t1, cT]
  refine sum_le_sum fun t _ => ?_
  by_cases h : In3 N B t ∧ Y ∈ im N t ∧ ∃ Z ∈ im N t, 3 ≤ sz N Z
  · rw [ite_eq_left h, ite_eq_left h.1, ct_one H.card3 N h.2.1 h.1.1]
  · rw [ite_eq_right h]; exact Nat.zero_le _

/-- The block lines at a single vertex. -/
lemma two_cT {B : Finset N.P} (hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y')
    {y : V} (hy : sz N (N.π y) = 1) :
    2 * cT N B (N.π y) ≤ 2 * w y * wS N w B + t1 N B (N.π y) := by
  set A := univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2 with hA
  have h1 : 2 * cT N B (N.π y) ≤
      ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card + t1 N B (N.π y) := by
    simp only [cT, t1, card_filter]
    rw [sum_comm, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [ite_eq_left h]
    by_cases hyt : N.π y ∈ im N t
    swap
    · rw [ct_zero N hyt]; exact Nat.zero_le _
    rw [ct_one H.card3 N hyt h.1]
    obtain ⟨y', hy', hyy⟩ := (mem_im N).1 hyt
    obtain rfl := one_inj N hy hyy
    have h4 : ((im N t).erase (N.π y')).card = 2 := by rw [card_erase_of_mem hyt, h.1]
    -- the small parts of the line
    have h5 : (((im N t).erase (N.π y')).filter fun Z => sz N Z ≤ 2).card ≤
        ∑ x ∈ A.erase y', if y' ∈ τ t ∧ x ∈ τ t then 1 else 0 := by
      rw [← card_filter]
      refine (card_le_card fun Z hZ => ?_).trans (card_image_le (f := N.π))
      obtain ⟨hZ, hZ2⟩ := mem_filter.1 hZ
      obtain ⟨hZy, hZt⟩ := mem_erase.1 hZ
      obtain ⟨x, hx, rfl⟩ := (mem_im N).1 hZt
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_erase.2 ⟨fun h' => hZy (by rw [h']),
        mem_filter.2 ⟨mem_univ _, h.2 hZt, hZ2⟩⟩, hy', hx⟩)
    have h6 : (((im N t).erase (N.π y')).filter fun Z => ¬ sz N Z ≤ 2).card ≤
        if In3 N B t ∧ N.π y' ∈ im N t ∧ ∃ Z ∈ im N t, 3 ≤ sz N Z then 1 else 0 := by
      rcases (((im N t).erase (N.π y')).filter fun Z => ¬ sz N Z ≤ 2).eq_empty_or_nonempty with h6 | h6
      · rw [h6, card_empty]; exact Nat.zero_le _
      · obtain ⟨Z, hZ⟩ := h6
        obtain ⟨hZ1, hZ2⟩ := mem_filter.1 hZ
        rw [ite_eq_left ⟨h, hyt, Z, mem_of_mem_erase hZ1, by omega⟩, card_le_one]
        intro W hW W' hW'
        obtain ⟨a1, a2⟩ := mem_filter.1 hW
        obtain ⟨b1, b2⟩ := mem_filter.1 hW'
        exact hone _ (h.2 (mem_of_mem_erase a1)) _ (h.2 (mem_of_mem_erase b1)) (by omega) (by omega)
    have h7 := card_filter_add_card_filter_not (s := (im N t).erase (N.π y')) (fun Z => sz N Z ≤ 2)
    omega
  refine h1.trans (Nat.add_le_add_right ?_ _)
  refine (sum_le_sum fun x hx => H.cod y x (ne_of_mem_erase hx).symm).trans ?_
  rw [wS, mul_sum]
  exact sum_le_sum_of_subset (erase_subset _ _)

/-- The large part of a block is on many of its lines. -/
lemma sum_t1 {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) :
    ∑ Y ∈ S, t1 N B Y ≤ 2 * ∑ Z ∈ O.filter (fun Z => 3 ≤ sz N Z), cT N B Z := by
  simp only [t1, cT]
  rw [sum_comm, sum_comm (s := O.filter _), mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases h : In3 N B t ∧ ∃ Z ∈ im N t, 3 ≤ sz N Z
  · obtain ⟨h, Z, hZ, hZ3⟩ := h
    have hZS : Z ∉ S := fun h' => by have := hS Z h'; omega
    have hZO : Z ∈ O := by
      have := h.2 hZ
      rw [← hSO, mem_union] at this
      exact this.resolve_left hZS
    have h1 : 1 ≤ ∑ Z ∈ O.filter (fun Z => 3 ≤ sz N Z), if In3 N B t then ct N Z t else 0 := by
      refine le_trans ?_ (single_le_sum (f := fun Z => if In3 N B t then ct N Z t else 0)
        (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hZO, hZ3⟩))
      simp only [ite_eq_left h, ct_one H.card3 N hZ h.1, le_refl]
    have h2 : (∑ Y ∈ S, if In3 N B t ∧ Y ∈ im N t ∧ ∃ Z ∈ im N t, 3 ≤ sz N Z then 1 else 0) ≤
        ((im N t).erase Z).card := by
      rw [← card_filter]
      refine card_le_card fun Y hY => ?_
      obtain ⟨h3, -, h4, -⟩ := mem_filter.1 hY
      exact mem_erase.2 ⟨fun h' => hZS (h' ▸ h3), h4⟩
    rw [card_erase_of_mem hZ, h.1] at h2
    omega
  · rw [sum_eq_zero fun Y _ => ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩]
    exact Nat.zero_le _

/-- the points at the single vertices and the small parts of a block -/
lemma wS_le {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hj : O.card ≤ 2) :
    wS N w B ≤ S.card + 4 + e ∧ wS N w B ≤ (S.card + 4) * 2 := by
  have h4 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2) ⊆
      (S ∪ O.filter fun Y => sz N Y ≤ 2).biUnion fun Y => univ.filter fun x => N.π x = Y := by
    intro z hz
    obtain ⟨-, h4, h5⟩ := mem_filter.1 hz
    rw [← hSO, mem_union] at h4
    exact mem_biUnion.2 ⟨_, mem_union.2 (h4.imp id fun h => mem_filter.2 ⟨h, h5⟩),
      mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have h5 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card ≤ S.card + 4 := by
    refine (card_le_card h4).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum_of_ne_zero (t := S ∪ O.filter fun Y => sz N Y ≤ 2)
      (fun _ h _ => h)).trans ?_
    refine (Nat.le_add_right _ _).trans ((sum_union_inter).le.trans (Nat.add_le_add ?_ ?_))
    · exact (sum_le_card_nsmul _ _ 1 fun Y hY => (hS Y hY).le).trans (by simp)
    · refine (sum_le_card_nsmul _ _ 2 fun Y hY => (mem_filter.1 hY).2).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right 2 ((card_filter_le _ _).trans hj)
  refine ⟨?_, (sum_le_card_nsmul _ _ 2 fun x _ => (H.w12 x).2).trans (Nat.mul_le_mul_right 2 h5)⟩
  refine le_trans ?_ (Nat.add_le_add h5 ((sum_le_sum_of_subset (subset_univ
    (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2))).trans H.exc))
  rw [wS, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

omit H in
/-- A number for a block with many single vertices and a large part. -/
lemma num_many {m s W e : ℚ} (hm : 160 ≤ m) (h1 : 31 ≤ s) (h2 : 3 * s ≤ m) (he : 8 * e ≤ m)
    (hW : W ≤ s + 4 + e) : 1 ≤ s * ((3 / 4 - W / m) / 12) := by
  have hM : 0 < m := by linarith
  have h3 : 12 * m ≤ s * (3 / 4 * m - W) := by
    have h4 : s * (5 / 8 * m - s - 4) ≤ s * (3 / 4 * m - W) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ m - 3 * s),
      mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ 7 / 24 * m - 35)]
  have e : s * ((3 / 4 - W / m) / 12) = s * (3 / 4 * m - W) / (12 * m) := by field_simp
  rw [e, le_div_iff₀ (by linarith)]; linarith

/-- An exceptional block: only few vertices are not single vertices of the block. -/
def Exc (m : ℕ) (B : Finset N.P) : Prop := 3 * (sng N B)ᶜ.card < m

/-- **The blocks with few single vertices are paid.** -/
lemma pay_few {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1)
    (hO : ∀ Y ∈ O, 2 ≤ sz N Y) (hj : O.card ≤ 2) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShB N m B Y (x Y))
    (hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y')
    (hs : 3 * S.card < m) :
    (∀ Y ∈ S, (1 / 2 : ℚ) ≤ x Y) ∨ (2 : ℚ) ≤ ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
  have hM := m_pos H
  have hm : (160 : ℚ) ≤ m := by exact_mod_cast H.hm
  have he8 : (8 * e : ℚ) ≤ m := by exact_mod_cast H.he
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  obtain ⟨W1, W2⟩ := wS_le H N hSO hS hj
  have W1 : (wS N w B : ℚ) ≤ S.card + 4 + e := by exact_mod_cast W1
  have W2 : (wS N w B : ℚ) ≤ (S.card + 4) * 2 := by exact_mod_cast W2
  have hs' : (3 * S.card : ℚ) ≤ m := by exact_mod_cast hs.le
  have W0 : (0 : ℚ) ≤ wS N w B := by positivity
  set u : ℚ := (wS N w B : ℚ) / m with hu
  have u0 : 0 ≤ u := by positivity
  have hO0 : ∀ Y ∈ O, (8 / 9 : ℚ) ≤ x Y := fun Y hY => by
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      have : (0 : ℚ) ≤ (cT N B Y : ℚ) / m := by positivity
      linarith
  -- the numbers at a single vertex
  have key : ∀ Y ∈ S, ∃ v d t z : ℚ, 1 ≤ v ∧ 3 / 4 * v ≤ d ∧ t ≤ v * u + z / 2 ∧ 0 ≤ z ∧ z ≤ t ∧ t ≤ d ∧
      z = (t1 N B Y : ℚ) / m ∧ (1 / 2 ≤ x Y ∨ 4 / 3 * (d - t) ≤ x Y) := by
    intro Y hY
    have h1 := (hx Y (hSB hY)).one (hS Y hY)
    obtain ⟨y, rfl⟩ := N.surj Y
    have h2 := two_cT H N hone (hS _ hY)
    have h3 := t1_le H N B (N.π y)
    have h4 : wP N w (N.π y) = w y := by
      rw [wP, show univ.filter (fun x => N.π x = N.π y) = {y} by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h' => one_inj N (hS _ hY) h', fun h' => h' ▸ rfl⟩, sum_singleton]
    have h5 := (part_B H N (N.π y)).2.2
    rw [h4] at h5
    refine ⟨w y, _, _, _, by exact_mod_cast (H.w12 y).1, h5, ?_, by positivity, ?_, ?_, rfl, h1⟩
    · have h2 : (2 * cT N B (N.π y) : ℚ) ≤ 2 * w y * wS N w B + t1 N B (N.π y) := by exact_mod_cast h2
      rw [hu, div_le_iff₀ hM]
      have : (w y * ((wS N w B : ℚ) / m) + (t1 N B (N.π y) : ℚ) / m / 2) * m =
        w y * wS N w B + t1 N B (N.π y) / 2 := by field_simp
      rw [this]; linarith
    · gcongr
    · gcongr; exact_mod_cast cT_le_deg N B _
  have hx0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => by
    obtain ⟨v, d, t, z, -, -, -, -, -, h6, -, h8 | h8⟩ := key Y hY <;> linarith
  have hS0 : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hx0
  have hOO : ∀ c : ℚ, (∀ Y ∈ S, c ≤ x Y) → c * S.card ≤ ∑ Y ∈ S, x Y := fun c hc => by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hc
  by_cases h11 : S.card ≤ 11
  · left
    have h11 : (S.card : ℚ) ≤ 11 := by exact_mod_cast h11
    have hu1 : u ≤ 30 / 160 := by
      rw [hu, div_le_div_iff₀ hM (by norm_num)]; nlinarith
    intro Y hY
    obtain ⟨v, d, t, z, h1, h2, h3, h4, h5, h6, -, h8 | h8⟩ := key Y hY
    · exact h8
    · have : v * u ≤ v * (30 / 160) := by gcongr
      linarith
  right
  have h11 : (12 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 12 ≤ S.card)
  have hOs : 0 ≤ ∑ Y ∈ O, x Y := sum_nonneg fun Y hY => by linarith [hO0 Y hY]
  by_cases hl : ∃ Z ∈ O, 3 ≤ sz N Z
  swap
  · -- no large part
    have hu1 : u ≤ 29 / 60 := by
      rw [hu, div_le_div_iff₀ hM (by norm_num)]; linarith
    have := hOO (1 / 3) fun Y hY => by
      obtain ⟨v, d, t, z, h1, h2, h3, h4, h5, h6, h7, h8 | h8⟩ := key Y hY
      · linarith
      · have hz : t1 N B Y = 0 := sum_eq_zero fun t _ => ite_eq_right fun h => by
          obtain ⟨h, -, Z, hZ, hZ3⟩ := h
          have hZB := h.2 hZ
          rw [← hSO, mem_union] at hZB
          rcases hZB with hZB | hZB
          · have := hS Z hZB; omega
          · exact hl ⟨Z, hZB, hZ3⟩
        rw [hz, Nat.cast_zero, zero_div] at h7
        have : v * u ≤ v * (29 / 60) := by gcongr
        linarith
    linarith
  obtain ⟨Z, hZ, hZ3⟩ := hl
  have hOZ : O.filter (fun Z => 3 ≤ sz N Z) = {Z} := by
    ext Z'
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact hone _ (hOB h1) _ (hOB hZ) h2 hZ3
    · rintro rfl; exact ⟨hZ, hZ3⟩
  have hxZ : 1 + (cT N B Z : ℚ) / m / 12 ≤ ∑ Y ∈ O, x Y :=
    ((hx Z (hOB hZ)).three hZ3).trans (single_le_sum (f := x)
      (fun Y hY => by linarith [hO0 Y hY]) hZ)
  have hT0 : (0 : ℚ) ≤ (cT N B Z : ℚ) / m := by positivity
  by_cases h31 : S.card ≤ 30
  · have h31 : (S.card : ℚ) ≤ 30 := by exact_mod_cast h31
    have hu1 : u ≤ 54 / 160 := by
      rw [hu, div_le_div_iff₀ hM (by norm_num)]; nlinarith
    have := hOO (1 / 10) fun Y hY => by
      obtain ⟨v, d, t, z, h1, h2, h3, h4, h5, h6, -, h8 | h8⟩ := key Y hY
      · linarith
      · have : v * u ≤ v * (54 / 160) := by gcongr
        linarith
    linarith
  · have h31 : (31 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 31 ≤ S.card)
    have h1 := num_many hm h31 hs' he8 W1
    have hu1 : u ≤ 29 / 60 := by
      rw [hu, div_le_div_iff₀ hM (by norm_num)]; linarith
    have h2 : S.card * ((3 / 4 - u) / 12) ≤ ∑ Y ∈ S, (x Y + (t1 N B Y : ℚ) / m / 24) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨v, d, t, z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := key Y hY
      rw [← h7]
      have h9 : (3 / 4 - u) ≤ v * (3 / 4 - u) := le_mul_of_one_le_left (by linarith) h1
      have h10 : v * (3 / 4 - u) = 3 / 4 * v - v * u := by ring
      rcases h8 with h8 | h8 <;> linarith
    rw [sum_add_distrib, ← sum_div, ← sum_div] at h2
    have h3 := sum_t1 H N hSO hS
    rw [hOZ, sum_singleton] at h3
    have h3 : (∑ Y ∈ S, (t1 N B Y : ℚ)) ≤ 2 * cT N B Z := by exact_mod_cast h3
    have h4 : (∑ Y ∈ S, (t1 N B Y : ℚ)) / m ≤ 2 * ((cT N B Z : ℚ) / m) := by
      rw [← mul_div_assoc]; gcongr
    linarith

end

end ReflBlow
