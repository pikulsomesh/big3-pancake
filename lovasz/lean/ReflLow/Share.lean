import Dense.TreeCount

/-! The account for an abstract system of triples, as in `Dense.TreeCount`, if a vertex loses at most one
in forty of its triples. -/

namespace ReflLow

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt sng ExcO cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

/-- A system of triples (lines) whose vertices (bags) stand for one to four points. A point is on
`m` lines; a vertex loses at most `n` lines for each of its points; two vertices have at most 16
common triples. -/
structure SysN {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (m n : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  hm : 1000000 ≤ m
  hn : 40 * n ≤ m
  w14 : ∀ x, 1 ≤ w x ∧ w x ≤ 4
  deg_le : ∀ x, (univ.filter fun t => x ∈ τ t).card ≤ m * w x
  deg_ge : ∀ x, m * w x ≤ (univ.filter fun t => x ∈ τ t).card + n * w x
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 16
  tot : m ≤ 25 * Fintype.card V
  cut : ∀ A : Finset V, m ≤ 100 * A.card → m ≤ 100 * Aᶜ.card →
    1000 * m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {m n : ℕ}

section
variable (H : SysN τ w m n) (N : Normal τ)

/-- Huge parts: many triples have two vertices in the part. -/
def Hg (m : ℕ) (Y : N.P) : Prop := 3 ≤ sz N Y ∧ m * (sz N Y - 2) < 5 * cQ N Y

/-- The parts with one point and in no block of three or more parts. -/
def Z0 (w : V → ℕ) (Y : N.P) : Prop :=
  sz N Y = 1 ∧ (∀ x, N.π x = Y → w x = 1) ∧ ∀ B ∈ big N, Y ∉ B

/-- What is left at a part after the payments. -/
noncomputable def keep (w : V → ℕ) (m n : ℕ) (Y : N.P) : ℚ :=
  if Hg N m Y then (sz N Y : ℚ) - 2 + (1 + 2 * n / m) * ((cL N Y : ℚ) / m - (cQ N Y : ℚ) / m) -
    (tt N Y : ℚ) / m / 100
  else (if Z0 N w Y then 0 else 2 / 5 * ((cL N Y : ℚ) / m)) + (cQ N Y : ℚ) / m

/-- the term of a part, without its blocks -/
noncomputable def gN (m n : ℕ) (Y : N.P) : ℚ :=
  (sz N Y : ℚ) - 2 + (1 + 2 * n / m) * ((cL N Y : ℚ) / m - (cQ N Y : ℚ) / m)

/-- What a part gives to a block. -/
structure ShN (m : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → 0 ≤ x ∧ (((∑ t, ct N Y t : ℕ) : ℚ) / m - (cT N B Y : ℚ) / m) ≤ 8 * x ∧
    ((cT N B Y : ℚ) / m ≤ 1 / 20 → 1 / 2 ≤ x)
  two : sz N Y = 2 → 199 / 200 ≤ x
  three : 3 ≤ sz N Y → 1 + ((cT N B Y : ℚ) / m) / 100 ≤ x

include H

lemma degP_le (Y : N.P) : ∑ t, ct N Y t ≤ 4 * m * sz N Y := by
  rw [← sum_deg N Y, sz, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => (H.deg_le x).trans ?_
  have := Nat.mul_le_mul_left m (H.w14 x).2
  omega

lemma q_cod (Y : N.P) : 2 * cQ N Y ≤ sz N Y * ((sz N Y - 1) * 16) := by
  refine (two_q_le H.card3 N Y).trans ?_
  rw [sz, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← card_erase_of_mem hx, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun y hy => H.cod x y (ne_of_mem_erase hy).symm

/-- The numbers of a part. -/
lemma part_N (Y : N.P) :
    (((∑ t, ct N Y t : ℕ) : ℚ) / m = 2 * ((cQ N Y : ℚ) / m) + 3 * ((cE N Y : ℚ) / m) +
      (cL N Y : ℚ) / m + (tt N Y : ℚ) / m) ∧
    ((∑ t, ct N Y t : ℕ) : ℚ) / m ≤ 4 * sz N Y := by
  have hM : (0 : ℚ) < m := by have := H.hm; exact_mod_cast (by omega : 0 < m)
  refine ⟨?_, ?_⟩
  · rw [split_deg H.card3 N Y]
    simp only [tt]; push_cast; ring
  · rw [div_le_iff₀ hM]
    have := degP_le H N Y
    have : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ 4 * m * sz N Y := by exact_mod_cast this
    linarith

/-- Every part pays the blocks that contain it. -/
lemma exists_shareN (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gN N m n Y + ((big N).filter fun B => Y ∈ B).card - keep N w m n Y ∧
    ∀ B, ShN N m B Y (x B) := by
  obtain ⟨h1, h2⟩ := part_N H N Y
  have hm : (1000000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  have hT : ((tt N Y : ℚ) / m) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), ((cT N B Y : ℚ) / m) := by
    rw [tt_eq', ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
  have hQ : (0 : ℚ) ≤ (cQ N Y : ℚ) / m := by positivity
  have hE : (0 : ℚ) ≤ (cE N Y : ℚ) / m := by positivity
  have hθ : (0 : ℚ) ≤ 2 * n / m := by positivity
  have hθ' : (2 * n / m : ℚ) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    have : (40 * n : ℚ) ≤ m := by exact_mod_cast H.hn
    linarith
  have hθL := mul_nonneg hθ hL
  rw [gN, keep]
  have hZB : ∀ {Y}, Z0 N w Y → ((big N).filter fun B => Y ∈ B) = ∅ := fun {Y} h =>
    filter_eq_empty_iff.2 fun B hB => h.2.2 B hB
  have hSn : ((big N).filter fun B => Y ∈ B) = ∅ → ∀ B ∈ big N, Y ∉ B := fun h B hB hY => by
    have : B ∈ (big N).filter fun B => Y ∈ B := mem_filter.2 ⟨hB, hY⟩
    rw [h] at this; simp at this
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hh : ¬ Hg N m Y := fun h' => by have := h'.1; omega
    rw [ite_eq_right hh]
    have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    obtain ⟨y, rfl⟩ := N.surj Y
    have hY : univ.filter (fun x => N.π x = N.π y) = {y} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h' => one_inj N h h', fun h' => h' ▸ rfl⟩
    have hdeg := sum_deg N (N.π y)
    rw [hY, sum_singleton] at hdeg
    have k1 := H.deg_le y
    have k2 := H.deg_ge y
    rw [hdeg] at k1 k2
    have hZ : w y = 1 → 𝓢 = ∅ → Z0 N w (N.π y) := fun h3 h4 =>
      ⟨h, fun x hx => by rw [one_inj N h hx, h3], hSn h4⟩
    set Δ := ∑ t, ct N (N.π y) t
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, add_zero,
      sub_zero] at h1 ⊢
    have w1 : (1 : ℚ) ≤ w y := by exact_mod_cast (H.w14 y).1
    have w4 : (w y : ℚ) ≤ 4 := by exact_mod_cast (H.w14 y).2
    have w0 : (0 : ℚ) < w y := by linarith
    have k1' : (Δ : ℚ) / m ≤ w y := by
      rw [div_le_iff₀ hM]
      have : (Δ : ℚ) ≤ m * w y := by exact_mod_cast k1
      linarith
    have hΔ : (0 : ℚ) ≤ (Δ : ℚ) / m := by positivity
    have k2' : (1 - 2 * n / m / 2) * (w y : ℚ) ≤ (Δ : ℚ) / m := by
      rw [le_div_iff₀ hM]
      have : (m * w y : ℚ) ≤ Δ + n * w y := by exact_mod_cast k2
      have e : (1 - 2 * n / m / 2) * (w y : ℚ) * m = m * w y - n * w y := by field_simp
      rw [e]; linarith
    have hcT : ∀ B, (0 : ℚ) ≤ (cT N B (N.π y) : ℚ) / m ∧
        (cT N B (N.π y) : ℚ) / m ≤ (Δ : ℚ) / m := fun B => ⟨by positivity, by
      gcongr; exact_mod_cast cT_le_deg N B _⟩
    have k3 : (39 / 40 : ℚ) * w y ≤ (Δ : ℚ) / m := by
      refine le_trans ?_ k2'
      gcongr; linarith
    rcases (by omega : 𝓢.card = 0 ∨ 𝓢.card = 1 ∨ 2 ≤ 𝓢.card) with h6 | h6 | h6
    · rw [card_eq_zero] at h6
      refine ⟨fun B => (Δ : ℚ) / m, ?_, fun B => ⟨fun _ => ⟨hΔ, by linarith [(hcT B).1],
        fun _ => by linarith⟩, by omega, by omega⟩⟩
      rw [h6, sum_empty] at hT ⊢
      rw [card_empty]; push_cast
      rw [hT, add_zero] at h1
      rcases (by have := (H.w14 y).1; omega : w y = 1 ∨ 2 ≤ w y) with h7 | h7
      · rw [ite_eq_left (hZ h7 h6), ← h1]
        rw [h7, Nat.cast_one, mul_one] at k2'
        nlinarith
      · have h7 : (2 : ℚ) ≤ w y := by exact_mod_cast h7
        have : (if Z0 N w (N.π y) then (0 : ℚ) else 2 / 5 * ((cL N (N.π y) : ℚ) / m)) ≤
            2 / 5 * ((cL N (N.π y) : ℚ) / m) := by split_ifs <;> linarith
        linarith
    · have hne : ¬ Z0 N w (N.π y) := fun h' => by
        have := hZB h'
        change 𝓢 = ∅ at this
        rw [this, card_empty] at h6; omega
      rw [ite_eq_right hne]
      obtain ⟨B₀, hB₀⟩ := card_eq_one.1 h6
      refine ⟨fun B => 3 / 5 * ((Δ : ℚ) / m - (cT N B (N.π y) : ℚ) / m), ?_, fun B => ⟨fun _ =>
        ⟨by linarith [(hcT B).2], by linarith [(hcT B).2], fun _ => by linarith⟩, by omega,
          by omega⟩⟩
      rw [hB₀, sum_singleton] at hT ⊢
      rw [card_singleton]; push_cast
      linarith
    · have hne : ¬ Z0 N w (N.π y) := fun h' => by
        have := hZB h'
        change 𝓢 = ∅ at this
        rw [this, card_empty] at h6; omega
      rw [ite_eq_right hne]
      refine ⟨fun B => 1 / 2, ?_, fun B => ⟨fun _ => ⟨by norm_num, by linarith [(hcT B).1],
        fun _ => le_rfl⟩, by omega, by omega⟩⟩
      rw [sum_const, nsmul_eq_mul]
      have h6 : (2 : ℚ) ≤ 𝓢.card := by exact_mod_cast h6
      linarith
  · have hh : ¬ Hg N m Y := fun h' => by have := h'.1; omega
    have hne : ¬ Z0 N w Y := fun h' => by have := h'.1; omega
    rw [ite_eq_right hh, ite_eq_right hne]
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have h3 := q_cod H N Y
    rw [h] at h3
    have h4 : (cQ N Y : ℚ) / m ≤ 16 / 1000000 := by
      rw [div_le_iff₀ hM]
      have : (cQ N Y : ℚ) ≤ 16 := by exact_mod_cast (by omega : cQ N Y ≤ 16)
      linarith
    refine ⟨fun B => 199 / 200, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 ⊢
    rw [sum_const, nsmul_eq_mul]
    have hθQ : (2 * n / m : ℚ) * ((cQ N Y : ℚ) / m) ≤ 1 * ((cQ N Y : ℚ) / m) := by
      gcongr; linarith
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]; push_cast
      obtain ⟨y, rfl⟩ := N.surj Y
      have k1 := H.deg_ge y
      have k2 : (univ.filter fun t => y ∈ τ t).card ≤ ∑ t, ct N (N.π y) t := by
        rw [← sum_deg N (N.π y)]
        exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
      have k3 : m ≤ 2 * ∑ t, ct N (N.π y) t := by
        have : m * 1 ≤ m * w y := Nat.mul_le_mul_left _ (H.w14 y).1
        have := H.hm
        have := Nat.mul_le_mul_left n (H.w14 y).2
        have := H.hn
        omega
      have k4 : (1 / 2 : ℚ) ≤ ((∑ t, ct N (N.π y) t : ℕ) : ℚ) / m := by
        rw [le_div_iff₀ hM]
        have : (m : ℚ) ≤ 2 * (∑ t, ct N (N.π y) t : ℕ) := by exact_mod_cast k3
        linarith
      linarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      linarith
  · have hne : ¬ Z0 N w Y := fun h' => by have := h'.1; omega
    refine ⟨fun B => 1 + ((cT N B Y : ℚ) / m) / 100, ?_,
      fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
    split_ifs with hh
    · linarith
    have h5 : (3 : ℚ) ≤ sz N Y := by exact_mod_cast h
    have h6 : 5 * ((cQ N Y : ℚ) / m) ≤ sz N Y - 2 := by
      have h7 : 5 * cQ N Y ≤ m * (sz N Y - 2) := not_lt.1 fun h' => hh ⟨h, h'⟩
      have h8 : ((sz N Y - 2 : ℕ) : ℚ) = sz N Y - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have : (5 * cQ N Y : ℚ) ≤ m * (sz N Y - 2) := by rw [← h8]; exact_mod_cast h7
      rw [← mul_div_assoc, div_le_iff₀ hM]; linarith
    have hθQ : (2 * n / m : ℚ) * ((cQ N Y : ℚ) / m) ≤ 1 / 20 * ((cQ N Y : ℚ) / m) := by
      gcongr
    linarith

/-- The block triples at a single vertex. -/
lemma cT_small {B : Finset N.P} (hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y')
    {y : V} (hy : sz N (N.π y) = 1) : cT N B (N.π y) ≤
      (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card * 16 := by
  set A := univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2 with hA
  have h1 : cT N B (N.π y) ≤ ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card := by
    simp only [cT, card_filter]
    rw [sum_comm]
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
    obtain ⟨Y₁, Y₂, hne, he⟩ := card_eq_two.1 h4
    obtain ⟨W, hW, hW2⟩ : ∃ W ∈ (im N t).erase (N.π y'), sz N W ≤ 2 := by
      by_contra hcon
      push Not at hcon
      have m1 : Y₁ ∈ (im N t).erase (N.π y') := by rw [he]; simp
      have m2 : Y₂ ∈ (im N t).erase (N.π y') := by rw [he]; simp
      exact hne (hone _ (h.2 (mem_of_mem_erase m1)) _ (h.2 (mem_of_mem_erase m2)) (hcon _ m1)
        (hcon _ m2))
    obtain ⟨hWy, hWt⟩ := mem_erase.1 hW
    obtain ⟨x, hx, rfl⟩ := (mem_im N).1 hWt
    refine le_trans ?_ (single_le_sum (f := fun x => if y' ∈ τ t ∧ x ∈ τ t then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨fun h' => hWy (by rw [h']),
        mem_filter.2 ⟨mem_univ _, h.2 hWt, hW2⟩⟩))
    exact le_of_eq (ite_eq_left ⟨hy', hx⟩).symm
  refine h1.trans ?_
  refine (sum_le_card_nsmul _ _ 16 fun x hx => H.cod y x (ne_of_mem_erase hx).symm).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

end

end ReflLow
