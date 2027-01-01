import Straight.CountParts

/-! The count for an odd degree (`PROOF_DRAFT.md`, section 3, Lemma 3). -/

namespace Straight.Count

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ExplodeSharp (SysS)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

section
variable (H : SysS τ w n u) {e : ℕ} (N : Normal τ e)
include H

/-- All payments together. -/
lemma paid : ∃ x : N.P → Finset N.P → ℚ, (∀ Y B, Sh N w n u B Y (x Y B)) ∧
    ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤ n * ∑ B ∈ big N, (B.card : ℚ) - n * ∑ B ∈ big N, (wt B.card : ℚ) - n * e +
      ∑ Y, hX N n u Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  choose x hx using fun Y => exists_share H N Y
  refine ⟨x, fun Y => (hx Y).2, ?_⟩
  -- the sum of all parts
  have h1 : ∑ Y : N.P, gX N n u Y ≤ n * Fintype.card V - 2 * n * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gX N n u Y = n * ∑ Y : N.P, (sz N Y : ℚ) - 2 * n * Fintype.card N.P +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gX, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + e + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + e + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gX N n u Y + n * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, hX N n u Y := by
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
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n by positivity)
  linarith

/-- There is at most one exceptional block. -/
lemma exc_one {B C : Finset N.P} (hB : B ∈ big N) (hC : C ∈ big N) (eB : Exc N w n B) (eC : Exc N w n C) :
    B = C := by
  by_contra hne
  have h5 := N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne
  have h6 : ∑ y ∈ sing N B ∩ sing N C, w y ≤ 2 := by
    have h7 : (sing N B ∩ sing N C).card ≤ 1 := by
      refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_) h5
      · obtain ⟨h7, h8⟩ := mem_inter.1 hy
        exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
      · exact sz_one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h
    calc _ ≤ (sing N B ∩ sing N C).card • 2 := sum_le_card_nsmul _ _ _ fun y _ => by
          rcases H.w12 y with h | h <;> omega
      _ ≤ 2 := by rw [smul_eq_mul]; omega
  have h7 : ∑ y, w y ≤ ∑ y ∈ (sing N B)ᶜ, w y + ∑ y ∈ (sing N C)ᶜ, w y +
      ∑ y ∈ sing N B ∩ sing N C, w y := by
    have k1 := sum_add_sum_compl (sing N B ∩ sing N C) w
    rw [compl_inter] at k1
    have k2 := sum_union_inter (s₁ := (sing N B)ᶜ) (s₂ := (sing N C)ᶜ) (f := w)
    omega
  have h8 := H.tot
  have h9 := H.hn
  unfold Exc at eB eC
  omega

/-- An exceptional block excludes a huge part. -/
lemma exc_huge (h26 : 26 ≤ n) {B : Finset N.P} (eB : Exc N w n B) (Y : N.P) : ¬ Huge N n u Y := by
  intro hY
  obtain ⟨k1, -, -⟩ := huge_X H N h26 hY
  have k2 : 3 * ∑ x ∈ (sing N B)ᶜ, w x < 2 * n := eB
  have k3 : kk N w Y ≤ ∑ x ∈ (sing N B)ᶜ, w x := by
    refine sum_le_sum_of_subset fun y hy => mem_compl.2 fun h => ?_
    have k4 := (mem_filter.1 h).2.2
    have k5 := hY.1
    rw [(mem_filter.1 hy).2] at k4
    omega
  have k4 := kk_eq H N Y
  have k5 := pp_le (w := w) N Y
  omega

/-- Payments are not negative. -/
lemma sh_nonneg {B : Finset N.P} {Y : N.P} {x : ℚ} (h : Sh N w n u B Y x) : 0 ≤ x ∧
    (x = 0 → 5 ≤ n → sz N Y = 1 ∧ ∑ t, ct N Y t = cT N B Y) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (6 : ℚ) ≤ n := by exact_mod_cast H.hn
  have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
    exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
  have h7 := div_le_div_of_nonneg_right h6 hu.le
  have hT0 : (0 : ℚ) ≤ cT N B Y / u := by positivity
  have := sz_pos N Y
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h1 | h1 | h1
  · have h2 := (h.one h1).2
    refine ⟨by linarith, fun h3 _ => ⟨h1, ?_⟩⟩
    rw [h3] at h2
    have h4 : ((∑ t, ct N Y t : ℕ) / u : ℚ) = cT N B Y / u := by linarith
    rw [div_left_inj' hu.ne'] at h4
    exact_mod_cast h4
  · have h2 := h.two h1
    exact ⟨by linarith, fun h3 => by linarith⟩
  · have h2 := h.three h1
    exact ⟨by linarith, fun h3 => by linarith⟩

/-- A block that gets nothing contains everything. -/
lemma all_single {B : Finset N.P} (eB : Exc N w n B) (hY : ∀ Y ∈ B, sz N Y = 1 ∧ ∑ t, ct N Y t = cT N B Y) :
    Function.Injective N.π := by
  have hu := H.upos
  -- triples at the block stay in it
  have cl : ∀ t, ∀ y ∈ τ t, y ∈ sing N B → ∀ x ∈ τ t, x ∈ sing N B := by
    intro t y hy hyB x hx
    obtain ⟨h1, h2⟩ := (mem_filter.1 hyB).2
    have h3 : ∀ t, (if In3 N B t then ct N (N.π y) t else 0) = ct N (N.π y) t := by
      have h4 := (sum_eq_sum_iff_of_le (s := univ) (f := fun t => if In3 N B t then ct N (N.π y) t else 0)
        (g := fun t => ct N (N.π y) t) fun t _ => by split_ifs <;> simp).1 (hY _ h1).2.symm
      exact fun t => h4 t (mem_univ _)
    have h5 : In3 N B t := by
      by_contra h
      have := h3 t
      rw [ite_eq_right h] at this
      exact absurd this.symm ((ct_pos N).2 ((mem_im N).2 ⟨y, hy, rfl⟩)).ne'
    have h6 := h5.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
    exact mem_filter.2 ⟨mem_univ _, h6, (hY _ h6).1⟩
  have all : ∀ x, x ∈ sing N B := by
    intro x
    by_contra hx
    have hx' : x ∈ (sing N B)ᶜ := mem_compl.2 hx
    have h1 : 2 * (univ.filter fun t => x ∈ τ t).card =
        ∑ y ∈ (sing N B)ᶜ.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
      simp only [card_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      by_cases ht : x ∈ τ t
      · simp only [ht, true_and, ite_true]
        rw [← card_filter]
        have : ((sing N B)ᶜ.erase x).filter (fun y => y ∈ τ t) = (τ t).erase x := by
          ext y
          simp only [mem_filter, mem_erase, mem_compl]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hx (cl t y h.2 h' x ht)⟩, h.2⟩⟩
        rw [this, card_erase_of_mem ht, H.card3]
        rfl
      · simp [ht]
    have h2 : ∑ y ∈ (sing N B)ᶜ.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card + u * (w x * w x) ≤
        u * (w x * ∑ y ∈ (sing N B)ᶜ, w y) := by
      rw [← add_sum_erase _ w hx', mul_add, mul_add, add_comm, mul_sum, mul_sum]
      exact Nat.add_le_add_left (sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm) _
    have h3 := H.deg x
    have h4 : 3 * ∑ x ∈ (sing N B)ᶜ, w x < 2 * n := eB
    generalize ∑ x ∈ (sing N B)ᶜ, w x = W at *
    rw [← h1] at h2
    generalize (univ.filter fun t => x ∈ τ t).card = D at *
    have hn := H.hn
    rcases H.w12 x with h | h <;> rw [h] at h2 h3 <;> norm_num at h2 h3
    · have : u * (2 * n + 1) ≤ u * W := by nlinarith
      have := Nat.le_of_mul_le_mul_left this hu
      omega
    · have : u * (4 * n) ≤ u * (2 * W) := by nlinarith
      have := Nat.le_of_mul_le_mul_left this hu
      omega
  intro x y h
  exact sz_one_inj N (mem_filter.1 (all y)).2.2 h

/-- An exceptional block, constant 2. -/
lemma exc_case (h26 : 26 ≤ n) (he : e = 2) {B : Finset N.P} (hB : B ∈ big N) (eB : Exc N w n B) :
    Function.Injective N.π := by
  obtain ⟨x, hx, h⟩ := paid H N
  have hn : (26 : ℚ) ≤ n := by exact_mod_cast h26
  have h0 : ∑ Y, hX N n u Y = 0 := sum_eq_zero fun Y _ => by rw [hX, ite_eq_right (exc_huge H N h26 eB Y)]
  have h1 : ∀ C ∈ (big N).erase B, (n : ℚ) * (C.card - wt C.card) ≤ ∑ Y ∈ C, x Y C := by
    intro C hC
    have := pay H N h26 (mem_of_mem_erase hC) (fun Y => x Y C) fun Y _ => hx Y C
    rwa [ite_eq_right fun eC => ne_of_mem_erase hC (exc_one H N (mem_of_mem_erase hC) hB eC eB), sub_zero] at this
  have h2 := sum_le_sum h1
  rw [← mul_sum, sum_sub_distrib] at h2
  have he' : (e : ℚ) = 2 := by exact_mod_cast he
  rw [h0, he', ← add_sum_erase _ _ hB, ← add_sum_erase _ (fun B => (B.card : ℚ)) hB,
    ← add_sum_erase _ (fun B => (wt B.card : ℚ)) hB] at h
  have hwt : (B.card : ℚ) ≤ wt B.card + 2 := by
    exact_mod_cast (by unfold wt; omega : B.card ≤ wt B.card + 2)
  have h3 : ∑ Y ∈ B, x Y B ≤ 0 := by
    nlinarith
  have h4 : ∀ Y ∈ B, 0 ≤ x Y B := fun Y _ => (sh_nonneg H N (hx Y B)).1
  have h5 := (sum_eq_zero_iff_of_nonneg h4).1 (le_antisymm h3 (sum_nonneg h4))
  exact all_single H N eB fun Y hY => (sh_nonneg H N (hx Y B)).2 (h5 Y hY) (by omega)

/-- No exceptional block: there are two huge parts, and they lose a lot. -/
lemma two_huge (h26 : 26 ≤ n) (he : e = 2) (hE : ∀ B ∈ big N, ¬ Exc N w n B) :
    ∃ Y₁ Y₂ : N.P, Y₁ ≠ Y₂ ∧ Huge N n u Y₁ ∧ Huge N n u Y₂ ∧ (2 * n : ℚ) ≤ hX N n u Y₁ + hX N n u Y₂ := by
  obtain ⟨x, hx, h3⟩ := paid H N
  have hn : (26 : ℚ) ≤ n := by exact_mod_cast h26
  have h4 := sum_le_sum fun B hB => pay H N h26 hB (fun Y => x Y B) fun Y _ => hx Y B
  rw [sum_congr rfl fun B hB => by rw [ite_eq_right (hE B hB), sub_zero], ← mul_sum, sum_sub_distrib] at h4
  let 𝓗 := univ.filter fun Y => Huge N n u Y
  have hH : ∑ Y, hX N n u Y = ∑ Y ∈ 𝓗, hX N n u Y := by
    rw [sum_filter]
    exact sum_congr rfl fun Y _ => by unfold hX; split_ifs <;> rfl
  have hhu : ∀ Y ∈ 𝓗, _ := fun Y hY => huge_X H N h26 (mem_filter.1 hY).2
  have hpp : ∑ Y ∈ 𝓗, pp N w Y ≤ n := by
    refine le_trans ?_ H.two
    rw [show ∑ Y ∈ 𝓗, pp N w Y = (𝓗.biUnion fun Y => univ.filter fun x => N.π x = Y ∧ w x = 2).card from
      (card_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
        hYZ ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)).symm]
    refine card_le_card fun x hx => ?_
    obtain ⟨Y, -, hx⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  have hH2 : 𝓗.card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hS3⟩ := exists_subset_card_eq (show 3 ≤ 𝓗.card from h)
    have k1 : S.card • n ≤ ∑ Y ∈ S, (3 * pp N w Y - 1) :=
      card_nsmul_le_sum _ _ _ fun Y hY => by have := (hhu Y (hS hY)).1; omega
    have k1' : ∑ Y ∈ S, (3 * pp N w Y - 1) + ∑ Y ∈ S, 1 = 3 * ∑ Y ∈ S, pp N w Y := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun Y hY => by have := (hhu Y (hS hY)).1; omega
    rw [sum_const, hS3, smul_eq_mul] at k1'
    rw [hS3, smul_eq_mul] at k1
    have k2 : ∑ Y ∈ S, pp N w Y ≤ ∑ Y ∈ 𝓗, pp N w Y := sum_le_sum_of_subset hS
    omega
  have main : (2 * n : ℚ) ≤ ∑ Y ∈ 𝓗, hX N n u Y := by
    have he' : (e : ℚ) = 2 := by exact_mod_cast he
    rw [hH, he'] at h3; linarith
  rcases (by omega : 𝓗.card = 0 ∨ 𝓗.card = 1 ∨ 𝓗.card = 2) with h | h | h
  · rw [card_eq_zero.1 h, sum_empty] at main; linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    rw [hY, sum_singleton] at main
    obtain ⟨k1, k2, -⟩ := hhu Y (by rw [hY]; simp)
    have : (0 : ℚ) < pp N w Y := by exact_mod_cast (by omega : 0 < pp N w Y)
    linarith
  obtain ⟨Y₁, Y₂, hne, hY⟩ := card_eq_two.1 h
  rw [hY, sum_pair hne] at main
  exact ⟨Y₁, Y₂, hne, (mem_filter.1 (show Y₁ ∈ 𝓗 by rw [hY]; simp)).2,
    (mem_filter.1 (show Y₂ ∈ 𝓗 by rw [hY]; simp)).2, main⟩

end

/-- Ordered pairs of points of `A` in common triples. -/
lemma pair_sum (τ : T → Finset V) (A : Finset V) :
    ∑ x ∈ A.offDiag, (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card =
      ∑ t, (((τ t).filter fun x => x ∈ A).card * ((τ t).filter fun x => x ∈ A).card -
        ((τ t).filter fun x => x ∈ A).card) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter, ← card_filter, ← offDiag_card]
  congr 1; ext ⟨p, q⟩; simp only [mem_offDiag, mem_filter]; tauto

lemma erase_sum (A : Finset V) (g : V → V → ℕ) :
    ∑ x ∈ A, ∑ y ∈ A.erase x, g x y = ∑ x ∈ A.offDiag, g x.1 x.2 := by
  rw [← sum_finset_product' A.offDiag _ (fun p => A.erase p)]
  rintro ⟨p, q⟩
  simp only [mem_offDiag, mem_erase]
  exact ⟨fun h => ⟨h.1, h.2.2.symm, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1.symm⟩⟩

lemma sq16 {a : ℤ} (h : -4 ≤ a) (h' : a ≤ 4) : a * a ≤ 16 := by nlinarith

/-- The arithmetic of two huge parts. -/
lemma two_arith {n s₁ p₁ s₂ p₂ f : ℕ} {E₁ L₁ T₁ E₂ L₂ T₂ : ℚ} (hn : 27 ≤ n) (e1 : 0 ≤ E₁) (e2 : 0 ≤ E₂)
    (l1 : 0 ≤ L₁) (l2 : 0 ≤ L₂) (t1 : 0 ≤ T₁) (t2 : 0 ≤ T₂)
    (A : (n * (s₁ + s₂) / 2 + p₁ + p₂ + 3 / 2 * (E₁ + E₂ + L₁ + L₂) + 2 / 5 * (T₁ + T₂) : ℚ) ≤ 2 * n)
    (B₁ : ((s₁ + 2 * p₁) * (n + 1 - (s₁ + 2 * p₁)) : ℚ) ≤ 3 * E₁ + L₁ + T₁)
    (B₂ : ((s₂ + 2 * p₂) * (n + 1 - (s₂ + 2 * p₂)) : ℚ) ≤ 3 * E₂ + L₂ + T₂)
    (C₁ : n < 3 * p₁) (C₂ : n < 3 * p₂) (F : p₁ + p₂ + f ≤ n)
    (S : ((n * (s₁ + 2 * p₁) - 2 * p₁ - 3 * E₁ - L₁ - T₁) + 6 * E₁ - (4 * s₁ * p₁ + s₁ * s₁ - s₁) -
        2 * (p₁ * p₁ - p₁) + ((n * (s₂ + 2 * p₂) - 2 * p₂ - 3 * E₂ - L₂ - T₂) + 6 * E₂ -
        (4 * s₂ * p₂ + s₂ * s₂ - s₂) - 2 * (p₂ * p₂ - p₂)) : ℚ) ≤
      3 * (E₁ + E₂ + L₁ + L₂) + 3 * (f * (2 * n - 2))) : False := by
  have hn' : (27 : ℚ) ≤ n := by exact_mod_cast hn
  have c1 : (n : ℚ) + 1 ≤ 3 * p₁ := by exact_mod_cast C₁
  have c2 : (n : ℚ) + 1 ≤ 3 * p₂ := by exact_mod_cast C₂
  have hF : (p₁ + p₂ + f : ℚ) ≤ n := by exact_mod_cast F
  have hs : s₁ + s₂ ≤ 2 := by
    by_contra h
    have h : (3 : ℚ) ≤ s₁ + s₂ := by exact_mod_cast (by omega : 3 ≤ s₁ + s₂)
    have := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ n by linarith)
    linarith
  have hs0 : (0 : ℚ) ≤ n * (s₁ + s₂) := by positivity
  have X : 3 * E₁ + L₁ + T₁ + (3 * E₂ + L₂ + T₂) ≤ 5 / 2 * (2 * n - n * (s₁ + s₂) / 2 - p₁ - p₂) := by linarith
  have q1 : (0 : ℚ) ≤ s₁ := by positivity
  have q2 : (0 : ℚ) ≤ s₂ := by positivity
  have d1 : n + 1 ≤ s₁ + 2 * p₁ + 4 := by
    by_contra h
    have h : (s₁ + 2 * p₁ + 5 : ℚ) ≤ n + 1 := by exact_mod_cast (by omega : s₁ + 2 * p₁ + 5 ≤ n + 1)
    have := mul_le_mul_of_nonneg_left (show (5 : ℚ) ≤ n + 1 - (s₁ + 2 * p₁) by linarith)
      (show (0 : ℚ) ≤ s₁ + 2 * p₁ by positivity)
    linarith
  have d2 : n + 1 ≤ s₂ + 2 * p₂ + 4 := by
    by_contra h
    have h : (s₂ + 2 * p₂ + 5 : ℚ) ≤ n + 1 := by exact_mod_cast (by omega : s₂ + 2 * p₂ + 5 ≤ n + 1)
    have := mul_le_mul_of_nonneg_left (show (5 : ℚ) ≤ n + 1 - (s₂ + 2 * p₂) by linarith)
      (show (0 : ℚ) ≤ s₂ + 2 * p₂ by positivity)
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = n + 1 - (s₁ + 2 * p₁) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = n + 1 - (s₂ + 2 * p₂) := ⟨_, rfl⟩
  have a4 : a ≤ 4 := by omega
  have b4 : b ≤ 4 := by omega
  have ha' : (2 * p₁ : ℚ) = n + 1 - s₁ - a := by rw [ha]; push_cast; ring
  have hb' : (2 * p₂ : ℚ) = n + 1 - s₂ - b := by rw [hb]; push_cast; ring
  have a3 : -4 ≤ a := by omega
  have b3 : -4 ≤ b := by omega
  have hsn : (s₁ + s₂ : ℚ) ≤ n * (s₁ + s₂) := le_mul_of_one_le_left (by linarith) (by linarith)
  have B₁' : ((n + 1 - a) * a + (n + 1 - b) * b : ℚ) ≤ 5 / 2 * (n - 1 + (a + b) / 2) := by
    rw [show (s₁ + 2 * p₁ : ℚ) = n + 1 - a by linarith] at B₁
    rw [show (s₂ + 2 * p₂ : ℚ) = n + 1 - b by linarith] at B₂
    linarith
  have B₁'' : ((n + 1 - a) * a : ℚ) ≤ 5 / 2 * (n - 1 + (a + b) / 2) := by
    rw [show (s₁ + 2 * p₁ : ℚ) = n + 1 - a by linarith] at B₁
    linarith
  have B₂'' : ((n + 1 - b) * b : ℚ) ≤ 5 / 2 * (n - 1 + (a + b) / 2) := by
    rw [show (s₂ + 2 * p₂ : ℚ) = n + 1 - b by linarith] at B₂
    linarith
  have hab : a + b ≤ 2 := by
    have a5 : (a : ℚ) ≤ 4 := by exact_mod_cast a4
    have b5 : (b : ℚ) ≤ 4 := by exact_mod_cast b4
    clear * - a4 b4 a5 b5 hn' B₁' B₁'' B₂'' a3 b3
    have a2 : a ≤ 2 := by
      by_contra h
      rcases (by omega : a = 3 ∨ a = 4) with h | h <;> subst h <;> push_cast at B₁'' <;> linarith
    have b2 : b ≤ 2 := by
      by_contra h
      rcases (by omega : b = 3 ∨ b = 4) with h | h <;> subst h <;> push_cast at B₂'' <;> linarith
    by_contra h
    rcases (by omega : a = 2 ∧ b = 2 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) with h | h | h <;>
      obtain ⟨rfl, rfl⟩ := h <;> push_cast at B₁' <;> linarith
  have hf : f ≤ 1 := by omega
  have hf' : (f : ℚ) ≤ 1 := by exact_mod_cast hf
  have k1 : (a : ℚ) * a ≤ 16 := by
    exact_mod_cast sq16 a3 a4
  have k0 : 27 * (n : ℚ) ≤ n * n := mul_le_mul_of_nonneg_right hn' (by linarith)
  have k2 : (b : ℚ) * b ≤ 16 := by
    exact_mod_cast sq16 b3 b4
  have k3 : (-4 : ℚ) ≤ a := by exact_mod_cast a3
  have k4 : (-4 : ℚ) ≤ b := by exact_mod_cast b3
  have k5 : (a : ℚ) ≤ 4 := by exact_mod_cast a4
  have k6 : (b : ℚ) ≤ 4 := by exact_mod_cast b4
  have hf2 : (f : ℚ) * (2 * n - 2) ≤ 2 * n - 2 := mul_le_of_le_one_left (by linarith) hf'
  rw [show (p₁ : ℚ) = (n + 1 - s₁ - a) / 2 by linarith, show (p₂ : ℚ) = (n + 1 - s₂ - b) / 2 by linarith] at S X A
  clear * - S X A hf2 k0 k1 k2 k3 k4 k5 k6 hn' e1 e2 l1 l2 t1 t2 hs
  have h1 : s₁ ≤ 2 := by omega
  have h2 : s₂ ≤ 2 := by omega
  interval_cases s₁ <;> interval_cases s₂ <;> first | omega | (push_cast at *; linarith)

variable (H : SysS τ w n u) (N : Normal τ 2)
include H

/-- Twice-covered pairs of weight two in a part. -/
lemma pairs_ge (Y : N.P) :
    (2 * (cQ N Y / u) + 6 * (cE N Y / u) - (4 * ((sz N Y : ℚ) - pp N w Y) * pp N w Y +
      ((sz N Y : ℚ) - pp N w Y) * ((sz N Y : ℚ) - pp N w Y) - ((sz N Y : ℚ) - pp N w Y)) -
      2 * (pp N w Y * pp N w Y - pp N w Y) : ℚ) * u ≤
    ((∑ x ∈ (univ.filter fun x => N.π x = Y ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) : ℕ) : ℚ) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set A := univ.filter fun x => N.π x = Y with hA
  set P := univ.filter fun x => N.π x = Y ∧ w x = 2 with hP
  have PA : P ⊆ A := fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
  let c : V × V → ℚ := fun x => (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card
  -- all pairs in the part
  have h1 : ∑ x ∈ A.offDiag, c x = 2 * cQ N Y + 6 * cE N Y := by
    have h2 := pair_sum τ A
    have h3 : ∑ t, (((τ t).filter fun x => x ∈ A).card * ((τ t).filter fun x => x ∈ A).card -
        ((τ t).filter fun x => x ∈ A).card) = 2 * cQ N Y + 6 * cE N Y := by
      rw [cQ, cE, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have e1 : ((τ t).filter fun x => x ∈ A).card = ct N Y t := by simp [ct, hA]
      have e2 := ct_le H.card3 N Y t
      rw [e1]
      generalize ct N Y t = k at *
      interval_cases k <;> rfl
    rw [h3] at h2
    simp only [c]; exact_mod_cast h2
  have h2 : ∑ x ∈ A.offDiag, (u * (w x.1 * w x.2) : ℚ) = u * (((sz N Y + pp N w Y) * (sz N Y + pp N w Y) : ℚ) -
      (sz N Y + 3 * pp N w Y)) := by
    have e1 := sum_mul_sum A A (fun x => (w x : ℚ)) (fun x => (w x : ℚ))
    rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag] at e1
    have e2 : ∑ x ∈ A, (w x : ℚ) = sz N Y + pp N w Y := by
      have := kk_eq H N Y; rw [kk] at this; exact_mod_cast this
    have e3 : ∑ x ∈ A, (w x * w x : ℚ) = sz N Y + 3 * pp N w Y := by exact_mod_cast sq_X H N Y
    rw [e2, e3] at e1
    rw [← mul_sum, e1]; ring
  have h3 : ∑ x ∈ P.offDiag, (u * (w x.1 * w x.2) : ℚ) = 4 * u * (pp N w Y * pp N w Y - pp N w Y) := by
    have : ∀ x ∈ P.offDiag, (u * (w x.1 * w x.2) : ℚ) = 4 * u := fun x hx => by
      obtain ⟨a, b, -⟩ := mem_offDiag.1 hx
      rw [(mem_filter.1 a).2.2, (mem_filter.1 b).2.2]; push_cast; ring
    rw [sum_congr rfl this, sum_const, offDiag_card, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _)]
    have e : P.card = pp N w Y := rfl
    rw [e]; push_cast; ring
  have h4 : ∑ x ∈ P.offDiag, (u * (w x.1 * w x.2) - c x : ℚ) ≤ ∑ x ∈ A.offDiag, (u * (w x.1 * w x.2) - c x : ℚ) := by
    refine sum_le_sum_of_subset_of_nonneg (offDiag_mono PA) fun x hx _ => ?_
    have := H.cod x.1 x.2 (mem_offDiag.1 hx).2.2
    have : c x ≤ u * (w x.1 * w x.2) := by simp only [c]; exact_mod_cast this
    linarith
  rw [sum_sub_distrib, sum_sub_distrib, h1, h2, h3] at h4
  have h5 : ∑ x ∈ P.offDiag, (c x - 2 * u) ≤ ((∑ x ∈ P.offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sub_le_iff_le_add]
    simp only [c]
    exact_mod_cast (by omega : (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card ≤
      (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u + 2 * u)
  refine le_trans ?_ h5
  rw [sum_sub_distrib, sum_const, offDiag_card, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _)]
  have e : P.card = pp N w Y := rfl
  rw [e]
  have e1 : (cQ N Y / u : ℚ) * u = cQ N Y := div_mul_cancel₀ _ hu.ne'
  have e2 : (cE N Y / u : ℚ) * u = cE N Y := div_mul_cancel₀ _ hu.ne'
  push_cast
  nlinarith

/-- Triples with three vertices of weight two. -/
lemma heavy_le {Y₁ Y₂ : N.P} (hne : Y₁ ≠ Y₂) {f : ℕ}
    (hf : pp N w Y₁ + pp N w Y₂ + f = (univ.filter fun x => w x = 2).card) :
    ((univ.filter fun t => ∀ x ∈ τ t, w x = 2).card : ℚ) / u ≤
      cE N Y₁ / u + cE N Y₂ / u + cL N Y₁ / u + cL N Y₂ / u + f * (2 * n - 2) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set F := univ.filter fun x => w x = 2 ∧ N.π x ≠ Y₁ ∧ N.π x ≠ Y₂ with hF
  have hFc : F.card = f := by
    have e : (univ.filter fun x => w x = 2) = ((univ.filter fun x => N.π x = Y₁ ∧ w x = 2) ∪
        (univ.filter fun x => N.π x = Y₂ ∧ w x = 2)) ∪ F := by
      ext x; simp only [hF, mem_union, mem_filter, mem_univ, true_and]; tauto
    rw [e, card_union_of_disjoint, card_union_of_disjoint] at hf
    · simp only [pp] at hf; omega
    · rw [disjoint_left]; intro x h1 h2
      exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
    · rw [disjoint_left]; intro x h1 h2
      simp only [hF, mem_union, mem_filter, mem_univ, true_and] at h1 h2; tauto
  have h1 : (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card ≤
      cE N Y₁ + cE N Y₂ + cL N Y₁ + cL N Y₂ + ∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card := by
    simp only [card_filter]
    rw [sum_comm (s := F), cE, cE, cL, cL, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases ht : ∀ x ∈ τ t, w x = 2
    swap
    · rw [ite_eq_right ht]; exact Nat.zero_le _
    rw [ite_eq_left ht]
    by_cases hx : ∃ x ∈ τ t, x ∈ F
    · obtain ⟨x, hx, hxF⟩ := hx
      have := single_le_sum (f := fun x => if x ∈ τ t then 1 else 0) (fun _ _ => Nat.zero_le _) hxF
      simp only [hx, ite_true] at this
      omega
    push Not at hx
    have h2 : ∀ x ∈ τ t, N.π x = Y₁ ∨ N.π x = Y₂ := fun x h => by
      have := hx x h
      simp only [hF, mem_filter, mem_univ, true_and, ht x h] at this; tauto
    have h3 : ct N Y₁ t + ct N Y₂ t = 3 := by
      rw [← H.card3 t, ct, ct, ← card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (h2 x h).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
      · rw [disjoint_left]; intro x h1 h2
        exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    have h4 : 0 < ct N Y₁ t → 0 < ct N Y₂ t → (im N t).card = 2 := by
      intro a b
      have : im N t = {Y₁, Y₂} := by
        apply Subset.antisymm
        · intro Z hZ
          obtain ⟨x, hx, rfl⟩ := (mem_im N).1 hZ
          simpa using h2 x hx
        · intro Z hZ
          rcases mem_insert.1 hZ with rfl | hZ
          · exact (ct_pos N).1 a
          · rw [mem_singleton.1 hZ]; exact (ct_pos N).1 b
      rw [this, card_pair hne]
    have : ct N Y₁ t ≤ 3 := by omega
    have h5 : ct N Y₂ t = 3 - ct N Y₁ t := by omega
    rw [h5] at h4 ⊢
    generalize ct N Y₁ t = k at *
    interval_cases k
    · simp
    · simp [h4 (by norm_num) (by norm_num)]
    · simp [h4 (by norm_num) (by norm_num)]
    · simp
  have h2 : (∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card : ℕ) + 2 * u * f = f * (u * (n * 2)) := by
    rw [← hFc, mul_comm (2 * u), ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← smul_eq_mul F.card, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have := H.deg x
    rw [(mem_filter.1 hx).2.1] at this
    simpa using this
  have h1' : ((univ.filter fun t => ∀ x ∈ τ t, w x = 2).card : ℚ) ≤
      cE N Y₁ + cE N Y₂ + cL N Y₁ + cL N Y₂ + (∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card : ℕ) := by
    exact_mod_cast h1
  have h2' : ((∑ x ∈ F, (univ.filter fun t => x ∈ τ t).card : ℕ) : ℚ) + 2 * u * f = f * (u * (n * 2)) := by
    exact_mod_cast h2
  rw [div_le_iff₀ hu]
  have e : ∀ k : ℕ, (k / u : ℚ) * u = k := fun k => div_mul_cancel₀ _ hu.ne'
  simp only [add_mul, e]
  nlinarith

/-- **Lemma 3.** A normal form with constant 2 has only parts with one vertex. -/
theorem normal_two (hn : 27 ≤ n)
    (hsym : ∑ x ∈ univ.filter (fun x => w x = 2), ∑ y ∈ (univ.filter fun x => w x = 2).erase x,
      ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card - 2 * u) ≤
        3 * (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card) : Function.Injective N.π := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h26 : 26 ≤ n := by omega
  by_cases hE : ∃ B ∈ big N, Exc N w n B
  · obtain ⟨B, hB, eB⟩ := hE
    exact exc_case H N h26 rfl hB eB
  push Not at hE
  exfalso
  obtain ⟨Y₁, Y₂, hne, g1, g2, hm⟩ := two_huge H N h26 rfl hE
  obtain ⟨C₁, -, -⟩ := huge_X H N h26 g1
  obtain ⟨C₂, -, -⟩ := huge_X H N h26 g2
  rw [hX, hX, ite_eq_left g1, ite_eq_left g2, gX, gX] at hm
  obtain ⟨a1, -, b1⟩ := part_X H N Y₁
  obtain ⟨a2, -, b2⟩ := part_X H N Y₂
  set W := univ.filter fun x => w x = 2 with hW
  have hdis : Disjoint (univ.filter fun x => N.π x = Y₁ ∧ w x = 2) (univ.filter fun x => N.π x = Y₂ ∧ w x = 2) := by
    rw [disjoint_left]; intro x h1 h2
    exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)
  obtain ⟨f, hf⟩ : ∃ f, pp N w Y₁ + pp N w Y₂ + f = W.card := by
    have : pp N w Y₁ + pp N w Y₂ ≤ W.card := by
      rw [pp, pp, ← card_union_of_disjoint hdis]
      refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hx with h | h
      exacts [(mem_filter.1 h).2.2, (mem_filter.1 h).2.2]
    exact ⟨W.card - (pp N w Y₁ + pp N w Y₂), by omega⟩
  have hv := heavy_le H N hne hf
  have k1 := pairs_ge H N Y₁
  have k2 := pairs_ge H N Y₂
  rw [erase_sum] at hsym
  have k3 : ∑ x ∈ (univ.filter fun x => N.π x = Y₁ ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) +
      ∑ x ∈ (univ.filter fun x => N.π x = Y₂ ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) ≤
      3 * (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card := by
    refine le_trans ?_ hsym
    rw [← sum_union]
    · refine sum_le_sum_of_subset (union_subset (offDiag_mono ?_) (offDiag_mono ?_)) <;>
        exact fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
    · rw [disjoint_left]; intro x h1 h2
      exact disjoint_left.1 hdis (mem_offDiag.1 h1).1 (mem_offDiag.1 h2).1
  have k3' : ((∑ x ∈ (univ.filter fun x => N.π x = Y₁ ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) : ℕ) : ℚ) +
      ((∑ x ∈ (univ.filter fun x => N.π x = Y₂ ∧ w x = 2).offDiag,
      ((univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card - 2 * u) : ℕ) : ℚ) ≤
      3 * ((univ.filter fun t => ∀ x ∈ τ t, w x = 2).card : ℚ) := by exact_mod_cast k3
  have k4 := le_trans (add_le_add k1 k2) k3'
  rw [← add_mul, ← le_div_iff₀ hu, mul_div_assoc] at k4
  have k5 := le_trans k4 (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℚ) ≤ 3))
  obtain ⟨s₁, hs₁⟩ := Nat.exists_eq_add_of_le (pp_le (w := w) N Y₁)
  obtain ⟨s₂, hs₂⟩ := Nat.exists_eq_add_of_le (pp_le (w := w) N Y₂)
  rw [hs₁] at a1 b1 hm k5
  rw [hs₂] at a2 b2 hm k5
  push_cast at a1 b1 a2 b2 hm k5
  refine two_arith (n := n) (s₁ := s₁) (s₂ := s₂) (p₁ := pp N w Y₁) (p₂ := pp N w Y₂) (f := f)
    (E₁ := cE N Y₁ / u) (E₂ := cE N Y₂ / u) (L₁ := cL N Y₁ / u) (L₂ := cL N Y₂ / u) (T₁ := tt N Y₁ / u)
    (T₂ := tt N Y₂ / u) hn (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) ?_ ?_ ?_ C₁ C₂ (by have : W.card ≤ n := H.two; omega) ?_
  · linarith
  · linarith
  · linarith
  · linarith

end Straight.Count
