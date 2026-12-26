import HardCase.TheoremL

/-! More cut bounds: Lemma 1″ of `lovasz/EVEN.md` and Lemma 1′ of `lovasz/UNIFORM.md`. -/

namespace HardCase

universe u

open Finset
open Classical

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

namespace Pts
variable (H : Pts a b c D)
include H

/-- The common argument of the cut bounds: a bound for the sets of `k` to `2k - 2` points gives a
bound for all sets with at least `k` points inside and outside. -/
theorem cut_general {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k * (3 * Nat.card D))
    (hsmall : ∀ A : Finset (G ⧸ D), k ≤ A.card → k ≤ Aᶜ.card → A.card + 2 ≤ 2 * k →
      t ≤ cr a b D A)
    (A : Finset (G ⧸ D)) (hA : k ≤ A.card) (hA' : k ≤ Aᶜ.card) : t ≤ cr a b D A := by
  by_contra hcon
  push Not at hcon
  let 𝓕 : Finset (Finset (G ⧸ D)) := univ.filter fun A =>
    k ≤ A.card ∧ k ≤ Aᶜ.card ∧ cr a b D A < t
  let M := Fintype.card (G ⧸ D) + 1
  obtain ⟨A, hAF, hmin⟩ := exists_min_image 𝓕 (fun A => cr a b D A * M + A.card)
    ⟨A, mem_filter.2 ⟨mem_univ _, hA, hA', hcon⟩⟩
  obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hAF
  have hlt : ∀ B : Finset (G ⧸ D), B.card < M := fun B => Nat.lt_succ_of_le (card_le_univ B)
  have hle : ∀ B : Finset (G ⧸ D), k ≤ B.card → k ≤ Bᶜ.card → cr a b D A ≤ cr a b D B ∧
      (B.card < A.card → cr a b D A < cr a b D B) := by
    intro B h1 h2
    by_cases h3 : cr a b D B < t
    · have h4 := hmin B (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
      have h5 := hlt B
      have h6 := hlt A
      constructor
      · by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        rw [Nat.succ_mul] at this
        omega
      · intro h8
        by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        omega
    · exact ⟨by omega, fun _ => by omega⟩
  have hcc := card_add_card_compl A
  have hAc : A.card ≤ Aᶜ.card := by
    by_contra h
    have := (hle Aᶜ k2 (by rwa [compl_compl])).2 (by omega)
    rw [cr_compl] at this
    omega
  -- translates are equal or disjoint
  have hsize : 2 * k ≤ A.card + 1 := by
    by_contra h
    have := hsmall A k1 k2 (by omega)
    omega
  have htr : ∀ x : G, (∃ p, p ∈ A ∧ p ∈ A.image fun p => x • p) →
      (A.image fun p => x • p) = A := by
    rintro x ⟨p, hp, hp'⟩
    by_contra hne
    set B := A.image fun p => x • p with hB
    have hBc : B.card = A.card := card_image_of_injective _ (MulAction.injective x)
    have hBcr : cr a b D B = cr a b D A := cr_smul x A
    have c1 := card_union_add_card_inter A B
    have c2 := card_sdiff_add_card_inter A B
    have c3 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at c3
    have c4 : 0 < (A ∩ B).card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
    have c5 : (A ∩ B).card < A.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
      exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hBc.le).symm
    have comp : ∀ C : Finset (G ⧸ D), C ⊆ A → k ≤ Cᶜ.card := fun C hC =>
      k2.trans (card_le_card (compl_subset_compl.2 hC))
    by_cases h3 : k ≤ (A ∩ B).card
    · have s1 := cr_union (a := a) (b := b) A B
      have s2 := (hle (A ∩ B) h3 (comp _ inter_subset_left)).2 c5
      have c6 := card_add_card_compl (A ∪ B)
      have s3 := (hle (A ∪ B) (by omega) (by omega)).1
      omega
    · have s1 := cr_sdiff (a := a) (b := b) A B
      have s2 := (hle (A \ B) (by omega) (comp _ sdiff_subset)).2 (by omega)
      have s3 := (hle (B \ A) (by omega) (by
        refine k1.trans (card_le_card fun q hq => ?_)
        rw [mem_compl, mem_sdiff]; tauto)).2 (by omega)
      omega
  have htr' : ∀ x : G, (∃ p, p ∈ A ∧ x • p ∈ A) → ∀ q ∈ A, x • q ∈ A := by
    rintro x ⟨p, hp, hp'⟩ q hq
    have := htr x ⟨x • p, hp', mem_image_of_mem _ hp⟩
    rw [← this]; exact mem_image_of_mem _ hq
  by_cases hin : ∃ g : G, (g : G ⧸ D) ∈ A ∧ ((g * a : G) : G ⧸ D) ∈ A
  · -- then `A` is everything
    obtain ⟨g₀, h1, h2⟩ := hin
    have hall := H.all_of_closed (fun p => p ∈ A) (fun g hg => by
      have e1 : (g * g₀⁻¹) • ((g₀ : G) : G ⧸ D) = (g : G) := by
        rw [smul_mk, inv_mul_cancel_right]
      have e2 : (g * g₀⁻¹) • ((g₀ * a : G) : G ⧸ D) = (g * a : G) := by
        rw [smul_mk, mul_assoc g, inv_mul_cancel_left]
      have := htr' (g * g₀⁻¹) ⟨_, h1, by rw [e1]; exact hg⟩ _ h2
      rwa [e2] at this) h1
    have : Aᶜ = ∅ := by ext p; simp [hall p]
    rw [this, card_empty] at k2; omega
  · -- `A` is independent
    push Not at hin
    have h0 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = 0 := by
      refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
      rw [cod, card_eq_zero, filter_eq_empty_iff]
      rintro g - ⟨hp', hq'⟩
      obtain ⟨h, rfl, ht⟩ := H.exists_flag hp'
      rw [← ht] at hq'
      simp only [tri, mem_insert, mem_singleton] at hq'
      rcases hq' with e | e | e
      · exact ne_of_mem_erase hq e
      · exact hin h hp (e ▸ mem_of_mem_erase hq)
      · refine hin (h * b) (by rwa [H.pb]) (e ▸ mem_of_mem_erase hq)
    have h1 := H.cr_pairs A
    rw [h0, add_zero] at h1
    have := Nat.mul_le_mul_right (3 * Nat.card D) k1
    omega

/-- **Lemma 1″** of `EVEN.md`: if `A` and its complement have at least `d/3` points, at least
`2dm/9` triples cross. -/
theorem cut_ninth (hd : 0 < (nbrs a D).ncard) (A : Finset (G ⧸ D))
    (hA : (nbrs a D).ncard ≤ 3 * A.card) (hA' : (nbrs a D).ncard ≤ 3 * Aᶜ.card) :
    2 * (nbrs a D).ncard * (3 * Nat.card D) ≤ 9 * cr a b D A := by
  have hge := fun A => H.cr_ge (A := A)
  set d := (nbrs a D).ncard with hdd
  set m := 3 * Nat.card D with hm
  have key : (2 * d * m + 8) / 9 ≤ cr a b D A := by
    refine H.cut_general (k := (d + 2) / 3) (t := (2 * d * m + 8) / 9) (by omega) ?_ ?_ A
      (by omega) (by omega)
    · rw [← hm]
      have h1 : 2 * d ≤ 9 * ((d + 2) / 3) := by omega
      have h2 := Nat.mul_le_mul_right m h1
      have h3 : 9 * ((d + 2) / 3) * m = 9 * ((d + 2) / 3 * m) := by ring
      omega
    · intro A h1 h2 h3
      have h4 := hge A
      have h5 : d ≤ 3 * A.card := by omega
      have h6 : 3 * A.card + 2 ≤ 2 * d := by omega
      have h7 : 1 ≤ A.card := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h7
      rw [hn] at h4 h5 h6
      rw [Nat.add_sub_cancel_left] at h4
      have h8 : 2 * d * d ≤ 9 * ((1 + n) * (d - n)) := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show n ≤ d by omega)
        rw [he] at h5 h6 ⊢
        rw [Nat.add_sub_cancel_left]
        zify at h5 h6 ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
      have h9 : (1 + n) * (d - n) * m ≤ cr a b D A * d := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show n ≤ d by omega)
        rw [he] at h4 ⊢
        rw [Nat.add_sub_cancel_left]
        nlinarith
      have h10 : 2 * d * m ≤ 9 * cr a b D A := by
        refine Nat.le_of_mul_le_mul_right ?_ hd
        calc 2 * d * m * d = 2 * d * d * m := by ring
          _ ≤ 9 * ((1 + n) * (d - n)) * m := Nat.mul_le_mul_right m h8
          _ = 9 * ((1 + n) * (d - n) * m) := by ring
          _ ≤ 9 * (cr a b D A * d) := Nat.mul_le_mul_left 9 h9
          _ = _ := by ring
      omega
  omega

/-- **Lemma 1′** of `UNIFORM.md`: `3d - 6` edges leave `A`. One edge is `m/d` triples. -/
theorem cut_edges (hd : 6 ≤ (nbrs a D).ncard) (A : Finset (G ⧸ D)) (hA : 3 ≤ A.card)
    (hA' : 3 ≤ Aᶜ.card) :
    (3 * (nbrs a D).ncard - 6) * (3 * Nat.card D) ≤ cr a b D A * (nbrs a D).ncard := by
  have hge := fun A => H.cr_ge (A := A)
  set d := (nbrs a D).ncard with hdd
  set m := 3 * Nat.card D with hm
  have key : ((3 * d - 6) * m + (d - 1)) / d ≤ cr a b D A := by
    refine H.cut_general (k := 3) (by omega) ?_ ?_ A hA hA'
    · rw [← hm]
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
      have h1 : (3 * d - 6) * m ≤ 3 * d * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (3 * m).succ * d = 3 * d * m + d := by rw [Nat.succ_mul]; ring
      omega
    · intro A h1 _ h3
      have h4 := hge A
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
      rw [Nat.succ_mul (cr a b D A)]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
      rw [he] at h4 ⊢
      rw [show 3 * (6 + e) - 6 = 12 + 3 * e by omega, show 6 + e - 1 = 5 + e by omega]
      rcases (by omega : A.card = 3 ∨ A.card = 4) with h5 | h5 <;> rw [h5] at h4 <;>
        norm_num at h4 <;> nlinarith [Nat.zero_le (e * m)]
  have h1 := Nat.lt_mul_div_succ ((3 * d - 6) * m + (d - 1)) (show 0 < d by omega)
  have h2 := Nat.mul_le_mul_left d key
  rw [Nat.mul_add] at h1
  rw [mul_comm (cr a b D A)]
  omega

end Pts

end HardCase
