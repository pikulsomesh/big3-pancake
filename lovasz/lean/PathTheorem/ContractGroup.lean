import PathTheorem.Contract
import HardCase.TheoremL

/-! The Contraction Lemma of `lovasz/CYCLES.md` for the triples of a group. -/

namespace PathTheorem

universe u

open Finset HardCase Pts
open Classical

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {m : ℕ}

/-- Hypothesis (H) without the bound on `m = |bc|`: `D ∩ aDa = 1`, where `|D| = 2m`. -/
structure Free2 (a b c : G) (D : Subgroup G) (m : ℕ) : Prop extends Pts a b c D where
  free : ∀ x ∈ D, a * x * a ∈ D → x = 1
  cardD : Nat.card D = 2 * m

namespace Free2
variable (H : Free2 a b c D m)
include H

omit [Fintype G] in
lemma deg_two_m : (nbrs a D).ncard = 2 * m := by
  have h : nbrs a D = Set.range fun x : D => ((x.1 * a : G) : G ⧸ D) := by
    ext p; simp only [nbrs, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, exists_prop]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  have hinj : Function.Injective fun x : D => ((x.1 * a : G) : G ⧸ D) := by
    intro x y hxy
    have h1 := QuotientGroup.eq.1 hxy
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
    have h2 : (x.1 * a)⁻¹ * (y.1 * a) = a * (x.1⁻¹ * y.1) * a := by
      rw [mul_inv_rev, ia]; group
    rw [h2] at h1
    have := H.free _ (D.mul_mem (D.inv_mem x.2) y.2) h1
    exact Subtype.ext (inv_mul_eq_one.1 this)
  rw [h, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, H.cardD]

lemma mpos : 0 < m := by
  have : 0 < Nat.card D := Nat.card_pos
  have := H.cardD
  omega

/-- Two points lie on at most one common triple. -/
lemma cod_le {p q : G ⧸ D} (h : p ≠ q) : cod a b D p q ≤ 6 := by
  have h1 := H.codeg_le p q h
  rw [H.deg_two_m, H.cardD] at h1
  have := H.mpos
  by_contra h2
  push Not at h2
  have := Nat.mul_le_mul_left (2 * m) (Nat.succ_le_of_lt h2)
  omega

omit H in
lemma cod_comm (p q : G ⧸ D) : cod a b D p q = cod a b D q p := by
  unfold cod; congr 1; ext g; simp [and_comm]

lemma sum_cod (p : G ⧸ D) : ∑ q ∈ univ.erase p, cod a b D p q = 12 * m := by
  have h1 : ∑ q, cod a b D p q = 3 * (univ.filter fun g => p ∈ tri a b D g).card := by
    simp only [cod, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : p ∈ tri a b D g
    · simp only [h, true_and, ite_true]
      rw [← card_filter, mul_one, ← H.tri_card g]
      congr 1; ext q; simp
    · simp [h]
  have h2 : cod a b D p p = (univ.filter fun g => p ∈ tri a b D g).card := by
    unfold cod; congr 1; ext g; simp
  rw [← sum_erase_add _ _ (mem_univ p), h2, H.deg_eq, H.cardD] at h1
  omega

/-- The first cut bound: a set of `k` points has at least `k(2m - k + 1)` leaving edges. -/
lemma cut_small (A : Finset (G ⧸ D)) :
    6 * (m * A.card) + 3 * A.card ≤ cr a b D A + 3 * (A.card * A.card) := by
  have h1 := H.cr_pairs A
  have h2 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q ≤ A.card * ((A.card - 1) * 6) := by
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    rw [← card_erase_of_mem hp]
    exact sum_le_card_nsmul _ _ _ fun q hq => H.cod_le (ne_of_mem_erase hq).symm
  rw [H.cardD] at h1
  rcases Nat.eq_zero_or_pos A.card with h | h
  · simp [h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    rw [hk] at h1 h2 ⊢
    simp only [zero_add, Nat.add_sub_cancel] at h1 h2 ⊢
    nlinarith

/-- The second cut bound, for sets that have, as well as their complements, at least `2m/3` points.
The number `K` need only be a bound for small sets and for sets without edges inside. -/
theorem cut_gen (hm : 4 ≤ m) {K : ℕ}
    (hK : ∀ i, 2 * m ≤ 3 * i → 3 * i + 1 < 4 * m → K + 3 * (i * i) ≤ 6 * (m * i) + 3 * i)
    (hK' : ∀ i, 2 * m ≤ 3 * i → K ≤ 6 * (m * i))
    (A : Finset (G ⧸ D)) (hA : 2 * m ≤ 3 * A.card)
    (hA' : 2 * m ≤ 3 * Aᶜ.card) : K ≤ cr a b D A := by
  by_contra hcon
  push Not at hcon
  let 𝓕 : Finset (Finset (G ⧸ D)) := univ.filter fun A =>
    2 * m ≤ 3 * A.card ∧ 2 * m ≤ 3 * Aᶜ.card ∧ cr a b D A < K
  let M := Fintype.card (G ⧸ D) + 1
  obtain ⟨A, hAF, hmin⟩ := exists_min_image 𝓕 (fun A => cr a b D A * M + A.card)
    ⟨A, mem_filter.2 ⟨mem_univ _, hA, hA', hcon⟩⟩
  obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hAF
  have hlt : ∀ B : Finset (G ⧸ D), B.card < M := fun B => Nat.lt_succ_of_le (card_le_univ B)
  have hle : ∀ B : Finset (G ⧸ D), 2 * m ≤ 3 * B.card → 2 * m ≤ 3 * Bᶜ.card →
      cr a b D A ≤ cr a b D B ∧ (B.card < A.card → cr a b D A < cr a b D B) := by
    intro B h1 h2
    by_cases h3 : cr a b D B < K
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
  have hsize : 4 * m ≤ 3 * A.card + 1 := by
    by_contra h
    push Not at h
    have h1 := H.cut_small A
    have h2 := hK _ k1 h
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
    have comp : ∀ C : Finset (G ⧸ D), C ⊆ A → 2 * m ≤ 3 * Cᶜ.card := fun C hC =>
      k2.trans (Nat.mul_le_mul_left _ (card_le_card (compl_subset_compl.2 hC)))
    by_cases h3 : 2 * m ≤ 3 * (A ∩ B).card
    · have s1 := cr_union (a := a) (b := b) A B
      have s2 := (hle (A ∩ B) h3 (comp _ inter_subset_left)).2 c5
      have c6 := card_add_card_compl (A ∪ B)
      have s3 := (hle (A ∪ B) (by omega) (by omega)).1
      omega
    · have s1 := cr_sdiff (a := a) (b := b) A B
      have s2 := (hle (A \ B) (by omega) (comp _ sdiff_subset)).2 (by omega)
      have s3 := (hle (B \ A) (by omega) (by
        refine k1.trans (Nat.mul_le_mul_left _ (card_le_card fun q hq => ?_))
        rw [mem_compl, mem_sdiff]; tauto)).2 (by omega)
      omega
  have htr' : ∀ x : G, (∃ p, p ∈ A ∧ x • p ∈ A) → ∀ q ∈ A, x • q ∈ A := by
    rintro x ⟨p, hp, hp'⟩ q hq
    have := htr x ⟨x • p, hp', mem_image_of_mem _ hp⟩
    rw [← this]; exact mem_image_of_mem _ hq
  by_cases hin : ∃ g : G, (g : G ⧸ D) ∈ A ∧ ((g * a : G) : G ⧸ D) ∈ A
  · obtain ⟨g₀, h1, h2⟩ := hin
    have hall := H.all_of_closed (fun p => p ∈ A) (fun g hg => by
      have e1 : (g * g₀⁻¹) • ((g₀ : G) : G ⧸ D) = (g : G) := by
        rw [Pts.smul_mk, inv_mul_cancel_right]
      have e2 : (g * g₀⁻¹) • ((g₀ * a : G) : G ⧸ D) = (g * a : G) := by
        rw [Pts.smul_mk, mul_assoc g, inv_mul_cancel_left]
      have := htr' (g * g₀⁻¹) ⟨_, h1, by rw [e1]; exact hg⟩ _ h2
      rwa [e2] at this) h1
    have : Aᶜ = ∅ := by ext p; simp [hall p]
    rw [this] at k2; simp at k2; omega
  · push Not at hin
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
    have h2 := hK' _ k1
    have h3 : A.card * (3 * (2 * m)) = 6 * (m * A.card) := by ring
    rw [h0, H.cardD, add_zero] at h1
    omega

/-- At least `8m²/9` edges leave a set if it and its complement have at least `2m/3` points. -/
theorem cut_large (hm : 18 ≤ m) (A : Finset (G ⧸ D)) (hA : 2 * m ≤ 3 * A.card)
    (hA' : 2 * m ≤ 3 * Aᶜ.card) : 8 * (m * m) ≤ 3 * cr a b D A := by
  have := H.cut_gen (K := (8 * (m * m) + 2) / 3) (by omega) (fun i h1 h2 => ?_)
    (fun i h1 => ?_) A hA hA'
  · omega
  · have : 8 * (m * m) + 2 + 9 * (i * i) ≤ 18 * (m * i) + 9 * i := by
      zify at h1 h2 hm ⊢
      nlinarith
    omega
  · have : 8 * (m * m) + 2 ≤ 18 * (m * i) := by nlinarith
    omega

end Free2

end PathTheorem
