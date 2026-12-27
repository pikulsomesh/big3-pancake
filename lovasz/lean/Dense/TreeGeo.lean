import ManyNeighbours.Geo

/-! Points and lines with three points where two points of a line have few common neighbours:
neighbour sets of the points of a line. -/

namespace Dense

universe u

set_option linter.unusedSectionVars false

open Finset ManyNeighbours
open Classical

/-- Lines with three points, at most `m` lines at a point, two points on at most one line. -/
structure GeoL {P T : Type u} [Fintype P] [Fintype T] (tr : T → Finset P) (m : ℕ) : Prop where
  card3 : ∀ t, (tr t).card = 3
  deg : ∀ p, (univ.filter fun t => p ∈ tr t).card ≤ m
  two : ∀ {p q t t'}, p ≠ q → p ∈ tr t → q ∈ tr t → p ∈ tr t' → q ∈ tr t' → t = t'

/-- Common neighbours. -/
noncomputable def com {P T : Type u} [Fintype P] (tr : T → Finset P) (p q : P) : Finset P :=
  univ.filter fun r => (∃ t, p ∈ tr t ∧ r ∈ tr t ∧ r ≠ p) ∧ ∃ t, q ∈ tr t ∧ r ∈ tr t ∧ r ≠ q

variable {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m : ℕ}

lemma mem_com {p q r : P} : r ∈ com tr p q ↔
    (∃ t, p ∈ tr t ∧ r ∈ tr t ∧ r ≠ p) ∧ ∃ t, q ∈ tr t ∧ r ∈ tr t ∧ r ≠ q := by
  simp [com]

section
variable (Γ : GeoL tr m) {A : Finset P} {F : Finset T} {pr : T → Finset P} (K : Host tr A F pr)

include Γ K

lemma nF_card (v : P) : (nF F pr v).card = dF F pr v := by
  rw [nF, card_biUnion, dF, card_eq_sum_ones]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    rw [card_erase_of_mem h2, K.two t h1]
  · intro t ht t' ht' hne
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 ht')
    refine disjoint_left.2 fun p hp hp' => hne ?_
    obtain ⟨h3, h4⟩ := mem_erase.1 hp
    exact Γ.two h3 (K.sub t h1 h4) (K.sub t h1 h2) (K.sub t' h1' (mem_erase.1 hp').2)
      (K.sub t' h1' h2')

lemma dF_le (v : P) : dF F pr v ≤ m := by
  refine le_trans (card_le_card fun t ht => ?_) (Γ.deg v)
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨mem_univ _, K.sub t h1 h2⟩

variable {zz : T → P} (hz : ∀ t ∈ F, zz t ∈ tr t ∧ zz t ∉ A)
include hz

lemma nz_card (z : P) : (nz F pr zz z).card = 2 * gz F zz z := by
  rw [nz, card_biUnion, gz, mul_comm, ← smul_eq_mul, ← sum_const]
  · exact sum_congr rfl fun t ht => K.two t (mem_filter.1 ht).1
  · intro t ht t' ht' hne
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 ht')
    refine disjoint_left.2 fun p hp hp' => hne ?_
    exact Γ.two (pr_ne K hz h1 hp) (K.sub t h1 hp) (hz t h1).1 (K.sub t' h1' hp')
      (by rw [h2, ← h2']; exact (hz t' h1').1)

omit K in
lemma gz_le (z : P) : gz F zz z ≤ m := by
  refine le_trans (card_le_card fun t ht => ?_) (Γ.deg z)
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨mem_univ _, h2 ▸ (hz t h1).1⟩

end

section
variable (Γ : GeoL tr m) {A : Finset P} {F Gd : Finset T} {pr : T → Finset P} (K : Host tr A F pr)
  (hG : Gd ⊆ F) {zz : T → P} (hz : ∀ t ∈ Gd, zz t ∈ tr t ∧ zz t ∉ A) {L : ℕ}
  (hL : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → (com tr p q).card ≤ L)

include Γ K hG hz hL

/-- **(5)**: the pairs at the outer point, and the points paired with the two inner points. -/
lemma five {t : T} (ht : t ∈ Gd) :
    2 * gz Gd zz (zz t) + ∑ v ∈ pr t, dF F pr v ≤ A.card + 3 * L := by
  have K' := host_sub K hG
  obtain ⟨S, R, hSR, he⟩ := card_eq_two.1 (K'.two t ht)
  have hS : S ∈ pr t := by rw [he]; simp
  have hR : R ∈ pr t := by rw [he]; simp
  rw [he, sum_pair hSR, ← nF_card Γ K, ← nF_card Γ K, ← nz_card Γ K' hz]
  have nb1 : ∀ {v p}, p ∈ nF F pr v → ∃ t, v ∈ tr t ∧ p ∈ tr t ∧ p ≠ v := fun h => by
    obtain ⟨t, h1, h2, h3, h4⟩ := mem_nF.1 h
    exact ⟨t, K.sub t h1 h2, K.sub t h1 h3, h4⟩
  have nb2 : ∀ {z p}, p ∈ nz Gd pr zz z → ∃ t, z ∈ tr t ∧ p ∈ tr t ∧ p ≠ z := fun h => by
    obtain ⟨t, h1, h2, h3⟩ := mem_nz.1 h
    exact ⟨t, h2 ▸ (hz t h1).1, K'.sub t h1 h3, h2 ▸ pr_ne K' hz h1 h3⟩
  have i1 : (nF F pr S ∩ nF F pr R).card ≤ L :=
    (card_le_card fun p hp => mem_com.2 ⟨nb1 (mem_inter.1 hp).1,
      nb1 (mem_inter.1 hp).2⟩).trans (hL t S (K'.sub t ht hS) R (K'.sub t ht hR) hSR)
  have i2 : ∀ {S}, S ∈ pr t → (nz Gd pr zz (zz t) ∩ nF F pr S).card ≤ L := fun {S} hS =>
    (card_le_card fun p hp => mem_com.2 ⟨nb2 (mem_inter.1 hp).1,
      nb1 (mem_inter.1 hp).2⟩).trans (hL t _ (hz t ht).1 S (K'.sub t ht hS) (pr_ne K' hz ht hS).symm)
  have i3 := i2 hS
  have i4 := i2 hR
  have u1 := card_union_add_card_inter (nF F pr S) (nF F pr R)
  have u2 := card_union_add_card_inter (nz Gd pr zz (zz t)) (nF F pr S ∪ nF F pr R)
  have u3 : (nz Gd pr zz (zz t) ∩ (nF F pr S ∪ nF F pr R)).card ≤ L + L := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add i3 i4)
  have u4 : (nz Gd pr zz (zz t) ∪ (nF F pr S ∪ nF F pr R)).card ≤ A.card :=
    card_le_card (union_subset (nz_sub K' _) (union_subset (nF_sub K _) (nF_sub K _)))
  omega

/-- **(6)**. -/
theorem six {Z : Finset P} (hZ : ∀ t ∈ Gd, zz t ∈ Z) {n : P → ℕ} {ν l : ℕ} (hn : ∑ z ∈ Z, n z ≤ ν)
    (hd : ∀ t ∈ Gd, m ≤ gz Gd zz (zz t) + n (zz t) + l) :
    2 * (Gd.card : ℚ) * (m - l) - 2 * m * ν + 2 * m * Gd.card + 2 * m * F.card -
      m * m * A.card ≤ Gd.card * (A.card + 3 * L) := by
  have K' := host_sub K hG
  have h1 : ∑ t ∈ Gd, (2 * gz Gd zz (zz t) + ∑ v ∈ pr t, dF F pr v) ≤
      Gd.card * (A.card + 3 * L) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun t ht => five Γ K hG hz hL ht
  have h1' : 2 * ∑ t ∈ Gd, (gz Gd zz (zz t) : ℚ) + ∑ t ∈ Gd, ∑ v ∈ pr t, (dF F pr v : ℚ) ≤
      Gd.card * (A.card + 3 * L) := by
    rw [sum_add_distrib, ← mul_sum] at h1; exact_mod_cast h1
  have h2 : ∑ t ∈ Gd, ∑ v ∈ pr t, (dF F pr v : ℚ) =
      ∑ v ∈ A, (dF Gd pr v : ℚ) * dF F pr v := by
    have : ∀ v, (dF Gd pr v : ℚ) * dF F pr v = ∑ t ∈ Gd, if v ∈ pr t then (dF F pr v : ℚ) else 0 := by
      intro v; rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext v; simp only [mem_filter]
    exact ⟨fun h => ⟨K'.subA t ht h, h⟩, fun h => h.2⟩
  have h3 : ∑ v ∈ A, ((m : ℚ) * dF Gd pr v + m * dF F pr v - m * m) ≤
      ∑ v ∈ A, (dF Gd pr v : ℚ) * dF F pr v := by
    refine sum_le_sum fun v _ => ?_
    have a1 : (dF Gd pr v : ℚ) ≤ m := by exact_mod_cast dF_le Γ K' v
    have a2 : (dF F pr v : ℚ) ≤ m := by exact_mod_cast dF_le Γ K v
    nlinarith
  have e1 : ∑ v ∈ A, (dF Gd pr v : ℚ) = 2 * Gd.card := by exact_mod_cast sum_dF K'
  have e2 : ∑ v ∈ A, (dF F pr v : ℚ) = 2 * F.card := by exact_mod_cast sum_dF K
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, e1, e2, sum_const, nsmul_eq_mul] at h3
  have h4 : ∑ t ∈ Gd, n (zz t) ≤ m * ν := by
    have : ∑ t ∈ Gd, n (zz t) = ∑ z ∈ Z, gz Gd zz z * n z := by
      rw [← sum_fiberwise_of_maps_to hZ]
      refine sum_congr rfl fun z _ => ?_
      rw [gz, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]
    rw [this]
    calc _ ≤ ∑ z ∈ Z, m * n z := sum_le_sum fun z _ => Nat.mul_le_mul_right _ (gz_le Γ hz z)
      _ = m * ∑ z ∈ Z, n z := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  have h4' : ∑ t ∈ Gd, (n (zz t) : ℚ) ≤ m * ν := by exact_mod_cast h4
  have h5 : ∑ t ∈ Gd, ((m : ℚ) - l - n (zz t)) ≤ ∑ t ∈ Gd, (gz Gd zz (zz t) : ℚ) := by
    refine sum_le_sum fun t ht => ?_
    have : (m : ℚ) ≤ gz Gd zz (zz t) + n (zz t) + l := by exact_mod_cast hd t ht
    linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h5
  rw [h2] at h1'
  linarith

end

end Dense
