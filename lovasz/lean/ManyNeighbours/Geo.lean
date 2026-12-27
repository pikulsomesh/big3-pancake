import ManyNeighbours.Count

/-! Points and lines with three points without triangles: neighbour sets of the points of a line
(`MANY_NEIGHBOURS.md`, (5) and (6)). -/

namespace ManyNeighbours

universe u

set_option linter.unusedSectionVars false

open Finset
open Classical

/-- Lines with three points, at most `m` lines at a point, two points on at most one line, and no
triangles. -/
structure Geo {P T : Type u} [Fintype P] [Fintype T] (tr : T → Finset P) (m : ℕ) : Prop where
  card3 : ∀ t, (tr t).card = 3
  deg : ∀ p, (univ.filter fun t => p ∈ tr t).card ≤ m
  two : ∀ {p q t t'}, p ≠ q → p ∈ tr t → q ∈ tr t → p ∈ tr t' → q ∈ tr t' → t = t'
  tri : ∀ {p q r t₁ t₂ t₃}, p ≠ q → q ≠ r → r ≠ p → p ∈ tr t₁ → q ∈ tr t₁ → q ∈ tr t₂ →
    r ∈ tr t₂ → r ∈ tr t₃ → p ∈ tr t₃ → t₁ = t₂

/-- Every line of `F` has a pair `pr t` of points in `A`. -/
structure Host {P T : Type u} (tr : T → Finset P) (A : Finset P) (F : Finset T)
    (pr : T → Finset P) : Prop where
  sub : ∀ t ∈ F, pr t ⊆ tr t
  subA : ∀ t ∈ F, pr t ⊆ A
  two : ∀ t ∈ F, (pr t).card = 2

variable {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m : ℕ}

/-- the lines of `F` whose pair contains `v` -/
noncomputable def dF (F : Finset T) (pr : T → Finset P) (v : P) : ℕ :=
  (F.filter fun t => v ∈ pr t).card
/-- the points paired with `v` -/
noncomputable def nF (F : Finset T) (pr : T → Finset P) (v : P) : Finset P :=
  (F.filter fun t => v ∈ pr t).biUnion fun t => (pr t).erase v
/-- the lines of `F` with outer point `z` -/
noncomputable def gz (F : Finset T) (zz : T → P) (z : P) : ℕ := (F.filter fun t => zz t = z).card
/-- the pairs of the lines of `F` with outer point `z` -/
noncomputable def nz (F : Finset T) (pr : T → Finset P) (zz : T → P) (z : P) : Finset P :=
  (F.filter fun t => zz t = z).biUnion pr

lemma mem_nF {F : Finset T} {pr : T → Finset P} {v p : P} :
    p ∈ nF F pr v ↔ ∃ t ∈ F, v ∈ pr t ∧ p ∈ pr t ∧ p ≠ v := by
  simp only [nF, mem_biUnion, mem_filter, mem_erase]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3, h4⟩; exact ⟨t, h1, h2, h4, h3⟩
  · rintro ⟨t, h1, h2, h4, h3⟩; exact ⟨t, ⟨h1, h2⟩, h3, h4⟩

lemma mem_nz {F : Finset T} {pr : T → Finset P} {zz : T → P} {z p : P} :
    p ∈ nz F pr zz z ↔ ∃ t ∈ F, zz t = z ∧ p ∈ pr t := by
  simp only [nz, mem_biUnion, mem_filter, and_assoc]

lemma nF_symm {F : Finset T} {pr : T → Finset P} {v p : P} (h : p ∈ nF F pr v) :
    v ∈ nF F pr p := by
  obtain ⟨t, h1, h2, h3, h4⟩ := mem_nF.1 h
  exact mem_nF.2 ⟨t, h1, h3, h2, h4.symm⟩

section
variable (Γ : Geo tr m) {A : Finset P} {F : Finset T} {pr : T → Finset P} (K : Host tr A F pr)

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

omit Γ in
lemma nF_sub (v : P) : nF F pr v ⊆ A := fun p hp => by
  obtain ⟨t, h1, -, h3, -⟩ := mem_nF.1 hp
  exact K.subA t h1 h3

omit Γ in
lemma sum_dF : ∑ v ∈ A, dF F pr v = 2 * F.card := by
  simp only [dF, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  rw [← card_filter, ← K.two t ht]
  congr 1
  ext v; simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨K.subA t ht h, h⟩⟩

/-- Two pairs, of a line `t` and of another line, at `v` and `w`. -/
lemma nF_disj {t : T} (ht : t ∈ F) {S R p : P} (hS : S ∈ pr t) (hR : R ∈ pr t) (hSR : S ≠ R)
    (h1 : p ∈ nF F pr S) (h2 : p ∈ nF F pr R) : False := by
  obtain ⟨t', a1, a2, a3, a4⟩ := mem_nF.1 h1
  obtain ⟨t'', b1, b2, b3, b4⟩ := mem_nF.1 h2
  have := Γ.tri a4.symm b4 hSR.symm (K.sub _ a1 a2) (K.sub _ a1 a3) (K.sub _ b1 b3) (K.sub _ b1 b2)
    (K.sub _ ht hR) (K.sub _ ht hS)
  subst this
  have h3 : ({S, R, p} : Finset P) ⊆ pr t' := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h4 := card_le_card h3
  rw [K.two _ a1, card_eq_three.2 ⟨S, R, p, hSR, a4.symm, b4.symm, rfl⟩] at h4
  omega

variable {zz : T → P} (hz : ∀ t ∈ F, zz t ∈ tr t ∧ zz t ∉ A)
include hz

omit Γ in
lemma pr_ne {t : T} (ht : t ∈ F) {p : P} (hp : p ∈ pr t) : p ≠ zz t := fun h =>
  (hz t ht).2 (h ▸ K.subA t ht hp)

/-- A pair at a line with outer point `zz t`. -/
lemma nz_disj {t : T} (ht : t ∈ F) {S R p : P} (hS : S ∈ pr t) (hR : R ∈ pr t) (hSR : S ≠ R)
    (h1 : p ∈ nz F pr zz (zz t)) (h2 : p ∈ nF F pr S) : p = R := by
  obtain ⟨t', a1, a2, a3⟩ := mem_nz.1 h1
  obtain ⟨t'', b1, b2, b3, b4⟩ := mem_nF.1 h2
  by_contra hne
  have n1 := pr_ne K hz ht hS
  have n2 := pr_ne K hz a1 a3
  have h5 := (hz t' a1).1
  rw [a2] at n2 h5
  have := Γ.tri n1.symm b4.symm n2 (hz t ht).1 (K.sub _ ht hS) (K.sub _ b1 b2) (K.sub _ b1 b3)
    (K.sub _ a1 a3) h5
  subst this
  have h3 : ({S, R, p} : Finset P) ⊆ pr t := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h4 := card_le_card h3
  rw [K.two _ ht, card_eq_three.2 ⟨S, R, p, hSR, b4.symm, fun h => hne h.symm, rfl⟩] at h4
  omega

/-- Inside the pairs at `z`, a point is paired only with its mate. -/
lemma nz_in {t : T} (ht : t ∈ F) {S : P} (hS : S ∈ pr t) :
    (nF F pr S ∩ nz F pr zz (zz t)).card ≤ 1 := by
  obtain ⟨R, hR⟩ := card_eq_one.1 (show ((pr t).erase S).card = 1 by
    rw [card_erase_of_mem hS, K.two t ht])
  have hR' : R ∈ (pr t).erase S := by rw [hR]; simp
  obtain ⟨r1, r2⟩ := mem_erase.1 hR'
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨p1, p2⟩ := mem_inter.1 hp
  obtain ⟨q1, q2⟩ := mem_inter.1 hq
  rw [nz_disj Γ K hz ht hS r2 r1.symm p2 p1, nz_disj Γ K hz ht hS r2 r1.symm q2 q1]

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

omit Γ hz in
lemma nz_sub (z : P) : nz F pr zz z ⊆ A := fun p hp => by
  obtain ⟨t, h1, -, h3⟩ := mem_nz.1 hp
  exact K.subA t h1 h3

end

section
variable (Γ : Geo tr m) {A : Finset P} {F Gd : Finset T} {pr : T → Finset P} (K : Host tr A F pr)
  (hG : Gd ⊆ F) {zz : T → P} (hz : ∀ t ∈ Gd, zz t ∈ tr t ∧ zz t ∉ A)

include K hG in
lemma host_sub : Host tr A Gd pr :=
  ⟨fun t ht => K.sub t (hG ht), fun t ht => K.subA t (hG ht), fun t ht => K.two t (hG ht)⟩

include Γ K hG hz

/-- **(5)**: the pairs at the outer point, and the points paired with the two inner points. -/
lemma five {t : T} (ht : t ∈ Gd) :
    2 * gz Gd zz (zz t) + ∑ v ∈ pr t, dF F pr v ≤ A.card + 2 := by
  have K' := host_sub K hG
  obtain ⟨S, R, hSR, he⟩ := card_eq_two.1 (K'.two t ht)
  have hS : S ∈ pr t := by rw [he]; simp
  have hR : R ∈ pr t := by rw [he]; simp
  have htF := hG ht
  rw [he, sum_pair hSR, ← nF_card Γ K, ← nF_card Γ K, ← nz_card Γ K' hz]
  -- a larger family for `nz_disj`
  have key : ∀ {S R p}, S ∈ pr t → R ∈ pr t → S ≠ R → p ∈ nz Gd pr zz (zz t) → p ∈ nF F pr S →
      p = R := by
    intro S R p hS hR hSR h1 h2
    obtain ⟨t', a1, a2, a3⟩ := mem_nz.1 h1
    obtain ⟨t'', b1, b2, b3, b4⟩ := mem_nF.1 h2
    by_contra hne
    have n1 := pr_ne K' hz ht hS
    have n2 := pr_ne K' hz a1 a3
    have h5 := (hz t' a1).1
    rw [a2] at n2 h5
    have := Γ.tri n1.symm b4.symm n2 (hz t ht).1 (K.sub _ htF hS) (K.sub _ b1 b2) (K.sub _ b1 b3)
      (K'.sub _ a1 a3) h5
    subst this
    have h3 : ({S, R, p} : Finset P) ⊆ pr t := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h4 := card_le_card h3
    rw [K.two _ htF, card_eq_three.2 ⟨S, R, p, hSR, b4.symm, fun h => hne h.symm, rfl⟩] at h4
    omega
  have d1 : Disjoint (nz Gd pr zz (zz t)) ((nF F pr S).erase R) := disjoint_left.2 fun p h1 h2 =>
    (mem_erase.1 h2).1 (key hS hR hSR h1 (mem_erase.1 h2).2)
  have d2 : Disjoint (nz Gd pr zz (zz t) ∪ (nF F pr S).erase R) ((nF F pr R).erase S) := by
    refine disjoint_left.2 fun p h1 h2 => ?_
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · exact h3 (key hR hS hSR.symm h1 h4)
    · exact nF_disj Γ K htF hS hR hSR (mem_erase.1 h1).2 h4
  have h1 : (nz Gd pr zz (zz t) ∪ (nF F pr S).erase R) ∪ (nF F pr R).erase S ⊆ A :=
    union_subset (union_subset (nz_sub K' _) ((erase_subset _ _).trans (nF_sub K _)))
      ((erase_subset _ _).trans (nF_sub K _))
  have h2 := card_le_card h1
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at h2
  have h3 := pred_card_le_card_erase (s := nF F pr S) (a := R)
  have h4 := pred_card_le_card_erase (s := nF F pr R) (a := S)
  omega

/-- **(6)**, the sum of (5) over the good lines. The outer points lie in `Z`; `n z` is the number of
lines at `z` that are not counted. -/
theorem six {Z : Finset P} (hZ : ∀ t ∈ Gd, zz t ∈ Z) {n : P → ℕ} {ν : ℕ} (hn : ∑ z ∈ Z, n z ≤ ν)
    (hd : ∀ t ∈ Gd, m ≤ gz Gd zz (zz t) + n (zz t) + 50) :
    2 * (Gd.card : ℚ) * (m - 50) - 2 * m * ν + 2 * m * Gd.card + 2 * m * F.card -
      m * m * A.card ≤ Gd.card * (A.card + 2) := by
  have K' := host_sub K hG
  have h1 : ∑ t ∈ Gd, (2 * gz Gd zz (zz t) + ∑ v ∈ pr t, dF F pr v) ≤ Gd.card * (A.card + 2) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun t ht => five Γ K hG hz ht
  have h1' : 2 * ∑ t ∈ Gd, (gz Gd zz (zz t) : ℚ) + ∑ t ∈ Gd, ∑ v ∈ pr t, (dF F pr v : ℚ) ≤
      Gd.card * (A.card + 2) := by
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
  have h5 : ∑ t ∈ Gd, ((m : ℚ) - 50 - n (zz t)) ≤ ∑ t ∈ Gd, (gz Gd zz (zz t) : ℚ) := by
    refine sum_le_sum fun t ht => ?_
    have : (m : ℚ) ≤ gz Gd zz (zz t) + n (zz t) + 50 := by exact_mod_cast hd t ht
    linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h5
  rw [h2] at h1'
  linarith

end

end ManyNeighbours
