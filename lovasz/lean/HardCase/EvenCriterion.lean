import HardCase.Criterion

/-! The Proposition in section 3 of `lovasz/EVEN.md`, for an abstract system of triples with one
special point `s` (the contracted set). The conditions here are weaker than (T), (K), (M) and
`d ≥ 42` there, so that Lemma 7 of `lovasz/UNIFORM.md` follows too. -/

namespace HardCase

universe u

set_option linter.unusedSectionVars false

open Finset
open Classical

/-- The triples that are left after the contraction (blocked ones are dropped). A point other than
`s` lies on at most `m` and at least `5m/6` of them, and on at least `3m/4` that avoid `s`. There is
a cut condition for sets with at least four points on both sides, and `s` lies on at least `3m`. -/
structure SysE {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (s : V) (m d : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  mpos : 0 < m
  d32 : 32 ≤ d
  odd : Odd (Fintype.card V)
  deg_le : ∀ x, x ≠ s → (univ.filter fun t => x ∈ τ t).card ≤ m
  light : ∀ x, x ≠ s → 5 * m ≤ 6 * (univ.filter fun t => x ∈ τ t).card
  light2 : ∀ x, x ≠ s → 3 * m ≤ 4 * (univ.filter fun t => x ∈ τ t ∧ s ∉ τ t).card
  codeg : ∀ x y, x ≠ s → y ≠ s → x ≠ y → d * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 2 * m
  cutK : ∀ A : Finset V, s ∉ A → 4 ≤ A.card → 4 ≤ (univ.filter fun x => x ∉ A ∧ x ≠ s).card →
    23 * m ≤ 10 * (univ.filter fun t => s ∉ τ t ∧ (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card
  star_deg : 3 * m ≤ (univ.filter fun t => s ∈ τ t).card

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m d : ℕ}

section Counts
variable (h3 : ∀ t, (τ t).card = 3) (N : Normal τ)
include h3

/-- twice the number of triples with two points in a part, by pairs of points -/
lemma two_q_le (Y : N.P) : 2 * cQ N Y ≤
    ∑ x ∈ univ.filter (fun x => N.π x = Y), ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x,
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
  have h1 : ∑ x ∈ univ.filter (fun x => N.π x = Y), ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x,
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card =
      ∑ x ∈ (univ.filter fun x => N.π x = Y).offDiag,
        (univ.filter fun t => x.1 ∈ τ t ∧ x.2 ∈ τ t).card := by
    rw [← sum_finset_product' (univ.filter fun x => N.π x = Y).offDiag _
      (fun p => (univ.filter fun x => N.π x = Y).erase p)]
    rintro ⟨p, q⟩
    simp only [mem_offDiag, mem_erase]
    exact ⟨fun h => ⟨h.1, h.2.2.symm, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1.symm⟩⟩
  rw [h1]
  simp only [card_filter]
  rw [sum_comm, cQ, mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← card_filter]
  by_cases h : ct N Y t = 2
  · rw [ite_eq_left h]
    have h2 : ((τ t).filter fun x => N.π x = Y).offDiag.card = 2 := by
      rw [offDiag_card]; change ct N Y t * ct N Y t - ct N Y t = 2; rw [h]
    rw [mul_one, ← h2]
    refine card_le_card fun ⟨p, q⟩ hpq => ?_
    simp only [mem_offDiag, mem_filter, mem_univ, true_and] at hpq ⊢
    tauto
  · rw [ite_eq_right h]; exact Nat.zero_le _

/-- The special part, counting the triples at `s` twice. -/
lemma starE (s : V) : 2 * cQ N (N.π s) + ∑ B ∈ big N, cS N s B ≤
    ∑ x ∈ (univ.filter fun x => N.π x = N.π s).erase s, ((univ.filter fun t => x ∈ τ t).card +
      (univ.filter fun t => x ∈ τ t ∧ s ∈ τ t).card) := by
  have h1 : ∑ B ∈ big N, cS N s B = ∑ t, ∑ B ∈ big N,
      if In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0 := sum_comm
  have h2 : ∑ x ∈ (univ.filter fun x => N.π x = N.π s).erase s,
      ((univ.filter fun t => x ∈ τ t).card + (univ.filter fun t => x ∈ τ t ∧ s ∈ τ t).card) =
      ∑ t, ((τ t).filter fun x => N.π x = N.π s ∧ x ≠ s).card * (if s ∈ τ t then 2 else 1) := by
    simp only [card_filter, ← sum_add_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have e : ∀ x, (if x ∈ τ t then 1 else 0) + (if x ∈ τ t ∧ s ∈ τ t then 1 else 0) =
        (if x ∈ τ t then 1 else 0) * (if s ∈ τ t then 2 else 1) := fun x => by
      by_cases h4 : x ∈ τ t <;> by_cases h5 : s ∈ τ t <;> simp [h4, h5]
    simp only [e]
    rw [← sum_mul, ← card_filter, ← card_filter]
    congr 2; ext x; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
  rw [h1, h2, cQ, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : ∃ B ∈ big N, In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s
  · obtain ⟨B, hB, h4, x, hx, h5, h6⟩ := h
    have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0) ≤ 1 := by
      rw [sum_eq_single_of_mem B hB]
      · split_ifs <;> omega
      intro C hC hne
      rw [ite_eq_right]
      rintro ⟨hC', -⟩
      have h8 := N.inter C (mem_filter.1 hC).1 B (mem_filter.1 hB).1 hne
      have h9 := card_le_card (subset_inter hC'.2 h4.2)
      have := h4.1
      omega
    have h8 : ct N (N.π s) t ≠ 2 := by
      intro h9
      have := ct_two h3 N h9
      have := h4.1
      omega
    have h9 : 0 < ((τ t).filter fun x => N.π x = N.π s ∧ x ≠ s).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, h5, h6⟩⟩
    rw [ite_eq_right h8]
    split_ifs <;> omega
  · have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0) = 0 :=
      sum_eq_zero fun C hC => ite_eq_right fun h' => h ⟨C, hC, h'⟩
    rw [h7, add_zero]
    by_cases h8 : ct N (N.π s) t = 2
    swap
    · rw [ite_eq_right h8]; exact Nat.zero_le _
    rw [ite_eq_left h8]
    have e : (τ t).filter (fun x => N.π x = N.π s ∧ x ≠ s) =
        ((τ t).filter fun x => N.π x = N.π s).erase s := by
      ext x; simp only [mem_filter, mem_erase]; tauto
    by_cases h9 : s ∈ τ t
    · have h10 : s ∈ (τ t).filter fun x => N.π x = N.π s := mem_filter.2 ⟨h9, rfl⟩
      rw [ite_eq_left h9, e, card_erase_of_mem h10]
      change 2 * 1 ≤ (ct N (N.π s) t - 1) * 2; omega
    · rw [ite_eq_right h9, e, erase_eq_of_notMem fun h => h9 (mem_filter.1 h).1]
      change 2 * 1 ≤ ct N (N.π s) t * 1; omega

omit h3 in
lemma ct_le_sz' (Y : N.P) (t : T) : ct N Y t ≤ sz N Y :=
  card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩

omit h3 in
lemma split_parts' (R : Finset N.P) : ∃ S O : Finset N.P, S ∪ O = R ∧ Disjoint S O ∧
    (∀ Y ∈ S, sz N Y = 1) ∧ ∀ Y ∈ O, 2 ≤ sz N Y := by
  refine ⟨R.filter fun Y => sz N Y = 1, R.filter fun Y => ¬ sz N Y = 1,
    filter_union_filter_not_eq _ _, disjoint_filter_filter_not _ _ _,
    fun Y hY => (mem_filter.1 hY).2, fun Y hY => ?_⟩
  have := (mem_filter.1 hY).2
  have := sz_pos N Y
  omega

end Counts

variable (H : SysE τ s m d) (N : Normal τ)

/-- `m(k-2) + 6/5 (l - q)` -/
noncomputable def gY (m : ℕ) (Y : N.P) : ℚ :=
  m * ((sz N Y : ℚ) - 2) + 6 / 5 * (cL N Y - cQ N Y)

/-- What a part of size `k` gives to a block: `x`. -/
structure ShE (s : V) (m : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → x = (∑ t, ct N Y t : ℕ) - (m : ℚ) - (cT N B Y : ℚ)
  two : sz N Y = 2 → 0 ≤ x ∨ (-(6 / 5) * (cQ N Y : ℚ) ≤ x ∧
    (N.π s ∈ B → (∑ C ∈ (big N).erase B, cT N C Y = 0) ∧ (cL N Y : ℚ) ≤ 6 / 5 * cQ N Y))
  three : sz N Y = 3 → 27 / 100 * (cT N B Y : ℚ) ≤ x
  four : 4 ≤ sz N Y → 44 / 100 * (cT N B Y : ℚ) ≤ x

include H

lemma deg_partE {Y : N.P} (hY : Y ≠ N.π s) : ∑ t, ct N Y t ≤ m * sz N Y ∧
    5 * m * sz N Y ≤ 6 * ∑ t, ct N Y t := by
  have hne : ∀ x ∈ univ.filter (fun x => N.π x = Y), x ≠ s := fun x hx h =>
    hY (by rw [← (mem_filter.1 hx).2, h])
  rw [← sum_deg N Y]
  constructor
  · refine (sum_le_sum fun x hx => H.deg_le x (hne x hx)).trans (le_of_eq ?_)
    rw [sum_const, smul_eq_mul, mul_comm]; rfl
  · rw [mul_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun x hx => H.light x (hne x hx))
    rw [sum_const, smul_eq_mul, mul_comm]; rfl

lemma q_leE {Y : N.P} (hY : Y ≠ N.π s) : d * cQ N Y ≤ m * (sz N Y * (sz N Y - 1)) := by
  have hne : ∀ x ∈ univ.filter (fun x => N.π x = Y), x ≠ s := fun x hx h =>
    hY (by rw [← (mem_filter.1 hx).2, h])
  have h1 := Nat.mul_le_mul_left d (two_q_le H.card3 N Y)
  have h2 : d * ∑ x ∈ univ.filter (fun x => N.π x = Y),
      ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x,
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ sz N Y * ((sz N Y - 1) * (2 * m)) := by
    rw [mul_sum]
    refine (sum_le_sum (g := fun _ => (sz N Y - 1) * (2 * m)) fun x hx => ?_).trans
      (le_of_eq (by rw [sum_const, smul_eq_mul]; rfl))
    rw [mul_sum]
    refine (sum_le_sum fun y hy => H.codeg x y (hne x hx) (hne y (mem_of_mem_erase hy))
      (ne_of_mem_erase hy).symm).trans (le_of_eq ?_)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx]; rfl
  have h3 : sz N Y * ((sz N Y - 1) * (2 * m)) = 2 * (m * (sz N Y * (sz N Y - 1))) := by ring
  have h4 : d * (2 * cQ N Y) = 2 * (d * cQ N Y) := by ring
  omega

lemma q_le32 {Y : N.P} (hY : Y ≠ N.π s) :
    (32 : ℚ) * cQ N Y ≤ m * (sz N Y * (sz N Y - 1)) := by
  have h1 := (Nat.mul_le_mul_right (cQ N Y) H.d32).trans (q_leE H N hY)
  have h2 : ((sz N Y - 1 : ℕ) : ℚ) = sz N Y - 1 := by
    rw [Nat.cast_sub (sz_pos N Y)]; simp
  rw [← h2]; exact_mod_cast h1

/-- The pairs of points of a set of at most three points, with their triples. -/
lemma pairs_three' {R : Finset V} (hs : s ∉ R) (hR : R.card ≤ 3) :
    d * ∑ x ∈ R, ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 12 * m := by
  have h2 : d * ∑ x ∈ R, ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
      R.card * ((R.card - 1) * (2 * m)) := by
    rw [mul_sum, ← smul_eq_mul (a := R.card), ← sum_const]
    refine sum_le_sum fun x hx => ?_
    rw [mul_sum, ← card_erase_of_mem hx, ← smul_eq_mul (a := (R.erase x).card), ← sum_const]
    exact sum_le_sum fun y hy => H.codeg x y (fun h => hs (h ▸ hx))
      (fun h => hs (h ▸ mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm
  have h3 : R.card * ((R.card - 1) * (2 * m)) ≤ 12 * m := by
    calc _ = R.card * (R.card - 1) * (2 * m) := by ring
      _ ≤ 6 * (2 * m) := Nat.mul_le_mul_right _ (by interval_cases R.card <;> omega)
      _ = _ := by ring
  exact h2.trans h3

omit H in
lemma sum_pairs (R : Finset V) :
    ∑ x ∈ R, ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card =
      ∑ t, ((τ t).filter fun x => x ∈ R).offDiag.card := by
  rw [← sum_finset_product' R.offDiag _ (fun p => R.erase p) (by
    rintro ⟨p, q⟩
    simp only [mem_offDiag, mem_erase]
    exact ⟨fun h => ⟨h.1, h.2.2.symm, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1.symm⟩⟩)
    (f := fun x y => (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card)]
  simp only [card_filter _ (univ : Finset T)]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter]
  congr 1; ext ⟨p, q⟩
  simp only [mem_filter, mem_offDiag]; tauto

/-- The triples that contain two points of a set of at most three points. -/
lemma pairs_three {R : Finset V} (hs : s ∉ R) (hR : R.card ≤ 3) :
    d * (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ R).card).card ≤ 6 * m := by
  have h1 : 2 * (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ R).card).card ≤
      ∑ x ∈ R, ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
    rw [sum_pairs, card_filter, mul_sum]
    refine sum_le_sum fun t _ => ?_
    split_ifs with h
    · rw [offDiag_card]
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      rw [hn]
      have : (2 + n) * (2 + n) = 2 + n + (2 + 3 * n + n * n) := by ring
      omega
    · exact Nat.zero_le _
  have h4 := Nat.mul_le_mul_left d h1
  have h2 := pairs_three' H hs hR
  have h5 : d * (2 * (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ R).card).card) =
    2 * (d * (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ R).card).card) := by ring
  omega

/-- (K′) -/
lemma cutK' {A : Finset V} (hs : s ∉ A) (hA : 3 ≤ A.card) :
    23 * m ≤ 10 * (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card := by
  set F := univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A with hF
  by_cases hA3 : A.card = 3
  · -- three points: count the triples at each of them
    have h1 := pairs_three' H hs hA3.le
    have h2 : 2 * ∑ x ∈ A, (univ.filter fun t => x ∈ τ t).card ≤ 2 * F.card +
        ∑ x ∈ A, ∑ y ∈ A.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
      rw [sum_pairs]
      simp only [hF, card_filter _ (univ : Finset T)]
      rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      rw [← card_filter]
      have e : A.filter (fun x => x ∈ τ t) = (τ t).filter fun x => x ∈ A := by
        ext x; simp [and_comm]
      rw [e, offDiag_card]
      have h3 := H.card3 t
      have h4 := card_filter_add_card_filter_not (s := τ t) (fun x => x ∈ A)
      by_cases h6 : (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A
      · rw [ite_eq_left h6]
        obtain ⟨-, y, hy, hyA⟩ := h6
        have : 0 < ((τ t).filter fun x => x ∉ A).card := card_pos.2 ⟨y, mem_filter.2 ⟨hy, hyA⟩⟩
        have h7 : ((τ t).filter fun x => x ∈ A).card ≤ 2 := by omega
        interval_cases ((τ t).filter fun x => x ∈ A).card <;> omega
      · rw [ite_eq_right h6]
        by_cases h7 : ∃ x ∈ τ t, x ∈ A
        · have h8 : ∀ x ∈ τ t, x ∈ A := by
            by_contra h8
            push Not at h8
            exact h6 ⟨h7, h8⟩
          rw [filter_true_of_mem h8, h3]; omega
        · have : (τ t).filter (fun x => x ∈ A) = ∅ :=
            filter_eq_empty_iff.2 fun x hx hxA => h7 ⟨x, hx, hxA⟩
          rw [this]; simp
    have h3 : 5 * m * 3 ≤ 6 * ∑ x ∈ A, (univ.filter fun t => x ∈ τ t).card := by
      rw [mul_sum, ← hA3, mul_comm, ← smul_eq_mul (a := A.card), ← sum_const]
      exact sum_le_sum fun x hx => H.light x fun h => hs (h ▸ hx)
    have h4 := Nat.mul_le_mul_right
      (∑ x ∈ A, ∑ y ∈ A.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card) H.d32
    omega
  by_cases hR : 4 ≤ (univ.filter fun x => x ∉ A ∧ x ≠ s).card
  · exact (H.cutK A hs (by omega) hR).trans (Nat.mul_le_mul_left _ (card_le_card fun t ht =>
      mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩))
  push Not at hR
  set R := univ.filter fun x => x ∉ A ∧ x ≠ s with hRdef
  have h1 := pairs_three H (R := R) (fun h => (mem_filter.1 h).2.2 rfl) (by omega)
  have h4 : (univ.filter fun t => s ∈ τ t).card ≤ F.card +
      (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ R).card).card := by
    refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
    have hst := (mem_filter.1 ht).2
    by_cases h : t ∈ F
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    have h2 : ((τ t).erase s).card = 2 := by rw [card_erase_of_mem hst, H.card3]
    rw [← h2]
    refine card_le_card fun x hx => mem_filter.2 ⟨mem_of_mem_erase hx, mem_filter.2 ⟨mem_univ _,
      fun hxA => h (mem_filter.2 ⟨mem_univ _, ⟨x, mem_of_mem_erase hx, hxA⟩, s, hst, hs⟩),
      ne_of_mem_erase hx⟩⟩
  have h5 := H.star_deg
  have h6 := Nat.mul_le_mul_right
    (univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ R).card).card H.d32
  omega

/-- (K₂) -/
lemma cutK2 {A : Finset V} (hs : s ∉ A) (hA : A.card = 2) :
    16 * m ≤ 10 * (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hA
  have hx : x ≠ s := fun h => hs (by simp [h])
  have hy : y ≠ s := fun h => hs (by simp [h])
  have h1 := H.codeg x y hx hy hxy
  have h2 : (univ.filter fun t => x ∈ τ t).card + (univ.filter fun t => y ∈ τ t).card ≤
      (univ.filter fun t => (∃ u ∈ τ t, u ∈ ({x, y} : Finset V)) ∧
        ∃ u ∈ τ t, u ∉ ({x, y} : Finset V)).card +
      (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
    simp only [card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : ∃ u ∈ τ t, u ∈ ({x, y} : Finset V)
    · have h3 : ∃ u ∈ τ t, u ∉ ({x, y} : Finset V) := by
        by_contra hn
        push Not at hn
        have := card_le_card (show τ t ⊆ {x, y} from hn)
        rw [H.card3, card_pair hxy] at this; omega
      rw [ite_eq_left (show _ ∧ _ from ⟨h, h3⟩)]
      by_cases h4 : x ∈ τ t <;> by_cases h5 : y ∈ τ t <;> simp [h4, h5]
    · have h4 : x ∉ τ t := fun h' => h ⟨x, h', by simp⟩
      have h5 : y ∉ τ t := fun h' => h ⟨y, h', by simp⟩
      simp [h4, h5]
  have h4 := H.light x hx
  have h5 := H.light y hy
  have h6 := Nat.mul_le_mul_right (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card H.d32
  omega

/-- Every part other than the special one pays the blocks that contain it. -/
lemma exists_shareE {Y : N.P} (hY : Y ≠ N.π s) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ gY N m Y ∧
    ∀ B ∈ big N, Y ∈ B → ShE N s m B Y (x B) := by
  have hd := split_deg H.card3 N Y
  obtain ⟨hD1, hD2⟩ := deg_partE H N hY
  have hT0 : ∀ B ∈ big N, Y ∉ B → cT N B Y = 0 := fun B _ h => sum_eq_zero fun t _ => by
    split_ifs with h'
    · exact ct_zero N fun hY => h (h'.2 hY)
    · rfl
  have hT : ∑ B ∈ big N, cT N B Y = ∑ B ∈ (big N).filter (fun B => Y ∈ B), cT N B Y := by
    rw [sum_filter]
    refine sum_congr rfl fun B hB => ?_
    by_cases h : Y ∈ B
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hT0 B hB h]
  rw [hT] at hd
  set 𝓢 := (big N).filter (fun B => Y ∈ B) with h𝓢
  set Δ := ∑ t, ct N Y t with hΔ
  have hdq : (Δ : ℚ) = 2 * cQ N Y + 3 * cE N Y + cL N Y + ∑ B ∈ 𝓢, (cT N B Y : ℚ) := by
    exact_mod_cast hd
  have hD1' : (Δ : ℚ) ≤ m * sz N Y := by exact_mod_cast hD1
  have hD2' : 5 * (m : ℚ) * sz N Y ≤ 6 * Δ := by exact_mod_cast hD2
  have hq := q_le32 H N hY
  have hL : (0 : ℚ) ≤ cL N Y := by positivity
  have hE : (0 : ℚ) ≤ cE N Y := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y := by positivity
  have hTT : (0 : ℚ) ≤ ∑ B ∈ 𝓢, (cT N B Y : ℚ) := by positivity
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have h0 := sz_pos N Y
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ sz N Y = 4 ∨ 5 ≤ sz N Y)
    with h | h | h | h | h
  · refine ⟨fun B => (Δ : ℚ) - m - (cT N B Y : ℚ), ?_,
      fun B _ _ => ⟨fun _ => rfl, by omega, by omega, by omega⟩⟩
    have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [hq, he] at hdq
    rw [h] at hD1' hD2'
    rw [sum_sub_distrib, gY, h, hq, sum_const, nsmul_eq_mul]
    push_cast at hdq hD1' hD2' ⊢
    rcases 𝓢.eq_empty_or_nonempty with hn | hn
    · rw [hn] at hdq ⊢
      simp only [sum_empty, card_empty, Nat.cast_zero] at hdq ⊢
      linarith
    · have h1 : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 hn
      nlinarith
  · rw [h] at hq hD1' hD2'
    push_cast at hq hD1' hD2'
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [he] at hdq
    push_cast at hdq
    by_cases hneg : 0 ≤ gY N m Y
    · exact ⟨fun _ => 0, by simpa using hneg, fun B _ _ => ⟨by omega, fun _ => Or.inl le_rfl,
        by omega, by omega⟩⟩
    push Not at hneg
    have hg : gY N m Y = 6 / 5 * (cL N Y - cQ N Y) := by rw [gY, h]; push_cast; ring
    have hne : 𝓢.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      rw [hn, sum_empty] at hdq
      linarith
    -- the block that pays: one without the special part if possible
    obtain ⟨B₀, hB₀, hB₀'⟩ : ∃ B₀ ∈ 𝓢, N.π s ∈ B₀ → ∀ C ∈ 𝓢, N.π s ∈ C := by
      by_cases h1 : ∃ C ∈ 𝓢, N.π s ∉ C
      · obtain ⟨C, hC, h2⟩ := h1; exact ⟨C, hC, fun h' => absurd h' h2⟩
      · push Not at h1; obtain ⟨C, hC⟩ := hne; exact ⟨C, hC, fun _ => h1⟩
    refine ⟨fun B => if B = B₀ then gY N m Y else 0, ?_, fun B hB hYB => ⟨by omega, fun _ => ?_,
      by omega, by omega⟩⟩
    · rw [sum_ite_eq' 𝓢 B₀, ite_eq_left hB₀]
    beta_reduce
    split_ifs with h1
    · subst h1
      right
      refine ⟨by rw [hg]; linarith, fun hs => ⟨sum_eq_zero fun C hC => ?_, by linarith⟩⟩
      obtain ⟨hCB, hCb⟩ := mem_erase.1 hC
      refine hT0 C hCb fun hYC => ?_
      have h2 := hB₀' hs C (mem_filter.2 ⟨hCb, hYC⟩)
      have h3 := N.inter C (mem_filter.1 hCb).1 B (mem_filter.1 hB).1 hCB
      have : 1 < (C ∩ B).card := one_lt_card.2 ⟨Y, mem_inter.2 ⟨hYC, hYB⟩, N.π s,
        mem_inter.2 ⟨h2, hs⟩, hY⟩
      omega
    · exact Or.inl le_rfl
  · refine ⟨fun B => 27 / 100 * (cT N B Y : ℚ), ?_, fun B _ _ => ⟨by omega, by omega,
      fun _ => le_rfl, by omega⟩⟩
    rw [h] at hq hD1'; push_cast at hq hD1'
    rw [← mul_sum, gY, h]; push_cast
    linarith
  · refine ⟨fun B => 44 / 100 * (cT N B Y : ℚ), ?_, fun B _ _ => ⟨by omega, by omega, by omega,
      fun _ => le_rfl⟩⟩
    rw [h] at hq hD1' hD2'; push_cast at hq hD1' hD2'
    rw [← mul_sum, gY, h]; push_cast
    by_cases ht : (5 * m : ℚ) ≤ 4 * ∑ B ∈ 𝓢, (cT N B Y : ℚ) <;> linarith
  · refine ⟨fun B => 44 / 100 * (cT N B Y : ℚ), ?_, fun B _ _ => ⟨by omega, by omega, by omega,
      fun _ => le_rfl⟩⟩
    have h5 : (5 : ℚ) ≤ sz N Y := by exact_mod_cast h
    rw [← mul_sum, gY]
    nlinarith

/-- The credit of a block in terms of its singles and other parts. -/
lemma creditE {B S : Finset N.P} (hSB : S ⊆ B)
    (hS : ∀ Y ∈ S, Y ≠ N.π s ∧ sz N Y = 1) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShE N s m B Y (x Y)) :
    ∑ Y ∈ S, x Y = cC N B S - m * S.card := by
  have h1 : ∑ Y ∈ S, x Y = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - m - cT N B Y) :=
    sum_congr rfl fun Y hY => (hx Y (hSB hY) (hS Y hY).1).one (hS Y hY).2
  have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
    simp only [cC, cT]
    rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [zero_add]
    · rw [sum_const_zero, add_zero]
  have h2' : (cC N B S : ℚ) + ∑ Y ∈ S, (cT N B Y : ℚ) = ∑ Y ∈ S, ((∑ t, ct N Y t : ℕ) : ℚ) := by
    exact_mod_cast h2
  rw [h1, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- A share is at least `-3m/40`. -/
lemma share_geE {B : Finset N.P} {Y : N.P} (hY : Y ≠ N.π s) (h2 : 2 ≤ sz N Y) {x : ℚ}
    (hx : ShE N s m B Y x) : -(75 / 1000 : ℚ) * m ≤ x := by
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have hT : (0 : ℚ) ≤ cT N B Y := by positivity
  rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h
  · have h3 := q_le32 H N hY
    rw [h] at h3; push_cast at h3
    rcases hx.two h with h4 | ⟨h4, -⟩ <;> linarith
  · have := hx.three h; linarith
  · have := hx.four h; linarith

/-- **Blocks without the special part are paid.** -/
lemma pay₁E {B : Finset N.P} (hB : B ∈ big N) (hs : N.π s ∉ B) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShE N s m B Y (x Y)) :
    0 ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hne : ∀ Y ∈ B, Y ≠ N.π s := fun Y hY h => hs (h ▸ hY)
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcr := creditE H N hSB (fun Y hY => ⟨hne Y (hSB hY), hS Y hY⟩) x hx
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have hC0 : (0 : ℚ) ≤ cC N B S := by positivity
  have hcardQ : (S.card : ℚ) + O.card = B.card := by exact_mod_cast hcard
  have hsF : ∀ R : Finset N.P, R ⊆ B → s ∉ univ.filter fun x => N.π x ∈ R := fun R hR h =>
    hs (hR (mem_filter.1 h).2)
  have hge : -(75 / 1000 : ℚ) * m * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun Y hY =>
      share_geE H N (hne Y (hOB hY)) (hO Y hY) (hx Y (hOB hY) (hne Y (hOB hY)))
  rw [hsum, hcr]
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  have hwt' : (wt B.card : ℚ) + 1 = B.card ∧ B.card % 2 = 1 ∨
      (wt B.card : ℚ) + 2 = B.card ∧ B.card % 2 = 0 :=
    hwt.imp (fun h => ⟨by exact_mod_cast h.1, h.2⟩) fun h => ⟨by exact_mod_cast h.1, h.2⟩
  have kW' := (cutK' H (hsF B Subset.rfl) (hB3.trans (le_card_fib N B))).trans
    (Nat.mul_le_mul_left 10 (cutW N hB' hSO))
  have kW : (23 * m : ℚ) ≤ 10 * (cC N B S + ∑ Y ∈ O, (cF N B Y : ℚ)) := by exact_mod_cast kW'
  have kZ : 3 ≤ S.card → (23 * m : ℚ) ≤ 10 * (cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) := fun h => by
    have := (cutK' H (hsF S hSB) (h.trans (le_card_fib N S))).trans
      (Nat.mul_le_mul_left 10 (cutZ N hSO))
    exact_mod_cast this
  have h4 : ∀ Y ∈ O, (cF N B Y : ℚ) + cT N B Y + cW N B Y + cQ N Y + 3 * cE N Y ≤
      m * sz N Y := fun Y hY => by
    have := (four H.card3 N (B := B) Y).trans (deg_partE H N (hne Y (hOB hY))).1
    exact_mod_cast this
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ 3 ≤ O.card) with hj | hj | hj | hj
  · rw [card_eq_zero] at hj
    subst hj
    simp only [sum_empty, card_empty, Nat.cast_zero, add_zero] at kW hcardQ ⊢
    rcases hwt' with ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith
  · obtain ⟨Y, rfl⟩ := card_eq_one.1 hj
    have hYO : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    have hf := hx Y (hOB hYO) (hne Y (hOB hYO))
    have h4 := h4 Y hYO
    have hk := hO Y hYO
    have hg := share_geE H N (hne Y (hOB hYO)) hk hf
    simp only [sum_singleton] at kW kZ ⊢
    rw [hj] at hcardQ
    push_cast at hcardQ
    have a1 := p0 (cF N B Y)
    have a2 := p0 (cT N B Y)
    have a3 := p0 (cW N B Y)
    have a4 := p0 (cQ N Y)
    have a5 := p0 (cE N Y)
    rcases hwt' with ⟨h, -⟩ | ⟨h, hev⟩
    · have e : (m : ℚ) * wt B.card = m * S.card := by
        rw [show (wt B.card : ℚ) = S.card by linarith]
      rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
      · rw [hk] at h4; push_cast at h4
        linarith
      · have := hf.three hk; linarith
      · have := hf.four hk; linarith
    · have e : (m : ℚ) * wt B.card = m * S.card - m := by
        rw [show (wt B.card : ℚ) = S.card - 1 by linarith]; ring
      have kZ := kZ (by omega)
      rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
      · rw [hk] at h4; push_cast at h4
        linarith
      · have h5 := hf.three hk
        rw [hk] at h4; push_cast at h4
        by_cases h6 : (13 * m : ℚ) ≤ 10 * cT N B Y <;> linarith
      · have := hf.four hk
        by_cases h6 : (23 * m : ℚ) ≤ 10 * cT N B Y <;> linarith
  · obtain ⟨Y₁, Y₂, hY, rfl⟩ := card_eq_two.1 hj
    rw [hj] at hcardQ hge
    push_cast at hcardQ hge
    rcases hwt' with ⟨h, -⟩ | ⟨h, hev⟩
    · have e : (m : ℚ) * wt B.card = m * S.card + m := by
        rw [show (wt B.card : ℚ) = S.card + 1 by linarith]; ring
      linarith
    have e : (m : ℚ) * wt B.card = m * S.card := by
      rw [show (wt B.card : ℚ) = S.card by linarith]
    have hS2 : 2 ≤ S.card := by omega
    have cZ₂ : (16 * m : ℚ) ≤ 10 * (cC N B S + (cT N B Y₁ + cT N B Y₂)) := by
      rcases (by omega : S.card = 2 ∨ 3 ≤ S.card) with h2 | h2
      · have h3 : (univ.filter fun x => N.π x ∈ S).card = 2 := by
          rw [card_fib, sum_congr rfl fun Y hY => hS Y hY, sum_const, h2]; rfl
        have := (cutK2 H (hsF S hSB) h3).trans (Nat.mul_le_mul_left 10 (cutZ N hSO))
        rw [sum_pair hY] at this
        exact_mod_cast this
      · have := kZ h2
        rw [sum_pair hY] at this; linarith
    -- the cut around a pair and the singles
    have key : ∀ Y₁ Y₂ : N.P, Y₁ ≠ Y₂ → S ∪ {Y₁, Y₂} = B → sz N Y₁ = 2 →
        (3 * m : ℚ) + 10 * cT N B Y₁ ≤ 10 * (cC N B S + cT N B Y₂) := by
      intro Y₁ Y₂ hY hSO k1
      have m1 : Y₁ ∈ B := hSO ▸ mem_union_right _ (by simp)
      have h5 : 3 ≤ (univ.filter fun x => N.π x ∈ insert Y₁ S).card := by
        by_cases h7 : Y₁ ∈ S
        · have := hS _ h7; omega
        · have := le_card_fib N (insert Y₁ S)
          rw [card_insert_of_notMem h7] at this
          omega
      have c1 := (cutK' H (hsF _ (insert_subset m1 hSB)) h5).trans
        (Nat.mul_le_mul_left 10 (cutZY H.card3 N hB' hSO))
      have c1' : (23 * m : ℚ) ≤ 10 * (cC N B S + cF N B Y₁ + cT N B Y₂ + cW N B Y₁) := by
        exact_mod_cast c1
      have g1 := (four H.card3 N (B := B) Y₁).trans (deg_partE H N (hne Y₁ m1)).1
      rw [k1] at g1
      have g1' : (cF N B Y₁ : ℚ) + cT N B Y₁ + cW N B Y₁ + cQ N Y₁ + 3 * cE N Y₁ ≤ m * 2 := by
        exact_mod_cast g1
      have a4 := p0 (cQ N Y₁)
      have a5 := p0 (cE N Y₁)
      linarith
    have key2 : ∀ Y₁ Y₂ : N.P, Y₁ ≠ Y₂ → S ∪ {Y₁, Y₂} = B →
        (16 * m : ℚ) ≤ 10 * (cC N B S + (cT N B Y₁ + cT N B Y₂)) → sz N Y₁ = 2 → 2 ≤ sz N Y₂ →
        0 ≤ cC N B S + (x Y₁ + x Y₂) := by
      intro Y₁ Y₂ hY hSO cZ₂ k1 k2
      have m1 : Y₁ ∈ B := hSO ▸ mem_union_right _ (by simp)
      have m2 : Y₂ ∈ B := hSO ▸ mem_union_right _ (by simp)
      have c1 := key Y₁ Y₂ hY hSO k1
      have g1 := share_geE H N (hne _ m1) (by omega) (hx Y₁ m1 (hne _ m1))
      have g2 := share_geE H N (hne _ m2) k2 (hx Y₂ m2 (hne _ m2))
      have b2 := p0 (cT N B Y₂)
      rcases (by omega : sz N Y₂ = 2 ∨ 3 ≤ sz N Y₂) with hk | hk
      · have c2 := key Y₂ Y₁ hY.symm (by rw [pair_comm]; exact hSO) hk
        linarith
      · have f2 : 27 / 100 * (cT N B Y₂ : ℚ) ≤ x Y₂ := by
          rcases (by omega : sz N Y₂ = 3 ∨ 4 ≤ sz N Y₂) with h | h
          · exact (hx Y₂ m2 (hne _ m2)).three h
          · have := (hx Y₂ m2 (hne _ m2)).four h; linarith
        by_cases h6 : (m : ℚ) ≤ cT N B Y₂ <;> linarith
    rw [sum_pair hY]
    have n1 := hO Y₁ (by simp)
    have n2 := hO Y₂ (by simp)
    have fin : 0 ≤ cC N B S + (x Y₁ + x Y₂) := by
      by_cases k1 : sz N Y₁ = 2
      · exact key2 Y₁ Y₂ hY hSO cZ₂ k1 n2
      by_cases k2 : sz N Y₂ = 2
      · have := key2 Y₂ Y₁ hY.symm (by rw [pair_comm]; exact hSO) (by linarith) k2 n1
        linarith
      · have pos : ∀ Y ∈ ({Y₁, Y₂} : Finset N.P), sz N Y ≠ 2 → 0 ≤ x Y := by
          intro Y hYO hk
          have hf := hx Y (hOB hYO) (hne Y (hOB hYO))
          have := hO Y hYO
          have := p0 (cT N B Y)
          rcases (by omega : sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h
          · have := hf.three h; linarith
          · have := hf.four h; linarith
        have := pos Y₁ (by simp) k1
        have := pos Y₂ (by simp) k2
        linarith
    linarith
  · have h5 : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    rcases hwt' with ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith

/-- At most three points are neither in the parts of `B` nor `s`; and `B` has at least four points
in its parts other than the special one. -/
def ExcE (s : V) (B : Finset N.P) : Prop :=
  4 ≤ (univ.filter fun x => N.π x ∈ B.erase (N.π s)).card ∧
    (univ.filter fun x => N.π x ∉ B.erase (N.π s) ∧ x ≠ s).card ≤ 3

/-- For a set `S` of at most three singles in a block `S ∪ O` of four parts, few triples have a point
in the part `Y`. -/
lemma few_triples {B S : Finset N.P} {Y : N.P} (hSB : S ∪ {Y} = B) (hY : Y ∉ S)
    (hS : ∀ Z ∈ S, Z ≠ N.π s ∧ sz N Z = 1) (h3 : S.card ≤ 3) : d * cT N B Y ≤ 6 * m := by
  have h1 : (univ.filter fun x => N.π x ∈ S).card ≤ 3 := by
    rw [card_fib, sum_congr rfl fun Z hZ => (hS Z hZ).2, sum_const, smul_eq_mul, mul_one]
    exact h3
  refine le_trans (Nat.mul_le_mul_left d ?_) (pairs_three H (R := univ.filter fun x => N.π x ∈ S)
    (fun h => (hS _ (mem_filter.1 h).2).1 rfl) h1)
  rw [cT, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : In3 N B t
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  have h4 : ct N Y t ≤ 1 := by
    by_cases hYt : Y ∈ im N t
    · exact (ct_one H.card3 N hYt h.1).le
    · rw [ct_zero N hYt]; exact Nat.zero_le _
  have h5 : (τ t).filter (fun x => x ∉ univ.filter fun x => N.π x ∈ S) =
      (τ t).filter fun x => N.π x = Y := by
    refine filter_congr fun x hx => ?_
    simp only [mem_filter, mem_univ, true_and]
    have := h.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
    rw [← hSB, mem_union, mem_singleton] at this
    exact ⟨fun h => this.resolve_left h, fun h h' => hY (h ▸ h')⟩
  have h6 := card_filter_add_card_filter_not (s := τ t)
    (fun x => x ∈ univ.filter fun x => N.π x ∈ S)
  rw [h5, H.card3] at h6
  change _ + ct N Y t = 3 at h6
  rw [ite_eq_left (by omega)]
  exact h4

/-- **Blocks with the special part.** -/
lemma pay₂E {B : Finset N.P} (hB : B ∈ big N) (hs : N.π s ∈ B) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShE N s m B Y (x Y)) :
    -(17 / 20 : ℚ) * cS N s B ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y ∨
    (-(m : ℚ) ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y ∧ ExcE N s B) := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO', hdis, hS, hO⟩ := split_parts' N (B.erase (N.π s))
  have hSO : insert (N.π s) (S ∪ O) = B := by rw [hSO', insert_erase hs]
  have hSE : S ⊆ B.erase (N.π s) := hSO' ▸ subset_union_left
  have hOE : O ⊆ B.erase (N.π s) := hSO' ▸ subset_union_right
  have hSB : S ⊆ B := hSE.trans (erase_subset _ _)
  have hOB : O ⊆ B := hOE.trans (erase_subset _ _)
  have hneS : ∀ Y ∈ S, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hSE hY)
  have hneO : ∀ Y ∈ O, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hOE hY)
  have hcr := creditE H N hSB (fun Y hY => ⟨hneS Y hY, hS Y hY⟩) x hx
  have hcard : S.card + O.card + 1 = B.card := by
    rw [← card_union_of_disjoint hdis, hSO', card_erase_add_one hs]
  have hsum : ∑ Y ∈ B.erase (N.π s), x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
    rw [← hSO', sum_union hdis]
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hC0 := p0 (cC N B S)
  have hS0 := p0 (cS N s B)
  have hcardQ : (S.card : ℚ) + O.card + 1 = B.card := by exact_mod_cast hcard
  have hge : -(75 / 1000 : ℚ) * m * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun Y hY =>
      share_geE H N (hneO Y hY) (hO Y hY) (hx Y (hOB hY) (hneO Y hY))
  have hsS : ∀ R : Finset N.P, R ⊆ B.erase (N.π s) → s ∉ univ.filter fun x => N.π x ∈ R :=
    fun R hR h => (ne_of_mem_erase (hR (mem_filter.1 h).2)) rfl
  rw [hsum, hcr]
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  rcases hwt with ⟨h, -⟩ | ⟨h, hev⟩
  · left
    have h' : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h
    have e : (m : ℚ) * wt B.card = m * S.card + m * O.card := by
      rw [show (wt B.card : ℚ) = S.card + O.card by linarith]; ring
    have := p0 O.card
    nlinarith
  have h' : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h
  have e : (m : ℚ) * wt B.card = m * S.card + m * O.card - m := by
    rw [show (wt B.card : ℚ) = S.card + O.card - 1 by linarith]; ring
  rcases (by omega : 2 ≤ O.card ∨ O.card ≤ 1) with hj | hj
  · left
    have : (2 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith
  by_cases h4 : 4 ≤ (univ.filter fun x => N.π x ∈ B.erase (N.π s)).card
  swap
  · -- three singles and the special part
    left
    have h5 := le_card_fib N (B.erase (N.π s))
    rw [card_erase_of_mem hs] at h5
    have h6 : O = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro Y hY
      have h7 := card_fib N (B.erase (N.π s))
      have h8 : ∑ Z ∈ (B.erase (N.π s)).erase Y, 1 ≤ ∑ Z ∈ (B.erase (N.π s)).erase Y, sz N Z :=
        sum_le_sum fun Z _ => sz_pos N Z
      rw [← add_sum_erase _ _ (hOE hY)] at h7
      rw [← card_eq_sum_ones, card_erase_of_mem (hOE hY), card_erase_of_mem hs] at h8
      have := hO Y hY
      omega
    subst h6
    rw [union_empty] at hSO hSO'
    simp only [card_empty, Nat.cast_zero, add_zero, mul_zero, sum_empty] at *
    have hSO2 : S ∪ {N.π s} = B := by rw [union_comm]; exact hSO
    have h7 := few_triples H N hSO2 (fun h => hneS _ h rfl) (fun Z hZ => ⟨hneS Z hZ, hS Z hZ⟩)
      (by omega)
    have h8 := (cutK' H (hsS S hSE) ((by omega : 3 ≤ S.card).trans (le_card_fib N S))).trans
      (Nat.mul_le_mul_left 10 (cutZ N hSO2))
    rw [sum_singleton] at h8
    have h9 := (Nat.mul_le_mul_right (cT N B (N.π s)) H.d32).trans h7
    have h8' : (23 * m : ℚ) ≤ 10 * (cC N B S + cT N B (N.π s)) := by exact_mod_cast h8
    have h9' : (32 : ℚ) * cT N B (N.π s) ≤ 6 * m := by exact_mod_cast h9
    linarith
  by_cases hexc : (univ.filter fun x => N.π x ∉ B.erase (N.π s) ∧ x ≠ s).card ≤ 3
  · refine Or.inr ⟨?_, h4, hexc⟩
    rcases (by omega : O.card = 0 ∨ O.card = 1) with h0 | h0 <;> rw [h0] at hge e <;>
      push_cast at hge e <;> linarith
  push Not at hexc
  left
  -- (K) for all the other parts of `B`
  have cK := H.cutK (univ.filter fun x => N.π x ∈ B.erase (N.π s))
    (fun h => (ne_of_mem_erase (mem_filter.1 h).2) rfl) h4
    (by simpa only [mem_filter, mem_univ, true_and] using Nat.succ_le_of_lt hexc)
  have cK' : 23 * m ≤ 10 * (univ.filter fun t =>
      (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ B.erase (N.π s)) ∧
      ∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ B.erase (N.π s)) ∧ x ≠ s).card := by
    refine cK.trans (Nat.mul_le_mul_left _ (card_le_card fun t ht => ?_))
    obtain ⟨-, h1, h2, y, hy, hyA⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h2, y, hy, hyA, fun h => h1 (h ▸ hy)⟩
  rcases (by omega : O.card = 0 ∨ O.card = 1) with h0 | h0
  · rw [card_eq_zero] at h0
    subst h0
    simp only [card_empty, Nat.cast_zero, add_zero, mul_zero, sum_empty, union_empty] at *
    rw [← hSO'] at cK'
    have := cK'.trans (Nat.mul_le_mul_left 10 (cutZ' N (s := s) (O := ∅) (by simpa using hSO)))
    rw [sum_empty, add_zero] at this
    have : (23 * m : ℚ) ≤ 10 * (cC N B S + cS N s B) := by exact_mod_cast this
    by_cases h6 : (m : ℚ) ≤ cC N B S <;> linarith
  · obtain ⟨Y, rfl⟩ := card_eq_one.1 h0
    have hYO : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    have hYs := hneO Y hYO
    have hf := hx Y (hOB hYO) hYs
    have hk := hO Y hYO
    have hg := share_geE H N hYs hk hf
    simp only [sum_singleton, card_singleton, Nat.cast_one, mul_one] at *
    by_cases hx0 : 0 ≤ x Y
    · linarith
    have hT0 := p0 (cT N B Y)
    rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
    swap
    · have := hf.three hk; linarith
    swap
    · have := hf.four hk; linarith
    obtain ⟨-, h7⟩ := (hf.two hk).resolve_left hx0
    obtain ⟨h7, h8⟩ := h7 hs
    have hq := q_le32 H N hYs
    rw [hk] at hq; push_cast at hq
    rw [← hSO', show S ∪ {Y} = insert Y S by rw [union_comm]; rfl] at cK'
    have := cK'.trans (Nat.mul_le_mul_left 10 (cutZY' H.card3 N (s := s) hSO))
    rw [h7, add_zero] at this
    have : (23 * m : ℚ) ≤ 10 * (cC N B S + cS N s B + (cQ N Y + cL N Y)) := by exact_mod_cast this
    by_cases h6 : (m : ℚ) ≤ 10 * cC N B S <;> linarith

lemma no_normalE (N : Normal τ) : False := by
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hsh : ∀ Y : N.P, ∃ x : Finset N.P → ℚ, Y ≠ N.π s →
      ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ gY N m Y ∧
      ∀ B ∈ big N, Y ∈ B → ShE N s m B Y (x B) := by
    intro Y
    by_cases hY : Y = N.π s
    · exact ⟨fun _ => 0, fun h => absurd hY h⟩
    · obtain ⟨x, hx⟩ := exists_shareE H N hY; exact ⟨x, fun _ => hx⟩
  choose x hx using hsh
  have h1 : ∑ Y : N.P, gY N m Y ≤ m * Fintype.card V - 2 * m * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gY N m Y = m * ∑ Y : N.P, (sz N Y : ℚ) - 2 * m * Fintype.card N.P +
        6 / 5 * (∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ)) := by
      simp only [gY, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  -- the special part
  have h3 : -(m : ℚ) + 17 / 20 * ∑ B ∈ big N, (cS N s B : ℚ) ≤ gY N m (N.π s) := by
    set E := (univ.filter fun x => N.π x = N.π s).erase s with hE
    have hEc : (E.card : ℚ) = sz N (N.π s) - 1 := by
      have h0 : 1 ≤ (univ.filter fun x => N.π x = N.π s).card := sz_pos N (N.π s)
      rw [hE, card_erase_of_mem (by simp), Nat.cast_sub h0]; simp [sz]
    have e1 := star H.card3 N s
    have e1' := e1.trans (sum_le_sum (g := fun _ => m)
      (fun x hx => H.deg_le x (ne_of_mem_erase hx)))
    rw [sum_const, smul_eq_mul] at e1'
    have e2 := Nat.mul_le_mul_left 4 (starE H.card3 N s)
    have e3 : 4 * ∑ x ∈ E, ((univ.filter fun t => x ∈ τ t).card +
        (univ.filter fun t => x ∈ τ t ∧ s ∈ τ t).card) ≤ E.card * (5 * m) := by
      rw [mul_sum, ← smul_eq_mul (a := E.card), ← sum_const]
      refine sum_le_sum fun x hx => ?_
      have hx := ne_of_mem_erase hx
      have k1 := H.deg_le x hx
      have k2 := H.light2 x hx
      have k3 := card_filter_add_card_filter_not (s := univ.filter fun t => x ∈ τ t)
        (fun t => s ∈ τ t)
      rw [filter_filter, filter_filter] at k3
      omega
    have e4 : (4 : ℚ) * (2 * cQ N (N.π s) + ∑ B ∈ big N, (cS N s B : ℚ)) ≤ E.card * (5 * m) := by
      exact_mod_cast e2.trans e3
    have e5 : (cQ N (N.π s) : ℚ) + ∑ B ∈ big N, (cS N s B : ℚ) ≤ E.card * m := by exact_mod_cast e1'
    rw [hEc] at e4 e5
    have := p0 (cL N (N.π s))
    have := p0 (cQ N (N.π s))
    rw [gY]; linarith
  have h4 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B ≤
      ∑ Y ∈ univ.erase (N.π s), gY N m Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B =
        ∑ Y ∈ univ.erase (N.π s), ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_erase, mem_filter, mem_univ, and_true]
      tauto
    rw [e1]
    exact sum_le_sum fun Y hY => (hx Y (ne_of_mem_erase hY)).1
  let E := (big N).filter fun B => N.π s ∈ B ∧ ExcE N s B
  have h5 : ∀ B ∈ big N, -(17 / 20 : ℚ) * cS N s B - (if B ∈ E then (m : ℚ) else 0) ≤
      m * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y B := by
    intro B hB
    have h0 := p0 (cS N s B)
    have h0' : (0 : ℚ) ≤ if B ∈ E then (m : ℚ) else 0 := by split_ifs <;> positivity
    have hf : ∀ Y ∈ B, Y ≠ N.π s → ShE N s m B Y (x Y B) := fun Y hY hne => (hx Y hne).2 B hB hY
    by_cases hs : N.π s ∈ B
    · rcases pay₂E H N hB hs (fun Y => x Y B) hf with h | ⟨h, he⟩
      · linarith
      · have : B ∈ E := mem_filter.2 ⟨hB, hs, he⟩
        rw [ite_eq_left this]; linarith
    · have := pay₁E H N hB hs (fun Y => x Y B) hf
      rw [erase_eq_of_notMem hs]; linarith
  have h6 := sum_le_sum h5
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at h6
  have h7 : ∑ B ∈ big N, (if B ∈ E then (m : ℚ) else 0) = E.card * m := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    exact filter_mem_eq_inter.trans (inter_eq_right.2 (filter_subset _ _))
  -- at most one exceptional block
  have h8 : E.card ≤ 1 := by
    rw [card_le_one]
    intro B hB C hC
    by_contra hne
    obtain ⟨hBb, hsB, -, hB2⟩ := mem_filter.1 hB
    obtain ⟨hCb, hsC, hC2, -⟩ := mem_filter.1 hC
    have h10 : (univ.filter fun x => N.π x ∈ C.erase (N.π s)).card ≤ 3 := by
      refine le_trans (card_le_card fun x hx => ?_) hB2
      have hx := (mem_filter.1 hx).2
      refine mem_filter.2 ⟨mem_univ _, fun h => ?_, fun h => ne_of_mem_erase hx (by rw [h])⟩
      have h11 := N.inter B (mem_filter.1 hBb).1 C (mem_filter.1 hCb).1 hne
      have : 1 < (B ∩ C).card := one_lt_card.2 ⟨N.π s, mem_inter.2 ⟨hsB, hsC⟩, N.π x,
        mem_inter.2 ⟨mem_of_mem_erase h, mem_of_mem_erase hx⟩, (ne_of_mem_erase hx).symm⟩
      omega
    omega
  have h9 : (E.card : ℚ) * m ≤ m := by
    have : (E.card : ℚ) ≤ 1 := by exact_mod_cast h8
    nlinarith
  have h10 := add_sum_erase univ (fun Y => gY N m Y) (mem_univ (N.π s))
  rw [h7] at h6
  nlinarith

/-- **The Proposition in section 3 of `EVEN.md`** for an abstract system, with weaker
conditions. -/
theorem SysE.exists_forest (hP : GraphicParity.{u}) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal hP τ H.card3 H.odd).resolve_right fun ⟨N⟩ => no_normalE H N

end HardCase
