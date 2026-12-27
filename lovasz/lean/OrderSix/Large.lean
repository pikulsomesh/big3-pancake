import FaceSmall.Sets

/-! Merging a ring of points (`lovasz/order6/ORDER6.md`, section 5): the sets that come from bad blocks do
not exist, when every point outside the ring lies on at most one blocked triple. -/

namespace OrderSix

universe u

open Finset HardCase
open FaceSmall (inc meet inc_pos inc_sum split3 zz_inc FF_inc cross rest rest_Z zz_all n1_all FF_two)
open Face (nZ FF zz n1 cr)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {M n w l k φ : ℕ} {Z : Finset V}

/-- What is used about sets of points. Every point is on `n w` triples, two points are on at most `w`. -/
structure Ring (τ : T → Finset V) (M n w l k φ : ℕ) (Z : Finset V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  wpos : 0 < w
  hn : 5 ≤ n
  hM : M = n * w
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ w
  /-- a point outside `Z` is on at most one blocked triple -/
  one : ∀ x, x ∉ Z → (univ.filter fun t => x ∈ τ t ∧ 2 ≤ nZ τ Z t).card ≤ w
  few : zz τ Z Zᶜ ≤ l * w
  ends : n1 τ Z Zᶜ + 2 * zz τ Z Zᶜ + 2 * (l * w) ≤ 2 * (l * M)
  /-- large cuts -/
  cut : ∀ B : Finset V, k ≤ B.card → k ≤ Bᶜ.card → φ * w ≤ 2 * cr τ B
  hk : k ≤ n
  /-- if `k = n`, no `n - 1` points are pairwise neighbours -/
  clique : ∀ R : Finset V, (∀ z ∈ Z, z ∉ R) → R.card + 1 = n →
    (∀ x ∈ R, ∀ y ∈ R, x ≠ y → 0 < (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card) → k ≤ R.card
  pos : ∀ A : Finset V, (∀ z ∈ Z, z ∉ A) → A.Nonempty → (∃ x, x ∉ Z ∧ x ∉ A) → 0 < FF τ Z A
  iso : ∀ A : Finset V, (∀ z ∈ Z, z ∉ A) → n ≤ A.card →
    n ≤ (univ.filter fun x => x ∉ Z ∧ x ∉ A).card → l * w < FF τ Z A + M
  hl : l + 2 ≤ 2 * n
  num2 : 4 * l + 2 * (l * n) < 3 * φ + 2 * l
  num3 : 2 * l + 2 * (l * n) + 2 * n < 3 * φ + 2 * l
  hφ : 2 * n ≤ φ

variable (H : Ring τ M n w l k φ Z)

/-- pairs of different points of `A` on common triples -/
noncomputable def pairs (τ : T → Finset V) (A : Finset V) : ℕ :=
  ∑ x ∈ A, ∑ y ∈ A.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card

/-- the triples at the points of `A` -/
lemma size_gen (h3 : ∀ t, (τ t).card = 3) (hdeg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M)
    (A : Finset V) (hA : ∀ z ∈ Z, z ∉ A) : A.card * M ≤ pairs τ A + FF τ Z A + zz τ Z A := by
  have h1 : ∑ t, inc τ A t = A.card * M := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun x _ => hdeg x]
    simp only [inc_sum, card_filter]
    exact sum_comm
  have h2 : pairs τ A = ∑ t, inc τ A t * (inc τ A t - 1) := by
    unfold pairs
    simp only [card_filter]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have e1 : ∀ x ∈ A, ∑ y ∈ A.erase x, (if x ∈ τ t ∧ y ∈ τ t then 1 else 0) =
        if x ∈ τ t then inc τ A t - 1 else 0 := by
      intro x hx
      split_ifs with h
      · simp only [h, true_and]
        rw [← card_filter]
        have : (A.erase x).filter (fun y => y ∈ τ t) = ((τ t).filter fun x => x ∈ A).erase x := by
          ext y; simp only [mem_filter, mem_erase]; tauto
        rw [this, card_erase_of_mem (mem_filter.2 ⟨h, hx⟩)]; rfl
      · simp [h]
    rw [sum_congr rfl e1, ← sum_filter, sum_const, smul_eq_mul, card_filter, ← inc_sum]
  rw [← h1, h2, FF_inc, zz_inc h3 A hA, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h := split3 h3 A hA t
  generalize inc τ A t = p at *
  generalize nZ τ Z t = q at *
  generalize ((τ t).filter fun x => x ∉ A ∧ x ∉ Z).card = r at *
  have : p ≤ 3 := by omega
  interval_cases p <;> split_ifs <;> omega

lemma pairs_le (hc : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ w) (A : Finset V) :
    pairs τ A + A.card * w ≤ A.card * A.card * w := by
  have h1 : pairs τ A ≤ A.card * ((A.card - 1) * w) := by
    unfold pairs
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← card_erase_of_mem hx, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => hc x y (ne_of_mem_erase hy).symm
  refine (Nat.add_le_add_right h1 _).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos A.card with h | h
  · rw [h]; simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hm, Nat.succ_sub_one]; simp only [Nat.succ_eq_add_one]; ring

lemma zz_gen (h3 : ∀ t, (τ t).card = 3)
    (one : ∀ x, x ∉ Z → (univ.filter fun t => x ∈ τ t ∧ 2 ≤ nZ τ Z t).card ≤ w) (A : Finset V) (hA : ∀ z ∈ Z, z ∉ A) : zz τ Z A ≤ A.card * w := by
  have h1 : zz τ Z A ≤ ∑ x ∈ A, (univ.filter fun t => x ∈ τ t ∧ 2 ≤ nZ τ Z t).card := by
    rw [zz_inc h3 A hA]
    simp only [card_filter, inc_sum]
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun t _ => ?_)
    split_ifs with h
    · exact sum_congr rfl fun x _ => by simp [h]
    · simp [h]
  refine h1.trans ?_
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x hx => one x fun hz => hA x hz hx

include H

lemma Ring.size (A : Finset V) (hA : ∀ z ∈ Z, z ∉ A) :
    A.card * M ≤ pairs τ A + FF τ Z A + zz τ Z A := size_gen H.card3 H.deg A hA

lemma Ring.zz_le (A : Finset V) (hA : ∀ z ∈ Z, z ∉ A) : zz τ Z A ≤ A.card * w :=
  zz_gen H.card3 H.one A hA

/-- the sets of the blocks are large -/
lemma Ring.large (A : Finset V) (hA : ∀ z ∈ Z, z ∉ A) (h0 : 0 < A.card)
    (h : FF τ Z A + zz τ Z A < M) : n < A.card := by
  have h1 := H.size A hA
  have h2 := pairs_le H.cod A
  rw [H.hM] at h h1
  have h3 : (A.card * n + A.card) * w < (A.card * A.card + n) * w := by
    rw [add_mul, add_mul, mul_assoc A.card n w]; omega
  have h4 := Nat.lt_of_mul_lt_mul_right h3
  by_contra hn
  push Not at hn
  generalize A.card = a at *
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ a from h0)
  nlinarith

/-- the rest, when there are two bad blocks -/
lemma Ring.rest_large (R : Finset V) (hR : ∀ z ∈ Z, z ∉ R) (h0 : 0 < R.card)
    (h : FF τ Z R ≤ zz τ Z R) : k ≤ R.card := by
  have h1 := H.size R hR
  have h2 := pairs_le H.cod R
  have h3 := H.zz_le R hR
  have hw := H.wpos
  rw [H.hM] at h1
  have h4 : (R.card * n + R.card) * w ≤ (R.card * R.card + 2 * R.card) * w := by
    rw [add_mul, add_mul, mul_assoc R.card n w, mul_assoc 2]; omega
  have h5 := Nat.le_of_mul_le_mul_right h4 hw
  have h6 : n + 1 ≤ R.card + 2 := by
    refine Nat.le_of_mul_le_mul_left (c := R.card) ?_ h0
    rw [mul_add, mul_add]; omega
  rcases (by omega : n ≤ R.card ∨ R.card + 1 = n) with h7 | h7
  · exact H.hk.trans h7
  refine H.clique R hR h7 fun x hx y hy hxy => ?_
  by_contra h8
  have h8 := Nat.eq_zero_of_not_pos h8
  have h9 : pairs τ R < R.card * ((R.card - 1) * w) := by
    unfold pairs
    rw [← smul_eq_mul, ← sum_const]
    have h10 : ∀ u ∈ R, ∑ y ∈ R.erase u, (univ.filter fun t => u ∈ τ t ∧ y ∈ τ t).card ≤
        (R.card - 1) * w := fun u hu => by
      rw [← card_erase_of_mem hu, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => H.cod u y (ne_of_mem_erase hy).symm
    refine sum_lt_sum h10 ⟨x, hx, ?_⟩
    rw [← card_erase_of_mem hx, ← smul_eq_mul, ← sum_const]
    exact sum_lt_sum (fun y hy => H.cod x y (ne_of_mem_erase hy).symm)
      ⟨y, mem_erase.2 ⟨hxy.symm, hy⟩, by rw [h8]; exact hw⟩
  obtain ⟨r, hr⟩ : ∃ r, R.card = r + 1 := ⟨R.card - 1, by omega⟩
  rw [hr] at h1 h3 h9
  rw [show n = r + 2 by omega] at h1
  rw [Nat.add_sub_cancel] at h9
  nlinarith

/-- **The case analysis.** `I₀`, `I₁` are the blocks of the two kinds. -/
theorem Ring.no_bad {ι : Type*} (I₀ I₁ : Finset ι) (A : ι → Finset V) (hI : Disjoint I₀ I₁)
    (hA : ∀ i ∈ I₀ ∪ I₁, ∀ z ∈ Z, z ∉ A i)
    (hdis : ∀ i ∈ I₀ ∪ I₁, ∀ j ∈ I₀ ∪ I₁, i ≠ j → Disjoint (A i) (A j))
    (h0 : ∀ i ∈ I₀, 3 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < M)
    (h1 : ∀ i ∈ I₁, 4 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < 2 * w)
    (hs : 2 * M + (∑ i ∈ I₀, (FF τ Z (A i) + zz τ Z (A i)) +
        ∑ i ∈ I₁, (FF τ Z (A i) + zz τ Z (A i))) ≤
      zz τ Z Zᶜ + I₀.card * M + I₁.card * (2 * w)) : False := by
  rw [← sum_union hI] at hs
  have hw := H.wpos
  have hn5 := H.hn
  have hM := H.hM
  have hl := H.hl
  have hfew := H.few
  have hends := H.ends
  have hkn := H.hk
  have hM5 : 5 * w ≤ M := by rw [hM]; exact Nat.mul_le_mul_right w hn5
  have hlw : l * w + 2 * w ≤ 2 * M := by
    have := Nat.mul_le_mul_right w hl
    rw [add_mul, mul_assoc 2] at this; omega
  have hsize : ∀ i ∈ I₀ ∪ I₁, n < (A i).card := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · exact H.large _ (hA i hi) (by have := (h0 i h).1; omega) (h0 i h).2
    · exact H.large _ (hA i hi) (by have := (h1 i h).1; omega) (by have := (h1 i h).2; omega)
  set R := rest (I₀ ∪ I₁) A Z with hR
  have hRZ : ∀ z ∈ Z, z ∉ R := rest_Z _ A
  have hRA : ∀ i ∈ I₀ ∪ I₁, Disjoint (A i) R := fun i hi =>
    disjoint_right.2 fun x hx => (mem_filter.1 hx).2.2 i hi
  have hz := zz_all (τ := τ) _ A hA hdis H.card3
  have hn := n1_all (τ := τ) _ A hA hdis
  rw [← hR] at hz hn
  rw [sum_add_distrib] at hs
  have hzR := H.zz_le R hRZ
  have hR0' : R = ∅ → zz τ Z R = 0 := fun h => by rw [h]; simp [zz]
  have hc : (I₀ ∪ I₁).card = I₀.card + I₁.card := card_union_of_disjoint hI
  have hbig : ∀ B C : Finset V, (∀ z ∈ Z, z ∉ B) → Disjoint B C → k ≤ B.card → k ≤ C.card →
      φ * w ≤ 2 * FF τ Z B + 2 * zz τ Z B + n1 τ Z B := fun B C hB hBC h h' => by
    refine (H.cut B h (h'.trans (card_le_card fun x hx => ?_))).trans (cross H.card3 B hB)
    exact mem_compl.2 (disjoint_right.1 hBC hx)
  rcases (by omega : I₀.card = 0 ∧ I₁.card = 0 ∨ I₀.card = 0 ∧ I₁.card = 1 ∨
    I₀.card = 1 ∧ I₁.card = 0 ∨ I₀.card + I₁.card = 2 ∨ 3 ≤ I₀.card + I₁.card) with
    ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | h2 | h2
  · rw [e0, e1] at hs; omega
  · -- one set of the second kind
    obtain ⟨i, hi⟩ := card_eq_one.1 (show (I₀ ∪ I₁).card = 1 by omega)
    have him : i ∈ I₀ ∪ I₁ := by rw [hi]; exact mem_singleton_self i
    rw [e0, e1, hi, sum_singleton, sum_singleton] at hs
    rw [hi, sum_singleton] at hz
    rcases R.eq_empty_or_nonempty with hR0 | ⟨x, hx⟩
    · have := hR0' hR0; omega
    · have := H.pos (A i) (hA i him) (card_pos.1 (by have := hsize i him; omega))
        ⟨x, fun h => hRZ x h hx, disjoint_right.1 (hRA i him) hx⟩
      omega
  · -- one set of the first kind
    obtain ⟨i, hi⟩ := card_eq_one.1 (show (I₀ ∪ I₁).card = 1 by omega)
    have him : i ∈ I₀ ∪ I₁ := by rw [hi]; exact mem_singleton_self i
    rw [e0, e1, hi, sum_singleton, sum_singleton] at hs
    rw [hi, sum_singleton] at hz
    have hRe : (univ.filter fun x => x ∉ Z ∧ x ∉ A i) = R := by
      ext x
      simp only [hR, rest, hi, mem_filter, mem_univ, true_and, mem_singleton, forall_eq]
    have h3 : n ≤ R.card := Nat.le_of_mul_le_mul_right (c := w) (by omega) hw
    have := H.iso (A i) (hA i him) (hsize i him).le (by rw [hRe]; exact h3)
    omega
  · -- two sets
    obtain ⟨i, j, hij, hi⟩ := card_eq_two.1 (hc.trans h2)
    have him : i ∈ I₀ ∪ I₁ := by rw [hi]; simp
    have hjm : j ∈ I₀ ∪ I₁ := by rw [hi]; simp
    rw [hi, sum_pair hij, sum_pair hij] at hs
    rw [hi, sum_pair hij] at hz hn
    have hD := hdis i him j hjm hij
    have hcov : ∀ x, x ∉ Z → x ∈ A i ∨ x ∈ A j ∨ x ∈ R := fun x hx => by
      simp only [hR, rest, hi, mem_filter, mem_univ, true_and, mem_singleton, mem_insert,
        forall_eq_or_imp, forall_eq]; tauto
    have hF := FF_two H.card3 (A i) (A j) R hcov (hA i him) (hA j hjm) hRZ hD (hRA i him)
      (hRA j hjm)
    have hs' : FF τ Z (A i) + FF τ Z (A j) + (zz τ Z (A i) + zz τ Z (A j)) ≤ zz τ Z Zᶜ := by
      have h6 : I₁.card * (2 * w) ≤ I₁.card * M := Nat.mul_le_mul_left _ (by omega)
      have h7 : (I₀.card + I₁.card) * M = 2 * M := by rw [h2]
      rw [add_mul] at h7
      omega
    have s1 := hsize i him
    have s3 := hsize j hjm
    have c1 := hbig _ (A j) (hA i him) hD (by omega) (by omega)
    have c2 := hbig _ (A i) (hA j hjm) hD.symm (by omega) (by omega)
    rcases Nat.eq_zero_or_pos R.card with ha | ha
    · have := hR0' (card_eq_zero.1 ha)
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (A j).card by omega)
      have := H.pos (A i) (hA i him) (card_pos.1 (by omega))
        ⟨x, fun h => hA j hjm x h hx, disjoint_right.1 hD hx⟩
      omega
    · have c3 := hbig R (A i) hRZ (hRA i him).symm (H.rest_large R hRZ ha (by omega)) (by omega)
      have k1 : (3 * φ + 2 * l) * w ≤ (4 * l + 2 * (l * n)) * w := by
        have : l * M = l * n * w := by rw [hM, mul_assoc]
        rw [add_mul, add_mul, mul_assoc 3, mul_assoc 2, mul_assoc 4, mul_assoc 2 (l * n)]; omega
      have := Nat.le_of_mul_le_mul_right k1 hw
      have := H.num2
      omega
  · -- at least three sets
    have h3 : ∀ i ∈ I₀ ∪ I₁, φ * w ≤ 2 * FF τ Z (A i) + 2 * zz τ Z (A i) + n1 τ Z (A i) := by
      intro i hi
      obtain ⟨j, hj, hij⟩ := exists_mem_ne (s := I₀ ∪ I₁) (by omega) i
      have := hsize i hi
      have := hsize j hj
      exact hbig _ (A j) (hA i hi) (hdis i hi j hj hij.symm) (by omega) (by omega)
    have h4 := card_nsmul_le_sum _ _ _ h3
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, smul_eq_mul, hc] at h4
    have h5 : ((I₀.card + I₁.card) * φ + 4 * n + 2 * l) * w ≤
        (2 * l + 2 * (l * n) + 2 * (I₀.card * n) + 4 * I₁.card) * w := by
      have e0 : l * M = l * n * w := by rw [hM, mul_assoc]
      have e1 : I₀.card * M = I₀.card * n * w := by rw [hM, mul_assoc]
      have e2 : I₁.card * (2 * w) = 2 * (I₁.card * w) := by ring
      have e3 : 4 * n * w = 4 * M := by rw [hM, mul_assoc]
      simp only [add_mul _ _ w]
      rw [mul_assoc _ φ, e3, mul_assoc 2 l, mul_assoc 2 (l * n), mul_assoc 2 (I₀.card * n), ← e0,
        ← e1, mul_assoc 4]
      omega
    have h6 := Nat.le_of_mul_le_mul_right h5 hw
    have h7 := H.num3
    obtain ⟨ψ, hψ⟩ := Nat.exists_eq_add_of_le H.hφ
    clear * - h6 h7 hψ h2 hn5
    generalize I₀.card = a at *
    generalize I₁.card = b at *
    have h10 : 3 * ψ ≤ (a + b) * ψ := Nat.mul_le_mul_right _ h2
    have h11 : b * 4 ≤ b * (2 * n) := Nat.mul_le_mul_left _ (by omega)
    rw [hψ, mul_add, add_mul] at h6
    have h12 : a * (2 * n) = 2 * (a * n) := by ring
    omega

end OrderSix
