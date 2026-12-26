import FaceSmall.Sets

/-! Merging a set of points for small degree (`lovasz/FACE_SMALL.md`, section 3): the sets that
come from bad blocks do not exist. -/

namespace FaceSmall

universe u

open Finset HardCase
open Face (nZ FF zz n1 cr)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {M d w l : ℕ} {Z : Finset V}

/-- What is used about large sets of points. `(d - 1) w` bounds the triples with exactly two points
in `Z`. -/
structure Big (τ : T → Finset V) (M d w l φ : ℕ) (Z : Finset V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  wpos : 0 < w
  hd : 8 ≤ d
  hM : 2 * M = d * w
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ w
  cardZ : Z.card = l
  hl4 : 4 ≤ l
  hl : 2 * l ≤ d
  even : Even l
  few : zz τ Z Zᶜ + w < d * w
  /-- large cuts -/
  cut : ∀ B : Finset V, d ≤ 3 * B.card → d ≤ 3 * Bᶜ.card → φ * w ≤ 2 * cr τ B
  hφ : 2 * d * d ≤ 9 * φ
  hφ8 : 16 ≤ φ
  /-- Lemma C -/
  conn : ∀ A B : Finset V, Disjoint A B → (∀ z ∈ Z, z ∉ A) → (∀ z ∈ Z, z ∉ B) →
    ∀ k, k ≤ A.card → k ≤ B.card →
      k + l + (univ.filter fun x => x ∉ Z ∧ x ∉ A ∧ x ∉ B).card ≤ d → k * w ≤ meet τ A B

variable {φ : ℕ} (H : Big τ M d w l φ Z)
include H

lemma Big.cancel {a b : ℕ} (h : a * w ≤ b * w) : a ≤ b := Nat.le_of_mul_le_mul_right h H.wpos
lemma Big.cancel' {a b : ℕ} (h : a * w < b * w) : a < b := Nat.lt_of_mul_lt_mul_right h

/-- **(1.2)** with (1.1). -/
lemma Big.size (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) {f : ℕ} (hf : 2 * FF τ Z B < f * w) :
    B.card * (d + 1) < B.card * B.card + B.card * l + f := by
  have h1 := small H.card3 H.hM H.deg H.cod B hB
  have h2 := zeta H.card3 H.cod H.cardZ B hB
  apply H.cancel'
  rw [add_mul, add_mul]; omega

/-- sizes of the sets from blocks of the first kind -/
lemma Big.size0 (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) (h3 : 3 ≤ B.card) (h : FF τ Z B < M) :
    d ≤ 3 * B.card ∧ d ≤ 2 * B.card + 3 := by
  have h1 := H.size B hB (f := d) (by have := H.hM; omega)
  have hd := H.hd
  have hl := H.hl
  have hl4 := H.hl4
  obtain ⟨l', hl'⟩ := H.even
  generalize B.card = b at *
  subst hl'
  suffices d ≤ 2 * b + 3 by omega
  by_contra hn
  push Not at hn
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h3
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_lt hn
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have : l' = 2 ∨ l' = 3 ∨ 4 ≤ l' := by omega
    rcases this with rfl | rfl | h
    all_goals omega
  · subst hy
    nlinarith

/-- sizes of the sets from blocks of the second kind -/
lemma Big.size1 (B : Finset V) (hB : ∀ z ∈ Z, z ∉ B) (h4 : 4 ≤ B.card) (h : FF τ Z B < 2 * w) :
    d < 2 * B.card := by
  have h1 := H.size B hB (f := 4) (by omega)
  have hd := H.hd
  have hl := H.hl
  by_contra hn
  push Not at hn
  generalize B.card = b at *
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h4
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hn
  subst hy
  nlinarith

/-- (1.3) for a large set -/
lemma Big.big (B C : Finset V) (hB : ∀ z ∈ Z, z ∉ B) (hBC : Disjoint B C) (h : d ≤ 3 * B.card)
    (h' : d ≤ 3 * C.card) : φ * w ≤ 2 * FF τ Z B + 2 * zz τ Z B + n1 τ Z B := by
  refine (H.cut B h (h'.trans ?_)).trans (cross H.card3 B hB)
  have : C ⊆ Bᶜ := fun x hx => mem_compl.2 (disjoint_right.1 hBC hx)
  have := card_le_card this
  omega

/-- **The case analysis.** `I₀`, `I₁` are the blocks of the two kinds. -/
theorem Big.no_bad {ι : Type*} (I₀ I₁ : Finset ι) (A : ι → Finset V) (hI : Disjoint I₀ I₁)
    (hA : ∀ i ∈ I₀ ∪ I₁, ∀ z ∈ Z, z ∉ A i)
    (hdis : ∀ i ∈ I₀ ∪ I₁, ∀ j ∈ I₀ ∪ I₁, i ≠ j → Disjoint (A i) (A j))
    (h0 : ∀ i ∈ I₀, 3 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < M)
    (h1 : ∀ i ∈ I₁, 4 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < 2 * w)
    (hs : 2 * M + (∑ i ∈ I₀, (FF τ Z (A i) + zz τ Z (A i)) +
        ∑ i ∈ I₁, (FF τ Z (A i) + zz τ Z (A i))) ≤
      zz τ Z Zᶜ + I₀.card * M + I₁.card * (2 * w)) : False := by
  rw [← sum_union hI] at hs
  have hw := H.wpos
  have hd := H.hd
  have hM := H.hM
  have hl := H.hl
  have hl4 := H.hl4
  have hfew := H.few
  have hM4 : 4 * w ≤ M := by have := Nat.mul_le_mul_right w hd; omega
  have hφ := H.hφ
  have hφ8 := H.hφ8
  have hsize : ∀ i ∈ I₀ ∪ I₁, d ≤ 3 * (A i).card ∧ d ≤ 2 * (A i).card + 3 := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · exact H.size0 _ (hA i hi) (h0 i h).1 (by have := (h0 i h).2; omega)
    · have := H.size1 _ (hA i hi) (h1 i h).1 (by have := (h1 i h).2; omega)
      omega
  set R := rest (I₀ ∪ I₁) A Z with hR
  have hRZ : ∀ z ∈ Z, z ∉ R := rest_Z _ A
  have hRA : ∀ i ∈ I₀ ∪ I₁, Disjoint (A i) R := fun i hi =>
    disjoint_right.2 fun x hx => (mem_filter.1 hx).2.2 i hi
  have hz := zz_all (τ := τ) _ A hA hdis H.card3
  have hn := n1_all (τ := τ) _ A hA hdis
  have ht := total (Z := Z) H.card3 H.deg H.cardZ
  have hlM : 2 * (l * M) = l * d * w := by rw [mul_assoc l, ← hM]; ring
  rw [hlM] at ht
  rw [← hR] at hz hn
  rw [sum_add_distrib] at hs
  have hsm := small H.card3 H.hM H.deg H.cod R hRZ
  have hze := zeta H.card3 H.cod H.cardZ R hRZ
  have hc : (I₀ ∪ I₁).card = I₀.card + I₁.card := card_union_of_disjoint hI
  rcases (by omega : I₀.card = 0 ∧ I₁.card = 0 ∨ I₀.card = 0 ∧ I₁.card = 1 ∨
    I₀.card = 1 ∧ I₁.card = 0 ∨ I₀.card + I₁.card = 2 ∨ 3 ≤ I₀.card + I₁.card) with
    ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | h2 | h2
  · rw [e0, e1] at hs; omega
  · -- one set of the second kind
    obtain ⟨i, hi⟩ := card_eq_one.1 (show (I₀ ∪ I₁).card = 1 by omega)
    have him : i ∈ I₀ ∪ I₁ := by rw [hi]; exact mem_singleton_self i
    rw [e0, e1, hi, sum_singleton, sum_singleton] at hs
    rw [hi, sum_singleton] at hz
    have hcov : ∀ x, x ∉ Z → x ∈ A i ∨ x ∈ R := fun x hx => by
      simp only [hR, rest, hi, mem_filter, mem_univ, true_and, mem_singleton, forall_eq]; tauto
    rcases R.eq_empty_or_nonempty with hR0 | hR0
    · have : zz τ Z R = 0 := by rw [hR0]; simp [zz]
      omega
    · have h2 := H.conn (A i) R (hRA i him) (hA i him) hRZ 1
        (by have := (h1 i (by rw [e0, zero_add] at hc; have := card_eq_zero.1 e0; subst this
                              simpa using him)).1; omega) (card_pos.2 hR0) (by
          rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => ?_)]
          · omega
          · exact (hcov x h.1).elim h.2.1 h.2.2)
      have h3 := meet_le H.card3 (A i) R (hA i him) hRZ (hRA i him)
      omega
  · -- one set of the first kind
    obtain ⟨i, hi⟩ := card_eq_one.1 (show (I₀ ∪ I₁).card = 1 by omega)
    have him : i ∈ I₀ ∪ I₁ := by rw [hi]; exact mem_singleton_self i
    rw [e0, e1, hi, sum_singleton, sum_singleton] at hs
    rw [hi, sum_singleton] at hz
    have hcov : ∀ x, x ∉ Z → x ∈ A i ∨ x ∈ R := fun x hx => by
      simp only [hR, rest, hi, mem_filter, mem_univ, true_and, mem_singleton, forall_eq]; tauto
    have hb3 : 3 ≤ (A i).card := by
      rcases mem_union.1 him with h | h
      · exact (h0 i h).1
      · have := (h1 i h).1; omega
    have h3 := meet_le H.card3 (A i) R (hA i him) hRZ (hRA i him)
    have h4 := (FF_le_meet (τ := τ) (A i) R hcov).trans h3
    -- both sets are large
    have ha : d ≤ 2 * R.card + 2 := by
      have k1 : (R.card * (d + 1) + d) * w < (R.card * R.card + R.card * l + 2 * d) * w := by
        have : R.card * (d + 1) * w + d * w + 2 * w ≤ R.card * R.card * w + R.card * l * w +
            2 * (d * w) := by omega
        rw [add_mul, add_mul, add_mul, mul_assoc 2 d]; omega
      have k1' : (R.card * (d + 1) + d + 2) * w < (R.card * R.card + R.card * l + 2 * d) * w := by
        have : R.card * (d + 1) * w + d * w + 2 * w < R.card * R.card * w + R.card * l * w +
            2 * (d * w) := by omega
        rw [add_mul, add_mul, add_mul, add_mul, mul_assoc 2 d]; exact this
      have k2 := H.cancel' k1'
      have k3 : (R.card * (d + 1) + d) * w ≤ (R.card * R.card + R.card * l) * w +
          R.card * l * w := by rw [add_mul, add_mul]; omega
      rw [← add_mul] at k3
      have k3 := H.cancel k3
      clear * - k2 k3 hl hd
      generalize R.card = r at *
      by_contra hn
      push Not at hn
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | rfl | h3
      · omega
      · omega
      · omega
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h3
        obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_lt hn
        subst hy
        nlinarith
    have hb : d ≤ 2 * (A i).card + 2 := by
      have k1 := H.size (A i) (hA i him) (f := d - 2) (by
        rw [Nat.sub_mul]; omega)
      clear * - k1 hl hd hb3
      generalize (A i).card = r at *
      by_contra hn
      push Not at hn
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hb3
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_lt hn
      subst hy
      rw [show 2 * (3 + x) + 2 + y + 1 - 2 = 2 * (3 + x) + y + 1 by omega] at k1
      nlinarith
    have h5 := H.conn (A i) R (hRA i him) (hA i him) hRZ ((d - 1) / 2) (by omega) (by omega) (by
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => ?_)]
      · omega
      · exact (hcov x h.1).elim h.2.1 h.2.2)
    have h6 : (d - 2) * w ≤ 2 * ((d - 1) / 2 * w) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right w (by omega)
    rw [Nat.sub_mul] at h6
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
    have hRe : (univ.filter fun x => x ∉ Z ∧ x ∉ A i ∧ x ∉ A j) = R := by
      ext x
      simp only [hR, rest, hi, mem_filter, mem_univ, true_and, mem_singleton, mem_insert,
        forall_eq_or_imp, forall_eq]
    have hF := FF_two H.card3 (A i) (A j) R hcov (hA i him) (hA j hjm) hRZ hD (hRA i him)
      (hRA j hjm)
    have hs' : 2 * M + (FF τ Z (A i) + FF τ Z (A j) + (zz τ Z (A i) + zz τ Z (A j))) ≤
        zz τ Z Zᶜ + 2 * M := by
      refine hs.trans ?_
      rw [add_assoc]
      refine Nat.add_le_add_left ?_ _
      have h6 : I₁.card * (2 * w) ≤ I₁.card * M := Nat.mul_le_mul_left _ (by omega)
      have h7 : (I₀.card + I₁.card) * M = 2 * M := by rw [h2]
      rw [add_mul] at h7
      omega
    have hconn := H.conn (A i) (A j) hD (hA i him) (hA j hjm)
    rw [hRe] at hconn
    obtain ⟨s1, s2⟩ := hsize i him
    obtain ⟨s3, s4⟩ := hsize j hjm
    have c1 := H.big _ (A j) (hA i him) hD s1 s3
    have c2 := H.big _ (A i) (hA j hjm) hD.symm s3 s1
    rcases Nat.eq_zero_or_pos R.card with ha | ha
    · have hR0 := card_eq_zero.1 ha
      have : zz τ Z R = 0 := by rw [hR0]; simp [zz]
      have := hconn 1 (by omega) (by omega) (by omega)
      omega
    by_cases hak : d ≤ 3 * R.card
    · -- three large sets
      have c3 := H.big R (A i) hRZ (hRA i him).symm hak s1
      have k1 : (3 * φ + 2) * w < (l * d + 2 * d) * w := by
        rw [add_mul, add_mul, mul_assoc 3, mul_assoc 2 d]; omega
      have k2 := H.cancel' k1
      clear * - k2 hl hd hφ hφ8
      have k3 : 2 * (l * d) ≤ d * d := by nlinarith
      have h9 : 2 * d * d = 2 * (d * d) := mul_assoc _ _ _
      by_cases h : d ≤ 11
      · obtain ⟨l', hl'⟩ : ∃ x, x = l * d := ⟨_, rfl⟩
        interval_cases d <;> omega
      · have := Nat.mul_le_mul_right d (show 12 ≤ d by omega)
        omega
    · -- a small rest
      have e1 : 2 * (φ * w) + (n1 τ Z R + 2 * zz τ Z R) ≤ l * d * w := by omega
      have e2 : ∀ k, k ≤ (A i).card → k ≤ (A j).card → k + l + R.card ≤ d →
          (R.card * (d + 1) + 2 * k + 4 * φ ≤ R.card * R.card + 2 * (l * d)) ∧
          (R.card * (d + 1) + 2 * k ≤ R.card * R.card + 2 * (R.card * l)) ∧
          (R.card * (d + 1) + 2 * k + 2 < R.card * R.card + R.card * l + 2 * d) := by
        intro k k1 k2 k3
        have k4 := hconn k k1 k2 k3
        refine ⟨H.cancel ?_, H.cancel ?_, H.cancel' ?_⟩
        · rw [add_mul, add_mul, add_mul, mul_assoc 2 k, mul_assoc 4, mul_assoc 2 (l * d)]; omega
        · rw [add_mul, add_mul, mul_assoc 2 k, mul_assoc 2 (R.card * l)]; omega
        · rw [add_mul, add_mul, add_mul, add_mul, mul_assoc 2 k, mul_assoc 2 d]; omega
      have k3 : 2 * (l * d) ≤ d * d := by rw [← mul_assoc]; exact Nat.mul_le_mul_right d hl
      have h9 : 2 * d * d = 2 * (d * d) := mul_assoc _ _ _
      by_cases a1 : R.card = 1
      · obtain ⟨-, k5, -⟩ := e2 ((d - 2) / 2) (by omega) (by omega) (by omega)
        rw [a1] at k5; omega
      obtain ⟨k4, k5, k6⟩ := e2 ((d + 1) / 2 - R.card) (by omega) (by omega) (by omega)
      by_cases a2 : R.card = 2
      · rw [a2] at k5; omega
      clear * - k3 k4 k6 hl hd hφ hφ8 h9 a1 a2 ha hak
      generalize R.card = r at *
      have g3 : 3 ≤ r := by omega
      have g4 : d ≤ 2 * ((d + 1) / 2 - r) + 2 * r := by omega
      generalize (d + 1) / 2 - r = k at *
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le g3
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_lt (show 3 * (3 + x) < d by omega)
      subst hy
      by_cases g5 : 3 * (3 + x) + y + 1 ≤ 24
      · nlinarith
      · nlinarith
  · -- at least three sets
    have h3 : ∀ i ∈ I₀ ∪ I₁, φ * w ≤ 2 * FF τ Z (A i) + 2 * zz τ Z (A i) + n1 τ Z (A i) := by
      intro i hi
      obtain ⟨j, hj, hij⟩ := exists_mem_ne (s := I₀ ∪ I₁) (by omega) i
      exact H.big _ (A j) (hA i hi) (hdis i hi j hj hij.symm) (hsize i hi).1 (hsize j hj).1
    have h4 := card_nsmul_le_sum _ _ _ h3
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, smul_eq_mul, hc] at h4
    have h5 : ((I₀.card + I₁.card) * φ + 2 * d) * w ≤ (l * d + I₀.card * d + 4 * I₁.card) * w := by
      have e1 : I₀.card * d * w = 2 * (I₀.card * M) := by rw [mul_assoc, ← hM]; ring
      have e2 : 4 * I₁.card * w = 2 * (I₁.card * (2 * w)) := by ring
      rw [add_mul, add_mul (l * d + _), add_mul (l * d), e1, e2, mul_assoc 2 d, ← hM,
        mul_assoc (I₀.card + I₁.card)]
      omega
    have h6 := H.cancel h5
    clear * - h6 hφ hd hl h2
    generalize I₀.card = a at *
    generalize I₁.card = b at *
    have h7 : 2 * (l * d) ≤ d * d := by nlinarith
    have h8 : 8 * d ≤ d * d := Nat.mul_le_mul_right d hd
    have h9 : 2 * d * d = 2 * (d * d) := mul_assoc _ _ _
    obtain ⟨ψ, hψ⟩ := Nat.exists_eq_add_of_le (show d ≤ φ by omega)
    have h10 : 3 * ψ ≤ (a + b) * ψ := Nat.mul_le_mul_right _ h2
    have h11 : b * 4 ≤ b * d := Nat.mul_le_mul_left _ (by omega)
    rw [hψ, mul_add, add_mul] at h6
    omega

end FaceSmall
