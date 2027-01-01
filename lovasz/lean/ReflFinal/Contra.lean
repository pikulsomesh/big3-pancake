import ReflFinal.Numbers

/-! No normal partition if the pairs of points in one bag are neighbours of two given points, and
neighbours have few common neighbours. As in `OddSharp`, with the lines lost by all points together. -/

namespace ReflFinal

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_bp)
open ReflBlow.Odd (Hg Z0)
open OddSharp (GeoL nbr mem_nbr nbr_symm inc_le few_large)
open Classical

/-- The last step for one range of `z`. -/
lemma units_i {z M μ w y l Y E l₀ z₁ z₂ w₀ : ℚ} (hl0 : 0 ≤ l) (hl : l ≤ l₀) (he1 : z - M ≤ E)
    (hy0 : 0 ≤ y) (hy : y ≤ Y) (h5 : M ≤ z * μ) (hμ : μ ≤ 1) (hμ0 : 0 ≤ μ)
    (h6 : μ / 2 * (1 - 2 * l) - y ≤ w) (h7 : w ^ 2 ≤ z * (w * (4 * l + 1 - μ) + y))
    (z0 : 0 < z₁) (k1 : z₁ ≤ z) (k2 : z ≤ z₂) (hw0 : 0 ≤ w₀)
    (hw : w₀ * z₁ + (Y + l₀) * z₁ + E / 2 ≤ z₁ / 2)
    (hw1 : z₂ * (4 * l₀) + E ≤ w₀)
    (hfin : w₀ * (z₂ * (4 * l₀) + E) + z₂ * Y < w₀ ^ 2) : False := by
  have a1 : z₁ * (1 - μ) ≤ E := by
    have := mul_le_mul_of_nonneg_right k1 (sub_nonneg.2 hμ)
    linarith
  have a2 : μ * l ≤ 1 * l := mul_le_mul_of_nonneg_right hμ hl0
  have a3 : w₀ ≤ w := by
    have : w₀ * z₁ ≤ w * z₁ := by
      have h1 : (μ / 2 - l - y) * z₁ ≤ w * z₁ := mul_le_mul_of_nonneg_right (by linarith) z0.le
      have h2 := mul_le_mul_of_nonneg_right (show l + y ≤ Y + l₀ by linarith) z0.le
      linarith
    exact le_of_mul_le_mul_right this z0
  have w0 : 0 ≤ w := hw0.trans a3
  have zp : 0 < z := z0.trans_le k1
  have b1 : z * (w * (4 * l + 1 - μ) + y) ≤ w * (z₂ * (4 * l₀) + E) + z₂ * Y := by
    have c1 : z * (1 - μ) ≤ E := by linarith
    have c2 : z * (4 * l) ≤ z₂ * (4 * l₀) := mul_le_mul k2 (by linarith) (by linarith) (by linarith)
    have c3 : z * y ≤ z₂ * Y := mul_le_mul k2 hy hy0 (by linarith)
    have c4 := mul_le_mul_of_nonneg_left (show z * (4 * l + 1 - μ) ≤ z₂ * (4 * l₀) + E by linarith) w0
    linarith
  have b2 : 0 ≤ (w - w₀) * (w + w₀ - (z₂ * (4 * l₀) + E)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The trade between the common neighbours and the constant. -/
def Trade (L D m : ℕ) : Prop :=
  (48 * L ≤ m ∧ 110 * D ≤ m) ∨ (46 * L ≤ m ∧ 122 * D ≤ m) ∨ (44 * L ≤ m ∧ 150 * D ≤ m) ∨ (40 * L ≤ m ∧ 203 * D ≤ m)

/-- **The numbers do not fit.** All numbers are divided by `m` or `m²`. -/
lemma endgame {a s ν O G h M z μ w y δ l : ℚ} (hs : 0 ≤ s) (hν : 0 ≤ ν) (hl0 : 0 ≤ l)
    (hl : (48 * l ≤ 1 ∧ 110 * δ ≤ 1) ∨ (46 * l ≤ 1 ∧ 122 * δ ≤ 1) ∨ (44 * l ≤ 1 ∧ 150 * δ ≤ 1) ∨ (40 * l ≤ 1 ∧ 203 * δ ≤ 1))
    (ha : 2 ≤ 5 * a) (ha2 : a ≤ 2 + s)
    (h1 : 49 * a + 100 * ν + 45 * s ≤ 58 * O + 40 * G + 11 * l + 100 * δ) (hO : 2 * O ≤ a) (hG : G ≤ O)
    (h2 : G ≤ M + s + 2 * l) (h3 : z ≤ G + ν + h + δ) (hh : 40 * h ≤ 4 * l + 2 * s) (h4 : 2 * y ≤ a - 2 * M)
    (hy0 : 0 ≤ y) (h9 : G ≤ z) (h5 : M ≤ z * μ) (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1) (hμa : μ ≤ a)
    (h6 : μ / 2 * (1 - 2 * l) - y ≤ w) (h7 : w ^ 2 ≤ z * (w * (4 * l + 1 - μ) + y)) : False := by
  have z0 : 16 / 100 ≤ z := by rcases hl with ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩ <;> linarith
  by_cases k : z ≤ 33 / 100
  · have a1 : a ≤ 2 * z + 57 / 1000 := by rcases hl with ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩ <;> linarith
    have e1 : z - M ≤ 7941 / 100000 := by rcases hl with ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩ <;> linarith
    have a2 : z * μ ≤ z * (2 * z + 57 / 1000) := mul_le_mul_of_nonneg_left (hμa.trans a1) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 k)]
  push Not at k
  rcases hl with ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩ | ⟨hl, hδ⟩
  · have y1 : y ≤ 7013 / 100000 := by linarith
    have e1 : z - M ≤ 7941 / 100000 := by linarith
    have z3 : z ≤ 513 / 500 := by linarith
    have l1 : l ≤ 1 / 48 := by linarith
    by_cases k1 : z ≤ 16 / 25
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 33 / 100) (z₂ := 16 / 25) (w₀ := 2887 / 10000)
        (by norm_num) k.le k1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k1
    by_cases k2 : z ≤ 187 / 200
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 16 / 25) (z₂ := 187 / 200) (w₀ := 3469 / 10000)
        (by norm_num) k1.le k2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k2
    exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 187 / 200) (z₂ := 513 / 500) (w₀ := 733 / 2000)
        (by norm_num) k2.le z3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have y1 : y ≤ 6995 / 100000 := by linarith
    have e1 : z - M ≤ 7856 / 100000 := by linarith
    have z3 : z ≤ 1024 / 1000 := by linarith
    have l1 : l ≤ 1 / 46 := by linarith
    by_cases k1 : z ≤ 64 / 100
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 33 / 100) (z₂ := 64 / 100) (w₀ := 2892 / 10000)
        (by norm_num) k.le k1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k1
    by_cases k2 : z ≤ 925 / 1000
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 64 / 100) (z₂ := 925 / 1000) (w₀ := 3469 / 10000)
        (by norm_num) k1.le k2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k2
    exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 925 / 1000) (z₂ := 1024 / 1000) (w₀ := 3658 / 10000)
        (by norm_num) k2.le z3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have y1 : y ≤ 3419 / 50000 := by linarith
    have e1 : z - M ≤ 7579 / 100000 := by linarith
    have z3 : z ≤ 1021 / 1000 := by linarith
    have l1 : l ≤ 1 / 44 := by linarith
    by_cases k1 : z ≤ 67 / 100
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 33 / 100) (z₂ := 67 / 100) (w₀ := 147 / 500)
        (by norm_num) k.le k1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k1
    by_cases k2 : z ≤ 193 / 200
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 67 / 100) (z₂ := 193 / 200) (w₀ := 3523 / 10000)
        (by norm_num) k1.le k2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k2
    exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 193 / 200) (z₂ := 1021 / 1000) (w₀ := 231 / 625)
        (by norm_num) k2.le z3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have y1 : y ≤ 173 / 2500 := by linarith
    have e1 : z - M ≤ 3767 / 50000 := by linarith
    have z3 : z ≤ 1017 / 1000 := by linarith
    have l1 : l ≤ 1 / 40 := by linarith
    by_cases k1 : z ≤ 16 / 25
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 33 / 100) (z₂ := 16 / 25) (w₀ := 729 / 2500)
        (by norm_num) k.le k1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k1
    by_cases k2 : z ≤ 181 / 200
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 16 / 25) (z₂ := 181 / 200) (w₀ := 3469 / 10000)
        (by norm_num) k1.le k2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k2
    by_cases k3 : z ≤ 99 / 100
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 181 / 200) (z₂ := 99 / 100) (w₀ := 3641 / 10000)
        (by norm_num) k2.le k3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k3
    by_cases k4 : z ≤ 101 / 100
    · exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 99 / 100) (z₂ := 101 / 100) (w₀ := 3677 / 10000)
        (by norm_num) k3.le k4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push Not at k4
    exact units_i hl0 l1 e1 hy0 y1 h5 hμ hμ0 h6 h7 (z₁ := 101 / 100) (z₂ := 1017 / 1000) (w₀ := 737 / 2000)
        (by norm_num) k4.le z3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
/-- **The numbers do not fit**, before the division by `m` and `m²`. -/
lemma scale {m a s ν O G h M z μ w y D L x : ℚ} (hmQ : 0 < m) (hs : 0 ≤ s) (hν : 0 ≤ ν) (hL : 0 ≤ L) (hy : 0 ≤ y)
    (hμ0 : 0 ≤ μ) (hx : 0 ≤ x) 
    (q12 : (48 * L ≤ m ∧ 110 * D ≤ m) ∨ (46 * L ≤ m ∧ 122 * D ≤ m) ∨ (44 * L ≤ m ∧ 150 * D ≤ m) ∨ (40 * L ≤ m ∧ 203 * D ≤ m)) (ha : 2 * m ≤ 5 * a) (ha2 : a ≤ 2 * m + s)
    (q1 : 49 * (m * a) + 100 * ν + 45 * (m * s) ≤ 58 * O + 40 * G + 11 * (L * m) + 100 * (D * m))
    (q2 : 2 * O ≤ m * a) (hGO : G ≤ O) (q3 : G ≤ M + m * s + 2 * (L * m)) (q4 : m * z ≤ G + ν + h + D * m)
    (q5 : 40 * h ≤ 4 * (L * m) + 2 * (m * s)) (q6 : 2 * y + 2 * M ≤ m * a) (q7 : G ≤ m * z) (q8 : M ≤ z * μ)
    (hμ : μ ≤ m) (hμa : μ ≤ a) (q9 : w ^ 2 ≤ z * (w * (4 * L + (m - μ)) + m * y))
    (q10 : x * m ≤ w + x * (2 * L) + y) (q11 : μ ≤ 2 * x) : False := by
  have hmm : (0 : ℚ) < m * m := by positivity
  refine endgame (a := a / m) (s := s / m) (ν := ν / (m * m)) (O := O / (m * m))
    (G := G / (m * m)) (h := h / (m * m)) (M := M / (m * m))
    (z := z / m) (μ := μ / m) (w := w / (m * m)) (y := y / (m * m))
    (δ := D / m) (l := L / m) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by positivity) ?_ ?_ (by positivity) ?_ ?_ ?_ ?_
  · simp only [← mul_div_assoc, div_le_one hmQ]; exact q12
  · rw [← mul_div_assoc, le_div_iff₀ hmQ]; exact ha
  · rw [div_le_iff₀ hmQ, add_mul, div_mul_cancel₀ _ hmQ.ne']; exact ha2
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : (49 * (a / m) + 100 * (ν / (m * m)) + 45 * (s / m) : ℚ) * (m * m) =
      49 * (m * a) + 100 * ν + 45 * (m * s) := by field_simp
    have e2 : (58 * (O / (m * m)) + 40 * (G / (m * m)) + 11 * (L / m) + 100 * (D / m) : ℚ) *
      (m * m) = 58 * O + 40 * G + 11 * (L * m) + 100 * (D * m) := by field_simp
    rw [e1, e2]; exact q1
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : (2 * (O / (m * m)) : ℚ) * (m * m) = 2 * O := by field_simp
    have e2 : (a / m : ℚ) * (m * m) = m * a := by field_simp
    rw [e1, e2]; exact q2
  · exact div_le_div_of_nonneg_right hGO hmm.le
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : (G / (m * m) : ℚ) * (m * m) = G := by field_simp
    have e2 : (M / (m * m) + s / m + 2 * (L / m) : ℚ) * (m * m) = M + m * s + 2 * (L * m) := by field_simp
    rw [e1, e2]; exact q3
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : (z / m : ℚ) * (m * m) = m * z := by field_simp
    have e2 : (G / (m * m) + ν / (m * m) + h / (m * m) + D / m : ℚ) * (m * m) =
      G + ν + h + D * m := by field_simp
    rw [e1, e2]; exact q4
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : (40 * (h / (m * m)) : ℚ) * (m * m) = 40 * h := by field_simp
    have e2 : (4 * (L / m) + 2 * (s / m) : ℚ) * (m * m) = 4 * (L * m) + 2 * (m * s) := by field_simp
    rw [e1, e2]; exact q5
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : (2 * (y / (m * m)) : ℚ) * (m * m) = 2 * y := by field_simp
    have e2 : (a / m - 2 * (M / (m * m)) : ℚ) * (m * m) = m * a - 2 * M := by field_simp
    rw [e1, e2]; linarith
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : (G / (m * m) : ℚ) * (m * m) = G := by field_simp
    have e2 : (z / m : ℚ) * (m * m) = m * z := by field_simp
    rw [e1, e2]; exact q7
  · rw [div_mul_div_comm]; exact div_le_div_of_nonneg_right q8 hmm.le
  · rw [div_le_one hmQ]; exact hμ
  · exact div_le_div_of_nonneg_right hμa hmQ.le
  · refine le_of_mul_le_mul_right ?_ hmm
    have e1 : ((μ / m : ℚ) / 2 * (1 - 2 * (L / m)) - y / (m * m)) * (m * m) =
      (μ : ℚ) / 2 * (m - 2 * L) - y := by field_simp
    have e2 : (w / (m * m) : ℚ) * (m * m) = w := by field_simp
    rw [e1, e2]
    have h1 := mul_le_mul_of_nonneg_right q11 (show (0 : ℚ) ≤ m - 2 * L by
      rcases q12 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith)
    linarith
  · refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < m * m * (m * m) by positivity)
    have e1 : (w / (m * m) : ℚ) ^ 2 * (m * m * (m * m)) = w ^ 2 := by field_simp
    have e2 : (z / m * (w / (m * m) * (4 * (L / m) + 1 - μ / m) + y / (m * m)) : ℚ) *
      (m * m * (m * m)) = z * (w * (4 * L + (m - μ)) + m * y) := by
      field_simp; ring
    rw [e1, e2]; exact q9

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X J : Finset P} {bag : P → V} {m n d L : ℕ}

section
variable (B : BagJ tr X J bag m n d) (N : Normal fun t => (tr t).image bag) {Np Nq : Finset P}
include B N

/-- the good lines -/
local notation "Gd" => hG N J (wt' (X ∪ J) bag) m
/-- the points in huge parts -/
local notation "Ap" => hA N (X ∪ J) m

/-- the good lines with a point in `Np` and another one in `Nq`, both in huge parts -/
noncomputable def mx (X J : Finset P) (bag : P → V) (N : Normal fun t => (tr t).image bag) (m : ℕ)
    (Np Nq : Finset P) : Finset T :=
  (hG N J (wt' (X ∪ J) bag) m).filter fun t => ∃ S ∈ tr t, ∃ R ∈ tr t, S ∈ hA N (X ∪ J) m ∧ R ∈ hA N (X ∪ J) m ∧
    S ∈ Np ∧ R ∈ Nq ∧ S ≠ R

/-- The two points of a good line in huge parts. -/
lemma good_pair {t : T} (ht : t ∈ Gd) : ∃ S ∈ tr t, ∃ R ∈ tr t, S ∈ Ap ∧ R ∈ Ap ∧ S ≠ R := by
  have K := host_hF B N
  have h1 := (mem_filter.1 ht).1
  obtain ⟨S, R, hne, h⟩ := card_eq_two.1 (K.two t h1)
  have hS : S ∈ hp N t := by rw [h]; simp
  have hR : R ∈ hp N t := by rw [h]; simp
  exact ⟨S, K.sub t h1 hS, R, K.sub t h1 hR, K.subA t h1 hS, K.subA t h1 hR, hne⟩

variable (sup : ∀ p, p ∉ X ∪ J → p ∉ Np → p ∉ Nq → wt' (X ∪ J) bag (bag p) = 1)
  (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
  (cP : Np.card ≤ m) (cQ : Nq.card ≤ m)

include sup cP cQ in
/-- The number of points in huge parts. -/
lemma A_le : (Ap).card ≤ 2 * m + ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card := by
  have h : Ap ⊆ (Np ∪ Nq) ∪ (Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1 := by
    intro p hp
    by_cases h1 : p ∈ Np
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : p ∈ Nq
    · exact mem_union_left _ (mem_union_right _ h2)
    exact mem_union_right _ (mem_filter.2 ⟨hp, sup p (mem_filter.1 hp).2.1 h1 h2⟩)
  have h1 := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

include sup hP hQ cP cQ in
/-- Almost all good lines are mixed. -/
lemma mx_big : (Gd).card ≤ (mx X J bag N m Np Nq).card +
    m * ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card + 2 * (L * m) := by
  have h : Gd ⊆ ((mx X J bag N m Np Nq) ∪ ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).biUnion
      fun p => univ.filter fun t => p ∈ tr t) ∪
      ((Np.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Np, R ≠ S ∧ R ∈ tr t) ∪
        Nq.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Nq, R ≠ S ∧ R ∈ tr t) := by
    intro t ht
    obtain ⟨S, hS, R, hR, aS, aR, hne⟩ := good_pair B N ht
    have key : ∀ S ∈ tr t, S ∈ Ap → S ∉ Np → S ∉ Nq → t ∈ ((mx X J bag N m Np Nq) ∪
        ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).biUnion
          fun p => univ.filter fun t => p ∈ tr t) := fun S hS aS h1 h2 =>
      mem_union_right _ (mem_biUnion.2 ⟨S, mem_filter.2 ⟨aS, sup S (mem_filter.1 aS).2.1 h1 h2⟩,
        mem_filter.2 ⟨mem_univ _, hS⟩⟩)
    by_cases h1 : S ∈ Np <;> by_cases h2 : S ∈ Nq <;> by_cases h3 : R ∈ Np <;>
      by_cases h4 : R ∈ Nq
    all_goals first
      | exact mem_union_left _ (key S hS aS h1 h2)
      | exact mem_union_left _ (key R hR aR h3 h4)
      | exact mem_union_left _ (mem_union_left _ (mem_filter.2
          ⟨ht, S, hS, R, hR, aS, aR, h1, h4, hne⟩))
      | exact mem_union_left _ (mem_union_left _ (mem_filter.2
          ⟨ht, R, hR, S, hS, aR, aS, h3, h2, hne.symm⟩))
      | exact mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨S, h1,
          mem_filter.2 ⟨mem_univ _, hS, R, h3, hne.symm, hR⟩⟩))
      | exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨S, h2,
          mem_filter.2 ⟨mem_univ _, hS, R, h4, hne.symm, hR⟩⟩))
  have h1 := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have h2 : (((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).biUnion
      fun p => univ.filter fun t => p ∈ tr t).card ≤
      m * ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card :=
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun p _ => B.Γ.deg p)).trans
      (le_of_eq (by rw [smul_eq_mul, mul_comm]))
  have h3 : ∀ Y : Finset P, Y.card ≤ m → (∀ S ∈ Y, (Y ∩ nbr tr S).card ≤ L) →
      (Y.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card ≤
        L * m := fun Y hY hL => by
    set F := Y.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t with hF
    have k1 : F.card * 2 ≤ ∑ S ∈ Y, (univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card := by
      have k2 : ∀ S ∈ Y, (F.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card ≤
          (univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card := fun S _ =>
        card_le_card (filter_subset_filter _ (subset_univ _))
      refine le_trans ?_ (sum_le_sum k2)
      simp only [card_filter _ F]
      rw [sum_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t ht => ?_
      obtain ⟨S, hS, ht⟩ := mem_biUnion.1 ht
      obtain ⟨-, hSt, R, hR, hne, hRt⟩ := mem_filter.1 ht
      rw [← card_filter, ← card_pair hne]
      refine card_le_card fun x hx => ?_
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_filter.2 ⟨hR, hRt, S, hS, hne.symm, hSt⟩, mem_filter.2 ⟨hS, hSt, R, hR, hne, hRt⟩]
    have k3 := sum_le_card_nsmul Y _ (2 * L) fun S hS => (inc_le B.Γ S Y).trans (Nat.mul_le_mul_left _ (hL S hS))
    rw [smul_eq_mul] at k3
    have k4 : Y.card * (2 * L) ≤ 2 * (L * m) := by
      have := Nat.mul_le_mul_right (2 * L) hY; linarith
    omega
  have h4 := h3 Np cP hP
  have h5 := h3 Nq cQ hQ
  linarith

include sup hP hQ in
/-- The hosted lines through the additional points. -/
lemma hJ_le (hJp : J ⊆ Np) (hJq : J ⊆ Nq) : (hJ N J m).card ≤ 4 * (L * J.card) +
    2 * (((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card * J.card) := by
  set S₁ := (Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1 with hS₁
  have h : hJ N J m ⊆ J.biUnion fun y => ((univ.filter fun t => y ∈ tr t ∧ ∃ R ∈ Np, R ≠ y ∧ R ∈ tr t) ∪
      univ.filter fun t => y ∈ tr t ∧ ∃ R ∈ Nq, R ≠ y ∧ R ∈ tr t) ∪
      univ.filter fun t => y ∈ tr t ∧ ∃ R ∈ S₁, R ≠ y ∧ R ∈ tr t := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    push Not at h2
    obtain ⟨y, hyt, hyJ⟩ := h2
    obtain ⟨-, Y, hY, hY2⟩ := mem_filter.1 h1
    rw [ct_eq B N] at hY2
    obtain ⟨R, hR, hne⟩ := exists_mem_ne (by omega : 1 < ((tr t).filter fun p => pa N p = Y).card) y
    obtain ⟨hRt, hRY⟩ := mem_filter.1 hR
    refine mem_biUnion.2 ⟨y, hyJ, ?_⟩
    by_cases k1 : R ∈ Np
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hyt, R, k1, hne, hRt⟩))
    by_cases k2 : R ∈ Nq
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hyt, R, k2, hne, hRt⟩))
    have k3 : R ∉ X ∪ J := fun h => (mem_union.1 h).elim (B.avoid t R hRt) fun h => k1 (hJp h)
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hyt, R, mem_filter.2 ⟨mem_filter.2
      ⟨mem_univ _, k3, hRY ▸ hY⟩, sup R k3 k1 k2⟩, hne, hRt⟩)
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (4 * L + 2 * S₁.card) fun y hy => ?_).trans
    (le_of_eq (by rw [smul_eq_mul]; ring))))
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  have h1 := (inc_le B.Γ y Np).trans (Nat.mul_le_mul_left 2 (hP y (hJp hy)))
  have h2 := (inc_le B.Γ y Nq).trans (Nat.mul_le_mul_left 2 (hQ y (hJq hy)))
  have h3 := (inc_le B.Γ y S₁).trans (Nat.mul_le_mul_left 2 (card_le_card inter_subset_left))
  omega

omit B in
/-- The mixed lines for `Nq`, `Np`. -/
lemma mx_comm : mx X J bag N m Nq Np = mx X J bag N m Np Nq := by
  ext t
  simp only [mx, mem_filter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩ <;>
  · rintro ⟨S, hS, R, hR, aS, aR, h1, h2, hne⟩
    exact ⟨R, hR, S, hS, aR, aS, h2, h1, hne.symm⟩

set_option maxHeartbeats 1000000 in
/-- **There is no normal partition**, if the points in `Np` are on many mixed lines. -/
theorem contra_side (hL : ∀ p q, q ∈ nbr tr p → (nbr tr p ∩ nbr tr q).card ≤ L)
    (sup : ∀ p, p ∉ X ∪ J → p ∉ Np → p ∉ Nq → wt' (X ∪ J) bag (bag p) = 1)
    (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
    (cP : Np.card ≤ m) (cQ : Nq.card ≤ m) (hPQ : Np ∩ Nq ⊆ X ∪ J) (hJp : J ⊆ Np) (hJq : J ⊆ Nq) (hjL : J.card ≤ L)
    (hLn : Trade L (d + 26) m)
    (hls : 2 * ∑ S ∈ hA N (X ∪ J) m ∩ Np, (m - ((mx X J bag N m Np Nq).filter fun t => S ∈ tr t).card) ≤
      m * (hA N (X ∪ J) m).card - 2 * (mx X J bag N m Np Nq).card)
    (hls' : 2 * (mx X J bag N m Np Nq).card ≤ m * (hA N (X ∪ J) m).card) : False := by
  obtain ⟨t1, t2⟩ : 93 * (d + 26) ≤ m ∧ 40 * L ≤ m := by unfold Trade at hLn; omega
  have aA := A_le B N sup cP cQ
  have hFJ := hJ_le B N sup hP hQ hJp hJq
  obtain ⟨n1, n2, n3⟩ := numbers B N t1 hjL t2 aA hFJ
  have gM := mx_big B N sup hP hQ cP cQ
  have hGF : (Gd).card ≤ (hO N J m).card := card_le_card (filter_subset _ _)
  have hm6 := B.H.hm
  have m0 : 0 < m := by omega
  obtain ⟨d', -⟩ : ∃ d' : P, d' ∈ Ap := card_pos.1 (by omega)
  have hFJ' : 40 * (hJ N J m).card ≤ 4 * (L * m) +
      2 * (m * ((hA N (X ∪ J) m).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card) := by
    have j1 := Nat.mul_le_mul_left L (show 40 * J.card ≤ m by omega)
    have j2 := Nat.mul_le_mul_left ((hA N (X ∪ J) m).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card
      (show 40 * J.card ≤ m by omega)
    rw [mul_left_comm] at j1 j2
    rw [mul_comm _ m] at j2
    omega
  set A := hA N (X ∪ J) m with hAdef
  set sA := (A.filter fun p => wt' (X ∪ J) bag (bag p) = 1).card with hsA
  set M := mx X J bag N m Np Nq with hM
  set z := zz (X ∪ J) bag N d' with hz
  have hMG : M ⊆ Gd := filter_subset _ _
  have hzt : ∀ t ∈ M, z t ∈ tr t ∧ z t ∉ A := fun t ht => zz_spec B N d' t (hMG ht)
  have hzS : ∀ t ∈ M, z t ∈ zS N (X ∪ J) bag := fun t ht => zz_mem B N d' t (hMG ht)
  -- the mixed lines at a point
  let dg : P → ℕ := fun S => (M.filter fun t => S ∈ tr t).card
  have dgm : ∀ S, dg S ≤ m := fun S => (card_le_card fun t ht =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩).trans (B.Γ.deg S)
  -- the outer points
  let Mz : P → ℕ := fun y => (M.filter fun t => z t = y).card
  let gg : P → ℕ := fun y => gz Gd z y
  have hMz : ∀ y, Mz y ≤ gg y := fun y => card_le_card (filter_subset_filter _ hMG)
  have ggm : ∀ y, gg y ≤ m := fun y => (card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h2 ▸ (zz_spec B N d' t h1).1⟩).trans (B.Γ.deg y)
  have sM : M.card = ∑ y ∈ zS N (X ∪ J) bag, Mz y := card_eq_sum_card_fiberwise hzS
  have sG : (Gd).card = ∑ y ∈ zS N (X ∪ J) bag, gg y :=
    card_eq_sum_card_fiberwise fun t ht => zz_mem B N d' t ht
  have ggb : ∀ y ∈ zS N (X ∪ J) bag, m ≤ gg y + nz' N m y + nj N J m y + (m - (univ.filter fun t => y ∈ tr t).card) :=
    fun y hy => gz_big B N d' hy
  -- the number of outer points
  have sN := sum_nz' B N
  have sJ := sum_nj B N
  have cZ : m * (zS N (X ∪ J) bag).card ≤ (Gd).card + (hN N m).card + (hJ N J m).card + (d + 26) * m := by
    have h1 : (zS N (X ∪ J) bag).card * m ≤ (Gd).card + (hN N m).card + (hJ N J m).card +
        ∑ y ∈ zS N (X ∪ J) bag, (m - (univ.filter fun t => y ∈ tr t).card) := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ ggb).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sG]
      omega
    have h2 : ∑ y ∈ zS N (X ∪ J) bag, (m - (univ.filter fun t => y ∈ tr t).card) ≤ d * m :=
      (sum_le_sum_of_subset fun y hy => mem_compl.2 (mem_filter.1 hy).2.1).trans B.los
    have h3 : d * m ≤ (d + 26) * m := Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm m]
    omega
  have cG : (Gd).card ≤ m * (zS N (X ∪ J) bag).card := by
    rw [sG, mul_comm, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun y _ => ggm y
  -- each mixed line at `y` has two points in huge parts
  have inA : ∀ y, Mz y ≤ A.card := by
    intro y
    have h1 : (M.filter fun t => z t = y).card * 2 ≤
        ∑ S ∈ A ∩ nbr tr y, ((M.filter fun t => z t = y).filter fun t => S ∈ tr t).card := by
      simp only [card_filter _ (M.filter fun t => z t = y)]
      rw [sum_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t ht => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨S, hS, R, hR, aS, aR, -, -, hne⟩ := (mem_filter.1 h1).2
      rw [← card_filter, ← card_pair hne]
      have key : ∀ x ∈ tr t, x ∈ A → x ∈ A ∩ nbr tr y := fun x hx aX =>
        mem_inter.2 ⟨aX, mem_nbr.2 ⟨fun h => (hzt t h1).2 (by rw [h2, ← h]; exact aX), t,
          h2 ▸ (hzt t h1).1, hx⟩⟩
      refine card_le_card fun x hx => ?_
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_filter.2 ⟨key _ hS aS, hS⟩, mem_filter.2 ⟨key _ hR aR, hR⟩]
    have h2 : ∀ S ∈ A ∩ nbr tr y, ((M.filter fun t => z t = y).filter fun t => S ∈ tr t).card ≤ 2 := by
      intro S hS
      have h3 := (mem_nbr.1 (mem_inter.1 hS).2).1
      refine (card_le_card fun t ht => ?_).trans (B.Γ.two h3)
      obtain ⟨h4, h5⟩ := mem_filter.1 ht
      obtain ⟨h6, h7⟩ := mem_filter.1 h4
      exact mem_filter.2 ⟨mem_univ _, h5, h7 ▸ (hzt t h6).1⟩
    have h3 := h1.trans (sum_le_card_nsmul _ _ 2 h2)
    have h4 : (A ∩ nbr tr y).card ≤ A.card := card_le_card inter_subset_left
    rw [smul_eq_mul] at h3
    change (M.filter fun t => z t = y).card ≤ _
    omega
  -- a point with the most mixed lines
  have hne : (zS N (X ∪ J) bag).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, card_empty] at cG
    have e1 : 93 * ((d + 26) * m) ≤ m * m := by
      have := Nat.mul_le_mul_right m t1; linarith
    have e2 : 40 * (L * m) ≤ m * m := by
      have := Nat.mul_le_mul_right m t2; linarith
    have e3 : 40 * (m * m) ≤ 100 * (m * A.card) := by
      have := Nat.mul_le_mul_left m n1; linarith
    have e4 : 0 < m * m := Nat.mul_pos m0 m0
    omega
  obtain ⟨z₀, hz₀, hmax⟩ := exists_max_image _ Mz hne
  have hMzm : Mz z₀ ≤ m := (hMz z₀).trans (ggm z₀)
  have hzz : M.card ≤ (zS N (X ∪ J) bag).card * Mz z₀ := by
    rw [sM, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmax
  -- its neighbours
  set X0 := (A ∩ Np) ∩ nbr tr z₀ with hX0
  set F0 := Nq \ nbr tr z₀ with hF0
  have zne : ∀ t ∈ M, ∀ R, R ∈ A → R ≠ z t := fun t ht R hR h => (hzt t ht).2 (h ▸ hR)
  have cX0 : Mz z₀ ≤ 2 * X0.card := by
    refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ z₀ (A ∩ Np))
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨S, hS, R, hR, aS, aR, pS, pR, hne⟩ := (mem_filter.1 h1).2
    exact mem_filter.2 ⟨mem_univ _, h2 ▸ (hzt t h1).1, S, mem_inter.2 ⟨aS, pS⟩,
      h2 ▸ zne t h1 S aS, hS⟩
  have cF0 : 2 * F0.card + Mz z₀ ≤ 2 * m := by
    have h1 : Mz z₀ ≤ 2 * (Nq ∩ nbr tr z₀).card := by
      refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ z₀ Nq)
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨S, hS, R, hR, aS, aR, pS, pR, hne⟩ := (mem_filter.1 h1).2
      exact mem_filter.2 ⟨mem_univ _, h2 ▸ (hzt t h1).1, R, pR, h2 ▸ zne t h1 R aR, hR⟩
    have h2 : F0.card + _ = _ := card_sdiff_add_card_inter Nq (nbr tr z₀)
    omega
  -- the lines at the points of `X0` with a point in `F0`
  let W : P → Finset T := fun S => M.filter fun t => S ∈ tr t ∧ ∃ R ∈ F0, R ≠ S ∧ R ≠ z t ∧ R ∈ tr t
  have hS1 : ∀ S ∈ X0, dg S ≤ (W S).card + 2 * L ∧ (W S).card ≤ 2 * (F0 ∩ nbr tr S).card := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_inter.1 hS
    obtain ⟨aS, pS⟩ := mem_inter.1 h1
    constructor
    · have h3 : (M.filter fun t => S ∈ tr t) ⊆ W S ∪
            univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ nbr tr z₀, R ≠ S ∧ R ∈ tr t := by
        intro t ht
        obtain ⟨tM, hSt⟩ := mem_filter.1 ht
        obtain ⟨S', hS', R, hR, aS', aR, pS', pR, hne⟩ := (mem_filter.1 tM).2
        by_cases h : R = S
        · subst h
          exact absurd (hPQ (mem_inter.2 ⟨pS, pR⟩)) (mem_filter.1 aS).2.1
        · by_cases h' : R ∈ nbr tr z₀
          · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hSt, R, h', h, hR⟩)
          · exact mem_union_left _ (mem_filter.2 ⟨tM, hSt, R, mem_sdiff.2 ⟨pR, h'⟩, h,
              zne t tM R aR, hR⟩)
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      have h6 := (inc_le B.Γ S (nbr tr z₀)).trans (Nat.mul_le_mul_left 2 (hL z₀ S h2))
      change (M.filter fun t => S ∈ tr t).card ≤ _
      omega
    · refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ S F0)
      obtain ⟨-, h3, R, h4, h5, -, h6⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, h3, R, h4, h5, h6⟩
  let WW := X0.biUnion W
  have hWM : ∀ t ∈ WW, t ∈ M := fun t ht => by
    obtain ⟨S, -, h⟩ := mem_biUnion.1 ht
    exact (mem_filter.1 h).1
  have low : ∑ S ∈ X0, dg S ≤ WW.card + X0.card * (2 * L) := by
    have h1 : WW.card = ∑ S ∈ X0, (W S).card := by
      refine card_biUnion fun S hS S' hS' hne => disjoint_left.2 fun t h1 h2 => ?_
      have mm : ∀ S ∈ X0, S ∈ A ∧ S ∈ nbr tr z₀ := fun S hS => by
        have h := mem_inter.1 hS
        exact ⟨(mem_inter.1 h.1).1, h.2⟩
      obtain ⟨tM, k1, R, k2, k3, k4, k5⟩ := mem_filter.1 h1
      obtain ⟨-, l1, -⟩ := mem_filter.1 h2
      have hR : R ≠ S' := fun h => (mem_sdiff.1 k2).2 (h ▸ (mm S' hS').2)
      have h6 : ({z t, R, S, S'} : Finset P) ⊆ tr t := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [(hzt t tM).1, k5, k1, l1]
      have h7 := card_le_card h6
      rw [B.Γ.card3, card_insert_of_notMem, card_insert_of_notMem, card_pair hne] at h7
      · omega
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨k3, hR⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨k4.symm, (zne t tM S (mm S hS).1).symm, (zne t tM S' (mm S' hS').1).symm⟩
    rw [h1, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun S hS => (hS1 S hS).1
  let cnt : P → ℕ := fun y => (WW.filter fun t => z t = y).card
  have up : ∀ S ∈ X0, ∀ t ∈ W S, cnt (z t) ≤ 4 * L + (m - Mz z₀) + (m - dg S) := by
    intro S hS t₀ ht₀
    obtain ⟨tM, hSt, -⟩ := mem_filter.1 ht₀
    have aS : S ∈ A := (mem_inter.1 (mem_inter.1 hS).1).1
    have hy : S ∈ nbr tr (z t₀) := mem_nbr.2 ⟨zne _ tM S aS, t₀, (hzt _ tM).1, hSt⟩
    have h3 : cnt (z t₀) ≤ 2 * (F0 ∩ nbr tr (z t₀)).card := by
      refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ (z t₀) F0)
      obtain ⟨k1, k2⟩ := mem_filter.1 ht
      obtain ⟨S', -, k1⟩ := mem_biUnion.1 k1
      obtain ⟨tM', -, R, k3, -, k4, k5⟩ := mem_filter.1 k1
      exact mem_filter.2 ⟨mem_univ _, k2 ▸ (hzt _ tM').1, R, k3, k2 ▸ k4, k5⟩
    have h4 : (F0 ∩ nbr tr (z t₀)).card ≤ (nbr tr (z t₀) ∩ nbr tr S).card + (F0 \ nbr tr S).card := by
      refine le_trans (card_le_card fun R hR => ?_) (card_union_le _ _)
      obtain ⟨k1, k2⟩ := mem_inter.1 hR
      by_cases h : R ∈ nbr tr S
      · exact mem_union_left _ (mem_inter.2 ⟨k2, h⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨k1, h⟩)
    have h5 := hL (z t₀) S hy
    have h6 := card_sdiff_add_card_inter F0 (nbr tr S)
    have h7 := hS1 S hS
    have h8 := dgm S
    omega
  -- the sum of the squares
  have sq1 : ∑ y ∈ zS N (X ∪ J) bag, cnt y ^ 2 = ∑ t ∈ WW, cnt (z t) := by
    rw [← sum_fiberwise_of_maps_to (s := WW) (t := zS N (X ∪ J) bag) (g := z) (fun t ht => hzS t (hWM t ht))
      (fun t => cnt (z t))]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2], sum_const, smul_eq_mul, sq]
  have sq2 : ∑ t ∈ WW, cnt (z t) ≤ WW.card * (4 * L + (m - Mz z₀)) + m * ∑ S ∈ A ∩ Np, (m - dg S) := by
    have h1 : ∀ t ∈ WW, cnt (z t) ≤ (4 * L + (m - Mz z₀)) + ∑ S ∈ X0, if t ∈ W S then (m - dg S) else 0 := by
      intro t ht
      obtain ⟨S, hS, h⟩ := mem_biUnion.1 ht
      refine (up S hS t h).trans (Nat.add_le_add_left ?_ _)
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun S => if t ∈ W S then (m - dg S) else 0)
        (fun _ _ => Nat.zero_le _) hS)
      exact (ite_eq_left h).symm
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm]
    refine Nat.add_le_add_left ?_ _
    rw [mul_sum]
    refine le_trans (sum_le_sum (g := fun S => m * (m - dg S)) fun S _ => ?_)
      (sum_le_sum_of_subset inter_subset_left)
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun t ht => ?_) (dgm S))
    obtain ⟨tM, hSt, -⟩ := mem_filter.1 (mem_filter.1 ht).2
    exact mem_filter.2 ⟨tM, hSt⟩
  have sq3 : WW.card ^ 2 ≤ (zS N (X ∪ J) bag).card * ∑ t ∈ WW, cnt (z t) := by
    have h1 : WW.card = ∑ y ∈ zS N (X ∪ J) bag, cnt y :=
      card_eq_sum_card_fiberwise fun t ht => hzS t (hWM t ht)
    rw [h1, ← sq1]
    have h2 := sum_mul_sq_le_sq_mul_sq (zS N (X ∪ J) bag) (fun _ => (1 : ℕ)) cnt
    simpa using h2
  have cX1 : X0.card * m ≤ ∑ S ∈ X0, dg S + ∑ S ∈ A ∩ Np, (m - dg S) := by
    have h2 : X0.card * m = ∑ S ∈ X0, (dg S + (m - dg S)) := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S _ => by have := dgm S; omega
    rw [h2, sum_add_distrib]
    exact Nat.add_le_add_left (sum_le_sum_of_subset inter_subset_left) _
  have inz := inA z₀
  change 2 * ∑ S ∈ A ∩ Np, (m - dg S) ≤ _ at hls
  have low' : X0.card * m ≤ WW.card + X0.card * (2 * L) + ∑ S ∈ A ∩ Np, (m - dg S) := by omega
  have sq4 := sq3.trans (Nat.mul_le_mul_left _ sq2)
  generalize ∑ S ∈ A ∩ Np, (m - dg S) = y₁ at *
  -- in units of `m`
  have hmQ : (0 : ℚ) < m := by exact_mod_cast m0
  have hmm : (0 : ℚ) < m * m := by positivity
  have e0 : ((m - Mz z₀ : ℕ) : ℚ) = m - Mz z₀ := by rw [Nat.cast_sub hMzm]
  have q1 : (49 * (m * A.card) + 100 * (hN N m).card + 45 * (m * sA) : ℚ) ≤
      58 * (hO N J m).card + 40 * (Gd).card + 11 * (L * m) + 100 * ((d + 26) * m) := by exact_mod_cast n2
  have q2 : (2 * (hO N J m).card : ℚ) ≤ m * A.card := by exact_mod_cast n3
  have q3 : ((Gd).card : ℚ) ≤ M.card + m * sA + 2 * (L * m) := by exact_mod_cast gM
  have q4 : (m * (zS N (X ∪ J) bag).card : ℚ) ≤ (Gd).card + (hN N m).card + (hJ N J m).card + (d + 26) * m := by
    exact_mod_cast cZ
  have q5 : (40 * (hJ N J m).card : ℚ) ≤ 4 * (L * m) + 2 * (m * sA) := by exact_mod_cast hFJ'
  have q6 : (2 * y₁ + 2 * M.card : ℚ) ≤ m * A.card := by exact_mod_cast (by omega : 2 * y₁ + 2 * M.card ≤ m * A.card)
  have q7 : ((Gd).card : ℚ) ≤ m * (zS N (X ∪ J) bag).card := by exact_mod_cast cG
  have q8 : (M.card : ℚ) ≤ (zS N (X ∪ J) bag).card * Mz z₀ := by exact_mod_cast hzz
  have q9 : (WW.card ^ 2 : ℚ) ≤ (zS N (X ∪ J) bag).card * (WW.card * (4 * L + (m - Mz z₀)) + m * y₁) := by
    rw [← e0]; exact_mod_cast sq4
  have q10 : (X0.card * m : ℚ) ≤ WW.card + X0.card * (2 * L) + y₁ := by exact_mod_cast low'
  have q11 : (Mz z₀ : ℚ) ≤ 2 * X0.card := by exact_mod_cast cX0
  have q12 : ((48 * L : ℚ) ≤ m ∧ (110 * (d + 26) : ℚ) ≤ m) ∨
      ((46 * L : ℚ) ≤ m ∧ (122 * (d + 26) : ℚ) ≤ m) ∨ ((44 * L : ℚ) ≤ m ∧ (150 * (d + 26) : ℚ) ≤ m) ∨
      ((40 * L : ℚ) ≤ m ∧ (203 * (d + 26) : ℚ) ≤ m) := by
    unfold Trade at hLn
    rcases hLn with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨by exact_mod_cast h, by exact_mod_cast h'⟩
    · exact Or.inr (Or.inl ⟨by exact_mod_cast h, by exact_mod_cast h'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by exact_mod_cast h, by exact_mod_cast h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by exact_mod_cast h, by exact_mod_cast h'⟩))
  exact scale hmQ (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) q12
    (by exact_mod_cast (by omega : 2 * m ≤ 5 * A.card)) (by exact_mod_cast aA) q1 q2
    (by exact_mod_cast hGF) q3 q4 q5 q6 q7 q8 (by exact_mod_cast hMzm) (by exact_mod_cast inz) q9 q10 q11

/-- **There is no normal partition.** -/
theorem contra (hL : ∀ p q, q ∈ nbr tr p → (nbr tr p ∩ nbr tr q).card ≤ L)
    (sup : ∀ p, p ∉ X ∪ J → p ∉ Np → p ∉ Nq → wt' (X ∪ J) bag (bag p) = 1)
    (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
    (cP : Np.card ≤ m) (cQ : Nq.card ≤ m) (hPQ : Np ∩ Nq ⊆ X ∪ J)
    (hJp : J ⊆ Np) (hJq : J ⊆ Nq) (hjL : J.card ≤ L)
    (hLn : Trade L (d + 26) m) : False := by
  obtain ⟨t1, t2⟩ : 93 * (d + 26) ≤ m ∧ 40 * L ≤ m := by unfold Trade at hLn; omega
  have aA := A_le B N sup cP cQ
  have hFJ := hJ_le B N sup hP hQ hJp hJq
  obtain ⟨n1, n2, n3⟩ := numbers B N t1 hjL t2 aA hFJ
  have gM := mx_big B N sup hP hQ cP cQ
  have hGF : (Gd).card ≤ (hO N J m).card := card_le_card (filter_subset _ _)
  set A := hA N (X ∪ J) m with hAdef
  set M := mx X J bag N m Np Nq with hM
  have hMG : M ⊆ Gd := filter_subset _ _
  -- the mixed lines at a point
  let dg : P → ℕ := fun S => (M.filter fun t => S ∈ tr t).card
  have dgm : ∀ S, dg S ≤ m := fun S => (card_le_card fun t ht =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩).trans (B.Γ.deg S)
  have sdg : 2 * M.card ≤ ∑ S ∈ A, dg S := by
    simp only [dg, card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun t ht => ?_
    obtain ⟨S, hS, R, hR, aS, aR, -, -, hne⟩ := (mem_filter.1 ht).2
    rw [← card_filter, ← card_pair hne]
    refine card_le_card fun x hx => ?_
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_filter.2 ⟨aS, hS⟩, mem_filter.2 ⟨aR, hR⟩]
  have loss : ∑ S ∈ A, (m - dg S) + 2 * M.card ≤ m * A.card := by
    have h1 : ∑ S ∈ A, (m - dg S) + ∑ S ∈ A, dg S = m * A.card := by
      rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S _ => Nat.sub_add_cancel (dgm S)
    omega
  have hM2 : 2 * M.card ≤ m * A.card := by omega
  have h1 : ∑ S ∈ A ∩ Np, (m - dg S) + ∑ S ∈ A ∩ Nq, (m - dg S) ≤ ∑ S ∈ A, (m - dg S) := by
    rw [← sum_union (disjoint_left.2 fun x hx hx' => (mem_filter.1 (mem_inter.1 hx).1).2.1
      (hPQ (mem_inter.2 ⟨(mem_inter.1 hx).2, (mem_inter.1 hx').2⟩)))]
    exact sum_le_sum_of_subset (union_subset inter_subset_left inter_subset_left)
  rcases le_total (∑ S ∈ A ∩ Np, (m - dg S)) (∑ S ∈ A ∩ Nq, (m - dg S)) with h | h
  · refine contra_side B N hL sup hP hQ cP cQ hPQ hJp hJq hjL hLn ?_ hM2
    change 2 * ∑ S ∈ A ∩ Np, (m - dg S) ≤ m * A.card - 2 * M.card
    omega
  · refine contra_side (Np := Nq) (Nq := Np) B N hL (fun p h1 h2 h3 => sup p h1 h3 h2) hQ hP cQ cP (by rwa [inter_comm]) hJq hJp hjL hLn ?_ (by rw [mx_comm]; exact hM2)
    rw [mx_comm]
    change 2 * ∑ S ∈ A ∩ Nq, (m - dg S) ≤ m * A.card - 2 * M.card
    omega

end

end ReflFinal
