import Mathlib.Tactic

/-! Positivity of the Gegenbauer kernels in dimensions up to 14 and degrees up to 8, by peeling
off one coordinate at a time (the addition formula). -/

namespace DenseSharp

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- the Gegenbauer polynomial of `ℝ^d` with value 1 at 1, made homogeneous:
`gQ d k s N M = (N M)^(k/2) P_k(s / √(N M))` -/
noncomputable def gQ (d : ℕ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun _ _ _ => 1
  | 1 => fun s _ _ => s
  | k + 2 => fun s N M =>
      ((2 * k + d : ℝ) * s * gQ d (k + 1) s N M - (k + 1 : ℝ) * (N * M) * gQ d k s N M) / (k + d - 1)

/-- the inner product of `ℝ^d` -/
def gdot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ e, x e * y e

/-- `K (⟨x, y⟩, |x|², |y|²)` is a positive semidefinite kernel on `ℝ^d` -/
def gPD (d : ℕ) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (x : Fin n → Fin d → ℝ),
    0 ≤ ∑ i, ∑ j, a i * a j * K (gdot (x i) (x j)) (gdot (x i) (x i)) (gdot (x j) (x j))

lemma gPD_list {d n : ℕ} (a : Fin n → ℝ) (y : Fin n → Fin d → ℝ) (c N : Fin n → ℝ) :
    ∀ L : List (ℝ × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ)), (∀ t ∈ L, 0 ≤ t.1 ∧ gPD d t.2.2) →
      0 ≤ ∑ i, ∑ j, a i * a j * (L.map fun t => t.1 * t.2.1 (c i) (N i) * t.2.1 (c j) (N j) *
        t.2.2 (gdot (y i) (y j)) (gdot (y i) (y i)) (gdot (y j) (y j))).sum
  | [], _ => by simp
  | t :: L, h => by
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    refine add_nonneg ?_ (gPD_list a y c N L fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨h1, h2⟩ := h t (List.mem_cons_self ..)
    have h3 := mul_nonneg h1 (h2 n (fun i => a i * t.2.1 (c i) (N i)) y)
    rw [Finset.mul_sum] at h3
    refine h3.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Peeling a coordinate.** -/
theorem gPD_peel {d : ℕ} {K : ℝ → ℝ → ℝ → ℝ}
    (L : List (ℝ × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ)))
    (hL : ∀ t ∈ L, 0 ≤ t.1 ∧ gPD d t.2.2)
    (hK : ∀ S X Y c e : ℝ, K (S + c * e) (X + c ^ 2) (Y + e ^ 2) =
      (L.map fun t => t.1 * t.2.1 c (X + c ^ 2) * t.2.1 e (Y + e ^ 2) * t.2.2 S X Y).sum) :
    gPD (d + 1) K := by
  intro n a x
  set y : Fin n → Fin d → ℝ := fun i e => x i (Fin.castSucc e)
  set c : Fin n → ℝ := fun i => x i (Fin.last d)
  have hd : ∀ i j, gdot (x i) (x j) = gdot (y i) (y j) + c i * c j := fun i j => by
    simp [gdot, Fin.sum_univ_castSucc, y, c]
  have hd2 : ∀ i, gdot (x i) (x i) = gdot (y i) (y i) + c i ^ 2 := fun i => by rw [hd, sq]
  have key : ∀ i j, K (gdot (x i) (x j)) (gdot (x i) (x i)) (gdot (x j) (x j)) =
      (L.map fun t => t.1 * t.2.1 (c i) (gdot (x i) (x i)) * t.2.1 (c j) (gdot (x j) (x j)) *
        t.2.2 (gdot (y i) (y j)) (gdot (y i) (y i)) (gdot (y j) (y j))).sum := by
    intro i j; rw [hd i j, hd2 i, hd2 j]; exact hK _ _ _ _ _
  simp only [key]
  exact gPD_list a y c (fun i => gdot (x i) (x i)) L hL

/-- The plane. -/
theorem gPD_two {K : ℝ → ℝ → ℝ → ℝ} (U V : ℝ → ℝ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hK : ∀ x0 y0 c e : ℝ, K (x0 * y0 + c * e) (x0 ^ 2 + c ^ 2) (y0 ^ 2 + e ^ 2) =
      U c (x0 ^ 2 + c ^ 2) * U e (y0 ^ 2 + e ^ 2) +
        κ * (x0 * V c (x0 ^ 2 + c ^ 2)) * (y0 * V e (y0 ^ 2 + e ^ 2))) :
    gPD 2 K := by
  intro n a x
  have hd : ∀ i j, gdot (x i) (x j) = x i 0 * x j 0 + x i 1 * x j 1 := fun i j => by
    simp [gdot, Fin.sum_univ_two]
  have hd2 : ∀ i, gdot (x i) (x i) = x i 0 ^ 2 + x i 1 ^ 2 := fun i => by rw [hd]; ring
  set u : Fin n → ℝ := fun i => a i * U (x i 1) (x i 0 ^ 2 + x i 1 ^ 2)
  set w : Fin n → ℝ := fun i => a i * (x i 0 * V (x i 1) (x i 0 ^ 2 + x i 1 ^ 2))
  have key : ∀ i j, a i * a j * K (gdot (x i) (x j)) (gdot (x i) (x i)) (gdot (x j) (x j)) =
      u i * u j + κ * (w i * w j) := fun i j => by
    rw [hd i j, hd2 i, hd2 j, hK]; simp only [u, w]; ring
  have e : ∑ i, ∑ j, (u i * u j + κ * (w i * w j)) =
      (∑ i, u i) * (∑ i, u i) + κ * ((∑ i, w i) * (∑ i, w i)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j, e]
  nlinarith [mul_self_nonneg (∑ i, u i), mul_nonneg hκ (mul_self_nonneg (∑ i, w i))]

theorem gPD_2 : ∀ k ≤ 8, gPD 2 (gQ 2 k) := by
  intro k hk
  interval_cases k
  · exact gPD_two (fun _ _ => 1) (fun _ _ => 0) 0 le_rfl fun _ _ _ _ => by simp [gQ]
  · exact gPD_two (fun c N => gQ 2 1 c N 1) (fun c N => gQ 4 0 c N 1) 1 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring
  · exact gPD_two (fun c N => gQ 2 2 c N 1) (fun c N => gQ 4 1 c N 1) 4 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring
  · exact gPD_two (fun c N => gQ 2 3 c N 1) (fun c N => gQ 4 2 c N 1) 9 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring
  · exact gPD_two (fun c N => gQ 2 4 c N 1) (fun c N => gQ 4 3 c N 1) 16 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring
  · exact gPD_two (fun c N => gQ 2 5 c N 1) (fun c N => gQ 4 4 c N 1) 25 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring
  · exact gPD_two (fun c N => gQ 2 6 c N 1) (fun c N => gQ 4 5 c N 1) 36 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring
  · exact gPD_two (fun c N => gQ 2 7 c N 1) (fun c N => gQ 4 6 c N 1) 49 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring
  · exact gPD_two (fun c N => gQ 2 8 c N 1) (fun c N => gQ 4 7 c N 1) 64 (by norm_num)
      fun x0 y0 c e => by simp only [gQ]; push_cast; ring

theorem gPD_3 : ∀ k ≤ 8, gPD 3 (gQ 3 k) := by
  have h := gPD_2
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 0 c N 1, gQ 2 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 1 c N 1, gQ 2 0), ((1 : ℝ), fun c N => gQ 5 0 c N 1, gQ 2 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 2 c N 1, gQ 2 0), ((3 : ℝ), fun c N => gQ 5 1 c N 1, gQ 2 1), ((3/4 : ℝ), fun c N => gQ 7 0 c N 1, gQ 2 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 3 c N 1, gQ 2 0), ((6 : ℝ), fun c N => gQ 5 2 c N 1, gQ 2 1), ((15/4 : ℝ), fun c N => gQ 7 1 c N 1, gQ 2 2), ((5/8 : ℝ), fun c N => gQ 9 0 c N 1, gQ 2 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 4 c N 1, gQ 2 0), ((10 : ℝ), fun c N => gQ 5 3 c N 1, gQ 2 1), ((45/4 : ℝ), fun c N => gQ 7 2 c N 1, gQ 2 2), ((35/8 : ℝ), fun c N => gQ 9 1 c N 1, gQ 2 3), ((35/64 : ℝ), fun c N => gQ 11 0 c N 1, gQ 2 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 5 c N 1, gQ 2 0), ((15 : ℝ), fun c N => gQ 5 4 c N 1, gQ 2 1), ((105/4 : ℝ), fun c N => gQ 7 3 c N 1, gQ 2 2), ((35/2 : ℝ), fun c N => gQ 9 2 c N 1, gQ 2 3), ((315/64 : ℝ), fun c N => gQ 11 1 c N 1, gQ 2 4), ((63/128 : ℝ), fun c N => gQ 13 0 c N 1, gQ 2 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 6 c N 1, gQ 2 0), ((21 : ℝ), fun c N => gQ 5 5 c N 1, gQ 2 1), ((105/2 : ℝ), fun c N => gQ 7 4 c N 1, gQ 2 2), ((105/2 : ℝ), fun c N => gQ 9 3 c N 1, gQ 2 3), ((1575/64 : ℝ), fun c N => gQ 11 2 c N 1, gQ 2 4), ((693/128 : ℝ), fun c N => gQ 13 1 c N 1, gQ 2 5), ((231/512 : ℝ), fun c N => gQ 15 0 c N 1, gQ 2 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 7 c N 1, gQ 2 0), ((28 : ℝ), fun c N => gQ 5 6 c N 1, gQ 2 1), ((189/2 : ℝ), fun c N => gQ 7 5 c N 1, gQ 2 2), ((525/4 : ℝ), fun c N => gQ 9 4 c N 1, gQ 2 3), ((5775/64 : ℝ), fun c N => gQ 11 3 c N 1, gQ 2 4), ((2079/64 : ℝ), fun c N => gQ 13 2 c N 1, gQ 2 5), ((3003/512 : ℝ), fun c N => gQ 15 1 c N 1, gQ 2 6), ((429/1024 : ℝ), fun c N => gQ 17 0 c N 1, gQ 2 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 3 8 c N 1, gQ 2 0), ((36 : ℝ), fun c N => gQ 5 7 c N 1, gQ 2 1), ((315/2 : ℝ), fun c N => gQ 7 6 c N 1, gQ 2 2), ((1155/4 : ℝ), fun c N => gQ 9 5 c N 1, gQ 2 3), ((17325/64 : ℝ), fun c N => gQ 11 4 c N 1, gQ 2 4), ((9009/64 : ℝ), fun c N => gQ 13 3 c N 1, gQ 2 5), ((21021/512 : ℝ), fun c N => gQ 15 2 c N 1, gQ 2 6), ((6435/1024 : ℝ), fun c N => gQ 17 1 c N 1, gQ 2 7), ((6435/16384 : ℝ), fun c N => gQ 19 0 c N 1, gQ 2 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_4 : ∀ k ≤ 8, gPD 4 (gQ 4 k) := by
  have h := gPD_3
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 0 c N 1, gQ 3 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 1 c N 1, gQ 3 0), ((1 : ℝ), fun c N => gQ 6 0 c N 1, gQ 3 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 2 c N 1, gQ 3 0), ((8/3 : ℝ), fun c N => gQ 6 1 c N 1, gQ 3 1), ((8/9 : ℝ), fun c N => gQ 8 0 c N 1, gQ 3 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 3 c N 1, gQ 3 0), ((5 : ℝ), fun c N => gQ 6 2 c N 1, gQ 3 1), ((4 : ℝ), fun c N => gQ 8 1 c N 1, gQ 3 2), ((4/5 : ℝ), fun c N => gQ 10 0 c N 1, gQ 3 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 4 c N 1, gQ 3 0), ((8 : ℝ), fun c N => gQ 6 3 c N 1, gQ 3 1), ((56/5 : ℝ), fun c N => gQ 8 2 c N 1, gQ 3 2), ((128/25 : ℝ), fun c N => gQ 10 1 c N 1, gQ 3 3), ((128/175 : ℝ), fun c N => gQ 12 0 c N 1, gQ 3 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 5 c N 1, gQ 3 0), ((35/3 : ℝ), fun c N => gQ 6 4 c N 1, gQ 3 1), ((224/9 : ℝ), fun c N => gQ 8 3 c N 1, gQ 3 2), ((96/5 : ℝ), fun c N => gQ 10 2 c N 1, gQ 3 3), ((128/21 : ℝ), fun c N => gQ 12 1 c N 1, gQ 3 4), ((128/189 : ℝ), fun c N => gQ 14 0 c N 1, gQ 3 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 6 c N 1, gQ 3 0), ((16 : ℝ), fun c N => gQ 6 5 c N 1, gQ 3 1), ((48 : ℝ), fun c N => gQ 8 4 c N 1, gQ 3 2), ((384/7 : ℝ), fun c N => gQ 10 3 c N 1, gQ 3 3), ((1408/49 : ℝ), fun c N => gQ 12 2 c N 1, gQ 3 4), ((1024/147 : ℝ), fun c N => gQ 14 1 c N 1, gQ 3 5), ((1024/1617 : ℝ), fun c N => gQ 16 0 c N 1, gQ 3 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 7 c N 1, gQ 3 0), ((21 : ℝ), fun c N => gQ 6 6 c N 1, gQ 3 1), ((84 : ℝ), fun c N => gQ 8 5 c N 1, gQ 3 2), ((132 : ℝ), fun c N => gQ 10 4 c N 1, gQ 3 3), ((704/7 : ℝ), fun c N => gQ 12 3 c N 1, gQ 3 4), ((832/21 : ℝ), fun c N => gQ 14 2 c N 1, gQ 3 5), ((256/33 : ℝ), fun c N => gQ 16 1 c N 1, gQ 3 6), ((256/429 : ℝ), fun c N => gQ 18 0 c N 1, gQ 3 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 4 8 c N 1, gQ 3 0), ((80/3 : ℝ), fun c N => gQ 6 7 c N 1, gQ 3 1), ((1232/9 : ℝ), fun c N => gQ 8 6 c N 1, gQ 3 2), ((1408/5 : ℝ), fun c N => gQ 10 5 c N 1, gQ 3 3), ((18304/63 : ℝ), fun c N => gQ 12 4 c N 1, gQ 3 4), ((13312/81 : ℝ), fun c N => gQ 14 3 c N 1, gQ 3 5), ((5120/99 : ℝ), fun c N => gQ 16 2 c N 1, gQ 3 6), ((32768/3861 : ℝ), fun c N => gQ 18 1 c N 1, gQ 3 7), ((32768/57915 : ℝ), fun c N => gQ 20 0 c N 1, gQ 3 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_5 : ∀ k ≤ 8, gPD 5 (gQ 5 k) := by
  have h := gPD_4
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 0 c N 1, gQ 4 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 1 c N 1, gQ 4 0), ((1 : ℝ), fun c N => gQ 7 0 c N 1, gQ 4 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 2 c N 1, gQ 4 0), ((5/2 : ℝ), fun c N => gQ 7 1 c N 1, gQ 4 1), ((15/16 : ℝ), fun c N => gQ 9 0 c N 1, gQ 4 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 3 c N 1, gQ 4 0), ((9/2 : ℝ), fun c N => gQ 7 2 c N 1, gQ 4 1), ((63/16 : ℝ), fun c N => gQ 9 1 c N 1, gQ 4 2), ((7/8 : ℝ), fun c N => gQ 11 0 c N 1, gQ 4 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 4 c N 1, gQ 4 0), ((7 : ℝ), fun c N => gQ 7 3 c N 1, gQ 4 1), ((21/2 : ℝ), fun c N => gQ 9 2 c N 1, gQ 4 2), ((21/4 : ℝ), fun c N => gQ 11 1 c N 1, gQ 4 3), ((105/128 : ℝ), fun c N => gQ 13 0 c N 1, gQ 4 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 5 c N 1, gQ 4 0), ((10 : ℝ), fun c N => gQ 7 4 c N 1, gQ 4 1), ((45/2 : ℝ), fun c N => gQ 9 3 c N 1, gQ 4 2), ((75/4 : ℝ), fun c N => gQ 11 2 c N 1, gQ 4 3), ((825/128 : ℝ), fun c N => gQ 13 1 c N 1, gQ 4 4), ((99/128 : ℝ), fun c N => gQ 15 0 c N 1, gQ 4 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 6 c N 1, gQ 4 0), ((27/2 : ℝ), fun c N => gQ 7 5 c N 1, gQ 4 1), ((675/16 : ℝ), fun c N => gQ 9 4 c N 1, gQ 4 2), ((825/16 : ℝ), fun c N => gQ 11 3 c N 1, gQ 4 3), ((7425/256 : ℝ), fun c N => gQ 13 2 c N 1, gQ 4 4), ((3861/512 : ℝ), fun c N => gQ 15 1 c N 1, gQ 4 5), ((3003/4096 : ℝ), fun c N => gQ 17 0 c N 1, gQ 4 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 7 c N 1, gQ 4 0), ((35/2 : ℝ), fun c N => gQ 7 6 c N 1, gQ 4 1), ((1155/16 : ℝ), fun c N => gQ 9 5 c N 1, gQ 4 2), ((1925/16 : ℝ), fun c N => gQ 11 4 c N 1, gQ 4 3), ((25025/256 : ℝ), fun c N => gQ 13 3 c N 1, gQ 4 4), ((21021/512 : ℝ), fun c N => gQ 15 2 c N 1, gQ 4 5), ((35035/4096 : ℝ), fun c N => gQ 17 1 c N 1, gQ 4 6), ((715/1024 : ℝ), fun c N => gQ 19 0 c N 1, gQ 4 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 5 8 c N 1, gQ 4 0), ((22 : ℝ), fun c N => gQ 7 7 c N 1, gQ 4 1), ((231/2 : ℝ), fun c N => gQ 9 6 c N 1, gQ 4 2), ((1001/4 : ℝ), fun c N => gQ 11 5 c N 1, gQ 4 3), ((35035/128 : ℝ), fun c N => gQ 13 4 c N 1, gQ 4 4), ((21021/128 : ℝ), fun c N => gQ 15 3 c N 1, gQ 4 5), ((7007/128 : ℝ), fun c N => gQ 17 2 c N 1, gQ 4 6), ((2431/256 : ℝ), fun c N => gQ 19 1 c N 1, gQ 4 7), ((21879/32768 : ℝ), fun c N => gQ 21 0 c N 1, gQ 4 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_6 : ∀ k ≤ 8, gPD 6 (gQ 6 k) := by
  have h := gPD_5
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 0 c N 1, gQ 5 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 1 c N 1, gQ 5 0), ((1 : ℝ), fun c N => gQ 8 0 c N 1, gQ 5 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 2 c N 1, gQ 5 0), ((12/5 : ℝ), fun c N => gQ 8 1 c N 1, gQ 5 1), ((24/25 : ℝ), fun c N => gQ 10 0 c N 1, gQ 5 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 3 c N 1, gQ 5 0), ((21/5 : ℝ), fun c N => gQ 8 2 c N 1, gQ 5 1), ((96/25 : ℝ), fun c N => gQ 10 1 c N 1, gQ 5 2), ((32/35 : ℝ), fun c N => gQ 12 0 c N 1, gQ 5 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 4 c N 1, gQ 5 0), ((32/5 : ℝ), fun c N => gQ 8 3 c N 1, gQ 5 1), ((1728/175 : ℝ), fun c N => gQ 10 2 c N 1, gQ 5 2), ((256/49 : ℝ), fun c N => gQ 12 1 c N 1, gQ 5 3), ((128/147 : ℝ), fun c N => gQ 14 0 c N 1, gQ 5 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 5 c N 1, gQ 5 0), ((9 : ℝ), fun c N => gQ 8 4 c N 1, gQ 5 1), ((144/7 : ℝ), fun c N => gQ 10 3 c N 1, gQ 5 2), ((880/49 : ℝ), fun c N => gQ 12 2 c N 1, gQ 5 3), ((320/49 : ℝ), fun c N => gQ 14 1 c N 1, gQ 5 4), ((64/77 : ℝ), fun c N => gQ 16 0 c N 1, gQ 5 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 6 c N 1, gQ 5 0), ((12 : ℝ), fun c N => gQ 8 5 c N 1, gQ 5 1), ((264/7 : ℝ), fun c N => gQ 10 4 c N 1, gQ 5 2), ((7040/147 : ℝ), fun c N => gQ 12 3 c N 1, gQ 5 3), ((4160/147 : ℝ), fun c N => gQ 14 2 c N 1, gQ 5 4), ((256/33 : ℝ), fun c N => gQ 16 1 c N 1, gQ 5 5), ((1024/1287 : ℝ), fun c N => gQ 18 0 c N 1, gQ 5 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 7 c N 1, gQ 5 0), ((77/5 : ℝ), fun c N => gQ 8 6 c N 1, gQ 5 1), ((1584/25 : ℝ), fun c N => gQ 10 5 c N 1, gQ 5 2), ((2288/21 : ℝ), fun c N => gQ 12 4 c N 1, gQ 5 3), ((832/9 : ℝ), fun c N => gQ 14 3 c N 1, gQ 5 4), ((448/11 : ℝ), fun c N => gQ 16 2 c N 1, gQ 5 5), ((57344/6435 : ℝ), fun c N => gQ 18 1 c N 1, gQ 5 6), ((8192/10725 : ℝ), fun c N => gQ 20 0 c N 1, gQ 5 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 6 8 c N 1, gQ 5 0), ((96/5 : ℝ), fun c N => gQ 8 7 c N 1, gQ 5 1), ((2496/25 : ℝ), fun c N => gQ 10 6 c N 1, gQ 5 2), ((3328/15 : ℝ), fun c N => gQ 12 5 c N 1, gQ 5 3), ((8320/33 : ℝ), fun c N => gQ 14 4 c N 1, gQ 5 4), ((57344/363 : ℝ), fun c N => gQ 16 3 c N 1, gQ 5 5), ((3899392/70785 : ℝ), fun c N => gQ 18 2 c N 1, gQ 5 6), ((393216/39325 : ℝ), fun c N => gQ 20 1 c N 1, gQ 5 7), ((98304/133705 : ℝ), fun c N => gQ 22 0 c N 1, gQ 5 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_7 : ∀ k ≤ 8, gPD 7 (gQ 7 k) := by
  have h := gPD_6
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 0 c N 1, gQ 6 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 1 c N 1, gQ 6 0), ((1 : ℝ), fun c N => gQ 9 0 c N 1, gQ 6 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 2 c N 1, gQ 6 0), ((7/3 : ℝ), fun c N => gQ 9 1 c N 1, gQ 6 1), ((35/36 : ℝ), fun c N => gQ 11 0 c N 1, gQ 6 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 3 c N 1, gQ 6 0), ((4 : ℝ), fun c N => gQ 9 2 c N 1, gQ 6 1), ((15/4 : ℝ), fun c N => gQ 11 1 c N 1, gQ 6 2), ((15/16 : ℝ), fun c N => gQ 13 0 c N 1, gQ 6 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 4 c N 1, gQ 6 0), ((6 : ℝ), fun c N => gQ 9 3 c N 1, gQ 6 1), ((75/8 : ℝ), fun c N => gQ 11 2 c N 1, gQ 6 2), ((165/32 : ℝ), fun c N => gQ 13 1 c N 1, gQ 6 3), ((231/256 : ℝ), fun c N => gQ 15 0 c N 1, gQ 6 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 5 c N 1, gQ 6 0), ((25/3 : ℝ), fun c N => gQ 9 4 c N 1, gQ 6 1), ((1375/72 : ℝ), fun c N => gQ 11 3 c N 1, gQ 6 2), ((275/16 : ℝ), fun c N => gQ 13 2 c N 1, gQ 6 3), ((5005/768 : ℝ), fun c N => gQ 15 1 c N 1, gQ 6 4), ((1001/1152 : ℝ), fun c N => gQ 17 0 c N 1, gQ 6 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 6 c N 1, gQ 6 0), ((11 : ℝ), fun c N => gQ 9 5 c N 1, gQ 6 1), ((275/8 : ℝ), fun c N => gQ 11 4 c N 1, gQ 6 2), ((715/16 : ℝ), fun c N => gQ 13 3 c N 1, gQ 6 3), ((7007/256 : ℝ), fun c N => gQ 15 2 c N 1, gQ 6 4), ((1001/128 : ℝ), fun c N => gQ 17 1 c N 1, gQ 6 5), ((429/512 : ℝ), fun c N => gQ 19 0 c N 1, gQ 6 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 7 c N 1, gQ 6 0), ((14 : ℝ), fun c N => gQ 9 6 c N 1, gQ 6 1), ((455/8 : ℝ), fun c N => gQ 11 5 c N 1, gQ 6 2), ((3185/32 : ℝ), fun c N => gQ 13 4 c N 1, gQ 6 3), ((22295/256 : ℝ), fun c N => gQ 15 3 c N 1, gQ 6 4), ((637/16 : ℝ), fun c N => gQ 17 2 c N 1, gQ 6 5), ((4641/512 : ℝ), fun c N => gQ 19 1 c N 1, gQ 6 6), ((3315/4096 : ℝ), fun c N => gQ 21 0 c N 1, gQ 6 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 7 8 c N 1, gQ 6 0), ((52/3 : ℝ), fun c N => gQ 9 7 c N 1, gQ 6 1), ((3185/36 : ℝ), fun c N => gQ 11 6 c N 1, gQ 6 2), ((3185/16 : ℝ), fun c N => gQ 13 5 c N 1, gQ 6 3), ((22295/96 : ℝ), fun c N => gQ 15 4 c N 1, gQ 6 4), ((10829/72 : ℝ), fun c N => gQ 17 3 c N 1, gQ 6 5), ((13923/256 : ℝ), fun c N => gQ 19 2 c N 1, gQ 6 6), ((20995/2048 : ℝ), fun c N => gQ 21 1 c N 1, gQ 6 7), ((230945/294912 : ℝ), fun c N => gQ 23 0 c N 1, gQ 6 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring

theorem gPD_8 : ∀ k ≤ 8, gPD 8 (gQ 8 k) := by
  have h := gPD_7
  intro k hk
  interval_cases k
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 0 c N 1, gQ 7 0)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 1 c N 1, gQ 7 0), ((1 : ℝ), fun c N => gQ 10 0 c N 1, gQ 7 1)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 2 c N 1, gQ 7 0), ((16/7 : ℝ), fun c N => gQ 10 1 c N 1, gQ 7 1), ((48/49 : ℝ), fun c N => gQ 12 0 c N 1, gQ 7 2)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 3 c N 1, gQ 7 0), ((27/7 : ℝ), fun c N => gQ 10 2 c N 1, gQ 7 1), ((180/49 : ℝ), fun c N => gQ 12 1 c N 1, gQ 7 2), ((20/21 : ℝ), fun c N => gQ 14 0 c N 1, gQ 7 3)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 4 c N 1, gQ 7 0), ((40/7 : ℝ), fun c N => gQ 10 3 c N 1, gQ 7 1), ((440/49 : ℝ), fun c N => gQ 12 2 c N 1, gQ 7 2), ((320/63 : ℝ), fun c N => gQ 14 1 c N 1, gQ 7 3), ((640/693 : ℝ), fun c N => gQ 16 0 c N 1, gQ 7 4)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 5 c N 1, gQ 7 0), ((55/7 : ℝ), fun c N => gQ 10 4 c N 1, gQ 7 1), ((880/49 : ℝ), fun c N => gQ 12 3 c N 1, gQ 7 2), ((1040/63 : ℝ), fun c N => gQ 14 2 c N 1, gQ 7 3), ((640/99 : ℝ), fun c N => gQ 16 1 c N 1, gQ 7 4), ((128/143 : ℝ), fun c N => gQ 18 0 c N 1, gQ 7 5)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 6 c N 1, gQ 7 0), ((72/7 : ℝ), fun c N => gQ 10 5 c N 1, gQ 7 1), ((1560/49 : ℝ), fun c N => gQ 12 4 c N 1, gQ 7 2), ((4160/99 : ℝ), fun c N => gQ 14 3 c N 1, gQ 7 3), ((3200/121 : ℝ), fun c N => gQ 16 2 c N 1, gQ 7 4), ((12288/1573 : ℝ), fun c N => gQ 18 1 c N 1, gQ 7 5), ((4096/4719 : ℝ), fun c N => gQ 20 0 c N 1, gQ 7 6)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 7 c N 1, gQ 7 0), ((13 : ℝ), fun c N => gQ 10 6 c N 1, gQ 7 1), ((52 : ℝ), fun c N => gQ 12 5 c N 1, gQ 7 2), ((9100/99 : ℝ), fun c N => gQ 14 4 c N 1, gQ 7 3), ((89600/1089 : ℝ), fun c N => gQ 16 3 c N 1, gQ 7 4), ((60928/1573 : ℝ), fun c N => gQ 18 2 c N 1, gQ 7 5), ((14336/1573 : ℝ), fun c N => gQ 20 1 c N 1, gQ 7 6), ((2048/2431 : ℝ), fun c N => gQ 22 0 c N 1, gQ 7 7)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring
  · refine gPD_peel [((1 : ℝ), fun c N => gQ 8 8 c N 1, gQ 7 0), ((16 : ℝ), fun c N => gQ 10 7 c N 1, gQ 7 1), ((80 : ℝ), fun c N => gQ 12 6 c N 1, gQ 7 2), ((17920/99 : ℝ), fun c N => gQ 14 5 c N 1, gQ 7 3), ((3046400/14157 : ℝ), fun c N => gQ 16 4 c N 1, gQ 7 4), ((2924544/20449 : ℝ), fun c N => gQ 18 3 c N 1, gQ 7 5), ((1089536/20449 : ℝ), fun c N => gQ 20 2 c N 1, gQ 7 6), ((327680/31603 : ℝ), fun c N => gQ 22 1 c N 1, gQ 7 7), ((491520/600457 : ℝ), fun c N => gQ 24 0 c N 1, gQ 7 8)] (fun t ht => ?_) (fun S X Y c e => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, h _ (by norm_num)⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gQ]; push_cast; ring


end DenseSharp
