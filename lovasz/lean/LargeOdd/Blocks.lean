import LargeOdd.Count

/-! The blocks, and the end of the count. -/

namespace LargeOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase FaceAny
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n ν : ℚ}
  {Z : Finset V}

/-- a concave bound -/
lemma conc {M B k a : ℚ} (h : k * (M - k) ≤ B) (hk : a ≤ k) (ha : B < a * (M - a)) : M - a < k := by
  by_contra h'
  push Not at h'
  nlinarith [mul_nonneg (sub_nonneg.2 hk) (by linarith : 0 ≤ M - k - a)]

/-- The inequalities for the numbers of one block: `k` single points, `p₂`, `p₃` parts of two and
three points, `p₄` larger parts, `y = 1` if the special part is in the block. -/
lemma arith {n ν O A T4 : ℚ} {k p₂ p₃ p₄ y : ℕ} (hn : 8 ≤ n) (hν : 3 * ν ≤ n) (hO : 0 ≤ O) (hA : 0 ≤ A)
    (hT : 0 ≤ T4) (hy : y ≤ 1) (hN : 3 ≤ k + p₂ + p₃ + p₄ + y)
    (h1 : k * (2 * n + 1 - ν - k) ≤ 2 * (O + A + T4) + k * (2 * p₂ + 3 * p₃))
    (h4 : p₄ = 0 → T4 = 0)
    (h2 : 0 < k → 4 * (2 * k + (2 * p₂ + 3 * p₃)) ≤ 4 * (O + A + T4) + 2 * n * (2 * p₂ + 3 * p₃))
    (h3 : p₂ = 0 → p₃ = 0 → p₄ = 1 → y = 0 → 2 * T4 ≤ k * (k - 1)) :
    0 ≤ n * wt (k + p₂ + p₃ + p₄ + y) + (O - n * k - 6 / 5 * p₂ + 2 / 5 * T4) + A := by
  obtain ⟨r, hr⟩ : ∃ r, r = p₂ + p₃ + p₄ + y := ⟨_, rfl⟩
  have hw : (k + p₂ + p₃ + p₄ + y : ℕ) - 2 ≤ wt (k + p₂ + p₃ + p₄ + y) := by unfold wt; omega
  have hw' : ((k + p₂ + p₃ + p₄ + y : ℕ) : ℚ) - 2 ≤ wt (k + p₂ + p₃ + p₄ + y) := by
    have : (k + p₂ + p₃ + p₄ + y : ℕ) ≤ wt (k + p₂ + p₃ + p₄ + y) + 2 := by omega
    have : ((k + p₂ + p₃ + p₄ + y : ℕ) : ℚ) ≤ wt (k + p₂ + p₃ + p₄ + y) + 2 := by exact_mod_cast this
    linarith
  have hw2 : Odd (k + p₂ + p₃ + p₄ + y) → wt (k + p₂ + p₃ + p₄ + y) + 1 = k + p₂ + p₃ + p₄ + y := by
    rintro ⟨x, hx⟩; unfold wt; omega
  by_cases h : 3 ≤ p₂ + p₃ + p₄ + y
  · have h5 := mul_le_mul_of_nonneg_left hw' (by linarith : (0 : ℚ) ≤ n)
    have h6 : (3 : ℚ) ≤ p₂ + p₃ + p₄ + y := by exact_mod_cast h
    have h7 : (0 : ℚ) ≤ p₃ + p₄ := by positivity
    have h8 : (y : ℚ) ≤ 1 := by exact_mod_cast hy
    push_cast at h5
    nlinarith
  have hk : 1 ≤ k := by omega
  have h2 := h2 hk
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have b : ∀ c : ℚ, 2 * (p₂ : ℚ) + 3 * p₃ = c → (k : ℚ) * (5 / 3 * n + 1 - c - k) ≤ 2 * (O + A + T4) := by
    intro c hc
    rw [hc] at h1
    nlinarith
  by_contra hcon
  push Not at hcon
  have e1 : ∀ x : ℕ, x ≤ wt (k + p₂ + p₃ + p₄ + y) → n * x ≤ n * wt (k + p₂ + p₃ + p₄ + y) := fun x hx =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast hx) (by linarith)
  have hp2 : p₂ ≤ 2 := by omega
  have hp3 : p₃ ≤ 2 := by omega
  have hp4 : p₄ ≤ 2 := by omega
  rcases Nat.even_or_odd k with hkp | hkp
  · -- `k` even
    have k2 : 2 ≤ k := by obtain ⟨x, hx⟩ := hkp; omega
    have k2' : (2 : ℚ) ≤ k := by exact_mod_cast k2
    rcases Nat.eq_zero_or_pos (p₂ + p₃ + p₄ + y) with h0 | h0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : p₂ = 0 ∧ p₃ = 0 ∧ p₄ = 0 ∧ y = 0 := by omega
      have k4 : 4 ≤ k := by obtain ⟨x, hx⟩ := hkp; omega
      have k4' : (4 : ℚ) ≤ k := by exact_mod_cast k4
      have := h4 rfl; subst this
      have w := e1 (k - 2) (by omega)
      rw [Nat.cast_sub k2] at w
      push_cast at *
      have := conc (b 0 (by norm_num)) (a := 3) (by linarith) (by linarith)
      linarith
    have w := e1 k (by obtain ⟨x, hx⟩ := hkp; unfold wt; omega)
    interval_cases p₂
    · push_cast at *; nlinarith
    · interval_cases p₃
      · interval_cases p₄
        · have := h4 rfl; subst this
          push_cast at *
          have := conc (b 2 (by norm_num)) (a := 1) (by linarith) (by linarith)
          linarith
        · push_cast at *
          have := conc (b 2 (by norm_num)) (a := 1) (by linarith) (by linarith)
          linarith
        · omega
      · have hp : p₄ = 0 := by omega
        subst hp
        have := h4 rfl; subst this
        push_cast at *
        have := conc (b 5 (by norm_num)) (a := 1) (by linarith) (by linarith)
        linarith
      · omega
    · obtain ⟨rfl, rfl, rfl⟩ : p₃ = 0 ∧ p₄ = 0 ∧ y = 0 := by omega
      have := h4 rfl; subst this
      push_cast at *
      have := conc (b 4 (by norm_num)) (a := 2) (by linarith) (by linarith)
      linarith
  · -- `k` odd
    by_cases h0 : p₂ + p₃ + p₄ + y = 2
    · have w := e1 (k + 1) (by obtain ⟨x, hx⟩ := hkp; unfold wt; omega)
      have : (p₂ : ℚ) ≤ 2 := by exact_mod_cast hp2
      push_cast at w
      linarith
    have k3 : 3 ≤ k := by obtain ⟨x, hx⟩ := hkp; omega
    have k3' : (3 : ℚ) ≤ k := by exact_mod_cast k3
    have w := e1 (k - 1) (by obtain ⟨x, hx⟩ := hkp; unfold wt; omega)
    rw [Nat.cast_sub hk] at w
    interval_cases p₂
    · interval_cases p₃
      · interval_cases p₄
        · have := h4 rfl; subst this
          push_cast at *
          have := conc (b 0 (by norm_num)) (a := 2) (by linarith) (by linarith)
          linarith
        · have hy0 : y = 0 := by omega
          subst hy0
          have h3 := h3 rfl rfl rfl rfl
          push_cast at *
          have b := b 0 (by norm_num)
          rcases (by obtain ⟨x, hx⟩ := hkp; omega : k = 3 ∨ 5 ≤ k) with hk3 | hk5
          · subst hk3; push_cast at *; linarith
          · have hk5 : (5 : ℚ) ≤ k := by exact_mod_cast hk5
            have := conc b (a := 4) (by linarith) (by linarith)
            linarith
        · omega
      · obtain ⟨rfl, rfl⟩ : p₄ = 0 ∧ y = 0 := by omega
        have := h4 rfl; subst this
        push_cast at *
        have := conc (b 3 (by norm_num)) (a := 2) (by linarith) (by linarith)
        linarith
      · omega
    · obtain ⟨rfl, rfl, rfl⟩ : p₃ = 0 ∧ p₄ = 0 ∧ y = 0 := by omega
      have := h4 rfl; subst this
      push_cast at *
      have := conc (b 2 (by norm_num)) (a := 2) (by linarith) (by linarith)
      linarith
    · omega

lemma eU_ex (H : SysE τ s w n ν Z) {A : Finset V} (hA : Disjoint A Z) (h0 : A.Nonempty)
    (h : 2 * A.card ≤ Fintype.card V) : 4 * A.card ≤ eU τ w Z A := by
  have h1 := H.ex A h0 h
  rw [cut_eq H.toSysB hA] at h1
  have h2 := zeta_le H.toSysB hA
  linarith

section
variable {e o : ℕ} (H : SysB τ s w n ν Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s)

/-- the parts of a block with `i` points, without the special one -/
noncomputable def Pi (s : V) (B : Finset N.P) (i : ℕ) : Finset N.P := (B.erase (N.π s)).filter fun Y => sz N Y = i
/-- the larger parts -/
noncomputable def P4 (s : V) (B : Finset N.P) : Finset N.P := (B.erase (N.π s)).filter fun Y => 4 ≤ sz N Y
/-- the points of the parts with two or three points -/
noncomputable def U23 (s : V) (B : Finset N.P) : Finset V := UP N (Pi N s B 2 ∪ Pi N s B 3)
/-- the single points and `U23` -/
noncomputable def A2 (s : V) (B : Finset N.P) : Finset V := UP N (Pi N s B 1) ∪ U23 N s B

lemma sum_split (B : Finset N.P) (f : N.P → ℚ) : ∑ Y ∈ B.erase (N.π s), f Y =
    ∑ Y ∈ Pi N s B 1, f Y + ∑ Y ∈ Pi N s B 2, f Y + ∑ Y ∈ Pi N s B 3, f Y + ∑ Y ∈ P4 N s B, f Y := by
  simp only [Pi, P4, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun Y _ => ?_
  have := sz_pos N Y
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h, show sz N Y ≠ 1 by omega, show sz N Y ≠ 2 by omega, show sz N Y ≠ 3 by omega]

lemma card_split (B : Finset N.P) : B.card = (Pi N s B 1).card + (Pi N s B 2).card + (Pi N s B 3).card +
    (P4 N s B).card + if N.π s ∈ B then 1 else 0 := by
  have h := sum_split (s := s) N B fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have h' : (B.erase (N.π s)).card = (Pi N s B 1).card + (Pi N s B 2).card + (Pi N s B 3).card +
      (P4 N s B).card := by exact_mod_cast h
  split_ifs with hs
  · rw [← h', card_erase_add_one hs]
  · rw [← h', erase_eq_of_notMem hs, add_zero]

lemma mem_Pi {B : Finset N.P} {i : ℕ} {Y : N.P} : Y ∈ Pi N s B i ↔ (Y ≠ N.π s ∧ Y ∈ B) ∧ sz N Y = i := by
  simp [Pi]
lemma mem_P4 {B : Finset N.P} {Y : N.P} : Y ∈ P4 N s B ↔ (Y ≠ N.π s ∧ Y ∈ B) ∧ 4 ≤ sz N Y := by simp [P4]

lemma card_Pi (B : Finset N.P) (i : ℕ) : (UP N (Pi N s B i)).card = (Pi N s B i).card * i := by
  rw [card_UP, sum_const_nat fun Y hY => ((mem_Pi N).1 hY).2]

lemma UP_union (S S' : Finset N.P) : UP N (S ∪ S') = UP N S ∪ UP N S' := by
  ext x; simp [mem_UP]

lemma UP_disj {S S' : Finset N.P} (h : Disjoint S S') : Disjoint (UP N S) (UP N S') :=
  disjoint_left.2 fun _ hx hx' => disjoint_left.1 h ((mem_UP N).1 hx) ((mem_UP N).1 hx')

lemma Pi_disj (B : Finset N.P) {i j : ℕ} (h : i ≠ j) : Disjoint (Pi N s B i) (Pi N s B j) :=
  disjoint_left.2 fun _ hx hx' => h (((mem_Pi N).1 hx).2.symm.trans ((mem_Pi N).1 hx').2)

lemma card_U23 (B : Finset N.P) : (U23 N s B).card = 2 * (Pi N s B 2).card + 3 * (Pi N s B 3).card := by
  rw [U23, UP_union, card_union_of_disjoint (UP_disj N (Pi_disj N B (by norm_num))), card_Pi, card_Pi]; ring

lemma dA (B : Finset N.P) : Disjoint (UP N (Pi N s B 1)) (U23 N s B) :=
  UP_disj N (disjoint_union_right.2 ⟨Pi_disj N B (by norm_num), Pi_disj N B (by norm_num)⟩)

lemma card_A2 (B : Finset N.P) : (A2 N s B).card = (Pi N s B 1).card + (2 * (Pi N s B 2).card + 3 * (Pi N s B 3).card) := by
  rw [A2, card_union_of_disjoint (dA N B), card_U23, card_Pi, mul_one]

/-- unblocked triples outside the block at its singles -/
noncomputable def oo (w : ℚ) (Z : Finset V) (s : V) (B : Finset N.P) : ℚ := ∑ Y ∈ Pi N s B 1, cc N w Z B Y

include H hZ

lemma dZ {S : Finset N.P} (h : N.π s ∉ S) : Disjoint (UP N S) Z :=
  disjoint_left.2 fun x hx hz => h (hZ x hz ▸ (mem_UP N).1 hx)

lemma nPi (B : Finset N.P) (i : ℕ) : N.π s ∉ Pi N s B i := fun h => ((mem_Pi N).1 h).1.1 rfl

lemma dA2 (B : Finset N.P) : Disjoint (A2 N s B) Z := by
  rw [A2, U23, ← UP_union]
  refine dZ H N hZ ?_
  simp only [mem_union, not_or]
  exact ⟨nPi H N hZ B 1, nPi H N hZ B 2, nPi H N hZ B 3⟩

/-- one triple at the singles of a block -/
lemma tri_le {B : Finset N.P} (t : T) :
    np τ (UP N (Pi N s B 1)) t * (3 - np τ (UP N (Pi N s B 1)) t - np τ (U23 N s B) t - nZ τ Z t) ≤
    2 * ((∑ Y ∈ Pi N s B 1, if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then ct N Y t else 0) +
      (if In3 N B t then ct N (N.π s) t - nZ τ Z t else 0) +
      ∑ Y ∈ P4 N s B, if In3 N B t then ct N Y t else 0) := by
  have hz := nZ_le N hZ t
  have h0 : np τ (UP N (Pi N s B 1)) t + nZ τ Z t ≤ 3 := nZ_add H (dZ H N hZ (nPi H N hZ B 1)) t
  have e1 := np_UP N (Pi N s B 1) t
  have e2 : np τ (U23 N s B) t = ∑ Y ∈ Pi N s B 2, ct N Y t + ∑ Y ∈ Pi N s B 3, ct N Y t := by
    rw [U23, np_UP, sum_union (Pi_disj N B (by norm_num))]
  by_cases h : In3 N B t
  · have h1 : ∑ Y ∈ B, ct N Y t = 3 := by
      rw [← sum_ct H.card3 N t]
      exact (sum_subset h.2 fun Y _ hY => ct_zero N hY).symm
    have h2 := sum_split (s := s) N B fun Y => (ct N Y t : ℚ)
    have h2 : ∑ Y ∈ B.erase (N.π s), ct N Y t = ∑ Y ∈ Pi N s B 1, ct N Y t + ∑ Y ∈ Pi N s B 2, ct N Y t +
      ∑ Y ∈ Pi N s B 3, ct N Y t + ∑ Y ∈ P4 N s B, ct N Y t := by exact_mod_cast h2
    have h3 : ∑ Y ∈ B, ct N Y t ≤ ∑ Y ∈ B.erase (N.π s), ct N Y t + ct N (N.π s) t := by
      by_cases hs : N.π s ∈ B
      · rw [sum_erase_add _ _ hs]
      · rw [erase_eq_of_notMem hs]; exact Nat.le_add_right _ _
    simp only [h, not_true_eq_false, and_false, ite_false, ite_true, sum_const_zero, zero_add]
    rw [← e1] at h2
    generalize np τ (UP N (Pi N s B 1)) t = x at *
    generalize np τ (U23 N s B) t = u at *
    generalize ∑ Y ∈ P4 N s B, ct N Y t = q at *
    have hx : x ≤ 3 := by omega
    have : 3 - x - u - nZ τ Z t ≤ (ct N (N.π s) t - nZ τ Z t) + q := by omega
    interval_cases x <;> omega
  · simp only [h, not_false_eq_true, and_true, ite_false, sum_const_zero, add_zero]
    by_cases h' : nZ τ Z t ≤ 1
    · simp only [h', ite_true, ← e1]
      generalize np τ (UP N (Pi N s B 1)) t = x at *
      have hx : x ≤ 3 := by omega
      interval_cases x <;> omega
    · simp only [h', ite_false, sum_const_zero]
      generalize np τ (UP N (Pi N s B 1)) t = x at *
      have hx : x ≤ 1 := by omega
      interval_cases x <;> omega

lemma sum_eq (B : Finset N.P) : oo N w Z s B + ta N w Z s B + ∑ Y ∈ P4 N s B, tt N w B Y =
    μ w fun t => (∑ Y ∈ Pi N s B 1, if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then ct N Y t else 0) +
      (if In3 N B t then ct N (N.π s) t - nZ τ Z t else 0) +
      ∑ Y ∈ P4 N s B, if In3 N B t then ct N Y t else 0 := by
  rw [μ_add, μ_add, μ_sum, μ_sum]; rfl

lemma cut1 (B : Finset N.P) : eU τ w Z (UP N (Pi N s B 1)) ≤
    2 * (oo N w Z s B + ta N w Z s B + ∑ Y ∈ P4 N s B, tt N w B Y) +
      (Pi N s B 1).card * (2 * (Pi N s B 2).card + 3 * (Pi N s B 3).card) := by
  have h := pairs_le H (dA (s := s) N B)
  rw [card_U23, card_Pi, mul_one] at h
  push_cast at h
  refine le_trans ?_ (add_le_add_right h _)
  rw [sum_eq H N hZ, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  have h1 := tri_le H N hZ (B := B) t
  refine le_trans ?_ (Nat.add_le_add_right h1 _)
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

lemma cut2 (B : Finset N.P) : eU τ w Z (UP N (Pi N s B 1)) + eU τ w Z (A2 N s B) ≤
    4 * (oo N w Z s B + ta N w Z s B + ∑ Y ∈ P4 N s B, tt N w B Y) +
      2 * n * (2 * (Pi N s B 2).card + 3 * (Pi N s B 3).card) := by
  have h : (2 * n * (2 * (Pi N s B 2).card + 3 * (Pi N s B 3).card) : ℚ) = μ w fun t => 2 * np τ (U23 N s B) t := by
    rw [μ_mul, inc_all H, card_U23]
    push_cast; ring
  rw [h, sum_eq H N hZ, show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add, eU, eU, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  have h1 := tri_le H N hZ (B := B) t
  have h2 := nZ_add H (dA2 H N hZ B) t
  rw [A2, np_add (dA N B)] at h2 ⊢
  generalize np τ (UP N (Pi N s B 1)) t = x at *
  generalize np τ (U23 N s B) t = u at *
  generalize nZ τ Z t = z at *
  have : x * (3 - x - z) + (x + u) * (3 - (x + u) - z) ≤ 2 * (x * (3 - x - u - z)) + 2 * u := by
    have : x ≤ 3 := by omega
    have : u ≤ 3 := by omega
    have : z ≤ 3 := by omega
    interval_cases x <;> interval_cases u <;> interval_cases z <;> simp at *
  omega

lemma val_eq (B : Finset N.P) : valE N w n Z s B = n * wt B.card + (oo N w Z s B - n * (Pi N s B 1).card -
    6 / 5 * (Pi N s B 2).card + 2 / 5 * ∑ Y ∈ P4 N s B, tt N w B Y) + ta N w Z s B := by
  rw [valE, sum_split (s := s) N B]
  have e1 : ∑ Y ∈ Pi N s B 1, xE N w n Z B Y = oo N w Z s B - n * (Pi N s B 1).card := by
    rw [oo, sum_congr rfl fun Y hY => show xE N w n Z B Y = cc N w Z B Y - n by
      rw [xE, ite_eq_left ((mem_Pi N).1 hY).2], sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have e2 : ∑ Y ∈ Pi N s B 2, xE N w n Z B Y = -(6 / 5 * (Pi N s B 2).card) := by
    rw [sum_congr rfl fun Y hY => show xE N w n Z B Y = -(6 / 5) by
      have := ((mem_Pi N).1 hY).2
      rw [xE, ite_eq_right (by omega), ite_eq_left this], sum_const, nsmul_eq_mul]; ring
  have e3 : ∑ Y ∈ Pi N s B 3, xE N w n Z B Y = 0 := sum_eq_zero fun Y hY => by
    have := ((mem_Pi N).1 hY).2
    rw [xE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left this]
  have e4 : ∑ Y ∈ P4 N s B, xE N w n Z B Y = 2 / 5 * ∑ Y ∈ P4 N s B, tt N w B Y := by
    rw [mul_sum]
    refine sum_congr rfl fun Y hY => ?_
    have := ((mem_P4 N).1 hY).2
    rw [xE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [e1, e2, e3, e4]; ring

omit H hZ in
lemma inter_A2 {B C : Finset N.P} (hB : B ∈ big N) (hC : C ∈ big N) (hne : B ≠ C) :
    (A2 N s B ∩ A2 N s C).card ≤ 3 := by
  have h3 := N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne
  have hsub : A2 N s B ∩ A2 N s C ⊆ UP N ((B ∩ C).filter fun Y => sz N Y ≤ 3) := by
    intro x hx
    simp only [A2, U23, mem_inter, mem_union, mem_UP, mem_Pi] at hx
    rw [mem_UP, mem_filter, mem_inter]
    have := hx.1; have := hx.2
    refine ⟨⟨by tauto, by tauto⟩, by omega⟩
  refine (card_le_card hsub).trans ?_
  rw [card_UP]
  refine (sum_le_card_nsmul _ _ 3 fun Y hY => (mem_filter.1 hY).2).trans ?_
  have := (card_filter_le (B ∩ C) fun Y => sz N Y ≤ 3).trans h3
  rw [smul_eq_mul]; omega

/-- a block with one larger part: its triples there use two single points -/
lemma one_large {B : Finset N.P} {Y : N.P} (e2 : (Pi N s B 2).card = 0) (e3 : (Pi N s B 3).card = 0)
    (hs0 : N.π s ∉ B) (hY : P4 N s B = {Y}) : 2 * tt N w B Y ≤ (Pi N s B 1).card * ((Pi N s B 1).card - 1) := by
  have h5 := pairs_self H (UP N (Pi N s B 1))
  rw [card_Pi, mul_one] at h5
  refine le_trans ?_ h5
  rw [tt, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  refine μ_le H.wpos fun t => ?_
  split_ifs with h
  swap
  · exact Nat.zero_le _
  have h1 : ∑ Y ∈ B, ct N Y t = 3 := by
    rw [← sum_ct H.card3 N t]
    exact (sum_subset h.2 fun Y _ hY => ct_zero N hY).symm
  have h2 := sum_split (s := s) N B fun Y => (ct N Y t : ℚ)
  rw [erase_eq_of_notMem hs0, card_eq_zero.1 e2, card_eq_zero.1 e3, hY] at h2
  simp only [sum_empty, sum_singleton, add_zero] at h2
  have h2 : ∑ Y ∈ B, ct N Y t = ∑ Y ∈ Pi N s B 1, ct N Y t + ct N Y t := by exact_mod_cast h2
  have h6 := shape H N Y t
  have h7 := h.1
  rw [np_UP]
  have h8 : ct N Y t ≤ 1 := by omega
  generalize ∑ Y ∈ Pi N s B 1, ct N Y t = x at *
  rcases (by omega : ct N Y t = 0 ∨ ct N Y t = 1) with h9 | h9
  · rw [h9]; exact Nat.zero_le _
  · rw [h9, show x = 2 by omega]

omit H in
/-- A block with a negative value has more than half of the points. -/
lemma small (E : SysE τ s w n ν Z) {B : Finset N.P} (hB : B ∈ big N) (hs : 2 * (A2 N s B).card ≤ Fintype.card V) :
    0 ≤ valE N w n Z s B := by
  have H := E.toSysB
  have hcard := card_split (s := s) N B
  have h3 : 3 ≤ B.card := (mem_filter.1 hB).2
  have d1 := dZ H N hZ (nPi H N hZ B 1)
  have c1 := cut1 H N hZ B
  have c2 := cut2 H N hZ B
  have g1 := eU_deg H d1
  rw [card_Pi, mul_one] at g1
  rw [val_eq H N hZ, hcard]
  refine arith H.hn H.hν (sum_nonneg fun Y _ => ne0 H _) (ne0 H _) (sum_nonneg fun Y _ => ne0 H _)
    (by split_ifs <;> omega) (by omega) (g1.trans c1) (fun h => ?_) (fun h => ?_) fun e2 e3 e4 hy => ?_
  · rw [card_eq_zero.1 h, sum_empty]
  · have hne : (UP N (Pi N s B 1)).Nonempty := card_pos.1 (by rw [card_Pi]; omega)
    have hne2 : (A2 N s B).Nonempty := hne.mono subset_union_left
    have hle : (UP N (Pi N s B 1)).card ≤ (A2 N s B).card := card_le_card subset_union_left
    have x1 := eU_ex E d1 hne (by omega)
    have x2 := eU_ex E (dA2 H N hZ B) hne2 hs
    rw [card_Pi, mul_one] at x1
    rw [card_A2] at x2
    push_cast at x2
    linarith
  · have hs0 : N.π s ∉ B := fun h => by simp [h] at hy
    obtain ⟨Y, hY⟩ := card_eq_one.1 e4
    rw [hY, sum_singleton]
    exact one_large H N hZ e2 e3 hs0 hY

/-- The value `-2n`: the block has only singles, and no triple leaves it except to two points of `Z`. -/
lemma tight {B : Finset N.P} (hB : B ∈ big N) (hv : valE N w n Z s B ≤ -(2 * n)) :
    (Pi N s B 2).card = 0 ∧ (Pi N s B 3).card = 0 ∧ N.π s ∉ B ∧ oo N w Z s B = 0 ∧ ta N w Z s B = 0 ∧
      ∑ Y ∈ P4 N s B, tt N w B Y = 0 := by
  -- the block has only singles, and no triple leaves it except to two points of `Z`
  have hcard := card_split (s := s) N B
  have h3 : 3 ≤ B.card := (mem_filter.1 hB).2
  rw [val_eq H N hZ] at hv
  have hn := H.hn
  have o0 : 0 ≤ oo N w Z s B := sum_nonneg fun Y _ => ne0 H _
  have a0 : 0 ≤ ta N w Z s B := ne0 H _
  have t0 : 0 ≤ ∑ Y ∈ P4 N s B, tt N w B Y := sum_nonneg fun Y _ => ne0 H _
  have hw : (B.card : ℚ) ≤ wt B.card + 2 := by
    have : B.card ≤ wt B.card + 2 := by unfold wt; omega
    exact_mod_cast this
  have hw := mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℚ) ≤ n)
  have hc : (B.card : ℚ) = (Pi N s B 1).card + (Pi N s B 2).card + (Pi N s B 3).card +
      (P4 N s B).card + if N.π s ∈ B then 1 else 0 := by exact_mod_cast hcard
  rw [hc] at hw
  have hy : (0 : ℚ) ≤ if N.π s ∈ B then 1 else 0 := by split_ifs <;> norm_num
  have p2 : (0 : ℚ) ≤ (Pi N s B 2).card := by positivity
  have p3 : (0 : ℚ) ≤ (Pi N s B 3).card := by positivity
  have p4 : (0 : ℚ) ≤ (P4 N s B).card := by positivity
  have key : n * ((Pi N s B 2).card + (Pi N s B 3).card + (P4 N s B).card + if N.π s ∈ B then (1 : ℚ) else 0) ≤
      6 / 5 * (Pi N s B 2).card := by linarith
  have q2 := mul_nonneg (by linarith : (0 : ℚ) ≤ n) p2
  have q3 := mul_nonneg (by linarith : (0 : ℚ) ≤ n) p3
  have q4 := mul_nonneg (by linarith : (0 : ℚ) ≤ n) p4
  have q5 := mul_nonneg (by linarith : (0 : ℚ) ≤ n) hy
  have q6 := mul_le_mul_of_nonneg_right hn p2
  have z2 : ((Pi N s B 2).card : ℚ) = 0 := by linarith
  have z3 : ((Pi N s B 3).card : ℚ) = 0 := by
    have := mul_le_mul_of_nonneg_right hn p3; linarith
  have hO : oo N w Z s B = 0 := by linarith
  have hA : ta N w Z s B = 0 := by linarith
  have hT : ∑ Y ∈ P4 N s B, tt N w B Y = 0 := by linarith
  have hs0 : N.π s ∉ B := fun h => by
    rw [ite_eq_left h] at q5 hy key; linarith
  have z2' : (Pi N s B 2).card = 0 := by exact_mod_cast z2
  have z3' : (Pi N s B 3).card = 0 := by exact_mod_cast z3
  exact ⟨z2', z3', hs0, hO, hA, hT⟩

omit H in
lemma last (E : SysE τ s w n ν Z) {B : Finset N.P} (z2' : (Pi N s B 2).card = 0) (z3' : (Pi N s B 3).card = 0) (hs0 : N.π s ∉ B)
    (hO : oo N w Z s B = 0) (hA : ta N w Z s B = 0) (hT : ∑ Y ∈ P4 N s B, tt N w B Y = 0)
    (hBb : Fintype.card V < 2 * (A2 N s B).card) : False := by
  have H := E.toSysB
  have hAA : A2 N s B = UP N (Pi N s B 1) := by
    rw [A2, card_eq_zero.1 (by rw [card_U23, z2', z3'] : (U23 N s B).card = 0), union_empty]
  set A := UP N (Pi N s B 1) with hAdef
  have dA : Disjoint A Z := hAA ▸ dA2 H N hZ B
  rw [hAA] at hBb
  -- the complement
  have hz : Z ⊆ Aᶜ := fun z hz => mem_compl.2 fun h => disjoint_left.1 dA h hz
  have hcc := card_add_card_compl A
  have h6 := E.ex Aᶜ (⟨s, hz H.mem⟩) (by omega)
  have h7 : μ w (fun t => np τ Aᶜ t * np τ Aᶜᶜ t) ≤ μ w (fun t => nZ τ Z t * (nZ τ Z t - 1)) +
      4 * (oo N w Z s B + ta N w Z s B + ∑ Y ∈ P4 N s B, tt N w B Y) := by
    rw [sum_eq H N hZ, show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    rw [compl_compl]
    have a1 := tri_le H N hZ (B := B) t
    have a2 := np_compl H A t
    have a3 := nZ_add H dA t
    have a4 : np τ (U23 N s B) t = 0 := by
      rw [card_eq_zero.1 (by rw [card_U23, z2', z3'] : (U23 N s B).card = 0)]; simp [np]
    rw [a4, Nat.sub_zero] at a1
    have a5 : np τ A t = 2 → nZ τ Z t = 1 →
        1 ≤ ∑ Y ∈ Pi N s B 1, if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then ct N Y t else 0 := fun x1 x2 => by
      have x3 : ¬ In3 N B t := fun h => hs0 (h.2 ((ct_pos N).1
        (show 0 < ct N (N.π s) t by have := nZ_le N hZ t; omega)))
      have x4 : np τ A t = _ := np_UP N (Pi N s B 1) t
      simp only [x3, x2, le_refl, not_false_eq_true, and_self, ite_true]
      rw [← x4]; omega
    generalize (∑ Y ∈ Pi N s B 1, if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then ct N Y t else 0) = q1 at *
    generalize (if In3 N B t then ct N (N.π s) t - nZ τ Z t else 0) = q2 at *
    generalize (∑ Y ∈ P4 N s B, if In3 N B t then ct N Y t else 0) = q3 at *
    generalize np τ Aᶜ t = c at *
    change np τ A t * _ ≤ _ at a1
    generalize np τ A t = x at *
    generalize nZ τ Z t = z at *
    have : x ≤ 3 := by omega
    have : z ≤ 3 := by omega
    interval_cases x <;> interval_cases z <;> simp at * <;> omega
  rw [hO, hA, hT] at h7
  have h8 := inner_le H
  have h9 : (Z.card : ℚ) ≤ Aᶜ.card := by exact_mod_cast card_le_card hz
  have h10 : (2 : ℚ) ≤ Z.card := by exact_mod_cast H.two
  have h11 : 0 ≤ ν := le_trans (ne0 H _) (H.nb s)
  have h12 := mul_le_mul_of_nonneg_right h9 h11
  linarith

end

/-- **If sets of points expand, there is no normal form of a failure**, so the forest exists. -/
theorem no_normal (H : SysE τ s w n ν Z) (N : Normal τ 4 Z.card) (hZ : ∀ z ∈ Z, N.π z = N.π s) : False := by
  have M := main H.toSysB N hZ rfl rfl
  have hn := H.hn
  -- two bad blocks do not fit
  have two : ∀ B ∈ big N, ∀ C ∈ big N, B ≠ C → Fintype.card V < 2 * (A2 N s B).card →
      Fintype.card V < 2 * (A2 N s C).card → False := by
    intro B hB C hC hne h1 h2
    have h4 := inter_A2 (s := s) N hB hC hne
    have h5 := card_union_add_card_inter (A2 N s B) (A2 N s C)
    have h6 : (A2 N s B ∪ A2 N s C).card + Z.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint (disjoint_union_left.2 ⟨dA2 H.toSysB N hZ B, dA2 H.toSysB N hZ C⟩)]
      exact card_le_univ _
    have h7 := H.two
    obtain ⟨x, hx⟩ := H.even
    omega
  -- so there is exactly one bad block
  obtain ⟨B, hB, hneg⟩ : ∃ B ∈ big N, valE N w n Z s B < 0 := by
    by_contra h
    push Not at h
    have := sum_nonneg h
    linarith
  have hbig : ∀ B ∈ big N, valE N w n Z s B < 0 → Fintype.card V < 2 * (A2 N s B).card := fun B hB h => by
    by_contra h'
    exact absurd (small N hZ H hB (by omega)) (by linarith)
  have hBb := hbig B hB hneg
  have hrest : 0 ≤ ∑ C ∈ (big N).erase B, valE N w n Z s C := sum_nonneg fun C hC => by
    by_contra h
    push Not at h
    exact two B hB C (mem_of_mem_erase hC) (ne_of_mem_erase hC).symm hBb (hbig C (mem_of_mem_erase hC) h)
  rw [← add_sum_erase _ _ hB] at M
  have hv : valE N w n Z s B ≤ -(2 * n) := by linarith
  obtain ⟨z2, z3, hs0, hO, hA, hT⟩ := tight H.toSysB N hZ hB hv
  exact last N hZ H z2 z3 hs0 hO hA hT hBb

end LargeOdd
