import LargeOdd.Blocks

/-! Two large sets with few leaving edges, if the forest does not exist (`lovasz/large_odd/LARGE_ODD.md`,
section 5, steps 0 and 1). -/

namespace LargeOdd

universe u

open Finset HardCase FaceAny
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n ν : ℚ}
  {Z : Finset V}

/-- The inequalities for the numbers of a block with a negative value: it has many single points, and few
edges leave it. The letters are those of `arith`. -/
lemma arith_neg {n ν O A T4 : ℚ} {k p₂ p₃ p₄ y : ℕ} (hn : 15 ≤ n) (hν : 4 * ν ≤ n) (hO : 0 ≤ O) (hA : 0 ≤ A)
    (hT : 0 ≤ T4) (hy : y ≤ 1) (hN : 3 ≤ k + p₂ + p₃ + p₄ + y)
    (h1 : k * (2 * n + 1 - ν - k) ≤ 2 * (O + A + T4) + k * (2 * p₂ + 3 * p₃))
    (h4 : p₄ = 0 → T4 = 0)
    (h3 : p₂ = 0 → p₃ = 0 → p₄ = 1 → y = 0 → 2 * T4 ≤ k * (k - 1))
    (hcon : n * wt (k + p₂ + p₃ + p₄ + y) + (O - n * k - 6 / 5 * p₂ + 2 / 5 * T4) + A < 0) :
    n / 2 + 4 ≤ k ∧ 4 * (O + A + T4) + 2 * n * (2 * p₂ + 3 * p₃) ≤ 10 * n + 24 / 5 := by
  have hw' : ((k + p₂ + p₃ + p₄ + y : ℕ) : ℚ) - 2 ≤ wt (k + p₂ + p₃ + p₄ + y) := by
    have : (k + p₂ + p₃ + p₄ + y : ℕ) ≤ wt (k + p₂ + p₃ + p₄ + y) + 2 := by unfold wt; omega
    have : ((k + p₂ + p₃ + p₄ + y : ℕ) : ℚ) ≤ wt (k + p₂ + p₃ + p₄ + y) + 2 := by exact_mod_cast this
    linarith
  have h : p₂ + p₃ + p₄ + y ≤ 2 := by
    by_contra h
    have h5 := mul_le_mul_of_nonneg_left hw' (by linarith : (0 : ℚ) ≤ n)
    have h6 : (3 : ℚ) ≤ p₂ + p₃ + p₄ + y := by exact_mod_cast (by omega : 3 ≤ p₂ + p₃ + p₄ + y)
    have h7 : (0 : ℚ) ≤ p₃ + p₄ := by positivity
    have h8 : (y : ℚ) ≤ 1 := by exact_mod_cast hy
    push_cast at h5
    nlinarith
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have b : ∀ c : ℚ, 2 * (p₂ : ℚ) + 3 * p₃ = c → (k : ℚ) * (7 / 4 * n + 1 - c - k) ≤ 2 * (O + A + T4) := by
    intro c hc
    rw [hc] at h1
    nlinarith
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
      have w := e1 (k - 2) (by unfold wt; omega)
      rw [Nat.cast_sub k2] at w
      push_cast at *
      have := conc (b 0 (by norm_num)) (a := 4) (by linarith) (by linarith)
      constructor <;> linarith
    have w := e1 k (by obtain ⟨x, hx⟩ := hkp; unfold wt; omega)
    interval_cases p₂
    · push_cast at *; exfalso; linarith
    · interval_cases p₃
      · interval_cases p₄
        · have := h4 rfl; subst this
          push_cast at *
          have := conc (b 2 (by norm_num)) (a := 2) (by linarith) (by linarith)
          constructor <;> linarith
        · push_cast at *
          have := conc (b 2 (by norm_num)) (a := 2) (by linarith) (by linarith)
          constructor <;> linarith
        · omega
      · have hp : p₄ = 0 := by omega
        subst hp
        have := h4 rfl; subst this
        push_cast at *
        have := conc (b 5 (by norm_num)) (a := 2) (by linarith) (by linarith)
        constructor <;> linarith
      · omega
    · obtain ⟨rfl, rfl, rfl⟩ : p₃ = 0 ∧ p₄ = 0 ∧ y = 0 := by omega
      have := h4 rfl; subst this
      push_cast at *
      have := conc (b 4 (by norm_num)) (a := 2) (by linarith) (by linarith)
      constructor <;> linarith
  · -- `k` odd
    by_cases h0 : p₂ + p₃ + p₄ + y = 2
    · have w := e1 (k + 1) (by obtain ⟨x, hx⟩ := hkp; unfold wt; omega)
      have : (p₂ : ℚ) ≤ 2 := by exact_mod_cast hp2
      push_cast at w
      exfalso; linarith
    have k3 : 3 ≤ k := by obtain ⟨x, hx⟩ := hkp; omega
    have k3' : (3 : ℚ) ≤ k := by exact_mod_cast k3
    have w := e1 (k - 1) (by obtain ⟨x, hx⟩ := hkp; unfold wt; omega)
    rw [Nat.cast_sub hk] at w
    interval_cases p₂
    · interval_cases p₃
      · interval_cases p₄
        · have := h4 rfl; subst this
          push_cast at *
          have := conc (b 0 (by norm_num)) (a := 3) (by linarith) (by linarith)
          constructor <;> linarith
        · have hy0 : y = 0 := by omega
          subst hy0
          have h3 := h3 rfl rfl rfl rfl
          push_cast at *
          have b := b 0 (by norm_num)
          rcases (by obtain ⟨x, hx⟩ := hkp; omega : k = 3 ∨ 5 ≤ k) with hk3 | hk5
          · subst hk3; push_cast at *; exfalso; linarith
          · have hk5 : (5 : ℚ) ≤ k := by exact_mod_cast hk5
            have := conc b (a := 5) (by linarith) (by linarith)
            constructor <;> linarith
        · omega
      · obtain ⟨rfl, rfl⟩ : p₄ = 0 ∧ y = 0 := by omega
        have := h4 rfl; subst this
        push_cast at *
        have := conc (b 3 (by norm_num)) (a := 3) (by linarith) (by linarith)
        constructor <;> linarith
      · omega
    · obtain ⟨rfl, rfl, rfl⟩ : p₃ = 0 ∧ p₄ = 0 ∧ y = 0 := by omega
      have := h4 rfl; subst this
      push_cast at *
      have := conc (b 2 (by norm_num)) (a := 3) (by linarith) (by linarith)
      constructor <;> linarith
    · omega

section
variable {e o : ℕ} (H : SysB τ s w n ν Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s)
include H hZ

/-- A block with a negative value has a large set of points with few leaving edges. -/
lemma neg_block (hn : 15 ≤ n) (hν : 4 * ν ≤ n) {B : Finset N.P} (hB : B ∈ big N) (hneg : valE N w n Z s B < 0) :
    n / 2 + 4 ≤ (Pi N s B 1).card ∧ eU τ w Z (UP N (Pi N s B 1)) + eU τ w Z (A2 N s B) ≤ 10 * n + 24 / 5 := by
  have hcard := card_split (s := s) N B
  have h3 : 3 ≤ B.card := (mem_filter.1 hB).2
  have c1 := cut1 H N hZ B
  have c2 := cut2 H N hZ B
  have g1 := eU_deg H (dZ H N hZ (nPi H N hZ B 1))
  rw [card_Pi, mul_one] at g1
  rw [val_eq H N hZ, hcard] at hneg
  have key := arith_neg hn hν (sum_nonneg fun Y _ => ne0 H _) (ne0 H _) (sum_nonneg fun Y _ => ne0 H _)
    (by split_ifs <;> omega) (by omega) (g1.trans c1) (fun h => by rw [card_eq_zero.1 h, sum_empty])
    (fun e2 e3 e4 hy => ?_) hneg
  · exact ⟨key.1, c2.trans key.2⟩
  · have hs0 : N.π s ∉ B := fun h => by simp [h] at hy
    obtain ⟨Y, hY⟩ := card_eq_one.1 e4
    rw [hY, sum_singleton]
    exact one_large H N hZ e2 e3 hs0 hY

omit hZ in
/-- a triple through a point of `Z` without another point of `Z` -/
lemma exists_free (hn : ν < n) : ∃ t, s ∈ τ t ∧ nZ τ Z t = 1 := by
  by_contra h
  push Not at h
  have h1 := H.deg s
  have h2 := H.nb s
  have h3 : μ w (fun t => if s ∈ τ t then 1 else 0) ≤ μ w (fun t => if s ∈ τ t then np τ (Z.erase s) t else 0) := by
    refine μ_le H.wpos fun t => ?_
    split_ifs with hs
    · have h4 := np_add (τ := τ) (disjoint_singleton_left.2 (notMem_erase s Z)) t
      rw [← insert_eq, insert_erase H.mem, np_single, ite_eq_left hs, np_Z] at h4
      have := h t hs
      omega
    · exact le_rfl
  rw [μ_card, h1] at h3
  linarith
end

/-- **Two sets.** Let the points outside `Z` be connected. If there is a normal form of a failure, there are
two sets of more than `n/2 + 4` points outside `Z` with at most three common points, and at most
`5n + 12/5` edges go from the first set to other points outside `Z`. -/
theorem two_sets (H : SysB τ s w n ν Z) (hn : 15 ≤ n) (hν : 4 * ν ≤ n) (N : Normal τ 4 Z.card)
    (hZ : ∀ z ∈ Z, N.π z = N.π s)
    (hconn : ∀ A : Finset V, Disjoint A Z → A.Nonempty → eU τ w Z A ≤ 0 → ∀ x, x ∉ Z → x ∈ A) :
    ∃ A B : Finset V, Disjoint A Z ∧ Disjoint B Z ∧ n / 2 + 4 ≤ A.card ∧ n / 2 + 4 ≤ B.card ∧
      (A ∩ B).card ≤ 3 ∧ eU τ w Z A ≤ 5 * n + 12 / 5 := by
  have M := main H N hZ rfl rfl
  obtain ⟨B, hB, hneg⟩ : ∃ B ∈ big N, valE N w n Z s B < 0 := by
    by_contra h
    push Not at h
    have := sum_nonneg h
    linarith
  obtain ⟨b1, b2⟩ := neg_block H N hZ hn hν hB hneg
  have size : ∀ B : Finset N.P, (Pi N s B 1).card ≤ (A2 N s B).card := fun B => by rw [card_A2]; omega
  by_cases hC : ∃ C ∈ big N, C ≠ B ∧ valE N w n Z s C < 0
  · obtain ⟨C, hC, hne, hneg'⟩ := hC
    obtain ⟨c1, -⟩ := neg_block H N hZ hn hν hC hneg'
    have hsize : ∀ B : Finset N.P, ((Pi N s B 1).card : ℚ) ≤ (A2 N s B).card := fun B => by exact_mod_cast size B
    have h4 : (A2 N s B ∩ A2 N s C).card ≤ 3 := inter_A2 N hB hC hne.symm
    rcases le_total (eU τ w Z (UP N (Pi N s B 1))) (eU τ w Z (A2 N s B)) with h | h
    · refine ⟨UP N (Pi N s B 1), A2 N s C, dZ H N hZ (nPi H N hZ B 1), dA2 H N hZ C, ?_, c1.trans (hsize C), ?_, by linarith⟩
      · rwa [card_Pi, mul_one]
      · exact (card_le_card (inter_subset_inter_right subset_union_left)).trans h4
    · exact ⟨A2 N s B, A2 N s C, dA2 H N hZ B, dA2 H N hZ C, b1.trans (hsize B), c1.trans (hsize C), h4, by linarith⟩
  exfalso
  push Not at hC
  rw [← add_sum_erase _ _ hB] at M
  have hrest : 0 ≤ ∑ C ∈ (big N).erase B, valE N w n Z s C := sum_nonneg fun C h =>
    hC C (mem_of_mem_erase h) (ne_of_mem_erase h)
  obtain ⟨z2, z3, hs0, hO, hA, hT⟩ := tight H N hZ hB (by linarith)
  have c1 := cut1 H N hZ B
  rw [hO, hA, hT, z2, z3] at c1
  have hall := hconn (UP N (Pi N s B 1)) (dZ H N hZ (nPi H N hZ B 1)) (card_pos.1 (by
    rw [card_Pi, mul_one]
    have : (0 : ℚ) < (Pi N s B 1).card := by linarith
    exact_mod_cast this)) (by simpa using c1)
  -- a free triple at a point of `Z`
  obtain ⟨t, hst, ht⟩ := exists_free H (by linarith)
  have hx3 : ¬ In3 N B t := fun h => hs0 (h.2 ((ct_pos N).1
    (show 0 < ct N (N.π s) t by have := nZ_le N hZ t; omega)))
  have h5 : np τ (UP N (Pi N s B 1)) t = 2 := by
    have h6 := np_compl H Z t
    rw [np_Z, ht] at h6
    have h7 : np τ Zᶜ t ≤ np τ (UP N (Pi N s B 1)) t := by
      rw [np, np]
      exact card_le_card fun x hx => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨h1, hall x (mem_compl.1 h2)⟩
    have h8 := nZ_add H (dZ H N hZ (nPi H N hZ B 1)) t
    omega
  have h6 : 0 < oo N w Z s B := by
    have e : oo N w Z s B = μ w fun t => ∑ Y ∈ Pi N s B 1, if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then ct N Y t else 0 := by
      rw [μ_sum]; rfl
    rw [e]
    refine μ_pos H.wpos (t := t) ?_
    simp only [ht, le_refl, hx3, not_false_eq_true, and_self, ite_true]
    rw [← np_UP, h5]; norm_num
  linarith

end LargeOdd
