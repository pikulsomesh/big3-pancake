import PancakeBounds.Share
import PancakeBounds.Phases

/-!
# All rows of one pattern

`stage`: if few of the stacks after all rows of a pattern are bad (`F`), then few of the stacks before them
are bad, where a stack is bad when the rows cannot be carried out from it with at most `ε n` extra flips so
that a stack outside `F` is reached.
-/

namespace Pancake.FT
open Pancake.Rows Pancake.Orders Pancake.Phases Finset

variable {α ρ : Type}

/-- different rows have different pieces, so there are at least as many pieces as rows -/
theorem rows_le_pieces [Fintype α] [Fintype ρ] {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)}
    (h : RowSys G rw D) {r t : ℕ} (hr : 0 < r) {β : Fin r → List (Cut (Fin t))} (hβ : ∀ i, OfType β (rw i) (D i))
    {T : Stack α} (hT : Full T) (hTG : Realizes T G) {j : ℕ} (hj : j + G.ncard = Fintype.card α) :
    Fintype.card ρ ≤ j := by
  obtain ⟨m, B, hB, -⟩ := exists_pieceSplit hT hTG
  obtain ⟨vis, x, ω, hL⟩ := exists_located h hβ hB hT hTG
  have h1 := Fintype.card_le_of_injective (fun i => x i ⟨0, hr⟩) fun i i' e => (hL.inj _ _ _ _ e).1
  have := hB.card
  rw [Fintype.card_fin] at h1 this
  omega

theorem stage {r t : ℕ} (hr : 0 < r) (β : Fin r → List (Cut (Fin t))) (hne : ∀ b, β b ≠ [])
    (hβ : Run (List.finRange t) ((List.finRange r).flatMap β)) (ε : ℚ) (hε : 0 < ε) (D : ℕ) :
    ∃ D' n0 : ℕ, ∀ (α ρ : Type) [Fintype α] [Fintype ρ], n0 ≤ Fintype.card α →
      ∀ (G : Links α) (rw : ρ → Row α) (Dp : ρ → List (Stack α)) (j : ℕ) (F : Finset (Stack α)), RowSys G rw Dp →
        (∀ i, OfType β (rw i) (Dp i)) → (∃ T, Full T ∧ Realizes T G) → j + G.ncard = Fintype.card α →
        F.card * 2 ^ (D' * Fintype.card α) ≤ wt (j + Fintype.card ρ) →
        ∃ b : ℕ, (b : ℚ) ≤ ε * Fintype.card α ∧
          (Bad G rw t F ∅ b).card * 2 ^ (D * Fintype.card α) ≤ wt j := by
  obtain ⟨N, hN⟩ := batch_run β hne hβ
  obtain ⟨a0, ha0⟩ := exists_nat_gt (3 * N / ε)
  set a := a0 + 1 with ha
  have ha1 : (3 * N / ε : ℚ) ≤ a := by push_cast [ha]; linarith
  obtain ⟨pos, hpos⟩ := hN a
  obtain ⟨pos1, hpos1⟩ := hN 1
  set W := 4 * 2 ^ r * a with hWd
  set A := (codes N a r).card
  set A1 := (codes N 1 r).card
  obtain ⟨C, hC, hloss⟩ := loss A r a a W
  let c : ℕ → ℕ := fun D' => 2 * 2 ^ r * a * bins r (r * a) W D' ^ r
  have hc : ∀ D', 0 < bins r (r * a) W D' := fun D' => by unfold bins; positivity
  obtain ⟨D2, n2, hphase⟩ := phases C hC (fun D' => c D' + W + a * bins r (r * a) W D' + a * a) (16 * C) D
  refine ⟨D2 + (2 * A1 + 2), n2 + 8 * C + a0 + a * a + 1, ?_⟩
  intro α ρ _ _ hn G rw Dp j F hS hT hreal hj hF
  classical
  obtain ⟨T1, hT1, hT1G⟩ := hreal
  have hG : LinkMatching G := hT1G.matching hT1.1
  have hqj := rows_le_pieces hS hr hT hT1 hT1G hj
  have hjn := rows_le hS hG hj
  set n := Fintype.card α with hnd
  set q := Fintype.card ρ with hqd
  have hn0 : 0 < n := by omega
  -- `s` batches while at least `n / a` rows are left, then `v` single rows
  have hex : ∃ s, a * (q - s * a) < n := ⟨q, by
    have : q ≤ q * a := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_eq_zero_of_le this]; simpa using hn0⟩
  set s := Nat.find hex with hs
  have hs1 : a * (q - s * a) < n := Nat.find_spec hex
  have hs2 : ∀ k < s, n ≤ a * (q - k * a) := fun k hk => not_lt.1 (Nat.find_min hex hk)
  have hs3 : ∀ k < s, k * a + a ≤ q := by
    intro k hk
    have h1 : a * a ≤ a * (q - k * a) := le_trans (by omega) (hs2 k hk)
    have h2 : a ≤ q - k * a := Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  have hsa : s * a ≤ q := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h]; simp
    · have := hs3 (s - 1) (by omega)
      rwa [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h] at this
  set v := q - s * a with hv
  refine ⟨(v + s) * N, ?_, ?_⟩
  · -- the number of extra flips
    have h1 : (a : ℚ) * v ≤ n := by exact_mod_cast hs1.le
    have h2 : (s : ℚ) * a ≤ n := by exact_mod_cast hsa.trans (by omega)
    have ha' : (0 : ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    have h3 : (3 * N : ℚ) ≤ a * ε := by rwa [div_le_iff₀ hε] at ha1
    push_cast
    have h4 : (a : ℚ) * ((v + s) * N) ≤ a * (ε * n) := by
      have h5 : (a : ℚ) * (v + s) ≤ 2 * n := by linarith
      calc (a : ℚ) * ((v + s) * N) = (a * (v + s)) * N := by ring
        _ ≤ 2 * n * N := by gcongr
        _ ≤ (3 * N) * n := by nlinarith [show (0 : ℚ) ≤ N * n by positivity]
        _ ≤ a * ε * n := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 ha'
  -- the single rows
  have hend : share G rw t F j q 0 ≤ 1 / 2 ^ ((D2 + (2 * A1 + 2)) * n) := by
    have := share_end (t := t) (b := 0) hS hG hj hn0 (P := 2 ^ ((D2 + (2 * A1 + 2)) * n)) (by positivity) hF
    push_cast at this; exact this
  have h1 := singles A1 n v (by omega) (fun k => share G rw t F j (s * a + k) ((v - k) * N)) (share_nonneg _ _ _ _ _ _ _) (by
    intro k hk
    have h2 := share_single (F := F) (e := s * a + k) (b := (v - (k + 1)) * N) hS hG hj hT hpos1 (by omega)
    rw [show (v - (k + 1)) * N + N = (v - k) * N by rw [← Nat.succ_mul]; congr 1; omega,
      show Fintype.card ρ - (s * a + k) = v - k by omega] at h2
    exact h2)
  have h2 : share G rw t F j (s * a) (v * N) ≤ 1 / 2 ^ (D2 * n) := by
    simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, Nat.zero_mul] at h1
    rw [show s * a + v = q by omega] at h1
    refine h1.trans ?_
    calc _ ≤ (2 : ℚ) ^ ((2 * A1 + 2) * n) * (1 / 2 ^ ((D2 + (2 * A1 + 2)) * n)) := by gcongr
      _ = _ := by
        rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; ring
  -- the batches
  have hsn : s ≤ 16 * C * (n / (4 * C)) := by
    have h3 : s ≤ q := (Nat.le_mul_of_pos_right _ (by omega)).trans hsa
    have h4 : n < 4 * C * (n / (4 * C) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; exact Nat.lt_div_mul_add (by omega)
    have h5 : 1 ≤ n / (4 * C) := (Nat.one_le_div_iff (by omega)).2 (by omega)
    calc s ≤ n := by omega
      _ ≤ 4 * C * (n / (4 * C) + 1) := h4.le
      _ ≤ 4 * C * (4 * (n / (4 * C))) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h3 := hphase n (by omega) s hsn (fun k => share G rw t F j (k * a) ((v + (s - k)) * N)) (fun _ => share_nonneg _ _ _ _ _ _ _)
    (by
      intro E hE k hk
      have hK := hc E
      set K := bins r (r * a) W E with hKd
      have hcE : c E = 2 * 2 ^ r * a * K ^ r := rfl
      have hcpos : 0 < c E := by rw [hcE]; positivity
      have hkq := hs2 k hk
      set u := n / c E
      set l := n / W + 1
      have hWpos : 0 < W := by rw [hWd]; positivity
      have hu : 0 < u := Nat.div_pos (by omega) hcpos
      have hKq : K ≤ q := by
        have h4 : a * K ≤ a * (q - k * a) := le_trans (by omega) hkq
        exact (Nat.le_of_mul_le_mul_left h4 (by omega)).trans (Nat.sub_le _ _)
      have hKn : K ^ r ≤ n := by
        have : K ^ r ≤ c E := by rw [hcE]; exact Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have hWl : n ≤ W * l := by
        simp only [l]; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; exact (Nat.lt_div_mul_add hWpos).le
      -- a half of the rows for `l`, a half for `u`
      have hl2 : 2 * (a * (2 ^ r * l)) ≤ n := by
        have h4 : W * l ≤ 2 * n := by
          simp only [l]; rw [Nat.mul_add, Nat.mul_one]
          have := Nat.mul_div_le n W; omega
        have h5 : W * l = 2 * (2 * (a * (2 ^ r * l))) := by rw [hWd]; ring
        omega
      have hu2 : 2 * (a * (2 ^ r * (u * K ^ r))) ≤ n := by
        have h4 : u * c E ≤ n := Nat.div_mul_le_self _ _
        have h5 : u * c E = 2 * (a * (2 ^ r * (u * K ^ r))) := by rw [hcE]; ring
        omega
      have hh : 2 ^ r * (u * K ^ r + l) ≤ q - k * a := by
        refine Nat.le_of_mul_le_mul_left (c := a) ?_ (by omega)
        have h5 : a * (2 ^ r * (u * K ^ r + l)) = a * (2 ^ r * (u * K ^ r)) + a * (2 ^ r * l) := by ring
        omega
      have hrl : 2 * (r * l) ≤ j := by
        have h4 : r * l ≤ 2 ^ r * l := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
        have h5 : 2 ^ r * l ≤ a * (2 ^ r * l) := Nat.le_mul_of_pos_left _ (by omega)
        have h6 : a * (2 * (2 ^ r * l)) ≤ a * (q - k * a) := by
          have : a * (2 * (2 ^ r * l)) = 2 * (a * (2 ^ r * l)) := by ring
          omega
        have h7 := Nat.le_of_mul_le_mul_left h6 (by omega)
        omega
      have h4 := share_batch (F := F) (b := (v + (s - (k + 1))) * N) hS hG hj hT (by omega) hr hpos (hs3 k hk)
        (W := W) (D' := E) hu hK (by omega) hKn hWl hrl hh
      rw [show (v + (s - (k + 1))) * N + N = (v + (s - k)) * N by rw [← Nat.succ_mul]; congr 1; omega] at h4
      rw [show k * a + a = (k + 1) * a by ring] at h4
      refine h4.trans ?_
      have hsh := share_nonneg G rw t F j ((k + 1) * a) ((v + (s - (k + 1))) * N)
      gcongr
      -- the loss
      rw [div_le_iff₀ (by positivity)]
      have h5 : 2 * n ≤ 4 * c E * u := by
        have h6 : n < c E * (u + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; exact Nat.lt_div_mul_add hcpos
        have h7 : c E * (u + 1) ≤ c E * (2 * u) := Nat.mul_le_mul_left _ (by omega)
        have h8 : c E * (2 * u) = 2 * (c E * u) := by ring
        have h9 : 4 * c E * u = 4 * (c E * u) := by ring
        omega
      have h6 : A * (2 * n) ^ a ≤ 2 ^ (C * (E + 2)) * u ^ a := by
        calc A * (2 * n) ^ a ≤ A * (4 * c E * u) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _)
          _ = A * (4 * c E) ^ a * u ^ a := by rw [mul_pow (4 * c E)]; ring
          _ ≤ _ := Nat.mul_le_mul_right _ (hloss E)
      exact_mod_cast h6)
    (by simpa using h2)
  have h4 : share G rw t F j 0 ((v + s) * N) ≤ 1 / 2 ^ (D * n) := by simpa using h3
  have h5 := share_start (G := G) (rw := rw) (t := t) (F := F) (j := j) ((v + s) * N)
  have hw : (0 : ℚ) < wt j := by exact_mod_cast wt_pos j
  have h6 : ((Bad G rw t F ∅ ((v + s) * N)).card : ℚ) * 2 ^ (D * n) ≤ wt j := by
    rw [h5]
    calc _ ≤ 1 / 2 ^ (D * n) * (wt j : ℚ) * 2 ^ (D * n) := by gcongr
      _ = _ := by field_simp
  exact_mod_cast h6

end Pancake.FT
