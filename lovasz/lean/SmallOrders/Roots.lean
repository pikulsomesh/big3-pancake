import NoShort.Central
import HardCase.Mirrors

/-! Signs of roots, for any strength of the infinite edges.

This repeats `NoShort/Tits.lean` with one change: the number `2 cos (π / n)` for a pair of generators is
replaced by a number `c i j` for which the values `cheb (c i j) k` are `≥ 0` for `k` up to the order of the
product. If the order is infinite, which is written as `n i j = 0`, all `k` count, and any
`c i j ≥ 2` is allowed. -/

namespace SmallOrders

open HardCase (cheb)
open NoShort

/-- The setting: `s i` are the generators, `n i j` the order of `s i * s j` (0 if infinite), `ρ` the action,
`α i` the roots, `ε` the parity. -/
structure Cox {Δ V : Type*} [Group Δ] [AddCommGroup V] [Module ℝ V] (s : Fin 3 → Δ)
    (n : Fin 3 → Fin 3 → ℕ) (c : Fin 3 → Fin 3 → ℝ) (ρ : Δ →* Module.End ℝ V) (α : Fin 3 → V)
    (ε : Δ →* ℤˣ) : Prop where
  sq : ∀ i, s i * s i = 1
  gen : ∀ g, ∃ L : List (Fin 3), (L.map s).prod = g
  rel : ∀ i j, i ≠ j → (s i * s j) ^ n i j = 1
  neg : ∀ i, ρ (s i) (α i) = - α i
  act : ∀ i j, i ≠ j → ρ (s i) (α j) = α j + c i j • α i
  symm : ∀ i j, n i j = n j i
  symm' : ∀ i j, c i j = c j i
  coef : ∀ i j, i ≠ j → ∀ k, (n i j = 0 ∨ k ≤ n i j) → 0 ≤ cheb (c i j) k
  par : ∀ i, ε (s i) = -1

namespace Cox
variable {Δ V : Type*} [Group Δ] [AddCommGroup V] [Module ℝ V] {s : Fin 3 → Δ}
    {n : Fin 3 → Fin 3 → ℕ} {c : Fin 3 → Fin 3 → ℝ} {ρ : Δ →* Module.End ℝ V} {α : Fin 3 → V} {ε : Δ →* ℤˣ}

local notation "len" => NoShort.Cox.len
local notation "Pos" => NoShort.Cox.Pos
local notation "alt" => NoShort.Cox.alt
open NoShort.Cox (len_le len_s len_one alt_two alt_succ pos_α)

variable (X : Cox s n c ρ α ε)
include X

lemma len_spec (g : Δ) : ∃ L : List (Fin 3), (L.map s).prod = g ∧ L.length = len s g :=
  Nat.sInf_mem (s := {k | ∃ L : List (Fin 3), (L.map s).prod = g ∧ L.length = k})
    (by obtain ⟨L, hL⟩ := X.gen g; exact ⟨_, L, hL, rfl⟩)

lemma len_mul (g g' : Δ) : len s (g * g') ≤ len s g + len s g' := by
  obtain ⟨L, h1, h2⟩ := X.len_spec g
  obtain ⟨L', h1', h2'⟩ := X.len_spec g'
  have := len_le (s := s) (L ++ L')
  rwa [List.map_append, List.prod_append, h1, h1', List.length_append, h2, h2'] at this


lemma len_par (g : Δ) : ε g = (-1) ^ len s g := by
  obtain ⟨L, h1, h2⟩ := X.len_spec g
  rw [← h2, ← h1]
  clear h1 h2
  induction L with
  | nil => simp
  | cons i L ih => simp [X.par, ih, pow_succ]

lemma len_step (g : Δ) (i : Fin 3) : len s (g * s i) = len s g + 1 ∨ len s (g * s i) + 1 = len s g := by
  have h1 := X.len_mul g (s i)
  have h2 := X.len_mul (g * s i) (s i)
  rw [mul_assoc, X.sq, mul_one] at h2
  have h3 := len_s (s := s) i
  have h4 : len s (g * s i) ≠ len s g := fun h => by
    have h5 := X.len_par (g * s i)
    rw [map_mul, X.par, X.len_par g, h] at h5
    have : (-1 : ℤˣ) = 1 := mul_left_cancel (h5.trans (mul_one _).symm)
    exact absurd this (by decide)
  omega

lemma descent {g : Δ} (hg : g ≠ 1) : ∃ i, len s (g * s i) + 1 = len s g := by
  obtain ⟨L, h1, h2⟩ := X.len_spec g
  rcases List.eq_nil_or_concat L with rfl | ⟨L', i, rfl⟩
  · exact absurd h1.symm (by simpa using hg)
  · refine ⟨i, ?_⟩
    have h3 : g * s i = (L'.map s).prod := by
      rw [← h1]; simp [mul_assoc, X.sq]
    have h4 := len_le (s := s) L'
    rw [← h3] at h4
    simp at h2
    have := X.len_step g i
    omega

lemma len_alt {i j : Fin 3} (hij : i ≠ j) (k : ℕ) (hk : k ≤ 2 * n i j) :
    len s (alt s i j k) ≤ 2 * n i j - k := by
  induction hk using Nat.decreasingInduction with
  | self => rw [alt_two, X.rel i j hij, len_one]; omega
  | of_succ k hk ih =>
    have h1 : alt s i j k = s (if k % 2 = 0 then j else i) * alt s i j (k + 1) := by
      rw [NoShort.Cox.alt, ← mul_assoc, X.sq, one_mul]
    rw [h1]
    have := X.len_mul (s (if k % 2 = 0 then j else i)) (alt s i j (k + 1))
    have := len_s (s := s) (if k % 2 = 0 then j else i)
    omega

lemma alt_root {i j : Fin 3} (hij : i ≠ j) (k : ℕ) : ρ (alt s i j k) (α i) =
    if k % 2 = 0 then cheb (c i j) (k + 1) • α i + cheb (c i j) k • α j
    else cheb (c i j) k • α i + cheb (c i j) (k + 1) • α j := by
  have step : ∀ k : ℕ, cheb (c i j) (k + 1 + 1) = c i j * cheb (c i j) (k + 1) - cheb (c i j) k := fun _ => rfl
  induction k with
  | zero => simp [NoShort.Cox.alt, cheb]
  | succ k ih =>
    have e : ρ (alt s i j (k + 1)) (α i) =
        ρ (s (if k % 2 = 0 then j else i)) (ρ (alt s i j k) (α i)) := by
      rw [NoShort.Cox.alt, map_mul]; rfl
    rw [e, ih]
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_pos h, if_neg (by omega)]
      rw [map_add, map_smul, map_smul, X.neg, X.act j i hij.symm, X.symm' j i, step]
      module
    · rw [if_neg h, if_neg h, if_pos (by omega)]
      rw [map_add, map_smul, map_smul, X.neg, X.act i j hij, step]
      module

/-- **Tits' theorem.** -/
theorem pos (w : Δ) (i : Fin 3) (h : len s w < len s (w * s i)) : Pos α (ρ w (α i)) := by
  induction hl : len s w using Nat.strong_induction_on generalizing w i with
  | _ N ih =>
  subst hl
  by_cases hw : w = 1
  · subst hw; rw [map_one]; exact pos_α i
  obtain ⟨j, hj⟩ := X.descent hw
  have hij : i ≠ j := by rintro rfl; omega
  -- peel off letters `j, i, j, …`
  let r : ℕ → Fin 3 := fun k => if k % 2 = 0 then j else i
  let v : ℕ → Δ := fun k => w * (alt s i j k)⁻¹
  have hv0 : v 0 = w := by simp [v, NoShort.Cox.alt]
  have hv : ∀ k, v (k + 1) = v k * s (r k) := fun k => by
    simp only [v, NoShort.Cox.alt, r]
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (X.sq _), mul_assoc]
  have hv' : ∀ k, v (k + 1) * s (r k) = v k := fun k => by rw [hv, mul_assoc, X.sq, mul_one]
  have hvw : ∀ k, w = v k * alt s i j k := fun k => by simp [v]
  have hex : ∃ k, len s (v k) + k ≠ len s w := ⟨len s w + 1, by omega⟩
  classical
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, 1 ≤ k ∧ (∀ k' ≤ k, len s (v k') + k' = len s w) ∧
      len s (v (k + 1)) + (k + 1) ≠ len s w := by
    have h1 := Nat.find_spec hex
    have h2 : ∀ k' < Nat.find hex, len s (v k') + k' = len s w := fun k' hk' => by
      simpa using Nat.find_min hex hk'
    have h3 : 2 ≤ Nat.find hex := by
      by_contra h4
      have : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
      rcases this with h5 | h5
      · rw [h5, hv0] at h1; exact h1 rfl
      · rw [h5, show v 1 = v 0 * s (r 0) from hv 0, hv0] at h1; exact h1 hj
    refine ⟨Nat.find hex - 1, by omega, fun k' hk' => h2 k' (by omega), ?_⟩
    rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
  have hkn : n i j = 0 ∨ k + 1 ≤ n i j := by
    by_contra h4
    push Not at h4
    have h40 := h4.1
    have h5 := hk2 (n i j) (by omega)
    have h6 : w * s i = v (n i j) * alt s j i (n i j + 1) := by
      rw [alt_succ, ← mul_assoc, ← hvw]
    have h7 := X.len_mul (v (n i j)) (alt s j i (n i j + 1))
    have h8 := X.len_alt hij.symm (n i j + 1) (by rw [X.symm j i]; omega)
    rw [X.symm j i] at h8
    rw [← h6] at h7
    omega
  have a1 : len s (v k) < len s (v k * s (r k)) := by
    have h4 := X.len_step (v k) (r k)
    have h5 := hk2 k le_rfl
    rw [← hv] at h4 ⊢
    omega
  have a2 : len s (v k) < len s (v k * s (r (k - 1))) := by
    have h4 := hv' (k - 1)
    rw [show k - 1 + 1 = k by omega] at h4
    rw [h4]
    have h5 := hk2 k le_rfl
    have h6 := hk2 (k - 1) (by omega)
    omega
  have a3 : len s (v k) < len s w := by have := hk2 k le_rfl; omega
  have b1 := ih _ a3 (v k) (r k) a1 rfl
  have b2 := ih _ a3 (v k) (r (k - 1)) a2 rfl
  have hij2 : Pos α (ρ (v k) (α i)) ∧ Pos α (ρ (v k) (α j)) := by
    simp only [r] at b1 b2
    by_cases h4 : k % 2 = 0
    · rw [if_pos h4] at b1; rw [if_neg (by omega)] at b2; exact ⟨b2, b1⟩
    · rw [if_neg h4] at b1; rw [if_pos (by omega)] at b2; exact ⟨b1, b2⟩
  have h4 : ρ w (α i) = ρ (v k) (ρ (alt s i j k) (α i)) := by
    nth_rewrite 1 [hvw k]; rw [map_mul]; rfl
  have s1 := X.coef i j hij k (by omega)
  have s2 := X.coef i j hij (k + 1) hkn
  rw [h4, X.alt_root hij]
  split_ifs
  · rw [map_add, map_smul, map_smul]; exact (hij2.1.smul s2).add (hij2.2.smul s1)
  · rw [map_add, map_smul, map_smul]; exact (hij2.1.smul s1).add (hij2.2.smul s2)

/-- Every root is positive or negative. -/
theorem pos_or_neg (w : Δ) (i : Fin 3) : Pos α (ρ w (α i)) ∨ Pos α (- ρ w (α i)) := by
  rcases X.len_step w i with h | h
  · exact Or.inl (X.pos w i (by omega))
  · right
    have := X.pos (w * s i) i (by rw [mul_assoc, X.sq, mul_one]; omega)
    rwa [map_mul, Module.End.mul_apply, X.neg, map_neg] at this

/-- An element that keeps the simple roots positive is 1. -/
theorem eq_one (hα : LinearIndependent ℝ α) (w : Δ) (h : ∀ i, Pos α (ρ w (α i))) : w = 1 := by
  by_contra hw
  obtain ⟨i, hi⟩ := X.descent hw
  obtain ⟨x, hx, h1⟩ := h i
  have h2 := X.pos (w * s i) i (by rw [mul_assoc, X.sq, mul_one]; omega)
  rw [map_mul, Module.End.mul_apply, X.neg, map_neg] at h2
  obtain ⟨y, hy, h2⟩ := h2
  have h3 : ∑ j, (x j + y j) • α j = 0 := by
    simp only [add_smul, Finset.sum_add_distrib]; rw [← h1, ← h2, add_neg_cancel]
  have h4 := Fintype.linearIndependent_iff.1 hα _ h3
  have h5 : ρ w (α i) = 0 := by
    rw [h1]; refine Finset.sum_eq_zero fun j _ => ?_
    rw [show x j = 0 by linarith [h4 j, hx j, hy j], zero_smul]
  have h6 : α i = 0 := by
    have : ρ w⁻¹ (ρ w (α i)) = α i := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [← this, h5, map_zero]
  exact hα.ne_zero i h6

end Cox
end SmallOrders
