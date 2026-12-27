import PancakeBounds.ScatterThm

/-!
# The bound for a share of clear pancakes
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset Equiv

/-- a decreasing sequence of numbers of at most `n`, with last value at least `θ n`, is nearly constant at one step -/
theorem scale {θ ε : ℚ} (hθ : 0 < θ) (hε : 0 < ε) : ∃ J : ℕ, ∀ (n : ℕ) (f : ℕ → ℕ), Antitone f → f 0 ≤ n → θ * n ≤ f J →
    ∃ j < J, (f j : ℚ) ≤ (1 + ε) * f (j + 1) := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1 / θ) (show (1 : ℚ) < 1 + ε by linarith)
  rw [div_lt_iff₀ hθ] at hJ
  refine ⟨J + 1, fun n f hf h0 h1 => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by omega, ?_⟩
    rw [show f 0 = 0 by omega]; push_cast; positivity
  by_contra hc
  push Not at hc
  have key : ∀ j ≤ J, (1 + ε) ^ j * f j ≤ f 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      refine le_trans ?_ (ih (by omega))
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc j (by omega)).le (by positivity)
  have h2 := key J le_rfl
  have h3 : (f (J + 1) : ℚ) ≤ f J := by exact_mod_cast hf (Nat.le_succ J)
  have h4 : (0 : ℚ) < (1 + ε) ^ J := by positivity
  have h5 := mul_le_mul_of_nonneg_left (h1.trans h3) h4.le
  have h6 : (f 0 : ℚ) ≤ n := by exact_mod_cast h0
  have h7 : (0 : ℚ) < n := by exact_mod_cast hn
  nlinarith

section
variable {α : Type} {p q : Perm α}

theorem lf_pow (i : ℕ) (a : α) : lf p q ((gP * gQ) ^ i) a = ((p * q) ^ i) a := by rw [map_pow, map_mul, lf_P, lf_Q]
theorem norm_pow (i : ℕ) : ((gP * gQ) ^ i).norm ≤ 2 * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := FreeGroup.norm_mul_le ((gP * gQ) ^ i) (gP * gQ)
    have h2 := FreeGroup.norm_mul_le gP gQ
    have h3 : gP.norm = 1 := FreeGroup.norm_of _
    have h4 : gQ.norm = 1 := FreeGroup.norm_of _
    rw [pow_succ]; omega
end

/-- **A share of the places is free.** -/
theorem share {θ : ℚ} (hθ : 0 < θ) : ∃ (R : ℕ) (δ C : ℚ), 0 < δ ∧ ∀ (n : ℕ) (P : Stack (Fin n)) (p : Perm (Fin n)), Full P → (∀ x ∈ P, x.2 = true) → Suc P p →
    θ * n ≤ (Sg p (finRotate n) (Nc P) R).ncard →
    ∃ (k : ℕ) (T : Stack (Fin n)), Turned ∅ (sorted n) T ∧ SReach k P T ∧ (k : ℚ) ≤ (4 / 3 - δ) * n + C := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 100 := ⟨_, rfl⟩
  have hN' : (N : ℚ) = 100 := by rw [hN]; norm_num
  obtain ⟨N₀, K, m, ρ, hK, hρ, h1, h2, h3, h4⟩ := consts (2 ^ (N + 1) * 2 ^ (N + 1)) (N * (2 ^ (N + 1) * 25)) (Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity)))
  have hW : (4 : ℚ) ≤ (N : ℚ) / 10 - 5 - (N : ℚ) * (2 ^ (N + 1) * (25 * (((N₀ : ℚ) + 1) / K))) := by
    have e : (N : ℚ) * (2 ^ (N + 1) * (25 * (((N₀ : ℚ) + 1) / K))) = ((N * (2 ^ (N + 1) * 25) : ℕ) : ℚ) * ((N₀ + 1) / K) := by
      rw [Nat.cast_mul N, Nat.cast_mul _ 25, Nat.cast_pow]; push_cast; ring
    rw [e]
    have : (4 : ℚ) = (N : ℚ) / 10 - 5 - 1 := by rw [hN']; norm_num
    linarith
  have hK1 : 1 < K := by
    have qK : (0 : ℚ) < K := by exact_mod_cast hK
    rw [mul_div_assoc', div_le_one qK] at h3
    have e1 : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
    have e2 : 2 ≤ N * (2 ^ (N + 1) * 25) := by
      have := Nat.mul_le_mul (show 1 ≤ N by omega) (Nat.mul_le_mul_right 25 e1); omega
    have e3 : (N * (2 ^ (N + 1) * 25)) * (N₀ + 1) ≤ K := by exact_mod_cast h3
    have e4 := Nat.mul_le_mul e2 (show 1 ≤ N₀ + 1 by omega)
    omega
  obtain ⟨ℓ₀, C₀, hC₀, core⟩ := core (N + N₀) (θ * ρ / 4) (by positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = ℓ₀ + (N + N₀ + 3 * m + 13) := ⟨_, rfl⟩
  set Δ : ℕ := 2 ^ (N + 1) * 2 ^ (N + 1) * (2 * (3 * m + 12) + 1) with hΔ
  set M : ℚ := N₀ / K + N₀ * (25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K))) + 3 * (1 / K) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨J, hJ⟩ := scale hθ (show 0 < ρ / (2 * (M + 1)) by positivity)
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, R₀ = 2 * (L + L * (L + 1)) + 4 * (N + N₀) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 4 * N₀ + 6 * m + 4 * N := ⟨_, rfl⟩
  refine ⟨R₀ + J * (2 * s), θ * ρ / 4, C₀, by positivity, ?_⟩
  intro n P p hP hpos hp hsh
  set q := finRotate n with hq
  obtain ⟨j, hjJ, hj⟩ := hJ n (fun j => (Sg p q (Nc P) (R₀ + j * (2 * s))).ncard)
    (fun a b hab => Set.ncard_le_ncard (Sg.anti (Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _)) (Set.toFinite _))
    ((Set.ncard_le_card _).trans_eq (Nat.card_fin n)) hsh
  have hj1 : j * (2 * s) + 2 * s = (j + 1) * (2 * s) := by ring
  set A₀ := Sg p q (Nc P) (R₀ + j * (2 * s)) with hA₀
  set A₁ := Sg p q (Nc P) (R₀ + j * (2 * s) + s) with hA₁
  set A₂ := Sg p q (Nc P) (R₀ + (j + 1) * (2 * s)) with hA₂
  have h21 : A₂ ⊆ A₁ := Sg.anti (by omega)
  have h01 : A₁ ⊆ A₀ := Sg.anti (by omega)
  let Nice : Fin n → Prop := fun a => Fr p q L a ∧ Nc P a
  obtain ⟨ι, _, z, bs, F, nice, hv⟩ := pick_in (p := p) (q := q) (Nice := Nice) (N := N) (N₀ := N₀) (m := m) (L := L) hK1 rot_tr (fun a h => h.1)
    (by omega) h1 h2 h21 (by
      intro a ha u hu
      have n1 := norm_W (u.map sg) (k := 1) (fun e he => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 he; exact (sg_abs b).le)
      rw [List.length_map] at n1
      have := Sg.move ha (gW (u.map sg)) (R' := 2 * (L + L * (L + 1))) (by omega)
      rw [lf_W] at this
      refine ⟨this.1.fr le_rfl, ?_⟩
      have := this.2 1 (by simp)
      rwa [map_one] at this) (by
      intro a ha i hi
      have := Sg.move ha ((gP * gQ) ^ i) (R' := R₀ + j * (2 * s)) (by have := norm_pow i; omega)
      rwa [lf_pow] at this) (h21.trans h01) (by
      rintro z hz u hu hu' d hd x ⟨i, hi, hx⟩
      have n1 := norm_QW d u (k := 1) (fun e he => (hu' e he).le)
      have n2 := norm_pow i
      have n3 := FreeGroup.norm_mul_le ((gP * gQ) ^ i)⁻¹ (gQ ^ d * gW u)
      rw [FreeGroup.norm_inv_eq] at n3
      have n4 : d.natAbs ≤ 3 * m := by rw [Int.abs_eq_natAbs] at hd; omega
      have := Sg.move hz (((gP * gQ) ^ i)⁻¹ * (gQ ^ d * gW u)) (R' := R₀ + j * (2 * s) + s) (by omega)
      rwa [map_mul, Perm.mul_apply, lf_QW, map_inv, ← hx, ← lf_pow, show ∀ (g : Perm (Fin n)) y, g⁻¹ (g y) = y from fun g y => Equiv.symm_apply_apply g y] at this)
    (W := 4) (by norm_num) hW
  obtain ⟨k, T, r1, r2, r3⟩ := core n P p ι z bs hP hpos hp ⟨F.size, fun i y hy => (F.free i y hy).mono (by omega), F.sep⟩ fun i y hy => (nice i y hy).2
  refine ⟨k, T, r1, r2, r3.trans ?_⟩
  have c1 : (A₁.ncard : ℚ) ≤ A₀.ncard := by exact_mod_cast Set.ncard_le_ncard h01 (Set.toFinite _)
  have c2 : ((A₀ \ A₂).ncard : ℚ) = A₀.ncard - A₂.ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset (h21.trans h01) (Set.toFinite _)
    rw [← this]; push_cast; ring
  have c3 : θ * n ≤ A₂.ncard := hsh.trans (by exact_mod_cast Set.ncard_le_ncard (Sg.anti (Nat.add_le_add_left (Nat.mul_le_mul_right _ hjJ) _)) (Set.toFinite _))
  rw [c2] at hv
  generalize (A₂.ncard : ℚ) = a₂ at *
  generalize (A₁.ncard : ℚ) = a₁ at *
  generalize (A₀.ncard : ℚ) = a₀ at *
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have ha₂ : 0 ≤ a₂ := (mul_nonneg hθ.le hn).trans c3
  set t₁ : ℚ := 4 / ((Δ : ℕ) + 1) with ht₁
  set t₂ : ℚ := sig K N₀ ^ (3 * m) * (N₀ / K) with ht₂
  set t₃ : ℚ := (N₀ : ℚ) / K with ht₃
  set t₄ : ℚ := 25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K)) with ht₄
  set t₅ : ℚ := (1 : ℚ) / K with ht₅
  have p3 : 0 ≤ t₃ := by positivity
  have p4 : 0 ≤ N₀ * t₄ := by positivity
  have p5 : 0 ≤ t₅ := by positivity
  have e1 : a₂ * 4 / ((Δ : ℕ) + 1) = a₂ * t₁ := by rw [ht₁]; ring
  have e2 : (N₀ : ℚ) * (a₁ * t₄) = a₁ * (N₀ * t₄) := by ring
  rw [e1, e2] at hv
  have i1 := mul_le_mul_of_nonneg_left h4 ha₂
  have i2 := mul_le_mul_of_nonneg_right c1 p4
  have i3 := mul_le_mul_of_nonneg_right c1 p5
  have i4 : (a₀ - a₂) * M ≤ a₂ * (ρ / 2) := by
    have q1 : a₀ - a₂ ≤ a₂ * (ρ / (2 * (M + 1))) := by linarith
    have q2 : ρ / (2 * (M + 1)) * M ≤ ρ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc _ ≤ a₂ * (ρ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right q1 hM0
      _ = a₂ * (ρ / (2 * (M + 1)) * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left q2 ha₂
  have i5 := mul_le_mul_of_nonneg_right c3 (show 0 ≤ ρ / 2 by linarith)
  rw [hM] at i4
  linarith

end Pancake.FT.Scat
