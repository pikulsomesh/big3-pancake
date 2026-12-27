import PancakeBounds.ScatterMany

/-!
# Pairs of stacks without short cycles

`scattered`: if almost all pancakes are moved to different places by different short words in `p` and `q`, the distance is below `(4/3 - δ) n + C`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset Equiv

theorem pow_half {K : ℕ} (hK : 0 < K) : (1 - 1 / K : ℚ) ^ K ≤ 1 / 2 := by
  have hK' : (0 : ℚ) < K := by exact_mod_cast hK
  have h1 : (1 : ℚ) / K ≤ 1 := by rw [div_le_one hK']; exact_mod_cast hK
  have h0 : (0 : ℚ) ≤ 1 / K := by positivity
  have h2 := one_add_mul_le_pow (a := (1 : ℚ) / K) (by linarith) K
  rw [mul_one_div_cancel hK'.ne'] at h2
  have h3 : ((1 - 1 / K : ℚ) * (1 + 1 / K)) ^ K ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [mul_pow] at h3
  have h4 : (0 : ℚ) ≤ (1 - 1 / K) ^ K := pow_nonneg (by linarith) _
  nlinarith

/-- the constants -/
theorem consts (A E : ℕ) (hA : 1 ≤ A) : ∃ (N₀ K m : ℕ) (ρ : ℚ), 0 < K ∧ 0 < ρ ∧ 1 / 2 ≤ sig K N₀ ∧ sig K N₀ ^ (3 * m) ≤ 1 / 64 ∧
    (E : ℚ) * ((N₀ + 1) / K) ≤ 1 ∧ ρ ≤ 4 / ((A * (2 * (3 * m + 12) + 1) : ℕ) + 1) - sig K N₀ ^ (3 * m) * (N₀ / K) / 3
      - N₀ * (25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K))) - 3 * (1 / K) := by
  obtain ⟨k, hk, hk2⟩ : ∃ k : ℕ, 32 * A ≤ 4 ^ k ∧ 2 ≤ k := ⟨32 * A, by
    refine (Nat.lt_pow_self (by norm_num : 1 < 4)).le, by omega⟩
  set Γ : ℕ := A * (6 * k + 26) with hΓ
  have hΓ1 : 1 ≤ Γ := Nat.mul_pos hA (by omega)
  have hΓ2 : Γ ≤ 8 ^ k := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : (8 : ℕ) ^ k = 4 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [h2]
    calc Γ ≤ A * (32 * 2 ^ k) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 * A * 2 ^ k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = 3 * Γ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N₀ := by omega
  obtain ⟨K', hK', hK2, hK3⟩ : ∃ K' : ℕ, 25 * (N₀ + 1) ^ 2 * Γ ≤ K' ∧ 2 ≤ K' ∧ 2 * E ≤ K' :=
    ⟨25 * (N₀ + 1) ^ 2 * Γ + 2 + 2 * E, by omega, by omega, by omega⟩
  have hK0 : 0 < N₀ * K' := Nat.mul_pos hN1 (by omega)
  have qN : (1 : ℚ) ≤ N₀ := by exact_mod_cast hN1
  have qK : (2 : ℚ) ≤ K' := by exact_mod_cast hK2
  have qΓ : (1 : ℚ) ≤ Γ := by exact_mod_cast hΓ1
  have eK : ((N₀ * K' : ℕ) : ℚ) = N₀ * K' := by push_cast; rfl
  have e1 : (N₀ : ℚ) / (N₀ * K' : ℕ) = 1 / K' := by rw [eK]; field_simp
  have hle : (1 : ℚ) / (N₀ * K' : ℕ) ≤ 1 := by rw [div_le_one (by exact_mod_cast hK0)]; exact_mod_cast hK0
  have hμ : sig (N₀ * K') N₀ ^ (3 * (k * K')) ≤ 1 / 8 ^ k := by
    unfold sig
    rw [← pow_mul, show N₀ * (3 * (k * K')) = (N₀ * K') * (3 * k) by ring, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (by linarith) _) (pow_half hK0) _).trans (le_of_eq ?_)
    rw [pow_mul, one_div_pow, one_div_pow]; norm_num
  refine ⟨N₀, N₀ * K', k * K', 1 / (Γ * K'), hK0, by positivity, ?_, hμ.trans ?_, ?_, ?_⟩
  · have h1 := one_add_mul_le_pow (a := -((1 : ℚ) / (N₀ * K' : ℕ))) (by linarith) N₀
    have h2 : (N₀ : ℚ) * -(1 / (N₀ * K' : ℕ)) = -(1 / K') := by rw [← e1]; ring
    rw [h2] at h1
    have h3 : (1 : ℚ) / K' ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) qK
    unfold sig
    rw [sub_eq_add_neg]; linarith
  · have : (64 : ℚ) ≤ 8 ^ k := by
      calc (64 : ℚ) = 8 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk2
    exact one_div_le_one_div_of_le (by norm_num) this
  · rw [eK, mul_div_assoc', div_le_one (by positivity)]
    have qE : (2 : ℚ) * E ≤ K' := by exact_mod_cast hK3
    have : (0 : ℚ) ≤ E := Nat.cast_nonneg _
    nlinarith
  · -- the four terms, all as multiples of `1 / K'`
    have hK'0 : (0 : ℚ) < K' := by linarith
    have hΓ0 : (0 : ℚ) < Γ := by linarith
    have t1 : 4 * (1 / (Γ * K') : ℚ) ≤ 4 / ((A * (2 * (3 * (k * K') + 12) + 1) : ℕ) + 1) := by
      rw [← mul_div_assoc, mul_one]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have : A * (2 * (3 * (k * K') + 12) + 1) + 1 ≤ Γ * K' := by
        rw [hΓ]
        have h1 : 1 ≤ A * K' := Nat.mul_pos hA (by omega)
        have h2 : A * 1 ≤ A * K' := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      exact_mod_cast this
    have t2 : sig (N₀ * K') N₀ ^ (3 * (k * K')) * (N₀ / (N₀ * K' : ℕ)) / 3 ≤ 1 / (Γ * K') := by
      have h1 : (1 : ℚ) / 8 ^ k ≤ 1 / Γ := one_div_le_one_div_of_le hΓ0 (by exact_mod_cast hΓ2)
      have h2 := mul_le_mul_of_nonneg_right (hμ.trans h1) (show (0 : ℚ) ≤ 1 / K' by positivity)
      rw [e1]
      have h3 : (1 : ℚ) / Γ * (1 / K') = 1 / (Γ * K') := by rw [one_div_mul_one_div]
      have h4 : (0 : ℚ) < 1 / (Γ * K') := by positivity
      rw [h3] at h2; linarith
    have t3 : (N₀ : ℚ) * (25 * (N₀ + 1) ^ 2 * (1 / (N₀ * K' : ℕ) * (1 / (N₀ * K' : ℕ)))) ≤ 1 / (Γ * K') := by
      have h1 : (N₀ : ℚ) * (25 * (N₀ + 1) ^ 2 * (1 / (N₀ * K' : ℕ) * (1 / (N₀ * K' : ℕ)))) = 25 * (N₀ + 1) ^ 2 / (N₀ * K' * K') := by
        rw [eK]; field_simp
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 25 * ((N₀ : ℚ) + 1) ^ 2 * Γ ≤ K' := by exact_mod_cast hK'
      have h3 : (25 * ((N₀ : ℚ) + 1) ^ 2 * Γ) * K' ≤ K' * K' := mul_le_mul_of_nonneg_right h2 hK'0.le
      have h4 : (K' : ℚ) * K' ≤ N₀ * (K' * K') := by nlinarith [mul_pos hK'0 hK'0]
      nlinarith
    have t4 : (3 : ℚ) * (1 / (N₀ * K' : ℕ)) = 1 / (Γ * K') := by
      rw [eK, hN₀]; push_cast; field_simp
    linarith

theorem low_card (n : ℕ) (P : Stack (Fin n)) (hP : Full P) : {a : Fin n | ¬ ((∃ b, Below P b a) ∧ 3 ≤ a.val ∧ a.val + 3 < n)}.ncard ≤ 7 := by
  classical
  have h1 : {a : Fin n | ¬ ((∃ b, Below P b a) ∧ 3 ≤ a.val ∧ a.val + 3 < n)} ⊆
      {a | ¬ ∃ b, Below P b a} ∪ {a : Fin n | a.val < 3 ∨ n ≤ a.val + 3} := by
    intro a h
    simp only [Set.mem_ofPred_eq, Set.mem_union] at *
    by_cases h' : ∃ b, Below P b a
    · right; by_contra h2; exact h ⟨h', by omega, by omega⟩
    · exact .inl h'
  have h2 : {a | ¬ ∃ b, Below P b a}.ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff]
    have key : ∀ a, (¬ ∃ b, Below P b a) → ∃ L, P.map Prod.fst = a :: L := by
      intro a h
      obtain ⟨A, B, e⟩ := List.append_of_mem (hP.2 a)
      rcases List.eq_nil_or_concat A with rfl | ⟨A, b, rfl⟩
      · exact ⟨B, e⟩
      · exact absurd ⟨b, A, B, by rw [e]; simp⟩ h
    intro a b ha hb
    obtain ⟨L, h3⟩ := key a ha
    obtain ⟨L', h4⟩ := key b hb
    exact (List.cons.inj (h3.symm.trans h4)).1
  have h3 : {a : Fin n | a.val < 3 ∨ n ≤ a.val + 3}.ncard ≤ 6 := by
    refine (card_rel (B := ((range 3 ∪ (range 3).image (fun i => n - 1 - i) : Finset ℕ) : Set ℕ)) (Set.toFinite _) (fun a i => a.val = i) ?_ ?_).trans ?_
    · intro a h
      refine ⟨a.val, ?_, rfl⟩
      rw [mem_coe, mem_union, mem_image]
      rcases h with h | h
      · exact .inl (mem_range.2 h)
      · exact .inr ⟨n - 1 - a.val, mem_range.2 (by omega), by have := a.2; omega⟩
    · intro a a' i _ _ h h'; exact Fin.ext (h.trans h'.symm)
    · rw [Set.ncard_coe_finset]
      refine (card_union_le _ _).trans ?_
      have := card_image_le (s := range 3) (f := fun i => n - 1 - i)
      rw [card_range] at *; omega
  exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans (by omega))

/-- **Few short cycles**, in the form of words. -/
theorem scattered : ∃ (ℓ : ℕ) (η δ C : ℚ), 0 < η ∧ 0 < δ ∧ ∀ (n : ℕ) (P : Stack (Fin n)) (p : Perm (Fin n)), Full P → (∀ x ∈ P, x.2 = true) → Suc P p →
    ({a | ¬ Fr p (finRotate n) ℓ a}.ncard : ℚ) ≤ η * n →
    ∃ (k : ℕ) (R : Stack (Fin n)), Turned ∅ (sorted n) R ∧ SReach k P R ∧ (k : ℚ) ≤ (4 / 3 - δ) * n + C := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 100 := ⟨_, rfl⟩
  have hN' : (N : ℚ) = 100 := by rw [hN]; norm_num
  obtain ⟨N₀, K, m, ρ, hK, hρ, h1, h2, h3, h4⟩ := consts (2 ^ (N + 1) * 2 ^ (N + 1)) (N * (2 ^ (N + 1) * 25)) (Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity)))
  obtain ⟨ℓ₀, C₀, hC₀, core⟩ := core (N + N₀) (ρ / 4) (by linarith)
  set L := ℓ₀ + (N + N₀ + 3 * m + 13) with hL
  set Δ : ℕ := 2 ^ (N + 1) * 2 ^ (N + 1) * (2 * (3 * m + 12) + 1) with hΔ
  -- the cost of a place that is not good
  set M : ℚ := 4 / ((Δ : ℕ) + 1) + N₀ / K + N₀ * (1 / K) with hM
  have hM0 : 0 ≤ M := by positivity
  set Λ : ℚ := M * 2 ^ (N + N₀ + 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  refine ⟨L, ρ / (4 * (Λ + 1)), ρ / 4, C₀ + 7 * Λ, by positivity, by linarith, ?_⟩
  intro n P p hP hpos hp hfr
  let Nice : Fin n → Prop := fun a => Fr p (finRotate n) L a ∧ ((∃ b, Below P b a) ∧ 3 ≤ a.val ∧ a.val + 3 < n)
  set b := {a | ¬ Nice a}.ncard with hb
  have hbad : (b : ℚ) ≤ ρ / (4 * (Λ + 1)) * n + 7 := by
    have h5 : {a | ¬ Nice a} ⊆ {a | ¬ Fr p (finRotate n) L a} ∪ {a : Fin n | ¬ ((∃ b, Below P b a) ∧ 3 ≤ a.val ∧ a.val + 3 < n)} := by
      intro a h
      by_cases h' : Fr p (finRotate n) L a
      · exact .inr fun h2 => h ⟨h', h2⟩
      · exact .inl h'
    have h6 := (Set.ncard_le_ncard h5 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h7 := low_card n P hP
    have h8 : (b : ℚ) ≤ {a | ¬ Fr p (finRotate n) L a}.ncard + 7 := by exact_mod_cast h6.trans (Nat.add_le_add_left h7 _)
    linarith
  have hW : (4 : ℚ) ≤ (N : ℚ) / 10 - 5 - (N : ℚ) * (2 ^ (N + 1) * (25 * (((N₀ : ℚ) + 1) / K))) := by
    have e : (N : ℚ) * (2 ^ (N + 1) * (25 * (((N₀ : ℚ) + 1) / K))) = ((N * (2 ^ (N + 1) * 25) : ℕ) : ℚ) * ((N₀ + 1) / K) := by
      rw [Nat.cast_mul N, Nat.cast_mul _ 25, Nat.cast_pow]; push_cast; ring
    rw [e]
    have : (4 : ℚ) = (N : ℚ) / 10 - 5 - 1 := by rw [hN']; norm_num
    linarith
  obtain ⟨ι, _, z, bs, F, nice, hv⟩ := pick (p := p) (q := finRotate n) (Nice := Nice) (N := N) (N₀ := N₀) (m := m) (L := L) hK rot_tr (fun a h => h.1)
    (by omega) h1 h2 (2 ^ (N + N₀ + 1) * b) (good_card Nice (N + N₀)) (W := 4) (by norm_num) hW
  obtain ⟨k, R, r1, r2, r3⟩ := core n P p ι z bs hP hpos hp ⟨F.size, fun i y hy => (F.free i y hy).mono (by omega), F.sep⟩ fun i y hy => (nice i y hy).2
  refine ⟨k, R, r1, r2, r3.trans ?_⟩
  rw [Fintype.card_fin] at hv
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have h5 := mul_le_mul_of_nonneg_right h4 hn
  have h6 : M * ((2 ^ (N + N₀ + 1) * b : ℕ) : ℚ) = Λ * b := by rw [hΛ]; push_cast; ring
  have h7 : Λ * b ≤ ρ / 4 * n + 7 * Λ := by
    have h8 := mul_le_mul_of_nonneg_left hbad hΛ0
    have h9 : Λ * (ρ / (4 * (Λ + 1)) * n) ≤ ρ / 4 * n := by
      have : Λ * (ρ / (4 * (Λ + 1))) ≤ ρ / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      calc _ = Λ * (ρ / (4 * (Λ + 1))) * n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this hn
    linarith
  generalize ((2 ^ (N + N₀ + 1) * b : ℕ) : ℚ) = G at *
  rw [hM] at h6
  have e1 : ((n : ℚ) - G) * 4 / ((Δ : ℕ) + 1) = n * (4 / ((Δ : ℕ) + 1)) - G * (4 / ((Δ : ℕ) + 1)) := by ring
  rw [e1] at hv
  have hρn : 0 ≤ ρ * n := mul_nonneg hρ.le hn
  linarith

end Pancake.FT.Scat
