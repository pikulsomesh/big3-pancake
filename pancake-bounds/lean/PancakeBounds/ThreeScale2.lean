import PancakeBounds.ThreeScale

/-!
# The counting part: one scale, the count
-/

namespace Pancake.Three
open Finset Classical

theorem cnt_or (Z : Finset ℤ) (P Q R : ℤ → Prop) (h : ∀ x ∈ Z, P x → Q x ∨ R x) : cnt Z P ≤ cnt Z Q + cnt Z R := by
  unfold cnt
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  rcases h x h1 h2 with h3 | h3
  · exact mem_union_left _ (mem_filter.2 ⟨h1, h3⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨h1, h3⟩)

theorem cnt_sub {Z Z' : Finset ℤ} {P Q : ℤ → Prop} (f : ℤ → ℤ) (h : ∀ x ∈ Z, P x → f x ∈ Z' ∧ Q (f x)) (hf : ∀ x ∈ Z, P x → ∀ y ∈ Z, P y → f x = f y → x = y) :
    cnt Z P ≤ cnt Z' Q := by
  unfold cnt
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_filter.2 (h x h1 h2))
  · intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
    obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hy)
    exact hf x h1 h2 y h3 h4 hxy

set_option maxHeartbeats 1000000 in
/-- **One scale**: nearly all letters in `V` give a fixed share of places. -/
theorem one_scale : ∃ k μ₀ b₀ C : ℕ, 0 < k ∧ 0 < μ₀ ∧ 0 < b₀ ∧ 0 < C ∧ ∀ {n H G L D μ : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop}
    {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop} {V : ℤ → Prop} {l : ℕ}, Rules n H p top Gd Gd₂ Dp → Good n H G L p top V → 0 < l → L = 3 * l → D = k * L →
    (μ₀ : ℤ) ≤ μ → H = D * μ → 4 * H ≤ n → (b₀ : ℤ) * cnt (Ico 0 n) (fun x => ¬ V x) ≤ n →
    ∃ φ, n ≤ C * cnt (Ico 0 n) (fun a => Place H p Gd Gd₂ Dp φ (2 * D) a) := by
  obtain ⟨K, hK0, hK⟩ := zone_sub
  have hC4 : 0 < C₄ := by unfold C₄; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * K * C₄ := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨16 * M, 24 * M, 8 * M * (1 + 3 * (16 * M) * K), 8 * M * 3 ^ (1 + 3 * 6 ^ 50), by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro n H G L D μ p top Gd Gd₂ Dp V l hR hV hl hL hD hμ hH hn hb
  obtain ⟨k, hk⟩ : ∃ k, k = 16 * M := ⟨_, rfl⟩
  rw [← hk] at hD hb
  have hL0 : 0 < L := by omega
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  have hD0 : 0 < D := by rw [hD]; positivity
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM0
  have hμ' : 24 * (M : ℤ) ≤ μ := by exact_mod_cast hμ
  have hμ0 : 0 < μ := by omega
  have hH0 : 0 < H := by rw [hH]; positivity
  have hn0 : 0 ≤ n := by omega
  have hR' : Rules n H p top (Loc H p Gd) Gd₂ Dp := hR.loc
  set P : ℤ → Prop := fun a => ∃ χ, Place H p (Loc H p Gd) Gd₂ Dp χ (2 * D) a with hP
  have main : n ≤ 8 * M * cnt (Ico 0 n) P := by
    by_contra hcon
    push Not at hcon
    refine blocks_false K hK0 hK hR' hV hl hL (k := k) (by omega) hD (by omega) hH hn0 ?_
    simp only [ncnt]
    set Bad : ℤ → Prop := fun i => ∃ j : ℕ, j < k ∧ l ≤ K * cnt (Ico (D * i + L * j) (D * i + L * j + L)) (fun y => ¬ V y) with hBad
    set Q : ℤ → Prop := fun x => PB (Loc H p Gd) Gd₂ Dp V D L μ k (x / D) ∧ 1 ≤ x / D % μ ∧ x / D % μ + 3 ≤ μ with hQ
    have m0 := fun x : ℤ => Int.emod_nonneg (x / D) hμ0.ne'
    have m1 := fun x : ℤ => Int.emod_lt_of_pos (x / D) hμ0
    have m2 := fun x : ℤ => Int.emod_nonneg (x / L) hk0.ne'
    have m3 := fun x : ℤ => Int.emod_lt_of_pos (x / L) hk0
    -- the kinds of exceptional letters
    have c1 := cnt_or (Ico 0 n) (fun x => ¬ (V x ∧ (1 ≤ x / D % μ ∧ x / D % μ + 3 ≤ μ ∧ ¬ Bad (x / D) ∧ ¬ PB (Loc H p Gd) Gd₂ Dp V D L μ k (x / D)) ∧
      0 < x / L % k ∧ x / L % k + 1 < k)) (fun x => ¬ V x) (fun x => x / D % μ = 0 ∨ x / D % μ = μ - 2 ∨ x / D % μ = μ - 1 ∨ Bad (x / D) ∨ Q x ∨
        x / L % k = 0 ∨ x / L % k = k - 1) (fun x _ hx => by
      by_contra h
      push Not at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      have := m0 x; have := m1 x; have := m2 x; have := m3 x
      have a1 : 1 ≤ x / D % μ := by omega
      have a2 : x / D % μ + 3 ≤ μ := by omega
      exact hx ⟨h1, ⟨a1, a2, h5, fun h => h6 ⟨h, a1, a2⟩⟩, by omega, by omega⟩)
    have c2 := cnt_or (Ico 0 n) (fun x => x / D % μ = 0 ∨ x / D % μ = μ - 2 ∨ x / D % μ = μ - 1 ∨ Bad (x / D) ∨ Q x ∨ x / L % k = 0 ∨ x / L % k = k - 1)
      _ _ (fun x _ hx => hx)
    have c3 := cnt_or (Ico 0 n) (fun x => x / D % μ = μ - 2 ∨ x / D % μ = μ - 1 ∨ Bad (x / D) ∨ Q x ∨ x / L % k = 0 ∨ x / L % k = k - 1)
      _ _ (fun x _ hx => hx)
    have c4 := cnt_or (Ico 0 n) (fun x => x / D % μ = μ - 1 ∨ Bad (x / D) ∨ Q x ∨ x / L % k = 0 ∨ x / L % k = k - 1) _ _ (fun x _ hx => hx)
    have c5 := cnt_or (Ico 0 n) (fun x => Bad (x / D) ∨ Q x ∨ x / L % k = 0 ∨ x / L % k = k - 1) _ _ (fun x _ hx => hx)
    have c6 := cnt_or (Ico 0 n) (fun x => Q x ∨ x / L % k = 0 ∨ x / L % k = k - 1) _ _ (fun x _ hx => hx)
    have c7 := cnt_or (Ico 0 n) (fun x => x / L % k = 0 ∨ x / L % k = k - 1) _ _ (fun x _ hx => hx)
    have d1 := cnt_mod n D μ 0 hD0 hμ0 hn0
    have d2 := cnt_mod n D μ (μ - 2) hD0 hμ0 hn0
    have d3 := cnt_mod n D μ (μ - 1) hD0 hμ0 hn0
    have d4 := cnt_mod n L k 0 hL0 hk0 hn0
    have d5 := cnt_mod n L k (k - 1) hL0 hk0 hn0
    have d6 := bad_blocks n D hD0 hn0 Bad (fun y => ¬ V y) K l (by
      rintro i ⟨j, hj, hj'⟩
      refine hj'.trans (Nat.mul_le_mul_left K ?_)
      rw [ncnt]
      refine cnt_sub id (fun y h1 h2 => ?_) (fun x _ _ y _ _ h => h)
      rw [mem_Ico] at h1
      exact ⟨mem_Ico.2 ((div_block hD0).1 (block_of hL0 hD hj h1.1 h1.2)), h2⟩)
    have d7 : cnt (Ico 0 n) Q ≤ cnt (Ico 0 n) P := by
      refine cnt_sub (fun x => 2 * (D * (x / D)) - x) ?_ ?_
      · rintro x h1 ⟨h2, h3, h4⟩
        have h1 := mem_Ico.1 h1
        have h5 := (div_block hD0).1 (rfl : x / D = x / D)
        have h6 : 1 ≤ x / D := by
          have h7 := Int.ediv_nonneg h1.1 hD0.le
          by_contra h8
          have h9 : x / D = 0 := by omega
          rw [h9, Int.zero_emod] at h3; omega
        have h7 : D ≤ D * (x / D) := by nlinarith
        obtain ⟨χ, h8⟩ := pb_place hV hL0 hD hD0 hH h2 h3 h4 (t := x - D * (x / D)) (by linarith) (by linarith)
        refine ⟨mem_Ico.2 ⟨?_, ?_⟩, χ, ?_⟩
        · change 0 ≤ 2 * (D * (x / D)) - x; linarith
        · change 2 * (D * (x / D)) - x < n; linarith
        · convert h8 using 1; ring
      · intro x _ _ y _ _ hxy
        change 2 * (D * (x / D)) - x = 2 * (D * (y / D)) - y at hxy
        have a1 := (div_block hD0).1 (rfl : x / D = x / D)
        have a2 := (div_block hD0).1 (rfl : y / D = y / D)
        have a3 : x / D = y / D := by
          rcases lt_trichotomy (x / D) (y / D) with h | h | h
          · have : D * (x / D + 1) ≤ D * (y / D) := mul_le_mul_of_nonneg_left h hD0.le
            linarith
          · exact h
          · have : D * (y / D + 1) ≤ D * (x / D) := mul_le_mul_of_nonneg_left h hD0.le
            linarith
        rw [a3] at hxy; linarith
    simp only [ncnt] at d1 d2 d3 d4 d5 d6
    have d6' : (cnt (Ico 0 n) (fun x => Bad (x / D)) : ℤ) ≤ D + 3 * k * (K * cnt (Ico 0 n) (fun x => ¬ V x)) := by
      have hl' : (0 : ℤ) < l := by exact_mod_cast hl
      refine le_of_mul_le_mul_left (d6.trans (le_of_eq ?_)) hl'
      rw [hD, hL]; ring
    have e1 : 24 * (M : ℤ) * (n / μ) ≤ n :=
      (mul_le_mul_of_nonneg_right hμ' (Int.ediv_nonneg hn0 hμ0.le)).trans (Int.mul_ediv_self_le hμ0.ne')
    have e2 : 16 * (M : ℤ) * (n / k) ≤ n := by
      have h := Int.mul_ediv_self_le (x := n) hk0.ne'
      have h1 : (k : ℤ) = 16 * M := by rw [hk]; push_cast; ring
      rwa [← h1]
    have e3 : 24 * (M * D) ≤ H := by
      rw [hH]
      have := mul_le_mul_of_nonneg_left hμ' hD0.le
      linarith
    have e4 : L ≤ D := by rw [hD]; nlinarith [(by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℤ) ≤ k)]
    have e5 : (M : ℤ) * L ≤ M * D := mul_le_mul_of_nonneg_left e4 (by omega)
    have e6 : L ≤ M * L := by nlinarith
    have hM' : (M : ℤ) = 3 * K * C₄ := by rw [hM]; push_cast; ring
    push_cast at hb
    obtain ⟨b, hb'⟩ : ∃ b : ℤ, b = cnt (Ico 0 n) (fun x => ¬ V x) := ⟨_, rfl⟩
    rw [← hb'] at hb d6'
    have cc : (cnt (Ico 0 n) (fun x => ¬ (V x ∧ (1 ≤ x / D % μ ∧ x / D % μ + 3 ≤ μ ∧ ¬ Bad (x / D) ∧ ¬ PB (Loc H p Gd) Gd₂ Dp V D L μ k (x / D)) ∧
      0 < x / L % k ∧ x / L % k + 1 < k)) : ℤ) ≤ b + 3 * (n / μ + D) + (D + 3 * k * (K * b)) + cnt (Ico 0 n) P + 2 * (n / k + L) := by
      omega
    have h1 := mul_le_mul_of_nonneg_left cc (by omega : (0 : ℤ) ≤ 8 * M)
    change 3 * (K : ℤ) * (C₄ * cnt (Ico 0 n) (fun x => ¬ (V x ∧ (1 ≤ x / D % μ ∧ x / D % μ + 3 ≤ μ ∧ ¬ Bad (x / D) ∧ ¬ PB (Loc H p Gd) Gd₂ Dp V D L μ k (x / D)) ∧
      0 < x / L % k ∧ x / L % k + 1 < k))) + L ≤ n
    rw [← mul_assoc, ← hM']
    have h2 : 8 * (M : ℤ) * (b + 3 * (n / μ + D) + (D + 3 * k * (K * b)) + cnt (Ico 0 n) P + 2 * (n / k + L)) =
      8 * M * (1 + 3 * k * K) * b + 24 * M * (n / μ) + 32 * (M * D) + 8 * M * cnt (Ico 0 n) P + 16 * M * (n / k) + 16 * (M * L) := by ring
    rw [h2] at h1
    linarith
  -- the phases
  have h1 : ∀ a, ∃ (χ : ℤ → ZMod 3) (T : Finset ℤ), P a → #T ≤ 1 + 3 * 6 ^ 50 ∧ ∀ φ : ℤ → ZMod 3, (∀ j ∈ T, φ j = χ j) → Place H p Gd Gd₂ Dp φ (2 * D) a := by
    intro a
    by_cases ha : P a
    · obtain ⟨χ, hχ⟩ := ha
      obtain ⟨T, h2, h3⟩ := place_few hχ
      exact ⟨χ, T, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨fun _ => 0, ∅, fun h => absurd h ha⟩
  choose χ T hT using h1
  obtain ⟨φ, hφ⟩ := avg ({a ∈ Ico 0 n | P a}) T χ (1 + 3 * 6 ^ 50) (fun a ha => (hT a (mem_filter.1 ha).2).1)
  refine ⟨φ, ?_⟩
  have h2 : #{a ∈ ({a ∈ Ico 0 n | P a} : Finset ℤ) | ∀ j ∈ T a, φ j = χ a j} ≤ cnt (Ico 0 n) (fun a => Place H p Gd Gd₂ Dp φ (2 * D) a) := by
    unfold cnt
    refine card_le_card fun a ha => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 ha
    obtain ⟨h5, h6⟩ := mem_filter.1 h3
    exact mem_filter.2 ⟨h5, (hT a h6).2 φ h4⟩
  simp only [ncnt (Ico 0 n)] at hφ
  obtain ⟨E, hE⟩ : ∃ E, E = 1 + 3 * 6 ^ 50 := ⟨_, rfl⟩
  rw [← hE] at hφ ⊢
  have h3 : cnt (Ico 0 n) P ≤ 3 ^ E * cnt (Ico 0 n) (fun a => Place H p Gd Gd₂ Dp φ (2 * D) a) := by
    have h4 := hφ.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h2) (by positivity))
    exact_mod_cast h4
  have h5 : ((8 * M * cnt (Ico 0 n) P : ℕ) : ℤ) ≤ ((8 * M * 3 ^ E * cnt (Ico 0 n) (fun a => Place H p Gd Gd₂ Dp φ (2 * D) a) : ℕ) : ℤ) :=
    Nat.cast_le.2 (by rw [mul_assoc (8 * M)]; exact Nat.mul_le_mul_left _ h3)
  rw [Nat.cast_mul, Nat.cast_mul (8 * M * 3 ^ E)] at h5
  refine le_trans ?_ h5
  push_cast
  exact main
end Pancake.Three
