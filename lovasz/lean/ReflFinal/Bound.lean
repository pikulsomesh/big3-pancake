import ReflFinal.Classes
import ReflChain.Count

/-! The number `L` of solutions against `m`, if every positive pure number is at least `T`. -/

namespace ReflFinal

open ReflEv (kinds)
open Finset

/-- What the count gives. -/
def Cnt (T L m : ℕ) : Prop := ∃ (τ : ℕ) (c : ℕ) (R : Finset ℕ) (N : ℕ → ℕ), 0 < τ ∧ 2 ∣ τ ∧ c < τ ∧ R.card ≤ 2 ^ kinds τ ∧
  (∀ r ∈ R, r < τ ∧ 2 ∣ r ∧ τ ∣ r * (r + c) ∧ N r * up τ T r ≤ m) ∧ 2 ∣ c ∧ L = ∑ r ∈ R, N r

lemma up_ge {τ T r g : ℕ} (τ0 : 0 < τ) (k : ℕ) (hk : g = τ * (k + 1)) (h : τ * k < T + r) : g ≤ up τ T r := by
  rw [hk]
  refine Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le τ0).2 ?_)
  have : (k + 1) * τ = τ * k + τ := by rw [Nat.succ_mul, mul_comm]
  omega

/-- All classes with one bound. -/
lemma one_level {τ T L m g : ℕ} {R : Finset ℕ} {N : ℕ → ℕ} (h : ∀ r ∈ R, N r * up τ T r ≤ m)
    (hg : ∀ r, g ≤ up τ T r) (hL : L = ∑ r ∈ R, N r) : L * g ≤ R.card * m := by
  rw [hL, sum_mul, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun r hr => (Nat.mul_le_mul_left _ (hg r)).trans (h r hr)

/-- Few classes with the difference `g`, all others with `2 g`. -/
lemma two_level {τ T L m g c K A : ℕ} {R : Finset ℕ} {N : ℕ → ℕ} (τ0 : 0 < τ) (k : ℕ) (hg : g = τ * (k + 1))
    (kT : τ * k < T) (h : ∀ r ∈ R, r < τ ∧ 2 ∣ r ∧ τ ∣ r * (r + c) ∧ N r * up τ T r ≤ m) (hK : R.card ≤ K)
    (hg2 : g ≤ τ * (k + 2) ∧ 2 * g ≤ τ * (k + 2)) (h2 : 2 ∣ τ) (hc : c < τ) (h2c : 2 ∣ c)
    (hA : ∀ c' < τ / 2, ((range ((g - T) / 2 + 1)).filter fun r => τ ∣ 2 * r * (2 * r + 2 * c')).card ≤ A)
    (hL : L = ∑ r ∈ R, N r) : L * (2 * g) ≤ (K + A) * m := by
  have h3 : ∀ r ∈ R, N r * (2 * g) ≤ (1 + if T + r ≤ g then 1 else 0) * m := by
    intro r hr
    obtain ⟨-, -, -, h4⟩ := h r hr
    by_cases h5 : T + r ≤ g
    · rw [ite_eq_left h5]
      have h6 := (Nat.mul_le_mul_left (N r) (up_ge (T := T) (r := r) τ0 k hg (by omega))).trans h4
      calc N r * (2 * g) = 2 * (N r * g) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h6
    · rw [ite_eq_right h5, add_zero, one_mul]
      exact (Nat.mul_le_mul_left (N r) (hg2.2.trans (up_ge (T := T) (r := r) τ0 (k + 1) rfl (by omega)))).trans h4
  obtain ⟨c', rfl⟩ := h2c
  have h7 : (R.filter fun r => T + r ≤ g).card ≤ A := by
    refine le_trans ?_ (hA c' (by omega))
    refine card_le_card_of_injOn (fun r => r / 2) (fun r hr => ?_) fun r hr r' hr' e => ?_
    · obtain ⟨h8, h9⟩ := mem_filter.1 (mem_coe.1 hr)
      obtain ⟨-, a2, a3, -⟩ := h r h8
      obtain ⟨y, rfl⟩ := a2
      refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (?_ : 2 * y / 2 < _), ?_⟩)
      · omega
      · have e : 2 * y / 2 = y := by omega
        change τ ∣ 2 * (2 * y / 2) * (2 * (2 * y / 2) + 2 * c')
        rw [e]; exact a3
    · have a1 := (h r (mem_filter.1 (mem_coe.1 hr)).1).2.1
      have a2 := (h r' (mem_filter.1 (mem_coe.1 hr')).1).2.1
      change r / 2 = r' / 2 at e
      omega
  rw [hL, sum_mul]
  refine (sum_le_sum h3).trans ?_
  rw [← sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one]
  exact Nat.add_le_add hK h7

lemma kinds_four : ∀ τ < 780, 420 ≤ τ → kinds τ = 4 → τ = 420 ∨ τ = 660 := by decide +kernel

lemma kinds_three : ∀ τ < 168, 2 ∣ τ → 3 ≤ kinds τ → τ ∈ ({60, 84, 120, 132, 140, 156} : Finset ℕ) := by decide +kernel

/-- the residues `r ≤ g - T` of classes modulo `g`, for one constant `2c` -/
def few (g T A : ℕ) : Prop :=
  ∀ c' < g / 2, ((range ((g - T) / 2 + 1)).filter fun r => g ∣ 2 * r * (2 * r + 2 * c')).card ≤ A

instance (g T A : ℕ) : Decidable (few g T A) := by unfold few; infer_instance

lemma few.mono {g T T' A : ℕ} (hA : few g T A) (h : T ≤ T') : few g T' A :=
  fun c' h1 => (card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega)))).trans (hA c' h1)

/-- The classes modulo `τ` fit: their difference is large, or few of them have the difference `τ`. -/
def Fit (C T K τ : ℕ) : Prop :=
  (∃ k, τ * k < T ∧ C * K ≤ τ * (k + 1)) ∨ (T ≤ τ ∧ ∃ A, few τ T A ∧ (K + A) * C ≤ 2 * τ)

/-- **The bound**, from a check for each `τ < K C` with `2 ^ kinds τ = K`. -/
lemma general {T L m : ℕ} (C : ℕ) (T0 : 0 < T) (hC : C ≤ 48) (h : Cnt T L m)
    (h3 : ∀ τ < 8 * C, 2 ∣ τ → 3 ≤ kinds τ → T < 8 * C → Fit C T 8 τ)
    (hT : 4 * C ≤ T)
    (h4 : ∀ τ, τ = 420 ∨ τ = 660 → T < 16 * C → τ < 16 * C → Fit C T 16 τ) :
    C * L ≤ m := by
  obtain ⟨τ, c, R, N, τ0, τ2, hc, hR, h1, h2, hL⟩ := h
  have hup : ∀ r, max T τ ≤ up τ T r := fun r => by
    have := le_up (T := T) (r := r) τ0
    refine max_le (by omega) ?_
    unfold up
    exact Nat.le_mul_of_pos_right _ (Nat.div_pos (by omega) τ0)
  have key := one_level (fun r hr => (h1 r hr).2.2.2) hup hL
  have m1 := le_max_left T τ
  have m2 := le_max_right T τ
  have fin : C * 2 ^ kinds τ ≤ max T τ → C * L ≤ m := fun h3 => by
    have h4 : 0 < max T τ := by omega
    refine Nat.le_of_mul_le_mul_right (c := max T τ) ?_ h4
    calc C * L * max T τ = C * (L * max T τ) := by ring
      _ ≤ C * (2 ^ kinds τ * m) := Nat.mul_le_mul_left _ (key.trans (Nat.mul_le_mul_right _ hR))
      _ = C * 2 ^ kinds τ * m := by ring
      _ ≤ max T τ * m := Nat.mul_le_mul_right _ h3
      _ = m * max T τ := by ring
  have two : ∀ K, 2 ^ kinds τ = K → Fit C T K τ → C * L ≤ m := by
    rintro K hK (⟨k, h5, h6⟩ | ⟨h5, A, h6, h7⟩) <;> rw [hK] at hR
    · have h7 := one_level (g := τ * (k + 1)) (fun r hr => (h1 r hr).2.2.2)
        (fun r => up_ge τ0 k rfl (by omega)) hL
      refine Nat.le_of_mul_le_mul_right (c := τ * (k + 1)) ?_ (by positivity)
      calc C * L * (τ * (k + 1)) = C * (L * (τ * (k + 1))) := by ring
        _ ≤ C * (K * m) := Nat.mul_le_mul_left _ (h7.trans (Nat.mul_le_mul_right _ hR))
        _ = C * K * m := by ring
        _ ≤ τ * (k + 1) * m := Nat.mul_le_mul_right _ h6
        _ = m * (τ * (k + 1)) := by ring
    have h8 := two_level (T := T) (g := τ) τ0 0 (by omega) (by omega) h1 hR (by omega) τ2 hc h2 h6 hL
    refine Nat.le_of_mul_le_mul_right (c := 2 * τ) ?_ (by omega)
    calc C * L * (2 * τ) = C * (L * (2 * τ)) := by ring
      _ ≤ C * ((K + A) * m) := Nat.mul_le_mul_left _ h8
      _ = (K + A) * C * m := by ring
      _ ≤ 2 * τ * m := Nat.mul_le_mul_right _ h7
      _ = m * (2 * τ) := by ring
  rcases ReflChain.kinds_core τ0 with h5 | ⟨h5, h6⟩ | h5
  · by_cases h6 : 8 * C ≤ max T τ
    · refine fin (le_trans ?_ h6)
      have := Nat.mul_le_mul_left C (Nat.pow_le_pow_right two_pos h5 : 2 ^ kinds τ ≤ 2 ^ 3)
      omega
    by_cases h7 : kinds τ = 3
    · exact two 8 (by rw [h7]; rfl) (h3 τ (by omega) τ2 h7.ge (by omega))
    · refine fin (le_trans ?_ m1)
      have := Nat.mul_le_mul_left C (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ kinds τ ≤ 2 ^ 2)
      omega
  · by_cases h7 : 16 * C ≤ max T τ
    · refine fin (le_trans ?_ h7)
      rw [h5]; omega
    · exact two 16 (by rw [h5]; rfl) (h4 τ (kinds_four τ (by omega) h6 h5) (by omega) (by omega))
  · refine fin (le_trans ?_ m2)
    exact (Nat.mul_le_mul_right _ (by omega)).trans h5

/-- `T ≥ 339`. -/
theorem bound_40 {T L m : ℕ} (h : Cnt T L m) (hT : 339 ≤ T) : 40 * L ≤ m := by
  refine general 40 (by omega) (by norm_num) h (fun _ _ _ _ _ => by omega) (by omega) ?_
  rintro τ (rfl | rfl) h1 h2
  · by_cases h3 : T ≤ 420
    · exact Or.inr ⟨h3, 5, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩
  · omega

/-- `T ≥ 379`. -/
theorem bound_44 {T L m : ℕ} (h : Cnt T L m) (hT : 379 ≤ T) : 44 * L ≤ m := by
  refine general 44 (by omega) (by norm_num) h (fun _ _ _ _ _ => by omega) (by omega) ?_
  rintro τ (rfl | rfl) h1 h2
  · by_cases h3 : T ≤ 420
    · exact Or.inr ⟨h3, 3, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩
  · by_cases h3 : T ≤ 660
    · exact Or.inr ⟨h3, 13, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩

/-- `T ≥ 401`. -/
theorem bound_46 {T L m : ℕ} (h : Cnt T L m) (hT : 401 ≤ T) : 46 * L ≤ m := by
  refine general 46 (by omega) (by norm_num) h (fun _ _ _ _ _ => by omega) (by omega) ?_
  rintro τ (rfl | rfl) h1 h2
  · by_cases h3 : T ≤ 420
    · exact Or.inr ⟨h3, 2, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩
  · by_cases h3 : T ≤ 660
    · exact Or.inr ⟨h3, 12, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩

/-- `T ≥ 419`. -/
theorem bound_48 {T L m : ℕ} (h : Cnt T L m) (hT : 419 ≤ T) : 48 * L ≤ m := by
  refine general 48 (by omega) (by norm_num) h (fun _ _ _ _ _ => by omega) (by omega) ?_
  rintro τ (rfl | rfl) h1 h2
  · by_cases h3 : T ≤ 420
    · exact Or.inr ⟨h3, 1, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩
  · by_cases h3 : T ≤ 660
    · exact Or.inr ⟨h3, 11, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩

/-- `T ≥ 256`. -/
theorem bound_32 {T L m : ℕ} (h : Cnt T L m) (hT : 256 ≤ T) : 32 * L ≤ m := by
  refine general 32 (by omega) (by norm_num) h (fun _ _ _ _ _ => by omega) (by omega) ?_
  rintro τ (rfl | rfl) h1 h2
  · by_cases h3 : T ≤ 420
    · exact Or.inr ⟨h3, 10, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩
  · omega

/-- `T ≥ 121`. -/
theorem bound_21 {T L m : ℕ} (h : Cnt T L m) (hT : 121 ≤ T) : 21 * L ≤ m := by
  refine general 21 (by omega) (by norm_num) h (fun τ h1 h2 h3 h4 => ?_) (by omega) (fun _ h _ _ => by omega)
  have h5 := kinds_three τ h1 h2 h3
  simp only [mem_insert, mem_singleton] at h5
  have two : τ * 2 < T ∨ T ≤ τ * 2 := lt_or_ge _ _
  rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨2, by omega, by norm_num⟩
  · exact Or.inl ⟨1, by omega, by norm_num⟩
  · exact Or.inl ⟨1, by omega, by norm_num⟩
  · by_cases h3 : T ≤ 132
    · exact Or.inr ⟨h3, 4, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩
  · by_cases h3 : T ≤ 140
    · exact Or.inr ⟨h3, 5, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩
  · by_cases h3 : T ≤ 156
    · exact Or.inr ⟨h3, 6, few.mono (by decide +kernel) hT, by norm_num⟩
    · exact Or.inl ⟨1, by omega, by norm_num⟩

end ReflFinal
