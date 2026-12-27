import PancakeBounds.RestartRandom

/-!
# Counting for the random schedule, with one more condition

The proof is that of `Restart.exists_colour`.
-/

namespace Pancake.FT.Scat
open Finset Pancake.FT.Restart
variable {L : Type*} [Fintype L] [DecidableEq L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Restart.exists_colour` with one more function `Ψ` whose mean over the cuts is small for all classes. -/
theorem exists_colour' {m₀ m₁ K : ℕ} (hK : 0 < K) (hm : 0 < m₁) (b n R : ℚ) (hb : 0 ≤ b) (lk : ι → Finset L)
    (hlk : ∀ i, ((lk i).card : ℚ) ≤ b) (PL : Finset L) (hPL : (PL.card : ℚ) ≤ n) (hι : (Fintype.card ι : ℚ) ≤ n)
    (hR : 0 ≤ R) (conn : Set ι → (L → Fin K) → ι → ι → Prop)
    (h : ∀ W i, ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ conn W g i i') ≤ R * Fintype.card (L → Fin K))
    (Ψ : (ι → Fin (m₀ + m₁)) → (L → Fin K) → ℚ) (e₀ : ℚ) (hΨ : ∀ f, ∑ g, Ψ f g ≤ n * e₀ * Fintype.card (L → Fin K)) :
    ∃ (f : ι → Fin (m₀ + m₁)) (g : L → Fin K), ({i | Bad m₀ lk conn f g i}.ncard : ℚ) +
      {l | l ∈ PL ∧ (g l).val = 0}.ncard + Ψ f g ≤ n * ((m₁ : ℚ) / (m₀ + m₁) + (b + 1) / K + m₀ * R / m₁ ^ 2 + e₀) := by
  classical
  set Φ : ℚ := ((Fintype.card (ι → Fin (m₀ + m₁)) : ℕ) : ℚ) with hΦ
  set Γ : ℚ := ((Fintype.card (L → Fin K) : ℕ) : ℚ) with hΓ
  have hK0 : (0 : ℚ) < K := by exact_mod_cast hK
  have hm0 : (0 : ℚ) < m₁ := by exact_mod_cast hm
  have hmm : (0 : ℚ) < (m₀ : ℚ) + m₁ := by positivity
  have hΦ0 : 0 ≤ Φ := Nat.cast_nonneg _
  have hΓ0 : 0 ≤ Γ := Nat.cast_nonneg _
  have cm : ∀ l : L, ∑ g : L → Fin K, ind ((g l).val = 0) = Γ / K := fun l => by
    rw [eq_div_iff hK0.ne', mul_comm]; exact cut_mean hK l
  -- one operation
  have one : ∀ i, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ind (Bad m₀ lk conn f g i) ≤
      Φ * Γ * ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2) := by
    intro i
    have a1 : ∑ f : ι → Fin (m₀ + m₁), ∑ _g : L → Fin K, ind (m₀ ≤ (f i).val) = Φ * Γ * (m₁ / (m₀ + m₁)) := by
      have := late_mean (m₀ := m₀) (m₁ := m₁) i
      push_cast at this
      have e : ∑ f : ι → Fin (m₀ + m₁), ind (m₀ ≤ (f i).val) = Φ * (m₁ / (m₀ + m₁)) := by
        field_simp; linarith
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum, e, hΓ]; ring
    have a2 : ∑ _f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ind (∃ l ∈ lk i, (g l).val = 0) ≤ Φ * Γ * (b / K) := by
      have e : ∑ g : L → Fin K, ind (∃ l ∈ lk i, (g l).val = 0) ≤ Γ * (b / K) := by
        refine (sum_le_sum fun g _ => ind_ex _ _).trans ?_
        rw [sum_comm, sum_congr rfl fun l _ => cm l]
        simp only [sum_const, nsmul_eq_mul]
        have : ((lk i).card : ℚ) * (Γ / K) ≤ b * (Γ / K) := mul_le_mul_of_nonneg_right (hlk i) (by positivity)
        calc _ ≤ _ := this
          _ = _ := by ring
      simp only [sum_const, card_univ, nsmul_eq_mul]
      calc _ ≤ Φ * (Γ * (b / K)) := mul_le_mul_of_nonneg_left e hΦ0
        _ = _ := by ring
    have a3 : ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K,
        ind ((f i).val < m₀ ∧ ∃ i', i' ≠ i ∧ f i' = f i ∧ conn {k | f k < f i} g i i') ≤
        Φ * Γ * (m₀ * R / m₁ ^ 2) := by
      -- fix the class
      have b1 : ∀ (f : ι → Fin (m₀ + m₁)) (g : L → Fin K),
          ind ((f i).val < m₀ ∧ ∃ i', i' ≠ i ∧ f i' = f i ∧ conn {k | f k < f i} g i i') ≤
          ∑ j : Fin m₀, ∑ i', ind (i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧ f i' = Fin.castAdd m₁ j ∧
            conn {k | f k < Fin.castAdd m₁ j} g i i') := by
        intro f g
        refine le_trans (ind_mono ?_) ((ind_ex univ fun j : Fin m₀ => ∃ i' ∈ univ, i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧
          f i' = Fin.castAdd m₁ j ∧ conn {k | f k < Fin.castAdd m₁ j} g i i').trans
            (sum_le_sum fun j _ => ind_ex univ _))
        rintro ⟨h1, i', h2, h3, h4⟩
        have e : f i = Fin.castAdd m₁ ⟨(f i).val, h1⟩ := Fin.ext rfl
        exact ⟨⟨(f i).val, h1⟩, mem_univ _, i', mem_univ _, h2, e, h3.trans e, by rwa [← e]⟩
      have b2 : ∀ j : Fin m₀, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧
          f i' = Fin.castAdd m₁ j ∧ conn {k | f k < Fin.castAdd m₁ j} g i i') ≤ Φ * Γ * R / m₁ ^ 2 := by
        intro j
        rw [le_div_iff₀ (by positivity), mul_comm]
        have c1 : ∀ (g : L → Fin K) (i' : ι), (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin (m₀ + m₁),
            ind (i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧ f i' = Fin.castAdd m₁ j ∧
              conn {k | f k < Fin.castAdd m₁ j} g i i') ≤
            ∑ f : ι → Fin (m₀ + m₁), ind (i' ≠ i ∧ conn {k | f k < Fin.castAdd m₁ j} g i i') := by
          intro g i'
          by_cases hi : i' = i
          · simp [hi, ind_neg]
          · have := pair_mean (Fin.castAdd m₁ j) m₁ (by simp) (fun W => conn W g i i') hi
            simpa [hi] using this
        calc (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧
              f i' = Fin.castAdd m₁ j ∧ conn {k | f k < Fin.castAdd m₁ j} g i i')
            = ∑ g : L → Fin K, ∑ i', (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin (m₀ + m₁), ind (i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧
              f i' = Fin.castAdd m₁ j ∧ conn {k | f k < Fin.castAdd m₁ j} g i i') := by
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun g _ => ?_
              rw [sum_comm, mul_sum]
          _ ≤ ∑ g : L → Fin K, ∑ i', ∑ f : ι → Fin (m₀ + m₁),
                ind (i' ≠ i ∧ conn {k | f k < Fin.castAdd m₁ j} g i i') :=
              sum_le_sum fun g _ => sum_le_sum fun i' _ => c1 g i'
          _ = ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i',
                ind (i' ≠ i ∧ conn {k | f k < Fin.castAdd m₁ j} g i i') := by
              rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
              rw [sum_comm]
              conv_rhs => rw [sum_comm]
              refine sum_congr rfl fun g _ => ?_
              rw [sum_comm]
          _ ≤ ∑ _f : ι → Fin (m₀ + m₁), R * Γ := sum_le_sum fun f _ => h _ i
          _ = Φ * Γ * R := by rw [sum_const, card_univ, nsmul_eq_mul, ← hΦ]; ring
      calc _ ≤ ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ j : Fin m₀, ∑ i', ind (i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧
            f i' = Fin.castAdd m₁ j ∧ conn {k | f k < Fin.castAdd m₁ j} g i i') :=
            sum_le_sum fun f _ => sum_le_sum fun g _ => b1 f g
        _ = ∑ j : Fin m₀, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ f i = Fin.castAdd m₁ j ∧
            f i' = Fin.castAdd m₁ j ∧ conn {k | f k < Fin.castAdd m₁ j} g i i') := by
            rw [sum_comm (s := (univ : Finset (Fin m₀)))]
            refine sum_congr rfl fun f _ => ?_
            rw [sum_comm]
        _ ≤ ∑ _j : Fin m₀, Φ * Γ * R / m₁ ^ 2 := sum_le_sum fun j _ => b2 j
        _ = _ := by simp; ring
    have b0 : ∀ (f : ι → Fin (m₀ + m₁)) (g : L → Fin K), ind (Bad m₀ lk conn f g i) ≤ ind (m₀ ≤ (f i).val) +
        ind (∃ l ∈ lk i, (g l).val = 0) +
        ind ((f i).val < m₀ ∧ ∃ i', i' ≠ i ∧ f i' = f i ∧ conn {k | f k < f i} g i i') := by
      intro f g
      refine le_trans (ind_mono ?_) ((ind_or _ _).trans (add_le_add_left (ind_or _ _) _))
      rintro (h1 | h1 | h1)
      · exact .inl (.inl h1)
      · exact .inl (.inr h1)
      · by_cases h2 : m₀ ≤ (f i).val
        · exact .inl (.inl h2)
        · exact .inr ⟨by omega, h1⟩
    calc _ ≤ _ := sum_le_sum fun f _ => sum_le_sum fun g _ => b0 f g
      _ = _ := by simp only [sum_add_distrib]
      _ ≤ _ := add_le_add (add_le_add a1.le a2) a3
      _ = _ := by ring
  have hne : (univ : Finset ((ι → Fin (m₀ + m₁)) × (L → Fin K))).Nonempty :=
    ⟨(fun _ => ⟨m₀, by omega⟩, fun _ => ⟨0, hK⟩), mem_univ _⟩
  obtain ⟨⟨f, g⟩, -, hfg⟩ := exists_le_of_sum_le (s := univ)
    (f := fun z : (ι → Fin (m₀ + m₁)) × (L → Fin K) => ∑ i, ind (Bad m₀ lk conn z.1 z.2 i) +
      ∑ l ∈ PL, ind ((z.2 l).val = 0) + Ψ z.1 z.2)
    (g := fun _ => n * ((m₁ : ℚ) / (m₀ + m₁) + (b + 1) / K + m₀ * R / m₁ ^ 2 + e₀)) hne (by
      rw [sum_add_distrib, sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have e1 : ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i, ind (Bad m₀ lk conn f g i) ≤
          n * (Φ * Γ * ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2)) := by
        calc _ = ∑ i, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ind (Bad m₀ lk conn f g i) := by
              rw [sum_comm (s := (univ : Finset ι))]
              exact sum_congr rfl fun f _ => sum_comm
          _ ≤ ∑ _i : ι, Φ * Γ * ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2) := sum_le_sum fun i _ => one i
          _ = Fintype.card ι * (Φ * Γ * ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2)) := by simp
          _ ≤ _ := by
              exact mul_le_mul_of_nonneg_right hι (by positivity)
      have e2 : ∑ _f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ l ∈ PL, ind ((g l).val = 0) ≤
          n * (Φ * Γ * (1 / K)) := by
        rw [sum_congr rfl fun f _ => sum_comm]
        rw [sum_congr rfl fun f _ => sum_congr rfl fun l _ => cm l]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        have : (PL.card : ℚ) * (Φ * Γ * (1 / K)) ≤ n * (Φ * Γ * (1 / K)) :=
          mul_le_mul_of_nonneg_right hPL (by positivity)
        calc _ = _ := by rw [hΦ]; ring
          _ ≤ _ := this
      have e3 : ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, Ψ f g ≤ Φ * (n * e₀ * Γ) := by
        refine (sum_le_sum fun f _ => hΨ f).trans ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
      refine (add_le_add (add_le_add e1 e2) e3).trans (le_of_eq ?_)
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      rw [← hΦ, ← hΓ]; ring)
  refine ⟨f, g, le_trans (le_of_eq ?_) hfg⟩
  congr 1
  congr 1
  · rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext i; simp
  · rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext i; simp

end Pancake.FT.Scat
