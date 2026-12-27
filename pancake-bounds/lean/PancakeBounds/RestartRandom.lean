import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Counting for the random schedule

`exists_colour`: classes for the operations and a few extra cuts can be chosen such that few operations are bad. All
probabilities are written as sums over all functions.
-/

namespace Pancake.FT.Restart
open Finset

/-- averaging over one value -/
theorem sum_update {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] (φ : (ι → A) → ℚ) (i : ι) :
    ∑ f, ∑ a, φ (Function.update f i a) = Fintype.card A * ∑ f, φ f := by
  classical
  rw [← Fintype.sum_prod_type']
  let σ : ((ι → A) × A) ≃ ((ι → A) × A) :=
    { toFun := fun z => (Function.update z.1 i z.2, z.1 i)
      invFun := fun z => (Function.update z.1 i z.2, z.1 i)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have := Equiv.sum_comp σ fun z : (ι → A) × A => φ z.1
  simp only [σ, Equiv.coe_fn_mk] at this
  rw [this, Fintype.sum_prod_type]
  simp [mul_sum]

noncomputable def ind (p : Prop) : ℚ := by classical exact if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · norm_num
  · exact le_rfl
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; simp [h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; simp [h]
theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (.inl hp)]; linarith [ind_nonneg q]
  · rw [ind_neg hp]; simpa using ind_mono (fun h : p ∨ q => h.resolve_left hp)
theorem ind_ex {β : Type*} (s : Finset β) (p : β → Prop) : ind (∃ b ∈ s, p b) ≤ ∑ b ∈ s, ind (p b) := by
  by_cases h : ∃ b ∈ s, p b
  · obtain ⟨b, hb, h1⟩ := h
    rw [ind_pos ⟨b, hb, h1⟩, ← ind_pos h1]
    exact single_le_sum (f := fun b => ind (p b)) (fun b _ => ind_nonneg _) hb
  · rw [ind_neg h]; exact sum_nonneg fun b _ => ind_nonneg _
theorem sum_ind {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p] :
    ∑ b ∈ s, ind (p b) = (s.filter p).card := by
  rw [card_filter]; push_cast
  exact sum_congr rfl fun b _ => by unfold ind; congr

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- the first `d` links are not cut: one step -/
theorem run_step {K : ℕ} (hK : 0 < K) (μ : ℕ → L) (d : ℕ) (h : ∀ q < d, μ q ≠ μ d) :
    K * ∑ g : L → Fin K, ind (∀ q < d + 1, (g (μ q)).val ≠ 0) + ∑ g : L → Fin K, ind (∀ q < d, (g (μ q)).val ≠ 0) =
      K * ∑ g : L → Fin K, ind (∀ q < d, (g (μ q)).val ≠ 0) := by
  have h1 := sum_update (fun g : L → Fin K => ind (∀ q < d + 1, (g (μ q)).val ≠ 0)) (μ d)
  rw [Fintype.card_fin] at h1
  rw [← h1, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have h2 : ∀ a : Fin K, ind (∀ q < d + 1, (Function.update g (μ d) a (μ q)).val ≠ 0) =
      ind (∀ q < d, (g (μ q)).val ≠ 0) * (1 - if a = ⟨0, hK⟩ then 1 else 0) := by
    intro a
    have h3 : (∀ q < d + 1, (Function.update g (μ d) a (μ q)).val ≠ 0) ↔ (∀ q < d, (g (μ q)).val ≠ 0) ∧ a ≠ ⟨0, hK⟩ := by
      constructor
      · intro h4
        refine ⟨fun q hq => ?_, fun h5 => ?_⟩
        · have := h4 q (by omega)
          rwa [Function.update_of_ne (h q hq)] at this
        · have := h4 d (by omega)
          rw [Function.update_self, h5] at this; exact this rfl
      · rintro ⟨h4, h5⟩ q hq
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h6 | rfl
        · rw [Function.update_of_ne (h q h6)]; exact h4 q h6
        · rw [Function.update_self]; exact fun h7 => h5 (Fin.ext h7)
    by_cases ha : a = ⟨0, hK⟩
    · rw [ind_neg fun h => (h3.1 h).2 ha]; simp [ha]
    · by_cases hb : ∀ q < d, (g (μ q)).val ≠ 0
      · rw [ind_pos (h3.2 ⟨hb, ha⟩), ind_pos hb]; simp [ha]
      · rw [ind_neg fun h => hb (h3.1 h).1, ind_neg hb]; simp
  rw [sum_congr rfl fun a _ => h2 a, ← mul_sum, sum_sub_distrib]
  simp; ring

/-- **The walk to the next extra cut has bounded mean length.** -/
theorem run_mean {K : ℕ} (hK : 0 < K) (μ : ℕ → L) (D : ℕ) (h : ∀ q < D, ∀ q' < D, μ q = μ q' → q = q') :
    ∑ g : L → Fin K, ∑ d ∈ range (D + 1), ind (∀ q < d, (g (μ q)).val ≠ 0) ≤ K * Fintype.card (L → Fin K) := by
  rw [sum_comm]
  set p : ℕ → ℚ := fun d => ∑ g : L → Fin K, ind (∀ q < d, (g (μ q)).val ≠ 0) with hp
  have key : ∀ D' ≤ D, ∑ d ∈ range D', p d + K * p D' = K * p 0 := by
    intro D'
    induction D' with
    | zero => simp
    | succ d ih =>
      intro hd
      have := ih (by omega)
      have h2 := run_step hK μ d fun q hq e => by have := h q (by omega) d (by omega) e; omega
      rw [sum_range_succ]
      have h2 : K * p (d + 1) + p d = K * p d := h2
      linarith
  have h0 : p 0 ≤ Fintype.card (L → Fin K) := by
    rw [hp]
    refine (sum_le_sum fun g _ => ind_le_one _).trans ?_
    simp
  have h1 : 0 ≤ p D := sum_nonneg fun g _ => ind_nonneg _
  have hK1 : (1 : ℚ) ≤ K := by exact_mod_cast hK
  rw [sum_range_succ]
  have := key D le_rfl
  have h3 : p D ≤ K * p D := by nlinarith
  have h4 : K * p 0 ≤ K * Fintype.card (L → Fin K) := mul_le_mul_of_nonneg_left h0 (by linarith)
  change _ + p D ≤ _
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- two operations are rarely in the same class when they meet -/
theorem pair_mean {m : ℕ} (j : Fin m) (m₁ : ℕ) (hj : j.val + m₁ ≤ m) (conn : Set ι → Prop) {i i' : ι} (hi : i' ≠ i) :
    (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin m, ind (f i = j ∧ f i' = j ∧ conn {k | f k < j}) ≤
      ∑ f : ι → Fin m, ind (conn {k | f k < j}) := by
  have two : ∀ φ : (ι → Fin m) → ℚ, ∑ f, ∑ a, ∑ b, φ (Function.update (Function.update f i a) i' b) =
      (m : ℚ) ^ 2 * ∑ f, φ f := by
    intro φ
    have h1 := sum_update (fun f => ∑ b, φ (Function.update f i' b)) i
    rw [h1, sum_update, Fintype.card_fin]; ring
  have hm : (0 : ℚ) < (m : ℚ) ^ 2 := by
    have : 0 < m := j.pos
    positivity
  refine le_of_mul_le_mul_left ?_ hm
  rw [mul_left_comm, ← two, ← two, mul_sum]
  refine sum_le_sum fun f _ => ?_
  -- the state when `i` and `i'` are late
  set W : Set ι := {k | k ≠ i ∧ k ≠ i' ∧ f k < j} with hW
  have hst : ∀ a b : Fin m, j ≤ a → j ≤ b →
      {k | Function.update (Function.update f i a) i' b k < j} = W := by
    intro a b ha hb
    ext k
    by_cases h1 : k = i'
    · subst h1; simp [hW, hb]
    · by_cases h2 : k = i
      · subst h2; simp [hW, Function.update_of_ne h1, ha]
      · simp [hW, h1, h2]
  have up : ∑ a, ∑ b, ind (Function.update (Function.update f i a) i' b i = j ∧
      Function.update (Function.update f i a) i' b i' = j ∧
      conn {k | Function.update (Function.update f i a) i' b k < j}) ≤ ind (conn W) := by
    have : ∀ a b, ind (Function.update (Function.update f i a) i' b i = j ∧
      Function.update (Function.update f i a) i' b i' = j ∧
      conn {k | Function.update (Function.update f i a) i' b k < j}) ≤
        if a = j then (if b = j then ind (conn W) else 0) else 0 := by
      intro a b
      rw [Function.update_of_ne hi.symm, Function.update_self, Function.update_self]
      split_ifs with h1 h2
      · refine ind_mono fun h => ?_
        have := h.2.2
        rwa [hst a b h1.ge h2.ge] at this
      · rw [ind_neg fun h => h2 h.2.1]
      · rw [ind_neg fun h => h1 h.1]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => this a b).trans ?_
    simp
  have low : (m₁ : ℚ) ^ 2 * ind (conn W) ≤
      ∑ a, ∑ b, ind (conn {k | Function.update (Function.update f i a) i' b k < j}) := by
    have hc : m₁ ≤ (univ.filter fun a : Fin m => j ≤ a).card := by
      rw [show (univ.filter fun a : Fin m => j ≤ a) = Ici j by ext; simp, Fin.card_Ici]; omega
    have : ∀ a b, (if j ≤ a then (if j ≤ b then ind (conn W) else 0) else 0) ≤
        ind (conn {k | Function.update (Function.update f i a) i' b k < j}) := by
      intro a b
      split_ifs with h1 h2
      · rw [hst a b h1 h2]
      · exact ind_nonneg _
      · exact ind_nonneg _
    refine le_trans ?_ (sum_le_sum fun a _ => sum_le_sum fun b _ => this a b)
    have e : ∑ a : Fin m, ∑ b : Fin m, (if j ≤ a then (if j ≤ b then ind (conn W) else 0) else 0) =
        ((univ.filter fun a : Fin m => j ≤ a).card : ℚ) ^ 2 * ind (conn W) := by
      have e1 : ∀ a : Fin m, ∑ b : Fin m, (if j ≤ a then (if j ≤ b then ind (conn W) else 0) else 0) =
          if j ≤ a then ((univ.filter fun a : Fin m => j ≤ a).card : ℚ) * ind (conn W) else 0 := by
        intro a
        split_ifs
        · rw [← sum_filter]; simp
        · simp
      rw [sum_congr rfl fun a _ => e1 a, ← sum_filter]; simp; ring
    rw [e]
    have : (m₁ : ℚ) ≤ (univ.filter fun a : Fin m => j ≤ a).card := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) this 2) (ind_nonneg _)
  exact (mul_le_mul_of_nonneg_left up (by positivity)).trans low

/-- an operation that will not be carried out as planned -/
def Bad {m K : ℕ} (m₀ : ℕ) (lk : ι → Finset L) (conn : Set ι → (L → Fin K) → ι → ι → Prop) (f : ι → Fin m)
    (g : L → Fin K) (i : ι) : Prop :=
  m₀ ≤ (f i).val ∨ (∃ l ∈ lk i, (g l).val = 0) ∨ ∃ i', i' ≠ i ∧ f i' = f i ∧ conn {k | f k < f i} g i i'

theorem cut_mean {K : ℕ} (hK : 0 < K) (l : L) :
    K * ∑ g : L → Fin K, ind ((g l).val = 0) = Fintype.card (L → Fin K) := by
  have h1 := sum_update (fun g : L → Fin K => ind ((g l).val = 0)) l
  rw [Fintype.card_fin] at h1
  rw [← h1]
  have : ∀ g : L → Fin K, ∑ a : Fin K, ind ((Function.update g l a l).val = 0) = 1 := by
    intro g
    rw [sum_eq_single_of_mem (⟨0, hK⟩ : Fin K) (mem_univ _)]
    · simp [ind]
    · intro b _ hb
      rw [Function.update_self]; exact ind_neg fun h => hb (Fin.ext h)
  rw [sum_congr rfl fun g _ => this g]; simp

theorem late_mean {m₀ m₁ : ℕ} (i : ι) :
    ((m₀ + m₁ : ℕ) : ℚ) * ∑ f : ι → Fin (m₀ + m₁), ind (m₀ ≤ (f i).val) =
      m₁ * Fintype.card (ι → Fin (m₀ + m₁)) := by
  have h1 := sum_update (fun f : ι → Fin (m₀ + m₁) => ind (m₀ ≤ (f i).val)) i
  rw [Fintype.card_fin] at h1
  rw [← h1]
  have : ∀ f : ι → Fin (m₀ + m₁), ∑ a, ind (m₀ ≤ (Function.update f i a i).val) = m₁ := by
    intro f
    classical
    simp only [Function.update_self]
    rw [sum_ind]
    norm_cast
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    have : (univ.filter fun a : Fin (m₀ + m₁) => m₀ ≤ a.val).card = m₁ := by
      have e : (univ.filter fun a : Fin (m₀ + m₁) => m₀ ≤ a.val) = univ.map (Fin.natAddEmb m₀) := by
        ext a
        simp only [mem_filter, mem_univ, true_and, mem_map, Fin.natAddEmb_apply]
        constructor
        · intro h; exact ⟨⟨a.val - m₀, by omega⟩, Fin.ext (by simp; omega)⟩
        · rintro ⟨b, rfl⟩; simp
      rw [e, card_map]; simp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, this]
  rw [sum_congr rfl fun f _ => this f]; simp [mul_comm]

/-- **Few bad operations and few extra cuts.** -/
theorem exists_colour {m₀ m₁ K : ℕ} (hK : 0 < K) (hm : 0 < m₁) (b n R : ℚ) (hb : 0 ≤ b) (lk : ι → Finset L)
    (hlk : ∀ i, ((lk i).card : ℚ) ≤ b) (PL : Finset L) (hPL : (PL.card : ℚ) ≤ n) (hι : (Fintype.card ι : ℚ) ≤ n)
    (hR : 0 ≤ R) (conn : Set ι → (L → Fin K) → ι → ι → Prop)
    (h : ∀ W i, ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ conn W g i i') ≤ R * Fintype.card (L → Fin K)) :
    ∃ (f : ι → Fin (m₀ + m₁)) (g : L → Fin K), ({i | Bad m₀ lk conn f g i}.ncard : ℚ) +
      {l | l ∈ PL ∧ (g l).val = 0}.ncard ≤ n * ((m₁ : ℚ) / (m₀ + m₁) + (b + 1) / K + m₀ * R / m₁ ^ 2) := by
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
      ∑ l ∈ PL, ind ((z.2 l).val = 0))
    (g := fun _ => n * ((m₁ : ℚ) / (m₀ + m₁) + (b + 1) / K + m₀ * R / m₁ ^ 2)) hne (by
      rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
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
      refine (add_le_add e1 e2).trans (le_of_eq ?_)
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      rw [← hΦ, ← hΓ]; ring)
  refine ⟨f, g, le_trans (le_of_eq ?_) hfg⟩
  congr 1
  · rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext i; simp
  · rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext i; simp

end Pancake.FT.Restart
