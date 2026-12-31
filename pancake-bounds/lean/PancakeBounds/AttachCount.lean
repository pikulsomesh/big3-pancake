import PancakeBounds.RestartRandom

/-!
# Counting for a random order in slots

The agents of `ι` get random slots `f`. Unlike in `RestartRandom.lean` the state at the start of a slot depends on the whole past, not only on the set of
the agents that came before: `pair_late`, `bad_mean`. `slot_mean`: a sum over the agents of one slot is near its mean. `balanced`: offsets inside a slot that
divide all kinds of agents evenly.
-/

namespace Pancake.FT.Att
open Finset Restart

variable {L : Type*} [Fintype L] [DecidableEq L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two agents are rarely in the same slot when they meet. The event `conn` does not change when the two agents move to other late slots. -/
theorem pair_late {m : ℕ} (j : Fin m) (m₁ : ℕ) (hj : j.val + m₁ ≤ m) (conn : (ι → Fin m) → Prop) {i i' : ι} (hi : i' ≠ i)
    (hinv : ∀ f f' : ι → Fin m, (∀ k, k ≠ i → k ≠ i' → f k = f' k) → j ≤ f i → j ≤ f i' → j ≤ f' i → j ≤ f' i' → conn f → conn f') :
    (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin m, ind (f i = j ∧ f i' = j ∧ conn f) ≤
      ∑ f : ι → Fin m, ind (conn f) := by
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
  set W : ι → Fin m := Function.update (Function.update f i j) i' j with hW
  have hst : ∀ a b : Fin m, j ≤ a → j ≤ b → (conn (Function.update (Function.update f i a) i' b) ↔ conn W) := by
    intro a b ha hb
    have g1 : ∀ a b : Fin m, Function.update (Function.update f i a) i' b i = a := fun a b => by
      rw [Function.update_of_ne hi.symm, Function.update_self]
    have g2 : ∀ a b : Fin m, Function.update (Function.update f i a) i' b i' = b := fun a b => Function.update_self ..
    have g3 : ∀ a b : Fin m, ∀ k, k ≠ i → k ≠ i' → Function.update (Function.update f i a) i' b k = f k := fun a b k h1 h2 => by
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have g4 : ∀ a b a' b' : Fin m, ∀ k, k ≠ i → k ≠ i' → Function.update (Function.update f i a) i' b k =
        Function.update (Function.update f i a') i' b' k := fun a b a' b' k h1 h2 => (g3 _ _ k h1 h2).trans (g3 _ _ k h1 h2).symm
    constructor <;> refine hinv _ _ (g4 _ _ _ _) ?_ ?_ ?_ ?_ <;> simp only [hW, g1, g2, le_refl, ha, hb]
  have up : ∑ a, ∑ b, ind (Function.update (Function.update f i a) i' b i = j ∧
      Function.update (Function.update f i a) i' b i' = j ∧
      conn (Function.update (Function.update f i a) i' b)) ≤ ind (conn W) := by
    have : ∀ a b, ind (Function.update (Function.update f i a) i' b i = j ∧
      Function.update (Function.update f i a) i' b i' = j ∧
      conn (Function.update (Function.update f i a) i' b)) ≤
        if a = j then (if b = j then ind (conn W) else 0) else 0 := by
      intro a b
      rw [Function.update_of_ne hi.symm, Function.update_self, Function.update_self]
      split_ifs with h1 h2
      · refine ind_mono fun h => ?_
        have := h.2.2
        exact (hst a b h1.ge h2.ge).1 this
      · rw [ind_neg fun h => h2 h.2.1]
      · rw [ind_neg fun h => h1 h.1]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => this a b).trans ?_
    simp
  have low : (m₁ : ℚ) ^ 2 * ind (conn W) ≤
      ∑ a, ∑ b, ind (conn (Function.update (Function.update f i a) i' b)) := by
    have hc : m₁ ≤ (univ.filter fun a : Fin m => j ≤ a).card := by
      rw [show (univ.filter fun a : Fin m => j ≤ a) = Ici j by ext; simp, Fin.card_Ici]; omega
    have : ∀ a b, (if j ≤ a then (if j ≤ b then ind (conn W) else 0) else 0) ≤
        ind (conn (Function.update (Function.update f i a) i' b)) := by
      intro a b
      split_ifs with h1 h2
      · exact ind_mono (hst a b h1 h2).2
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

/-- An agent whose cuts will be given up: its slot is late, one of its links is broken, or it meets another agent of its slot. -/
def BadS {m K H : ℕ} (m₀ : ℕ) (ph : ι → Fin H) (lk : (ι → Fin m) → ι → Finset L)
    (conn : Fin m → (ι → Fin m) → (L → Fin K) → ι → ι → Prop) (f : ι → Fin m) (g : L → Fin K) (i : ι) : Prop :=
  m₀ ≤ (f i).val ∨ (∃ l ∈ lk f i, (g l).val = 0) ∨ ∃ i', i' ≠ i ∧ ph i' = ph i ∧ f i' = f i ∧ conn (f i) f g i i'

set_option maxHeartbeats 1000000 in
/-- **Few bad agents in the mean.** -/
theorem bad_mean {m₀ m₁ K H : ℕ} (hK : 0 < K) (hm : 0 < m₁) (b n R : ℚ) (hb : 0 ≤ b) (ph : ι → Fin H)
    (lk : (ι → Fin (m₀ + m₁)) → ι → Finset L) (hlk : ∀ f i, ((lk f i).card : ℚ) ≤ b) (hι : (Fintype.card ι : ℚ) ≤ n) (hR : 0 ≤ R)
    (conn : Fin (m₀ + m₁) → (ι → Fin (m₀ + m₁)) → (L → Fin K) → ι → ι → Prop)
    (hinv : ∀ j g i i', i' ≠ i → ph i' = ph i → ∀ f f' : ι → Fin (m₀ + m₁), (∀ k, k ≠ i → k ≠ i' → f k = f' k) →
      j ≤ f i → j ≤ f i' → j ≤ f' i → j ≤ f' i' → conn j f g i i' → conn j f' g i i')
    (hc : ∀ j f i, ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ conn j f g i i') ≤ R * Fintype.card (L → Fin K)) :
    ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i, ind (BadS m₀ ph lk conn f g i) ≤
      n * (((Fintype.card (ι → Fin (m₀ + m₁)) : ℕ) : ℚ) * ((Fintype.card (L → Fin K) : ℕ) : ℚ) *
        ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2)) := by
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
  have one : ∀ i, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ind (BadS m₀ ph lk conn f g i) ≤
      Φ * Γ * ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2) := by
    intro i
    have a1 : ∑ f : ι → Fin (m₀ + m₁), ∑ _g : L → Fin K, ind (m₀ ≤ (f i).val) = Φ * Γ * (m₁ / (m₀ + m₁)) := by
      have := late_mean (m₀ := m₀) (m₁ := m₁) i
      push_cast at this
      have e : ∑ f : ι → Fin (m₀ + m₁), ind (m₀ ≤ (f i).val) = Φ * (m₁ / (m₀ + m₁)) := by
        field_simp; linarith
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum, e, hΓ]; ring
    have a2 : ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ind (∃ l ∈ lk f i, (g l).val = 0) ≤ Φ * Γ * (b / K) := by
      have e : ∀ f, ∑ g : L → Fin K, ind (∃ l ∈ lk f i, (g l).val = 0) ≤ Γ * (b / K) := by
        intro f
        refine (sum_le_sum fun g _ => ind_ex _ _).trans ?_
        rw [sum_comm, sum_congr rfl fun l _ => cm l]
        simp only [sum_const, nsmul_eq_mul]
        have : ((lk f i).card : ℚ) * (Γ / K) ≤ b * (Γ / K) := mul_le_mul_of_nonneg_right (hlk f i) (by positivity)
        calc _ ≤ _ := this
          _ = _ := by ring
      refine (sum_le_sum fun f _ => e f).trans ?_
      simp only [sum_const, card_univ, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have a3 : ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K,
        ind ((f i).val < m₀ ∧ ∃ i', i' ≠ i ∧ ph i' = ph i ∧ f i' = f i ∧ conn (f i) f g i i') ≤
        Φ * Γ * (m₀ * R / m₁ ^ 2) := by
      -- fix the class
      have b1 : ∀ (f : ι → Fin (m₀ + m₁)) (g : L → Fin K),
          ind ((f i).val < m₀ ∧ ∃ i', i' ≠ i ∧ ph i' = ph i ∧ f i' = f i ∧ conn (f i) f g i i') ≤
          ∑ j : Fin m₀, ∑ i', ind (i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧ f i' = Fin.castAdd m₁ j ∧
            conn (Fin.castAdd m₁ j) f g i i') := by
        intro f g
        refine le_trans (ind_mono ?_) ((ind_ex univ fun j : Fin m₀ => ∃ i' ∈ univ, i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧
          f i' = Fin.castAdd m₁ j ∧ conn (Fin.castAdd m₁ j) f g i i').trans
            (sum_le_sum fun j _ => ind_ex univ _))
        rintro ⟨h1, i', h2, h0, h3, h4⟩
        have e : f i = Fin.castAdd m₁ ⟨(f i).val, h1⟩ := Fin.ext rfl
        exact ⟨⟨(f i).val, h1⟩, mem_univ _, i', mem_univ _, h2, h0, e, h3.trans e, by rwa [← e]⟩
      have b2 : ∀ j : Fin m₀, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧
          f i' = Fin.castAdd m₁ j ∧ conn (Fin.castAdd m₁ j) f g i i') ≤ Φ * Γ * R / m₁ ^ 2 := by
        intro j
        rw [le_div_iff₀ (by positivity), mul_comm]
        have c1 : ∀ (g : L → Fin K) (i' : ι), (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin (m₀ + m₁),
            ind (i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧ f i' = Fin.castAdd m₁ j ∧
              conn (Fin.castAdd m₁ j) f g i i') ≤
            ∑ f : ι → Fin (m₀ + m₁), ind (i' ≠ i ∧ conn (Fin.castAdd m₁ j) f g i i') := by
          intro g i'
          by_cases hi : i' ≠ i ∧ ph i' = ph i
          · have := pair_late (Fin.castAdd m₁ j) m₁ (by simp) (fun f => conn (Fin.castAdd m₁ j) f g i i') hi.1
              (hinv _ g i i' hi.1 hi.2)
            refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => ind_mono fun h => h.2.2) (by positivity))
              (this.trans (sum_le_sum fun f _ => ind_mono fun h => ⟨hi.1, h⟩))
          · rw [sum_congr rfl fun f _ => ind_neg fun h => hi ⟨h.1, h.2.1⟩]
            simp only [sum_const_zero, mul_zero]
            exact sum_nonneg fun f _ => ind_nonneg _
        calc (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧
              f i' = Fin.castAdd m₁ j ∧ conn (Fin.castAdd m₁ j) f g i i')
            = ∑ g : L → Fin K, ∑ i', (m₁ : ℚ) ^ 2 * ∑ f : ι → Fin (m₀ + m₁), ind (i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧
              f i' = Fin.castAdd m₁ j ∧ conn (Fin.castAdd m₁ j) f g i i') := by
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun g _ => ?_
              rw [sum_comm, mul_sum]
          _ ≤ ∑ g : L → Fin K, ∑ i', ∑ f : ι → Fin (m₀ + m₁),
                ind (i' ≠ i ∧ conn (Fin.castAdd m₁ j) f g i i') :=
              sum_le_sum fun g _ => sum_le_sum fun i' _ => c1 g i'
          _ = ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i',
                ind (i' ≠ i ∧ conn (Fin.castAdd m₁ j) f g i i') := by
              rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
              rw [sum_comm]
              conv_rhs => rw [sum_comm]
              refine sum_congr rfl fun g _ => ?_
              rw [sum_comm]
          _ ≤ ∑ _f : ι → Fin (m₀ + m₁), R * Γ := sum_le_sum fun f _ => hc _ f i
          _ = Φ * Γ * R := by rw [sum_const, card_univ, nsmul_eq_mul, ← hΦ]; ring
      calc _ ≤ ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ j : Fin m₀, ∑ i', ind (i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧
            f i' = Fin.castAdd m₁ j ∧ conn (Fin.castAdd m₁ j) f g i i') :=
            sum_le_sum fun f _ => sum_le_sum fun g _ => b1 f g
        _ = ∑ j : Fin m₀, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ∑ i', ind (i' ≠ i ∧ ph i' = ph i ∧ f i = Fin.castAdd m₁ j ∧
            f i' = Fin.castAdd m₁ j ∧ conn (Fin.castAdd m₁ j) f g i i') := by
            rw [sum_comm (s := (univ : Finset (Fin m₀)))]
            refine sum_congr rfl fun f _ => ?_
            rw [sum_comm]
        _ ≤ ∑ _j : Fin m₀, Φ * Γ * R / m₁ ^ 2 := sum_le_sum fun j _ => b2 j
        _ = _ := by simp; ring
    have b0 : ∀ (f : ι → Fin (m₀ + m₁)) (g : L → Fin K), ind (BadS m₀ ph lk conn f g i) ≤ ind (m₀ ≤ (f i).val) +
        ind (∃ l ∈ lk f i, (g l).val = 0) +
        ind ((f i).val < m₀ ∧ ∃ i', i' ≠ i ∧ ph i' = ph i ∧ f i' = f i ∧ conn (f i) f g i i') := by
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
  calc _ = ∑ i, ∑ f : ι → Fin (m₀ + m₁), ∑ g : L → Fin K, ind (BadS m₀ ph lk conn f g i) := by
        rw [sum_comm (s := (univ : Finset ι))]
        exact sum_congr rfl fun f _ => sum_comm
    _ ≤ ∑ _i : ι, Φ * Γ * ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2) := sum_le_sum fun i _ => one i
    _ = Fintype.card ι * (Φ * Γ * ((m₁ : ℚ) / (m₀ + m₁) + b / K + m₀ * R / m₁ ^ 2)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hι (by positivity)

/-- the sum over the agents of one slot: its variance -/
theorem slot_var {m : ℕ} (c : ι → ℚ) (j : Fin m) :
    ∑ f : ι → Fin m, (∑ i, c i * (ind (f i = j) - 1 / m)) ^ 2 ≤ Fintype.card (ι → Fin m) * ∑ i, c i ^ 2 := by
  have hm : (0 : ℚ) < m := by exact_mod_cast j.pos
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast j.pos
  let z : (ι → Fin m) → ι → ℚ := fun f i => ind (f i = j) - 1 / m
  have hz1 : ∀ f i, z f i ^ 2 ≤ 1 := by
    intro f i
    have h1 := ind_nonneg (f i = j)
    have h2 := ind_le_one (f i = j)
    have h3 : (0 : ℚ) ≤ 1 / m := by positivity
    have h4 : (1 : ℚ) / m ≤ 1 := by rw [div_le_one hm]; exact hm1
    simp only [z]; rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
  have off : ∀ i k, k ≠ i → ∑ f, z f i * z f k = 0 := by
    intro i k hk
    have h1 := sum_update (fun f : ι → Fin m => z f i * z f k) i
    have h2 : ∀ f : ι → Fin m, ∑ a, z (Function.update f i a) i * z (Function.update f i a) k = 0 := by
      intro f
      simp only [z, Function.update_self, Function.update_of_ne hk]
      rw [← sum_mul, sum_sub_distrib, sum_eq_single_of_mem j (mem_univ _) fun b _ hb => ind_neg hb, ind_pos rfl]
      simp [hm.ne']
    rw [sum_congr rfl fun f _ => h2 f, sum_const_zero, Fintype.card_fin] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hm.ne'
  calc ∑ f : ι → Fin m, (∑ i, c i * z f i) ^ 2 = ∑ f, ∑ i, ∑ k, c i * c k * (z f i * z f k) := by
        refine sum_congr rfl fun f _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, c i * c k * ∑ f, z f i * z f k := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ = ∑ i, c i * c i * ∑ f, z f i * z f i := by
        refine sum_congr rfl fun i _ => ?_
        exact sum_eq_single_of_mem i (mem_univ _) fun k _ hk => by rw [off i k hk, mul_zero]
    _ ≤ ∑ i, c i ^ 2 * Fintype.card (ι → Fin m) := by
        refine sum_le_sum fun i _ => ?_
        rw [← sq]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine (sum_le_sum (g := fun _ => (1 : ℚ)) fun f _ => (sq (z f i)).symm.le.trans (hz1 f i)).trans ?_
        simp
    _ = _ := by rw [← sum_mul, mul_comm]

/-- **The sum over the agents of one slot is near its mean.** -/
theorem slot_mean {m : ℕ} (c : ι → ℚ) (j : Fin m) {θ : ℚ} (hθ : 0 < θ) :
    ∑ f : ι → Fin m, |∑ i, c i * ind (f i = j)| ≤ Fintype.card (ι → Fin m) * (|∑ i, c i| / m + θ + (∑ i, c i ^ 2) / θ) := by
  have hm : (0 : ℚ) < m := by exact_mod_cast j.pos
  have h1 : ∀ f : ι → Fin m, |∑ i, c i * ind (f i = j)| ≤ |∑ i, c i| / m + θ + (∑ i, c i * (ind (f i = j) - 1 / m)) ^ 2 / θ := by
    intro f
    set y := ∑ i, c i * (ind (f i = j) - 1 / m) with hy
    have h2 : ∑ i, c i * ind (f i = j) = (∑ i, c i) / m + y := by
      rw [hy, sum_div, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    have h3 : |y| ≤ θ + y ^ 2 / θ := by
      rw [← sub_nonneg]
      have : θ + y ^ 2 / θ - |y| = ((θ - |y| / 2) ^ 2 + 3 / 4 * |y| ^ 2) / θ := by
        rw [← sq_abs y]; field_simp; ring
      rw [this]; positivity
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hm]; linarith
  refine (sum_le_sum fun f _ => h1 f).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div]
  have := div_le_div_of_nonneg_right (slot_var c j) hθ.le
  calc _ ≤ _ := add_le_add_right this _
    _ = _ := by ring

theorem mod_count {T : ℕ} {t : ℕ} (ht : t < T) (n : ℕ) :
    T * ((range n).filter fun q => q % T = t).card ≤ n + T ∧ n ≤ T * ((range n).filter fun q => q % T = t).card + T := by
  rw [← Nat.count_eq_card_filter_range]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < T
    · have h1 : Nat.count (fun q => q % T = t) n ≤ 1 := by
        rw [Nat.count_eq_card_filter_range, card_le_one]
        intro a ha b hb
        obtain ⟨h1, h2⟩ := mem_filter.1 ha
        obtain ⟨h3, h4⟩ := mem_filter.1 hb
        rw [mem_range] at h1 h3
        rw [Nat.mod_eq_of_lt (by omega)] at h2 h4
        omega
      have := Nat.mul_le_mul_left T h1
      constructor <;> omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      have h1 := ih n (by omega)
      have h2 : Nat.count (fun q => q % T = t) (T + n) = 1 + Nat.count (fun q => q % T = t) n := by
        rw [Nat.count_add]
        congr 1
        · rw [Nat.count_eq_card_filter_range, card_eq_one]
          refine ⟨t, ?_⟩
          ext q; simp only [mem_filter, mem_range, mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
          · rintro rfl; exact ⟨ht, Nat.mod_eq_of_lt ht⟩
        · simp
      rw [h2, mul_add, mul_one]; omega

/-- **Even offsets.** Offsets below `T` can be chosen such that every kind of agents is divided evenly. -/
theorem balanced {κ : Type*} (key : ι → κ) {T : ℕ} (hT : 0 < T) : ∃ o : ι → Fin T, ∀ k t,
    |(∑ i, ind (key i = k ∧ o i = t)) - (∑ i, ind (key i = k)) / T| ≤ 1 := by
  classical
  -- number the agents of each kind
  have num : ∀ k, ∃ ν : ι → ℕ, ∀ t < T, |(((univ.filter fun i => key i = k ∧ ν i % T = t).card : ℕ) : ℚ) -
      ((univ.filter fun i => key i = k).card : ℚ) / T| ≤ 1 := by
    intro k
    set S := univ.filter fun i => key i = k with hS
    let e := S.equivFin
    refine ⟨fun i => if h : i ∈ S then e ⟨i, h⟩ else 0, fun t ht => ?_⟩
    have h1 : (univ.filter fun i => key i = k ∧ (if h : i ∈ S then ((e ⟨i, h⟩ : Fin _) : ℕ) else 0) % T = t).card =
        ((range S.card).filter fun q => q % T = t).card := by
      refine card_bij' (fun i _ => if h : i ∈ S then ((e ⟨i, h⟩ : Fin _) : ℕ) else 0)
        (fun q _ => if h : q < S.card then (e.symm ⟨q, h⟩ : ι) else (Classical.choice (by
          by_contra hne
          rename_i hq
          rw [not_nonempty_iff] at hne
          exact h ((mem_range.1 (mem_filter.1 hq).1)))))
        ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨-, h2, h3⟩ := mem_filter.1 hi
        have h4 : i ∈ S := mem_filter.2 ⟨mem_univ _, h2⟩
        refine mem_filter.2 ⟨?_, h3⟩
        simp only [h4, dite_true, mem_range]; exact (e _).2
      · intro q hq
        obtain ⟨h2, h3⟩ := mem_filter.1 hq
        rw [mem_range] at h2
        have h4 := (e.symm ⟨q, h2⟩).2
        simp only [h2, dite_true]
        refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 h4).2, ?_⟩
        simp [h3]
      · intro i hi
        obtain ⟨-, h2, h3⟩ := mem_filter.1 hi
        have h4 : i ∈ S := mem_filter.2 ⟨mem_univ _, h2⟩
        simp [h4]
      · intro q hq
        obtain ⟨h2, h3⟩ := mem_filter.1 hq
        rw [mem_range] at h2
        simp [h2]
    rw [h1]
    obtain ⟨h2, h3⟩ := mod_count ht S.card
    have hT0 : (0 : ℚ) < T := by exact_mod_cast hT
    set x := ((range S.card).filter fun q => q % T = t).card
    qify at h2 h3
    have h4 : (S.card : ℚ) / T * T = S.card := div_mul_cancel₀ _ hT0.ne'
    rw [abs_le]
    constructor <;> nlinarith
  choose ν hν using num
  refine ⟨fun i => ⟨ν (key i) i % T, Nat.mod_lt _ hT⟩, fun k t => ?_⟩
  have := hν k t t.2
  rw [sum_ind, sum_ind]
  convert this using 6
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, congrArg Fin.val h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, Fin.ext h⟩

end Pancake.FT.Att
