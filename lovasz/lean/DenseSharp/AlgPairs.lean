import Dense.AlgCount
import DenseSharp.AlgMult

/-! Counting pairs with a commuting difference, with a real threshold `Q` for the `gcd`,
and the bound `N_Q Q^(4/5) ≤ m ν(m)` for the number `N_Q` of `e` with `gcd(e, m) > Q`. -/

namespace DenseSharp

open Finset Dense
open scoped Classical

variable {m : ℕ} [NeZero m]

/-- The number of `e ∈ ℤ/m` with `gcd(e, m) > Q`. -/
noncomputable def bigCount (m : ℕ) [NeZero m] (Q : ℝ) : ℕ :=
  (univ.filter fun e : ZMod m => Q < (Nat.gcd e.val m : ℝ)).card

/-- The common count for pure and for mixed values. -/
theorem pair_count (A S : Finset (ZMod m)) (g : ZMod m → ℕ) (g0 : ∀ d, 0 < g d)
    (h1 : ∀ d, ∀ x ∈ overlap A d, ∀ x' ∈ overlap A d, (g d : ℤ) ∣ (x'.val : ℤ) - x.val → x' - x ∈ S)
    (h2 : ∀ x ∈ A, ∃ φ : ZMod m → ZMod m, (∀ d d', x + d ∈ A → x + d' ∈ A → φ d = φ d' → d = d') ∧
      ∀ d, x + d ∈ A → g d = Nat.gcd (φ d).val m) {Q : ℝ} (hQ : 0 ≤ Q)
    (hN : bigCount m Q ≤ A.card) :
    ((A.card : ℝ) * (A.card - bigCount m Q)) ^ 2 ≤
      m * Q * ∑ t ∈ S, ((overlap A t).card : ℝ) ^ 2 := by
  set N := bigCount m Q
  set bad := ∑ d ∈ univ.filter (fun d => Q < (g d : ℝ)), (overlap A d).card
  set good := ∑ d ∈ univ.filter (fun d => ¬ Q < (g d : ℝ)), (overlap A d).card
  have hbad : bad ≤ A.card * N := by
    have e1 : bad = ∑ x ∈ A, ((univ.filter (fun d => Q < (g d : ℝ))).filter
        fun d => x + d ∈ A).card := by
      simp only [bad, overlap, card_filter]
      exact Finset.sum_comm
    rw [e1, ← smul_eq_mul, ← sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨φ, p1, p2⟩ := h2 x hx
    refine Finset.card_le_card_of_injOn φ (fun d hd => ?_) (fun d hd d' hd' e => ?_)
    · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      rw [← p2 d hd.2]; exact hd.1
    · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd hd'
      exact p1 d d' hd.2 hd'.2 e
  have hsum : bad + good = A.card ^ 2 := by
    rw [← sum_shift A]
    exact Finset.sum_filter_add_sum_filter_not univ _ _
  have cs : (good : ℝ) ^ 2 ≤ m * Q * ∑ t ∈ S, ((overlap A t).card : ℝ) ^ 2 := by
    have c1 := sq_sum_le_card (univ.filter (fun d => ¬ Q < (g d : ℝ))) fun d => (overlap A d).card
    have c2 : (univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ))).card ≤ m :=
      (Finset.card_le_univ _).trans (by rw [ZMod.card])
    have c3 : ∀ d ∈ univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ)),
        ((overlap A d).card : ℝ) ^ 2 ≤
          Q * (((overlap A d ×ˢ overlap A d).filter fun p => p.2 - p.1 ∈ S).card : ℝ) := by
      intro d hd
      have h3 := class_count (overlap A d) S (g0 d) (h1 d)
      have h4 : (g d : ℝ) ≤ Q := not_lt.1 (mem_filter.1 hd).2
      have h5 : ((overlap A d).card : ℝ) ^ 2 ≤ (g d : ℝ) *
          (((overlap A d ×ˢ overlap A d).filter fun p => p.2 - p.1 ∈ S).card : ℝ) := by
        exact_mod_cast h3
      exact h5.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
    have c4 : ∑ d ∈ univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ)), ((overlap A d).card : ℝ) ^ 2 ≤
        Q * ∑ t ∈ S, ((overlap A t).card : ℝ) ^ 2 := by
      refine (Finset.sum_le_sum c3).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hQ
      have e := double_count A S
      have e' : ∑ d : ZMod m, ((((overlap A d) ×ˢ (overlap A d)).filter
          fun p => p.2 - p.1 ∈ S).card : ℝ) = ∑ t ∈ S, ((overlap A t).card : ℝ) ^ 2 := by
        exact_mod_cast e
      rw [← e']
      exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    have c1' : (good : ℝ) ^ 2 ≤ (univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ))).card *
        ∑ d ∈ univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ)), ((overlap A d).card : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).2 c1
      have eg : (good : ℝ) = ∑ d ∈ univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ)),
          ((overlap A d).card : ℝ) := by simp only [good, Nat.cast_sum]
      push_cast at this
      rw [eg]
      exact this
    have c2' : ((univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ))).card : ℝ) ≤ m :=
      Nat.cast_le.2 c2
    have s0 : 0 ≤ ∑ d ∈ univ.filter (fun d : ZMod m => ¬ Q < (g d : ℝ)),
        ((overlap A d).card : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    calc (good : ℝ) ^ 2 ≤ _ := c1'
      _ ≤ (m : ℝ) * (Q * ∑ t ∈ S, ((overlap A t).card : ℝ) ^ 2) :=
          mul_le_mul c2' c4 s0 (Nat.cast_nonneg _)
      _ = _ := by ring
  clear_value good bad N
  have lo : (A.card : ℝ) * (A.card - N) ≤ good := by
    have : (bad : ℝ) + good = (A.card : ℝ) ^ 2 := by exact_mod_cast hsum
    have hb : (bad : ℝ) ≤ A.card * N := by exact_mod_cast hbad
    nlinarith
  have lo0 : 0 ≤ (A.card : ℝ) * (A.card - N) := by
    have : (N : ℝ) ≤ A.card := by exact_mod_cast hN
    exact mul_nonneg (by positivity) (by linarith)
  calc ((A.card : ℝ) * (A.card - N)) ^ 2 ≤ (good : ℝ) ^ 2 := pow_le_pow_left₀ lo0 lo 2
    _ ≤ _ := cs

omit [NeZero m] in
lemma nu_eq (hm : m ≠ 0) :
    (m : ℝ) * nu m = ∑ d ∈ m.divisors, (Nat.totient (m / d) : ℝ) * (d : ℝ) ^ (4 / 5 : ℝ) := by
  unfold nu divSum nuF
  rw [mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdm := Nat.dvd_of_mem_divisors hd
  have d0 : 0 < d := Nat.pos_of_mem_divisors hd
  have q0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdm) d0
  have e1 : ((m / d : ℕ) : ℝ) = (m : ℝ) / d := Nat.cast_div hdm (by positivity)
  have e2 : (d : ℝ) ^ (4 / 5 : ℝ) = d * zp d := by
    unfold zp
    rw [show (4 / 5 : ℝ) = 1 + -(1 / 5) by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one]
  rw [e2, e1]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have : (d : ℝ) ≠ 0 := by positivity
  field_simp

/-- Rankin's bound: `N_Q Q^(4/5) ≤ Σ_e gcd(e,m)^(4/5) = m ν(m)`. -/
theorem rankin {Q : ℝ} (hQ : 0 < Q) : (bigCount m Q : ℝ) * Q ^ (4 / 5 : ℝ) ≤ m * nu m := by
  have h1 : (bigCount m Q : ℝ) * Q ^ (4 / 5 : ℝ) ≤
      ∑ e : ZMod m, ((Nat.gcd e.val m : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
    unfold bigCount
    rw [← nsmul_eq_mul, ← sum_const]
    refine (Finset.sum_le_sum fun e he => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    exact Real.rpow_le_rpow hQ.le (mem_filter.1 he).2.le (by norm_num)
  refine h1.trans (le_of_eq ?_)
  rw [nu_eq (NeZero.ne m)]
  have e1 : ∑ e : ZMod m, ((Nat.gcd e.val m : ℕ) : ℝ) ^ (4 / 5 : ℝ) =
      ∑ k ∈ range m, ((Nat.gcd m k : ℕ) : ℝ) ^ (4 / 5 : ℝ) := by
    refine Finset.sum_bij' (fun e _ => e.val) (fun k _ => (k : ZMod m)) ?_ ?_ ?_ ?_ ?_
    · intro e _; exact mem_range.2 (ZMod.val_lt e)
    · intro k _; exact mem_univ _
    · intro e _; exact ZMod.natCast_zmod_val e
    · intro k hk; exact ZMod.val_cast_of_lt (mem_range.1 hk)
    · intro e _; rw [Nat.gcd_comm]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := fun k => Nat.gcd m k) (t := m.divisors)
    (fun k _ => Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, NeZero.ne m⟩)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl (g := fun _ => ((d : ℕ) : ℝ) ^ (4 / 5 : ℝ))
    (fun k hk => by rw [(mem_filter.1 hk).2]), sum_const, nsmul_eq_mul,
    Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]

end DenseSharp
