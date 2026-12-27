import PancakeBounds.ScatterPick

/-!
# The mean over the backgrounds

`pick`: some background has rows whose value, less nine for a row, is at least the mean.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.FT Pancake.FT.Restart Finset Equiv

variable {α : Type} {p q : Perm α} [Fintype α] [DecidableEq α] {K : ℕ} {Nice : α → Prop} {N N₀ m L : ℕ}

theorem chosen_mean (hK : 0 < K) (a : α) : Ex (fun ω : α → Fin K => ind ((ω a).val = 0)) = 1 / K := Ex_one hK a

theorem two_mean (hK : 0 < K) {a b : α} (h : a ≠ b) : Ex (fun ω : α → Fin K => ind ((ω a).val = 0) * ind ((ω b).val = 0)) = 1 / K * (1 / K) := by
  rw [Ex_mul hK (A := {a}) (B := {b}) (fun ω ω' h => by rw [h a rfl]) (fun ω ω' h => by rw [h b rfl]) (by simpa using h), Ex_one hK, Ex_one hK]

/-- a row of the background is seldom given up -/
theorem lost_mean (hK : 0 < K) (a : α) : Ex (fun ω : α → Fin K => ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a)) ≤
    ind (¬ Good p q Nice (N + N₀) a) * (1 / K) + 25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K)) := by
  classical
  let b : ℕ → ℕ → ℤ → α := fun i j d => (((p * q) ^ j)⁻¹ : Perm α) ((q ^ d) (((p * q) ^ i) a))
  have h1 : ∀ ω : α → Fin K, ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a) ≤ ind (¬ Good p q Nice (N + N₀) a) * ind ((ω a).val = 0) +
      ∑ i ∈ range (N₀ + 1), ∑ j ∈ range (N₀ + 1), ∑ d ∈ Icc (-(12 : ℕ) : ℤ) (12 : ℕ), ind (b i j d ≠ a) * (ind ((ω a).val = 0) * ind ((ω (b i j d)).val = 0)) := by
    intro ω
    have pos : ∀ i j d, 0 ≤ ind (b i j d ≠ a) * (ind ((ω a).val = 0) * ind ((ω (b i j d)).val = 0)) := fun i j d =>
      mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
    have pos' := mul_nonneg (ind_nonneg (¬ Good p q Nice (N + N₀) a)) (ind_nonneg ((ω a).val = 0))
    by_cases h : (ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a
    · rw [ind_pos h]
      by_cases hg : Good p q Nice (N + N₀) a
      · have h2 : Cf1 p q N₀ ω a := by
          by_contra h2; exact h.2 ⟨h.1, hg, h2⟩
        obtain ⟨i, hi, j, hj, d, hd, a', h3, h4, h5⟩ := h2
        have h6 : b i j d = a' := by simp only [b]; rw [Perm.inv_eq_iff_eq, h5]
        have h7 : (1 : ℚ) = ind (b i j d ≠ a) * (ind ((ω a).val = 0) * ind ((ω (b i j d)).val = 0)) := by
          rw [h6, ind_pos h3, ind_pos h.1, ind_pos h4]; norm_num
        have s1 := single_le_sum (f := fun d => ind (b i j d ≠ a) * (ind ((ω a).val = 0) * ind ((ω (b i j d)).val = 0))) (fun d _ => pos i j d)
          (mem_Icc.2 (abs_le.1 hd))
        have s2 := single_le_sum (f := fun j => ∑ d ∈ Icc (-(12 : ℕ) : ℤ) (12 : ℕ), ind (b i j d ≠ a) * (ind ((ω a).val = 0) * ind ((ω (b i j d)).val = 0)))
          (fun j _ => sum_nonneg fun d _ => pos i j d) (mem_range.2 (Nat.lt_succ_of_le hj))
        have s3 := single_le_sum (f := fun i => ∑ j ∈ range (N₀ + 1), ∑ d ∈ Icc (-(12 : ℕ) : ℤ) (12 : ℕ), ind (b i j d ≠ a) * (ind ((ω a).val = 0) * ind ((ω (b i j d)).val = 0)))
          (fun i _ => sum_nonneg fun j _ => sum_nonneg fun d _ => pos i j d) (mem_range.2 (Nat.lt_succ_of_le hi))
        linarith
      · have e : ind (¬ Good p q Nice (N + N₀) a) * ind ((ω a).val = 0) = 1 := by rw [ind_pos hg, ind_pos h.1, one_mul]
        rw [e]
        have := sum_nonneg (s := range (N₀ + 1)) fun i _ => sum_nonneg (s := range (N₀ + 1)) fun j _ => sum_nonneg (s := Icc (-(12 : ℕ) : ℤ) (12 : ℕ)) fun d _ => pos i j d
        linarith
    · rw [ind_neg h]
      have := sum_nonneg (s := range (N₀ + 1)) fun i _ => sum_nonneg (s := range (N₀ + 1)) fun j _ => sum_nonneg (s := Icc (-(12 : ℕ) : ℤ) (12 : ℕ)) fun d _ => pos i j d
      linarith
  refine (Ex_mono h1).trans ?_
  rw [Ex_add, Ex_smul, Ex_one hK]
  have hK0 : (0 : ℚ) ≤ 1 / K := by positivity
  have h2 : ∀ i j d, Ex (fun ω : α → Fin K => ind (b i j d ≠ a) * (ind ((ω a).val = 0) * ind ((ω (b i j d)).val = 0))) ≤ 1 / K * (1 / K) := by
    intro i j d
    rw [Ex_smul]
    by_cases h : b i j d ≠ a
    · rw [ind_pos h, two_mean hK h.symm, one_mul]
    · rw [ind_neg h, zero_mul]; positivity
  refine add_le_add le_rfl ?_
  rw [Ex_sum]
  refine (sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i ∈ range (N₀ + 1), (N₀ + 1) * (25 * (1 / K * (1 / K)) : ℚ)).trans (le_of_eq ?_)
  · rw [Ex_sum]
    refine (sum_le_sum fun j _ => ?_ : _ ≤ ∑ _j ∈ range (N₀ + 1), (25 * (1 / K * (1 / K)) : ℚ)).trans (le_of_eq ?_)
    · rw [Ex_sum]
      refine (sum_le_sum fun d _ => h2 i j d).trans (le_of_eq ?_)
      rw [sum_const, card_abs, nsmul_eq_mul]; norm_num
    · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- a way seldom comes near a row of the background -/
theorem cf2_mean (hK : 0 < K) (z : α) : Ex (fun ω : α → Fin K => ind (Cf2 p q N N₀ ω z)) ≤ 2 ^ (N + 1) * (25 * ((N₀ + 1) / K)) := by
  classical
  have h1 : ∀ ω : α → Fin K, ind (Cf2 p q N N₀ ω z) ≤ ∑ bs ∈ Bl N, ∑ d ∈ Icc (-(12 : ℕ) : ℤ) (12 : ℕ), ind ((q ^ d) (Ws p q bs z) ∈ Oc p q (N₀ + 1) ω) := by
    intro ω
    refine le_trans (ind_mono ?_) ((ind_ex (Bl N) fun bs => ∃ d ∈ Icc (-(12 : ℕ) : ℤ) (12 : ℕ), (q ^ d) (Ws p q bs z) ∈ Oc p q (N₀ + 1) ω).trans
      (sum_le_sum fun bs _ => ind_ex _ _))
    rintro ⟨bs, h, d, hd, h'⟩
    exact ⟨bs, mem_Bl.2 h, d, mem_Icc.2 (abs_le.1 hd), h'⟩
  refine (Ex_mono h1).trans ?_
  rw [Ex_sum]
  have h2 : ∀ bs ∈ Bl N, Ex (fun ω : α → Fin K => ∑ d ∈ Icc (-(12 : ℕ) : ℤ) (12 : ℕ), ind ((q ^ d) (Ws p q bs z) ∈ Oc p q (N₀ + 1) ω)) ≤ 25 * ((N₀ + 1) / K) := by
    intro bs _
    rw [Ex_sum]
    refine (sum_le_sum fun d _ => occ_mean hK (N₀ + 1) _).trans (le_of_eq ?_)
    rw [sum_const, card_abs, nsmul_eq_mul]; push_cast; ring
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_Bl N

/-- what a way brings -/
noncomputable def ww (p q : Perm α) (Nice : α → Prop) (N N₀ m : ℕ) (ω : α → Fin K) (z : α) : ℚ :=
  ind (Good p q Nice (N + N₀) z ∧ ¬ Cf2 p q N N₀ ω z) * (Gs p q N₀ m ω N z - 5)

theorem ww_mean (hK : 0 < K) (hN : ∀ a, Nice a → Fr p q L a) (hL : N + N₀ + 3 * m + 13 ≤ L) (h1 : 1 / 2 ≤ sig K N₀) (h2 : sig K N₀ ^ (3 * m) ≤ 1 / 64) (z : α) :
    ind (Good p q Nice (N + N₀) z) * ((N : ℚ) / 10 - 5 - N * (2 ^ (N + 1) * (25 * ((N₀ + 1) / K)))) ≤ Ex (fun ω : α → Fin K => ww p q Nice N N₀ m ω z) := by
  by_cases hg : Good p q Nice (N + N₀) z
  · rw [ind_pos hg, one_mul]
    have h3 : ∀ ω : α → Fin K, Gs p q N₀ m ω N z - 5 - N * ind (Cf2 p q N N₀ ω z) ≤ ww p q Nice N N₀ m ω z := by
      intro ω
      unfold ww
      by_cases h : Cf2 p q N N₀ ω z
      · rw [ind_pos h, ind_neg fun h' => h'.2 h]
        linarith [Gs_le (p := p) (q := q) N₀ m ω N z]
      · rw [ind_neg h, ind_pos ⟨hg, h⟩]; linarith
    refine le_trans ?_ (Ex_mono h3)
    rw [Ex_sub, Ex_sub, Ex_const hK, Ex_smul]
    have h4 := Gs_mean hK h1 h2 N z ((hN z (hg [] (by simp))).mono (by omega))
    have h5 := mul_le_mul_of_nonneg_left (cf2_mean (p := p) (q := q) (N := N) (N₀ := N₀) hK z) (Nat.cast_nonneg (α := ℚ) N)
    linarith
  · rw [ind_neg hg, zero_mul]
    refine Ex_nonneg fun ω => ?_
    unfold ww; rw [ind_neg fun h => hg h.1, zero_mul]

theorem sum_ind' (P : α → Prop) : ∑ a, ind (P a) = {a | P a}.ncard := by
  classical
  rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext; simp

/-- **Some background is as good as the mean.** -/
theorem pick (hK : 0 < K) (hq : Tr q) (hN : ∀ a, Nice a → Fr p q L a) (hL : N + N₀ + 3 * m + 13 ≤ L) (h1 : 1 / 2 ≤ sig K N₀)
    (h2 : sig K N₀ ^ (3 * m) ≤ 1 / 64) (g : ℕ) (hg : {a | ¬ Good p q Nice (N + N₀) a}.ncard ≤ g) {W : ℚ} (hW0 : 0 ≤ W)
    (hW : W ≤ (N : ℚ) / 10 - 5 - N * (2 ^ (N + 1) * (25 * ((N₀ + 1) / K)))) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → α) (bs : ι → List Bool), Fam p q z bs (N + N₀) L ∧ (∀ i, ∀ y ∈ run p q (z i) (bs i), Nice y) ∧
      ((Fintype.card α : ℚ) - g) * W / ((2 ^ (N + 1) * 2 ^ (N + 1) * (2 * (3 * m + 12) + 1) : ℕ) + 1)
        - Fintype.card α * (sig K N₀ ^ (3 * m) * (N₀ / K)) / 3 - g * (N₀ / K)
        - N₀ * (g * (1 / K) + Fintype.card α * (25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K)))) - 3 * (Fintype.card α * (1 / K)) ≤
      (val q (univ.biUnion fun i => (rl p q z bs i).toFinset) : ℚ) / 3 - 3 * Fintype.card ι := by
  classical
  set Δ : ℕ := 2 ^ (N + 1) * 2 ^ (N + 1) * (2 * (3 * m + 12) + 1) with hΔ
  set n : ℚ := ((Fintype.card α : ℕ) : ℚ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK
  have hg' : (({a | ¬ Good p q Nice (N + N₀) a}.ncard : ℕ) : ℚ) ≤ g := by exact_mod_cast hg
  -- the quantity
  let Φ : (α → Fin K) → ℚ := fun ω => (∑ c, ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ)) * (1 / 3) + (∑ z, ww p q Nice N N₀ m ω z) * (1 / (Δ + 1))
    - N₀ * ∑ a, ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a) - 3 * ∑ a, ind ((ω a).val = 0)
  have hΔ0 : (0 : ℚ) < (Δ : ℚ) + 1 := by positivity
  have e1 : -(n * (sig K N₀ ^ (3 * m) * (N₀ / K))) - 3 * (g * (N₀ / K)) ≤ Ex (fun ω : α → Fin K => ∑ c, ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ)) := by
    rw [Ex_sum]
    have hs : 0 ≤ sig K N₀ ^ (3 * m) * (N₀ / K) := mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
    have h3 : ∀ c, -(sig K N₀ ^ (3 * m) * (N₀ / K)) - ind (¬ Good p q Nice (N + N₀) c) * (N₀ / K) ≤
        Ex (fun ω : α → Fin K => ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ)) := by
      intro c
      by_cases h : Good p q Nice (N + N₀) c
      · rw [ind_neg (not_not.2 h), zero_mul, sub_zero]
        exact ee_mean hK ((hN c (h [] (by simp))).at (by omega))
      · rw [ind_pos h, one_mul]
        have h4 := Ex_mono (f := fun ω : α → Fin K => (-1) * ind (c ∈ Oc p q N₀ ω)) (g := fun ω => ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ)) fun ω => by
          have : (-1 : ℚ) ≤ ee (up q (Oc p q N₀ ω) c) := by exact_mod_cast ee_ge _
          nlinarith [ind_nonneg (c ∈ Oc p q N₀ ω)]
        rw [Ex_smul] at h4
        have h5 := occ_mean (p := p) (q := q) hK N₀ c
        linarith
    refine le_trans ?_ (sum_le_sum fun c _ => h3 c)
    rw [sum_sub_distrib, ← sum_mul, sum_ind', sum_const, card_univ, nsmul_eq_mul]
    have h6 := mul_le_mul_of_nonneg_right hg' (show (0 : ℚ) ≤ N₀ / K by positivity)
    have h7 : (0 : ℚ) ≤ g * (N₀ / K) := by positivity
    linarith
  have e2 : (n - g) * W ≤ Ex (fun ω : α → Fin K => ∑ z, ww p q Nice N N₀ m ω z) := by
    rw [Ex_sum]
    refine le_trans ?_ (sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left hW (ind_nonneg _)).trans (ww_mean hK hN hL h1 h2 z))
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hW0
    have h3 : ∑ a : α, ind (Good p q Nice (N + N₀) a) + ∑ a : α, ind (¬ Good p q Nice (N + N₀) a) = n := by
      rw [← sum_add_distrib, hn, ← card_univ, card_eq_sum_ones]; push_cast
      refine sum_congr rfl fun a _ => ?_
      by_cases h : Good p q Nice (N + N₀) a
      · rw [ind_pos h, ind_neg (not_not.2 h)]; norm_num
      · rw [ind_neg h, ind_pos h]; norm_num
    rw [sum_ind' fun a => ¬ Good p q Nice (N + N₀) a] at h3
    linarith
  have e3 : Ex (fun ω : α → Fin K => ∑ a, ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a)) ≤ g * (1 / K) + n * (25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K))) := by
    rw [Ex_sum]
    refine (sum_le_sum fun a _ => lost_mean hK a).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_ind', sum_const, card_univ, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hg' (by positivity)) le_rfl
  have e4 : Ex (fun ω : α → Fin K => ∑ a, ind ((ω a).val = 0)) = n * (1 / K) := by
    rw [Ex_sum, sum_congr rfl fun a _ => Ex_one hK a, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨ω, hω⟩ := exists_ge hK Φ
  have e5 : Ex Φ = Ex (fun ω : α → Fin K => ∑ c, ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ)) * (1 / 3) + Ex (fun ω : α → Fin K => ∑ z, ww p q Nice N N₀ m ω z) * (1 / (Δ + 1))
      - N₀ * Ex (fun ω : α → Fin K => ∑ a, ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a)) - 3 * Ex (fun ω : α → Fin K => ∑ a, ind ((ω a).val = 0)) := by
    have mr : ∀ (f : (α → Fin K) → ℚ) (c : ℚ), Ex (fun ω => f ω * c) = Ex f * c := fun f c => by
      rw [mul_comm (Ex f), ← Ex_smul]; congr 1; funext ω; ring
    show Ex (fun ω => _ * _ + _ * _ - _ * _ - _ * _) = _
    rw [Ex_sub, Ex_sub, Ex_add, mr, mr, Ex_smul, Ex_smul]
  -- one class of ways
  obtain ⟨I, hI, hw⟩ := exists_class (Near p q N (3 * m + 12)) (fun a b h => h.symm) Δ (near_card N (3 * m + 12)) (ww p q Nice N N₀ m ω)
  obtain ⟨H, nice⟩ := rows_fam (ω := ω) hN hL hI
  refine ⟨Ix p q Nice N N₀ ω I, inferInstance, zz p q Nice N N₀ ω I, bb p q Nice N N₀ m ω I, H, nice, ?_⟩
  have hv := rows_val (ω := ω) hq hN hL hI
  set Sa := univ.biUnion fun i => (rl p q (zz p q Nice N N₀ ω I) (bb p q Nice N N₀ m ω I) i).toFinset
  have v1 : (val q (univ.filter fun c => c ∈ Oc p q N₀ ω) : ℚ) = ∑ c, ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ) := by
    unfold val
    rw [show ((univ.filter fun c => c ∈ Oc p q N₀ ω : Finset α) : Set α) = Oc p q N₀ ω by ext; simp, Int.cast_sum, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [ind_pos h, one_mul]
    · rw [ind_neg h, zero_mul]
  have v2 : ∑ z ∈ I, ww p q Nice N N₀ m ω z = ∑ z ∈ univ.filter (Tst p q Nice N N₀ ω I), (Gs p q N₀ m ω N z - 5) := by
    rw [sum_filter, ← sum_filter_add_sum_filter_not univ (fun z => z ∈ I) (fun z => if Tst p q Nice N N₀ ω I z then _ else _)]
    rw [sum_eq_zero (s := univ.filter fun z => ¬ z ∈ I) fun z hz => ite_eq_right fun h => (mem_filter.1 hz).2 h.1, add_zero]
    rw [show (univ.filter fun z => z ∈ I) = I by ext; simp]
    refine sum_congr rfl fun z hz => ?_
    unfold ww
    split_ifs with h
    · rw [ind_pos h.2, one_mul]
    · rw [ind_neg fun h' => h ⟨hz, h'⟩, zero_mul]
  have v3 : ∑ z ∈ univ.filter (Tst p q Nice N N₀ ω I), (Gs p q N₀ m ω N z - 5) = ∑ z ∈ univ.filter (Tst p q Nice N N₀ ω I), (Gs p q N₀ m ω N z - 2)
      - 3 * (univ.filter (Tst p q Nice N N₀ ω I)).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  have v4 : (Fintype.card (Ix p q Nice N N₀ ω I) : ℚ) ≤ ∑ a, ind ((ω a).val = 0) + (univ.filter (Tst p q Nice N N₀ ω I)).card := by
    have h3 : Fintype.card (Ix p q Nice N N₀ ω I) = (univ.filter (Ret p q Nice N N₀ ω)).card + (univ.filter (Tst p q Nice N N₀ ω I)).card := by
      rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    rw [h3, Nat.cast_add, ← sum_ind univ (Ret p q Nice N N₀ ω)]
    have := sum_le_sum fun a (_ : a ∈ (univ : Finset α)) => ind_mono (fun h : Ret p q Nice N N₀ ω a => h.1)
    linarith
  have v5 : ((univ.filter fun a => (ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a).card : ℚ) = ∑ a, ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a) := (sum_ind _ _).symm
  have hw : (∑ z, ww p q Nice N N₀ m ω z) * (1 / (Δ + 1)) ≤ ∑ z ∈ I, ww p q Nice N N₀ m ω z := by
    rw [mul_one_div, div_le_iff₀ hΔ0]; linarith
  have s1 := mul_le_mul_of_nonneg_right e2 (show (0 : ℚ) ≤ 1 / (Δ + 1) by positivity)
  have s2 := mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg (α := ℚ) N₀)
  have s3 : (n - g) * W / ((Δ : ℚ) + 1) = (n - g) * W * (1 / (Δ + 1)) := by ring
  rw [v1, v5] at hv
  rw [e5] at hω
  simp only [Φ] at hω
  rw [s3]
  linarith

end Pancake.FT.Scat
