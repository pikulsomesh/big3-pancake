import PancakeBounds.ScatterMain

/-!
# Rows inside a set

`pick_in`: the choice of rows when only the pancakes of a set `A₁` may start a row. The gain is counted on `A₂`, the losses on `A₀ ⊇ A₁ ⊇ A₂`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.FT Pancake.FT.Restart Finset Equiv

variable {α : Type} {p q : Perm α} [Fintype α] [DecidableEq α] {K : ℕ} {Nice : α → Prop} {N N₀ m L : ℕ}

open Classical in
/-- only the starts in `A` count -/
noncomputable def cutTo (A : Set α) (hK : 1 < K) (ω : α → Fin K) : α → Fin K := fun a => if a ∈ A then ω a else ⟨1, hK⟩

theorem cutTo_in {A : Set α} (hK : 1 < K) (ω : α → Fin K) {a : α} (h : a ∈ A) : cutTo A hK ω a = ω a := by unfold cutTo; simp [h]
theorem cutTo_zero {A : Set α} (hK : 1 < K) (ω : α → Fin K) {a : α} (h : (cutTo A hK ω a).val = 0) : a ∈ A ∧ (ω a).val = 0 := by
  unfold cutTo at h
  split_ifs at h with h1
  exact ⟨h1, h⟩

/-- a bound for what a way brings -/
noncomputable def lo (p q : Perm α) (N N₀ m : ℕ) (ω : α → Fin K) (z : α) : ℚ := Gs p q N₀ m ω N z - 5 - N * ind (Cf2 p q N N₀ ω z)

theorem lo_mean (hK : 0 < K) (hL : N + N₀ + 3 * m + 13 ≤ L) (h1 : 1 / 2 ≤ sig K N₀) (h2 : sig K N₀ ^ (3 * m) ≤ 1 / 64) {z : α} (H : Fr p q L z) :
    (N : ℚ) / 10 - 5 - N * (2 ^ (N + 1) * (25 * ((N₀ + 1) / K))) ≤ Ex (fun ω : α → Fin K => lo p q N N₀ m ω z) := by
  unfold lo
  rw [Ex_sub, Ex_sub, Ex_const hK, Ex_smul]
  have h4 := Gs_mean hK h1 h2 N z (H.mono (by omega))
  have h5 := mul_le_mul_of_nonneg_left (cf2_mean (p := p) (q := q) (N := N) (N₀ := N₀) hK z) (Nat.cast_nonneg (α := ℚ) N)
  linarith

theorem pick_in (hK : 1 < K) (hq : Tr q) (hN : ∀ a, Nice a → Fr p q L a) (hL : N + N₀ + 3 * m + 13 ≤ L) (h1 : 1 / 2 ≤ sig K N₀)
    (h2 : sig K N₀ ^ (3 * m) ≤ 1 / 64) {A₀ A₁ A₂ : Set α} (h21 : A₂ ⊆ A₁) (hgood : ∀ a ∈ A₁, Good p q Nice (N + N₀) a)
    (h10 : ∀ a ∈ A₁, ∀ i < N₀, ((p * q) ^ i) a ∈ A₀) (h20 : A₂ ⊆ A₀)
    (hback : ∀ z ∈ A₂, ∀ u : List ℤ, u.length ≤ N → (∀ e ∈ u, |e| = 1) → ∀ d : ℤ, |d| ≤ (3 * m : ℕ) → ∀ x ∈ Hit p q N₀ ((q ^ d) (Wd p q u z)), x ∈ A₁)
    {W : ℚ} (hW0 : 0 ≤ W) (hW : W ≤ (N : ℚ) / 10 - 5 - N * (2 ^ (N + 1) * (25 * ((N₀ + 1) / K)))) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → α) (bs : ι → List Bool), Fam p q z bs (N + N₀) L ∧ (∀ i, ∀ y ∈ run p q (z i) (bs i), Nice y) ∧
      (A₂.ncard : ℚ) * W / ((2 ^ (N + 1) * 2 ^ (N + 1) * (2 * (3 * m + 12) + 1) : ℕ) + 1)
        - A₂.ncard * (sig K N₀ ^ (3 * m) * (N₀ / K)) / 3 - (A₀ \ A₂).ncard * (N₀ / K)
        - N₀ * (A₁.ncard * (25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K)))) - 3 * (A₁.ncard * (1 / K)) ≤
      (val q (univ.biUnion fun i => (rl p q z bs i).toFinset) : ℚ) / 3 - 3 * Fintype.card ι := by
  classical
  have hK' : 0 < K := by omega
  set Δ : ℕ := 2 ^ (N + 1) * 2 ^ (N + 1) * (2 * (3 * m + 12) + 1) with hΔ
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK'
  let ct : (α → Fin K) → α → Fin K := cutTo A₁ hK
  have ctz : ∀ ω a, (ct ω a).val = 0 → a ∈ A₁ ∧ (ω a).val = 0 := fun ω a h => cutTo_zero hK ω h
  have oc : ∀ M ω y, y ∈ Oc p q M (ct ω) → y ∈ Oc p q M ω := by
    rintro M ω y ⟨x, h, h'⟩; exact ⟨x, h, (ctz ω x h').2⟩
  have good2 : ∀ z ∈ A₂, Good p q Nice (N + N₀) z := fun z hz => hgood z (h21 hz)
  have free2 : ∀ z ∈ A₂, Fr p q L z := fun z hz => hN z (good2 z hz [] (by simp))
  -- near a point of `A₂` nothing is lost
  have agree : ∀ z ∈ A₂, ∀ u : List ℤ, u.length ≤ N → (∀ e ∈ u, |e| = 1) → ∀ ω, ∀ x ∈ Win p q N₀ m (Wd p q u z), ct ω x = ω x := by
    intro z hz u hu hu' ω x hx
    obtain ⟨d, -, hd, h⟩ := mem_win hx
    exact cutTo_in hK ω (hback z hz u hu hu' d hd x h)
  have eG : ∀ z ∈ A₂, ∀ ω, Gs p q N₀ m (ct ω) N z = Gs p q N₀ m ω N z := by
    intro z hz ω
    refine Gs_on N₀ m N z (ct ω) ω ?_
    rintro x ⟨u, -, h3, h4, h5⟩
    exact agree z hz u h3 h4 ω x h5
  have eL : ∀ c ∈ A₂, ∀ ω, lowf p q N₀ m c (ct ω) = lowf p q N₀ m c ω := by
    intro c hc ω
    refine lowf_on N₀ m c (ct ω) ω ?_
    rintro x (h | h)
    · exact cutTo_in hK ω (hback c hc [] (by simp) (by simp) 0 (by simp) x (by simpa [Wd] using h))
    · exact agree c hc [] (by simp) (by simp) ω x (.inr h)
  -- lower bounds for the four sums
  let φ₁ : (α → Fin K) → ℚ := fun ω => ∑ c, (ind (c ∈ A₂) * lowf p q N₀ m c ω - ind (c ∈ A₀ \ A₂) * ind (c ∈ Oc p q N₀ ω))
  let φ₂ : (α → Fin K) → ℚ := fun ω => ∑ z, ind (z ∈ A₂) * lo p q N N₀ m ω z
  let φ₃ : (α → Fin K) → ℚ := fun ω => ∑ a, ind (a ∈ A₁) * ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a)
  let φ₄ : (α → Fin K) → ℚ := fun ω => ∑ a, ind (a ∈ A₁) * ind ((ω a).val = 0)
  let Φ : (α → Fin K) → ℚ := fun ω => φ₁ ω * (1 / 3) + φ₂ ω * (1 / (Δ + 1)) - N₀ * φ₃ ω - 3 * φ₄ ω
  have hΔ0 : (0 : ℚ) < (Δ : ℚ) + 1 := by positivity
  have e1 : -(A₂.ncard * (sig K N₀ ^ (3 * m) * (N₀ / K))) - (A₀ \ A₂).ncard * (N₀ / K) ≤ Ex φ₁ := by
    simp only [φ₁]
    rw [Ex_sum]
    have h3 : ∀ c, ind (c ∈ A₂) * -(sig K N₀ ^ (3 * m) * (N₀ / K)) - ind (c ∈ A₀ \ A₂) * (N₀ / K) ≤
        Ex (fun ω : α → Fin K => ind (c ∈ A₂) * lowf p q N₀ m c ω - ind (c ∈ A₀ \ A₂) * ind (c ∈ Oc p q N₀ ω)) := by
      intro c
      rw [Ex_sub, Ex_smul, Ex_smul]
      refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left (occ_mean hK' N₀ c) (ind_nonneg _))
      by_cases h : c ∈ A₂
      · rw [ind_pos h, one_mul, one_mul]; exact lowf_mean hK' ((free2 c h).at (by omega))
      · rw [ind_neg h, zero_mul, zero_mul]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun c _ => h3 c)
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_ind' (fun c => c ∈ A₂), sum_ind' (fun c => c ∈ A₀ \ A₂)]
    simp only [Set.ofPred_mem_eq]; ring
  have e2 : A₂.ncard * W ≤ Ex φ₂ := by
    simp only [φ₂]
    rw [Ex_sum]
    have h3 : ∀ z, ind (z ∈ A₂) * W ≤ Ex (fun ω : α → Fin K => ind (z ∈ A₂) * lo p q N N₀ m ω z) := by
      intro z
      rw [Ex_smul]
      by_cases h : z ∈ A₂
      · have := lo_mean hK' hL h1 h2 (free2 z h)
        exact mul_le_mul_of_nonneg_left (hW.trans this) (ind_nonneg _)
      · rw [ind_neg h, zero_mul, zero_mul]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun z _ => h3 z)
    rw [← sum_mul, sum_ind' (fun c => c ∈ A₂)]; simp only [Set.ofPred_mem_eq]
  have e3 : Ex φ₃ ≤ A₁.ncard * (25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K))) := by
    simp only [φ₃]
    rw [Ex_sum]
    have h3 : ∀ a, Ex (fun ω : α → Fin K => ind (a ∈ A₁) * ind ((ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ ω a)) ≤ ind (a ∈ A₁) * (25 * (N₀ + 1) ^ 2 * (1 / K * (1 / K))) := by
      intro a
      rw [Ex_smul]
      by_cases h : a ∈ A₁
      · have := lost_mean (p := p) (q := q) (Nice := Nice) (N := N) (N₀ := N₀) hK' a
        rw [ind_neg (not_not.2 (hgood a h)), zero_mul, zero_add] at this
        exact mul_le_mul_of_nonneg_left this (ind_nonneg _)
      · rw [ind_neg h, zero_mul, zero_mul]
    refine (sum_le_sum fun a _ => h3 a).trans (le_of_eq ?_)
    rw [← sum_mul, sum_ind' (fun c => c ∈ A₁)]; simp only [Set.ofPred_mem_eq]
  have e4 : Ex φ₄ = A₁.ncard * (1 / K) := by
    simp only [φ₄]
    rw [Ex_sum, sum_congr rfl fun a _ => by rw [Ex_smul, Ex_one hK'], ← sum_mul, sum_ind' (fun c => c ∈ A₁)]; simp only [Set.ofPred_mem_eq]
  obtain ⟨ω, hω⟩ := exists_ge hK' Φ
  have e5 : Ex Φ = Ex φ₁ * (1 / 3) + Ex φ₂ * (1 / (Δ + 1)) - N₀ * Ex φ₃ - 3 * Ex φ₄ := by
    have mr : ∀ (f : (α → Fin K) → ℚ) (c : ℚ), Ex (fun ω => f ω * c) = Ex f * c := fun f c => by
      rw [mul_comm (Ex f), ← Ex_smul]; congr 1; funext ω; ring
    show Ex (fun ω => φ₁ ω * _ + φ₂ ω * _ - _ * φ₃ ω - _ * φ₄ ω) = _
    rw [Ex_sub, Ex_sub, Ex_add, mr, mr, Ex_smul, Ex_smul]
  -- one class of ways
  obtain ⟨I₀, hI₀, hw⟩ := exists_class (Near p q N (3 * m + 12)) (fun a b h => h.symm) Δ (near_card N (3 * m + 12)) (fun z => ind (z ∈ A₂) * lo p q N N₀ m ω z)
  set I := I₀.filter fun z => z ∈ A₂ with hIdef
  have hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ Near p q N (3 * m + 12) a b := fun a ha b hb => hI₀ a (mem_filter.1 ha).1 b (mem_filter.1 hb).1
  have hw : (∑ z, ind (z ∈ A₂) * lo p q N N₀ m ω z) ≤ (Δ + 1) * ∑ z ∈ I, lo p q N N₀ m ω z := by
    refine hw.trans (le_of_eq ?_)
    congr 1
    rw [hIdef, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with h
    · rw [ind_pos h, one_mul]
    · rw [ind_neg h, zero_mul]
  -- on these ways the cut rows do as well
  have hww : ∀ z ∈ I, lo p q N N₀ m ω z ≤ if Tst p q Nice N N₀ (ct ω) I z then Gs p q N₀ m (ct ω) N z - 5 else 0 := by
    intro z hz
    have hz2 := (mem_filter.1 hz).2
    unfold lo
    split_ifs with h
    · rw [eG z hz2 ω]
      have := mul_nonneg (Nat.cast_nonneg (α := ℚ) N) (ind_nonneg (Cf2 p q N N₀ ω z)); linarith
    · have : Cf2 p q N N₀ ω z := by
        by_contra h'
        refine h ⟨hz, good2 z hz2, ?_⟩
        rintro ⟨bs, h3, d, h4, h5⟩
        exact h' ⟨bs, h3, d, h4, oc _ ω _ h5⟩
      rw [ind_pos this]
      linarith [Gs_le (p := p) (q := q) N₀ m ω N z]
  obtain ⟨H, nice⟩ := rows_fam (ω := ct ω) hN hL hI
  refine ⟨Ix p q Nice N N₀ (ct ω) I, inferInstance, zz p q Nice N N₀ (ct ω) I, bb p q Nice N N₀ m (ct ω) I, H, nice, ?_⟩
  have hv := rows_val (ω := ct ω) hq hN hL hI
  set Sa := univ.biUnion fun i => (rl p q (zz p q Nice N N₀ (ct ω) I) (bb p q Nice N N₀ m (ct ω) I) i).toFinset
  have v1 : (val q (univ.filter fun c => c ∈ Oc p q N₀ (ct ω)) : ℚ) = ∑ c, ind (c ∈ Oc p q N₀ (ct ω)) * (ee (up q (Oc p q N₀ (ct ω)) c) : ℚ) := by
    unfold val
    rw [show ((univ.filter fun c => c ∈ Oc p q N₀ (ct ω) : Finset α) : Set α) = Oc p q N₀ (ct ω) by ext; simp, Int.cast_sum, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [ind_pos h, one_mul]
    · rw [ind_neg h, zero_mul]
  have w1 : φ₁ ω ≤ ∑ c, ind (c ∈ Oc p q N₀ (ct ω)) * (ee (up q (Oc p q N₀ (ct ω)) c) : ℚ) := by
    refine sum_le_sum fun c _ => ?_
    by_cases h : c ∈ A₂
    · rw [ind_pos h, one_mul, ind_neg (fun h' : c ∈ A₀ \ A₂ => h'.2 h), zero_mul, sub_zero, ← eL c h ω]
      exact lowf_le N₀ m c (ct ω)
    · rw [ind_neg h, zero_mul, zero_sub]
      by_cases h3 : c ∈ Oc p q N₀ (ct ω)
      · obtain ⟨i, hi, a, h4, h5⟩ := oc_iff.1 h3
        have h6 : c ∈ A₀ := by rw [h5]; exact h10 a (ctz ω a h4).1 i hi
        rw [ind_pos (p := c ∈ A₀ \ A₂) ⟨h6, h⟩, ind_pos (oc _ ω _ h3), ind_pos h3]
        have : (-1 : ℚ) ≤ ee (up q (Oc p q N₀ (ct ω)) c) := by exact_mod_cast ee_ge _
        linarith
      · rw [ind_neg h3, zero_mul]
        have := mul_nonneg (ind_nonneg (c ∈ A₀ \ A₂)) (ind_nonneg (c ∈ Oc p q N₀ ω)); linarith
  have v2 : ∑ z ∈ I, lo p q N N₀ m ω z ≤ ∑ z ∈ univ.filter (Tst p q Nice N N₀ (ct ω) I), (Gs p q N₀ m (ct ω) N z - 5) := by
    refine (sum_le_sum hww).trans (le_of_eq ?_)
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext z; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have v3 : ∑ z ∈ univ.filter (Tst p q Nice N N₀ (ct ω) I), (Gs p q N₀ m (ct ω) N z - 5) = ∑ z ∈ univ.filter (Tst p q Nice N N₀ (ct ω) I), (Gs p q N₀ m (ct ω) N z - 2)
      - 3 * (univ.filter (Tst p q Nice N N₀ (ct ω) I)).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  have ret : ∀ a, Ret p q Nice N N₀ (ct ω) a → a ∈ A₁ ∧ (ω a).val = 0 := fun a h => ctz ω a h.1
  have v4 : (Fintype.card (Ix p q Nice N N₀ (ct ω) I) : ℚ) ≤ φ₄ ω + (univ.filter (Tst p q Nice N N₀ (ct ω) I)).card := by
    have h3 : Fintype.card (Ix p q Nice N N₀ (ct ω) I) = (univ.filter (Ret p q Nice N N₀ (ct ω))).card + (univ.filter (Tst p q Nice N N₀ (ct ω) I)).card := by
      rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
    rw [h3, Nat.cast_add, ← sum_ind univ (Ret p q Nice N N₀ (ct ω))]
    have : ∑ a, ind (Ret p q Nice N N₀ (ct ω) a) ≤ φ₄ ω := sum_le_sum fun a _ => by
      by_cases h : Ret p q Nice N N₀ (ct ω) a
      · rw [ind_pos h, ind_pos (ret a h).1, ind_pos (ret a h).2, one_mul]
      · rw [ind_neg h]; exact mul_nonneg (ind_nonneg _) (ind_nonneg _)
    linarith
  have v5 : ((univ.filter fun a => (ct ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ (ct ω) a).card : ℚ) ≤ φ₃ ω := by
    rw [← sum_ind univ]
    refine sum_le_sum fun a _ => ?_
    by_cases h : (ct ω a).val = 0 ∧ ¬ Ret p q Nice N N₀ (ct ω) a
    · obtain ⟨h3, h4⟩ := ctz ω a h.1
      have h5 : ¬ Ret p q Nice N N₀ ω a := by
        intro h5
        refine h.2 ⟨h.1, h5.2.1, ?_⟩
        rintro ⟨i, hi, j, hj, d, hd, a', h6, h7, h8⟩
        exact h5.2.2 ⟨i, hi, j, hj, d, hd, a', h6, (ctz ω a' h7).2, h8⟩
      rw [ind_pos h, ind_pos h3, ind_pos ⟨h4, h5⟩, one_mul]
    · rw [ind_neg h]; exact mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have hw : φ₂ ω * (1 / (Δ + 1)) ≤ ∑ z ∈ I, lo p q N N₀ m ω z := by
    rw [mul_one_div, div_le_iff₀ hΔ0]
    refine hw.trans (le_of_eq (mul_comm _ _))
  have s1 := mul_le_mul_of_nonneg_right e2 (show (0 : ℚ) ≤ 1 / (Δ + 1) by positivity)
  have s2 := mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg (α := ℚ) N₀)
  have s3 : (A₂.ncard : ℚ) * W / ((Δ : ℚ) + 1) = A₂.ncard * W * (1 / (Δ + 1)) := by ring
  have s4 := mul_le_mul_of_nonneg_left v5 (Nat.cast_nonneg (α := ℚ) N₀)
  have s5 : (0 : ℚ) ≤ (A₀ \ A₂).ncard * (N₀ / K) := by positivity
  rw [v1] at hv
  rw [e5] at hω
  have hω : _ ≤ φ₁ ω * (1 / 3) + φ₂ ω * (1 / (Δ + 1)) - N₀ * φ₃ ω - 3 * φ₄ ω := hω
  rw [s3]
  linarith

end Pancake.FT.Scat
