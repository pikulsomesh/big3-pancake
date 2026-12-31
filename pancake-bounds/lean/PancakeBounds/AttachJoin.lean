import PancakeBounds.AttachCore

/-!
# Statement (J′)

`attach_joining : JStatement`. A start `P` and a target `Q`; the start side makes the pairs `E` in any order; on the target side a policy plays
the agents phase by phase, in a random order inside each phase. About `2 n - |E| - M` flips lead from `P` to `Q`, `M` the mean number of
contacts. The slots, the order and the broken links are chosen together by averaging.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart Finset

variable {α : Type} {GQ E A : Links α} {B N H : ℕ} {h : Fin N → Fin H} {R : Equiv.Perm (Fin N) → Fin N → List (Row α)}

/-- there are at most `n` agents -/
theorem Policy.agents [Fintype α] [DecidableEq α] (O : Policy GQ E A B h R) {Q : Stack α} (hQ : Full Q) (hG : GQ ⊆ links Q) : N ≤ Fintype.card α := by
  classical
  have h1 : ∀ i, ∃ v, ∃ r ∈ R 1 i, v ∈ r := by
    intro i
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (O.act 1 i)
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (O.nonempty 1 i r hr)
    exact ⟨v, r, hr, hv⟩
  choose v r hr hv using h1
  have h2 : (univ : Finset (Fin N)).card ≤ (links Q).toFinset.card :=
    card_le_card_of_injOn (fun i => cut (v i)) (fun i _ => by simpa using hG (O.cut_in (hr i) (hv i)))
      fun i _ j _ e => O.row_index (hr i) (hr j) (hv i) (hv j) e
  rw [card_univ, Fintype.card_fin, ← Set.ncard_eq_toFinset_card'] at h2
  exact h2.trans (links_card hQ)

/-- the surplus of a phase -/
theorem Policy.phase (O : Policy GQ E A B h R) (hG : Matching GQ) (UV : Finset (End α × End α)) (p : Fin H) :
    ∑ i, surp R UV i * ind (h i = p) = (({x | x ∈ UV ∧ InPhase h R p x.2}.ncard : ℕ) : ℚ) - ({x | x ∈ UV ∧ InPhase h R p x.1}.ncard : ℕ) := by
  classical
  have h1 : ∀ e, ∑ i, ind (EndOf R i e) * ind (h i = p) = ind (InPhase h R p e) := by
    intro e
    by_cases h2 : ∃ i, EndOf R i e
    · obtain ⟨i, h2⟩ := h2
      rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hj => by rw [ind_neg fun h3 => hj (O.endOf_uniq hG h3 h2), zero_mul], ind_pos h2, one_mul]
      refine le_antisymm (ind_mono fun h3 => ⟨i, h3, h2⟩) (ind_mono ?_)
      rintro ⟨j, h3, h4⟩
      rwa [← O.endOf_uniq hG h4 h2]
    · rw [ind_neg fun ⟨i, _, h3⟩ => h2 ⟨i, h3⟩]
      exact sum_eq_zero fun i _ => by rw [ind_neg fun h3 => h2 ⟨i, h3⟩, zero_mul]
  have h2 : ∀ pr : End α × End α → End α, (({x | x ∈ UV ∧ InPhase h R p (pr x)}.ncard : ℕ) : ℚ) = ∑ y ∈ UV, ind (InPhase h R p (pr y)) := by
    intro pr
    rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext y; simp
  rw [h2 (·.2), h2 (·.1), ← sum_sub_distrib]
  unfold surp
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← h1, ← h1, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem defect_eq (O : Policy GQ E A B h R) (hG : Matching GQ) (UV : Finset (End α × End α)) :
    defect h R UV = ∑ p, |∑ i, surp R UV i * ind (h i = p)| := by
  unfold defect; exact sum_congr rfl fun p _ => by rw [O.phase hG]

/-- **The surplus of the slots in the mean.** -/
theorem slots_mean {m : ℕ} (c : Fin N → ℚ) {b θ : ℚ} (hb : ∀ i, |c i| ≤ b) (hθ : 0 < θ) :
    ∑ f : Fin N → Fin m, ∑ j : Fin (H * m), |∑ i, c i * ind (finProdFinEquiv (h i, f i) = j)| ≤
      Fintype.card (Fin N → Fin m) * (∑ p, |∑ i, c i * ind (h i = p)| + H * m * θ + m * (N * b ^ 2) / θ) := by
  classical
  have e1 : ∀ (f : Fin N → Fin m), ∑ j : Fin (H * m), |∑ i, c i * ind (finProdFinEquiv (h i, f i) = j)| =
      ∑ p : Fin H, ∑ t : Fin m, |∑ i, (c i * ind (h i = p)) * ind (f i = t)| := by
    intro f
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => sum_congr rfl fun t _ => ?_
    congr 1; refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc]; congr 1
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h1 : h i = p <;> by_cases h2 : f i = t <;> simp [ind, h1, h2]
  rw [sum_congr rfl fun f _ => e1 f, sum_comm]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [univ_eq_empty, sum_empty, sum_const_zero]; positivity
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  set Φ : ℚ := ((Fintype.card (Fin N → Fin m) : ℕ) : ℚ) with hΦ
  have e2 : ∀ p : Fin H, ∑ f : Fin N → Fin m, ∑ t : Fin m, |∑ i, (c i * ind (h i = p)) * ind (f i = t)| ≤
      Φ * (|∑ i, c i * ind (h i = p)| + m * θ + m * (∑ i, (c i * ind (h i = p)) ^ 2) / θ) := by
    intro p
    rw [sum_comm]
    refine (sum_le_sum fun t _ => slot_mean (fun i => c i * ind (h i = p)) t hθ).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hΦ]
    refine le_of_eq ?_
    field_simp
  refine (sum_le_sum fun p _ => e2 p).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sum_add_distrib, sum_add_distrib, ← sum_div]
  have e3 : ∑ p, ∑ i, (c i * ind (h i = p)) ^ 2 ≤ N * b ^ 2 := by
    rw [sum_comm]
    calc _ ≤ ∑ _i : Fin N, b ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_eq_single_of_mem (h i) (mem_univ _) fun p _ hp => by rw [ind_neg hp.symm]; ring, ind_pos rfl, mul_one]
          exact sq_le_sq' (by linarith [abs_le.1 (hb i)]) (abs_le.1 (hb i)).2
      _ = _ := by simp
  have e4 : (m : ℚ) * (∑ p, ∑ i, (c i * ind (h i = p)) ^ 2) / θ ≤ m * (N * b ^ 2) / θ := by gcongr
  rw [mul_sum] at e4
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

theorem surp_le (UV : Finset (End α × End α))
    (h1 : ∀ i, (∑ y ∈ UV, ind (EndOf R i y.2) ≤ (2 * B : ℕ)) ∧ ∑ y ∈ UV, ind (EndOf R i y.1) ≤ (2 * B : ℕ)) (i : Fin N) :
    |surp R UV i| ≤ 2 * B := by
  obtain ⟨h2, h3⟩ := h1 i
  have h4 : 0 ≤ ∑ y ∈ UV, ind (EndOf R i y.2) := sum_nonneg fun _ _ => ind_nonneg _
  have h5 : 0 ≤ ∑ y ∈ UV, ind (EndOf R i y.1) := sum_nonneg fun _ _ => ind_nonneg _
  push_cast at h2 h3
  unfold surp; rw [sum_sub_distrib, abs_le]; constructor <;> linarith

theorem mean_le [Fintype α] [DecidableEq α] (O : Policy GQ E A B h R) {P : Stack α} (hP : Full P) (hA : A ⊆ links P) : mean R ≤ Fintype.card α := by
  unfold mean
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have : ∀ σ, (made R σ : ℚ) ≤ Fintype.card α := by
    intro σ
    have h1 : {l | ∃ i, ∃ r ∈ R σ i, l ∈ contacts r} ⊆ links P := by rintro l ⟨i, r, hr, hl⟩; exact hA (O.arrow σ i r hr l hl)
    exact_mod_cast (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (links_card hP)
  refine (sum_le_sum fun σ _ => this σ).trans ?_
  simp [mul_comm]

theorem exists_large {a e : ℚ} (he : 0 < e) : ∃ k : ℕ, 0 < k ∧ a / k ≤ e := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|a| / e)
  have h0 : (0 : ℚ) < k := lt_of_le_of_lt (by positivity) hk
  refine ⟨k, by exact_mod_cast h0, ?_⟩
  rw [div_le_iff₀ h0]
  rw [div_lt_iff₀ he] at hk
  linarith [le_abs_self a]

set_option maxHeartbeats 1000000 in
/-- **Theorem (J′).** -/
theorem attach_joining : JStatement := by
  classical
  obtain ⟨c, hc, hcore⟩ := core
  refine ⟨c, hc, fun B D H ε hε => ?_⟩
  -- the constants
  set W : ℚ := c * (B + 1) + c + 1 with hW
  have hW0 : 0 < W := by positivity
  set e : ℚ := ε / (10 * W) with he
  have he0 : 0 < e := by positivity
  have heW : W * e * 10 = ε := by rw [he]; field_simp
  obtain ⟨r, hr0, hr⟩ := exists_large (a := 1) he0
  obtain ⟨K, hK0, hK⟩ := exists_large (a := 2 * B + 1) he0
  obtain ⟨q, hq0, hq⟩ := exists_large (a := r * (8 * B * K)) he0
  obtain ⟨T, hT0, hT⟩ := exists_large (a := 4 * B ^ 3) he0
  set m₀ := r * q
  set m := m₀ + q with hm
  obtain ⟨C, hC, n₀, hcore⟩ := hcore B D H m T (ε / 2) (by positivity) hT0
  set θ₀ : ℚ := e / (H * m + 1) with hθ₀
  have hθ₀0 : 0 < θ₀ := by positivity
  have hθe : H * m * θ₀ ≤ e := by
    rw [hθ₀, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set C₂ : ℚ := c * (m * (2 * B) ^ 2 / θ₀) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C + C₂ + 3 * n₀ + 3, by positivity, ?_⟩
  intro α _ _ P Q GP GQ E A L UV ops N h R hP hQ hGP hGQ hLP hLQ hEA SP O
  set n := Fintype.card α with hn
  have hEn : E.ncard ≤ n := (Set.ncard_le_ncard (O.keep.trans hGQ) (Set.toFinite _)).trans (links_card hQ)
  have hdef0 : 0 ≤ defect h R UV := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hsmall : n < n₀ ∨ n = 0
  · -- few pancakes
    obtain ⟨k, h1, h2⟩ := near_sort hP hQ
    refine ⟨k, h1, ?_⟩
    have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links Q) (t := links P)) (Set.toFinite _)).trans (links_card hQ)
    have h4 : k ≤ 3 * n₀ + 3 := by omega
    have h5 := mean_le O hP (SP.arrow.trans hGP)
    have h6 : (E.ncard : ℚ) ≤ n := by exact_mod_cast hEn
    have h7 : (k : ℚ) ≤ 3 * n₀ + 3 := by exact_mod_cast h4
    have h8 : 0 ≤ c * ((L : ℚ) + 1) := by positivity
    have h9 : 0 ≤ c * defect h R UV := by positivity
    have h10 : 0 ≤ ε * n := by positivity
    linarith
  rw [not_or, not_lt] at hsmall
  have hn0 : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hsmall.2
  have hG : ∃ T, Full T ∧ Realizes T GQ := ⟨Q, hQ, hGQ⟩
  have mQ := Matching.of_real hG
  have hNn : N ≤ n := O.agents hQ hGQ
  have hNn' : (N : ℚ) ≤ n := by exact_mod_cast hNn
  let lk : Equiv.Perm (Fin N) → (Fin N → Fin m) → Fin N → Finset (Sym2 (End α)) := fun π f i =>
    ((R (ord f π) i).flatten.map cut).toFinset ∪ ((R (ord f π) i).flatMap contacts).toFinset
  have hlk : ∀ π f i, ((lk π f i).card : ℚ) ≤ 2 * B := by
    intro π f i
    have h1 := O.size (ord f π) i
    have h2 := card_union_le ((R (ord f π) i).flatten.map cut).toFinset ((R (ord f π) i).flatMap contacts).toFinset
    have h3 := List.toFinset_card_le ((R (ord f π) i).flatten.map cut)
    have h4 := (List.toFinset_card_le ((R (ord f π) i).flatMap contacts)).trans (flatMap_contacts_length _)
    rw [List.length_map] at h3
    have : (lk π f i).card ≤ 2 * B := by simp only [lk]; omega
    exact_mod_cast this
  let conn : Equiv.Perm (Fin N) → Fin m → (Fin N → Fin m) → (Sym2 (End α) → Fin K) → Fin N → Fin N → Prop := fun π j f x i i' =>
    Share GQ h R π {l | (x l).val = 0} j f i i'
  let bad : (Fin N → Fin m) → Equiv.Perm (Fin N) → (Sym2 (End α) → Fin K) → Fin N → Prop := fun f π x i => BadS m₀ h (lk π) (conn π) f x i
  set Φ : ℚ := ((Fintype.card (Fin N → Fin m) : ℕ) : ℚ) with hΦ
  set Γ : ℚ := ((Fintype.card (Sym2 (End α) → Fin K) : ℕ) : ℚ) with hΓ
  set Ψ : ℚ := ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℚ) with hΨ
  have hΨ0 : 0 < Ψ := by rw [hΨ]; exact_mod_cast Fintype.card_pos
  haveI : Nonempty (Fin K) := ⟨⟨0, hK0⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hΦ0 : 0 < Φ := by rw [hΦ]; exact_mod_cast Fintype.card_pos
  have hΓ0 : 0 < Γ := by rw [hΓ]; exact_mod_cast Fintype.card_pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hqq : (0 : ℚ) < q := by exact_mod_cast hq0
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr0
  -- the agents that are given up
  have avBad : ∀ π, ∑ f, ∑ x, ∑ i, ind (bad f π x i) ≤ n * (Φ * Γ * (3 * e)) := by
    intro π
    refine (bad_mean (m₀ := m₀) (m₁ := q) hK0 hq0 (2 * B) n (8 * B * K) (by positivity) h (lk π) (hlk π) (by simpa using hNn') (by positivity) (conn π)
      (fun j x i i' h1 h2 f f' h3 h4 h5 h6 h7 h8 => O.late π _ j h1 h2 f f' h3 h4 h5 h6 h7 h8)
      (fun j f i => O.meet_mean hG hK0 π j f i)).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn0.le
    have a1 : (q : ℚ) / ((m₀ : ℕ) + q) ≤ e := by
      refine le_trans ?_ hr
      rw [div_le_div_iff₀ (by positivity) hrq]
      simp only [m₀]; push_cast; nlinarith
    have a2 : (2 * B : ℚ) / K ≤ e := le_trans (by gcongr; linarith) hK
    have a3 : ((m₀ : ℕ) : ℚ) * (8 * B * K) / q ^ 2 ≤ e := by
      refine le_trans (le_of_eq ?_) hq
      simp only [m₀]; push_cast; field_simp
    linarith
  -- the broken pairs
  have avE : ∑ x : Sym2 (End α) → Fin K, ((E ∩ {l | (x l).val = 0}).ncard : ℚ) ≤ n * (Γ * e) := by
    have e1 : ∀ x : Sym2 (End α) → Fin K, ((E ∩ {l | (x l).val = 0}).ncard : ℚ) = ∑ l ∈ E.toFinset, ind ((x l).val = 0) := by
      intro x; rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext l; simp
    rw [sum_congr rfl fun x _ => e1 x, sum_comm]
    have e2 : ∀ l : Sym2 (End α), ∑ x : Sym2 (End α) → Fin K, ind ((x l).val = 0) = Γ / K := fun l => by
      rw [eq_div_iff hKq.ne', mul_comm]; exact cut_mean hK0 l
    rw [sum_congr rfl fun l _ => e2 l, sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
    have e3 : (1 : ℚ) / K ≤ e := le_trans (by gcongr; linarith [show (0 : ℚ) ≤ 2 * B by positivity]) hK
    calc _ ≤ (n : ℚ) * (Γ / K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hEn) (by positivity)
      _ = n * (Γ * (1 / K)) := by ring
      _ ≤ _ := by gcongr
  -- the surplus of the slots
  have avS : ∑ f : Fin N → Fin m, ∑ j : Fin (H * m), |∑ i, surp R UV i * ind (finProdFinEquiv (h i, f i) = j)| ≤
      Φ * (defect h R UV + e * n + m * (2 * B) ^ 2 / θ₀) := by
    refine (slots_mean (h := h) (surp R UV) (surp_le UV (SP.agent O ⟨P, hP, hGP⟩)) (θ := θ₀ * n) (by positivity)).trans ?_
    rw [← defect_eq O mQ]
    refine mul_le_mul_of_nonneg_left ?_ hΦ0.le
    have a1 : H * m * (θ₀ * n) ≤ e * n := by rw [← mul_assoc]; gcongr
    have a2 : (m : ℚ) * (N * (2 * B) ^ 2) / (θ₀ * n) ≤ m * (2 * B) ^ 2 / θ₀ := by
      rw [div_le_div_iff₀ (by positivity) hθ₀0]
      have : (N : ℚ) * (m * (2 * B) ^ 2 * θ₀) ≤ n * (m * (2 * B) ^ 2 * θ₀) := mul_le_mul_of_nonneg_right hNn' (by positivity)
      linarith
    linarith
  -- one good choice
  let val : (Fin N → Fin m) × Equiv.Perm (Fin N) × (Sym2 (End α) → Fin K) → ℚ := fun z =>
    c * (B + 1) * ∑ i, ind (bad z.1 z.2.1 z.2.2 i) + c * ((E ∩ {l | (z.2.2 l).val = 0}).ncard : ℚ) +
      c * ∑ j : Fin (H * m), |∑ i, surp R UV i * ind (finProdFinEquiv (h i, z.1 i) = j)| - made R (ord z.1 z.2.1)
  set V : ℚ := c * (B + 1) * (n * (3 * e)) + c * (n * e) + c * (defect h R UV + e * n + m * (2 * B) ^ 2 / θ₀) - mean R with hV
  have total : ∑ z, val z ≤ ∑ _z : (Fin N → Fin m) × Equiv.Perm (Fin N) × (Sym2 (End α) → Fin K), V := by
    have t0 : ∑ _z : (Fin N → Fin m) × Equiv.Perm (Fin N) × (Sym2 (End α) → Fin K), V = Φ * Ψ * Γ * V := by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, nsmul_eq_mul]; push_cast; rw [← hΦ, ← hΨ, ← hΓ]; ring
    have t1 : ∑ f, ∑ π, ∑ x, ∑ i, ind (bad f π x i) ≤ Φ * Ψ * Γ * (n * (3 * e)) := by
      rw [sum_comm]
      refine (sum_le_sum fun π _ => avBad π).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul, ← hΨ]; ring
    have t2 : ∑ _f : Fin N → Fin m, ∑ _π : Equiv.Perm (Fin N), ∑ x : Sym2 (End α) → Fin K, ((E ∩ {l | (x l).val = 0}).ncard : ℚ) ≤
        Φ * Ψ * Γ * (n * e) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← hΦ, ← hΨ]
      calc _ ≤ Φ * (Ψ * (n * (Γ * e))) := by gcongr
        _ = _ := by ring
    have t3 : ∑ f : Fin N → Fin m, ∑ _π : Equiv.Perm (Fin N), ∑ _x : Sym2 (End α) → Fin K,
        ∑ j : Fin (H * m), |∑ i, surp R UV i * ind (finProdFinEquiv (h i, f i) = j)| ≤
        Φ * Ψ * Γ * (defect h R UV + e * n + m * (2 * B) ^ 2 / θ₀) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, ← hΓ, ← hΨ]
      calc _ ≤ Ψ * (Γ * (Φ * (defect h R UV + e * n + m * (2 * B) ^ 2 / θ₀))) := by gcongr
        _ = _ := by ring
    have t4 : ∑ f : Fin N → Fin m, ∑ π : Equiv.Perm (Fin N), ∑ _x : Sym2 (End α) → Fin K, (made R (ord f π) : ℚ) = Φ * Ψ * Γ * mean R := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [sum_congr rfl fun f _ => (mul_sum ..).symm, ← mul_sum, ord_mean fun σ => (made R σ : ℚ)]
      unfold mean
      rw [← hΦ, ← hΨ, ← hΓ]; field_simp
    rw [t0, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, val, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [t4, hV]
    have u1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ c * (B + 1) by positivity)
    have u2 := mul_le_mul_of_nonneg_left t2 hc
    have u3 := mul_le_mul_of_nonneg_left t3 hc
    linarith
  obtain ⟨⟨f, π, x⟩, -, hz⟩ := exists_le_of_sum_le (univ_nonempty) total
  set good : Set (Fin N) := {i | ¬ bad f π x i} with hgood
  obtain ⟨k, hk, hkb⟩ := hcore α hsmall.1 P Q GP GQ E A L UV ops N h R hP hQ hGP hGQ hLP hLQ hEA SP O f π {l | (x l).val = 0} good
    (by
      intro i hi r hr
      constructor
      · rintro l ⟨v, hv, rfl⟩ h1
        exact hi (.inr (.inl ⟨cut v, mem_union_left _ (List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_flatten.2 ⟨r, hr, hv⟩))), h1⟩))
      · intro l hl h1
        exact hi (.inr (.inl ⟨l, mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨r, hr, hl⟩)), h1⟩)))
    (by
      intro i hi i' h1 h2 h3 h4
      exact hi (.inr (.inr ⟨i', h1, h2, h3, h4⟩)))
  refine ⟨k, hk, hkb.trans ?_⟩
  have g1 : ((goodᶜ.ncard : ℕ) : ℚ) = ∑ i, ind (bad f π x i) := by
    rw [sum_ind, ← Set.ncard_coe_finset]; congr 2; ext i; simp [hgood]
  rw [g1]
  simp only [val] at hz
  have g2 : 2 * B * (N * (B * (2 * B))) / T ≤ e * n := by
    calc 2 * B * (N * (B * (2 * B))) / T = N * (4 * (B : ℚ) ^ 3 / T) := by ring
      _ ≤ n * e := by gcongr
      _ = _ := mul_comm _ _
  have g3 := mul_le_mul_of_nonneg_left g2 hc
  have g4 : 10 * (c * (B + 1) * (n * (3 * e)) + c * (n * e) + c * (e * n) + c * (e * n)) ≤ 5 * (ε * n) := by
    rw [← heW, hW]
    have : 0 ≤ c * (B + 1) * (e * n) := by positivity
    have : 0 ≤ c * (e * n) := by positivity
    have : 0 ≤ e * n := by positivity
    nlinarith
  rw [hV] at hz
  have g5 : c * (defect h R UV + e * n + m * (2 * B) ^ 2 / θ₀) = c * defect h R UV + c * (e * n) + C₂ := by rw [hC₂]; ring
  rw [g5] at hz
  have g6 : (0 : ℚ) ≤ 3 * n₀ + 3 := by positivity
  linarith

end Pancake.FT.Att
