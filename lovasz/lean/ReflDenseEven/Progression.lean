import ReflDense.Alg

/-! Many solutions `e` of `(sᵉx)³ = 1` contain a whole progression with bounded difference. -/

namespace ReflDenseEven

open Finset ReflDense

section
variable {G : Type*} [Group G] {s x : G}

/-- Two solutions `e, e + t` give all `e + tk` if `sᵗ` and `(xsx)ᵗ` commute. -/
theorem sol_of_commute (hx : x * x = 1) {e t : ℤ} (h0 : Sol s x e) (h1 : Sol s x (e + t))
    (c : Commute ((x * s * x) ^ t) (s ^ t)) (k : ℤ) : Sol s x (e + t * k) := by
  have sh := h0.shift hx h1
  have e1 : (x * s * x) ^ e = s ^ (-e) * x * s ^ (-e) := by rw [← conj_pow hx]; exact h0
  unfold Sol
  rw [conj_pow hx]
  set v := x * s * x with hv
  set A := s ^ t with hA
  set B := v ^ t with hB
  have h9 : (v ^ e)⁻¹ * A ^ (-k) * v ^ e = A ^ k * B ^ k := by
    have h := conj_zpow (i := -k) (a := (v ^ e)⁻¹) (b := A)
    rw [inv_inv, sh, ← mul_inv_rev, inv_zpow', neg_neg, c.mul_zpow, (c.zpow_zpow k k).eq] at h
    exact h.symm
  rw [show (-(e + t * k) : ℤ) = t * (-k) + -e by ring]
  nth_rw 2 [show t * (-k) + -e = -e + t * (-k) by ring]
  rw [zpow_add v, zpow_add s, zpow_add s (-e), zpow_mul, zpow_mul, ← hA, ← hB]
  calc v ^ e * B ^ k = v ^ e * (A ^ k * B ^ k * A ^ (-k)) := by
        rw [← (c.zpow_zpow k k).eq, mul_assoc (B ^ k), ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = A ^ (-k) * v ^ e * A ^ (-k) := by rw [← h9]; group
    _ = A ^ (-k) * (s ^ (-e) * x * s ^ (-e)) * A ^ (-k) := by rw [← e1]
    _ = _ := by simp only [mul_assoc]

end

/-- Many numbers below `m`: two pairs with the same small difference, not far from each other. -/
lemma two_pairs {m K : ℕ} (hK : 0 < K) (A : Finset ℕ) (hA : ∀ a ∈ A, a < m) (h : m ≤ K * A.card)
    (hm : 72 * K ^ 5 < m) : ∃ a d g, 0 < d ∧ d < 2 * K ∧ 0 < g ∧ g ≤ 18 * K ^ 3 ∧
      a ∈ A ∧ a + d ∈ A ∧ a + g ∈ A ∧ a + g + d ∈ A := by
  have k1 : K ≤ K ^ 2 := by nlinarith
  have k2 : K ^ 2 ≤ K ^ 3 := by nlinarith [Nat.pow_pos (n := 2) hK]
  -- blocks of length `2K`
  let B := range (m / (2 * K) + 1)
  let F : ℕ → Finset ℕ := fun i => A.filter fun a => a / (2 * K) = i
  let S := B.filter fun i => 2 ≤ (F i).card
  have h1 : A.card = ∑ i ∈ B, (F i).card := card_eq_sum_card_fiberwise fun a ha =>
    mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hA a ha).le)))
  have hF : ∀ i, (F i).card ≤ 2 * K := fun i => by
    have : F i ⊆ Ico (i * (2 * K)) (i * (2 * K) + 2 * K) := fun a ha => by
      have h2 := (mem_filter.1 ha).2
      have h3 := Nat.div_add_mod a (2 * K)
      have h4 := Nat.mod_lt a (show 0 < 2 * K by omega)
      rw [h2, mul_comm] at h3
      exact mem_Ico.2 ⟨by omega, by omega⟩
    exact (card_le_card this).trans (by simp)
  have h2 : A.card ≤ B.card + 2 * K * S.card := by
    rw [h1, card_eq_sum_ones B, mul_comm, ← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := hF i
    split_ifs <;> omega
  -- a pair in each block with two elements
  have h3 : ∀ i ∈ S, ∃ p : ℕ × ℕ, p.1 ∈ F i ∧ p.1 + p.2 ∈ F i ∧ 0 < p.2 ∧ p.2 < 2 * K := by
    intro i hi
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (mem_filter.1 hi).2
    have key : ∀ a b, a ∈ F i → b ∈ F i → a < b →
        ∃ p : ℕ × ℕ, p.1 ∈ F i ∧ p.1 + p.2 ∈ F i ∧ 0 < p.2 ∧ p.2 < 2 * K := by
      intro a b ha hb hab
      refine ⟨(a, b - a), ha, by simpa [Nat.add_sub_cancel' hab.le] using hb, by simp; omega, ?_⟩
      have h2 := (mem_filter.1 ha).2
      have h2' := (mem_filter.1 hb).2
      have h3 := Nat.div_add_mod a (2 * K)
      have h4 := Nat.div_add_mod b (2 * K)
      have h5 := Nat.mod_lt b (show 0 < 2 * K by omega)
      rw [h2] at h3; rw [h2'] at h4
      change b - a < 2 * K
      omega
    rcases Nat.lt_or_gt_of_ne hab with h | h
    exacts [key a b ha hb h, key b a hb ha h]
  choose! p hp1 hp2 hp3 hp4 using h3
  -- two blocks with the same difference in the same group of `8K²` blocks
  let f : ℕ → ℕ × ℕ := fun i => ((p i).2, i / (8 * K ^ 2))
  have q0 : 0 < 8 * K ^ 2 := by positivity
  have hB : B.card = m / (2 * K) + 1 := card_range _
  obtain ⟨i, hi, i', hi', hne, hf⟩ : ∃ i ∈ S, ∃ i' ∈ S, i ≠ i' ∧ f i = f i' := by
    refine exists_ne_map_eq_of_card_lt_of_maps_to
      (t := range (2 * K) ×ˢ range (m / (2 * K) / (8 * K ^ 2) + 1)) ?_ fun i hi => ?_
    · rw [card_product, card_range, card_range]
      set M := m / (2 * K) with hM
      set N := M / (8 * K ^ 2) with hN
      have n1 : N * (8 * K ^ 2) ≤ M := Nat.div_mul_le_self _ _
      have n2 : M * (2 * K) ≤ m := Nat.div_mul_le_self _ _
      by_contra hcon
      push Not at hcon
      rw [hB] at h2
      have n3 : K * A.card ≤ K * (M + 1 + 2 * K * (2 * K * (N + 1))) :=
        Nat.mul_le_mul_left _ (h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcon) _))
      have n4 : K * (M + 1 + 2 * K * (2 * K * (N + 1))) =
          K * M + K + 4 * K ^ 3 + K * (N * (4 * K ^ 2)) := by ring
      have n5 : 2 * (K * (N * (4 * K ^ 2))) ≤ K * M := by
        calc 2 * (K * (N * (4 * K ^ 2))) = K * (N * (8 * K ^ 2)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ n1
      have n6 : 2 * (K * M) ≤ m := by calc 2 * (K * M) = M * (2 * K) := by ring
                                        _ ≤ m := n2
      have n7 : K ^ 3 ≤ K ^ 5 := Nat.pow_le_pow_right hK (by norm_num)
      omega
    · have h4 := mem_range.1 (mem_filter.1 hi).1
      exact mem_coe.2 (mem_product.2 ⟨mem_range.2 (hp4 i hi),
        mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.1 h4)))⟩)
  have key : ∀ i i', i ∈ S → i' ∈ S → i < i' → f i = f i' → ∃ a d g, 0 < d ∧ d < 2 * K ∧ 0 < g ∧
      g ≤ 18 * K ^ 3 ∧ a ∈ A ∧ a + d ∈ A ∧ a + g ∈ A ∧ a + g + d ∈ A := by
    intro i i' hi hi' hlt hf
    have f1 : (p i).2 = (p i').2 := congrArg Prod.fst hf
    have f2 : i / (8 * K ^ 2) = i' / (8 * K ^ 2) := congrArg Prod.snd hf
    have a1 := mem_filter.1 (hp1 i hi)
    have a2 := mem_filter.1 (hp1 i' hi')
    have b1 := Nat.div_add_mod (p i).1 (2 * K)
    have b2 := Nat.div_add_mod (p i').1 (2 * K)
    have b3 := Nat.mod_lt (p i).1 (show 0 < 2 * K by omega)
    have b4 := Nat.mod_lt (p i').1 (show 0 < 2 * K by omega)
    rw [a1.2] at b1; rw [a2.2] at b2
    have c1 := Nat.div_add_mod i (8 * K ^ 2)
    have c2 := Nat.div_add_mod i' (8 * K ^ 2)
    have c3 := Nat.mod_lt i' q0
    rw [f2] at c1
    have c4 : i' ≤ i + 8 * K ^ 2 := by omega
    have d1 : 2 * K * (i + 1) ≤ 2 * K * i' := Nat.mul_le_mul_left _ hlt
    have d2 : 2 * K * i' ≤ 2 * K * (i + 8 * K ^ 2) := Nat.mul_le_mul_left _ c4
    have d3 : 2 * K * (i + 8 * K ^ 2) = 2 * K * i + 16 * K ^ 3 := by ring
    rw [mul_add, mul_one] at d1
    have d4 : (p i).1 < (p i').1 := by omega
    have d5 : (p i).1 + ((p i').1 - (p i).1) = (p i').1 := Nat.add_sub_cancel' d4.le
    refine ⟨(p i).1, (p i).2, (p i').1 - (p i).1, hp3 i hi, hp4 i hi, by omega, by omega, a1.1,
      (mem_filter.1 (hp2 i hi)).1, by rw [d5]; exact a2.1, ?_⟩
    rw [d5, f1]; exact (mem_filter.1 (hp2 i' hi')).1
  rcases Nat.lt_or_gt_of_ne hne with h | h
  exacts [key i i' hi hi' h hf, key i' i hi' hi h hf.symm]

/-- Many numbers below `m`: two with a small difference divisible by `q`. -/
lemma pair_mod {m K q : ℕ} (hK : 0 < K) (hq : 0 < q) (A : Finset ℕ) (hA : ∀ a ∈ A, a < m)
    (h : m ≤ K * A.card) (hm : 2 * K * q < m) :
    ∃ a k, 0 < k ∧ q * k ≤ 2 * K * q ∧ a ∈ A ∧ a + q * k ∈ A := by
  have L0 : 0 < 2 * K * q := by positivity
  obtain ⟨a, ha, b, hb, hne, hf⟩ : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      (a % q, a / (2 * K * q)) = (b % q, b / (2 * K * q)) := by
    refine exists_ne_map_eq_of_card_lt_of_maps_to
      (t := range q ×ˢ range (m / (2 * K * q) + 1)) ?_ fun a ha => ?_
    · rw [card_product, card_range, card_range]
      by_contra hcon
      push Not at hcon
      have n1 : m / (2 * K * q) * (2 * K * q) ≤ m := Nat.div_mul_le_self _ _
      have n2 := Nat.mul_le_mul_left K hcon
      have n3 : 2 * (K * (q * (m / (2 * K * q) + 1))) = m / (2 * K * q) * (2 * K * q) + 2 * K * q := by
        ring
      omega
    · exact mem_coe.2 (mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hq),
        mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hA a ha).le))⟩)
  have key : ∀ a b, a ∈ A → b ∈ A → a < b → a % q = b % q → a / (2 * K * q) = b / (2 * K * q) →
      ∃ a k, 0 < k ∧ q * k ≤ 2 * K * q ∧ a ∈ A ∧ a + q * k ∈ A := by
    intro a b ha hb hab h1 h2
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab.le).1 h1
    have b1 := Nat.div_add_mod a (2 * K * q)
    have b2 := Nat.div_add_mod b (2 * K * q)
    have b3 := Nat.mod_lt b L0
    rw [h2] at b1
    refine ⟨a, k, Nat.pos_of_ne_zero fun h => ?_, by omega, ha, ?_⟩
    · rw [h, mul_zero] at hk; omega
    · rw [← hk, Nat.add_sub_cancel' hab.le]; exact hb
  have h1 := congrArg Prod.fst hf
  have h2 := congrArg Prod.snd hf
  rcases Nat.lt_or_gt_of_ne hne with h | h
  exacts [key a b ha hb h h1 h2, key b a hb ha h h1.symm h2.symm]

/-- **Many solutions contain a progression.** Let `x² = 1` and let `s` have order `m > 0`. If at least
`m/K` of the numbers `e < m` satisfy `(sᵉx)³ = 1`, then for some `e` and some `t` with
`0 < t ≤ 72 K⁵` all numbers `e + tk` do. -/
theorem exists_progression {G : Type*} [Group G] {s x : G} (hx : x * x = 1) (hm : 0 < orderOf s)
    {K : ℕ} (hK : 0 < K) (A : Finset ℕ) (hA : ∀ e ∈ A, e < orderOf s ∧ Sol s x e)
    (h : orderOf s ≤ K * A.card) :
    ∃ e t : ℕ, 0 < t ∧ t ≤ 72 * K ^ 5 ∧ ∀ k : ℤ, Sol s x (e + t * k) := by
  rcases Nat.lt_or_ge (72 * K ^ 5) (orderOf s) with hlt | hge
  · obtain ⟨a, d, g, d0, d1, g0, g1, h1, h2, h3, h4⟩ := two_pairs hK A (fun a ha => (hA a ha).1) h hlt
    have c := Sol.comm hx (e := (a : ℤ)) (e' := (a : ℤ) + g) (d := (d : ℤ)) (hA _ h1).2
      (by exact_mod_cast (hA _ h2).2) (by exact_mod_cast (hA _ h3).2) (by exact_mod_cast (hA _ h4).2)
    rw [add_sub_cancel_left] at c
    have b : 2 * K * (d * g) ≤ 72 * K ^ 5 := by
      calc 2 * K * (d * g) ≤ 2 * K * (2 * K * (18 * K ^ 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul d1.le g1)
        _ = _ := by ring
    obtain ⟨e, k, k0, k1, e1, e2⟩ := pair_mod hK (Nat.mul_pos d0 g0) A (fun a ha => (hA a ha).1) h
      (lt_of_le_of_lt b hlt)
    refine ⟨e, d * g * k, by positivity, k1.trans b, sol_of_commute hx (hA _ e1).2
      (by exact_mod_cast (hA _ e2).2) ?_⟩
    have := (c.zpow_left (d * k)).zpow_right (g * k)
    rw [← zpow_mul, ← zpow_mul] at this
    rwa [show (g : ℤ) * (d * k) = ((d * g * k : ℕ) : ℤ) by push_cast; ring,
      show (d : ℤ) * (g * k) = ((d * g * k : ℕ) : ℤ) by push_cast; ring] at this
  · obtain ⟨e, he⟩ : A.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; rw [card_empty, mul_zero] at h; omega
    refine ⟨e, orderOf s, hm, hge, fun k => ?_⟩
    have h1 := (hA e he).2
    have h2 : s ^ ((orderOf s : ℤ) * k) = 1 := by
      rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    unfold Sol at h1 ⊢
    rw [neg_add, zpow_add, zpow_add, h2, zpow_neg s (_ * k), h2, inv_one, mul_one, mul_one]
    exact h1

end ReflDenseEven
