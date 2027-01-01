import ThreeSmall.Tree
import ThreeLift.Final

/-! A reflection and any number of rotations in `⟨aba, c⟩ ∩ a⟨aba, c⟩a`, and `|abac|/|K₀|` odd and small
(`THIRD_ODD.md`). -/

namespace ThreeSmall

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ThreeRefl
open Dense (ColCommon)
open Reflection (Fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **From trees in the quotient to the group.** `D = ⟨aba, c⟩`, `K₀` is the group of all powers of `abac` in
`D ∩ aDa`, and `D ∩ aDa` also contains a reflection `r` of `D`, `r = (c·aba)ᵏ·aba` modulo `K₀`. If
`m = |abac|/|K₀| > 1` is odd and every group with such an overlap `{1, r'}`, the same `m`, and a turn `n` that is `±k`
modulo `m` has a tree of hexagons, then the Cayley graph has a Hamilton cycle. -/
theorem overlap_of_trees {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀) {L : ℕ}
    (hL : ColCommon a (Subgroup.closure {a * b * a, c}) L ∨
      2 ^ (orderOf (a * b * a * c) / Nat.card K₀).primeFactors.card ≤ L)
    (h4 : ∀ n, 0 < n → 2 * n < orderOf (a * b * a * c) / Nat.card K₀ → Room (orderOf (a * b * a * c) / Nat.card K₀) n L)
    (hT : ∀ (Q : Type u) [Group Q] [Fintype Q] (a' b' c' : Q) (D' : Subgroup Q) (χ' : Q →* ℤˣ) (r' : Q) (n : ℕ),
      Pts a' b' c' D' → Invs a' b' c' → χ' a' = -1 → χ' b' = -1 → χ' c' = -1 → Fl a' b' c' D' χ' r' n →
      orderOf (c' * b') = orderOf (a * b * a * c) / Nat.card K₀ → 2 * n < orderOf (c' * b') →
      Nat.card D' = 2 * orderOf (c' * b') → ColCommon a' D' L → Even (Nat.card (Q ⧸ D')) →
      ((orderOf (c' * b') : ℤ) ∣ n - k ∨ (orderOf (c' * b') : ℤ) ∣ n + k) → HasTree a' b' c' D' χ' n) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {a * b * a, c}))
  swap
  · exact hamilton_cycle_of_odd_index a b c ha hb hc hab hac hbc hgen h3 (Nat.not_even_iff_odd.1 hv)
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have xt : χ (a * b * a) = -1 := by rw [map_mul, map_mul, xa, xb]; decide
  have ata' : a * (a * b * a) * a = b := by
    rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
  have haD : a ∉ Subgroup.closure {a * b * a, c} := by
    intro h
    have h0 : b ∈ Subgroup.closure {a * b * a, c} := by
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ h
        (Subgroup.subset_closure (by simp) : a * b * a ∈ Subgroup.closure {a * b * a, c})) h
      rwa [ata'] at this
    have h1 : Subgroup.closure {a * b * a, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      exacts [h, h0, Subgroup.subset_closure (by simp)]
    have h2 : Nat.card (G ⧸ Subgroup.closure {a * b * a, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  obtain ⟨t, ht⟩ : ∃ t, t = a * b * a := ⟨_, rfl⟩
  rw [← ht] at xt hr hrot har hK ho hk hL h4 hT hv haD
  have t1 : t ≠ 1 := fun h => by rw [h, map_one] at xt; exact absurd xt (by decide)
  have tc1 : t * c ≠ 1 := fun h => by
    -- then `D` has two elements, and `b = ata` is one of them
    have t2 : t * t = 1 := by rw [ht, show a * b * a * (a * b * a) = a * b * (a * a) * (b * a) by simp only [mul_assoc],
      I.a2, mul_one, show a * b * (b * a) = a * (b * b) * a by simp only [mul_assoc], I.b2, mul_one, I.a2]
    have h2 : c = t := mul_left_cancel (h.trans t2.symm)
    have hr' : r = c := by
      obtain ⟨z, h5 | h5⟩ := (HardCase.mem_dihedral t2 I.c2).1 hr
      · exact absurd (h5 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z) hrot
      · rw [h5, h, one_zpow, one_mul]
    rw [hr', h2, ht, ata'] at har
    rw [ht] at t2
    obtain ⟨z, h5 | h5⟩ := (HardCase.mem_dihedral t2 t2).1 har <;> rw [t2, one_zpow] at h5
    · rw [h5, orderOf_one] at hb; exact absurd hb (by decide)
    · rw [one_mul] at h5
      -- `b = aba` gives `(ab)² = 1`, so `ab = 1`
      have h6 : a * b * (a * b) = 1 := by
        calc a * b * (a * b) = a * b * a * b := by simp only [mul_assoc]
          _ = 1 := by rw [← h5, I.b2]
      have h7 : (a * b) ^ 3 = a * b := by rw [pow_succ, pow_two, h6, one_mul]
      rw [h3] at h7
      exact hab (mul_right_cancel (h7.symm.trans I.b2.symm))
  have tc : t ≠ c := fun h => tc1 (by rw [h, I.c2])
  obtain ⟨It, Jt, It', Jt', ata, btb, hat, hta, H, H'⟩ := third ht I braid hgen haD t1 tc
  have t2 := It.b2
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have h2 : (r * t) ^ 2 ∉ K₀ := sq_notMem_of_odd t2 I.c2 ata H'.a_notMem hr hrot har I.a2 hK ho
  obtain ⟨Q, _, _, π, χ', n, hker, htcK, S, E, hord, hD, hcard⟩ := exists_quot H It xa xt xc hr hrot har hK h2
  rw [hord] at h4 hT hL ho
  rw [← hcard] at hv
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ K₀ := fun x => by rw [← MonoidHom.mem_ker, hker]
  rw [← hker] at htcK
  have hLq : ColCommon (π a) ((Subgroup.closure {t, c}).map π) L := by
    rcases hL with hL | hL
    · exact ReflDense.col_quot S.surj (S.ker.trans (ReflEvenCore.zpowers_le H It xa xt xc)) hL
    · exact ReflLift.col_mono (ReflLift.col_odd S.H' S.xa' S.xb' S.xc' E ho) hL
  -- the turn is `k` modulo `m`
  have hnk : (orderOf (π c * π t) : ℤ) ∣ n - k := by
    have e1 : π r * ((π c * π t) ^ k * π t) = 1 := by
      have := (hK1 _).2 hk
      simpa only [map_mul, map_zpow] using this
    have e2 : (π c * π t) ^ k * π t * ((π c * π t) ^ k * π t) = 1 := by
      have h5 : π t * (π c * π t) ^ k * π t = ((π c * π t) ^ k)⁻¹ := by
        have h6 : π t * (π c * π t) * (π t)⁻¹ = (π c * π t)⁻¹ := by
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_left S.H'.b2, inv_eq_of_mul_eq_one_left S.H'.c2, ← mul_assoc, mul_assoc _ (π t),
            S.H'.b2, mul_one]
        have h7 : ∀ j : ℤ, π t * (π c * π t) ^ j * (π t)⁻¹ = ((π c * π t) ^ j)⁻¹ := fun j => by
          rw [← conj_zpow, h6, inv_zpow]
        have h8 := h7 k
        rwa [inv_eq_of_mul_eq_one_left S.H'.b2] at h8
      calc (π c * π t) ^ k * π t * ((π c * π t) ^ k * π t) = (π c * π t) ^ k * (π t * (π c * π t) ^ k * π t) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h5, mul_inv_cancel]
    have e3 : π r = (π c * π t) ^ k * π t := mul_right_cancel (e1.trans e2.symm)
    have e4 : (π c * π t) ^ (n : ℤ) = (π c * π t) ^ k := by
      rw [zpow_natCast]; exact mul_right_cancel (E.eq.symm.trans e3)
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, e4, mul_inv_cancel]
  rcases Nat.lt_or_ge (2 * n) (orderOf (π c * π t)) with h | h
  · obtain ⟨p, hp⟩ := by
      have := cycle_up_of_tree S E hLq (h4 n E.n0 h) hv
        (hT Q (π a) (π t) (π c) _ χ' (π r) n S.H' S.I' S.xa' S.xb' S.xc' E rfl h hD hLq hv (Or.inl hnk)) 1
      rw [ata] at this; exact this
    exact ⟨1, p, by convert hp⟩
  · have S' : Down b t c (Subgroup.closure {t, c}) χ π ((Subgroup.closure {t, c}).map π) χ' :=
      down_of H' Jt xb xt xc S.surj S.ker htcK S.χπ
    have tD' : π t ∈ (Subgroup.closure {t, c}).map π := Subgroup.mem_map_of_mem π tD
    have hat' : π a * π t = π t * π b := by rw [← map_mul, hat, map_mul]
    have hta' : π t * π a = π b * π t := by rw [← map_mul, hta, map_mul]
    have E' := fl_swap S.H'.b2 S.H'.c2 tD' S.xb' hat' hta' E
    have h5 := E.n2
    have h6 := E.nm
    have hL' : ColCommon (π b) ((Subgroup.closure {t, c}).map π) L :=
      col_swap tD' S.H'.b2 (by rw [hta', mul_assoc, S.H'.b2, mul_one]) hLq
    obtain ⟨p, hp⟩ := by
      have := cycle_up_of_tree S' E' hL' (h4 _ E'.n0 (by omega)) hv
        (hT Q (π b) (π t) (π c) _ χ' _ _ S'.H' S'.I' S'.xa' S'.xb' S'.xc' E' rfl (by omega) hD hL' hv (Or.inr (by
          obtain ⟨j, hj⟩ := hnk
          refine ⟨1 - j, ?_⟩
          rw [Nat.cast_sub h6.le, mul_sub, mul_one, ← hj]; ring))) 1
      rw [btb, Set.insert_comm] at this; exact this
    exact ⟨1, p, by convert hp⟩

/-- The theorem if every turn that can occur is prime to `m`. -/
private theorem third_of_turn {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    (hL : (orderOf (a * b * a * c) / Nat.card K₀).primeFactors.card ≤ 2 ∨
      ColCommon a (Subgroup.closure {a * b * a, c}) 2)
    {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀)
    (cop : ∀ n : ℕ, 0 < n → 2 * n < orderOf (a * b * a * c) / Nat.card K₀ →
      (((orderOf (a * b * a * c) / Nat.card K₀ : ℕ) : ℤ) ∣ n - k ∨
        ((orderOf (a * b * a * c) / Nat.card K₀ : ℕ) : ℤ) ∣ n + k) →
      Nat.Coprime n (orderOf (a * b * a * c) / Nat.card K₀)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h1 : (orderOf (a * b * a * c) / Nat.card K₀).primeFactors.card ≤ 1 ∨
      ColCommon a (Subgroup.closure {a * b * a, c}) 2
  · refine overlap_of_trees (L := 2) ha hb hc hab hac hbc hgen h3 hr hrot har hK ho hk
      (h1.symm.imp_right fun h => (Nat.pow_le_pow_right two_pos h).trans (by norm_num)) (fun n n0 h2n => ?_) ?_
    · obtain ⟨j, hj⟩ := ho
      rw [hj] at h2n ⊢
      rcases Nat.lt_or_ge j 3 with h | h
      · have : n = 1 ∨ j = 2 ∧ n = 2 := by omega
        rcases this with rfl | ⟨rfl, rfl⟩
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)]
      · exact Or.inl (by omega)
    intro Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hm h2n hD hL hv hkn
    rw [hm] at hkn
    exact tree_coprime H I xa xb xc E h2n hD (Or.inl hL) (by rw [hm]; exact cop n E.n0 (by rwa [← hm]) hkn) hv
  · push Not at h1
    have hw := hL.resolve_right h1.2
    have h15 : 15 ≤ orderOf (a * b * a * c) / Nat.card K₀ := by
      by_contra h
      have h6 : ∀ m < 15, Odd m → m.primeFactors.card ≤ 1 := by decide +kernel
      exact absurd (h6 _ (by omega) ho) (not_le.2 h1.1)
    refine overlap_of_trees (L := 4) ha hb hc hab hac hbc hgen h3 hr hrot har hK ho hk
      (Or.inr ((Nat.pow_le_pow_right two_pos hw).trans (by norm_num))) (fun n _ _ => Or.inl (by omega)) ?_
    intro Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hm h2n hD hL hv hkn
    rw [hm] at hkn
    exact tree_coprime H I xa xb xc E h2n hD (Or.inr ⟨hL, by rwa [hm], by rwa [hm]⟩)
      (by rw [hm]; exact cop n E.n0 (by rwa [← hm]) hkn) hv

/-- **The turn is prime to `m`.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`. Let
`D = ⟨aba, c⟩`, let `K₀` be the group of all powers of `abac` in `D ∩ aDa`, and let `D ∩ aDa` also contain a reflection
`r` of `D`, `r = (c·aba)ᵏ·aba` modulo `K₀`. If `m = |abac|/|K₀|` is odd, `k` is prime to `m`, and `m` has at most
two prime factors or two points (cosets of `D`) on a common hexagon have at most two common neighbours, then the Cayley
graph has a Hamilton cycle. There is no condition on `|K₀|`, `|ac|`, `|bc|` or on the overlaps of `⟨a, c⟩` and
`⟨b, c⟩`. -/
theorem hamilton_cycle_of_third_coprime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    (hL : (orderOf (a * b * a * c) / Nat.card K₀).primeFactors.card ≤ 2 ∨
      ColCommon a (Subgroup.closure {a * b * a, c}) 2)
    {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀)
    (hco : IsCoprime k (orderOf (a * b * a * c) / Nat.card K₀ : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine third_of_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK ho hL hk fun n _ _ h => ?_
  rw [← Nat.isCoprime_iff_coprime]
  rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show (n : ℤ) = k + (orderOf (a * b * a * c) / Nat.card K₀ : ℕ) * j by omega]; exact hco.add_mul_left_left j
  · rw [show (n : ℤ) = -k + (orderOf (a * b * a * c) / Nat.card K₀ : ℕ) * j by omega]
    exact hco.neg_left.add_mul_left_left j

/-- A reflection is `(c·aba)ᵏ·aba` for some `k`. -/
lemma exists_turn {G : Type u} [Group G] {t c r : G} (t2 : t * t = 1) (c2 : c * c = 1) {K₀ : Subgroup G}
    (hr : r ∈ Subgroup.closure {t, c}) (hrot : r ∉ Subgroup.zpowers (t * c)) : ∃ k : ℤ, r * ((c * t) ^ k * t) ∈ K₀ := by
  obtain ⟨z, h1 | h1⟩ := (HardCase.mem_dihedral t2 c2).1 hr
  · exact absurd (h1 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z) hrot
  · refine ⟨-z + 1, ?_⟩
    have h2 : (c * t) ^ (-z + 1) * t = (t * c) ^ z * c := by
      rw [zpow_add_one, mul_assoc, mul_assoc c t t, t2, mul_one, zpow_neg, ← inv_zpow, mul_inv_rev,
        inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left c2]
    have h3 : r * r = 1 := by
      rw [h1]
      have h4 : ∀ j : ℤ, c * (t * c) ^ j * c = ((t * c) ^ j)⁻¹ := fun j => by
        have h5 : c * (t * c) * c⁻¹ = (t * c)⁻¹ := by
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left c2]
          simp only [mul_assoc]; rw [c2, mul_one]
        have h6 := conj_zpow (a := c) (b := t * c) (i := j)
        rw [h5, inv_zpow, inv_eq_of_mul_eq_one_left c2] at h6
        exact h6.symm
      calc (t * c) ^ z * c * ((t * c) ^ z * c) = (t * c) ^ z * (c * (t * c) ^ z * c) := by simp only [mul_assoc]
        _ = 1 := by rw [h4, mul_inv_cancel]
    rw [h2, ← h1, h3]; exact K₀.one_mem

lemma aba_sq {G : Type u} [Group G] {a b : G} (a2 : a * a = 1) (b2 : b * b = 1) : a * b * a * (a * b * a) = 1 := by
  calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
    _ = 1 := by rw [a2, mul_one, mul_assoc a b b, b2, mul_one, a2]

/-- **`m` is a prime.** No condition on the turn is left. -/
theorem hamilton_cycle_of_third_prime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (hp : (orderOf (a * b * a * c) / Nat.card K₀).Prime) (ho : orderOf (a * b * a * c) / Nat.card K₀ ≠ 2) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨k, hk⟩ := exists_turn (K₀ := K₀) (aba_sq I.a2 I.b2) I.c2 hr hrot
  refine third_of_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK (hp.odd_of_ne_two ho)
    (Or.inl (by rw [hp.primeFactors, Finset.card_singleton]; omega)) hk fun n n0 h2n _ => ?_
  exact (Nat.coprime_of_lt_prime n0.ne' (by omega) hp).symm

/-- **Two common neighbours, or a prime power, from `25` on** (and `23`). Any turn. -/
theorem hamilton_cycle_of_third_two_common {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (h23 : 23 ≤ orderOf (a * b * a * c) / Nat.card K₀) (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    (hL : (orderOf (a * b * a * c) / Nat.card K₀).primeFactors.card ≤ 1 ∨
      ColCommon a (Subgroup.closure {a * b * a, c}) 2) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨k, hk⟩ := exists_turn (K₀ := K₀) (aba_sq I.a2 I.b2) I.c2 hr hrot
  refine overlap_of_trees (L := 2) ha hb hc hab hac hbc hgen h3 hr hrot har hK ho hk
    (hL.symm.imp_right fun h => (Nat.pow_le_pow_right two_pos h).trans (by norm_num)) (fun n _ _ => Or.inl (by omega)) ?_
  intro Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hm h2n hD hL hv _
  rcases Nat.lt_or_ge 40 (orderOf (c' * b')) with h | h
  · exact tree_tiny H I xa xb xc E h2n hD hL (Or.inl ⟨le_rfl, h⟩) hv
  · obtain ⟨j, hj⟩ := ho
    exact tree_mini H I xa xb xc E h2n hD hL ⟨le_rfl, by omega, h⟩ hv

end ThreeSmall
