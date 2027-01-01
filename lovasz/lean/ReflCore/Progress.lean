import ReflCore.Main

/-! Hamilton cycles, if `D ∩ aDa = {1, r}` for a reflection `r` with `(rb)² ≠ 1`, with no condition on commuting
powers and none on common neighbours. -/

namespace ReflCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflMap
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open EvenRefl (Fl)
open ReflTop (exists_pure lift_exp)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- A solution gives a pure number. -/
lemma pure_of_sol {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {n : ℕ}
    (H : Pts a b c D) (E : Fl a b c D χ r n) {e : ℤ} (h : Sol (c * b) (a * r) e) : Pure a b c (e + n) := by
  have h5 := h.cube (E.xx H)
  unfold Dense.Pure
  rw [show (c * b) ^ (e + n) * (b * a) = (c * b) ^ e * (a * r) by
    rw [E.com, E.eq, ← zpow_natCast (c * b) n]
    simp only [← mul_assoc]
    rw [← zpow_add]]
  exact h5

set_option maxHeartbeats 1000000 in
/-- **One reflection.** `D ∩ aDa = {1, r}` for a reflection `r = (cb)ᵏ b` of `D = ⟨b, c⟩` with `(rb)² ≠ 1`. Put
`m = |bc|`, and let `W = 2 ^ kinds m`, where `kinds m` is the number of odd primes dividing `m`, plus one if `4 ∣ m`.
If `m ≥ 10600 W`, then the Cayley graph has a Hamilton cycle in each of these cases:
* `2|k| + 291 W + 33 ≤ m`;
* `k < 0 < m + 2k` and `27936 W + 3264 ≤ m`;
* `9409 W² + 776 W + 32 ≤ m`. -/
theorem hamilton_cycle_of_cases {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) {W : ℕ} (hW : W = 2 ^ kinds (orderOf (b * c)))
    (hm : 10600 * W ≤ orderOf (b * c))
    (h : (∃ k : ℤ, r = (c * b) ^ k * b ∧ 2 * |k| + 291 * W + 33 ≤ orderOf (b * c)) ∨
      (∃ k : ℤ, r = (c * b) ^ k * b ∧ k < 0 ∧ 0 < orderOf (b * c) + 2 * k ∧ 27936 * W + 3264 ≤ orderOf (b * c)) ∨
      9409 * (W * W) + 776 * W + 32 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have W1 : 1 ≤ W := by rw [hW]; exact Nat.one_le_two_pow
  have W0 : 2 ≤ W := by
    rw [hW]; exact Nat.le_self_pow (fun h => kinds_zero h (by omega)) 2
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have ho : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hrb : r ≠ b := fun h => h2 (by rw [h, H.b2, one_pow])
  obtain ⟨n, E⟩ := EvenRefl.exists_fl H I xa xb xc hr hrot har hrb hfree
  have hK : ∀ x, x ∈ (⊥ : Subgroup G) ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c} := by
    intro x
    rw [Subgroup.mem_bot]
    refine ⟨fun h => ?_, fun h => hfree x h.1 h.2⟩
    rw [h, mul_one, I.a2]; exact ⟨one_mem _, one_mem _⟩
  have hN : orderOf (b * c) / Nat.card (⊥ : Subgroup G) = orderOf (c * b) := by
    rw [Subgroup.card_bot, Nat.div_one, ho]
  rw [ho] at hm h hW
  have hnm := E.nm
  have n0 := E.n0
  -- the exponents of `r`
  have hdv : ∀ M : ℤ, r = (c * b) ^ M * b → (orderOf (c * b) : ℤ) ∣ M - n := fun M h => by
    have h5 : (c * b) ^ M = (c * b) ^ n := mul_right_cancel (h.symm.trans E.eq)
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, h5, zpow_natCast, mul_inv_cancel]
  have hlift : ∀ M : ℤ, r * ((c * b) ^ M * b) ∈ (⊥ : Subgroup G) → (orderOf (c * b) : ℤ) ∣ M - n := fun M h =>
    hdv M (mul_left_cancel (E.sq.trans (Subgroup.mem_bot.1 h).symm))
  have hP : ∀ p : ℕ, ((c * b) ^ p * (b * a)) ^ 3 ∈ (⊥ : Subgroup G) ↔ Pure a b c (p : ℤ) := fun p => by
    unfold Dense.Pure; rw [Subgroup.mem_bot, zpow_natCast]
  have hk : ∃ k : ℤ, r = (c * b) ^ k * b ∧ |k| = (min n (orderOf (c * b) - n) : ℕ) ∧ 2 * n ≠ orderOf (c * b) := by
    have k3 : 2 * n ≠ orderOf (c * b) := fun h => h2 (by
      rw [E.eq, mul_assoc, H.b2, mul_one, ← pow_mul, mul_comm n, h, pow_orderOf_eq_one])
    rcases lt_or_gt_of_ne k3 with h | h
    · exact ⟨n, by rw [zpow_natCast]; exact E.eq, by rw [abs_of_nonneg (by omega)]; omega, k3⟩
    · refine ⟨n - orderOf (c * b), ?_, by rw [abs_of_nonpos (by omega)]; omega, k3⟩
      rw [zpow_sub, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, inv_one, mul_one]; exact E.eq
  obtain ⟨k, k1, k2, k3⟩ := hk
  -- the solutions
  have xx := E.xx H
  have : NeZero (orderOf (c * b)) := ⟨by omega⟩
  set S := solZ (c * b) (a * r) (orderOf (c * b)) with hS
  have hL : ColCommon a (Subgroup.closure {b, c}) S.card := EvenFull.col_sol H xa xb xc E
  have hn : Sol (c * b) (a * r) (n : ℤ) := by
    have := (EvenFull.sol_pure H E (EvenFull.pure_zero H E)).neg xx
    rwa [zero_sub, neg_neg] at this
  have hF : ∀ e ∈ S.image ZMod.val, e < orderOf (c * b) ∧ Sol (c * b) (a * r) (e : ℤ) := fun e he => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
  have cF : (S.image ZMod.val).card = S.card := Finset.card_image_of_injective _ (ZMod.val_injective _)
  have wide : 20 * S.card + 21 ≤ orderOf (c * b) →
      2 * min n (orderOf (c * b) - n) + 3 * S.card + 33 ≤ orderOf (c * b) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := fun h h' =>
    hamilton_cycle_of_wide ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL (by omega) (by omega)
      ⟨k, k1, by omega⟩
  -- few solutions
  by_cases hsW : S.card ≤ 97 * W ∧ 9409 * (W * W) + 776 * W + 32 ≤ orderOf (c * b)
  · obtain ⟨s1, s2⟩ := hsW
    have q1 := Nat.mul_le_mul s1 s1
    have q2 : 97 * W * (97 * W) = 9409 * (W * W) := by ring
    exact ReflFine.hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL (by omega)
      (by omega) (by omega)
  -- `r` is close to `b`
  by_cases hs1 : 16 * min n (orderOf (c * b) - n) + 32 ≤ orderOf (c * b)
  · exact ReflBlow.hamilton_cycle_of_close_reflection ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 (by omega)
      ⟨k, k1, by omega⟩
  -- the order is even
  by_cases hodd : Odd (orderOf (b * c))
  · exact ReflFine.hamilton_cycle_of_odd ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hodd (by omega) (by omega)
  rw [ho] at hodd
  have hev : ∀ p : ℤ, Pure a b c p → Even p := fun p hp => by
    by_contra hcon
    rw [Int.not_even_iff_odd] at hcon
    refine hodd ?_
    have h1 := ReflLow.one_of_odd xx (EvenFull.free_rel H xa xb xc E) (EvenFull.sol_pure H E hp) hn
      (by rwa [sub_add_cancel])
    have h4 := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h5 : Odd ((p - n - n) * (p - n + n)) := by
      rw [sub_add_cancel]
      refine Odd.mul ?_ hcon
      obtain ⟨u, hu⟩ := hcon; exact ⟨u - n, by linarith⟩
    obtain ⟨u, hu⟩ := h4
    rw [hu] at h5
    exact_mod_cast (Int.odd_mul.1 h5).1
  have chain : ∀ j : ℕ, 0 < j → Pure a b c j → 96 * (j + 1) ≤ orderOf (c * b) →
      32 * (j + 1) ≤ min n (orderOf (c * b) - n) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    intro j j0 hj h4 h5
    refine ReflBlow.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0
      (by exact_mod_cast hev _ hj) ((hP j).2 hj) (by rw [hN]; exact h4) (fun M hM => ?_) fun p o h => ?_
    · have := (lift_exp hnm (hlift M hM)).1
      omega
    · exact Nat.not_even_iff_odd.2 o (by exact_mod_cast hev _ ((hP p).1 h))
  -- the small turn, if `r` is before the half
  have near : (∃ k : ℤ, r = (c * b) ^ k * b ∧ k < 0 ∧ 0 < orderOf (c * b) + 2 * k ∧
      27936 * W + 3264 ≤ orderOf (c * b)) → orderOf (c * b) < 2 * n ∧ Pure a b c ((2 * n - orderOf (c * b) : ℕ) : ℤ) := by
    rintro ⟨k, k1, k2, k3, -⟩
    obtain ⟨t, ht⟩ := hdv k k1
    have m0 : (0 : ℤ) < orderOf (c * b) := by omega
    have e : n = orderOf (c * b) + k := by
      rcases lt_trichotomy t (-1) with h | rfl | h
      · have : (orderOf (c * b) : ℤ) * t ≤ orderOf (c * b) * (-2) := mul_le_mul_of_nonneg_left (by omega) m0.le
        omega
      · omega
      · have : (orderOf (c * b) : ℤ) * 0 ≤ orderOf (c * b) * t := mul_le_mul_of_nonneg_left (by omega) m0.le
        omega
    refine ⟨by omega, ?_⟩
    have h4 := pure_of_sol H E hn
    unfold Dense.Pure at h4 ⊢
    rwa [show ((2 * n - orderOf (c * b) : ℕ) : ℤ) = n + n + (-1) * orderOf (c * b) by omega, zpow_add, zpow_mul,
      zpow_comm, zpow_natCast _ (orderOf (c * b)), pow_orderOf_eq_one, one_zpow, mul_one]
  have hk1 : ∀ k : ℤ, r = (c * b) ^ k * b → (min n (orderOf (c * b) - n) : ℕ) ≤ |k| := fun k h =>
    (lift_exp hnm (hdv k h)).1
  by_cases hsW2 : S.card ≤ 2 * W
  · by_cases hw : 2 * min n (orderOf (c * b) - n) + 3 * S.card + 33 ≤ orderOf (c * b)
    · exact wide (by omega) hw
    rcases h with ⟨k', l1, l2⟩ | h | h
    · have := hk1 k' l1
      omega
    · obtain ⟨l1, l2⟩ := near h
      obtain ⟨-, -, -, -, l3⟩ := h
      exact chain _ (by omega) l2 (by omega) (by omega)
    · exact absurd ⟨by omega, h⟩ hsW
  -- many solutions: the smallest turn
  rw [hW] at hsW2
  obtain ⟨-, ⟨e₀, d, d0, d1, hd⟩, w, τ, w1, cnt⟩ := ReflBlow.many xx (EvenFull.free_rel H xa xb xc E) rfl
    (by omega) hn (S.image ZMod.val) hF (by rw [cF]; omega)
  rw [← hW] at w1 hsW2
  have hex : ∃ j : ℕ, 0 < j ∧ Pure a b c j := by
    obtain ⟨j, j0, -, hj⟩ := exists_pure H E d0 hd; exact ⟨j, j0, hj⟩
  obtain ⟨j0, hj⟩ := Nat.find_spec hex
  have jle : ∀ j' : ℕ, 0 < j' → Pure a b c j' → Nat.find hex ≤ j' := fun j' h h' => Nat.find_min' hex ⟨h, h'⟩
  have jmin : ∀ (e : ℤ) (d : ℕ), 0 < d →
      (∀ k : ℤ, Sol (c * b) (a * r) (e + d * k)) → Nat.find hex ≤ d := fun e d d0 h => by
    obtain ⟨j', j1, j2, h4⟩ := exists_pure H E d0 h
    exact (jle j' j1 h4).trans j2
  set j := Nat.find hex
  by_cases hs2 : 96 * (j + 1) ≤ orderOf (c * b) ∧ 32 * (j + 1) ≤ min n (orderOf (c * b) - n)
  · exact chain j j0 hj hs2.1 hs2.2
  have hLj : S.card ≤ w * (orderOf (c * b) / j + 1) := by
    have := cnt (S.image fun z => ((z.val : ℕ) : ℤ)) 0 (orderOf (c * b)) j j0 (fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      have := ZMod.val_lt z
      exact ⟨by omega, by omega, (Finset.mem_filter.1 hz).2⟩) fun e d d0 _ h => jmin e d d0 h
    rwa [Finset.card_image_of_injective _ fun z z' h =>
      ZMod.val_injective _ (Nat.cast_injective (R := ℤ) h)] at this
  have hL1 : S.card ≤ 526 * W := by
    have h4 : orderOf (c * b) / j ≤ 525 := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
    have h5 : w * (orderOf (c * b) / j + 1) ≤ W * 526 := Nat.mul_le_mul w1 (by omega)
    omega
  by_cases hw : 2 * min n (orderOf (c * b) - n) + 3 * S.card + 33 ≤ orderOf (c * b)
  · exact wide (by omega) hw
  have hs3 : orderOf (c * b) < 96 * (j + 1) := by omega
  have hL2 : S.card ≤ 97 * W := by
    have h4 : orderOf (c * b) / j ≤ 96 := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul j0]; omega
    have h5 : w * (orderOf (c * b) / j + 1) ≤ W * 97 := Nat.mul_le_mul w1 (by omega)
    omega
  rcases h with ⟨k', l1, l2⟩ | h | h
  · have := hk1 k' l1
    omega
  · obtain ⟨l1, l2⟩ := near h
    obtain ⟨-, -, -, -, l3⟩ := h
    have := jle _ (by omega) l2
    omega
  · exact absurd ⟨hL2, h⟩ hsW

/-- **One reflection, with no other condition.** `D ∩ aDa = {1, r}` for a reflection `r` of `D = ⟨b, c⟩` with
`(rb)² ≠ 1`. If `m = |bc| ≥ 9409·4^q + 776·2^q + 32`, where `q = kinds m` is the number of odd primes dividing `m`,
plus one if `4 ∣ m`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
    (hm : 9409 * 4 ^ kinds (orderOf (b * c)) + 776 * 2 ^ kinds (orderOf (b * c)) + 32 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h4 : (4 : ℕ) ^ kinds (orderOf (b * c)) = 2 ^ kinds (orderOf (b * c)) * 2 ^ kinds (orderOf (b * c)) := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at hm
  by_cases hq : kinds (orderOf (b * c)) = 0
  · rw [hq] at hm
    exact (kinds_zero hq (by omega)).elim
  refine hamilton_cycle_of_cases ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 rfl ?_ (Or.inr (Or.inr hm))
  have h5 : 2 ≤ 2 ^ kinds (orderOf (b * c)) := Nat.le_self_pow hq 2
  have h6 := Nat.mul_le_mul_right (2 ^ kinds (orderOf (b * c))) h5
  omega

end ReflCore
