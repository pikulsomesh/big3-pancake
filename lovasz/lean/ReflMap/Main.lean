import ReflMap.Tree
import ReflTop.Count
import ReflDense.Few
import ReflDense.Main

/-! Hamilton cycles, if `D ∩ aDa = {1, r}` for a reflection `r` with `(rb)² ≠ 1`, where `D = ⟨b, c⟩`. -/

namespace ReflMap

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflDense (Sol solZ)
open Reflection (Fl exists_fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- For odd `m` there are at most `2^ω` solutions, where `ω` is the number of primes that divide `m`. -/
theorem card_sol_odd {G : Type*} [Group G] {s x : G} {m : ℕ} [NeZero m] (hx : x * x = 1)
    (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) (hs : orderOf s = m) (ho : Odd m) :
    (solZ s x m).card ≤ 2 ^ m.primeFactors.card := by
  have m0 : m ≠ 0 := NeZero.ne m
  rcases (solZ s x m).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [h0]; simp
  have sol : ∀ e ∈ solZ s x m, Sol s x (e.val : ℤ) := fun e he => (Finset.mem_filter.1 he).2
  have hn := sol z hz
  set n : ℤ := (z.val : ℤ)
  obtain ⟨T, t1, t2, t3⟩ := ReflLow.exists_tau hx m0 (by rw [← hs, pow_orderOf_eq_one]) hn
  set τ := ReflLow.tau m T with hτ
  let cl : ZMod m → Finset ℕ := fun e =>
    m.primeFactors.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ (e.val : ℤ) - n
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn cl (fun e _ => Finset.mem_coe.2
    (Finset.mem_powerset.2 (Finset.filter_subset _ _))) fun e he f hf h => ?_
  have he := sol e he
  have hf := sol f hf
  -- two solutions in one class
  have hd : (τ : ℤ) ∣ (f.val : ℤ) - e.val := by
    have eτ : τ = ∏ p ∈ m.primeFactors, p ^ T p := rfl
    rw [eτ, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
    · exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).2 hpq))
    · have h1 : (((p ^ T p : ℕ) : ℤ) ∣ (e.val : ℤ) - n) ↔ ((p ^ T p : ℕ) : ℤ) ∣ (f.val : ℤ) - n := by
        have := Finset.ext_iff.1 h p
        simpa only [cl, Finset.mem_filter, hp, true_and] using this
      by_cases h2 : ((p ^ T p : ℕ) : ℤ) ∣ (e.val : ℤ) - n
      · have := dvd_sub (h1.1 h2) h2
        rwa [show (f.val : ℤ) - n - ((e.val : ℤ) - n) = (f.val : ℤ) - e.val by ring] at this
      · have h3 := (t2 _ he p).resolve_left h2
        have h4 := (t2 _ hf p).resolve_left fun h => h2 (h1.2 h)
        have := dvd_sub h4 h3
        rwa [show (f.val : ℤ) + n - ((e.val : ℤ) + n) = (f.val : ℤ) - e.val by ring] at this
  have hc : Commute ((x * s * x) ^ ((f.val : ℤ) - e.val)) (s ^ ((f.val : ℤ) - e.val)) := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, zpow_mul, zpow_mul]; exact (t3.symm.zpow_right _).zpow_left _
  have h5 := he.rigid hx hr (by rw [hs]; exact ho) (t := (f.val : ℤ) - e.val)
    (by rw [add_sub_cancel]; exact hf) hc
  have h6 := orderOf_dvd_iff_zpow_eq_one.2 h5
  rw [hs] at h6
  have e1 := ZMod.val_lt e
  have e2 := ZMod.val_lt f
  have h7 := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
  exact ZMod.val_injective m (by omega)

/-- **One reflection.** `D = ⟨b, c⟩`, `r` is a reflection of `D` with `D ∩ aDa = {1, r}` and `(rb)² ≠ 1`. Points
on a common hexagon have at most `L` common neighbours, and `|bc| ≥ 800`, `8L² + 192L + 352 ≤ |bc|`. There is a
Hamilton cycle, if `r = (cb)ᵏ b` with `4|k| + 8L + 47 ≤ 2|bc|`, or if `|bc|` is odd and
`11L² + 206L + 270 ≤ |bc|`. -/
theorem hamilton_cycle_of_few {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (h8 : 800 ≤ orderOf (b * c)) (hm : 8 * (L * L) + 192 * L + 352 ≤ orderOf (b * c))
    (h : (∃ k : ℤ, r = (c * b) ^ k * b ∧ 4 * |k| + 8 * L + 47 ≤ 2 * orderOf (b * c)) ∨
      Odd (orderOf (b * c)) ∧ 11 * (L * L) + 206 * L + 270 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have ho : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hD : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (c * b) := by rw [card_dihedral I, ho]
  rw [ho] at h8 hm h
  obtain ⟨n, E⟩ := exists_fl H I xa xb xc hr hrot har hfree h2
  obtain ⟨g, i, neg, R, hi⟩ := exists_ring' H xa xb xc E
  obtain ⟨col, k1, k2⟩ := one_cycle H I xa xb xc E R hL hD h8 hm hv (h.imp (fun h => by
    obtain ⟨k, k1, k2⟩ := h
    have e1 : (c * b) ^ (n : ℤ) = (c * b) ^ k := by
      rw [zpow_natCast]; exact mul_right_cancel (E.eq.symm.trans k1)
    have e2 : (orderOf (c * b) : ℤ) ∣ n - k := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, e1, mul_inv_cancel]
    have w := R.wide 0
    have nm := E.nm
    have n0 := E.n0
    -- `n` is `k` or `k + |bc|`, or `|k|` is at least the turn
    have key : (i 0 : ℤ) + 1 ≤ |k| := by
      obtain ⟨t, ht⟩ := e2
      have m0 : (0 : ℤ) < orderOf (c * b) := by omega
      rcases lt_trichotomy t 0 with h | rfl | h
      · have : (orderOf (c * b) : ℤ) * t ≤ orderOf (c * b) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) m0.le
        rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
      · have : (orderOf (c * b) : ℤ) * 1 ≤ orderOf (c * b) * t :=
          mul_le_mul_of_nonneg_left (by omega) m0.le
        rw [abs_of_nonpos (by omega)]; omega
    omega) id)
  exact I.hamiltonian k1 k2

/-- The number of prime factors of an odd number. -/
lemma odd_primes {m : ℕ} (ho : Odd m) (hm : 18126 ≤ m) :
    11 * (2 ^ m.primeFactors.card * 2 ^ m.primeFactors.card) + 206 * 2 ^ m.primeFactors.card + 270 ≤ m := by
  set w := m.primeFactors.card with hw
  have h2 : 2 ∉ m.primeFactors := fun h => by
    have := Nat.dvd_of_mem_primeFactors h
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 this)
  have h3 := ReflTop.pow_le_prod (P := insert 2 m.primeFactors) (fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hp
    exacts [Nat.prime_two, Nat.prime_of_mem_primeFactors hp])
  rw [Finset.card_insert_of_notMem h2, Finset.prod_insert h2, ← hw] at h3
  have h4 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  by_cases h5 : w ≤ 5
  · have : 2 ^ w ≤ 32 := (Nat.pow_le_pow_right two_pos h5).trans (by norm_num)
    have := Nat.mul_le_mul this this
    omega
  · obtain ⟨t, ht⟩ : ∃ t, w = 6 + t := ⟨w - 6, by omega⟩
    rw [ht] at h3 ⊢
    have h6 : 15 ^ (6 + t + 1) = 15 ^ 6 * (15 * 15 ^ t) := by rw [pow_add, pow_add]; ring
    rw [h6, mul_assoc] at h3
    have h7 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    have h8 : 4 ^ t ≤ 15 ^ t := Nat.pow_le_pow_left (by norm_num) _
    have h9 : 2 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by norm_num) _
    have h10 : 2 ^ (6 + t) * 2 ^ (6 + t) = 4096 * 4 ^ t := by
      rw [pow_add, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring
    have h11 : 2 ^ (6 + t) = 64 * 2 ^ t := by rw [pow_add]; norm_num
    have h12 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [h10, h11]
    omega

/-- **One reflection, odd order.** `D = ⟨b, c⟩`, `r` is a reflection of `D` with `D ∩ aDa = {1, r}` and
`(rb)² ≠ 1`. If `m = |bc|` is odd, `ω` is the number of primes that divide `m`, and
`max(800, 11·4^ω + 206·2^ω + 270) ≤ m`, then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_odd_primes {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) (ho : Odd (orderOf (b * c))) (h8 : 800 ≤ orderOf (b * c))
    (hm : 11 * 4 ^ (orderOf (b * c)).primeFactors.card + 206 * 2 ^ (orderOf (b * c)).primeFactors.card + 270 ≤
      orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have ho' : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  obtain ⟨n, E⟩ := exists_fl H I xa xb xc hr hrot har hfree h2
  haveI : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  set L := (solZ (c * b) (a * r) (orderOf (c * b))).card with hLdef
  have hL : ColCommon a (Subgroup.closure {b, c}) L := ReflDense.col_sol H xa xb xc E
  have hle : L ≤ 2 ^ (orderOf (b * c)).primeFactors.card := by
    rw [ho']
    refine card_sol_odd (E.xx H) (fun z w h => ?_) rfl (by rwa [← ho'])
    have h1 := E.conj_a H z
    rw [h] at h1
    have h2 := E.rot H xa xb xc (-z) (by
      rw [← h1]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.c_mem H.b_mem) _)
    rwa [zpow_neg, inv_eq_one] at h2
  have h4 : (4 : ℕ) ^ (orderOf (b * c)).primeFactors.card =
      2 ^ (orderOf (b * c)).primeFactors.card * 2 ^ (orderOf (b * c)).primeFactors.card := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at hm
  have hLL := Nat.mul_le_mul hle hle
  have h9 : 11 * (L * L) + 206 * L + 270 ≤ orderOf (b * c) := by omega
  refine hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL h8 ?_ (Or.inr ⟨ho, h9⟩)
  rcases Nat.lt_or_ge L 4 with h | h
  · rcases Nat.lt_or_ge L 3 with h' | h'
    · interval_cases L <;> omega
    · have h5 : 2 ≤ (orderOf (b * c)).primeFactors.card := by
        by_contra h6
        have := Nat.pow_le_pow_right two_pos (show (orderOf (b * c)).primeFactors.card ≤ 1 by omega)
        omega
      have h6 := Nat.pow_le_pow_right two_pos h5
      have h7 := Nat.mul_le_mul h6 h6
      have h8 : L = 3 := by omega
      rw [h8]; omega
  · have := Nat.mul_le_mul_right L h
    omega

/-- **One reflection, odd order, explicit bound.** `D = ⟨b, c⟩`, `r` is a reflection of `D` with
`D ∩ aDa = {1, r}` and `(rb)² ≠ 1`, and `|bc|` is odd and at least `18126`. Then the Cayley graph has a Hamilton
cycle. -/
theorem hamilton_cycle_of_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) (ho : Odd (orderOf (b * c))) (hm : 18126 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_odd_primes ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 ho (by omega) ?_
  have := odd_primes ho hm
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

end ReflMap
