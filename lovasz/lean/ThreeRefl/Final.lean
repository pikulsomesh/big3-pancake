import ThreeRefl.Main

/-! One reflection in `⟨aba, c⟩ ∩ a⟨aba, c⟩a`: the theorem for `|abac|` odd (`THREE_ORDERS.md`, section 6). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflDense (Sol solZ)
open Reflection (Fl exists_fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)

include H xa xb xc E in
/-- For `|bc|` odd, two points on a common hexagon have at most `2^ω` common neighbours, where `ω` is the
number of primes that divide `|bc|`. -/
lemma few_odd [Finite G] (ho : Odd (orderOf (c * b))) :
    ∃ L, ColCommon a D L ∧ L ≤ 2 ^ (orderOf (c * b)).primeFactors.card := by
  have : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  refine ⟨_, ReflDense.col_sol H xa xb xc E, ReflMap.card_sol_odd (E.xx H) (fun z w h => ?_) rfl ho⟩
  have h1 := E.conj_a H z
  rw [h] at h1
  have h2 := E.rot H xa xb xc (-z) (by
    rw [← h1]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.c_mem H.b_mem) _)
  rwa [zpow_neg, inv_eq_one] at h2

include H I xa xb xc E in
/-- The smaller turn, `|bc|` odd. -/
theorem cycle_of_fl_odd [Fintype G] (I' : Invs a (a * b * a) c) (h2n : 2 * n < orderOf (c * b))
    (ho : Odd (orderOf (c * b))) (h8 : 800 ≤ orderOf (c * b))
    (hm : 11 * 4 ^ (orderOf (c * b)).primeFactors.card + 206 * 2 ^ (orderOf (c * b)).primeFactors.card + 270 ≤
      orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) (v : G) :
    ∃ p : (SimpleGraph.mulCayley ({a, a * b * a, c} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have h' : a * (a * b * a) * a = a * b * a * a * (a * b * a) := by
    have e1 : a * (a * b * a) * a = b := by
      rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], H.a2, one_mul, mul_one]
    have e2 := H.aba 1
    rw [one_mul, one_mul] at e2
    rw [e1, H.aa, e2, ← mul_assoc, ← mul_assoc, H.bb, H.a2, one_mul]
  obtain ⟨L, hL, hle⟩ := few_odd H xa xb xc E ho
  have h4 : (4 : ℕ) ^ (orderOf (c * b)).primeFactors.card =
      2 ^ (orderOf (c * b)).primeFactors.card * 2 ^ (orderOf (c * b)).primeFactors.card := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at hm
  have hLL := Nat.mul_le_mul hle hle
  have h9 : 11 * (L * L) + 206 * L + 270 ≤ orderOf (c * b) := by omega
  have hD : Nat.card D = 2 * orderOf (c * b) := by
    rw [H.D_eq, card_dihedral I, ← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  refine cycle_of_fl H I xa xb xc E I' h' h2n hL hD h8 ?_ hv (Or.inr ⟨ho, h9⟩) v
  rcases Nat.lt_or_ge L 4 with h | h
  · rcases Nat.lt_or_ge L 3 with h' | h'
    · interval_cases L <;> omega
    · have h5 : 2 ≤ (orderOf (c * b)).primeFactors.card := by
        by_contra h6
        have := Nat.pow_le_pow_right two_pos (show (orderOf (c * b)).primeFactors.card ≤ 1 by omega)
        omega
      have h6 := Nat.pow_le_pow_right two_pos h5
      have h7 := Nat.mul_le_mul h6 h6
      have h8 : L = 3 := by omega
      rw [h8]; omega
  · have := Nat.mul_le_mul_right L h
    omega

end

/-- The same reflection seen from `b`: it is `t r t` with the other turn, where `t = aba`. -/
lemma fl_swap {G : Type u} [Group G] {a b c t : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
    (t2 : t * t = 1) (c2 : c * c = 1) (tD : t ∈ D) (xt : χ t = -1) (hat : a * t = t * b) (hta : t * a = b * t)
    (E : Fl a t c D χ r n) : Fl b t c D χ (t * r * t) (orderOf (c * t) - n) where
  mem := D.mul_mem (D.mul_mem tD E.mem) tD
  sg := by rw [map_mul, map_mul, xt, E.sg]; decide
  com := by
    calc b * (t * r * t) = b * t * r * t := by simp only [mul_assoc]
      _ = t * (a * r) * t := by rw [← hta]; simp only [mul_assoc]
      _ = t * r * (a * t) := by rw [E.com]; simp only [mul_assoc]
      _ = t * r * t * b := by rw [hat]; simp only [mul_assoc]
  sq := by
    calc t * r * t * (t * r * t) = t * r * (t * t) * r * t := by simp only [mul_assoc]
      _ = t * (r * r) * t := by rw [t2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [E.sq, mul_one, t2]
  only x hx h := by
    have e : ∀ y, t * (t * y * t) * t = y := fun y => by
      rw [show t * (t * y * t) * t = t * t * y * (t * t) by simp only [mul_assoc], t2, one_mul, mul_one]
    rcases E.only (t * x * t) (D.mul_mem (D.mul_mem tD hx) tD) (by
      have : a * (t * x * t) * a = t * (b * x * b) * t := by
        calc a * (t * x * t) * a = (a * t) * x * (t * a) := by simp only [mul_assoc]
          _ = _ := by rw [hat, hta]; simp only [mul_assoc]
      rw [this]; exact D.mul_mem (D.mul_mem tD h) tD) with h1 | h1
    · left; rw [← e x, h1, mul_one, t2]
    · right; rw [← h1, e]
  eq := by
    have h1 : (c * t) ^ (orderOf (c * t) - n) = ((c * t) ^ n)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [pow_sub_mul_pow _ E.nm.le, pow_orderOf_eq_one])
    rw [h1, ← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left c2,
      mul_pow_mul, E.eq]
    simp only [mul_assoc, t2, mul_one]
  n0 := by have := E.nm; omega
  nm := by have := E.n0; have := E.nm; omega
  n2 := by have := E.n2; have := E.nm; omega

/-- **One reflection in the overlap of the third side, odd order.** A finite group is generated by involutions
`a, b, c` with `(ab)³ = 1`. Let `D = ⟨aba, c⟩`, let `D ∩ aDa = {1, r}` for a reflection `r` of `D`, and let
`n = |abac|` be odd with `ω` prime divisors. If `max(800, 11·4^ω + 206·2^ω + 270) ≤ n`, then the Cayley graph has a
Hamilton cycle. There is no condition on `|ac|`, `|bc|` or on the overlaps of `⟨a, c⟩` and `⟨b, c⟩`. -/
theorem hamilton_cycle_of_third_reflection_primes {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (ho : Odd (orderOf (a * b * a * c))) (h8 : 800 ≤ orderOf (a * b * a * c))
    (hm : 11 * 4 ^ (orderOf (a * b * a * c)).primeFactors.card +
      206 * 2 ^ (orderOf (a * b * a * c)).primeFactors.card + 270 ≤ orderOf (a * b * a * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have xt : χ (a * b * a) = -1 := by rw [map_mul, map_mul, xa, xb]; decide
  have hat : a * (a * b * a) = a * b * a * b := by
    calc a * (a * b * a) = a * a * b * a := by simp only [mul_assoc]
      _ = b * a * b * b := by rw [I.a2, one_mul, mul_assoc (b * a), I.b2, mul_one]
      _ = a * b * a * b := by rw [← braid]
  have hta : a * b * a * a = b * (a * b * a) := by
    calc a * b * a * a = a * b := by rw [mul_assoc (a * b), I.a2, mul_one]
      _ = b * b * (a * b) := by rw [I.b2, one_mul]
      _ = b * (b * a * b) := by simp only [mul_assoc]
      _ = b * (a * b * a) := by rw [← braid]
  have t2 : a * b * a * (a * b * a) = 1 := by
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  have ata : a * (a * b * a) * a = b := by
    rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
  have btb : b * (a * b * a) * b = a := by
    rw [braid, show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], I.b2, one_mul,
      mul_one]
  obtain ⟨t, ht⟩ : ∃ t, t = a * b * a := ⟨_, rfl⟩
  rw [← ht] at xt hat hta t2 ata btb hr hrot har hfree ho h8 hm
  clear ht braid
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have tc1 : t * c ≠ 1 := fun h => by rw [h, orderOf_one] at h8; omega
  have t1 : t ≠ 1 := fun h => by rw [h, map_one] at xt; exact absurd xt (by decide)
  have tc : t ≠ c := fun h => tc1 (by rw [h, I.c2])
  have hne : a ≠ t := fun h => by rw [← h, I.a2, one_mul] at ata; exact hab ata
  have hne' : b ≠ t := fun h => by rw [← h, I.b2, one_mul] at btb; exact hab btb.symm
  have It : Invs a t c := ⟨I.a2, t2, I.c2, I.a1, t1, I.c1, hne, I.ac, tc⟩
  have Jt : Invs b t c := ⟨I.b2, t2, I.c2, I.b1, t1, I.c1, hne', I.bc, tc⟩
  have It' : Invs a (a * t * a) c := by rw [ata]; exact I
  have Jt' : Invs b (b * t * b) c := by
    rw [btb]; exact ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
  have haD : a ∉ Subgroup.closure {t, c} := fun h => tc1 (hfree _ (Subgroup.mem_zpowers _)
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ h (Subgroup.mul_mem _ tD cD)) h))
  have hbD : b ∉ Subgroup.closure {t, c} := fun h => haD (by
    rw [← btb]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h tD) h)
  have g1 : Subgroup.closure {a, t, c} = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    have ma : a ∈ Subgroup.closure {a, t, c} := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · exact ma
    · rw [← ata]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ma (Subgroup.subset_closure (by simp))) ma
    · exact Subgroup.subset_closure (by simp)
  have g2 : Subgroup.closure {b, t, c} = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    have mb : b ∈ Subgroup.closure {b, t, c} := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · rw [← btb]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ mb (Subgroup.subset_closure (by simp))) mb
    · exact mb
    · exact Subgroup.subset_closure (by simp)
  have H : Pts a t c (Subgroup.closure {t, c}) :=
    ⟨⟨I.a2, t2, by rw [ata, hta, mul_assoc, t2, mul_one], tD⟩, I.c2, rfl, g1, haD⟩
  have H' : Pts b t c (Subgroup.closure {t, c}) :=
    ⟨⟨I.b2, t2, by rw [btb, ← hat, mul_assoc, t2, mul_one], tD⟩, I.c2, rfl, g2, hbD⟩
  have ho' : orderOf (t * c) = orderOf (c * t) := by
    rw [← orderOf_inv (t * c), mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left I.c2]
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {t, c}))
  swap
  · -- an odd number of points: `|G|` is twice an odd number
    refine cycle_of_odd I ha hb hc hgen h3 fun h => hv ?_
    have e1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
    have e2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {t, c})
    rw [card_dihedral I] at e1
    rw [card_dihedral It] at e2
    obtain ⟨k, hk⟩ := h
    obtain ⟨o, ho⟩ := ho
    by_contra h6
    obtain ⟨w, hw⟩ := Nat.not_even_iff_odd.1 h6
    rw [e1, hk, hw, ho] at e2
    have e3 : 4 * (k * orderOf (b * c)) = 4 * (2 * (w * o) + w + o) + 2 := by linarith
    omega
  -- `r ≠ t`, and `|abac|` is odd
  have hrt : (r * t) ^ 2 ≠ 1 := fun h => by
    obtain ⟨z, h1 | h1⟩ := (HardCase.mem_dihedral t2 I.c2).1 hr
    · exact hrot (h1 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z)
    have h2 : r * t = (t * c) ^ (z - 1) := by
      rw [h1, zpow_sub_one, mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left I.c2,
        mul_assoc]
    have h3 : (r * t) ^ orderOf (t * c) = 1 := by
      rw [h2, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have h4 := pow_gcd_eq_one.2 ⟨h, h3⟩
    rw [Nat.coprime_iff_gcd_eq_one.1 (Nat.coprime_two_left.2 ho), pow_one] at h4
    have h5 : r = t := by rw [← mul_one r, ← t2, ← mul_assoc, h4, one_mul]
    rw [h5, ata] at har
    exact hbD har
  obtain ⟨n, E⟩ := exists_fl H It xa xt xc hr hrot har hfree hrt
  rw [ho'] at ho h8 hm
  rcases Nat.lt_or_ge (2 * n) (orderOf (c * t)) with h | h
  · obtain ⟨p, hp⟩ := by
      have := cycle_of_fl_odd H It xa xt xc E It' h ho h8 hm hv 1
      rw [ata] at this; exact this
    exact ⟨1, p, by convert hp⟩
  · have E' := fl_swap t2 I.c2 tD xt hat hta E
    have := E.n2
    have := E.nm
    obtain ⟨p, hp⟩ := by
      have := cycle_of_fl_odd H' Jt xb xt xc E' Jt' (by omega) ho h8 hm hv 1
      rw [btb, Set.insert_comm] at this; exact this
    exact ⟨1, p, by convert hp⟩

/-- **One reflection in the overlap of the third side, explicit bound.** As before, with `|abac|` odd and at least
`18126`. -/
theorem hamilton_cycle_of_third_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (ho : Odd (orderOf (a * b * a * c))) (hm : 18126 ≤ orderOf (a * b * a * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_third_reflection_primes ha hb hc hab hac hbc hgen h3 hr hrot har hfree ho
    (by omega) ?_
  have := ReflMap.odd_primes ho hm
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

end ThreeRefl
