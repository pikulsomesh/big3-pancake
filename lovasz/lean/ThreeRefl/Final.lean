import ThreeRefl.Main
import ThreeRefl.OddIndex
import ReflCore.Main

/-! One reflection in `⟨aba, c⟩ ∩ a⟨aba, c⟩a`: the theorems (`THREE_ORDERS.md`, section 6). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open Reflection (Fl exists_fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- Common neighbours are the same for the letters `a` and `b = tat`, where `t ∈ D`. -/
lemma col_swap {G : Type u} [Group G] {a b t : G} {D : Subgroup G} (tD : t ∈ D) (t2 : t * t = 1)
    (h : b = t * a * t) {L : ℕ} (hL : ColCommon a D L) : ColCommon b D L := by
  have ti : t⁻¹ = t := inv_eq_of_mul_eq_one_left t2
  have e : ∀ p q, Nb b D p q ↔ Nb a D p q := fun p q => by
    constructor
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨x * t, QuotientGroup.eq.2 ?_, QuotientGroup.eq.2 ?_⟩
      · rw [show (x * t)⁻¹ * x = t⁻¹ by group]; exact D.inv_mem tD
      · rw [h, show (x * t * a)⁻¹ * (x * (t * a * t)) = t by group]; exact tD
    · rintro ⟨x, rfl, rfl⟩
      refine ⟨x * t, QuotientGroup.eq.2 ?_, QuotientGroup.eq.2 ?_⟩
      · rw [show (x * t)⁻¹ * x = t⁻¹ by group]; exact D.inv_mem tD
      · rw [h, show (x * t * (t * a * t))⁻¹ * (x * a) = t⁻¹ * a⁻¹ * (t * t)⁻¹ * a by group, t2, inv_one,
          mul_one, inv_mul_cancel_right]
        exact D.inv_mem tD
  intro p q hpq
  have := hL p q ((e p q).1 hpq)
  simpa only [e] using this

/-- The letters `a`, `t`, `c` and `b`, `t`, `c` for `t = aba`. -/
lemma third {G : Type u} [Group G] {a b c t : G} (ht : t = a * b * a) (I : Invs a b c) (braid : a * b * a = b * a * b)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (haD : a ∉ Subgroup.closure {t, c}) (t1 : t ≠ 1) (tc : t ≠ c) :
    Invs a t c ∧ Invs b t c ∧ Invs a (a * t * a) c ∧ Invs b (b * t * b) c ∧ a * t * a = b ∧ b * t * b = a ∧
      a * t = t * b ∧ t * a = b * t ∧ Pts a t c (Subgroup.closure {t, c}) ∧
        Pts b t c (Subgroup.closure {t, c}) := by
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
  rw [← ht] at hat hta t2 ata btb
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have hne : a ≠ t := fun h => haD (h ▸ tD)
  have hbD : b ∉ Subgroup.closure {t, c} := fun h => haD (by
    rw [← btb]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h tD) h)
  have hne' : b ≠ t := fun h => hbD (h ▸ tD)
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
  exact ⟨⟨I.a2, t2, I.c2, I.a1, t1, I.c1, hne, I.ac, tc⟩, ⟨I.b2, t2, I.c2, I.b1, t1, I.c1, hne', I.bc, tc⟩,
    by rw [ata]; exact I, by rw [btb]; exact ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩,
    ata, btb, hat, hta, ⟨⟨I.a2, t2, by rw [ata, hta, mul_assoc, t2, mul_one], tD⟩, I.c2, rfl, g1, haD⟩,
    ⟨⟨I.b2, t2, by rw [btb, ← hat, mul_assoc, t2, mul_one], tD⟩, I.c2, rfl, g2, hbD⟩⟩

/-- `a` is not in `⟨t, c⟩`, if no power of `tc` other than `1` is conjugated into it. -/
lemma not_mem_of_free {G : Type u} [Group G] {a t c : G} (tc1 : t * c ≠ 1)
    (hfree : ∀ x ∈ Subgroup.zpowers (t * c), a * x * a ∈ Subgroup.closure {t, c} → x = 1) :
    a ∉ Subgroup.closure {t, c} := fun h => tc1 (hfree _ (Subgroup.mem_zpowers _)
  (Subgroup.mul_mem _ (Subgroup.mul_mem _ h (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)))) h))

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

/-- **One reflection in the overlap of the third side.** A finite group is generated by distinct involutions
`a, b, c` with `(ab)³ = 1`. Let `D = ⟨aba, c⟩` and let `D ∩ aDa = {1, r}` for a reflection `r` of `D` that does not
commute with `aba`, or with `(r·aba)² ≠ 1`. Two points (cosets of `D`) on a common hexagon have at most `L` common
neighbours, and `n = |abac|` is at least `85`, `18L + 21` and `L² + 8L + 32`. Then the Cayley graph has a Hamilton
cycle. The number `n` may be odd or even, and there is no condition on `|ac|`, `|bc|` or on the overlaps of `⟨a, c⟩`
and `⟨b, c⟩`. -/
theorem hamilton_cycle_of_third_reflection_few {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (h2 : (r * (a * b * a)) ^ 2 ≠ 1) {L : ℕ} (hL : ColCommon a (Subgroup.closure {a * b * a, c}) L)
    (h85 : 85 ≤ orderOf (a * b * a * c)) (h18 : 18 * L + 21 ≤ orderOf (a * b * a * c))
    (hQ : L * L + 8 * L + 32 ≤ orderOf (a * b * a * c)) :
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
  obtain ⟨t, ht⟩ : ∃ t, t = a * b * a := ⟨_, rfl⟩
  rw [← ht] at xt hr hrot har hfree h2 hL h85 h18 hQ hv
  have tc1 : t * c ≠ 1 := fun h => by rw [h, orderOf_one] at h85; omega
  have t1 : t ≠ 1 := fun h => by rw [h, map_one] at xt; exact absurd xt (by decide)
  have tc : t ≠ c := fun h => tc1 (by rw [h, I.c2])
  obtain ⟨It, Jt, It', Jt', ata, btb, hat, hta, H, H'⟩ :=
    third ht I braid hgen (not_mem_of_free tc1 hfree) t1 tc
  have t2 := It.b2
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have ho' : orderOf (t * c) = orderOf (c * t) := by
    rw [← orderOf_inv (t * c), mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left I.c2]
  have hD : Nat.card (Subgroup.closure {t, c}) = 2 * orderOf (c * t) := by rw [card_dihedral It, ho']
  have hr1 : a * (a * t * a) * a = a * t * a * a * (a * t * a) := by rw [ata]; exact braid
  have hr2 : b * (b * t * b) * b = b * t * b * b * (b * t * b) := by rw [btb]; exact braid.symm
  obtain ⟨n, E⟩ := exists_fl H It xa xt xc hr hrot har hfree h2
  rw [ho'] at h85 h18 hQ
  rcases Nat.lt_or_ge (2 * n) (orderOf (c * t)) with h | h
  · obtain ⟨p, hp⟩ := by
      have := cycle_of_fl H It xa xt xc E It' hr1 h hL hD h85 h18 hQ hv 1
      rw [ata] at this; exact this
    exact ⟨1, p, by convert hp⟩
  · have E' := fl_swap t2 I.c2 tD xt hat hta E
    have := E.n2
    have := E.nm
    have hL' : ColCommon b (Subgroup.closure {t, c}) L :=
      col_swap tD t2 (by rw [hta, mul_assoc, t2, mul_one]) hL
    obtain ⟨p, hp⟩ := by
      have := cycle_of_fl H' Jt xb xt xc E' Jt' hr2 (by omega) hL' hD h85 h18 hQ hv 1
      rw [btb, Set.insert_comm] at this; exact this
    exact ⟨1, p, by convert hp⟩

/-- For `|abac|` odd the product `r·aba` has order other than `1` and `2`. -/
lemma sq_ne_of_odd {G : Type u} [Group G] {a b c t r : G} (t2 : t * t = 1) (c2 : c * c = 1) (ata : a * t * a = b)
    (hbD : b ∉ Subgroup.closure {t, c}) (hr : r ∈ Subgroup.closure {t, c}) (hrot : r ∉ Subgroup.zpowers (t * c))
    (har : a * r * a ∈ Subgroup.closure {t, c}) (ho : Odd (orderOf (t * c))) : (r * t) ^ 2 ≠ 1 := fun h => by
  obtain ⟨z, h1 | h1⟩ := (HardCase.mem_dihedral t2 c2).1 hr
  · exact hrot (h1 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z)
  have h2 : r * t = (t * c) ^ (z - 1) := by
    rw [h1, zpow_sub_one, mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left c2, mul_assoc]
  have h3 : (r * t) ^ orderOf (t * c) = 1 := by
    rw [h2, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have h4 := pow_gcd_eq_one.2 ⟨h, h3⟩
  rw [Nat.coprime_iff_gcd_eq_one.1 (Nat.coprime_two_left.2 ho), pow_one] at h4
  have h5 : r = t := by rw [← mul_one r, ← t2, ← mul_assoc, h4, one_mul]
  rw [h5, ata] at har
  exact hbD har

/-- **The number of common neighbours.** Either there is a Hamilton cycle for a simple reason, or two points on a
common hexagon have at most `L` common neighbours, where `L` counts the solutions `z` modulo `|abac|` of an equation
with `s = ct`, `t = aba`, and the involution `x = ar`, for which `x sᶻ x` is a power of `s` only if `sᶻ = 1`. -/
lemma few_third {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c t : G} (ht : t = a * b * a)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {t, c}) (hrot : r ∉ Subgroup.zpowers (t * c))
    (har : a * r * a ∈ Subgroup.closure {t, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (t * c), a * x * a ∈ Subgroup.closure {t, c} → x = 1)
    (h2 : (r * t) ^ 2 ≠ 1) (h85 : 85 ≤ orderOf (t * c)) [NeZero (orderOf (c * t))] :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
      ColCommon a (Subgroup.closure {t, c}) (solZ (c * t) (a * r) (orderOf (c * t))).card ∧
      a * r * (a * r) = 1 ∧ a * r ≠ 1 ∧ orderOf (t * c) = orderOf (c * t) ∧
      (∀ z : ℤ, a * r * (c * t) ^ z * (a * r) = a * (c * t) ^ (-z) * a) ∧
      (∀ z w : ℤ, a * r * (c * t) ^ z * (a * r) = (c * t) ^ w → (c * t) ^ z = 1) := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  right
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have xt : χ t = -1 := by rw [ht, map_mul, map_mul, xa, xb]; decide
  have tc1 : t * c ≠ 1 := fun h => by rw [h, orderOf_one] at h85; omega
  have t1 : t ≠ 1 := fun h => by rw [h, map_one] at xt; exact absurd xt (by decide)
  have tc : t ≠ c := fun h => tc1 (by rw [h, I.c2])
  have haD := not_mem_of_free tc1 hfree
  obtain ⟨It, Jt, It', Jt', ata, btb, hat, hta, H, H'⟩ := third ht I braid hgen haD t1 tc
  obtain ⟨n, E⟩ := exists_fl H It xa xt xc hr hrot har hfree h2
  have xx := E.xx H
  refine ⟨ReflDense.col_sol H xa xt xc E, xx, fun h => haD ?_, ?_, fun z => E.conj_a H z, fun z w h => ?_⟩
  · rw [mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_left E.sq] at h; rw [h]; exact E.mem
  · rw [← orderOf_inv (t * c), mul_inv_rev, inv_eq_of_mul_eq_one_left It.b2, inv_eq_of_mul_eq_one_left I.c2]
  · have h1 := E.conj_a H z
    rw [h] at h1
    have h2 := E.rot H xa xt xc (-z) (by
      rw [← h1]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.c_mem H.b_mem) _)
    rwa [zpow_neg, inv_eq_one] at h2

/-- **One reflection in the overlap of the third side, odd order.** As before, without the number `L`: if `n = |abac|`
is odd and has `ω` prime divisors, it is enough that `n` is at least `85`, `18·2^ω + 21` and `4^ω + 8·2^ω + 32`. -/
theorem hamilton_cycle_of_third_reflection_primes {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (ho : Odd (orderOf (a * b * a * c))) (h85 : 85 ≤ orderOf (a * b * a * c))
    (h18 : 18 * 2 ^ (orderOf (a * b * a * c)).primeFactors.card + 21 ≤ orderOf (a * b * a * c))
    (hm : 4 ^ (orderOf (a * b * a * c)).primeFactors.card +
      8 * 2 ^ (orderOf (a * b * a * c)).primeFactors.card + 32 ≤ orderOf (a * b * a * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have tc1 : a * b * a * c ≠ 1 := fun h => by rw [h, orderOf_one] at h85; omega
  have haD := not_mem_of_free tc1 hfree
  have t2 : a * b * a * (a * b * a) = 1 := by
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  have ata : a * (a * b * a) * a = b := by
    rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
  have btb : b * (a * b * a) * b = a := by
    rw [braid, show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], I.b2, one_mul,
      mul_one]
  have hbD : b ∉ Subgroup.closure {a * b * a, c} := fun h => haD (by
    have := Subgroup.mul_mem _ (Subgroup.mul_mem _ h
      (Subgroup.subset_closure (by simp) : a * b * a ∈ Subgroup.closure {a * b * a, c})) h
    rwa [btb] at this)
  have h2 := sq_ne_of_odd t2 I.c2 ata hbD hr hrot har ho
  have : NeZero (orderOf (c * (a * b * a))) := ⟨(orderOf_pos _).ne'⟩
  rcases few_third rfl ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 h85 with h | ⟨hL, xx, -, ho', -, hr'⟩
  · exact h
  have hle : (solZ (c * (a * b * a)) (a * r) (orderOf (c * (a * b * a)))).card ≤
      2 ^ (orderOf (a * b * a * c)).primeFactors.card := by
    rw [ho']; exact ReflMap.card_sol_odd xx hr' rfl (by rwa [← ho'])
  have h4 : (4 : ℕ) ^ (orderOf (a * b * a * c)).primeFactors.card =
      2 ^ (orderOf (a * b * a * c)).primeFactors.card * 2 ^ (orderOf (a * b * a * c)).primeFactors.card := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [h4] at hm
  have hLL := Nat.mul_le_mul hle hle
  exact hamilton_cycle_of_third_reflection_few ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL h85
    (by omega) (by omega)

/-- **One reflection in the overlap of the third side, explicit bound.** As before, with `|abac|` odd, at least `93`
and not `105`. -/
theorem hamilton_cycle_of_third_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (ho : Odd (orderOf (a * b * a * c))) (hm : 93 ≤ orderOf (a * b * a * c))
    (h105 : orderOf (a * b * a * c) ≠ 105) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨k1, k2⟩ := ReflFine.odd_primes ho hm h105
  refine hamilton_cycle_of_third_reflection_primes ha hb hc hab hac hbc hgen h3 hr hrot har hfree ho
    (by omega) k1 ?_
  rwa [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

/-- **One reflection, no commuting conjugates, odd or even order.** As before, for `n = |abac|` odd or even, if
`(r·aba)² ≠ 1` and a power `x` of `abac` commutes with `axa` only if `x = 1`. If `n` is at least `165`, the Cayley graph
has a Hamilton cycle. -/
theorem hamilton_cycle_of_third_reflection_no_commuting {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (h2 : (r * (a * b * a)) ^ 2 ≠ 1)
    (hcom : ∀ x ∈ Subgroup.zpowers (a * b * a * c), Commute (a * x * a) x → x = 1)
    (hm : 165 ≤ orderOf (a * b * a * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have t2 : a * b * a * (a * b * a) = 1 := by
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  have : NeZero (orderOf (c * (a * b * a))) := ⟨(orderOf_pos _).ne'⟩
  rcases few_third rfl ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 (by omega) with
    h | ⟨hL, xx, x1, ho', hconj, -⟩
  · exact h
  have hz : ∀ j : ℤ, (c * (a * b * a)) ^ j ∈ Subgroup.zpowers (a * b * a * c) := fun j => by
    refine Subgroup.zpow_mem _ ?_ j
    rw [show c * (a * b * a) = (a * b * a * c)⁻¹ by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left I.c2]]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  set S := solZ (c * (a * b * a)) (a * r) (orderOf (c * (a * b * a))) with hS
  have hle : S.card ≤ 2 ^ kinds (orderOf (a * b * a * c)) := by
    rw [ho']
    rcases S.eq_empty_or_nonempty with h0 | ⟨z, hz0⟩
    · rw [h0]; simp
    have hn : Sol (c * (a * b * a)) (a * r) (z.val : ℤ) := (Finset.mem_filter.1 hz0).2
    have := ReflCore.card_le xx x1 rfl (by omega) hn (fun d c1 => by
      have e1 : (a * r * (c * (a * b * a)) * (a * r)) ^ d = a * r * (c * (a * b * a)) ^ d * (a * r) :=
        (ReflDense.conj_pow xx _).symm
      rw [e1, hconj d] at c1
      have e3 := hcom _ (hz (-d)) (by have := c1.inv_right; rwa [← zpow_neg] at this)
      rwa [zpow_neg, inv_eq_one] at e3) (S.image ZMod.val) fun e he => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
        exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
    rwa [Finset.card_image_of_injective _ (ZMod.val_injective _)] at this
  obtain ⟨k1, k2⟩ := ReflCore.kinds_big hm rfl
  have hLL := Nat.mul_le_mul hle hle
  exact hamilton_cycle_of_third_reflection_few ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hL (by omega)
    (by omega) (by omega)

end ThreeRefl
