import ReflLift.Main
import ReflLift.Arith
import ReflEv.Classes

/-! The reflection case for every `K₀`: an odd index, and any index if few powers of `bc` commute, modulo `K₀`, with
their conjugates by `a`. -/

namespace ReflLift

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflDense (Sol solZ)
open ReflEv (kinds exists_classes)
open Reflection (Fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)

lemma col_mono {L L' : ℕ} (h : ColCommon a D L) (hl : L ≤ L') : ColCommon a D L' := fun p q hpq => (h p q hpq).trans hl

include H xa xb xc E

/-- For an odd order. -/
lemma col_odd (ho : Odd (orderOf (c * b))) : ColCommon a D (2 ^ (orderOf (c * b)).primeFactors.card) := by
  have : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  refine col_mono (ReflDense.col_sol H xa xb xc E) (ReflMap.card_sol_odd (E.xx H) (fun z w h => ?_) rfl ho)
  have h1 := E.conj_a H z
  rw [h] at h1
  have h2 := E.rot H xa xb xc (-z) (by
    rw [← h1]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.c_mem H.b_mem) _)
  rwa [zpow_neg, inv_eq_one] at h2

/-- If `(cb)ᵈ` commutes with its conjugate by `a` only for `d ≥ |cb|/J`. -/
lemma col_com {J : ℕ} (hJ : 0 < J) (hcom : ∀ d : ℕ, 0 < d → d * J < orderOf (c * b) →
      ¬ Commute (a * (b * c) ^ d * a) ((b * c) ^ d)) :
    ColCommon a D ((J + 1) * 2 ^ kinds (orderOf (c * b))) := by
  have : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  have m0 := orderOf_pos (c * b)
  refine col_mono (ReflDense.col_sol H xa xb xc E) ?_
  set S := solZ (c * b) (a * r) (orderOf (c * b)) with hS
  have xx := E.xx H
  rcases S.eq_empty_or_nonempty with h0 | ⟨z, hz0⟩
  · rw [h0]; simp
  have hn : Sol (c * b) (a * r) (z.val : ℤ) := (Finset.mem_filter.1 hz0).2
  obtain ⟨τ, k, τ0, -, hk, com, cnt⟩ := exists_classes xx (NeZero.ne _) (pow_orderOf_eq_one (c * b)) hn
  obtain ⟨m, hm⟩ : ∃ m, m = orderOf (c * b) := ⟨_, rfl⟩
  rw [← hm] at hk m0 hcom
  refine le_trans ?_ (le_of_eq (congrArg (fun x => (J + 1) * 2 ^ kinds x) hm))
  change S.card ≤ (J + 1) * 2 ^ kinds m
  have hbc : ∀ d : ℕ, (c * b) ^ (-(d : ℤ)) = (b * c) ^ d := fun d => by
    rw [zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  have h4 := cnt (S.image fun z => ((z.val : ℕ) : ℤ)) 0 m ((m + J - 1) / J)
    (Nat.div_pos (by omega) hJ)
    (fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      have := (ZMod.val_lt z).trans_eq hm.symm
      exact ⟨by omega, by omega, (Finset.mem_filter.1 hz).2⟩) fun e d d0 dτ _ => by
    have c1 := com d dτ
    have e1 : (a * r * (c * b) * (a * r)) ^ (d : ℤ) = a * r * (c * b) ^ (d : ℤ) * (a * r) :=
      (ReflDense.conj_pow xx _).symm
    have e2 := E.conj_a H (d : ℤ)
    rw [e1, e2] at c1
    have c2 := c1.inv_right
    rw [← zpow_neg, hbc] at c2
    by_contra hlt
    refine hcom d d0 ?_ c2
    have h5 : d + 1 ≤ (m + J - 1) / J := by omega
    have h6 := (Nat.le_div_iff_mul_le hJ).1 h5
    rw [add_mul, one_mul] at h6
    omega
  rw [Finset.card_image_of_injective _ fun z z' h => ZMod.val_injective _ (Nat.cast_injective (R := ℤ) h)] at h4
  have h7 : m / ((m + J - 1) / J) ≤ J := by
    refine Nat.div_le_of_le_mul ?_
    have h8 := Nat.lt_div_mul_add (a := m + J - 1) hJ
    omega
  calc S.card ≤ 2 ^ k * (m / ((m + J - 1) / J) + 1) := h4
    _ ≤ 2 ^ kinds m * (J + 1) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hk) (by omega)
    _ = _ := mul_comm _ _

end

/-- **Few commuting powers, any index, every `K₀`.** `D = ⟨b, c⟩`, `D ∩ aDa` contains a reflection `r`, `K₀` is its
subgroup of rotations, and `(rb)² ∉ K₀`. Put `m' = |bc|/|K₀|`, and let `q = kinds m'` be the number of odd primes dividing
`m'`, plus one if `4 ∣ m'`. If `(bc)ᵈ` commutes, modulo `K₀`, with its conjugate by `a` only for `d ≥ m'/J` (`d > 0`),
and `m'` is large compared with `L = (J + 1)·2^q`, then there is a Hamilton cycle. For `J = 1` the condition
says that no power of `bc` outside `K₀` commutes, modulo `K₀`, with its conjugate by `a`. -/
theorem hamilton_cycle_of_few_commuting {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {J : ℕ} (hJ : 0 < J)
    (hcom : ∀ d : ℕ, 0 < d → d * J < orderOf (b * c) / Nat.card K₀ → (a * (b * c) ^ d * a * (b * c) ^ d * (a * (b * c) ^ d * a)⁻¹ * ((b * c) ^ d)⁻¹) ∉ K₀)
    (h85 : 85 ≤ orderOf (b * c) / Nat.card K₀)
    (h28 : 28 * ((J + 1) * 2 ^ kinds (orderOf (b * c) / Nat.card K₀)) + 4 ≤ orderOf (b * c) / Nat.card K₀)
    (hQ : ((J + 1) * 2 ^ kinds (orderOf (b * c) / Nat.card K₀)) ^ 2 +
      8 * ((J + 1) * 2 ^ kinds (orderOf (b * c) / Nat.card K₀)) + 32 ≤ orderOf (b * c) / Nat.card K₀) :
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
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hL := col_com H₀ za zb zc E hJ (by
    intro d d0 hd hc'
    rw [hord] at hd
    refine hcom d d0 hd ?_
    have h4 : (QuotientGroup.mk' K₀) (a * (b * c) ^ d * a * (b * c) ^ d * (a * (b * c) ^ d * a)⁻¹ * ((b * c) ^ d)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      have h5 := hc'.eq
      simpa only [map_mul, map_pow] using h5
    rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h4)
  rw [hord] at hL
  have h5 : 2 ≤ (J + 1) * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) :=
    Nat.mul_le_mul (show 2 ≤ J + 1 by omega) Nat.one_le_two_pow
  rw [sq] at hQ
  exact hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ((col_map hπ₀ hKD).1 hL) h85 (by omega) hQ
    fun _ => h28

/-- **No commuting powers, any index, every `K₀`**: `56·2^q + 4 ≤ m'` and `4·4^q + 16·2^q + 32 ≤ m'`. -/
theorem hamilton_cycle_of_no_commuting {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    (hcom : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a * x * (a * x * a)⁻¹ * x⁻¹ ∈ K₀ → x ∈ K₀)
    (h85 : 85 ≤ orderOf (b * c) / Nat.card K₀)
    (h56 : 56 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 4 ≤ orderOf (b * c) / Nat.card K₀)
    (hQ : 4 * 4 ^ kinds (orderOf (b * c) / Nat.card K₀) + 16 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 32 ≤
      orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_few_commuting ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 one_pos (fun d d0 hd h => ?_)
    h85 (by omega) ?_
  · have hx := hcom _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) d) h
    have h4 : (b * c) ^ (d * Nat.card K₀) = 1 := by
      rw [pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard K₀ hx)
    have h5 := Nat.le_of_dvd (Nat.mul_pos d0 Nat.card_pos) (orderOf_dvd_of_pow_eq_one h4)
    have h6 := (Nat.div_le_div_right (c := Nat.card K₀) h5)
    rw [Nat.mul_div_cancel _ Nat.card_pos] at h6
    omega
  · have h4 : (4 : ℕ) ^ kinds (orderOf (b * c) / Nat.card K₀) = (2 ^ kinds (orderOf (b * c) / Nat.card K₀)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at hQ
    refine le_trans (le_of_eq ?_) hQ
    ring

/-- **An odd index, every `K₀`.** `D = ⟨b, c⟩`, `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, and `m' = |bc|/|K₀|` is odd, at least 93 and not 105. If 3 divides `|K₀|`, then `m'` is also not one of
93, 95, 99, 111, 115, 165, 195. Then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hm : 93 ≤ orderOf (b * c) / Nat.card K₀) (h105 : orderOf (b * c) / Nat.card K₀ ≠ 105)
    (h33 : 3 ∣ Nat.card K₀ → orderOf (b * c) / Nat.card K₀ ∉ ({93, 95, 99, 111, 115, 165, 195} : Finset ℕ)) :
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
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hL := col_odd H₀ za zb zc E (by rwa [hord])
  rw [hord] at hL
  obtain ⟨k1, k2⟩ := ReflFine.odd_primes ho hm h105
  exact hamilton_cycle_of_few ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ((col_map hπ₀ hKD).1 hL) (by omega) k1 k2
    fun h => odd_primes ho hm h105 (h33 h)

end ReflLift
