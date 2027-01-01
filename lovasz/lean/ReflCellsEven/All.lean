import ReflCellsEven.Main

/-! Hamilton cycles for an even index `m' = |bc|/|K₀|` and any reflection in `D ∩ aDa`, if there is no proper period. -/

namespace ReflCellsEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCubic
open Dense (ColCommon)
open ReflEv (kinds)
open ReflShift (Prog Per)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
include ha hb hc hab hac hbc hgen h3 hr hrot har hK h2

/-- The number of points, and the common neighbours for `m' = 4q`. -/
lemma facts : (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    ((∀ L, ColCommon a (Subgroup.closure {b, c}) L →
        3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3 * L) ∧
      (∀ q, Odd q → Squarefree q → orderOf (b * c) / Nat.card K₀ = 4 * q →
        (∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → g = orderOf (b * c) / Nat.card K₀) →
        ColCommon a (Subgroup.closure {b, c}) (2 ^ q.primeFactors.card)) ∧
      ∀ L, ColCommon a (Subgroup.closure {b, c}) L → 28 * L + 4 ≤ orderOf (b * c) / Nat.card K₀ →
        3 * (orderOf (b * c) / Nat.card K₀) + 2 ≤ Nat.card (G ⧸ Subgroup.closure {b, c})) := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact Or.inl (PathTheorem.cycle_of_mem I hgen haD)
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact Or.inl (cycle_of_odd I ha hb hc hgen h3 hv)
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have E' : EvenRefl.Fl (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c)
      ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) χ₀ (QuotientGroup.mk' K₀ r) n' :=
    ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have hv3 : ∀ L, ColCommon a (Subgroup.closure {b, c}) L →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3 * L := fun L hL => by
    have := v_ge3 H₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL)
    rwa [hord, ← Nat.card_congr φ] at this
  have hv28 : ∀ L, ColCommon a (Subgroup.closure {b, c}) L → 28 * L + 4 ≤ orderOf (b * c) / Nat.card K₀ →
      3 * (orderOf (b * c) / Nat.card K₀) + 2 ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) := fun L hL h => by
    have := ReflLift.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL) (by rw [hord]; exact h)
    rwa [hord, ← Nat.card_congr φ] at this
  have hc4 : ∀ q, Odd q → Squarefree q → orderOf (b * c) / Nat.card K₀ = 4 * q →
      (∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → g = orderOf (b * c) / Nat.card K₀) →
      ColCommon a (Subgroup.closure {b, c}) (2 ^ q.primeFactors.card) := by
    intro q qo sq hq hno
    obtain ⟨g, g0, gm, hg, -⟩ := ReflShift.exists_least H₀ za zb zc E'
    have hgm : g = 4 * q := by
      rw [← hq]
      exact hno g (hord ▸ gm) ((ReflShift.prog_iff g).2 ((ReflShift.per_iff H₀ E' g).1 ((hg g).2 dvd_rfl)))
    subst hgm
    exact (ReflLift.col_map hπ₀ hKD).1 (col_four H₀ za zb zc E' qo sq (hord.trans hq) hg)
  exact Or.inr ⟨hv3, hc4, hv28⟩

/-- A turn `κ < m'/2`. -/
lemma exists_turn (he : Even (orderOf (b * c) / Nat.card K₀)) (h18 : 14 ≤ orderOf (b * c) / Nat.card K₀) : (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    ∃ k : ℤ, ∃ κ : ℕ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = κ ∧ 0 < κ ∧ 2 * κ < orderOf (b * c) / Nat.card K₀ := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl <| PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact Or.inl <| PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  generalize hm : orderOf (b * c) / Nat.card K₀ = m at *
  obtain ⟨o, ho⟩ := id he
  -- `r` as a power of `cb` times `b`
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ := by
    refine ⟨n', ?_⟩
    have h4 : QuotientGroup.mk' K₀ (r * ((c * b) ^ (n' : ℤ) * b)) = 1 := by
      rw [map_mul, map_mul, map_zpow, map_mul, zpow_natCast, ← E.eq]; exact E.sq
    exact (QuotientGroup.eq_one_iff _).1 h4
  have hpow : ∀ j : ℤ, (c * b) ^ ((m : ℤ) * j) ∈ K₀ := by
    intro j
    have h9 : (c * b : G) ^ (m : ℤ) ∈ K₀ := by
      have h10 : (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ m = 1 := by
        rw [← hord]; exact pow_orderOf_eq_one _
      rw [← map_mul, ← map_pow] at h10
      have h11 : (c * b : G) ^ m ∈ K₀ := (QuotientGroup.eq_one_iff _).1 h10
      rw [zpow_natCast]; exact h11
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h9 j
  have hk' : ∀ j : ℤ, r * ((c * b) ^ (k₀ + (m : ℤ) * j) * b) ∈ K₀ := by
    intro j
    have e : r * ((c * b) ^ (k₀ + (m : ℤ) * j) * b) = r * ((c * b) ^ k₀ * b) * (b * (c * b) ^ ((m : ℤ) * j) * b⁻¹) := by
      rw [zpow_add, inv_eq_of_mul_eq_one_left H.b2]
      simp only [mul_assoc]
      rw [← mul_assoc b b, H.b2, one_mul]
    rw [e]
    exact mul_mem hk₀ (hn.conj_mem _ (hpow j) _)
  -- twice the turn is not a multiple of `m`
  have hnz : ∀ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ → ¬ (m : ℤ) ∣ 2 * k := by
    rintro k hk ⟨j, hj⟩
    refine h2 ((QuotientGroup.eq_one_iff _).1 ?_)
    have h4 : QuotientGroup.mk' K₀ r * QuotientGroup.mk' K₀ ((c * b) ^ k * b) = 1 := by
      rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).2 hk
    have h5 := mul_left_cancel (h4.trans E.sq.symm)
    have h6 : QuotientGroup.mk' K₀ ((c * b) ^ (2 * k)) = 1 := by
      rw [hj]; exact (QuotientGroup.eq_one_iff _).2 (hpow j)
    change QuotientGroup.mk' K₀ ((r * b) ^ 2) = 1
    rw [map_pow, map_mul, ← h5, ← map_mul, mul_assoc, H.b2, mul_one, ← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm k]
    exact h6
  obtain ⟨k, hk, hkm⟩ : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 2 * |k| < m := by
    have m0 : (0 : ℤ) < m := by omega
    have h4 := Int.emod_nonneg k₀ m0.ne'
    have h5 := Int.emod_lt_of_pos k₀ m0
    have h6 := Int.emod_add_mul_ediv k₀ m
    have e1 : k₀ + (m : ℤ) * (-(k₀ / m)) = k₀ % m := by linear_combination -h6
    have e2 : k₀ + (m : ℤ) * (-(k₀ / m) - 1) = k₀ % m - m := by linear_combination -h6
    have a1 := hk' (-(k₀ / m))
    have a2 := hk' (-(k₀ / m) - 1)
    rw [e1] at a1
    rw [e2] at a2
    have h7 := hnz _ a1
    have h8 : 2 * (k₀ % m) ≠ m := fun h => h7 (by rw [h])
    by_cases h9 : 2 * (k₀ % m) < m
    · exact ⟨_, a1, by rw [abs_of_nonneg h4]; exact h9⟩
    · exact ⟨_, a2, by rw [abs_of_nonpos (by omega)]; omega⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, |k| = κ := ⟨k.natAbs, Int.abs_eq_natAbs k⟩
  have κ0 : 0 < κ := by
    rcases Nat.eq_zero_or_pos κ with h | h
    · rw [h, Nat.cast_zero, abs_eq_zero] at hκ
      exact absurd (by rw [hκ]; simp) (hnz k hk)
    · exact h
  have hκm : 2 * κ < m := by rw [hκ] at hkm; exact_mod_cast hkm
  exact Or.inr ⟨k, κ, hk, hκ, κ0, hκm⟩

/-- **Larger indices.** As `ReflTiny.hamilton_cycle_of_points` for even `m'`, with a weaker condition on the number of points. -/
theorem hamilton_cycle_of_nice (he : Even (orderOf (b * c) / Nat.card K₀)) {L : ℕ} (h8 : L ≤ 8) (h51 : 51 ≤ orderOf (b * c) / Nat.card K₀)
    (hL : ColCommon a (Subgroup.closure {b, c}) L) (hn : ReflTiny.Nice (orderOf (b * c) / Nat.card K₀) L)
    (hmany : 3 ∣ Nat.card K₀ → 6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 6 ∨
      4 ∣ orderOf (b * c) / Nat.card K₀ ∧ 3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 12 ∧
        ∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → (c * b) ^ g ∈ K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases facts ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h | ⟨hv3, -, -⟩
  · exact h
  rcases exists_turn ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 he (by omega) with h | ⟨k, κ, hk, hκ, κ0, hκm⟩
  · exact h
  have hv := hv3 L hL
  obtain ⟨o, ho⟩ := id he
  by_cases hco : Nat.gcd κ (orderOf (b * c) / Nat.card K₀) = 1 ∧ ∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → (c * b) ^ g ∈ K₀
  · refine ReflEvenCubic.hamilton_cycle_of_even_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 he hco.2 hk ?_
    rw [Int.isCoprime_iff_gcd_eq_one]
    have e : k.natAbs = κ := by have := Int.natCast_natAbs k; omega
    change Nat.gcd k.natAbs _ = 1
    rw [e]; exact hco.1
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL (κ := κ) ⟨hk, hκ⟩ hκm
    (by have := min_le_left L (κ - 1); omega) (fun h h6 => ?_) ?_
  · rcases hmany h h6 with h | ⟨h4, h, hno⟩
    · omega
    · have h7 : 2 * κ + 2 ≠ orderOf (b * c) / Nat.card K₀ := fun h7 => by
        refine hco ⟨?_, hno⟩
        obtain ⟨t, ht⟩ := h4
        have d1 := Nat.gcd_dvd_left κ (orderOf (b * c) / Nat.card K₀)
        have d2 := Nat.gcd_dvd_right κ (orderOf (b * c) / Nat.card K₀)
        set d := Nat.gcd κ (orderOf (b * c) / Nat.card K₀)
        have d3 : d ∣ 2 := (Nat.dvd_add_right (d1.mul_left 2)).1 (by rw [h7]; exact d2)
        have d4 := Nat.le_of_dvd two_pos d3
        have d5 : d ≠ 2 := fun h => by
          rw [h] at d1
          obtain ⟨x, hx⟩ := d1
          omega
        have d6 : 0 < d := Nat.pos_of_dvd_of_pos d3 two_pos
        omega
      omega
  · intro Q _ _ a' b' c' D' χ' r' n₁ g i neg H I xa xb xc E R hL hD hord' hi hneg hv
    exact ReflTiny.exists_set H I xa xb xc E R hL hD (by rw [hord']; exact hn) hv

/-- **Every even index from 14 on, any turn.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, `(rb)² ∉ K₀`, `m' = |bc|/|K₀| ≥ 14` is even, and there is no proper period: no power `x ∉ K₀` of `bc` with
`[x, axa] ∈ K₀` and `(xba)³ ∈ K₀`. Then the Cayley graph has a Hamilton cycle in each of these cases:
`m'` is a power of 2 or twice a power of an odd prime (`kinds m' ≤ 1`); `m' = 4p` with an odd prime `p`; `m' = 4pq ≥ 51` with different odd primes; `m' = 420`; `m' ≥ 51` and 3 does not
divide `|K₀|`; `m' ≥ 51` and `kinds m' ≤ 2`, and 4 divides `m'` or there are not exactly `3m' - 12` points; `m' ≥ 28 · 2^kinds + 4`. There is no condition on the power `k` with `r = (cb)ᵏ b` modulo `K₀`. -/
theorem hamilton_cycle_of_even (he : Even (orderOf (b * c) / Nat.card K₀)) (h18 : 14 ≤ orderOf (b * c) / Nat.card K₀)
    (hno : ∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → (c * b) ^ g ∈ K₀)
    (hm : kinds (orderOf (b * c) / Nat.card K₀) ≤ 1 ∨ (∃ p, p.Prime ∧ Odd p ∧ orderOf (b * c) / Nat.card K₀ = 4 * p) ∨
      (51 ≤ orderOf (b * c) / Nat.card K₀ ∧ ∃ q, Odd q ∧ Squarefree q ∧ q.primeFactors.card ≤ 2 ∧ orderOf (b * c) / Nat.card K₀ = 4 * q) ∨
      orderOf (b * c) / Nat.card K₀ = 420 ∨
      (51 ≤ orderOf (b * c) / Nat.card K₀ ∧ ¬ 3 ∣ Nat.card K₀) ∨
      (51 ≤ orderOf (b * c) / Nat.card K₀ ∧ kinds (orderOf (b * c) / Nat.card K₀) ≤ 2 ∧
        (4 ∣ orderOf (b * c) / Nat.card K₀ ∨ Nat.card (G ⧸ Subgroup.closure {b, c}) + 12 ≠ 3 * (orderOf (b * c) / Nat.card K₀))) ∨
      28 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 4 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases facts ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h | ⟨hv3, hc4, hv28⟩
  · exact h
  have hno' : ∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → g = orderOf (b * c) / Nat.card K₀ := by
    intro g gm hg
    have hx := hno g gm hg
    have g0 : 0 < g := Nat.pos_of_dvd_of_pos gm (by omega)
    have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
    have hcb : orderOf (c * b) = orderOf (b * c) := by
      rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
    have h4 : (c * b) ^ (g * Nat.card K₀) = 1 := by
      rw [pow_mul]; exact orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard K₀ hx)
    have h5 := Nat.le_of_dvd (Nat.mul_pos g0 Nat.card_pos) (orderOf_dvd_of_pow_eq_one h4)
    have h6 := Nat.div_le_div_right (c := Nat.card K₀) h5
    rw [Nat.mul_div_cancel _ Nat.card_pos, hcb] at h6
    exact le_antisymm (Nat.le_of_dvd (by omega) gm) h6
  have hcol : ColCommon a (Subgroup.closure {b, c}) (2 ^ kinds (orderOf (b * c) / Nat.card K₀)) ∨
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    rcases ReflShift.structure_or ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h | ⟨g, g0, gm, h4, hL, -⟩
    · exact Or.inr h
    · have := hno' g gm ((h4 g).2 dvd_rfl)
      subst this
      rw [Nat.div_self g0, mul_one] at hL
      exact Or.inl hL
  rcases hcol with hcol | h
  swap
  · exact h
  have two := fun hL => hamilton_cycle_of_two_common ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL he h18
  by_cases k1 : kinds (orderOf (b * c) / Nat.card K₀) ≤ 1
  · exact two (ReflLift.col_mono hcol ((Nat.pow_le_pow_right two_pos k1).trans (by norm_num)))
  rcases hm with h | ⟨p, hp, hpo, h⟩ | h
  · exact absurd h k1
  · exact two (ReflLift.col_mono (hc4 p hpo hp.squarefree h hno') (by rw [hp.primeFactors]; simp))
  have h4q : 51 ≤ orderOf (b * c) / Nat.card K₀ → (∃ q, Odd q ∧ Squarefree q ∧ q.primeFactors.card ≤ 2 ∧ orderOf (b * c) / Nat.card K₀ = 4 * q) → ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    rintro h51 ⟨q, q1, q2, q3, q4⟩
    have hL : ColCommon a (Subgroup.closure {b, c}) 4 :=
      ReflLift.col_mono (hc4 q q1 q2 q4 hno') ((Nat.pow_le_pow_right two_pos q3).trans (by norm_num))
    have hv := hv3 4 hL
    exact hamilton_cycle_of_nice ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 he (L := 4) (by norm_num) h51 hL
      (Or.inr (Or.inl ⟨le_rfl, h51⟩)) fun _ h6 => Or.inr ⟨⟨q, q4⟩, by omega, hno⟩
  rcases h with h | h
  · exact h4q h.1 h.2
  rcases h with h | h
  · have hL : ColCommon a (Subgroup.closure {b, c}) 8 :=
      ReflLift.col_mono (hc4 105 (by decide) (by decide +kernel) (by omega) hno') (by decide +kernel)
    have hv := hv28 8 hL (by omega)
    exact hamilton_cycle_of_nice ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 he (L := 8) (by norm_num) (by omega) hL
      (Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega⟩))) fun _ _ => Or.inl (by omega)
  rcases (by tauto : (51 ≤ orderOf (b * c) / Nat.card K₀ ∧ kinds (orderOf (b * c) / Nat.card K₀) ≤ 2 ∧ (4 ∣ orderOf (b * c) / Nat.card K₀ ∨ Nat.card (G ⧸ Subgroup.closure {b, c}) + 12 ≠ 3 * (orderOf (b * c) / Nat.card K₀))) ∨
      ((51 ≤ orderOf (b * c) / Nat.card K₀ ∧ ¬ 3 ∣ Nat.card K₀) ∨ 28 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 4 ≤ orderOf (b * c) / Nat.card K₀)) with ⟨h51, k2, h'⟩ | h
  · have hL : ColCommon a (Subgroup.closure {b, c}) 4 := ReflLift.col_mono hcol ((Nat.pow_le_pow_right two_pos k2).trans (by norm_num))
    have hv := hv3 4 hL
    obtain ⟨o, ho⟩ := id he
    refine hamilton_cycle_of_nice ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 he (L := 4) (by norm_num) h51 hL
      (Or.inr (Or.inl ⟨le_rfl, h51⟩)) fun _ h6 => ?_
    rcases h' with h' | h'
    · exact Or.inr ⟨h', by omega, hno⟩
    · left; omega
  have h51 : 51 ≤ orderOf (b * c) / Nat.card K₀ := by
    rcases h with h | h
    · exact h.1
    · have := Nat.pow_le_pow_right two_pos (by omega : 2 ≤ kinds (orderOf (b * c) / Nat.card K₀))
      omega
  have h28 : 3 ∣ Nat.card K₀ → 28 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 4 ≤ orderOf (b * c) / Nat.card K₀ := fun h' => by
    rcases h with h | h
    exacts [absurd h' h.2, h]
  have four := fun hL h' => ReflTiny.hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (L := 4) hL
    (Or.inr (Or.inl ⟨le_rfl, h51⟩)) fun h => absurd h h'
  by_cases h60 : orderOf (b * c) / Nat.card K₀ = 60
  · refine four (ReflLift.col_mono (hc4 15 (by decide) (by decide +kernel) (by omega) hno') (by decide +kernel)) fun h' => ?_
    have := h28 h'
    have := Nat.pow_le_pow_right two_pos (by omega : 2 ≤ kinds (orderOf (b * c) / Nat.card K₀))
    omega
  by_cases h84 : orderOf (b * c) / Nat.card K₀ = 84
  · refine four (ReflLift.col_mono (hc4 21 (by decide) (by decide +kernel) (by omega) hno') (by decide +kernel)) fun h' => ?_
    have := h28 h'
    have := Nat.pow_le_pow_right two_pos (by omega : 2 ≤ kinds (orderOf (b * c) / Nat.card K₀))
    omega
  exact ReflShift.hamilton_cycle_of_no_progression ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hno (by omega)
    (Or.inr h51) h60 h84 h28

end

end ReflCellsEven
