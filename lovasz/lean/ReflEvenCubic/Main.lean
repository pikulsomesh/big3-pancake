import ReflEvenCubic.Lift
import ReflEvenCubic.Inst
import ReflEvenCubic.One
import ReflEvenCubic.Col
import ReflEvenCubic.Eight
import ReflShift.Final

/-! Hamilton cycles for an even index `m' = |bc|/|K₀|` with `k` prime to `m'`. -/

namespace ReflEvenCubic

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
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

/-- The facts in the quotient by `K₀`, or a Hamilton cycle: the order `m'`, the number of points, and a turn `κ < m'/2`. -/
lemma basic {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    (Even (Nat.card (G ⧸ Subgroup.closure {b, c})) ∧ 3 ≤ orderOf (b * c) / Nat.card K₀ ∧
      orderOf (b * c) / Nat.card K₀ < Nat.card (G ⧸ Subgroup.closure {b, c}) ∧
      (∀ L, ColCommon a (Subgroup.closure {b, c}) L →
        3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3 * L) ∧
      (∀ q, Odd q → Squarefree q → orderOf (b * c) / Nat.card K₀ = 4 * q →
        (∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → g = orderOf (b * c) / Nat.card K₀) →
        ColCommon a (Subgroup.closure {b, c}) (2 ^ q.primeFactors.card)) ∧
      (ColCommon a (Subgroup.closure {b, c}) 4 → 4 ∣ orderOf (b * c) / Nat.card K₀ → 22 ≤ orderOf (b * c) / Nat.card K₀ →
        ¬ Prog a b c K₀ (orderOf (b * c) / Nat.card K₀ / 2) →
        Nat.card (G ⧸ Subgroup.closure {b, c}) + 12 ≠ 3 * (orderOf (b * c) / Nat.card K₀)) ∧
      (∀ L, ColCommon a (Subgroup.closure {b, c}) L → 28 * L + 4 ≤ orderOf (b * c) / Nat.card K₀ →
        3 * (orderOf (b * c) / Nat.card K₀) + 2 ≤ Nat.card (G ⧸ Subgroup.closure {b, c})) ∧
      (109 ≤ orderOf (b * c) / Nat.card K₀ → kinds (orderOf (b * c) / Nat.card K₀) ≤ 3 →
        (∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → g = orderOf (b * c) / Nat.card K₀) →
        ColCommon a (Subgroup.closure {b, c}) 4 ∨
          3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 5) ∧
      (Odd (orderOf (b * c) / Nat.card K₀) →
        ColCommon a (Subgroup.closure {b, c}) (2 ^ (orderOf (b * c) / Nat.card K₀).primeFactors.card)) ∧
      ∃ κ : ℕ, (∃ j : ℤ, |k + (orderOf (b * c) / Nat.card K₀ : ℕ) * j| = κ) ∧
        (∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = κ) ∧ 2 * κ < orderOf (b * c) / Nat.card K₀ ∧
        Nat.Coprime κ (orderOf (b * c) / Nat.card K₀)) := by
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
  have hlt := card_lt H₀ za zb zc E
  rw [hord, ← Nat.card_congr φ] at hlt
  have hv3 : ∀ L, ColCommon a (Subgroup.closure {b, c}) L →
      3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 3 * L := fun L hL => by
    have := v_ge3 H₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL)
    rwa [hord, ← Nat.card_congr φ] at this
  have hv28 : ∀ L, ColCommon a (Subgroup.closure {b, c}) L → 28 * L + 4 ≤ orderOf (b * c) / Nat.card K₀ →
      3 * (orderOf (b * c) / Nat.card K₀) + 2 ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) := fun L hL h => by
    have := ReflLift.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL) (by rw [hord]; exact h)
    rwa [hord, ← Nat.card_congr φ] at this
  have hco4 : Odd (orderOf (b * c) / Nat.card K₀) →
      ColCommon a (Subgroup.closure {b, c}) (2 ^ (orderOf (b * c) / Nat.card K₀).primeFactors.card) := fun ho => by
    have := ReflLift.col_odd H₀ za zb zc E (by rwa [hord])
    rw [hord] at this
    exact (ReflLift.col_map hπ₀ hKD).1 this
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
  have m3 : 3 ≤ orderOf (b * c) / Nat.card K₀ := by
    have h := E.nm
    have h0 := E.n0
    by_contra h5
    have h6 : n' = 1 := by rw [hord] at h; omega
    have h7 : orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) = 2 := by rw [hord] at h ⊢; omega
    refine h2 ((QuotientGroup.eq_one_iff _).1 ?_)
    change QuotientGroup.mk' K₀ ((r * b) ^ 2) = 1
    rw [map_pow, map_mul, E.eq, h6, pow_one, mul_assoc, H₀.b2, mul_one, ← h7]
    exact pow_orderOf_eq_one _
  have hD : Nat.card ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) =
      2 * orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) := by
    rw [H₀.D_eq, card_dihedral I₀, ← orderOf_inv (QuotientGroup.mk' K₀ b * QuotientGroup.mk' K₀ c), mul_inv_rev,
      inv_eq_of_mul_eq_one_left H₀.b2, inv_eq_of_mul_eq_one_left H₀.c2]
  have hkn : (orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) : ℤ) ∣ k - n' := by
    have h4 : QuotientGroup.mk' K₀ r * QuotientGroup.mk' K₀ ((c * b) ^ k * b) = 1 := by
      rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).2 hk
    have h5 := mul_left_cancel (h4.trans E'.sq.symm)
    rw [map_mul, map_zpow, map_mul, E'.eq] at h5
    have h6 := mul_right_cancel h5
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, h6, zpow_natCast, mul_inv_cancel]
  have hn' : Nat.Coprime n' (orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b)) := by
    rw [← Nat.isCoprime_iff_coprime]
    obtain ⟨t, ht⟩ := hkn
    rw [← hord] at hco
    have e : (n' : ℤ) = k + orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) * (-t) := by linear_combination -ht
    rw [e]; exact hco.add_mul_left_left _
  have hv8 : 109 ≤ orderOf (b * c) / Nat.card K₀ → kinds (orderOf (b * c) / Nat.card K₀) ≤ 3 →
      (∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → g = orderOf (b * c) / Nat.card K₀) →
      ColCommon a (Subgroup.closure {b, c}) 4 ∨
        3 * (orderOf (b * c) / Nat.card K₀) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + 5 := by
    intro h109 hk3 hno
    obtain ⟨g, g0, gm, hg, -⟩ := ReflShift.exists_least H₀ za zb zc E'
    have hgm := hno g (hord ▸ gm) ((ReflShift.prog_iff g).2 ((ReflShift.per_iff H₀ E' g).1 ((hg g).2 dvd_rfl)))
    rw [← hord] at hgm
    subst hgm
    rcases many_eight H₀ I₀ za zb zc E hD hn' (by rwa [hord]) (by rwa [hord]) hg with h | h
    · exact Or.inl ((ReflLift.col_map hπ₀ hKD).1 h)
    · rw [hord, ← Nat.card_congr φ] at h; exact Or.inr h
  have hv12 : ColCommon a (Subgroup.closure {b, c}) 4 → 4 ∣ orderOf (b * c) / Nat.card K₀ →
      22 ≤ orderOf (b * c) / Nat.card K₀ → ¬ Prog a b c K₀ (orderOf (b * c) / Nat.card K₀ / 2) →
      Nat.card (G ⧸ Subgroup.closure {b, c}) + 12 ≠ 3 * (orderOf (b * c) / Nat.card K₀) := by
    intro hL h4 h22 hper
    have := not_twelve H₀ I₀ za zb zc E hD hn' ((ReflLift.col_map hπ₀ hKD).2 hL) (by rwa [hord]) (by rwa [hord])
      fun _ h => hper ((ReflShift.prog_iff _).2 (by
        rw [hord] at h; exact (ReflShift.per_iff H₀ E' _).1 h))
    rwa [hord, ← Nat.card_congr φ] at this
  set m := orderOf (b * c) / Nat.card K₀ with hm
  -- the smaller turn
  have hpow : ∀ j : ℤ, (c * b) ^ ((m : ℤ) * j) ∈ K₀ := by
    intro j
    have h9 : (c * b : G) ^ (m : ℤ) ∈ K₀ := by
      have h10 : (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ m = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      rw [← map_mul, ← map_pow] at h10
      rw [zpow_natCast]
      exact (QuotientGroup.eq_one_iff _).1 h10
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h9 j
  have hk' : ∀ j : ℤ, r * ((c * b) ^ (k + m * j) * b) ∈ K₀ := by
    intro j
    have e : r * ((c * b) ^ (k + m * j) * b) = r * ((c * b) ^ k * b) * (b * (c * b) ^ ((m : ℤ) * j) * b⁻¹) := by
      rw [zpow_add, inv_eq_of_mul_eq_one_left H.b2]
      simp only [mul_assoc]
      rw [← mul_assoc b b, H.b2, one_mul]
    rw [e]
    exact mul_mem hk (hn.conj_mem _ (hpow j) _)
  refine Or.inr ⟨hv, m3, hlt, hv3, hc4, hv12, hv28, hv8, hco4, ?_⟩
  have fin : ∀ j : ℤ, 2 * |k + m * j| ≤ m → ∃ κ : ℕ, (∃ j : ℤ, |k + m * j| = κ) ∧
      (∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = κ) ∧ 2 * κ < m ∧ Nat.Coprime κ m := by
    intro j hj
    have h10 : IsCoprime (k + m * j) (m : ℤ) := hco.add_mul_left_left j
    have h11 : ((k + m * j).natAbs : ℤ) = |k + m * j| := Int.natCast_natAbs _
    rw [Int.isCoprime_iff_gcd_eq_one] at h10
    have h12 : Nat.Coprime (k + m * j).natAbs m := h10
    refine ⟨(k + m * j).natAbs, ⟨j, by simp⟩, ⟨k + m * j, hk' j, by simp⟩, ?_, h12⟩
    refine lt_of_le_of_ne (by omega) fun h => ?_
    have h13 := Nat.Coprime.eq_one_of_dvd h12 ⟨2, by omega⟩
    omega
  have m0 : (0 : ℤ) < m := by omega
  have e1 := Int.emod_add_mul_ediv k m
  have e2 := Int.emod_nonneg k m0.ne'
  have e3 := Int.emod_lt_of_pos k m0
  by_cases h9 : 2 * (k % m) ≤ m
  · refine fin (-(k / m)) ?_
    have : k + m * (-(k / m)) = k % m := by rw [mul_neg]; omega
    rw [this, abs_of_nonneg e2]; exact h9
  · refine fin (-(k / m) - 1) ?_
    have : k + m * (-(k / m) - 1) = k % m - m := by rw [mul_sub, mul_neg, mul_one]; omega
    rw [this, abs_of_neg (by omega)]; omega

/-- **The turn 1.** If `r = c` or `r = bcb` modulo `K₀`, that is if `ac` has order 2 modulo `K₀`, then there is a Hamilton cycle. `m'` may
be even or odd, and there is no condition on common neighbours. -/
theorem hamilton_cycle_of_one {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (h1 : |k| = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ) := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 h1 with rfl | rfl
    exacts [isCoprime_one_left, isCoprime_one_left.neg_left]
  rcases basic ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk hco with h | ⟨hv, m3, hlt, -⟩
  · exact h
  refine ReflCubic.hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
    (L := Nat.card (G ⧸ Subgroup.closure {b, c})) (fun p q _ => Set.ncard_le_card _) (κ := 1) ⟨k, hk, by simpa using h1⟩
    (by omega) (by rw [Nat.sub_self, Nat.min_zero]; omega) (fun _ h6 => by have := Nat.le_of_dvd (by omega) h6; omega) ?_
  intro Q _ _ a' b' c' D' χ' r' n' g i neg H I xa xb xc E R hL hD hord hi hv
  have hi0 : i 0 = 0 := by omega
  refine tree_one H I xa xb xc E R hi0 hD ?_ hv
  rcases ReflCubic.turn_eq H xb xc E R with h | h
  · rw [h, hi]; exact Nat.coprime_one_left _
  · rw [hi] at h
    rw [← h, Nat.coprime_self_add_right]; exact Nat.coprime_one_right _

/-- **At most two common neighbours.** `m'` even, `k` prime to `m'`, no other condition. -/
theorem hamilton_cycle_of_even_two (he : Even (orderOf (b * c) / Nat.card K₀))
    (hL : ColCommon a (Subgroup.closure {b, c}) 2)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases basic ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk hco with h | ⟨hv, m3, hlt, hv3, -, -, -, -, -, κ, -, hκ, hκ2, hco'⟩
  · exact h
  have h4 := hv3 2 hL
  have hodd : Odd κ := by
    rw [← Nat.coprime_two_right]; exact hco'.coprime_dvd_right he.two_dvd
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨m, hm⟩ := he
  by_cases h1 : κ = 1
  · obtain ⟨k', h5, h6⟩ := hκ
    exact hamilton_cycle_of_one ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 h5 (by rw [h6, h1]; rfl)
  exact ReflCubic.hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hκ hκ2 hco' (by omega)
    fun _ _ => by omega

/-- **At most four common neighbours.** `m' ≥ 15` even or odd, `r = (cb)ᵏ b` modulo `K₀` with `k` prime to `m'` and
`|k| = κ ≤ m'/2 - 1`, and half of `m'` is not a period. If 3 divides `|K₀|` and 6 divides the number of points, there are at least
`6κ` points. -/
theorem hamilton_cycle_of_points_four (hL : ColCommon a (Subgroup.closure {b, c}) 4)
    (h15 : 15 ≤ orderOf (b * c) / Nat.card K₀)
    (hper : Even (orderOf (b * c) / Nat.card K₀) → ¬ Prog a b c K₀ (orderOf (b * c) / Nat.card K₀ / 2))
    {κ : ℕ} (hκ : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = κ) (hκ2 : 2 * κ + 2 ≤ orderOf (b * c) / Nat.card K₀)
    (hco : Nat.Coprime κ (orderOf (b * c) / Nat.card K₀))
    (hmany : 3 ∣ Nat.card K₀ → 6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      6 * κ ≤ Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨k, hk, hk1⟩ := id hκ
  have hcz : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : k.natAbs = κ := by have := Int.natCast_natAbs k; omega
    change Nat.gcd k.natAbs _ = 1
    rw [this]; exact hco
  rcases basic ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk hcz with h | ⟨hv, m3, hlt, hv3, -⟩
  · exact h
  have h4 := hv3 4 hL
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hκ (by omega) (by
    have := min_le_left 4 (κ - 1); omega) hmany hper ?_
  intro Q _ _ a' b' c' D' χ' r' n' g i neg H I xa xb xc E R hL hD hord hper' hi hv
  refine tree6 H I xa xb xc E R hL hD ?_ hper' (by rw [hord]; exact h15) (by rw [hord, hi]; exact hκ2) hv
  rw [← hord] at hco
  rcases ReflCubic.turn_eq H xb xc E R with h | h
  · rw [h, hi]; exact hco
  · rw [hi] at h
    rw [← h, Nat.coprime_add_self_right] at hco
    rw [← h, Nat.coprime_self_add_right]; exact hco.symm

end

lemma kinds_list : ∀ m < 105, 1 ≤ m → (kinds m ≤ 1 ∨ m = 12 ∨ m = 20 ∨ kinds m = 2 ∧ 22 ≤ m ∨ kinds m = 2 ∧ m % 2 = 1 ∨
    m = 60 ∨ m = 84) := by
  unfold ReflEv.kinds
  decide +kernel

lemma kinds_list2 : ∀ m < 452, 105 ≤ m → (m % 2 = 1 ∨ kinds m ≤ 2 ∨ kinds m ≤ 3 ∧ 109 ≤ m ∨ m = 420) := by
  unfold ReflEv.kinds
  decide +kernel

lemma kinds_large {m : ℕ} (h : 452 ≤ m) : 28 * 2 ^ kinds m + 4 ≤ m := by
  obtain ⟨-, h1⟩ := ReflCore.kinds_big (by omega : 165 ≤ m) rfl
  by_cases h2 : kinds m ≤ 4
  · have := Nat.pow_le_pow_right two_pos h2
    omega
  · have h3 := Nat.pow_le_pow_right two_pos (by omega : 5 ≤ kinds m)
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h3
    rw [hx] at h1 ⊢
    nlinarith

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

/-- **At most four common neighbours, `m'` even.** `m' ≥ 22` even, `k` prime to `m'`, and half of `m'` is not a period. No condition on
`K₀` or on the number of points. -/
theorem hamilton_cycle_of_even_four (he : Even (orderOf (b * c) / Nat.card K₀))
    (hL : ColCommon a (Subgroup.closure {b, c}) 4) (h22 : 22 ≤ orderOf (b * c) / Nat.card K₀)
    (hper : ¬ Prog a b c K₀ (orderOf (b * c) / Nat.card K₀ / 2))
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases basic ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk hco with h | ⟨hv, m3, hlt, hv3, -, hv12, -, -, -, κ, -, hκ, hκ2, hco'⟩
  · exact h
  have h4 := hv3 4 hL
  have h5 := hv12 hL
  have hodd : Odd κ := by
    rw [← Nat.coprime_two_right]; exact hco'.coprime_dvd_right he.two_dvd
  refine hamilton_cycle_of_points_four ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL (by omega) (fun _ => hper) hκ
    (by obtain ⟨m, hm⟩ := he; omega) hco' fun _ h6 => ?_
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨m, hm⟩ := he
  by_cases h7 : 4 ∣ orderOf (b * c) / Nat.card K₀
  · have := h5 h7 h22 hper
    omega
  · omega

/-- **Every even index, `k` prime to it.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, `(rb)² ∉ K₀`, `m' = |bc|/|K₀|` is even, `r = (cb)ᵏ b` modulo `K₀` with `k` prime to `m'`, and there is no proper period: no
power `x ∉ K₀` of `bc` with `[x, axa] ∈ K₀` and `(xba)³ ∈ K₀`. Then the Cayley graph has a Hamilton cycle. There is no other condition on
`m'`, on `K₀` or on the number of points. -/
theorem hamilton_cycle_of_even_coprime (he : Even (orderOf (b * c) / Nat.card K₀))
    (hno : ∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → (c * b) ^ g ∈ K₀)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases basic ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk hco with h | ⟨hv, m3, hlt, hv3, hc4, -, hv28, hv8, -⟩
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
  have hper : ¬ Prog a b c K₀ (orderOf (b * c) / Nat.card K₀ / 2) := fun h => by
    obtain ⟨m, hm⟩ := id he
    have := hno' _ ⟨2, by omega⟩ h
    omega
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
  have two := fun hL => hamilton_cycle_of_even_two ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 he hL hk hco
  have four := fun hL h22 => hamilton_cycle_of_even_four ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 he hL h22 hper hk hco
  by_cases k1 : kinds (orderOf (b * c) / Nat.card K₀) ≤ 1
  · exact two (ReflLift.col_mono hcol ((Nat.pow_le_pow_right two_pos k1).trans (by norm_num)))
  have hq : ∀ q, orderOf (b * c) / Nat.card K₀ = 4 * q → Odd q → Squarefree q →
      ColCommon a (Subgroup.closure {b, c}) (2 ^ q.primeFactors.card) := fun q h h' h'' => hc4 q h' h'' h hno'
  have p3 : (3 : ℕ).Prime := by norm_num
  have p5 : (5 : ℕ).Prime := by norm_num
  have p7 : (7 : ℕ).Prime := by norm_num
  by_cases h60 : orderOf (b * c) / Nat.card K₀ = 60
  · exact four (ReflLift.col_mono (hq 15 (by omega) (by decide) (by decide +kernel)) (by decide +kernel)) (by omega)
  by_cases h84 : orderOf (b * c) / Nat.card K₀ = 84
  · exact four (ReflLift.col_mono (hq 21 (by omega) (by decide) (by decide +kernel)) (by decide +kernel)) (by omega)
  by_cases h12 : orderOf (b * c) / Nat.card K₀ = 12
  · exact two (ReflLift.col_mono (hq 3 (by omega) (by decide) p3.squarefree) (by decide +kernel))
  by_cases h20 : orderOf (b * c) / Nat.card K₀ = 20
  · exact two (ReflLift.col_mono (hq 5 (by omega) (by decide) p5.squarefree) (by decide +kernel))
  by_cases k2 : kinds (orderOf (b * c) / Nat.card K₀) ≤ 2
  · refine four (ReflLift.col_mono hcol ((Nat.pow_le_pow_right two_pos k2).trans (by norm_num))) ?_
    by_contra h
    obtain ⟨m, hm⟩ := id he
    rcases kinds_list (orderOf (b * c) / Nat.card K₀) (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  have h105 : 105 ≤ orderOf (b * c) / Nat.card K₀ := by
    by_contra h
    rcases kinds_list (orderOf (b * c) / Nat.card K₀) (by omega) (by omega) with h | h | h | h | h | h | h <;> omega
  by_cases k3 : kinds (orderOf (b * c) / Nat.card K₀) ≤ 3
  · have h109 : 109 ≤ orderOf (b * c) / Nat.card K₀ := by
      by_contra h
      obtain ⟨m, hm⟩ := id he
      rcases kinds_list2 (orderOf (b * c) / Nat.card K₀) (by omega) h105 with h | h | ⟨h, h'⟩ | h <;> omega
    rcases hv8 h109 k3 hno' with hL | h
    · exact four hL (by omega)
    · refine ReflTiny.hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
        (ReflLift.col_mono hcol ((Nat.pow_le_pow_right two_pos k3).trans (by norm_num : 2 ^ 3 ≤ 8)))
        (Or.inr (Or.inr (Or.inl ⟨le_rfl, h105⟩))) fun _ _ => ?_
      obtain ⟨m, hm⟩ := id he
      omega
  by_cases h420 : orderOf (b * c) / Nat.card K₀ = 420
  · have hL : ColCommon a (Subgroup.closure {b, c}) 8 :=
      ReflLift.col_mono (hq 105 (by omega) (by decide) (by decide +kernel)) (by decide +kernel)
    exact ReflTiny.hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL
      (Or.inr (Or.inr (Or.inl ⟨le_rfl, h105⟩))) fun _ _ => by have := hv28 8 hL (by omega); omega
  refine ReflShift.hamilton_cycle_of_no_progression ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hno (by omega)
    (Or.inr (by omega)) h60 h84 fun h => kinds_large ?_
  by_contra h452
  obtain ⟨m, hm⟩ := id he
  rcases kinds_list2 (orderOf (b * c) / Nat.card K₀) (by omega) h105 with h | h | ⟨h, h'⟩ | h <;> omega

/-- **An odd index, `k` prime to it.** As `ReflCubic.hamilton_cycle_of_coprime`, without a condition on `K₀` or on the number of points,
if `2k` is not `1` or `-1` modulo `m'`. -/
theorem hamilton_cycle_of_odd_coprime (ho : Odd (orderOf (b * c) / Nat.card K₀))
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ))
    (hk1 : ¬ ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) ∣ 2 * k - 1) (hk2 : ¬ ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) ∣ 2 * k + 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h1 : (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 1
  · exact ReflCubic.hamilton_cycle_of_odd_coprime ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inl h1) hk hco
  by_cases h47 : 47 ≤ orderOf (b * c) / Nat.card K₀
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inr (Or.inl h47))
  have key : ∀ m < 47, Odd m → ¬ m.primeFactors.card ≤ 1 → 15 ≤ m ∧ m.primeFactors.card ≤ 2 := by decide +kernel
  obtain ⟨h4, h5⟩ := key _ (by omega) ho h1
  rcases basic ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk hco with h |
    ⟨hv, m3, hlt, hv3, -, -, -, -, hco4, κ, ⟨j, hj⟩, hκ, hκ2, hco'⟩
  · exact h
  have hL := ReflLift.col_mono (hco4 ho) ((Nat.pow_le_pow_right two_pos h5).trans (by norm_num : 2 ^ 2 ≤ 4))
  have h6 := hv3 4 hL
  have h7 : 2 * κ + 1 ≠ orderOf (b * c) / Nat.card K₀ := by
    intro h
    have hz : 2 * (κ : ℤ) + 1 = ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ) := by exact_mod_cast h
    rcases abs_choice (k + (orderOf (b * c) / Nat.card K₀ : ℕ) * j) with h8 | h8 <;> rw [hj] at h8
    · exact hk2 ⟨1 - 2 * j, by linear_combination hz - 2 * h8⟩
    · exact hk1 ⟨-1 - 2 * j, by linear_combination -hz + 2 * h8⟩
  obtain ⟨o, ho'⟩ := id ho
  exact hamilton_cycle_of_points_four ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL h4
    (fun he => absurd ho (Nat.not_odd_iff_even.2 he)) hκ (by omega) hco' fun _ _ => by
      obtain ⟨y, hy⟩ := hv
      omega

/-- **Index 4.** `|bc|/|K₀| = 4`: a Hamilton cycle, with no other condition. Here `k` is odd, because `(rb)² ∉ K₀`. -/
theorem hamilton_cycle_of_index_four (h4 : orderOf (b * c) / Nat.card K₀ = 4)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have ic : ∀ j : ℤ, (c * b) ^ j = (b * c) ^ (-j) := fun j => by
    rw [zpow_neg, ← inv_zpow, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  have hrotK : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  obtain ⟨n, n0, hn, e⟩ := ReflEvenCore.ker_form hrotK
  have n4 : n = 4 := by rw [← h4, hn, Nat.mul_div_cancel_left _ Nat.card_pos]
  have h5 : ∀ j : ℤ, (c * b) ^ (4 * j) ∈ K₀ := fun j => by
    have h6 : (c * b) ^ (4 : ℤ) ∈ K₀ := by
      rw [ic, zpow_neg, inv_mem_iff, e, n4]
      have h7 : (b * c) ^ 4 ∈ OddOverlap.Ker b c 4 := Subgroup.mem_zpowers _
      exact (zpow_natCast (b * c) 4).symm ▸ h7
    rw [zpow_mul]
    exact Subgroup.zpow_mem K₀ h6 j
  have hodd : Odd k := by
    by_contra h
    obtain ⟨j, hj⟩ := Int.not_odd_iff_even.1 h
    refine h2 ?_
    set x := r * ((c * b) ^ k * b) with hx
    have e1 : r * b = x * (c * b) ^ k := by
      have : (c * b) ^ k * b * ((c * b) ^ k * b) = 1 := by
        have e2 : b * (c * b) ^ k * b⁻¹ = ((c * b) ^ k)⁻¹ := by
          rw [← conj_zpow, ← inv_zpow]; congr 1
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2, mul_assoc, mul_assoc, I.b2, mul_one]
        rw [inv_eq_of_mul_eq_one_left I.b2] at e2
        rw [mul_assoc, ← mul_assoc b, e2, mul_inv_cancel]
      have e3 : x * ((c * b) ^ k * b) = r := by rw [hx, mul_assoc, this, mul_one]
      rw [← e3, mul_assoc x, mul_assoc _ b b, I.b2, mul_one]
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 (hrotK hk)
    have com : Commute x ((c * b) ^ k) := by
      rw [ic, ← ht]; exact Commute.zpow_zpow_self _ _ _
    rw [e1, com.mul_pow, ← zpow_natCast ((c * b) ^ k), ← zpow_mul, hj, show (j + j) * ((2 : ℕ) : ℤ) = 4 * j by push_cast; ring]
    exact mul_mem (Subgroup.pow_mem _ hk 2) (h5 j)
  have hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ) := by
    rw [h4]
    have : IsCoprime k (2 : ℤ) := by
      obtain ⟨j, hj⟩ := hodd
      exact ⟨1, -j, by rw [hj]; ring⟩
    have := this.pow_right (n := 2); norm_num at this; exact_mod_cast this
  rcases basic ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk hco with h | ⟨-, -, -, -, -, -, -, -, -, κ, -, ⟨k', h6, h7⟩, hκ2, hco'⟩
  · exact h
  rw [h4] at hκ2 hco'
  have h8 : κ = 1 := by
    have h9 : κ < 2 := by omega
    interval_cases κ
    · norm_num at hco'
    · rfl
  exact hamilton_cycle_of_one ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 h6 (by rw [h7, h8]; rfl)

end

end ReflEvenCubic
