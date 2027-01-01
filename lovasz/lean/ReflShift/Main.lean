import ReflShift.Group
import ReflTiny.Even

/-! Hamilton cycles, if there is no progression of solutions, or if its difference is large. -/

namespace ReflShift

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- `Prog` in the quotient. -/
lemma prog_iff {G : Type u} [Group G] {a b c : G} {K₀ : Subgroup G} [K₀.Normal] (d : ℕ) :
    Prog a b c K₀ d ↔ Commute ((QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ (d : ℤ))
      (QuotientGroup.mk' K₀ a * (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ (d : ℤ) * QuotientGroup.mk' K₀ a) ∧
      Pure (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c) (d : ℤ) := by
  have hK1 : ∀ x : G, x ∈ K₀ ↔ QuotientGroup.mk' K₀ x = 1 := fun x => by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  unfold Prog Dense.Pure
  rw [hK1, hK1]
  refine and_congr ?_ ?_
  · simp only [map_mul, map_inv, map_pow, zpow_natCast]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact ⟨fun h => h.symm, fun h => h.eq.symm⟩
  · simp only [map_mul, map_pow, zpow_natCast]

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

/-- **The structure of the common neighbours.** `D ∩ aDa` contains a reflection `r` of `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, `(rb)² ∉ K₀`, and `m' = |bc|/|K₀|`. If the Cayley graph has no Hamilton cycle, then there is a divisor `g` of `m'` such
that, modulo `K₀`, the powers `x = (cb)ᵈ` with `[x, axa] = 1` and `(xba)³ = 1` are exactly those with `g ∣ d`. Two points on a
common hexagon have at most `2^(kinds g) · m'/g` common neighbours. If `g < m'`, there is an `h` with `2h ∣ g` such that
`e` is an odd multiple of `h` if `((cb)ᵉ ar)³ = 1`, or if `r = (cb)ᵉ b`, and the number of common neighbours is at most `m'/(2h)`. -/
theorem structure_or : (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    ∃ g : ℕ, 0 < g ∧ g ∣ orderOf (b * c) / Nat.card K₀ ∧ (∀ d : ℕ, Prog a b c K₀ d ↔ g ∣ d) ∧
      ColCommon a (Subgroup.closure {b, c}) (2 ^ kinds g * (orderOf (b * c) / Nat.card K₀ / g)) ∧
      (g < orderOf (b * c) / Nat.card K₀ → ∃ h : ℕ, 0 < h ∧ 2 * h ∣ g ∧
        ColCommon a (Subgroup.closure {b, c}) (orderOf (b * c) / Nat.card K₀ / (2 * h)) ∧
        (∀ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ → ∃ i, k = h * (2 * i + 1)) ∧
        ∀ e : ℤ, ((c * b) ^ e * (a * r)) ^ 3 ∈ K₀ → ∃ i, e = h * (2 * i + 1)) := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact Or.inl (PathTheorem.cycle_of_mem I hgen haD)
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n, hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have E' : EvenRefl.Fl (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c)
      ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) χ₀ (QuotientGroup.mk' K₀ r) n :=
    ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩
  have hK1 : ∀ x : G, QuotientGroup.mk' K₀ x = 1 ↔ x ∈ K₀ := fun x => by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  obtain ⟨g, g0, gm, hg, hL⟩ := exists_least H₀ za zb zc E'
  have hg' : ∀ d : ℕ, Prog a b c K₀ d ↔ g ∣ d := fun d => by
    rw [prog_iff, ← per_iff H₀ E', hg]; exact Int.natCast_dvd_natCast
  refine Or.inr ⟨g, g0, hord ▸ gm, hg', (ReflLift.col_map hπ₀ hKD).1 (hord ▸ hL), fun hlt => ?_⟩
  obtain ⟨h, h0, h1, ⟨i, hi⟩, hs, -, hL2⟩ := exists_half_group H₀ za zb zc E' gm ((hg g).2 dvd_rfl) fun h => by
    have := Nat.le_of_dvd g0 (orderOf_dvd_of_pow_eq_one h)
    rw [hord] at this; omega
  refine ⟨h, h0, h1, (ReflLift.col_map hπ₀ hKD).1 (hord ▸ hL2), fun k hk => ?_, fun e he => hs e ?_⟩
  · have h4 : QuotientGroup.mk' K₀ r * QuotientGroup.mk' K₀ ((c * b) ^ k * b) = 1 := by rw [← map_mul]; exact (hK1 _).2 hk
    have h5 := mul_left_cancel (h4.trans E'.sq.symm)
    rw [map_mul, map_zpow, map_mul, E'.eq] at h5
    have h6 := mul_right_cancel h5
    have h7 : (orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) : ℤ) ∣ k - n := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, h6, zpow_natCast, mul_inv_cancel]
    obtain ⟨t, ht⟩ : ((2 * h : ℕ) : ℤ) ∣ k - n := (Int.natCast_dvd_natCast.2 (h1.trans gm)).trans h7
    exact ⟨i + t, by push_cast at ht; linear_combination ht + hi⟩
  · refine ReflDenseEven.sol_of_cube (E'.xx H₀) ?_
    have := (hK1 _).2 he
    simpa only [map_mul, map_pow, map_zpow] using this

/-- **Large differences.** Let every `g ∣ m'` for which `x = (cb)^g` commutes with `axa` and `(xba)³ = 1`, modulo `K₀`, satisfy
`Nice m' (2^(kinds g)·m'/g)`, and, if 3 divides `|K₀|`, `28·2^(kinds g)·m'/g + 4 ≤ m'`. Then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_progressions
    (hg : ∀ g, 0 < g → g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g →
      ReflTiny.Nice (orderOf (b * c) / Nat.card K₀) (2 ^ kinds g * (orderOf (b * c) / Nat.card K₀ / g)) ∧
      (3 ∣ Nat.card K₀ → 28 * (2 ^ kinds g * (orderOf (b * c) / Nat.card K₀ / g)) + 4 ≤ orderOf (b * c) / Nat.card K₀)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases structure_or ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h | ⟨g, g0, gm, h4, hL, -⟩
  · exact h
  obtain ⟨k1, k2⟩ := hg g g0 gm ((h4 g).2 dvd_rfl)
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
  obtain ⟨hn, χ₀, n, hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  refine ReflTiny.hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL k1 fun h h6 => ?_
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h7 := ReflLift.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL) (by rw [hord]; exact k2 h)
  rw [hord, ← Nat.card_congr φ] at h7
  omega

/-- **No progression.** As `ReflTiny.hamilton_cycle_of_no_commuting`, but powers `x ∉ K₀` of `bc` that commute with `axa`
modulo `K₀` are allowed if `(xba)³ ∉ K₀`. So: if `m' ≥ 51` and `m' ≠ 60, 84` (and `28·2^q + 4 ≤ m'` in case `3 ∣ |K₀|`), and there is no
Hamilton cycle, then there is a power `x ∉ K₀` of `bc` with `[x, axa] ∈ K₀` and `(xba)³ ∈ K₀`. -/
theorem hamilton_cycle_of_no_progression
    (hno : ∀ g, g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g → (c * b) ^ g ∈ K₀)
    (hm : 41 ≤ orderOf (b * c) / Nat.card K₀)
    (h51 : kinds (orderOf (b * c) / Nat.card K₀) ≤ 1 ∨ 51 ≤ orderOf (b * c) / Nat.card K₀)
    (h60 : orderOf (b * c) / Nat.card K₀ ≠ 60) (h84 : orderOf (b * c) / Nat.card K₀ ≠ 84)
    (h28 : 3 ∣ Nat.card K₀ → 28 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 4 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_progressions ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 fun g g0 gm hg => ?_
  have hx := hno g gm hg
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have hcb : orderOf (c * b) = orderOf (b * c) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  have h4 : (c * b) ^ (g * Nat.card K₀) = 1 := by
    rw [pow_mul]; exact orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard K₀ hx)
  have h5 := Nat.le_of_dvd (Nat.mul_pos g0 Nat.card_pos) (orderOf_dvd_of_pow_eq_one h4)
  have h6 := Nat.div_le_div_right (c := Nat.card K₀) h5
  rw [Nat.mul_div_cancel _ Nat.card_pos, hcb] at h6
  have e : g = orderOf (b * c) / Nat.card K₀ := le_antisymm (Nat.le_of_dvd (by omega) gm) h6
  subst e
  rw [Nat.div_self (by omega), mul_one]
  exact ⟨ReflTiny.nice_kinds hm h51 h60 h84, h28⟩

end

end ReflShift
