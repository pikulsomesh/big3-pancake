import ReflShift.Core
import ReflShift.Main
import ReflMini.All

/-! The theorems on Hamilton cycles that follow from the structure of the common neighbours. -/

namespace ReflShift

set_option linter.unusedSectionVars false

open ReflChain (hamilton_cycle_of_tree exists_turn)
open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open ReflTop (lift_exp)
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

/-- **`K₀` of odd order**: `m' ≥ 15000` is enough. -/
theorem hamilton_cycle_of_odd_kernel (hK2 : Odd (Nat.card K₀)) (hm : 15000 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  core' ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 38) (F := 14)
    (fun j0 e h h1 h2 h3' => ReflFinal.Od.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h hK2
      (by omega) h1 (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
    (Or.inl ⟨hm, by omega, by omega⟩)

/-- **Any `K₀`**: `m' ≥ 15000` is enough, unless `m'` is one of 15120, 15480, 15840, 16200. -/
theorem hamilton_cycle_of_reflection (hm : 15000 ≤ orderOf (b * c) / Nat.card K₀)
    (h4 : orderOf (b * c) / Nat.card K₀ ∉ ({15120, 15480, 15840, 16200} : Finset ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h4
  exact core' ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 52) (F := 20)
    (fun j0 e h h1 h2 h3' => ReflFinal.Ch.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h (by omega) h1
      (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
    (Or.inl ⟨hm, by omega, by omega⟩)

/-- **`r` not close to the middle**, `K₀` of odd order: `m' ≥ 10620` is enough if `r = (cb)ᵏ b` modulo `K₀` with `5|k| ≤ 2m'`. -/
theorem hamilton_cycle_of_not_middle (hK2 : Odd (Nat.card K₀)) (hm : 10620 ≤ orderOf (b * c) / Nat.card K₀)
    (h : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 5 * |k| ≤ 2 * ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  core' ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hm (C := 38) (F := 14)
    (fun j0 e h h1 h2 h3' => ReflFinal.Od.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h hK2
      (by omega) h1 (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (Or.inr h)

omit ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 in
lemma exists_data (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    ∃ n : ℕ, n < orderOf (b * c) / Nat.card K₀ ∧
      (∀ M : ℤ, r * ((c * b) ^ M * b) ∈ K₀ → ((min n (orderOf (b * c) / Nat.card K₀ - n) : ℕ) : ℤ) ≤ |M|) ∧
      (∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = (min n (orderOf (b * c) / Nat.card K₀ - n) : ℕ)) ∧
      2 * min n (orderOf (b * c) / Nat.card K₀ - n) < orderOf (b * c) / Nat.card K₀ ∧
      (Even (orderOf (b * c) / Nat.card K₀) → ∀ p : ℕ, Odd p → ((c * b) ^ p * (b * a)) ^ 3 ∉ K₀) ∧
      (∀ L, ColCommon a (Subgroup.closure {b, c}) L → 28 * L + 4 ≤ orderOf (b * c) / Nat.card K₀ →
        3 * (orderOf (b * c) / Nat.card K₀) + 2 ≤ Nat.card (G ⧸ Subgroup.closure {b, c})) := by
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
  obtain ⟨k1, k2⟩ := exists_turn E
  have hlift : ∀ M : ℤ, r * ((c * b) ^ M * b) ∈ K₀ →
      (orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) : ℤ) ∣ M - n := fun M h => by
    have h4 : QuotientGroup.mk' K₀ r * QuotientGroup.mk' K₀ ((c * b) ^ M * b) = 1 := by rw [← map_mul]; exact (hK1 _).2 h
    have h5 := mul_left_cancel (h4.trans E.sq.symm)
    rw [map_mul, map_zpow, map_mul, E.eq] at h5
    have h6 := mul_right_cancel h5
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, h6, zpow_natCast, mul_inv_cancel]
  rw [hord] at k1 k2
  refine Or.inr ⟨n, hord ▸ E.nm, fun M hM => ?_, k1, k2, fun hodd p hp hP => ?_, fun L hL h => ?_⟩
  · have := (lift_exp E.nm (hlift M hM)).1
    rwa [hord] at this
  · have hP : Pure (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c) (p : ℤ) := by
      unfold Dense.Pure
      rw [← hK1, map_pow, map_mul, map_pow, map_mul, map_mul] at hP
      rwa [zpow_natCast]
    have hp' : Odd (p : ℤ) := by exact_mod_cast hp
    have h1 := ReflLow.one_of_odd (E'.xx H₀) (EvenFull.free_rel H₀ za zb zc E') (EvenFull.sol_pure H₀ E' hP) (sol_n H₀ E').2
      (by rwa [sub_add_cancel])
    have h4 := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h5 : Odd (((p : ℤ) - n - n) * (p - n + n)) := by
      rw [sub_add_cancel]
      refine Odd.mul ?_ hp'
      obtain ⟨u, hu⟩ := hp'; exact ⟨u - n, by linarith⟩
    obtain ⟨u, hu⟩ := h4
    rw [hu, hord] at h5
    exact Nat.not_even_iff_odd.2 (by exact_mod_cast (Int.odd_mul.1 h5).1) hodd
  · obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
    have h7 := ReflLift.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL) (by rw [hord]; exact h)
    rwa [hord, ← Nat.card_congr φ] at h7

/-- **Few common neighbours and `r` not close to the middle**, every `K₀`: `m' ≥ 1000`, `29L ≤ m'`, and `5|k| ≤ 2m'` for some `k` with
`r = (cb)ᵏ b` modulo `K₀`. -/
theorem hamilton_cycle_of_wide {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm : 1000 ≤ orderOf (b * c) / Nat.card K₀) (hLm : 29 * L ≤ orderOf (b * c) / Nat.card K₀)
    (h : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 5 * |k| ≤ 2 * ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases exists_data ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h | ⟨n, hn, d1, d2, d3, -, d5⟩
  · exact h
  obtain ⟨k, e1, e2⟩ := h
  have e3 := d1 k e1
  have hL' := ReflLift.col_mono hL (le_max_left L 28)
  have h6 : L ≤ max L 28 := le_max_left _ _
  have h7 : 28 ≤ max L 28 := le_max_right _ _
  have h8 : max L 28 = L ∨ max L 28 = 28 := max_choice _ _
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL' d2 d3
    (by have := min_le_left (max L 28) (min n (orderOf (b * c) / Nat.card K₀ - n)); omega)
    (fun _ => by have := d5 _ hL' (by omega); omega) ?_
  intro Q _ _ a' b' c' D' χ' r' n' g i neg H' I' ya yb yc E' R' hL' hD' ho' hi hv'
  exact ReflChain.tree_wide H' I' ya yb yc E' R' hL' hD' (by omega) h7 (by omega) (by omega) hv'

/-- **Differences that are large against their number of primes.** Let `m' ≥ 1000`. Let every proper divisor `g` of `m'` for which
`x = (cb)^g` commutes with `axa` and `(xba)³ = 1`, modulo `K₀`, satisfy `29·2^(kinds g) ≤ g`. Let `5|k| ≤ 2m'` for some `k` with
`r = (cb)ᵏ b` modulo `K₀`, or let there be a `j > 0` with `((cb)ʲ ba)³ ∈ K₀` and `96(j + 1) ≤ m'`. Then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_large_difference (hm : 1000 ≤ orderOf (b * c) / Nat.card K₀)
    (hg : ∀ g, 0 < g → g < orderOf (b * c) / Nat.card K₀ → g ∣ orderOf (b * c) / Nat.card K₀ → Prog a b c K₀ g →
      29 * 2 ^ kinds g ≤ g)
    (h : (∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 5 * |k| ≤ 2 * ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ)) ∨
      ∃ j : ℕ, 0 < j ∧ ((c * b) ^ j * (b * a)) ^ 3 ∈ K₀ ∧ 96 * (j + 1) ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases structure_or ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h' | ⟨g, g0, gm, h4, hL, -⟩
  · exact h'
  rcases exists_data ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h' | ⟨n, hn, d1, d2, d3, d4, d5⟩
  · exact h'
  have h29 : 29 * 2 ^ kinds g ≤ g := by
    rcases Nat.lt_or_ge g (orderOf (b * c) / Nat.card K₀) with h5 | h5
    · exact hg g g0 h5 gm ((h4 g).2 dvd_rfl)
    rcases ReflChain.kinds_core g0 with h6 | ⟨h6, h7⟩ | h6
    · have := Nat.pow_le_pow_right two_pos h6
      omega
    · rw [h6]; omega
    · omega
  have hL2 : 29 * (2 ^ kinds g * (orderOf (b * c) / Nat.card K₀ / g)) ≤ orderOf (b * c) / Nat.card K₀ := by
    calc _ = 29 * 2 ^ kinds g * (orderOf (b * c) / Nat.card K₀ / g) := by ring
      _ ≤ g * (orderOf (b * c) / Nat.card K₀ / g) := Nat.mul_le_mul_right _ h29
      _ = _ := Nat.mul_div_cancel' gm
  have wd := hamilton_cycle_of_wide ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm hL2
  rcases h with h | h
  · exact wd h
  by_cases hodd : Odd (orderOf (b * c) / Nat.card K₀)
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hodd (by omega)
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨j, j0, hj, hj96⟩ := h
  by_cases h32 : 32 * (j + 1) ≤ min n (orderOf (b * c) / Nat.card K₀ - n)
  · refine ReflBlow.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 ?_ hj hj96 (fun M hM => ?_)
      (d4 hodd)
    · by_contra h; exact d4 hodd j (Nat.not_even_iff_odd.1 h) hj
    · have := d1 M hM
      omega
  · obtain ⟨k, e1, e2⟩ := d2
    exact wd ⟨k, e1, by omega⟩

/-- **A pure number that is small**, `K₀` of odd order, `m' ≥ 10620`: `j > 0` with `((cb)ʲ ba)³ ∈ K₀` and `38(j + 1) ≤ m'`. In particular
for a power `x = (cb)^g` of order `≥ 57` modulo `K₀` with `(xba)³ ∈ K₀`. -/
theorem hamilton_cycle_of_small_pure (hK2 : Odd (Nat.card K₀)) (hm : 10620 ≤ orderOf (b * c) / Nat.card K₀)
    {j : ℕ} (j0 : 0 < j) (hj : ((c * b) ^ j * (b * a)) ^ 3 ∈ K₀) (h38 : 38 * (j + 1) ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases exists_data ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h' | ⟨n, hn, d1, d2, d3, d4, d5⟩
  · exact h'
  by_cases hodd : Odd (orderOf (b * c) / Nat.card K₀)
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hodd (by omega)
  rw [Nat.not_odd_iff_even] at hodd
  by_cases h14 : 14 * (j + 1) ≤ min n (orderOf (b * c) / Nat.card K₀ - n)
  · refine ReflFinal.Od.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 ?_ hj hK2 (by omega) h38
      (fun M hM => ?_) (d4 hodd)
    · by_contra h; exact d4 hodd j (Nat.not_even_iff_odd.1 h) hj
    · have := d1 M hM
      omega
  · obtain ⟨k, e1, e2⟩ := d2
    exact hamilton_cycle_of_not_middle ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hK2 hm ⟨k, e1, by omega⟩

end

/-- **A small pure number**, `K₀ = 1`, no lower bound on `|bc|` other than `512(j + 1) + 32 ≤ |bc|`. In particular for a power
`x = (cb)^g` of order `≥ 784` with `(xba)³ = 1`; nothing is assumed about `gcd(k, g)`. -/
theorem hamilton_cycle_of_small_pure_one {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) {j : ℕ} (j0 : 0 < j) (hj : ((c * b) ^ j * (b * a)) ^ 3 = 1)
    (h512 : 512 * (j + 1) + 32 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have a2 : a * a = 1 := by rw [← sq, ← ha, pow_orderOf_eq_one]
  have b2 : b * b = 1 := by rw [← sq, ← hb, pow_orderOf_eq_one]
  have e : orderOf (b * c) / Nat.card (⊥ : Subgroup G) = orderOf (b * c) := by rw [Subgroup.card_bot, Nat.div_one]
  have hK : ∀ x, x ∈ (⊥ : Subgroup G) ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c} := fun x => by
    rw [Subgroup.mem_bot]
    refine ⟨fun h => ?_, fun h => hfree x h.1 h.2⟩
    rw [h, mul_one, a2]; exact ⟨one_mem _, one_mem _⟩
  have h2' : (r * b) ^ 2 ∉ (⊥ : Subgroup G) := fun h => h2 (Subgroup.mem_bot.1 h)
  have hj' : ((c * b) ^ j * (b * a)) ^ 3 ∈ (⊥ : Subgroup G) := Subgroup.mem_bot.2 hj
  rcases exists_data ha hb hc hab hac hbc hgen h3 hr hrot har hK h2' with h' | ⟨n, hn, d1, d2, d3, d4, d5⟩
  · exact h'
  by_cases hodd : Odd (orderOf (b * c))
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2' (by rwa [e]) (by rw [e]; omega)
  rw [Nat.not_odd_iff_even] at hodd
  rw [e] at hn d1 d2 d3 d4
  by_cases h32 : 32 * (j + 1) ≤ min n (orderOf (b * c) - n)
  · refine ReflBlow.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 ?_ hj' (by rw [e]; omega)
      (fun M hM => ?_) (d4 hodd)
    · by_contra h; exact d4 hodd j (Nat.not_even_iff_odd.1 h) hj'
    · have := d1 M hM
      omega
  · obtain ⟨k, e1, e2⟩ := d2
    refine ReflBlow.hamilton_cycle_of_close_reflection ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 (by omega) ⟨k, ?_, by omega⟩
    have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
    have h5 := eq_inv_of_mul_eq_one_left (Subgroup.mem_bot.1 e1)
    rw [h5]
    have h6 : b * (c * b) ^ k * b = (c * b) ^ (-k) := by
      have := conj_zpow (i := k) (a := b) (b := c * b)
      rw [inv_eq_of_mul_eq_one_left b2, show b * (c * b) * b = (c * b)⁻¹ by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left b2, inv_eq_of_mul_eq_one_left I.c2, mul_assoc, mul_assoc, b2, mul_one]] at this
      rw [← this, inv_zpow, zpow_neg]
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left b2, ← zpow_neg, ← h6]
    simp only [← mul_assoc]; rw [b2, one_mul]

end ReflShift
