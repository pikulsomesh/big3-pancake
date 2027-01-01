import ReflCubic.Inst
import ReflCubic.Lift
import ReflMini.All

/-! `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`, and
`r = (cb)ᵏ b` modulo `K₀` with `k` prime to `m' = |bc| / |K₀|`. Modulo `K₀` the points and hexagons are then the
vertices and faces of a regular triangulation of degree `m'`. -/

namespace ReflCubic

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The turn of the curve is `n` or `m - n`. -/
lemma turn_eq {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
    {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} [Fintype G] (H : Pts a b c D) (xb : χ b = -1)
    (xc : χ c = -1) (E : Reflection.Fl a b c D χ r n) (R : Reflection.Ring a b c D χ g i neg) :
    n = i 0 + 1 ∨ n + (i 0 + 1) = orderOf (c * b) := by
  have w := R.wide 0
  have hn := E.nm
  have h0 := E.n0
  by_cases h : neg 0
  · have h1 := (Reflection.next_n H R h).trans (Reflection.prev_n H R h).1.symm
    rcases E.flip H xb xc (j := i 0 + 1) (l := 0) (by omega) (by omega) h1 with h2 | h2 <;> omega
  · have h1 := (Reflection.prev_p H R h).trans (Reflection.next_p H R h).symm
    rcases E.flip H xb xc (j := 0) (l := i 0 + 1) (by omega) (by omega) h1 with h2 | h2 <;> omega

/-- **A triangulation of degree `m'`.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of
rotations, and `(rb)² ∉ K₀`. Modulo `K₀` let `r = (cb)ᵏ b` with `|k| < m'/2` and `k` prime to `m' = |bc|/|K₀|`, and let
two points on a common hexagon have at most two common neighbours. Then the Cayley graph has a Hamilton cycle, if there are
more than `12` points and, in case 3 divides `|K₀|`, at least `6|k|` points. `m'` and `|K₀|` may be even or odd. -/
theorem hamilton_cycle_of_points {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (hL : ColCommon a (Subgroup.closure {b, c}) 2)
    {κ : ℕ} (hκ : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ |k| = κ) (hκ2 : 2 * κ < orderOf (b * c) / Nat.card K₀)
    (hco : Nat.Coprime κ (orderOf (b * c) / Nat.card K₀))
    (hv : 12 < Nat.card (G ⧸ Subgroup.closure {b, c}))
    (hmany : 3 ∣ Nat.card K₀ → 6 ∣ Nat.card (G ⧸ Subgroup.closure {b, c}) →
      6 * κ ≤ Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hκ hκ2 (by omega) hmany ?_
  intro Q _ _ a' b' c' D' χ' r' n' g i neg H I xa xb xc E R hL hD hord hi hv
  refine tree H I xa xb xc E R hL hD ?_ hv
  rw [← hord] at hco
  rcases turn_eq H xb xc E R with h | h
  · rw [h, hi]; exact hco
  · rw [hi] at h
    rw [← h, Nat.coprime_add_self_right] at hco
    rw [← h, Nat.coprime_self_add_right]; exact hco.symm

/-- **An odd index.** The same for `m' = |bc|/|K₀| ≥ 7` odd, without a condition on the number of points. -/
theorem hamilton_cycle_of_odd_coprime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) (ho : Odd (orderOf (b * c) / Nat.card K₀))
    (hL : (orderOf (b * c) / Nat.card K₀).primeFactors.card ≤ 1 ∨ ColCommon a (Subgroup.closure {b, c}) 2)
    {k : ℤ} (hk : r * ((c * b) ^ k * b) ∈ K₀) (hco : IsCoprime k (orderOf (b * c) / Nat.card K₀ : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h7 : orderOf (b * c) / Nat.card K₀ ≤ 5
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 ho (Or.inl h7)
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hL' : ColCommon a (Subgroup.closure {b, c}) 2 := by
    rcases hL with hw | hL
    · refine (ReflLift.col_map hπ₀ hKD).1 (ReflLift.col_mono (ReflLift.col_odd H₀ za zb zc E (by rwa [hord])) ?_)
      rw [hord]
      exact (Nat.pow_le_pow_right two_pos hw).trans (by norm_num)
    · exact hL
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h8 := ReflTiny.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL') (by rwa [hord]) fun l h1 h2 _ h3 => by
    rw [hord]; exact ReflMini.num_two (by omega) h1 h2 h3
  rw [hord, ← Nat.card_congr φ] at h8
  set m := orderOf (b * c) / Nat.card K₀ with hm
  obtain ⟨o, ho⟩ := ho
  obtain ⟨o', hv⟩ := hv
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
  have hco' : ∀ j : ℤ, IsCoprime (k + m * j) (m : ℤ) := fun j => hco.add_mul_left_left j
  have fin : ∀ j : ℤ, 2 * |k + m * j| < m → ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
    intro j hj
    have h10 := hco' j
    have h11 : ((k + m * j).natAbs : ℤ) = |k + m * j| := Int.natCast_natAbs _
    refine hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL'
      (κ := (k + m * j).natAbs) ⟨k + m * j, hk' j, by simp⟩ (by omega) ?_ (by omega) fun _ h6 => by omega
    rw [Int.isCoprime_iff_gcd_eq_one] at h10
    exact h10
  have m0 : (0 : ℤ) < m := by omega
  have e1 := Int.emod_add_mul_ediv k m
  have e2 := Int.emod_nonneg k m0.ne'
  have e3 := Int.emod_lt_of_pos k m0
  by_cases h9 : 2 * (k % m) < m
  · refine fin (-(k / m)) ?_
    have : k + m * (-(k / m)) = k % m := by rw [mul_neg]; omega
    rw [this, abs_of_nonneg e2]; exact h9
  · refine fin (-(k / m) - 1) ?_
    have : k + m * (-(k / m) - 1) = k % m - m := by rw [mul_sub, mul_neg, mul_one]; omega
    rw [this, abs_of_neg (by omega)]; omega

end ReflCubic
