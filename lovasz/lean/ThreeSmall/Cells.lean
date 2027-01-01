import ThreeSmall.All
import ReflCells.Col
import ReflCells.LInst

/-! The trees for the small odd orders `9, 15, 21, 33, 35, 39, 45` and a turn that is not prime to the order, from
`ReflCells`, in the form that `ThreeRefl.cycle_up_of_tree` needs, and the theorem for every odd `|abac|/|K₀|`
(`THIRD_ODD.md`). -/

namespace ThreeSmall

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- The turns that share a factor with the order. -/
private lemma shared_turn : ∀ m ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ), ∀ n < m, ¬ Nat.Coprime n m →
    m = 9 ∧ 3 ∣ n ∨ m = 15 ∧ (5 ∣ n ∨ 3 ∣ n ∧ ¬ 5 ∣ n) ∨ m = 21 ∧ (7 ∣ n ∨ 3 ∣ n ∧ ¬ 7 ∣ n) ∨ 25 ≤ m := by
  decide +kernel

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open Reflection (Fl Cyl Ring t2)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **The tree for `|bc| = 9` and a turn divisible by 3.** -/
theorem tree_nine (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 2)
    (h9 : orderOf (c * b) = 9) (h3 : 3 ∣ n) (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E h2n
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have L := ReflCells.toLns H I xa xb xc E hL hD h9 h3
  have h0 := E.n0
  have h4 := hi 0
  obtain ⟨S, hS, hc⟩ := ReflCells.exists_forest L.card3 L.toTet
    (fun κ hκ p hp q hq r hr h1 h2 h3 => (ReflCells.mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
    (ReflCells.toBg H I xa xb xc E R hL (by omega) L) hodd
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for `|bc| = 3m`, `m = 5` or `7`, and a turn divisible by `m`.** -/
theorem tree_third (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 2)
    {m : ℕ} (hm : m = 5 ∨ m = 7) (h9 : orderOf (c * b) = 3 * m) (h3 : m ∣ n) (hv : Even (Nat.card (G ⧸ D))) :
    HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E h2n
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have L := ReflCells.toLng H I xa xb xc E hL hD (by omega) h9 h3
  have h0 := E.n0
  have h4 := hi 0
  obtain ⟨S, hS, hc⟩ := ReflCells.exists_forest_g hm L.card3 L.toTg
    (fun κ hκ p hp q hq r hr h1 h2 h3 => (ReflCells.mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
    (ReflCells.toBh H I xa xb xc E R hL (by rcases hm with rfl | rfl <;> omega) L) hodd
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for `|bc| = 3m`, `m = 5` or `7`, and a turn divisible by 3 and not by `m`.** -/
theorem tree_chains (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 2)
    {m : ℕ} (hm : m = 5 ∨ m = 7) (h9 : orderOf (c * b) = 3 * m) (h3 : 3 ∣ n) (h5 : ¬ m ∣ n)
    (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E h2n
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have h0 := E.n0
  have hκ : m = 5 ∧ (n = 3 ∨ n = 6) ∨ m = 7 ∧ (n = 3 ∨ n = 6 ∨ n = 9) := by
    rcases hm with rfl | rfl <;> omega
  have hT := ReflCells.toTl H I xa xb xc E hL hD (μ := m) hm h9 h3 h5
  obtain ⟨S, hS, hc⟩ := ReflCells.exists_forest_l (ReflDense.geoL H xb xc E).card3 hT
    (ReflCells.toBl H I xa xb xc E R hL h9 (hi 0) (Or.inl rfl) hκ) hodd
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for `|bc| = 9, 15, 21, 33, 35, 39, 45`.** For 45 the turn is prime to 45 or divisible by 5 or 9. -/
theorem tree_small (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : orderOf (c * b) ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ))
    (h45 : orderOf (c * b) = 45 → ¬ Nat.Coprime n (orderOf (c * b)) → 5 ∣ n ∨ 9 ∣ n)
    (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  have h0 := E.n0
  have num : ∀ m ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ), Odd m ∧ m.primeFactors.card ≤ 2 ∧
      (m = 9 → m.primeFactors.card ≤ 1) := by decide +kernel
  obtain ⟨ho, hw, hw9⟩ := num _ hm
  have hL := ReflLift.col_odd H xa xb xc E ho
  by_cases hn : Nat.Coprime n (orderOf (c * b))
  · refine tree_coprime H I xa xb xc E h2n hD ?_ hn hv
    by_cases h9 : orderOf (c * b) = 9
    · exact Or.inl (ReflLift.col_mono hL ((Nat.pow_le_pow_right two_pos (hw9 h9)).trans (by norm_num)))
    · refine Or.inr ⟨ReflLift.col_mono hL ((Nat.pow_le_pow_right two_pos hw).trans (by norm_num)), ho, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
  have hL2 := ReflCells.col_two H xa xb xc E hm hn fun h => h45 h hn
  rcases shared_turn _ hm n (by omega) hn with ⟨h1, h3⟩ | ⟨h1, h3 | ⟨h3, h5⟩⟩ | ⟨h1, h3 | ⟨h3, h5⟩⟩ | h1
  · exact tree_nine H I xa xb xc E h2n hD hL2 h1 h3 hv
  · exact tree_third H I xa xb xc E h2n hD hL2 (m := 5) (Or.inl rfl) h1 h3 hv
  · exact tree_chains H I xa xb xc E h2n hD hL2 (m := 5) (Or.inl rfl) h1 h3 h5 hv
  · exact tree_third H I xa xb xc E h2n hD hL2 (m := 7) (Or.inr rfl) h1 h3 hv
  · exact tree_chains H I xa xb xc E h2n hD hL2 (m := 7) (Or.inr rfl) h1 h3 h5 hv
  · by_cases h40 : orderOf (c * b) ≤ 40
    · exact tree_mini H I xa xb xc E h2n hD hL2 ⟨le_rfl, Or.inr h1, h40⟩ hv
    · exact tree_tiny H I xa xb xc E h2n hD hL2 (Or.inl ⟨le_rfl, by omega⟩) hv

end

/-- **The numbers `9, 15, 21, 33, 35, 39, 45`.** `D = ⟨aba, c⟩`, `K₀` is the group of all powers of `abac` in `D ∩ aDa`,
and `D ∩ aDa` also contains a reflection `r` of `D`, `r = (c·aba)ᵏ·aba` modulo `K₀`. If `m = |abac|/|K₀|` is one of these
numbers, then the Cayley graph has a Hamilton cycle; for `m = 45` it is assumed that 5 or 9 divides `k` or 3 does not. -/
theorem hamilton_cycle_of_third_small {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (hm : orderOf (a * b * a * c) / Nat.card K₀ ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ))
    {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀)
    (h45 : orderOf (a * b * a * c) / Nat.card K₀ = 45 → 3 ∣ k → 5 ∣ k ∨ 9 ∣ k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have num : ∀ m ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ), Odd m ∧ 2 ^ m.primeFactors.card ≤ 4 ∧
      (m = 9 → 2 ^ m.primeFactors.card ≤ 2) := by decide +kernel
  obtain ⟨ho, hw, hw9⟩ := num _ hm
  have key : ∀ (Q : Type u) [Group Q] [Fintype Q] (a' b' c' : Q) (D' : Subgroup Q) (χ' : Q →* ℤˣ) (r' : Q) (n : ℕ),
      Pts a' b' c' D' → Invs a' b' c' → χ' a' = -1 → χ' b' = -1 → χ' c' = -1 → Fl a' b' c' D' χ' r' n →
      orderOf (c' * b') = orderOf (a * b * a * c) / Nat.card K₀ → 2 * n < orderOf (c' * b') →
      Nat.card D' = 2 * orderOf (c' * b') → Even (Nat.card (Q ⧸ D')) →
      ((orderOf (c' * b') : ℤ) ∣ n - k ∨ (orderOf (c' * b') : ℤ) ∣ n + k) → HasTree a' b' c' D' χ' n := by
    intro Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hQ h2n hD hv hkn
    refine tree_small H I xa xb xc E h2n hD (by rwa [hQ]) (fun h hn => ?_) hv
    have c3 : ∀ n < 45, ¬ Nat.Coprime n 45 → 3 ∣ n ∨ 5 ∣ n := by decide +kernel
    rw [h] at hkn hn h2n
    have h5 := h45 (by rw [← hQ, h])
    have h6 := c3 n (by omega) hn
    push_cast at hkn
    omega
  by_cases h9 : orderOf (a * b * a * c) / Nat.card K₀ = 9
  · exact overlap_of_trees (L := 2) ha hb hc hab hac hbc hgen h3 hr hrot har hK ho hk (Or.inr (hw9 h9))
      (fun n _ _ => Or.inl (by omega)) fun Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hQ h2n hD _ hv hkn =>
        key Q a' b' c' D' χ' r' n H I xa xb xc E hQ h2n hD hv hkn
  · refine overlap_of_trees (L := 4) ha hb hc hab hac hbc hgen h3 hr hrot har hK ho hk (Or.inr hw)
      (fun n _ _ => Or.inl ?_) fun Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hQ h2n hD _ hv hkn =>
        key Q a' b' c' D' χ' r' n H I xa xb xc E hQ h2n hD hv hkn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

/-- **A reflection in the overlap of the third side, every odd index.** A finite group is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`. Let `D = ⟨aba, c⟩`, let `K₀` be the group of all powers of `abac` in `D ∩ aDa`, and
let `D ∩ aDa` also contain a reflection `r` of `D`, `r = (c·aba)ᵏ·aba` modulo `K₀`. If `m = |abac|/|K₀|` is odd, the Cayley
graph has a Hamilton cycle, except perhaps if `m = 45`, 3 divides `k`, neither 5 nor 9 divides `k`, and two points
(cosets of `D`) on a common hexagon have more than two common neighbours. -/
theorem hamilton_cycle_of_third_odd_all {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀)
    (h45 : orderOf (a * b * a * c) / Nat.card K₀ = 45 → 3 ∣ k → ¬ 5 ∣ k → ¬ 9 ∣ k →
      ColCommon a (Subgroup.closure {a * b * a, c}) 2) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hm : orderOf (a * b * a * c) / Nat.card K₀ ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ)
  swap
  · exact hamilton_cycle_of_third_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK ho (Or.inr (Or.inl hm))
  by_cases h : orderOf (a * b * a * c) / Nat.card K₀ = 45 → 3 ∣ k → 5 ∣ k ∨ 9 ∣ k
  · exact hamilton_cycle_of_third_small ha hb hc hab hac hbc hgen h3 hr hrot har hK hm hk h
  push Not at h
  obtain ⟨h1, h2, h5, h9⟩ := h
  exact hamilton_cycle_of_third_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK ho
    (Or.inr (Or.inr ⟨by rw [h1]; decide, h45 h1 h2 h5 h9⟩))

/-- **Every overlap of the third side, every odd index.** A finite group is generated by distinct involutions `a, b, c`
with `(ab)³ = 1`. Let `D = ⟨aba, c⟩` and let `K₀` be the group of all powers of `abac` in `D ∩ aDa`. If `m = |abac|/|K₀|`
is odd and not 45, then the Cayley graph has a Hamilton cycle. There is no other condition: `D ∩ aDa` may be any group, and
`|K₀|`, `|ac|`, `|bc|` are arbitrary. If two points (cosets of `D`) on a common hexagon have at most two common
neighbours, 45 is allowed too. -/
theorem hamilton_cycle_of_third_index_odd_all {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    (h45 : orderOf (a * b * a * c) / Nat.card K₀ = 45 → ColCommon a (Subgroup.closure {a * b * a, c}) 2) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hr : ∃ r ∈ Subgroup.closure {a * b * a, c}, r ∉ Subgroup.zpowers (a * b * a * c) ∧
      a * r * a ∈ Subgroup.closure {a * b * a, c}
  · obtain ⟨r, h1, h2, h4⟩ := hr
    have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
    obtain ⟨k, hk⟩ := exists_turn (K₀ := K₀) (aba_sq I.a2 I.b2) I.c2 h1 h2
    exact hamilton_cycle_of_third_odd_all ha hb hc hab hac hbc hgen h3 h1 h2 h4 hK ho hk fun h _ _ _ => h45 h
  · push Not at hr
    exact Straight.hamilton_cycle_of_rotations a b c ha hb hc hab hac hbc hgen h3 fun x hx hx' => by
      by_contra h1; exact hr x hx h1 hx'

end ThreeSmall
