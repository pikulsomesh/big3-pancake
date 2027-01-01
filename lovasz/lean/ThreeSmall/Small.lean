import ThreeSmall.Every
import ReflCellsSmall.Inst
import ReflCellsSmall.TInst
import ReflCellsSmall.UInst
import ReflCellsSmall.Col

/-! The trees of `ReflCellsSmall` (`|bc| = 6, 10, 12`) in the form that `ThreeSmall.cycle_of_trees` needs. With them only
`|abac|/|K₀| = 8` is left if two points on a common hexagon have at most two common neighbours (`THIRD_EVEN.md`). -/

namespace ThreeSmall

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflShift (Per Prog)
open Reflection (Fl Cyl Ring t2)
open ThreeRefl (Room)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **The tree for `|bc| = 6, 10, 12`**, at most two common neighbours, and any turn. -/
theorem tree_low (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 2)
    (hm : orderOf (c * b) = 6 ∨ orderOf (c * b) = 10 ∨ orderOf (c * b) = 12) (hv : Even (Nat.card (G ⧸ D))) :
    HasTree a b c D χ n := by
  by_cases hco : Nat.Coprime n (orderOf (c * b))
  · exact tree_coprime H I xa xb xc E h2n hD (Or.inl hL) hco hv
  have n0 := E.n0
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E h2n
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have g1 : 1 ≤ Nat.gcd n (orderOf (c * b)) := Nat.gcd_pos_of_pos_left _ n0
  have hd1 := Nat.gcd_dvd_left n (orderOf (c * b))
  have hd2 := Nat.gcd_dvd_right n (orderOf (c * b))
  rcases hm with hm | hm | hm
  · -- `n = 2`, three classes
    have h2 : n = 2 := by
      rw [hm] at h2n hco
      have : n < 3 := by omega
      interval_cases n
      · exact absurd (by decide) hco
      · rfl
    have L := ReflCellsSmall.lng2 H I xa xb xc E hL hD (by omega) (by omega)
    have K := ReflCells.toBh H I xa xb xc E R hL (by rw [hi 0, h2]) L
    obtain ⟨S, hS, hc⟩ := ReflCellsSmall.exists_forest L.card3 (ReflCellsSmall.tet2 H I xa xb xc E hL hD (by omega) (by omega))
      (fun κ hκ p hp q hq r hr h1 h2 h3 => (ReflCells.mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
      ⟨K.surj, K.C2, K.C4, K.Cb, K.pr, K.le2, K.mt, by have := K.few; omega⟩ hodd
    exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩
  · -- `n = 2` or `n = 4`, chains of five hexagons
    have hg : Nat.gcd n (orderOf (c * b)) = 2 := by
      rw [hm] at h2n hco ⊢
      have : n < 5 := by omega
      interval_cases n <;> first | decide | exact absurd (by decide) hco
    have h9 : orderOf (c * b) = Nat.gcd n (orderOf (c * b)) * 5 := by omega
    have hT := ReflCellsSmall.U.toTe H I xa xb xc E hL hD g1 (by omega) hm h9 rfl
    obtain ⟨S, hS, hc⟩ := ReflCellsSmall.U.exists_forest_l (ReflDense.geoL H xb xc E).card3 hT
      (ReflCellsSmall.U.toBe H I xa xb xc E R hL (hi 0) g1 (by omega) hm (by rw [hm]; decide) (by omega) h2n h9) hodd
    exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩
  · by_cases h4 : n = 4
    · -- three classes again
      have L := ReflCellsSmall.lng4 H I xa xb xc E hL hD (by omega) (by omega)
      have K := ReflCells.toBh H I xa xb xc E R hL (by rw [hi 0, h4]) L
      have T := L.toTg
      obtain ⟨S, hS, hc⟩ := ReflCellsSmall.Q.exists_forest_e le_rfl L.card3
        (⟨T.c4, T.dg, T.one, T.tri, T.cut6⟩ : ReflCellsSmall.Q.Tg 4 (ReflCells.cells (ManyNeighbours.trh a b D)))
        (fun κ hκ p hp q hq r hr h1 h2 h3 => (ReflCells.mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
        ⟨K.surj, K.C2, K.C4, K.Cb, K.pr, K.le2, K.mt, K.few, K.tr3, K.adj⟩ hodd
      exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩
    · -- `n = 2` or `n = 3`
      have hg : Nat.gcd n (orderOf (c * b)) = n := by
        rw [hm] at h2n hco ⊢
        have : n < 6 := by omega
        interval_cases n <;> first | decide | exact absurd (by decide) hco
      have hn : n = 2 ∨ n = 3 := by
        rw [hm] at h2n hco
        have : n < 6 := by omega
        interval_cases n <;> first | decide | exact absurd (by decide) hco | exact absurd rfl h4
      obtain ⟨μ, hμ⟩ := hd2
      have h9 : 12 = n * μ := by rw [hg] at hμ; omega
      have hμ4 : 4 ≤ μ := by rcases hn with h | h <;> subst h <;> omega
      have hT := ReflCellsSmall.T.toTe H I xa xb xc E hL hD g1 (by omega) hm hμ rfl
      obtain ⟨S, hS, hc⟩ := ReflCellsSmall.T.exists_forest_l (ReflDense.geoL H xb xc E).card3 hT
        (ReflCellsSmall.T.toBe H I xa xb xc E R hL (hi 0) g1 hμ4 hm (by rw [hm]; decide) (by omega) h2n
          ⟨hg.ge, hd1, Nat.gcd_dvd_right _ _⟩) hodd
      exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for every `|bc| ≠ 8`**, at most two common neighbours, and any turn. -/
theorem tree_not_eight (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 2)
    (he : Even (orderOf (c * b))) (h8 : orderOf (c * b) = 8 → Nat.Coprime n 8) (hv : Even (Nat.card (G ⧸ D))) :
    HasTree a b c D χ n := by
  have he2 := Nat.even_iff.1 he
  have n0 := E.n0
  rcases Nat.lt_or_ge (orderOf (c * b)) 14 with h | h
  swap
  · exact tree_even H I xa xb xc E h2n hD hL h he hv
  rcases (by omega : orderOf (c * b) = 4 ∨ orderOf (c * b) = 8 ∨
    (orderOf (c * b) = 6 ∨ orderOf (c * b) = 10 ∨ orderOf (c * b) = 12)) with h1 | h1 | h1
  · refine tree_coprime H I xa xb xc E h2n hD (Or.inl hL) ?_ hv
    have : n = 1 := by omega
    rw [this]; exact Nat.coprime_one_left _
  · exact tree_coprime H I xa xb xc E h2n hD (Or.inl hL) (by rw [h1]; exact h8 h1) hv
  · exact tree_low H I xa xb xc E h2n hD hL h1 hv

/-- **The tree for `|bc| = 6`, for `|bc| = 10` with an even turn, and for `|bc| = 12` with a turn divisible by 4.** There is no
condition on common neighbours: there are at most two, or the turn is 1. -/
theorem tree_any (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : orderOf (c * b) = 6 ∨ orderOf (c * b) = 10 ∧ 2 ∣ n ∨ orderOf (c * b) = 12 ∧ 4 ∣ n) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ L, ColCommon a D L ∧ Room (orderOf (c * b)) n L ∧ HasTree a b c D χ n := by
  have n0 := E.n0
  by_cases h1 : n = 1
  · exact ⟨Nat.card (G ⧸ D), fun p q _ => Set.ncard_le_card _, Or.inr (Or.inl h1),
      tree_turn_one H I xa xb xc E h1 (by omega) hD hv⟩
  have hd : 2 ∣ n ∧ 2 ∣ orderOf (c * b) := by omega
  have hco : ¬ Nat.Coprime n (orderOf (c * b)) := fun h => by
    have h3 := Nat.dvd_gcd hd.1 hd.2
    rw [h] at h3
    omega
  have hL : ColCommon a D 2 := ReflCellsSmall.col_two H xa xb xc E
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hco (by omega)
  exact ⟨2, hL, room_two n0 h2n, tree_low H I xa xb xc E h2n hD hL (by omega) hv⟩

end

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (h2 : (r * (a * b * a)) ^ 2 ∉ K₀)
include ha hb hc hab hac hbc hgen h3 hr hrot har hK h2

/-- **At most two common neighbours.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`. Let
`D = ⟨aba, c⟩`, let `K₀` be the group of all powers of `abac` in `D ∩ aDa`, and let `D ∩ aDa` contain a reflection `r` of `D` with
`(r·aba)² ∉ K₀`, `r = (c·aba)ᵏ·aba` modulo `K₀`. Let `m = |abac|/|K₀|`. If two points (cosets of `D`) on a common hexagon have at
most two common neighbours, and `m ≠ 8` or `k` is odd, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_third_two_all (hL : ColCommon a (Subgroup.closure {a * b * a, c}) 2)
    {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀)
    (h8 : orderOf (a * b * a * c) / Nat.card K₀ = 8 → Odd k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases Nat.even_or_odd (orderOf (a * b * a * c) / Nat.card K₀) with he | ho
  swap
  · exact hamilton_cycle_of_third_odd_every ha hb hc hab hac hbc hgen h3 hr hrot har hK ho
  refine cycle_of_trees ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk ?_
  intro Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hm h2n hD hv hkn hcol _
  refine ⟨2, hcol 2 hL, room_two E.n0 h2n, tree_not_eight H I xa xb xc E h2n hD (hcol 2 hL) (by rwa [hm]) (fun h => ?_) hv⟩
  refine coprime_of_turn (m := 8) (k := k) (by rw [h] at hkn; exact_mod_cast hkn) ?_
  have h1 := h8 (by rw [← hm]; exact h)
  rw [show ((8 : ℕ) : ℤ) = 2 ^ 3 by norm_num]
  exact (Int.isCoprime_two_right.2 h1).pow_right

/-- **`|abac|/|K₀| = 6`, and some turns for 10 and 12, with no other condition.** As above, with `r = (c·aba)ᵏ·aba` modulo `K₀`
and `m = |abac|/|K₀|`. If `m = 6`, or `m = 10` and `k` is even, or `m = 12` and `4 ∣ k`, then the Cayley graph has a Hamilton
cycle. There is no condition on common neighbours, on periods, on `|K₀|`, `|ac|`, `|bc|` or on the other overlaps. -/
theorem hamilton_cycle_of_third_low {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀)
    (h : orderOf (a * b * a * c) / Nat.card K₀ = 6 ∨ orderOf (a * b * a * c) / Nat.card K₀ = 10 ∧ 2 ∣ k ∨
      orderOf (a * b * a * c) / Nat.card K₀ = 12 ∧ 4 ∣ k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine cycle_of_trees ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk ?_
  intro Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hm h2n hD hv hkn _ _
  refine tree_any H I xa xb xc E h2n hD ?_ hv
  rw [← hm] at h
  rcases h with h | ⟨h, hd⟩ | ⟨h, hd⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h, by rw [h] at hkn; push_cast at hkn; omega⟩)
  · exact Or.inr (Or.inr ⟨h, by rw [h] at hkn; push_cast at hkn; omega⟩)

/-- **No proper period, any turn.** As above. Suppose that no power `x ∉ K₀` of `c·aba` has both `[x, axa] ∈ K₀` and
`(x·aba·a)³ ∈ K₀`. If `m = |abac|/|K₀|` is not one of `8, 24, 30, 36, 40, 42, 48`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_third_no_period_all
    (hno : ∀ g, g ∣ orderOf (a * b * a * c) / Nat.card K₀ → Prog a (a * b * a) c K₀ g → (c * (a * b * a)) ^ g ∈ K₀)
    (h' : orderOf (a * b * a * c) / Nat.card K₀ ∉ ({8, 24, 30, 36, 40, 42, 48} : Finset ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases Nat.even_or_odd (orderOf (a * b * a * c) / Nat.card K₀) with he | ho
  swap
  · exact hamilton_cycle_of_third_odd_every ha hb hc hab hac hbc hgen h3 hr hrot har hK ho
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h'
  by_cases h13 : 13 ≤ orderOf (a * b * a * c) / Nat.card K₀
  · refine hamilton_cycle_of_third_no_period_every ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hno h13 ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact h'.2
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨k, hk⟩ := exists_turn (K₀ := K₀) (aba_sq I.a2 I.b2) I.c2 hr hrot
  refine cycle_of_trees ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hk ?_
  intro Q _ _ a' b' c' D' χ' r' n H I xa xb xc E hm h2n hD hv hkn _ hP
  -- the least period is `m`
  have E' : EvenRefl.Fl a' b' c' D' χ' r' n := ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩
  obtain ⟨g, g0, gm, hg, -⟩ := ReflShift.exists_least H xa xb xc E'
  have hx := hno g (hm ▸ gm) ((hP g).1 ((hg g).2 dvd_rfl))
  have I' := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have hcb : orderOf (c * (a * b * a)) = orderOf (a * b * a * c) := by
    rw [← orderOf_inv (a * b * a * c), mul_inv_rev, inv_eq_of_mul_eq_one_left I'.c2,
      inv_eq_of_mul_eq_one_left (aba_sq I'.a2 I'.b2)]
  have h4 : (c * (a * b * a)) ^ (g * Nat.card K₀) = 1 := by
    rw [pow_mul]; exact orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard K₀ hx)
  have h5 := Nat.le_of_dvd (Nat.mul_pos g0 Nat.card_pos) (orderOf_dvd_of_pow_eq_one h4)
  have h6 := Nat.div_le_div_right (c := Nat.card K₀) h5
  rw [Nat.mul_div_cancel _ Nat.card_pos, hcb, ← hm] at h6
  have e : g = orderOf (c' * b') := le_antisymm (Nat.le_of_dvd (by omega) gm) h6
  rw [e] at hg
  rw [← hm] at he h' h13
  have he2 := Nat.even_iff.1 he
  have n0 := E.n0
  by_cases hco : Nat.Coprime n (orderOf (c' * b'))
  · exact tree_no_period H I xa xb xc E h2n hD hv he hg (Or.inl hco)
  have h1 : n ≠ 1 := fun h => hco (by rw [h]; exact Nat.coprime_one_left _)
  have hL : ColCommon a' D' 2 := by
    by_cases h12 : orderOf (c' * b') = 12
    · have h43 : orderOf (c' * b') = 4 * 3 := h12
      have h7 := ReflEvenCubic.col_four H xa xb xc E' (by decide : Odd 3) (by norm_num : (3 : ℕ).Prime).squarefree h43
        (by rw [← h43]; exact hg)
      exact ReflLift.col_mono h7 (by decide +kernel)
    · exact ReflCellsSmall.col_two H xa xb xc E (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hco
        fun h => absurd h h12
  exact ⟨2, hL, room_two n0 h2n, tree_not_eight H I xa xb xc E h2n hD hL he (fun h => absurd h h'.1) hv⟩

end

end ThreeSmall
