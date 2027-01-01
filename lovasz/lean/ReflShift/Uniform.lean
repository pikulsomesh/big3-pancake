import ReflShift.Core2
import ReflShift.Final

/-! The uniform bounds with the tree `ReflShift.F.tree_common`. -/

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

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
include ha hb hc hab hac hbc hgen h3 hr hrot har hK h2

/-- **`K₀` of odd order**: `m' ≥ 11532` is enough, unless `m' = 11880`. -/
theorem hamilton_cycle_of_odd_kernel' (hK2 : Odd (Nat.card K₀)) (hm : 11532 ≤ orderOf (b * c) / Nat.card K₀)
    (h0 : orderOf (b * c) / Nat.card K₀ ≠ 11880) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine core2 ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 38) (F := 14)
    (fun j0 e h h1 h2 h3' => ReflFinal.Od.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h hK2
      (by omega) h1 (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by norm_num) ?_
    (Or.inl ⟨by omega, Or.inl ⟨hm, ?_⟩⟩)
  · intro p hp _
    simp only [X21, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> omega
  · intro p hp hd
    simp only [X52, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hd ⊢ <;> omega

/-- **Any `K₀`**: `m' ≥ 14482` is enough, unless `m'` is one of 14760, 15120, 15480, 15840, 16200. -/
theorem hamilton_cycle_of_reflection' (hm : 14482 ≤ orderOf (b * c) / Nat.card K₀)
    (h4 : orderOf (b * c) / Nat.card K₀ ∉ ({14760, 15120, 15480, 15840, 16200} : Finset ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h4
  refine core2 ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 52) (F := 20)
    (fun j0 e h h1 h2 h3' => ReflFinal.Ch.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h (by omega) h1
      (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by norm_num) ?_
    (Or.inl ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩)
  · intro p hp _
    simp only [X21, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> omega
  · intro p hp hd
    simp only [X48, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only at hd ⊢ <;> omega

/-- **Any `K₀`**: `m' ≥ 11532` is enough, if `m'` is not divisible by 12. -/
theorem hamilton_cycle_of_not_twelve (hm : 11532 ≤ orderOf (b * c) / Nat.card K₀)
    (h4 : ¬ 12 ∣ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine core2 ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 52) (F := 20)
    (fun j0 e h h1 h2 h3' => ReflFinal.Ch.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h (by omega) h1
      (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by norm_num) ?_
    (Or.inl ⟨by omega, Or.inl ⟨hm, ?_⟩⟩)
  · intro p hp hd
    simp only [X21, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only at hd ⊢ <;> omega
  · intro p hp hd
    simp only [X52, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hd ⊢ <;> omega

/-- **`r` not close to the middle**, any `K₀`: `m' ≥ 10620` and `40 ∤ m'`, or `m' ≥ 14482`. -/
theorem hamilton_cycle_of_not_middle' (hm : 10620 ≤ orderOf (b * c) / Nat.card K₀)
    (h4 : 14482 ≤ orderOf (b * c) / Nat.card K₀ ∨ ¬ 40 ∣ orderOf (b * c) / Nat.card K₀)
    (h : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 5 * |k| ≤ 2 * ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine core2 ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 52) (F := 20)
    (fun j0 e h h1 h2 h3' => ReflFinal.Ch.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h (by omega) h1
      (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by norm_num) ?_ (Or.inr h)
  intro p hp hd
  simp only [X21, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only at hd ⊢ <;> omega

/-- **The half period is large.** Let `g < m'` divide `m'`, let `x = (cb)^g` commute with `axa` and `(xba)³ = 1`, modulo `K₀`, and let
none of `cb, (cb)², …, (cb)^(2q-1)` commute with `axa` modulo `K₀`. Then `2q·L ≤ m'` for the number `L` of common neighbours. -/
theorem few_common_of_half (q : ℕ) {g : ℕ} (gm : g ∣ orderOf (b * c) / Nat.card K₀) (g1 : g < orderOf (b * c) / Nat.card K₀)
    (hg : Prog a b c K₀ g) (hq : ∀ j, 0 < j → j < 2 * q →
      a * (c * b) ^ g * a * (c * b) ^ j * (a * (c * b) ^ g * a)⁻¹ * ((c * b) ^ j)⁻¹ ∉ K₀) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    ∃ h, q ≤ h ∧ 2 * h ∣ g ∧ ColCommon a (Subgroup.closure {b, c}) (orderOf (b * c) / Nat.card K₀ / (2 * h)) := by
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
  have hm0 : 0 < orderOf (b * c) / Nat.card K₀ := by omega
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos gm hm0
  obtain ⟨h, h0, h1, -, -, hc, hL⟩ := exists_half_group H₀ za zb zc E' (by rw [hord]; exact gm) ((per_iff H₀ E' _).2 ((prog_iff _).1 hg)) fun h => by
    have := Nat.le_of_dvd g0 (orderOf_dvd_of_pow_eq_one h)
    rw [hord] at this; omega
  refine Or.inr ⟨h, ?_, h1, (ReflLift.col_map hπ₀ hKD).1 (hord ▸ hL)⟩
  by_contra hlt
  refine hq (2 * h) (by omega) (by omega) ((hK1 _).1 ?_)
  have h5 := (hc (2 * h : ℕ)).2 (by push_cast; exact dvd_rfl)
  rw [zpow_natCast] at h5
  simp only [map_mul, map_pow, map_inv]
  rw [← h5.eq]; group

/-- **Large half period**: as in `few_common_of_half` with `q = 15`, `m' ≥ 1000` and `r` not close to the middle, or with a small
pure number. -/
theorem hamilton_cycle_of_large_half (hm : 1000 ≤ orderOf (b * c) / Nat.card K₀)
    {g : ℕ} (gm : g ∣ orderOf (b * c) / Nat.card K₀) (g1 : g < orderOf (b * c) / Nat.card K₀)
    (hg : Prog a b c K₀ g) (hq : ∀ j, 0 < j → j < 30 →
      a * (c * b) ^ g * a * (c * b) ^ j * (a * (c * b) ^ g * a)⁻¹ * ((c * b) ^ j)⁻¹ ∉ K₀)
    (h : ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 5 * |k| ≤ 2 * ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases few_common_of_half ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 15 gm g1 hg hq with h' | ⟨q, q1, -, hL⟩
  · exact h'
  refine hamilton_cycle_of_wide ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm ?_ h
  exact (Nat.mul_le_mul_right _ (by omega : 29 ≤ 2 * q)).trans (Nat.mul_div_le _ _)

/-- **Large half period**, `m' ≥ 11532`: with `q = 26` nothing is needed about `r`. -/
theorem hamilton_cycle_of_large_half' (hm : 11532 ≤ orderOf (b * c) / Nat.card K₀)
    {g : ℕ} (gm : g ∣ orderOf (b * c) / Nat.card K₀) (g1 : g < orderOf (b * c) / Nat.card K₀)
    (hg : Prog a b c K₀ g) (hq : ∀ j, 0 < j → j < 52 →
      a * (c * b) ^ g * a * (c * b) ^ j * (a * (c * b) ^ g * a)⁻¹ * ((c * b) ^ j)⁻¹ ∉ K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases few_common_of_half ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 26 gm g1 hg hq with h' | ⟨q, q1, -, hL⟩
  · exact h'
  refine hamilton_cycle_of_common ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL hm (Or.inl ⟨?_, by omega⟩)
  exact (Nat.mul_le_mul_right _ (by omega : 52 ≤ 2 * q)).trans (Nat.mul_div_le _ _)

/-- **A pure number that is small**, any `K₀`: `j > 0` with `((cb)ʲ ba)³ ∈ K₀` and `52(j + 1) ≤ m'`; `m' ≥ 14482`, or `m' ≥ 10620` and
`40 ∤ m'`. In particular for a power `x = (cb)^g` of order `≥ 78` modulo `K₀` with `(xba)³ ∈ K₀`. -/
theorem hamilton_cycle_of_small_pure' (hm : 10620 ≤ orderOf (b * c) / Nat.card K₀)
    (h4 : 14482 ≤ orderOf (b * c) / Nat.card K₀ ∨ ¬ 40 ∣ orderOf (b * c) / Nat.card K₀)
    {j : ℕ} (j0 : 0 < j) (hj : ((c * b) ^ j * (b * a)) ^ 3 ∈ K₀) (h52 : 52 * (j + 1) ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases exists_data ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 with h' | ⟨n, hn, d1, d2, d3, d4, d5⟩
  · exact h'
  by_cases hodd : Odd (orderOf (b * c) / Nat.card K₀)
  · exact ReflMini.hamilton_cycle_of_odd_all ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hodd (by omega)
  rw [Nat.not_odd_iff_even] at hodd
  by_cases h14 : 20 * (j + 1) ≤ min n (orderOf (b * c) / Nat.card K₀ - n)
  · refine ReflFinal.Ch.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 ?_ hj (by omega) h52
      (fun M hM => ?_) (d4 hodd)
    · by_contra h; exact d4 hodd j (Nat.not_even_iff_odd.1 h) hj
    · have := d1 M hM
      omega
  · obtain ⟨k, e1, e2⟩ := d2
    exact hamilton_cycle_of_not_middle' ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hm h4 ⟨k, e1, by omega⟩

end ReflShift
