import ReflChain.Lift
import ReflChain.Count
import ReflCore.Progress
import ReflLift.Final

/-! Hamilton cycles, if `D ∩ aDa` contains a reflection `r` with `(rb)² ∉ K₀`, for `|bc|/|K₀| ≥ 150000`. The bound does
not depend on the number of primes of `|bc|/|K₀|`, and `K₀` is any group. -/

namespace ReflChain

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open ReflTop (exists_pure lift_exp)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- `2 ^ kinds g` against `g`, in three ranges. -/
lemma kinds_ratio {g : ℕ} :
    (292 ≤ g → 26 * 2 ^ kinds g ≤ g) ∧ (780 ≤ g → 29 * 2 ^ kinds g ≤ g) ∧
      (1562 ≤ g → 1562 * 2 ^ kinds g ≤ 16 * g) := by
  rcases Nat.eq_zero_or_pos g with rfl | h0
  · exact ⟨by omega, by omega, by omega⟩
  rcases kinds_core h0 with h | ⟨h, h'⟩ | h
  · have : 2 ^ kinds g ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos h
    exact ⟨by omega, by omega, by omega⟩
  · rw [h]; exact ⟨by omega, by omega, by omega⟩
  · exact ⟨by omega, by omega, by omega⟩

/-- From the count to a bound for the number of solutions. -/
lemma sol_bound {L g W m A B : ℕ} (g0 : 0 < g) (h : L * g ≤ W * m) (h1 : A * W ≤ B * g) : A * L ≤ B * m := by
  refine Nat.le_of_mul_le_mul_right (c := g) ?_ g0
  calc A * L * g = A * (L * g) := by ring
    _ ≤ A * (W * m) := Nat.mul_le_mul_left _ h
    _ = A * W * m := by ring
    _ ≤ B * g * m := Nat.mul_le_mul_right _ h1
    _ = B * m * g := by ring

/-- The turn of `r` modulo `K₀`. -/
lemma exists_turn {G : Type u} [Group G] {a b c r : G} {K₀ : Subgroup G} [K₀.Normal] {D : Subgroup (G ⧸ K₀)}
    {χ : G ⧸ K₀ →* ℤˣ} {n : ℕ}
    (E : Reflection.Fl (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c) D χ
      (QuotientGroup.mk' K₀ r) n) :
    (∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧
      |k| = (min n (orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) - n) : ℕ)) ∧
    2 * min n (orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) - n) <
      orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) := by
  have nm := E.nm
  have n2 := E.n2
  have key : ∀ k : ℤ, (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ k =
      (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ^ n → r * ((c * b) ^ k * b) ∈ K₀ := fun k h => by
    have h1 : QuotientGroup.mk' K₀ (r * ((c * b) ^ k * b)) = 1 := by
      rw [map_mul, map_mul, map_zpow, map_mul, h, ← E.eq]; exact E.sq
    rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
  refine ⟨?_, by omega⟩
  rcases lt_or_gt_of_ne n2 with h | h
  · exact ⟨n, key _ (zpow_natCast _ _), by rw [abs_of_nonneg (by omega)]; omega⟩
  · refine ⟨n - orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b), key _ ?_, by rw [abs_of_nonpos (by omega)]; omega⟩
    rw [zpow_sub, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, inv_one, mul_one]

/-- **Few common neighbours**, every `K₀`, `m' = |bc|/|K₀|` even or odd: `88 L + 14280 ≤ m'` and `60000 ≤ m'` are enough.
There is no condition on `r` other than `(rb)² ∉ K₀`, and none on `L²`. -/
theorem hamilton_cycle_of_common {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm : 60000 ≤ orderOf (b * c) / Nat.card K₀) (hLm : 14280 + 88 * L ≤ orderOf (b * c) / Nat.card K₀) :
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
  obtain ⟨hn, χ₀, n, hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hpts := ReflLift.many_points H₀ I₀ za zb zc E ((ReflLift.col_map hπ₀ hKD).2 hL) (by rw [hord]; omega)
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  rw [← Nat.card_congr φ, hord] at hpts
  obtain ⟨k1, k2⟩ := exists_turn E
  rw [hord] at k1 k2
  refine hamilton_cycle_of_tree ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hL k1 k2 (by
    have := min_le_left L (min n (orderOf (b * c) / Nat.card K₀ - n)); omega) (fun _ => by omega) ?_
  intro Q _ _ a' b' c' D' χ' r' n' g i neg H' I' ya yb yc E' R' hL' hD' ho' hi hv'
  exact tree_common H' I' ya yb yc E' R' hL' hD' (by rwa [ho']) (by rwa [ho']) hv'

/-- **One reflection, a condition on numbers.** `D ∩ aDa` contains an element `r` that is not a power of `bc`, `K₀` is its
subgroup of powers of `bc`, `(rb)² ∉ K₀` and `m' = |bc|/|K₀| ≥ 60000`. The condition asks for each divisor `g` of `m'` that
`L ≤ 2 ^ kinds g * (m'/g)` is small, or that `g` is small, where `kinds g` is the number of odd primes dividing `g`, plus
one if `4 ∣ g`. -/
theorem hamilton_cycle_of_numbers {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) 
    (hm : 60000 ≤ orderOf (b * c) / Nat.card K₀)
    (hnum : ∀ g L : ℕ, 0 < g → g ∣ orderOf (b * c) / Nat.card K₀ → L * g ≤ 2 ^ kinds g * (orderOf (b * c) / Nat.card K₀) →
      14280 + 88 * L ≤ orderOf (b * c) / Nat.card K₀ ∨
      (96 * (g + 1) ≤ orderOf (b * c) / Nat.card K₀ ∧ (orderOf (b * c) / Nat.card K₀ ≤ 512 * (g + 1) + 32 →
        20 * L + 21 ≤ orderOf (b * c) / Nat.card K₀ ∧ 64 * (g + 1) + 3 * L + 117 ≤ orderOf (b * c) / Nat.card K₀ ∧
        (28 * L + 4 ≤ orderOf (b * c) / Nat.card K₀ ∨ 192 * (g + 1) ≤ orderOf (b * c) / Nat.card K₀)))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hodd : Odd (orderOf (b * c) / Nat.card K₀)
  · refine ReflLift.hamilton_cycle_of_odd ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hodd (by omega) (by omega) fun _ h => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n, hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  obtain ⟨k1, k2⟩ := exists_turn E
  have hD₀ : Nat.card ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) =
      2 * orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) := by
    rw [H₀.D_eq, card_dihedral I₀, ← orderOf_inv (QuotientGroup.mk' K₀ b * QuotientGroup.mk' K₀ c), mul_inv_rev,
      inv_eq_of_mul_eq_one_left H₀.b2, inv_eq_of_mul_eq_one_left H₀.c2]
  have E' : EvenRefl.Fl (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c)
      ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) χ₀ (QuotientGroup.mk' K₀ r) n :=
    ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩
  have hpt : orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) := by
    obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
    rw [Nat.card_congr φ, ← Reflection.nbrs_card2 H₀ E hD₀]
    exact Set.ncard_le_card _
  have many : ∀ L, ColCommon (QuotientGroup.mk' K₀ a) ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) L →
      28 * L + 4 ≤ orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) →
      3 * orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) + 2 ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) := by
    intro L hL h
    obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
    rw [Nat.card_congr φ]
    exact ReflLift.many_points H₀ I₀ za zb zc E hL h
  have hnm := E.nm
  have n0 := E.n0
  have hK1 : ∀ x : G, QuotientGroup.mk' K₀ x = 1 ↔ x ∈ K₀ := fun x => by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  -- the exponents of `r`
  have hlift : ∀ M : ℤ, r * ((c * b) ^ M * b) ∈ K₀ →
      (orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) : ℤ) ∣ M - n := fun M h => by
    have h4 : QuotientGroup.mk' K₀ r * QuotientGroup.mk' K₀ ((c * b) ^ M * b) = 1 := by rw [← map_mul]; exact (hK1 _).2 h
    have h5 := mul_left_cancel (h4.trans E.sq.symm)
    rw [map_mul, map_zpow, map_mul, E.eq] at h5
    have h6 := mul_right_cancel h5
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, h6, zpow_natCast, mul_inv_cancel]
  have hP : ∀ p : ℕ, ((c * b) ^ p * (b * a)) ^ 3 ∈ K₀ ↔
      Pure (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c) (p : ℤ) := fun p => by
    unfold Dense.Pure
    rw [← hK1, map_pow, map_mul, map_pow, map_mul, map_mul, zpow_natCast]
  rw [← hord] at hm hodd hnum
  have tre := @hamilton_cycle_of_tree G _ _ _ a b c ha hb hc hab hac hbc hgen h3 r hr hrot har K₀ hK h2
  rw [← hord] at tre
  have even := @ReflBlow.hamilton_cycle_of_even_pure G _ _ _ a b c ha hb hc hab hac hbc hgen h3 r hr hrot har K₀ hK
  rw [← hord] at even
  have comm := @hamilton_cycle_of_common G _ _ _ a b c ha hb hc hab hac hbc hgen h3 r hr hrot har K₀ hK h2
  rw [← hord] at comm
  have lcol := fun L => (ReflLift.col_map (a := a) (D := Subgroup.closure {b, c}) (L := L) hπ₀ hKD).1
  clear hD₀ hord
  generalize QuotientGroup.mk' K₀ a = a₀, QuotientGroup.mk' K₀ b = b₀, QuotientGroup.mk' K₀ c = c₀,
    QuotientGroup.mk' K₀ r = r₀, (Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀) = D₀ at *
  have xx := E'.xx H₀
  have hne : NeZero (orderOf (c₀ * b₀)) := ⟨by omega⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = orderOf (c₀ * b₀) := ⟨_, rfl⟩
  set S := solZ (c₀ * b₀) (a₀ * r₀) (orderOf (c₀ * b₀)) with hS
  have hL : ColCommon a₀ D₀ S.card := EvenFull.col_sol H₀ za zb zc E'
  have hsn : Sol (c₀ * b₀) (a₀ * r₀) (n : ℤ) := by
    have := (EvenFull.sol_pure H₀ E' (EvenFull.pure_zero H₀ E')).neg xx
    rwa [zero_sub, neg_neg] at this
  have cF : (S.image ZMod.val).card = S.card := Finset.card_image_of_injective _ (ZMod.val_injective _)
  obtain ⟨g, g0, gm, ⟨e, he⟩, cnt⟩ := exists_gap xx (fun h => H₀.a_notMem (by
      rw [mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_left E'.sq] at h; rw [h]; exact E'.mem))
    (orderOf_pos _) (pow_orderOf_eq_one (c₀ * b₀)) hsn (S.image ZMod.val) fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
  rw [cF] at cnt
  obtain ⟨j, j0, jg, hj⟩ := exists_pure H₀ E' g0 he
  have num := hnum g S.card g0 gm cnt
  clear hnum
  set κ := min n (orderOf (c₀ * b₀) - n) with hκ
  -- `r` is close to `b`
  by_cases hs1 : 16 * κ + 32 ≤ orderOf (c₀ * b₀)
  · refine tre (lcol _ hL) k1 k2 (by have := min_le_right S.card κ; omega) (fun _ => by omega) ?_
    intro Q _ _ a' b' c' D' χ' r' n' g i neg H' I' ya yb yc E' R' hL' hD' ho' hi hv'
    exact tree_near H' I' ya yb yc E' R' hD' (by omega) (by omega) hv'
  -- the order is even
  have hev : ∀ p : ℤ, Pure a₀ b₀ c₀ p → Even p := fun p hp => by
    by_contra hcon
    rw [Int.not_even_iff_odd] at hcon
    refine hodd ?_
    have h1 := ReflLow.one_of_odd xx (EvenFull.free_rel H₀ za zb zc E') (EvenFull.sol_pure H₀ E' hp) hsn
      (by rwa [sub_add_cancel])
    have h4 := orderOf_dvd_iff_zpow_eq_one.2 h1
    have h5 : Odd ((p - n - n) * (p - n + n)) := by
      rw [sub_add_cancel]
      refine Odd.mul ?_ hcon
      obtain ⟨u, hu⟩ := hcon; exact ⟨u - n, by linarith⟩
    obtain ⟨u, hu⟩ := h4
    rw [hu] at h5
    exact_mod_cast (Int.odd_mul.1 h5).1
  -- a small turn of the chain
  by_cases hs2 : 96 * (j + 1) ≤ orderOf (c₀ * b₀) ∧ 32 * (j + 1) ≤ κ
  · refine even j0 (by exact_mod_cast hev _ hj) ((hP j).2 hj) hs2.1 (fun M hM => ?_) fun p o h => ?_
    · have := (lift_exp hnm (hlift M hM)).1
      omega
    · exact Nat.not_even_iff_odd.2 o (by exact_mod_cast hev _ ((hP p).1 h))
  by_cases hg : 14280 + 88 * S.card ≤ orderOf (c₀ * b₀)
  · exact comm (lcol _ hL) hm hg
  obtain ⟨p1, p2⟩ := num.resolve_left hg
  obtain ⟨p2, p3, p4⟩ := p2 (by omega)
  have hL' := ReflLift.col_mono hL (le_max_left S.card 28)
  have h6 : S.card ≤ max S.card 28 := le_max_left _ _
  have h7 : 28 ≤ max S.card 28 := le_max_right _ _
  have h8 : max S.card 28 = S.card ∨ max S.card 28 = 28 := max_choice _ _
  refine tre (lcol _ hL') k1 k2 (by have := min_le_left (max S.card 28) κ; omega) (fun _ => ?_) ?_
  · rcases p4 with p4 | p4
    · have := many _ hL p4
      omega
    · omega
  intro Q _ _ a' b' c' D' χ' r' n' g i neg H' I' ya yb yc E' R' hL' hD' ho' hi hv'
  exact tree_wide H' I' ya yb yc E' R' hL' hD' (by omega) h7 (by omega) (by omega) hv'

/-- **One reflection in `D ∩ aDa` modulo rotations, a uniform bound.** A finite group is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩`; `D ∩ aDa` contains an element `r` that is not a power of `bc`; `K₀`
is the subgroup of the powers of `bc` in `D ∩ aDa`, of any order; `(rb)² ∉ K₀`. If `m' = |bc|/|K₀| ≥ 150000`, then the
Cayley graph has a Hamilton cycle. The order `m'` may be even or odd; the bound does not depend on its prime divisors. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) 
    (hm : 150000 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_numbers ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) fun g L g0 gm cnt => ?_
  generalize orderOf (b * c) / Nat.card K₀ = m at *
  obtain ⟨q1, q2, q3⟩ := @kinds_ratio g
  by_cases hg : 1562 ≤ g
  · have h4 := sol_bound g0 cnt (q3 hg)
    left; omega
  refine Or.inr ⟨by omega, fun h => ?_⟩
  have h4 := sol_bound g0 cnt ((q1 (by omega)).trans (one_mul g).symm.le)
  refine ⟨by omega, by omega, ?_⟩
  by_cases h9 : 780 ≤ g
  · have h10 := sol_bound g0 cnt ((q2 h9).trans (one_mul g).symm.le)
    left; omega
  · right; omega

/-- **At most three kinds of primes.** As before, for `m' ≥ 83000` if `m'` has at most three odd prime divisors, or two
and `4 ∣ m'`. -/
theorem hamilton_cycle_of_three_kinds {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) 
    (hq : kinds (orderOf (b * c) / Nat.card K₀) ≤ 3) (hm : 83000 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_numbers ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) fun g L g0 gm cnt => ?_
  generalize orderOf (b * c) / Nat.card K₀ = m at *
  have hW : 2 ^ kinds g ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos ((kinds_mono gm (by omega)).trans hq)
  by_cases hg : 860 ≤ g
  · have h4 := sol_bound (A := 860) (B := 8) g0 cnt (by omega)
    left; omega
  refine Or.inr ⟨by omega, fun h => ?_⟩
  have h4 := sol_bound (A := 161) (B := 8) g0 cnt (by omega)
  refine ⟨by omega, by omega, ?_⟩
  by_cases h9 : 430 ≤ g
  · have h10 := sol_bound (A := 430) (B := 8) g0 cnt (by omega)
    left; omega
  · right; omega

/-- **At most two kinds of primes.** As before, for `m' ≥ 60000` if `m'` has at most two odd prime divisors, or one and
`4 ∣ m'`. -/
theorem hamilton_cycle_of_two_kinds {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) 
    (hq : kinds (orderOf (b * c) / Nat.card K₀) ≤ 2) (hm : 60000 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_numbers ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) fun g L g0 gm cnt => ?_
  generalize orderOf (b * c) / Nat.card K₀ = m at *
  have hW : 2 ^ kinds g ≤ 2 ^ 2 := Nat.pow_le_pow_right two_pos ((kinds_mono gm (by omega)).trans hq)
  by_cases hg : 465 ≤ g
  · have h4 := sol_bound (A := 465) (B := 4) g0 cnt (by omega)
    left; omega
  refine Or.inr ⟨by omega, fun h => ?_⟩
  have h4 := sol_bound (A := 116) (B := 4) g0 cnt (by omega)
  refine ⟨by omega, by omega, ?_⟩
  by_cases h9 : 311 ≤ g
  · have h10 := sol_bound (A := 311) (B := 4) g0 cnt (by omega)
    left; omega
  · right; omega

/-- **One reflection.** `D ∩ aDa = {1, r}` for a reflection `r` of `D = ⟨b, c⟩` with `(rb)² ≠ 1`. If `|bc| ≥ 150000`, then
the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_one_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) (hm : 150000 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have a2 : a * a = 1 := by rw [← sq, ← ha, pow_orderOf_eq_one]
  refine hamilton_cycle_of_reflection ha hb hc hab hac hbc hgen h3 hr hrot har (K₀ := ⊥) (fun x => ?_)
    (fun h => h2 (Subgroup.mem_bot.1 h)) (by rwa [Subgroup.card_bot, Nat.div_one])
  rw [Subgroup.mem_bot]
  refine ⟨fun h => ?_, fun h => hfree x h.1 h.2⟩
  rw [h, mul_one, a2]; exact ⟨one_mem _, one_mem _⟩

end ReflChain
