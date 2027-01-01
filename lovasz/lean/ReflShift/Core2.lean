import ReflShift.Sharp
import ReflShift.FTrees
import ReflFinal.Main

/-! Uniform bounds: the proof of `ReflFinal.core` with the count of `ReflShift.Count`, the check `ReflShift.Sharp` and the tree `ReflShift.F.tree_common`. -/

namespace ReflShift

set_option linter.unusedSectionVars false

open ReflFinal hiding hamilton_cycle_of_reflection hamilton_cycle_of_odd_kernel hamilton_cycle_of_one_reflection hamilton_cycle_of_common core
open ReflChain (hamilton_cycle_of_tree exists_turn)
open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open ReflTop (exists_pure lift_exp)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The conditions on `m'` for the tree with few common neighbours, if the least pure number is at least `m'/C`. -/
def Enough (C m : ℕ) : Prop :=
  C * 221 ≤ m ∧ ((11532 ≤ m ∧ ∀ p ∈ X52, p.1 ∣ m → C * p.2 ≤ m) ∨ (12896 ≤ m ∧ ∀ p ∈ X48, p.1 ∣ m → C * p.2 ≤ m))

/-- **Few common neighbours**: `m' ≥ 11532`, and `52L ≤ m'`, or `48L ≤ m'` and `m' ≥ 12896`. -/
theorem hamilton_cycle_of_common {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm : 11532 ≤ orderOf (b * c) / Nat.card K₀) (hLm : F.Trade L 124 (orderOf (b * c) / Nat.card K₀)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hLm' : 40 * L ≤ orderOf (b * c) / Nat.card K₀ := by
    unfold F.Trade at hLm; omega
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
  exact F.tree_common H' I' ya yb yc E' R' hL' hD' (by rwa [ho']) (by rwa [ho']) hv'

/-- The proof, for a chain with the constants `C` and `F`. -/
theorem core2 {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    (hm : 10620 ≤ orderOf (b * c) / Nat.card K₀) {C F : ℕ}
    (even : ∀ {j : ℕ}, 0 < j → Even j → ((c * b) ^ j * (b * a)) ^ 3 ∈ K₀ →
      C * (j + 1) ≤ orderOf (b * c) / Nat.card K₀ →
      (∀ M : ℤ, r * ((c * b) ^ M * b) ∈ K₀ → (F : ℤ) * ((j : ℤ) + 1) ≤ |M|) →
      (∀ p : ℕ, Odd p → ((c * b) ^ p * (b * a)) ^ 3 ∉ K₀) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle)
    (hC : C * 141 ≤ orderOf (b * c) / Nat.card K₀) (C0 : 0 < C) (hFC : 10 * F ≤ 4 * C) (hFs : F ≤ 20)
    (hF1 : ∀ p ∈ X21, p.1 ∣ orderOf (b * c) / Nat.card K₀ → F * (480 * p.2) ≤ 59 * (orderOf (b * c) / Nat.card K₀))
    (halt : Enough C (orderOf (b * c) / Nat.card K₀) ∨
      ∃ k : ℤ, r * ((c * b) ^ k * b) ∈ K₀ ∧ 5 * |k| ≤ 2 * ((orderOf (b * c) / Nat.card K₀ : ℕ) : ℤ)) :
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
  have many2 : ∀ L, ColCommon (QuotientGroup.mk' K₀ a) ((Subgroup.closure {b, c}).map (QuotientGroup.mk' K₀)) L →
      2 * orderOf (QuotientGroup.mk' K₀ c * QuotientGroup.mk' K₀ b) ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) + L := by
    intro L hL
    obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
    rw [Nat.card_congr φ]
    exact two_points H₀ (fun z h => E.rot H₀ za zb zc z h) hL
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
  have halt' : Enough C (orderOf (b * c) / Nat.card K₀) ∨
      5 * min n (orderOf (b * c) / Nat.card K₀ - n) ≤ 2 * (orderOf (b * c) / Nat.card K₀) := by
    refine halt.imp_right fun ⟨k, h1, h2⟩ => ?_
    have h3 := (lift_exp hnm (hlift k h1)).1
    rw [hord] at h3
    omega
  clear halt
  rename' halt' => halt
  have hP : ∀ p : ℕ, ((c * b) ^ p * (b * a)) ^ 3 ∈ K₀ ↔
      Pure (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c) (p : ℤ) := fun p => by
    unfold Dense.Pure
    rw [← hK1, map_pow, map_mul, map_pow, map_mul, map_mul, zpow_natCast]
  rw [← hord] at hm hodd even hC hF1 halt
  have tre := @hamilton_cycle_of_tree G _ _ _ a b c ha hb hc hab hac hbc hgen h3 r hr hrot har K₀ hK h2
  rw [← hord] at tre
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
  set κ := min n (orderOf (c₀ * b₀) - n) with hκ
  -- `r` is close to `b`
  by_cases hs1 : 480 * κ ≤ 59 * orderOf (c₀ * b₀)
  · refine tre (lcol _ hL) k1 k2 (by have := min_le_right S.card κ; omega) (fun _ => by omega) ?_
    intro Q _ _ a' b' c' D' χ' r' n' g i neg H' I' ya yb yc E' R' hL' hD' ho' hi hv'
    exact tree_short H' I' ya yb yc E' R' hD' (by omega) (by rw [hi, ho']; exact hs1) hv'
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
  have pur : ∀ e : ℤ, Sol (c₀ * b₀) (a₀ * r₀) e → Pure a₀ b₀ c₀ (e + n) := ReflFinal.pure_sol H₀ E'
  obtain ⟨g, g0, gm, hg⟩ := exists_period xx (orderOf_pos (c₀ * b₀)).ne' (pow_orderOf_eq_one (c₀ * b₀))
  -- the count, if the positive pure numbers are at least `T`
  have count' : ∀ T : ℕ, (∀ j : ℕ, 0 < j → Pure a₀ b₀ c₀ j → T ≤ j) → ∀ C' T' X, Good4 C' T' X → T' ≤ T →
      (∀ p ∈ X, p.1 ∣ orderOf (c₀ * b₀) → p.2 ≤ T) → C' * S.card ≤ orderOf (c₀ * b₀) := by
    intro T hT C' T' X q1 q3 q6
    obtain ⟨hTg, τ, c₂, N, τ0, h2, τg, hc, hN, hN1, hN2⟩ := info xx (orderOf_pos _).ne' (pow_orderOf_eq_one (c₀ * b₀)) hsn g0 gm hg
      (fun e he h0 => by
        have h1 := pur e he
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0.le
        rw [hj] at h1 h0 ⊢
        exact_mod_cast hT j (by exact_mod_cast h0) h1) (fun e he => hev _ (pur e he)) (S.image ZMod.val) fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
    rw [cF] at hN
    have h3 := arith4 q1 q3 (fun p hp h => q6 p hp (h ▸ gm)) g0 τ0 h2 τg hc hN1 hN2 hTg
    calc C' * S.card ≤ C' * (N * (orderOf (c₀ * b₀) / g)) := Nat.mul_le_mul_left _ hN
      _ = C' * N * (orderOf (c₀ * b₀) / g) := by ring
      _ ≤ g * (orderOf (c₀ * b₀) / g) := Nat.mul_le_mul_right _ h3
      _ = _ := Nat.mul_div_cancel' gm
  -- a turn that is not close to half the order
  have wide : 21 * S.card ≤ orderOf (c₀ * b₀) → 5 * κ ≤ 2 * orderOf (c₀ * b₀) →
      (29 * S.card ≤ orderOf (c₀ * b₀) ∨ κ ≤ 3402) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    intro l1 l3 l4
    have hL' := ReflLift.col_mono hL (le_max_left S.card 28)
    have h6 : S.card ≤ max S.card 28 := le_max_left _ _
    have h7 : 28 ≤ max S.card 28 := le_max_right _ _
    have h8 : max S.card 28 = S.card ∨ max S.card 28 = 28 := max_choice _ _
    refine tre (lcol _ hL') k1 k2 (by have := min_le_left (max S.card 28) κ; omega) (fun _ => ?_) ?_
    · rcases l4 with h9 | h9
      · have := many _ hL (by omega)
        omega
      · have := many2 _ hL
        omega
    intro Q _ _ a' b' c' D' χ' r' n' g i neg H' I' ya yb yc E' R' hL' hD' ho' hi hv'
    exact ReflChain.tree_wide H' I' ya yb yc E' R' hL' hD' (by omega) h7 (by omega) (by omega) hv'
  by_cases hex : ∃ j : ℕ, 0 < j ∧ Pure a₀ b₀ c₀ j ∧ C * (j + 1) ≤ orderOf (c₀ * b₀)
  swap
  · -- few common neighbours
    push Not at hex
    have hT : ∀ j : ℕ, 0 < j → Pure a₀ b₀ c₀ j → orderOf (c₀ * b₀) / C ≤ j := fun j j0 hj => by
      have h1 := hex j j0 hj
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul C0).2 (by rw [mul_comm]; exact h1))
    have le : ∀ t, C * t ≤ orderOf (c₀ * b₀) → t ≤ orderOf (c₀ * b₀) / C := fun t h =>
      (Nat.le_div_iff_mul_le C0).2 (by rw [mul_comm]; exact h)
    have h141 := le _ hC
    rcases halt with ⟨h221, ⟨h15, h⟩ | ⟨h15, h⟩⟩ | h
    · exact comm (lcol _ hL) h15 (Or.inl ⟨count' _ hT 52 221 X52 good52 (le _ h221) fun p hp q => le _ (h p hp q), by omega⟩)
    · exact comm (lcol _ hL) (by omega) (Or.inr ⟨count' _ hT 48 221 X48 good48 (le _ h221) fun p hp q => le _ (h p hp q), by omega⟩)
    · have l1 := count' _ hT 21 65 X21 good21 (by omega) fun p hp _ => by
        simp only [X21, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> omega
      exact wide l1 h (Or.inl (count' _ hT 29 141 [] good29 h141 fun p hp => absurd hp List.not_mem_nil))
  have hex' : ∃ j : ℕ, 0 < j ∧ Pure a₀ b₀ c₀ j := by obtain ⟨j, h1, h2, -⟩ := hex; exact ⟨j, h1, h2⟩
  obtain ⟨j0, hj⟩ := Nat.find_spec hex'
  have jmin : ∀ i : ℕ, 0 < i → Pure a₀ b₀ c₀ i → Nat.find hex' ≤ i := fun i h1 h2 => Nat.find_min' hex' ⟨h1, h2⟩
  have hjm : C * (Nat.find hex' + 1) ≤ orderOf (c₀ * b₀) := by
    obtain ⟨i, h1, h2, h3⟩ := hex
    exact (Nat.mul_le_mul_left C (Nat.succ_le_succ (jmin i h1 h2))).trans h3
  generalize Nat.find hex' = j at *
  -- a small turn of the chain
  by_cases hs2 : F * (j + 1) ≤ κ
  · refine even j0 (by exact_mod_cast hev _ hj) ((hP j).2 hj) hjm (fun M hM => ?_) fun p o h => ?_
    · have h1 := (lift_exp hnm (hlift M hM)).1
      have h2 : ((F * (j + 1) : ℕ) : ℤ) ≤ κ := by exact_mod_cast hs2
      push_cast at h2
      exact h2.trans h1
    · exact Nat.not_even_iff_odd.2 o (by exact_mod_cast hev _ ((hP p).1 h))
  have hFj : 10 * (F * (j + 1)) ≤ 4 * orderOf (c₀ * b₀) := by
    have h1 := Nat.mul_le_mul_right (j + 1) hFC
    have h2 := Nat.mul_le_mul_left 4 hjm
    calc 10 * (F * (j + 1)) = 10 * F * (j + 1) := by ring
      _ ≤ 4 * C * (j + 1) := h1
      _ = 4 * (C * (j + 1)) := by ring
      _ ≤ _ := h2
  have hF3 : ∀ k : ℕ, j + 1 ≤ k → F * (j + 1) ≤ F * k := fun k h => Nat.mul_le_mul_left F h
  have hjt : ∀ t, F * (480 * t) ≤ 59 * orderOf (c₀ * b₀) → t ≤ j := fun t h => by
    by_contra h'
    have h1 := Nat.mul_le_mul_left 480 (hF3 t (by omega))
    have h2 : F * (480 * t) = 480 * (F * t) := by ring
    omega
  have l1 := count' j jmin 21 65 X21 good21 (hjt _ ((Nat.mul_le_mul_right _ hFs).trans (by omega))) fun p hp q => hjt _ (hF1 p hp q)
  refine wide l1 (by omega) ?_
  by_cases h9 : 141 ≤ j
  · exact Or.inl (count' j jmin 29 141 [] good29 h9 fun p hp => absurd hp List.not_mem_nil)
  · have := hF3 141 (by omega)
    have := Nat.mul_le_mul_right 141 hFs
    exact Or.inr (by omega)

end ReflShift
