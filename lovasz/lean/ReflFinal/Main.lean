import ReflChain.Main
import ReflFinal.Trees
import ReflFinal.Bound
import ReflFinal.CChain
import ReflFinal.OChain
import ReflCore.Progress
import ReflLift.Final

/-! Hamilton cycles, if `D ∩ aDa` contains a reflection `r` with `(rb)² ∉ K₀`, for `|bc|/|K₀| ≥ 19708`. The bound does
not depend on the number of primes of `|bc|/|K₀|`, and `K₀` is any group. -/

namespace ReflFinal

set_option linter.unusedSectionVars false

open ReflChain hiding hamilton_cycle_of_common hamilton_cycle_of_reflection hamilton_cycle_of_one_reflection tree_common
open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open ReflTop (exists_pure lift_exp)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- A solution gives a pure number. -/
lemma pure_sol {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {n : ℕ}
    (H : Pts a b c D) (E : EvenRefl.Fl a b c D χ r n) (e : ℤ) (h : Sol (c * b) (a * r) e) : Pure a b c (e + n) := by
  have h5 := h.cube (E.xx H)
  unfold Dense.Pure
  rw [show (c * b) ^ (e + n) * (b * a) = (c * b) ^ e * (a * r) by
    rw [E.com, E.eq, ← zpow_natCast (c * b) n]
    simp only [← mul_assoc]
    rw [← zpow_add]]
  exact h5

/-- **Two neighbours**: at least `2m - L` points. -/
lemma two_points {G : Type u} [Group G] [Finite G] {a b c : G} {D : Subgroup G}
    (H : Pts a b c D) 
    (rot : ∀ z : ℤ, a * (c * b) ^ z * a ∈ D → (c * b) ^ z = 1) {L : ℕ}
    (hL : ColCommon a D L) : 2 * orderOf (c * b) ≤ Nat.card (G ⧸ D) + L := by
  classical
  have : Fintype G := Fintype.ofFinite _
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  let N : G ⧸ D → Finset (G ⧸ D) := fun p => Finset.univ.filter fun q => ShortChains.Nb a D p q
  have hN : ∀ p q, q ∈ N p ↔ ShortChains.Nb a D p q := fun p q => by simp [N]
  have hc : ∀ p, orderOf (c * b) ≤ (N p).card := by
    intro p
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
    rw [← Finset.card_range (orderOf (c * b)), ← Finset.card_image_of_injOn (s := Finset.range (orderOf (c * b)))
      (f := fun j => ((u * (c * b) ^ j * a : G) : G ⧸ D))]
    · refine Finset.card_le_card fun q hq => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact (hN _ _).2 ⟨u * (c * b) ^ j, p_pow H _ _, rfl⟩
    · intro j hj l hl h
      have h1 := QuotientGroup.eq.1 h
      have h2 : a * (c * b) ^ (-(j : ℤ) + l) * a ∈ D := by
        convert h1 using 1
        rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
        simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, mul_assoc, inv_mul_cancel_left]
      have h3 := rot _ h2
      rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one] at h3
      exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hl) h3
  have h1 := Finset.card_union_add_card_inter (N ((1 : G) : G ⧸ D)) (N ((a : G) : G ⧸ D))
  have h2 := hL ((1 : G) : G ⧸ D) ((a : G) : G ⧸ D) ⟨1, rfl, by rw [one_mul]⟩
  rw [Set.ncard_eq_toFinset_card'] at h2
  have h3 : (N ((1 : G) : G ⧸ D) ∩ N ((a : G) : G ⧸ D)).card ≤ L := by
    refine le_trans (Finset.card_le_card fun s hs => ?_) h2
    obtain ⟨h2, h3⟩ := Finset.mem_inter.1 hs
    rw [Set.mem_toFinset]; exact ⟨(hN _ _).1 h2, (hN _ _).1 h3⟩
  have h4 := Finset.card_le_univ (N ((1 : G) : G ⧸ D) ∪ N ((a : G) : G ⧸ D))
  have h5 := hc ((1 : G) : G ⧸ D)
  have h6 := hc ((a : G) : G ⧸ D)
  rw [Nat.card_eq_fintype_card]
  omega

/-- **Few common neighbours**, every `K₀`, `m' = |bc|/|K₀|` even or odd: `m' ≥ 15000` and `Trade L 124 m'` are
enough, that is `48 L ≤ m'`, or `46 L ≤ m'` for `m' ≥ 16120`, or `44 L ≤ m'` for `m' ≥ 18600`, or `40 L ≤ m'` for `m' ≥ 25172`.
There is no condition on `r` other than `(rb)² ∉ K₀`, and none on `L²`. -/
theorem hamilton_cycle_of_common {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀) {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm : 15000 ≤ orderOf (b * c) / Nat.card K₀) (hLm : Trade L 124 (orderOf (b * c) / Nat.card K₀)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hLm' : 40 * L ≤ orderOf (b * c) / Nat.card K₀ := by
    unfold Trade at hLm; omega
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

/-- The proof, for a chain with the constants `C` and `F`. -/
theorem core {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    (hm : 15000 ≤ orderOf (b * c) / Nat.card K₀) {C F : ℕ}
    (even : ∀ {j : ℕ}, 0 < j → Even j → ((c * b) ^ j * (b * a)) ^ 3 ∈ K₀ →
      C * (j + 1) ≤ orderOf (b * c) / Nat.card K₀ →
      (∀ M : ℤ, r * ((c * b) ^ M * b) ∈ K₀ → (F : ℤ) * ((j : ℤ) + 1) ≤ |M|) →
      (∀ p : ℕ, Odd p → ((c * b) ^ p * (b * a)) ^ 3 ∉ K₀) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle)
    (hC : C * 125 ≤ orderOf (b * c) / Nat.card K₀) (C0 : 0 < C) (hFC : 10 * F ≤ 4 * C)
    (hF1 : F * 58080 ≤ 59 * (orderOf (b * c) / Nat.card K₀))
    (hF2 : F * 30720 ≤ 39 * (orderOf (b * c) / Nat.card K₀))
    (hfew : ∀ L, Cnt (orderOf (b * c) / Nat.card K₀ / C) L (orderOf (b * c) / Nat.card K₀) →
      Trade L 124 (orderOf (b * c) / Nat.card K₀)) :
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
  have hP : ∀ p : ℕ, ((c * b) ^ p * (b * a)) ^ 3 ∈ K₀ ↔
      Pure (QuotientGroup.mk' K₀ a) (QuotientGroup.mk' K₀ b) (QuotientGroup.mk' K₀ c) (p : ℤ) := fun p => by
    unfold Dense.Pure
    rw [← hK1, map_pow, map_mul, map_pow, map_mul, map_mul, zpow_natCast]
  rw [← hord] at hm hodd even hC hF1 hF2 hfew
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
  have x1 : a₀ * r₀ ≠ 1 := fun h => H₀.a_notMem (by
    rw [mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_left E'.sq] at h; rw [h]; exact E'.mem)
  have pur : ∀ e : ℤ, Sol (c₀ * b₀) (a₀ * r₀) e → Pure a₀ b₀ c₀ (e + n) := pure_sol H₀ E'
  -- the count, if the positive pure numbers are at least `T`
  have count' : ∀ T : ℕ, 0 < T → (∀ j : ℕ, 0 < j → Pure a₀ b₀ c₀ j → T ≤ j) → Cnt T S.card (orderOf (c₀ * b₀)) := by
    intro T T0 hT
    have h1 := count xx (orderOf_pos _) (Nat.not_odd_iff_even.1 hodd).two_dvd (pow_orderOf_eq_one (c₀ * b₀)) hsn T0
      (fun e he h0 => by
        have h1 := pur e he
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0.le
        rw [hj] at h1 h0 ⊢
        exact_mod_cast hT j (by exact_mod_cast h0) h1) (fun e he => hev _ (pur e he)) (S.image ZMod.val) fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
    rwa [cF] at h1
  by_cases hex : ∃ j : ℕ, 0 < j ∧ Pure a₀ b₀ c₀ j ∧ C * (j + 1) ≤ orderOf (c₀ * b₀)
  swap
  · -- few common neighbours
    push Not at hex
    refine comm (lcol _ hL) hm (hfew _ (count' _ (Nat.div_pos (by omega) C0) fun j j0 hj => ?_))
    have h1 := hex j j0 hj
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul C0).2 (by rw [mul_comm]; exact h1))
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
  have hj121 : 121 ≤ j := by
    by_contra h
    have := hF3 121 (by omega); omega
  have cj := count' j j0 jmin
  have l1 := bound_21 cj hj121
  have hL' := ReflLift.col_mono hL (le_max_left S.card 28)
  have h6 : S.card ≤ max S.card 28 := le_max_left _ _
  have h7 : 28 ≤ max S.card 28 := le_max_right _ _
  have h8 : max S.card 28 = S.card ∨ max S.card 28 = 28 := max_choice _ _
  refine tre (lcol _ hL') k1 k2 (by have := min_le_left (max S.card 28) κ; omega) (fun _ => ?_) ?_
  · by_cases h9 : 256 ≤ j
    · have l2 := bound_32 cj h9
      have := many _ hL (by omega)
      omega
    · have := many2 _ hL
      have := hF3 256 (by omega)
      omega
  intro Q _ _ a' b' c' D' χ' r' n' g i neg H' I' ya yb yc E' R' hL' hD' ho' hi hv'
  exact tree_wide H' I' ya yb yc E' R' hL' hD' (by omega) h7 (by omega) (by omega) hv'

/-- **One reflection in `D ∩ aDa` modulo rotations, a uniform bound.** A finite group is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩`; `D ∩ aDa` contains an element `r` that is not a power of `bc`; `K₀`
is the subgroup of the powers of `bc` in `D ∩ aDa`, of any order; `(rb)² ∉ K₀`. If `m' = |bc|/|K₀| ≥ 19708`, then the
Cayley graph has a Hamilton cycle. The order `m'` may be even or odd; the bound does not depend on its prime divisors. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    (hm : 19708 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  core ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 52) (F := 20)
    (fun j0 e h h1 h2 h3' => Ch.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h (by omega) h1
      (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
    fun L h => Or.inr (Or.inr (Or.inl ⟨bound_44 h (by omega), by omega⟩))

/-- **`K₀` of odd order**, in particular `K₀ = 1`: `m' ≥ 15238` is enough. -/
theorem hamilton_cycle_of_odd_kernel {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    (hK2 : Odd (Nat.card K₀)) (hm : 15238 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  core ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 (by omega) (C := 38) (F := 14)
    (fun j0 e h h1 h2 h3' => Od.hamilton_cycle_of_even_pure ha hb hc hab hac hbc hgen h3 hr hrot har hK j0 e h hK2 (by omega) h1
      (by exact_mod_cast h2) h3') (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
    fun L h => Or.inr (Or.inl ⟨bound_46 h (by omega), by omega⟩)

/-- **One reflection.** `D ∩ aDa = {1, r}` for a reflection `r` of `D = ⟨b, c⟩` with `(rb)² ≠ 1`. If `|bc| ≥ 15238`, then
the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_one_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) (hm : 15238 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have a2 : a * a = 1 := by rw [← sq, ← ha, pow_orderOf_eq_one]
  refine hamilton_cycle_of_odd_kernel ha hb hc hab hac hbc hgen h3 hr hrot har (K₀ := ⊥) (fun x => ?_)
    (fun h => h2 (Subgroup.mem_bot.1 h)) (by rw [Subgroup.card_bot]; exact odd_one) (by rwa [Subgroup.card_bot, Nat.div_one])
  rw [Subgroup.mem_bot]
  refine ⟨fun h => ?_, fun h => hfree x h.1 h.2⟩
  rw [h, mul_one, a2]; exact ⟨one_mem _, one_mem _⟩

end ReflFinal
