import EvenSmall.Far
import EvenSmall.Tree
import EvenHalf.Main

/-! A reflection `r` in `D ∩ aDa` with `(rb)²` in `K₀`, the group of rotations in `D ∩ aDa`: a Hamilton
cycle if `|bc|/|K₀| ≥ 10`. -/

namespace EvenSmall

open Finset HardCase PathTheorem CoreLoop Explode OddOrders ShortChains EvenHalf
open ReflEvenCore (quot_facts mem_rot)
open EvenOverlap (exists_ref Ref)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- From a tree of hexagons to one cycle that leaves out the `c`-edges exactly at `D`. -/
lemma col_of_tree [Fintype G] (H : Pts a b c D) (I : Invs a b c) {S : Finset (TT a b D)}
    (hS : IsForest (tcy (c := c)) S) (hcard : 2 * S.card + 1 = Fintype.card (Cy a b c D)) :
    ∃ col, Valid a b c col ∧ (∀ x, (fac a b c col).Reachable 1 x) ∧ ∀ x, col x = c ↔ x ∈ D := by
  obtain ⟨col, h1, h2, h3⟩ := EvenHalf.one_cycle_of_tree H.toHex I (ex_valid H) (v := cy a b c D)
    (fun C => C.ind fun g => ⟨g, rfl⟩) (fun _ _ => cy_eq) (S := S.image TT.fl) (by
    -- untouched hexagons
    intro g hg y hy
    obtain ⟨e, -, rfl⟩ := mem_image.1 hg
    have h1 : ((1 : G) : G ⧸ D) ∉ tri a b D y := by rw [CoreLoop.tri_hexagon H hy]; exact e.out
    rw [ex, ite_eq_right fun h => h1 ((one_mem_tri H).2 (Or.inl h)), ite_eq_right h1]) (by
    -- the tree joins all cycles
    intro Q hQ
    have h1 : classes (joinS (tcy (a := a) (b := b) (c := c) (D := D)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (tcy (a := a) (b := b) (c := c) (D := D)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨e, he, hx, hy⟩
      obtain ⟨q1, q2⟩ := hQ e.fl (mem_image_of_mem _ he)
      have key : ∀ x ∈ tcy (c := c) e, Q (cy a b c D e.fl) x := by
        intro x hx
        simp only [tcy, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [Q.refl _, q1, q2]
      exact Q.trans (Q.symm (key x hx)) (key y hy)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))) (by
    have : (S.image TT.fl).card ≤ S.card := card_image_le
    omega)
  refine ⟨col, h1, h2, fun x => (h3 x).trans ?_⟩
  unfold ex
  split_ifs with h4 h5
  · exact ⟨fun _ => h4, fun _ => rfl⟩
  · exact ⟨fun h => absurd h I.bc, fun h => absurd h h4⟩
  · exact ⟨fun h => absurd h I.ac, fun h => absurd h h4⟩

/-- A reflection in `D ∩ aDa` that commutes with `a` and `b` modulo rotations. -/
theorem exists_col [Fintype G] {χ : G →* ℤˣ} (H : Pts a b c D) (I : Invs a b c) (xb : χ b = -1)
    (xc : χ c = -1) {n : ℤ} (R : Ref a b c D n) (hv : Even (Nat.card (G ⧸ D)))
    (hd : 10 ≤ (nbrs a D).ncard) :
    ∃ col, Valid a b c col ∧ (∀ x, (fac a b c col).Reachable 1 x) ∧ ∀ x, col x = c ↔ x ∈ D := by
  have hn := R.degree H
  have hv' := far_ge H I R hv
  obtain ⟨S, hS, hcard⟩ := exists_tree_ref H I xb xc R hn (by omega) hv (by omega)
  exact col_of_tree H I hS hcard

end

/-- `(rb)² ∈ K₀` and `|bc|/|K₀| ≥ N`, if the 2-factor with one cycle is known for a central reflection and
at least `N` neighbours. -/
theorem hamilton_of_col_sq_mem {N : ℕ} (hN : 2 ≤ N)
    (hcol : ∀ {Q : Type u} [Group Q] [Fintype Q] {a b c : Q} {D : Subgroup Q} {χ : Q →* ℤˣ},
      Pts a b c D → Invs a b c → χ a = -1 → χ b = -1 → χ c = -1 → ∀ {n : ℤ}, Ref a b c D n →
      Even (Nat.card (Q ⧸ D)) → N ≤ (nbrs a D).ncard →
      ∃ col, Valid a b c col ∧ (∀ x, (fac a b c col).Reachable 1 x) ∧ ∀ x, col x = c ↔ x ∈ D)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∈ K₀) (hm : N ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  generalize Subgroup.closure {b, c} = D at *
  have xr : χ r = -1 := (Int.units_eq_one_or (χ r)).resolve_left fun h => hrot (mem_rot H I xa xb xc hr h)
  have hKr : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (a * b)⁻¹ * r * (a * b) * r⁻¹ := ⟨_, rfl⟩
  obtain ⟨κK, κ3⟩ := commutator_mem H I xa xb xc hK hr har h2
  rw [← hκ] at κK κ3
  have hcom : a * b * κ = r * (a * b) * r⁻¹ := by rw [hκ]; group
  by_cases k1 : κ = 1
  · -- `r` commutes with `ab`
    rw [k1, mul_one, eq_mul_inv_iff_mul_eq] at hcom
    obtain ⟨n, R⟩ := exists_ref H xa xb xc hr har hrot ((hK _).1 h2).2 (Or.inl hcom.symm)
    have h4 := le_degree (π := MonoidHom.id G) (D := D) I hK (by rw [MonoidHom.ker_id]; exact bot_le)
      (n := n) (by simpa only [MonoidHom.id_apply, Subgroup.map_id] using R)
    obtain ⟨col, h5, h6, -⟩ := hcol H I xa xb xc R hv (by rw [R.degree H]; omega)
    exact ⟨col, h5, h6⟩
  -- the quotient by `⟨κ⟩`
  have hnorm : (Subgroup.zpowers κ).Normal := by
    refine ⟨fun x hx y => ?_⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [conj_K H I xa xb xc hK (Subgroup.zpow_mem _ κK i), ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers _ _
  have hbcK : b * c ∉ K₀ := fun h => by
    have h4 : orderOf (b * c) ≤ Nat.card K₀ := by
      rw [← Nat.card_zpowers]
      exact Subgroup.card_le_of_le ((Subgroup.zpowers_le).2 h)
    have h5 := Nat.div_le_div_right (c := Nat.card K₀) h4
    rw [Nat.div_self Nat.card_pos] at h5
    omega
  let π : G →* G ⧸ Subgroup.zpowers κ := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker = Subgroup.zpowers κ := QuotientGroup.ker_mk' _
  have hkK : π.ker ≤ K₀ := by rw [hk, Subgroup.zpowers_le]; exact κK
  obtain ⟨Iq, Hq, hKD, χq, hχ⟩ := quot_facts H I xa xb xc hπ (hkK.trans hKr) fun h => hbcK (hkK h)
  have : Fintype (G ⧸ Subgroup.zpowers κ) := Fintype.ofFinite _
  have ya : χq (π a) = -1 := by rw [hχ, xa]
  have yb : χq (π b) = -1 := by rw [hχ, xb]
  have yc : χq (π c) = -1 := by rw [hχ, xc]
  obtain ⟨n, R⟩ := exists_ref Hq ya yb yc (r := π r) (Subgroup.mem_map_of_mem π hr)
    (by simpa only [map_mul] using Subgroup.mem_map_of_mem π har) (fun h => by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h
      have h4 := congrArg χq hi
      rw [hχ, xr, map_zpow, map_mul, yb, yc] at h4
      simp at h4) (by
      simpa only [map_mul, map_pow] using Subgroup.mem_map_of_mem π ((hK _).1 h2).2) (Or.inl (by
      have h4 := congrArg π hcom
      have h5 : π κ = 1 := MonoidHom.mem_ker.1 (by rw [hk]; exact Subgroup.mem_zpowers _)
      rw [map_mul, h5, mul_one, map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq, map_mul] at h4
      exact h4.symm))
  have hvq : Nat.card ((G ⧸ Subgroup.zpowers κ) ⧸ D.map π) = Nat.card (G ⧸ D) :=
    Subgroup.index_map_eq _ hπ hKD
  have hdeg := le_degree I hK hKD R
  obtain ⟨cq, h5, h6, h7⟩ := hcol Hq Iq ya yb yc R (by rwa [hvq]) (by rw [R.degree Hq]; omega)
  -- the generator of the kernel
  obtain ⟨k, hkd⟩ : ∃ k, k = orderOf (π c * π b) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (c * b) ^ k := ⟨_, rfl⟩
  have ζk : ζ ∈ π.ker := by
    rw [MonoidHom.mem_ker, hζ, map_pow, map_mul, hkd, pow_orderOf_eq_one]
  have hz : π.ker = Subgroup.zpowers ζ := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.2 ζk)
    rw [hk, Subgroup.zpowers_le]
    have h8 := hKr κK
    rw [show b * c = (c * b)⁻¹ by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2],
      Subgroup.zpowers_inv] at h8
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 h8
    beta_reduce at hj
    have h9 : (π c * π b) ^ j = 1 := by
      rw [← map_mul, ← map_pow, hj]
      exact MonoidHom.mem_ker.1 (by rw [hk]; exact Subgroup.mem_zpowers _)
    obtain ⟨i, rfl⟩ := orderOf_dvd_of_pow_eq_one h9
    rw [← hj, pow_mul, ← hkd, ← hζ]
    exact Subgroup.npow_mem_zpowers _ _
  have z3 : ζ ^ 3 = 1 := by
    rw [hk] at ζk
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 ζk
    rw [← zpow_natCast, zpow_comm, zpow_natCast, κ3, one_zpow]
  have z1 : ζ ≠ 1 := fun h => k1 (by
    have : κ ∈ Subgroup.zpowers ζ := by rw [← hz, hk]; exact Subgroup.mem_zpowers _
    rwa [h, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this)
  have ho : orderOf (c * b) = 3 * k := by
    have h8 : k ∣ orderOf (c * b) := by
      rw [hkd]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [← map_mul, ← map_pow, pow_orderOf_eq_one, map_one]
    have h9 : orderOf (c * b) ∣ k * 3 := orderOf_dvd_of_pow_eq_one (by rw [pow_mul, ← hζ, z3])
    have k0 : 0 < k := by rw [hkd]; exact orderOf_pos _
    obtain ⟨l, hl⟩ := h8
    rw [hl] at h9 ⊢
    rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.dvd_of_mul_dvd_mul_left k0 h9) with h | h
    · exfalso
      rw [h, mul_one] at hl
      exact z1 (by rw [hζ, ← hl, pow_orderOf_eq_one])
    · rw [h, mul_comm]
  have hnz : (Subgroup.zpowers ζ).Normal := by rw [← hz, hk]; exact hnorm
  refine lift_three H I hπ Iq Hq hKD ya yb yc h5 h6 h7 z3 hz (by rw [hζ, hkd]) (fun x hx => ?_)
    (three_dvd H I xa xb xc hζ.symm ho hnz)
  rw [hχ] at hx
  have h8 := conj_K H I xa xb xc hK (hkK ζk) x
  rw [hx] at h8
  rw [← mul_inv_eq_iff_eq_mul, h8]; simp

/-- The same with a bound for the number of neighbours. -/
theorem hamilton_of_col_central {N : ℕ} (hN : 4 ≤ N)
    (hcol : ∀ {Q : Type u} [Group Q] [Fintype Q] {a b c : Q} {D : Subgroup Q} {χ : Q →* ℤˣ},
      Pts a b c D → Invs a b c → χ a = -1 → χ b = -1 → χ c = -1 → ∀ {n : ℤ}, Ref a b c D n →
      Even (Nat.card (Q ⧸ D)) → N ≤ (nbrs a D).ncard →
      ∃ col, Valid a b c col ∧ (∀ x, (fac a b c col).Reachable 1 x) ∧ ∀ x, col x = c ↔ x ∈ D)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c r : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : r ∈ Subgroup.closure {b, c}) (hra : a * r * a ∈ Subgroup.closure {b, c})
    (hrot : r ∉ Subgroup.zpowers (b * c)) (hK : a * (r * b) ^ 2 * a ∈ Subgroup.closure {b, c})
    (hcomm : Commute r (a * b) ∨ ¬ 3 ∣ orderOf (b * c))
    (hd : N ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  change N ≤ (nbrs a (Subgroup.closure {b, c})).ncard at hd
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, notMem_of_degree (by omega)⟩
  obtain ⟨n, R⟩ := exists_ref H xa xb xc hr hra hrot hK hcomm
  obtain ⟨col, h1, h2, -⟩ := hcol H I xa xb xc R hv hd
  exact I.hamiltonian h1 h2

/-- **`(rb)² ∈ K₀`.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`;
`D = ⟨b, c⟩`. The group `D ∩ aDa` contains an element `r` that is not a power of
`bc`, and `K₀` is its subgroup of powers of `bc`, of any order. If `(rb)² ∈ K₀` and
`|bc|/|K₀| ≥ 10`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_sq_mem {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∈ K₀) (hm : 10 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  exact hamilton_of_col_sq_mem (N := 10) (by norm_num)
    (fun H I _ xb xc _ R hv hd => exists_col H I xb xc R hv hd)
    ha hb hc hab hac hbc hgen h3 hr hrot har hK h2 hm

/-- **A reflection `r` in `D ∩ aDa` with `(rb)² ∈ D ∩ aDa`**, with a bound for the number `d` of neighbours
of a point, that is of cosets `xaD` with `x ∈ D`. Let `r ∈ D ∩ aDa` be no power of `bc`, let `(rb)² ∈ aDa`,
let `r` commute with `ab` or `3` not divide `|bc|`, and let `d ≥ 10`. Then the Cayley graph for `a, b, c`
has a Hamilton cycle. -/
theorem hamilton_cycle_of_central_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c r : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : r ∈ Subgroup.closure {b, c}) (hra : a * r * a ∈ Subgroup.closure {b, c})
    (hrot : r ∉ Subgroup.zpowers (b * c)) (hK : a * (r * b) ^ 2 * a ∈ Subgroup.closure {b, c})
    (hcomm : Commute r (a * b) ∨ ¬ 3 ∣ orderOf (b * c))
    (hd : 10 ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  exact hamilton_of_col_central (N := 10) (by norm_num)
    (fun H I _ xb xc _ R hv hd => exists_col H I xb xc R hv hd)
    a b c r ha hb hc hab hac hbc hgen h3 hr hra hrot hK hcomm hd

end EvenSmall
