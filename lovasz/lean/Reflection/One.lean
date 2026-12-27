import Reflection.Choice

/-! Theorem C of `ODD_OVERLAP.md` for `D ∩ aDa = {1, r}` (the case `K₀ = 1`). -/

namespace Reflection

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- `P_0`, `P_1` have a common neighbour. -/
lemma one_le_J2 [Finite G] (H : Pts a b c D) (R : Ring a b c D χ g i neg) {J : ℕ}
    (hJ : Common a D J) : 1 ≤ J := by
  have o := onP2 (a := a) (b := b) (c := c) (g := g) H 0 (i 0 + 1)
  have key : ∃ s, ((nb a b (g 0 * (c * b) ^ (i 0 + 1)) s : G) : G ⧸ D) = g (0 + 1) := by
    by_cases h : neg 0
    exacts [⟨_, next_n H R h⟩, ⟨_, next_p H R h⟩]
  obtain ⟨s, hs⟩ := key
  refine le_trans ?_ (hJ (g (0 + 1)) (g 0) (pne H R 0))
  rw [← Set.ncard_singleton ((nb a b (g 0 * (c * b) ^ (i 0 + 1)) (!s) : G) : G ⧸ D)]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro p rfl
  constructor
  · refine nb_of_on H ?_ (h := hx a b (g 0 * (c * b) ^ (i 0 + 1))) ?_ (On.nb H _ _)
    · rw [← hs]; exact nb_ne' H _ s
    · rw [← hs]; exact On.nb H _ _
  · exact nb_of_on H (nb_neP H 0 _ _).symm o (On.nb H _ _)

theorem one_cycle_two [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n) (hv : Even (Nat.card (G ⧸ D)))
    (hD : Nat.card D = 2 * orderOf (c * b)) {J : ℕ} (hJ : Common a D J)
    (hm : 150000 * J ≤ orderOf (c * b)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨g, i, neg, R⟩ := exists_ring H xa xb xc E
  have J1 := one_le_J2 H R hJ
  obtain ⟨E₀, Rm, K, hM⟩ := exists_red H I xa xb xc E R hJ (by omega)
  obtain ⟨S, -, h1, h2, h3⟩ := tree_of_red H I xa xb xc E R K hJ hM (by omega) (by omega) hD hv
  have := Fintype.ofFinite (Cyl a b c g i neg)
  rw [Nat.card_eq_fintype_card] at h3
  refine one_cycle_of_tree H.toHex I (col0_valid H (cv H xb xc E R)) (v := cyl a b c g i neg)
    (fun z => ?_) (fun x y => cyl_eq) h1 h2 h3
  induction z using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩

/-- The structure of `D ∩ aDa` if it contains just one element that is not a power of `bc`. -/
lemma exists_fl [Finite G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hr : r ∈ D) (hrot : r ∉ Subgroup.zpowers (b * c)) (har : a * r * a ∈ D)
    (h0 : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ D → x = 1) (h2 : (r * b) ^ 2 ≠ 1) :
    ∃ n, Fl a b c D χ r n := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have cb : ∀ j : ℕ, (c * b) ^ j ∈ Subgroup.zpowers (b * c) := fun j => by
    refine Subgroup.pow_mem _ ?_ j
    rw [show c * b = (b * c)⁻¹ by rw [mul_inv_rev, ib, ic]]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have form : ∀ x ∈ D, ∃ j < orderOf (c * b), x = (c * b) ^ j ∨ x = (c * b) ^ j * c := by
    intro x hx
    obtain ⟨j, hj, h⟩ := mem_coset (u := 1) (x := x) H
      (by rw [QuotientGroup.eq]; simpa using D.inv_mem hx)
    exact ⟨j, hj, by simpa only [one_mul] using h⟩
  have rot : ∀ x ∈ D, χ x = 1 → a * x * a ∈ D → x = 1 := by
    intro x hx h h'
    obtain ⟨j, -, rfl | rfl⟩ := form x hx
    · exact h0 _ (cb j) h'
    · rw [map_mul, map_pow, map_mul, xb, xc] at h; simp at h
  have sr : χ r = -1 := by
    refine (Int.units_eq_one_or (χ r)).resolve_left fun h => ?_
    rw [rot r hr h har] at hrot
    exact hrot (one_mem _)
  have aa : ∀ x y : G, a * x * a * (a * y * a) = a * (x * y) * a := fun x y => by
    simp only [mul_assoc]; rw [← mul_assoc a a, H.a2, one_mul]
  have sq : r * r = 1 := rot _ (D.mul_mem hr hr) (by rw [map_mul, sr]; decide)
    (by rw [← aa]; exact D.mul_mem har har)
  have only : ∀ x ∈ D, a * x * a ∈ D → x = 1 ∨ x = r := by
    intro x hx h
    rcases Int.units_eq_one_or (χ x) with h1 | h1
    · exact Or.inl (rot x hx h1 h)
    · have := rot _ (D.mul_mem hx hr) (by rw [map_mul, sr, h1]; decide)
        (by rw [← aa]; exact D.mul_mem h har)
      right
      rw [← mul_one x, ← sq, ← mul_assoc, this, one_mul]
  have com : a * r = r * a := by
    have h1 : a * (a * r * a) * a = r := by
      simp only [mul_assoc]; rw [H.a2, mul_one, ← mul_assoc, H.a2, one_mul]
    rcases only _ har (by rw [h1]; exact hr) with h | h
    · have := congrArg χ h
      rw [map_mul, map_mul, xa, sr, map_one] at this
      exact absurd this (by decide)
    · have := congrArg (· * a) h
      simpa only [mul_assoc, H.a2, mul_one] using this
  have rb := I.bc
  obtain ⟨j, hj, h | h⟩ := form r hr
  · exact absurd (by rw [h]; exact cb j) hrot
  have m0 := orderOf_pos (c * b)
  have h' : r = (c * b) ^ (j + 1) * b := by rw [h, pow_succ]; simp only [mul_assoc, H.b2, mul_one]
  have hj1 : j + 1 < orderOf (c * b) := by
    refine lt_of_le_of_ne hj fun h1 => ?_
    rw [h1, pow_orderOf_eq_one, one_mul] at h'
    exact h2 (by rw [h', H.b2, one_pow])
  refine ⟨j + 1, hr, sr, com, sq, only, h', by omega, hj1, fun h3 => h2 ?_⟩
  rw [h', mul_assoc, H.b2, mul_one, ← pow_mul, mul_comm (j + 1), h3, pow_orderOf_eq_one]

end

/-- **Theorem C of `ODD_OVERLAP.md`, case `K₀ = 1`.** A finite group is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩`. The group `D ∩ aDa` contains an element `r`
that is not a power of `bc`, but no power of `bc` other than `1`; and `(rb)² ≠ 1` (this holds if
`|bc|` is odd, see `theoremC_odd`). Two different points have at most `J` common neighbours
(`Common`). If `150000 J ≤ |bc|`, then the Cayley graph has a Hamilton cycle. There is no condition
on turns. -/
theorem hamilton_cycle_of_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (h0 : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 150000 * J ≤ orderOf (b * c)) :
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
  have haD : a ∉ Subgroup.closure {b, c} := by
    intro h
    have h1 : Subgroup.closure {b, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact h
      · exact Subgroup.subset_closure hx
    have h2 : Nat.card (G ⧸ Subgroup.closure {b, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2,
      inv_eq_of_mul_eq_one_left I.c2]
  obtain ⟨n, E⟩ := exists_fl H I xa xb xc hr hrot har h0 h2
  have hD := card_dihedral I
  rw [hcb] at hm hD
  obtain ⟨col, k1, k2⟩ := one_cycle_two H I xa xb xc E hv hD hJ hm
  exact I.hamiltonian k1 k2

end Reflection
