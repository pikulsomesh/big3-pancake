import HardCase.TheoremH
import HardCase.Gadget
import PathTheorem.NonBipartite

/-! Hamilton cycles from short closed walks: the Corollary of Theorem H (`lovasz/EVEN.md`),
Theorem F (`lovasz/UNIFORM.md`) and Corollary 2 of `lovasz/ONE_CYCLE.md`.

They rest on Lovász's formula for graphs, `GraphicParity`, which is a hypothesis here. The number
`d` of neighbours of a point is `(nbrs a D).ncard` with `D = ⟨b, c⟩`; `degree_eq` shows
`dμ = 2|bc|` with `μ = |D ∩ aDa|`. -/

namespace HardCase

universe u

open TheoremD hiding Good Good.const Good.connected

variable {G : Type u} [Group G] {a b c : G}

lemma notMem_of_degree {D : Subgroup G} (hd : 2 ≤ (nbrs a D).ncard) : a ∉ D := by
  intro ha
  have : nbrs a D ⊆ {((1 : G) : G ⧸ D)} := by
    rintro p ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq.2 (by simpa using D.mul_mem hx ha)).symm
  have := Set.ncard_le_ncard this
  rw [Set.ncard_singleton] at this
  omega

/-- `|D ∩ aDa|`, for an involution `a`. -/
noncomputable def overlap (a : G) (D : Subgroup G) : ℕ :=
  Nat.card (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G)

/-- `dμ = 2|bc|`. -/
lemma degree_eq [Finite G] (I : Invs a b c) :
    (nbrs a (Subgroup.closure {b, c})).ncard * overlap a (Subgroup.closure {b, c}) =
      2 * orderOf (b * c) := by
  set D := Subgroup.closure {b, c} with hD
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have h := ncard_orbit D D (D.map (MulAut.conj a).toMonoidHom) a (fun g => by
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [ia, mul_assoc, I.a2, ← mul_assoc a a] using hx
    · intro hg
      exact ⟨_, hg, by simp [mul_assoc]⟩)
  rw [inf_comm] at h
  rw [overlap, ← PathTheorem.card_dihedral I]
  exact h

/-- The odd case (`PROOF.md`), in the form used here. -/
lemma cycle_of_odd [Fintype G] [DecidableEq G] (I : Invs a b c)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hv : ¬ Even (Nat.card (G ⧸ Subgroup.closure {b, c}))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine PathTheorem.hamilton_cycle_of_odd a b c ha hb hc I.ab I.ac I.bc hgen h3 ?_
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  rw [PathTheorem.card_dihedral I] at h1
  rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]
  exact Nat.not_even_iff_odd.1 hv

/-- **Hamilton cycles from short words.** `a x₁ a x₂ ⋯ a x_r = 1` with every `xᵢ ∈ {b, c}`,
`r ≥ 4` even and at most `d/8`, and the `r` points on the walk are different. -/
theorem short_walk_cycle (hP : GraphicParity.{u}) {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (r : ℕ) (x : ℕ → G) (W : ShortWalk a b c (Subgroup.closure {b, c}) r x)
    (hr : Even r) (hr4 : 4 ≤ r) (hd : 8 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen,
      notMem_of_degree (by omega)⟩
  have hcard := W.card_points
  obtain ⟨S, hS, hS'⟩ := contraction_eighth hP H hv (Z := walkPoints a _ r x) (by rwa [hcard])
    (by rwa [hcard]) (by rwa [hcard])
  exact W.hamiltonian (by omega) I braid hS hS'

/-- **Theorem F** of `UNIFORM.md`. `a x₁ a x₂ ⋯ a x_r = 1` with every `xᵢ ∈ {b, c}`, `r ≥ 4` even,
the `r` points on the walk are different, and `d ≥ 2r²`. There is no condition on `D ∩ aDa`. -/
theorem theoremF (hP : GraphicParity.{u}) {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (r : ℕ) (x : ℕ → G) (W : ShortWalk a b c (Subgroup.closure {b, c}) r x)
    (hr : Even r) (hr4 : 4 ≤ r) (hd : 2 * r ^ 2 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  short_walk_cycle hP a b c ha hb hc hab hac hbc hgen h3 r x W hr hr4 (by nlinarith)

/-- **Corollary of Theorem H, part 2** (`EVEN.md`): the same with `r ≤ d/12`. -/
theorem corollaryH_words (hP : GraphicParity.{u}) {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (r : ℕ) (x : ℕ → G) (W : ShortWalk a b c (Subgroup.closure {b, c}) r x)
    (hr : Even r) (hr4 : 4 ≤ r) (hd : 12 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  short_walk_cycle hP a b c ha hb hc hab hac hbc hgen h3 r x W hr hr4 (by omega)

lemma walk_const (y : G) (n : ℕ) : walk a (fun _ => y) n = (a * y) ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [walk, ih, pow_succ, mul_assoc]

/-- The cycle of `a`- and `c`-edges through `1` as a short walk. -/
lemma shortWalk_ac (I : Invs a b c)
    (hD : Subgroup.closure {b, c} ⊓ Subgroup.closure {a, c} = Subgroup.zpowers c) :
    ShortWalk a b c (Subgroup.closure {b, c}) (orderOf (a * c)) fun _ => c := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  refine ⟨fun _ => Or.inr rfl, by rw [walk_const, pow_orderOf_eq_one], ?_⟩
  have key : ∀ i j, i < j → j < orderOf (a * c) →
      ((walk a (fun _ => c) i : G) : G ⧸ Subgroup.closure {b, c}) ≠
        (walk a (fun _ => c) j : G) := by
    intro i j hij hj h
    rw [walk_const, walk_const] at h
    have h1 := QuotientGroup.eq.1 h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h2 : ((a * c) ^ i)⁻¹ * (a * c) ^ (i + n + 1) = (a * c) ^ (n + 1) := by
      rw [add_assoc, pow_add, inv_mul_cancel_left]
    rw [h2] at h1
    have h3 : (a * c) ^ (n + 1) ∈ Subgroup.zpowers c := by
      rw [← hD]
      exact ⟨h1, Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))) _⟩
    have h4 : (a * c) ^ (n + 1) = 1 ∨ (a * c) ^ (n + 1) = c := by
      obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 h3
      rcases Int.even_or_odd' e with ⟨f, rfl | rfl⟩
      · left; rw [← he, zpow_mul, zpow_two, I.c2, one_zpow]
      · right; rw [← he, zpow_add_one, zpow_mul, zpow_two, I.c2, one_zpow, one_mul]
    rcases h4 with h4 | h4
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos n) (orderOf_dvd_of_pow_eq_one h4)) (by omega)
    · -- `c` is a power of `ac`, so `ac` is an involution and `a = 1`
      have h5 : (a * c) * c = c * (a * c) := by
        have := (Commute.refl (a * c)).pow_left (n + 1)
        rw [h4] at this
        exact this.eq.symm
      have h6 : (a * c) ^ 2 = 1 := by
        rw [mul_assoc, I.c2, mul_one] at h5
        rw [sq, mul_assoc, ← mul_assoc c a c, mul_assoc c a c, ← h5, I.a2]
      have h7 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h6)
      have h8 : n = 0 := by omega
      rw [h8, zero_add, pow_one] at h4
      exact I.a1 (mul_eq_right.1 h4)
  intro i hi j hj h
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (key i j h1 hj)
  · exact h1
  · exact absurd h.symm (key j i h1 hi)

/-- **Corollary of Theorem H, part 1** (`EVEN.md`): `l = |ac|` is even, `4 ≤ l ≤ d/12`, and
`⟨b, c⟩ ∩ ⟨a, c⟩ = ⟨c⟩`. -/
theorem corollaryH (hP : GraphicParity.{u}) {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : Even (orderOf (a * c))) (hl4 : 4 ≤ orderOf (a * c))
    (hd : 12 * orderOf (a * c) ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (hD : Subgroup.closure {b, c} ⊓ Subgroup.closure {a, c} = Subgroup.zpowers c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  corollaryH_words hP a b c ha hb hc hab hac hbc hgen h3 _ _
    (shortWalk_ac (PathTheorem.invs_of_order ha hb hc hab hac hbc) hD) hl hl4 hd

/-- **Corollary 2** of `ONE_CYCLE.md`. Let `|ac|` be odd, `k = |abac|`, `m = |bc|`,
`μ = |D ∩ aDa|` and `h = |⟨bc⟩ ∩ ⟨abac⟩|`. There is a Hamilton cycle if `(k/h)² ≤ m/4μ` or
`k/h ≤ m/12μ`. -/
theorem corollaryJ2 (hP : GraphicParity.{u}) {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : Odd (orderOf (a * c)))
    (h : ℕ) (hh : h = Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) :
      Subgroup G))
    (hk : 4 * overlap a (Subgroup.closure {b, c}) * orderOf (turn a b c) ^ 2 ≤
        orderOf (b * c) * h ^ 2 ∨
      12 * overlap a (Subgroup.closure {b, c}) * orderOf (turn a b c) ≤ orderOf (b * c) * h) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have e1 := L.ncard_loopPoints hl
  have e2 := L.two_mul_le
  have e3 := degree_eq I
  have h0 : 0 < h := hh ▸ Nat.card_pos
  have hdvd : h ∣ orderOf (turn a b c) := by
    rw [hh, ← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le inf_le_right
  rw [← hh] at e1 e2
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) :=
    (Set.toFinite (loopPoints a b c (Subgroup.closure {b, c}))).toFinset
  have hZc : (Z : Set (G ⧸ Subgroup.closure {b, c})) = loopPoints a b c _ := by simp [Z]
  rw [← hZc, Set.ncard_coe_finset] at e1
  have hμ : 0 < overlap a (Subgroup.closure {b, c}) := Nat.card_pos
  obtain ⟨q, hq⟩ := hdvd
  have hz : Z.card = 2 * q := by
    refine Nat.eq_of_mul_eq_mul_right h0 ?_
    rw [e1, hq]; ring
  have hq2 : 2 ≤ q := by
    rw [hq] at e2
    exact Nat.le_of_mul_le_mul_left (by linarith) h0
  have hd : 8 * Z.card ≤ (nbrs a (Subgroup.closure {b, c})).ncard := by
    rw [hz]
    rw [hq] at hk
    generalize (nbrs a (Subgroup.closure {b, c})).ncard = d at *
    generalize overlap a (Subgroup.closure {b, c}) = μ at *
    generalize orderOf (b * c) = m at *
    refine Nat.le_of_mul_le_mul_right ?_ hμ
    rcases hk with hk | hk
    · have k1 : 4 * μ * q ^ 2 ≤ m := by
        refine Nat.le_of_mul_le_mul_right (c := h ^ 2) ?_ (by positivity)
        calc _ = 4 * μ * (h * q) ^ 2 := by ring
          _ ≤ _ := hk
      have k2 : μ * (2 * q) ≤ μ * q ^ 2 := Nat.mul_le_mul_left μ (by nlinarith)
      nlinarith
    · have k1 : 12 * μ * q ≤ m := by
        refine Nat.le_of_mul_le_mul_right (c := h) ?_ h0
        calc _ = 12 * μ * (h * q) := by ring
          _ ≤ _ := hk
      nlinarith
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen,
      notMem_of_degree (by omega)⟩
  obtain ⟨S, hS, hS'⟩ := contraction_eighth hP H hv (Z := Z) ⟨q, by omega⟩ (by omega) hd
  rw [hZc] at hS
  rw [← Set.ncard_coe_finset Z, hZc] at hS'
  exact corollaryJ1 a b c ha hb hc hab hac hbc hgen h3 hbip hv hl S hS hS'

end HardCase

#print axioms HardCase.theoremF
#print axioms HardCase.corollaryH
#print axioms HardCase.corollaryH_words
#print axioms HardCase.corollaryJ2
