import NoChainLarge.Sys

/-! **Large `|bc|` without short closed chains of hexagons** (`NO_CHAIN_LARGE.md`): a Hamilton cycle
for `|bc| ≥ 10 ^ 6`, whatever the number of points is. -/

namespace NoChainLarge

open HardCase CoreLoop Finset OddOrders
open PathTheorem hiding pts
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- From the trees of usable hexagons to a Hamilton cycle, for both parities of the number of
cycles. -/
theorem finish [Fintype G] (H : Pts a b c D) (hG : NoShort a b D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hDcard : Nat.card D = 2 * orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) {L : ℕ} {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}
    (C : Curve a b c D χ L g i neg) (hneg : ∃ k, neg k) (hw : ∃ k, i k + 3 ≤ orderOf (c * b))
    (hT : ∀ (Z : Type) (f : G ⧸ D → Z) (rz : Z → G ⧸ D) (l : Finset Z)
      [Fintype (TU a b c D g i neg f rz)] [Fintype (Ver a b c D g i neg Z)], Nat.card Z ≤ 2 →
      Reps a b c D g i neg f rz l →
      SysO (tv (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f) (rz := rz))
        (fun x => (OddOrders.pts rz x).card) (l.image Sum.inl) (orderOf (c * b) * 6) (orderOf (c * b))) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨k₀, hk₀⟩ := hneg
  obtain ⟨k₁, hk₁⟩ := hw
  have : NeZero L := ⟨C.pos.ne'⟩
  have e1 := card_ver (Z := Unit) H C
  have e2 := card_ver (Z := Bool) H C
  rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
  have : Fintype (Ver a b c D g i neg Unit) := Fintype.ofFinite _
  have : Fintype (Ver a b c D g i neg Bool) := Fintype.ofFinite _
  rcases Nat.even_or_odd (Nat.card (Ver a b c D g i neg Unit)) with hp | hp
  · -- an even number of cycles
    have R : Reps a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D)))
        (fun z : Bool => if z then ((nxt a b c g i k₀ : G) : G ⧸ D) else (g k₁ : G)) {false} := by
      refine ⟨fun z => ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_, by simp⟩
      · cases z
        · exact Or.inl ⟨k₁, rfl⟩
        · exact Or.inr ⟨k₀, hk₀, rfl⟩
      · cases z
        · simpa using ⟨k₁, rfl⟩
        · simpa using fun k => C.third k₀ k hk₀
      · cases z
        · simp at hz
        · exact ⟨k₀, hk₀, rfl⟩
      · obtain rfl := mem_singleton.1 hz
        exact ⟨k₁, by omega, rfl⟩
    have : Fintype (TU a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D)))
        (fun z : Bool => if z then ((nxt a b c g i k₀ : G) : G ⧸ D) else (g k₁ : G))) :=
      Fintype.ofFinite _
    obtain ⟨S, h1, h2, h4⟩ := tree_of_sys H hG I xa xb xc C R hDcard (hT _ _ _ _ (by simp) R) (by
      obtain ⟨n, hn⟩ := hp; exact ⟨n, by omega⟩)
    have hf : ver₂ a b c D g i neg = ver fun p => decide (¬ ∃ k, p = (g k : G ⧸ D)) := by
      unfold ver₂; congr!
    exact hamilton_even H I xa xb xc C ⟨k₀, hk₀⟩ h1 (by rw [hf]; exact h2) h4
  · -- an odd number of cycles
    have R : Reps a b c D g i neg (fun _ => ())
        (fun _ : Unit => ((nxt a b c g i k₀ : G) : G ⧸ D)) ∅ :=
      ⟨fun _ => Or.inr ⟨k₀, hk₀, rfl⟩, fun _ => rfl, fun _ _ => ⟨k₀, hk₀, rfl⟩,
        fun _ h => absurd h (notMem_empty _), by simp⟩
    have : Fintype (TU a b c D g i neg (fun _ => ())
        (fun _ : Unit => ((nxt a b c g i k₀ : G) : G ⧸ D))) := Fintype.ofFinite _
    obtain ⟨S, h1, h2, h4⟩ := tree_of_sys H hG I xa xb xc C R hDcard (hT _ _ _ _ (by simp) R) hp
    exact hamilton_odd H I xa xb xc C h1 h2 h4

/-- **A short cycle with a wide turn** (the case of `ODD_ORDERS.md`). -/
theorem short_curve [Finite G] (H : Pts a b c D) (hG : NoShort a b D)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) {M : ℕ}
    (h : ∃ l, Cyc a b D l ∧ l.length ≤ M ∧ Wide a b c D 2 l) :
    ∃ (L : ℕ) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop),
      Curve a b c D χ L g i neg ∧ 5 ≤ L ∧ L ≤ M ∧ (∃ k, neg k) ∧ ∃ k, i k + 3 ≤ orderOf (c * b) := by
  obtain ⟨l₀, -, hl₀, hw₀⟩ := h
  have hex : ∃ L, ∃ l, Wide a b c D 2 l ∧ l.length = L := ⟨_, l₀, hw₀, rfl⟩
  obtain ⟨l, hw, hL⟩ := Nat.find_spec hex
  have hle := Nat.find_min' hex ⟨l₀, hw₀, rfl⟩
  have hC := chordless H hG hw fun l'' h => by rw [hL]; exact Nat.find_min' hex ⟨l'', h, rfl⟩
  have h5 := hw.1.five H hG
  obtain ⟨y, R⟩ := ring_of_list hw hC h5
  have hneq : ∀ k : ZMod l.length, k - 1 ≠ k := by
    intro k h
    have h1 : (1 : ZMod l.length) = 0 := by linear_combination -h
    have : Fact (1 < l.length) := ⟨by omega⟩
    exact one_ne_zero h1
  by_cases h : ∃ k, χ (y k) = 1
  · obtain ⟨g, i, C, k, -, hk⟩ := curve_of_ring H xa xb xc hG (by omega) R hneq
    exact ⟨_, g, i, _, C, h5, by omega, h, k, by omega⟩
  · push Not at h
    obtain ⟨g, i, C, k, -, hk⟩ := curve_of_ring H xa xb xc hG (by omega) (R.rev H) hneq
    refine ⟨_, g, i, _, C, h5, by omega, ⟨0, ?_⟩, k, by omega⟩
    have := (Int.units_eq_one_or (χ (y (-0)))).resolve_left (h _)
    rw [chi_a xa, this, neg_neg]

end

/-- **Theorem.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`. Let
`D = ⟨b, c⟩` and suppose that there is no relation `a x₁ a x₂ ⋯ a x_r = 1` with `1 ≤ r ≤ 4` and all
`xᵢ ∈ D \ {1, b}` (`NoShort`). If `|bc| ≥ 10 ^ 6`, then the Cayley graph for `a, b, c` has a Hamilton
cycle. There is no condition on the number of cosets of `D` or on parities. -/
theorem hamilton_cycle_of_noShort {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hG : NoShort a b (Subgroup.closure {b, c})) (hm : 10 ^ 6 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have hDcard : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
  have haD : a ∉ Subgroup.closure {b, c} := fun h => hG [a] (by simp) (by simp)
    (by simpa using ⟨h, fun h' => by rw [h', orderOf_one] at ha; omega, hab⟩) (by simp [I.a2])
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  generalize Subgroup.closure {b, c} = D at *
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  rw [hcb] at hDcard hm
  by_cases hcase : ∃ l, Cyc a b D l ∧ l.length ≤ orderOf (c * b) / 5000 ∧ Wide a b c D 2 l
  · obtain ⟨L, g, i, neg, C, h5, hL, hneg, hw⟩ := short_curve H hG xa xb xc hcase
    refine finish H hG I xa xb xc hDcard hv C hneg hw fun Z f rz l _ _ _ R => ?_
    exact toSysO H hG I xa xb xc C R hDcard h5 (by omega)
  · push Not at hcase
    obtain ⟨S, hS, hE⟩ := exists_shortest H hG (τ := orderOf (c * b) / 4) (M := orderOf (c * b) / 5000)
      (by omega) (by omega) (by omega) hcase
    obtain ⟨L, y, hL, geo, hT⟩ := geo_of_shortest H hS
    have hl := hS.big.1
    obtain ⟨g, i, neg, C, nr, hneg, hw⟩ := curve_of_geo H xa xb xc hG (by omega) geo hT
    refine finish H hG I xa xb xc hDcard hv C hneg hw fun Z f rz l _ _ hZ R => ?_
    exact toSys H hG I xa xb xc C R hDcard nr hZ hm (by omega) fun y L' k h => by
      have := hE y L' k h; omega

end NoChainLarge
