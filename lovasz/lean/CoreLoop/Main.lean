import CoreLoop.Gadget
import FaceAny.Group

/-! Hamilton cycles from a walk that closes up modulo a normal subgroup `K ≤ ⟨bc⟩`. -/

namespace CoreLoop

open TheoremD hiding Good Good.const Good.connected
open HardCase Finset

universe u

variable {G : Type u} [Group G] {a b c : G}

lemma CoreWalk.card_points {D K : Subgroup G} {n r : ℕ} {x : ℕ → G}
    (W : CoreWalk a b c D K n r x) : (walkPoints a D r x).card = r := by
  classical
  rw [walkPoints, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact W.distinct i (by simpa using hi) j (by simpa using hj) h

/-- How a walk is given in the theorems below: `ζ = (bc)ⁿ` with `n ∣ |bc|` generates a normal
subgroup, the letters are `b` and `c`, the `r` points are different, the walk ends in `⟨ζ⟩`, and
`ζ^(β - γ)` times the end of the walk generates `⟨ζ⟩`, where `β`, `γ` count the letters. -/
structure Data (a b c : G) (n r : ℕ) (x : ℕ → G) : Prop where
  pos : 0 < n
  dvd : n ∣ orderOf (b * c)
  normal : (Subgroup.zpowers ((b * c) ^ n)).Normal
  letters : ∀ i, x i = b ∨ x i = c
  closed : walk a x r ∈ Subgroup.zpowers ((b * c) ^ n)
  distinct : ∀ i < r, ∀ j < r, ((walk a x i : G) : G ⧸ Subgroup.closure {b, c}) = (walk a x j : G) →
    i = j
  generates : (b * c) ^ n ∈ Subgroup.zpowers (turns b ((b * c) ^ n) x r * walk a x r)

lemma Data.coreWalk {n r : ℕ} {x : ℕ → G} (W : Data a b c n r x) :
    CoreWalk a b c (Subgroup.closure {b, c}) (Subgroup.zpowers ((b * c) ^ n)) n r x := by
  refine ⟨W.normal, rfl, fun j hj => ?_, W.letters, W.closed, W.distinct⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hj
  have h1 : (b * c) ^ ((n : ℤ) * k - j) = 1 := by
    rw [zpow_sub, zpow_mul, zpow_natCast, hk, zpow_natCast, mul_inv_cancel]
  have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
  have h3 : (n : ℤ) ∣ (n : ℤ) * k - j := (Int.natCast_dvd_natCast.2 W.dvd).trans h2
  have h4 : (n : ℤ) ∣ j := by
    have := (Int.dvd_mul_right (n : ℤ) k).sub h3
    simpa using this
  exact_mod_cast h4

/-- The product of the first turns is `ζ^(β - γ)`: each letter `b` counts 1, each `c` counts -1. -/
lemma turns_eq [DecidableEq G] (b ζ : G) (x : ℕ → G) (r : ℕ) :
    turns b ζ x r = ζ ^ (∑ i ∈ range r, if x i = b then (1 : ℤ) else -1) := by
  induction r with
  | zero => simp [turns]
  | succ r ih =>
    rw [turns, ih, sum_range_succ, zpow_add]
    by_cases h : x r = b <;> simp [twist, h]

/-- The points at which the walk uses the letter `y`. -/
noncomputable def pointsOf (a b c : G) (r : ℕ) (x : ℕ → G) (y : G) :
    Finset (G ⧸ Subgroup.closure {b, c}) := by
  classical exact ((range r).filter fun i => x i = y).image fun i => ((walk a x (i + 1) : G) :
    G ⧸ Subgroup.closure {b, c})

section
variable {n r : ℕ} {x : ℕ → G}

/-- **Even walks.** A forest of triples that joins everything after the points of the walk are
contracted to one point gives a Hamilton cycle. -/
theorem hamilton_of_forest [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (W : Data a b c n r x) (hr : 0 < r) {S : Finset G}
    (hS : JoinsAll a b (walkPoints a (Subgroup.closure {b, c}) r x :
      Set (G ⧸ Subgroup.closure {b, c})) S)
    (hcard : 2 * S.card + r = Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  obtain ⟨col, hG, -⟩ := W.coreWalk.good_col I hbD hcD braid xb xc W.pos W.generates rfl
  exact Hex.hamiltonian ⟨I.a2, I.b2, braid, hbD⟩ I rfl
    (Finset.card_pos.1 (by rw [W.coreWalk.card_points]; exact hr)) hG hS
    (by rw [W.coreWalk.card_points]; exact hcard)

open Classical in
/-- **Odd walks.** The same after the points with letter `b` are contracted to one point and those
with letter `c` to another. The triples have at most one point on the walk. -/
theorem hamilton_of_forest_two [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (haD : a ∉ Subgroup.closure {b, c})
    (W : Data a b c n r x) (hxb : ∃ i < r, x i = b) (hxc : ∃ i < r, x i = c) {S : Finset G}
    (hS : JoinsTwo a b (pointsOf a b c r x b : Set (G ⧸ Subgroup.closure {b, c}))
      (pointsOf a b c r x c) S)
    (hfree : ∀ g ∈ S, ((tri a b (Subgroup.closure {b, c}) g).filter fun p =>
      p ∈ walkPoints a (Subgroup.closure {b, c}) r x).card ≤ 1)
    (hcardS : 2 * S.card + r = Nat.card (G ⧸ Subgroup.closure {b, c}) + 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have hpos := W.pos
  have hgens := W.generates
  replace W := W.coreWalk
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have H : Pts a b c D := ⟨⟨I.a2, I.b2, braid, hbD⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨col, hG, hcol⟩ := W.good_col I hbD hcD braid xb xc hpos hgens rfl
  let Z : G → Finset (G ⧸ D) := pointsOf a b c r x
  have hmem : ∀ y p, p ∈ Z y ↔ ∃ i < r, x i = y ∧ p = (walk a x (i + 1) : G) := by
    intro y p
    simp only [Z, pointsOf, mem_image, mem_filter, mem_range, and_assoc, eq_comm (a := p)]
    rfl
  have hdis : Disjoint (Z b) (Z c) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, hi, h1, h2⟩ := (hmem _ _).1 hp
    obtain ⟨j, hj, h1', h2'⟩ := (hmem _ _).1 hp'
    have := W.distinct' hbD hcD i j hi hj (h2.symm.trans h2')
    subst this
    exact hbc (h1.symm.trans h1')
  have hunion : Z b ∪ Z c = walkPoints a D r x := by
    ext p
    rw [mem_union, hmem, hmem, mem_walkPoints]
    constructor
    · have key : ∀ i < r, ∃ j < r, ((walk a x (i + 1) : G) : G ⧸ D) = (walk a x j : G) := by
        intro i hi
        by_cases h : i + 1 = r
        · exact ⟨0, by omega, by rw [h, W.point_last hbD hcD]⟩
        · exact ⟨i + 1, by omega, rfl⟩
      rintro (⟨i, hi, -, rfl⟩ | ⟨i, hi, -, rfl⟩) <;> exact key i hi
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, h⟩ : ∃ j < r, ((walk a x i : G) : G ⧸ D) = (walk a x (j + 1) : G) := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · exact ⟨r - 1, by omega, by rw [Nat.sub_add_cancel (by omega), W.point_last hbD hcD]⟩
        · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h0]⟩
      rcases W.letters j with h1 | h1
      exacts [Or.inl ⟨j, hj, h1, h⟩, Or.inr ⟨j, hj, h1, h⟩]
  have hcard : (Z b ∪ Z c).card = r := by rw [hunion]; exact W.card_points
  have hcard' := hcard
  rw [card_union_of_disjoint hdis] at hcard'
  have hb0 : (Z b).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxb; exact ⟨_, (hmem _ _).2 ⟨i, hi, h, rfl⟩⟩
  have hc0 : (Z c).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxc; exact ⟨_, (hmem _ _).2 ⟨i, hi, h, rfl⟩⟩
  have hScard : 2 * S.card + (Z b).card + (Z c).card = Nat.card (G ⧸ D) + 1 := by omega
  rw [← hunion] at hfree
  have hcolZ : ∀ g, col g ≠ a → ((g : G ⧸ D) ∈ Z b ∧ col g = b) ∨
      ((g : G ⧸ D) ∈ Z c ∧ col g = c) := by
    intro g hg
    obtain ⟨i, hi, h1, h2⟩ := hcol g hg
    rcases W.letters i with h | h
    · exact Or.inl ⟨(hmem _ _).2 ⟨i, hi, h, h1⟩, h2.trans h⟩
    · exact Or.inr ⟨(hmem _ _).2 ⟨i, hi, h, h1⟩, h2.trans h⟩
  rw [← hunion] at hG
  have hfix : ∀ e ∈ S, ∀ y ∈ PathTheorem.hexagon a b e, col y = a := by
    intro e he y hy
    by_contra hya
    have h1 : col (y * a) ≠ a := by
      intro h
      have h2 := (hG.valid (y * a)).2
      rw [h, mul_assoc, I.a2, mul_one] at h2
      exact hya h2
    have hZ : ∀ g, col g ≠ a → (g : G ⧸ D) ∈ Z b ∪ Z c := fun g hg =>
      mem_union.2 ((hcolZ g hg).imp And.left And.left)
    have h2 : tri a b D y = tri a b D e := by
      rcases PathTheorem.mem_hexagon.1 hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [H.tri_a, H.tri_b]
    have h4 := card_le_one.1 (hfree e he) (y : G ⧸ D)
      (mem_filter.2 ⟨by rw [← h2]; simp [tri], hZ y hya⟩) (y * a : G)
      (mem_filter.2 ⟨by rw [← h2]; simp [tri], hZ _ h1⟩)
    exact H.ne1 y h4
  obtain ⟨col', hv', hr'⟩ := two_points H.toHex I rfl xa xb xc hb0 hc0 hdis hG hcolZ hfix hS hScard
  exact I.hamiltonian hv' hr'

lemma mem_pointsOf {y : G} {p : G ⧸ Subgroup.closure {b, c}} :
    p ∈ pointsOf a b c r x y ↔ ∃ i < r, x i = y ∧ p = (walk a x (i + 1) : G) := by
  classical
  simp only [pointsOf, mem_image, mem_filter, mem_range, and_assoc, eq_comm (a := p)]

open Classical in
/-- **Large degree.** If `4 ≤ r ≤ d/12`, where `d` is the number of neighbours of a point, and `r`
is even or both letters occur, then the forest exists, so there is a Hamilton cycle. -/
theorem hamilton_of_core_walk [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (W : Data a b c n r x)
    (hletters : Even r ∨ (∃ i < r, x i = b) ∧ ∃ i < r, x i = c)
    (hr4 : 4 ≤ r) (hd : 12 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have haD : a ∉ Subgroup.closure {b, c} := notMem_of_degree (by omega)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, hbD⟩, I.c2, rfl, hgen, haD⟩
  have hcard := W.coreWalk.card_points
  rcases Nat.even_or_odd r with hr | hr
  · obtain ⟨S, hS, hScard⟩ := theoremH H hv (Z := walkPoints a (Subgroup.closure {b, c}) r x)
      (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
    rw [hcard] at hScard
    exact hamilton_of_forest ha hb hc hab hac hbc hgen h3 W (by omega) hS hScard
  obtain ⟨m, hm⟩ := id hr
  obtain ⟨hxb, hxc⟩ := hletters.resolve_left (Nat.not_even_iff_odd.2 hr)
  have hdis : Disjoint (pointsOf a b c r x b) (pointsOf a b c r x c) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, hi, h1, h2⟩ := mem_pointsOf.1 hp
    obtain ⟨j, hj, h1', h2'⟩ := mem_pointsOf.1 hp'
    have := W.coreWalk.distinct' hbD hcD i j hi hj (h2.symm.trans h2')
    subst this
    exact hbc (h1.symm.trans h1')
  have hunion : pointsOf a b c r x b ∪ pointsOf a b c r x c =
      walkPoints a (Subgroup.closure {b, c}) r x := by
    ext p
    rw [mem_union, mem_pointsOf, mem_pointsOf, mem_walkPoints]
    constructor
    · have key : ∀ i < r, ∃ j < r, ((walk a x (i + 1) : G) : G ⧸ Subgroup.closure {b, c}) =
          (walk a x j : G) := by
        intro i hi
        by_cases h : i + 1 = r
        · exact ⟨0, by omega, by rw [h, W.coreWalk.point_last hbD hcD]⟩
        · exact ⟨i + 1, by omega, rfl⟩
      rintro (⟨i, hi, -, rfl⟩ | ⟨i, hi, -, rfl⟩) <;> exact key i hi
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, h⟩ : ∃ j < r, ((walk a x i : G) : G ⧸ Subgroup.closure {b, c}) =
          (walk a x (j + 1) : G) := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · exact ⟨r - 1, by omega, by
            rw [Nat.sub_add_cancel (by omega), W.coreWalk.point_last hbD hcD]⟩
        · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h0]⟩
      rcases W.letters j with h1 | h1
      exacts [Or.inl ⟨j, hj, h1, h⟩, Or.inr ⟨j, hj, h1, h⟩]
  have hc1 : (pointsOf a b c r x b ∪ pointsOf a b c r x c).card = r := by rw [hunion, hcard]
  have hc2 := hc1
  rw [card_union_of_disjoint hdis] at hc2
  have hb0 : (pointsOf a b c r x b).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxb; exact ⟨_, mem_pointsOf.2 ⟨i, hi, h, rfl⟩⟩
  have hc0 : (pointsOf a b c r x c).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxc; exact ⟨_, mem_pointsOf.2 ⟨i, hi, h, rfl⟩⟩
  obtain ⟨S, hS, hfree, hScard⟩ : ∃ S : Finset G,
      JoinsTwo a b (pointsOf a b c r x b : Set (G ⧸ Subgroup.closure {b, c}))
        (pointsOf a b c r x c) S ∧
      (∀ g ∈ S, ((tri a b (Subgroup.closure {b, c}) g).filter fun p =>
        p ∈ pointsOf a b c r x b ∪ pointsOf a b c r x c).card ≤ 1) ∧
      2 * S.card + r = Nat.card (G ⧸ Subgroup.closure {b, c}) + 1 := by
    by_cases h : 3 ≤ (pointsOf a b c r x b).card
    · obtain ⟨S, h1, h2, h4⟩ := contraction_two H hv hdis hc0 h (by rwa [hc1]) (by rwa [hc1])
      exact ⟨S, h1, h2, by omega⟩
    · obtain ⟨S, h1, h2, h4⟩ := contraction_two H hv hdis.symm hb0 (by omega)
        (by rwa [union_comm, hc1]) (by rwa [union_comm, hc1])
      exact ⟨S, h1.symm, by rwa [union_comm], by omega⟩
  rw [hunion] at hfree
  exact hamilton_of_forest_two ha hb hc hab hac hbc hgen h3 haD W hxb hxc hS hfree hScard

/-- **Even walks, longer.** If `r` is even, `d ≥ 40` and `r ≤ d/2`, there is a Hamilton cycle. -/
theorem hamilton_of_even_core_walk [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (W : Data a b c n r x) (hr : Even r) (hr2 : 2 ≤ r)
    (hd : 40 ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (hrd : 2 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen,
      notMem_of_degree (by omega)⟩
  have hcard := W.coreWalk.card_points
  obtain ⟨S, hS, hScard⟩ := FaceAny.forest H (Z := walkPoints a (Subgroup.closure {b, c}) r x)
    hd hv (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
  rw [hcard] at hScard
  exact hamilton_of_forest ha hb hc hab hac hbc hgen h3 W (by omega) hS hScard

end

end CoreLoop
