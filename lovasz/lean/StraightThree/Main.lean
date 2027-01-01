import StraightThree.Family

/-! Hamilton cycles for every overlap that consists of powers of `abac` (`STRAIGHT_THREE.md`, Theorem). -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

lemma swap_graph [DecidableEq G] (h : ∃ g, ∃ w : (mulCayley ({b, a, c} : Set G)).Walk g g, w.IsHamiltonianCycle) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rw [Set.insert_comm b a {c}] at h
  exact h

/-- **With a ring of three hexagons.** If `|abac| = 3 |K|` and a free hexagon contains a point `s^j a D` and a
point `s^k b D`, then the group is in one of four classes that the theorems for an even order of `bc` or `ac`
cover. -/
theorem hamilton_cycle_ring [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {k : ℕ} (hm : orderOf (a * b * a * c) = 3 * k) (R : Rot a b c 3)
    (hRS : RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c)) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have haD := R.a_not_mem I
  have hX : ∀ y ∈ ({a, b, c} : Set G), ∀ x, (mulCayley ({a, b, c} : Set G)).Adj x (x * y) :=
    fun y hy x => adj3 I x y hy
  -- an odd number of points
  by_cases hv : Odd (Fintype.card (G ⧸ Subgroup.closure {a * b * a, c}))
  · obtain ⟨p, hp⟩ := (circles3 I braid rfl hgen haD).cycle (symm3 I braid _ _) hv
      (mulCayley ({a, b, c} : Set G)) (hX c (by simp)) (hX a (by simp)) (hX b (by simp)) 1
    exact ⟨1, p, by convert hp⟩
  have hv := Nat.not_odd_iff_even.1 hv
  -- a graph that is not bipartite
  by_cases hbip : (mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := HardCase.exists_parity I hgen hbip
  have g := geo_of I braid R hm hgen xa xb xc
  obtain ⟨o, y, y', i, j, r⟩ := g.exists_rg hRS
  -- the quotient by the overlap
  have hinv := R.inverted I braid
  have hnorm : (Subgroup.zpowers ((a * b * a * c) ^ 3)).Normal := hinv.normal hgen
  have hR := R.quot (N := Subgroup.zpowers ((a * b * a * c) ^ 3)) le_rfl
  have hord := order_quot hm
  have hzm : ((a * b * a * c) ^ 3) ∈ Subgroup.zpowers ((a * b * a * c) ^ 3) := Subgroup.mem_zpowers _
  have hcN := R.c_not_mem I
  have hND : Subgroup.zpowers ((a * b * a * c) ^ 3) ≤ Subgroup.closure {a * b * a, c} := by
    rw [Subgroup.zpowers_le]; exact (R.mem I).1
  have hker := side_pow xa xb xc 3
  set N := Subgroup.zpowers ((a * b * a * c) ^ 3) with hN
  have I' := invs_quot (N := N) rfl haD hND hcN I braid
  have s3 : ((a : G ⧸ N) * b * a * c) ^ 3 = 1 :=
    (QuotientGroup.eq_one_iff (N := N) ((a * b * a * c) ^ 3)).2 hzm
  have hord' : orderOf ((a : G ⧸ N) * b * a * c) = 3 := hord
  let χ' : G ⧸ N →* ℤˣ := QuotientGroup.lift _ χ fun x hx => hker hx
  have g' := geo_of I' (braid_quot braid) (k := 1) hR (by rw [hord']) (gen_quot hgen) (χ := χ') xa xb xc
  have hz1 : ∀ d, d ∈ Subgroup.zpowers (((a : G ⧸ N) * b * a * c) ^ 3) → d = 1 := fun d hd => by
    rw [s3, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hd; exact hd
  have br' : (b : G ⧸ N) * (a * b) = a * (b * a) := by
    have := (braid_quot (N := N) braid).symm
    simpa only [mul_assoc] using this
  have hs1 : (a : G ⧸ N) * b * a * c ≠ 1 := fun h => by
    rw [h, orderOf_one] at hord'; omega
  -- the relation of the ring
  have hrel : (a : G ⧸ N) * (a * b * a * c) ^ i * (y : G ⧸ N) =
      (a * b * a * c) ^ (j % 3).toNat * (a * b * a * (a * (a * b * a * c) ^ i)) := by
    have h1 := r.e1
    rw [r.e0] at h1
    have h2 : (a : G ⧸ N) * (a * b * a * c) ^ i * (y : G ⧸ N) =
        (a * b * a * c) ^ j * (a * b * a * (a * (a * b * a * c) ^ i)) := congrArg (QuotientGroup.mk (s := N)) h1
    rw [h2]
    congr 1
    have h4 : j = ((j % 3).toNat : ℤ) + 3 * (j / 3) := by omega
    have h5 : ((a : G ⧸ N) * b * a * c) ^ (3 * (j / 3)) = 1 := by
      rw [zpow_mul]; norm_cast; rw [s3, one_zpow]
    conv_lhs => rw [h4, zpow_add, h5, mul_one, zpow_natCast]
  have hy : (y : G ⧸ N) = a ∨ (y : G ⧸ N) = b := by
    rcases r.hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [Or.inl rfl, Or.inr rfl]
  have hi : i = 1 ∨ i = 2 := by have := r.h0; have := r.h1; omega
  have hj : (j % 3).toNat = 0 ∨ (j % 3).toNat = 1 ∨ (j % 3).toNat = 2 := by omega
  have swapD : Subgroup.closure {b * a * b, c} = Subgroup.closure {a * b * a, c} := by rw [braid]
  have h3' : (b * a) ^ 3 = 1 := by
    have h5 : b * a = (a * b)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
    rw [h5, inv_pow, h3, inv_one]
  have hgen' : Subgroup.closure {b, a, c} = ⊤ := by rw [Set.insert_comm]; exact hgen
  -- the overlap is trivial in the quotient
  have inv_u : ∀ x ∈ ({a, b, c} : Set G), ∀ u ∈ N, x * u = u⁻¹ * x := fun x hx u hu => by
    obtain ⟨n, rfl⟩ := hu
    have h1 : (x * (a * b * a * c) ^ 3 * x⁻¹) ^ n = x * ((a * b * a * c) ^ 3) ^ n * x⁻¹ := conj_zpow
    rw [hinv x hx, inv_zpow] at h1
    change x * ((a * b * a * c) ^ 3) ^ n = (((a * b * a * c) ^ 3) ^ n)⁻¹ * x
    rw [h1, inv_mul_cancel_right]
  rcases StraightThree.ring_words I'.a2 I'.b2 I'.c2 br' s3 hi hj hy hrel with
    (h | h | h | h) | h | h | h | h | h | h
  · exact StraightThree.cycle_family a b c ha hb hc hab hac hbc hgen h3 xa xb xc hND hv h s3
  · refine swap_graph (StraightThree.cycle_family b a c hb ha hc hab.symm hbc hac hgen' h3' xb xa xc
      (by rw [swapD]; exact hND) (by rw [swapD]; exact hv) h ?_)
    rw [← braid_quot braid]; exact s3
  · have h6 : a * c * a * c * a * (b * c * b)⁻¹ ∈ N := by
      refine (QuotientGroup.eq_one_iff (N := N) _).1 ?_
      have h7 : ((a * c * a * c * a : G) : G ⧸ N) = ((b * c * b : G) : G ⧸ N) := by
        have h8 : (a : G ⧸ N) * c * a * c * a = b * c * b := by simpa only [mul_assoc] using h
        exact h8
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h7, mul_inv_cancel]
    exact StraightThree.cycle_fortyeight a b c ha hb hc hab hac hbc hgen h3
      (inv_u a (by simp) _ h6) (inv_u c (by simp) _ h6) (inv_mul_cancel_right _ _).symm
  · have h6 : b * c * b * c * b * (a * c * a)⁻¹ ∈ N := by
      refine (QuotientGroup.eq_one_iff (N := N) _).1 ?_
      have h7 : ((b * c * b * c * b : G) : G ⧸ N) = ((a * c * a : G) : G ⧸ N) := by
        have h8 : (b : G ⧸ N) * c * b * c * b = a * c * a := by simpa only [mul_assoc] using h
        exact h8
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h7, mul_inv_cancel]
    exact swap_graph (StraightThree.cycle_fortyeight b a c hb ha hc hab.symm hbc hac hgen' h3'
      (inv_u b (by simp) _ h6) (inv_u c (by simp) _ h6) (inv_mul_cancel_right _ _).symm)
  · exact absurd (hz1 _ (g'.one _ g'.cD (by rw [mul_assoc (a : G ⧸ N) c a, h]; exact g'.cD))) I'.c1
  · exact absurd (hz1 _ (g'.one_b _ g'.cD (by rw [mul_assoc (b : G ⧸ N) c b, h]; exact g'.cD))) I'.c1
  · exact absurd (hz1 _ (g'.one _ g'.sD (by rw [h]; exact g'.sD))) hs1
  · exact absurd (hz1 _ (g'.one _ g'.sD (by rw [h]; exact Subgroup.inv_mem _ g'.sD))) hs1
  · exact absurd (hz1 _ (g'.one_b _ g'.sD (by rw [h]; exact Subgroup.inv_mem _ g'.sD))) hs1
  · exact absurd h I'.ab

/-- The theorem with the overlap given by its generator `(abac)^m`. There is no condition on `m`. -/
theorem hamilton_cycle_rot_all [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {m k : ℕ} (hm : orderOf (a * b * a * c) = m * k) (R : Rot a b c m) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h : m = 3 ∧ RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c)
  · obtain ⟨rfl, hRS⟩ := h
    exact hamilton_cycle_ring a b c ha hb hc hab hac hbc hgen h3 hm R hRS
  · exact hamilton_cycle_rot a b c ha hb hc hab hac hbc hgen h3 hm R fun h1 h2 => h ⟨h1, h2⟩

/-- **Theorem.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`. Let
`D = ⟨aba, c⟩`, and let `D ∩ aDa` consist of powers of `abac`. Then the Cayley graph has a Hamilton cycle.
There is no condition on the size of the overlap or on the orders of `ac`, `bc` and `abac`. -/
theorem hamilton_cycle_of_rotations [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hrot : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} →
      x ∈ Subgroup.zpowers (a * b * a * c)) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨m, hm⟩ := card_dvd I hrot
  exact hamilton_cycle_rot_all a b c ha hb hc hab hac hbc hgen h3 hm (Rot.of_card hm hrot rfl I)

end Straight
