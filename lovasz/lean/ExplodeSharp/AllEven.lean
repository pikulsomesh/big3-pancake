import ExplodeSharp.Main
import Order4.Main
import GirthOther.GirthFour

/-! Every even order of `bc` without overlap (`EXPLODE_SHARP.md`, section 9): order 2 is girth 4, order
4 is `ORDER4.md`, and from 6 on one point is exploded. -/

namespace ExplodeSharp

universe u

open SimpleGraph

/-- If `b` and `c` commute and `a` is not in `⟨b, c⟩`, the graph has girth 4, so a Hamilton cycle. -/
theorem hamilton_cycle_of_order_two {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h2 : orderOf (b * c) = 2)
    (haD : a ∉ Subgroup.closure {b, c}) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← pow_two, ← hx, pow_orderOf_eq_one], fun h1 => by rw [h1, orderOf_one] at hx; omega⟩
  obtain ⟨aa, a1⟩ := sq a ha
  obtain ⟨bb, b1⟩ := sq b hb
  obtain ⟨cc, c1⟩ := sq c hc
  obtain ⟨bcbc, -⟩ := sq _ h2
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  set X := mulCayley ({a, b, c} : Set G) with hX
  have hS : ∀ s ∈ ({a, b, c} : Set G), s * s = 1 ∧ s ≠ 1 := by
    rintro s (rfl | rfl | rfl)
    exacts [⟨aa, a1⟩, ⟨bb, b1⟩, ⟨cc, c1⟩]
  have hadj : ∀ x y, X.Adj x y ↔ ∃ s ∈ ({a, b, c} : Set G), y = x * s := by
    intro x y
    rw [hX, mulCayley_adj']
    constructor
    · rintro ⟨-, s, hs, h | h⟩
      · exact ⟨s, hs, h.symm⟩
      · refine ⟨s, hs, ?_⟩
        rw [h, mul_assoc, (hS s hs).1, mul_one]
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun h => (hS s hs).2 (by simpa using h), s, hs, Or.inl rfl⟩
  -- connected
  have hr : ∀ g ∈ Subgroup.closure ({a, b, c} : Set G), ∀ x, X.Reachable x (x * g) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact fun x => ((hadj _ _).2 ⟨s, hs, rfl⟩).reachable
    | one => intro x; rw [mul_one]
    | mul g h _ _ h1 h2 => intro x; rw [← mul_assoc]; exact (h1 x).trans (h2 _)
    | inv g _ h => intro x; have := (h (x * g⁻¹)).symm; rwa [inv_mul_cancel_right] at this
  have hconn : X.Connected := by
    refine ⟨fun x y => ?_⟩
    have := hr (x⁻¹ * y) (by rw [hgen]; trivial) x
    rwa [mul_inv_cancel_left] at this
  -- cubic
  have hcub : ∀ v, (X.neighborSet v).ncard = 3 := by
    intro v
    have h1 : X.neighborSet v = (fun s => v * s) '' ({a, b, c} : Set G) := by
      ext y
      rw [mem_neighborSet, hadj]
      exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩⟩
    rw [h1, Set.ncard_image_of_injective _ (mul_right_injective v)]
    exact Set.ncard_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  -- symmetric
  have htr : ∀ u v, ∃ φ : X ≃g X, φ u = v := by
    intro u v
    refine ⟨⟨Equiv.mulLeft (v * u⁻¹), ?_⟩, ?_⟩
    · intro x y
      rw [hadj, hadj]
      simp only [Equiv.coe_mulLeft, mul_assoc, mul_right_inj]
    · change v * u⁻¹ * u = v
      rw [inv_mul_cancel_right]
  -- no triangle
  have htri : ∀ s ∈ ({a, b, c} : Set G), ∀ t ∈ ({a, b, c} : Set G), s * t ∉ ({a, b, c} : Set G) := by
    have hl : ∀ x y z : G, y * y = 1 → x * y = z → x = z * y := fun x y z h h' => by
      rw [← h', mul_assoc, h, mul_one]
    have hl' : ∀ x y z : G, x * x = 1 → x * y = z → y = x * z := fun x y z h h' => by
      rw [← h', ← mul_assoc, h, one_mul]
    have hD : ∀ {x y : G}, x ∈ Subgroup.closure ({b, c} : Set G) →
        y ∈ Subgroup.closure ({b, c} : Set G) → x * y ∈ Subgroup.closure ({b, c} : Set G) :=
      fun hx hy => Subgroup.mul_mem _ hx hy
    rintro s (rfl | rfl | rfl) t (rfl | rfl | rfl) (h | h | h)
    all_goals
      first
      | exact a1 (by simpa [aa, bb, cc] using h)
      | exact b1 (by simpa [aa, bb, cc] using h)
      | exact c1 (by simpa [aa, bb, cc] using h)
      | exact a1 (by simpa [aa, bb, cc] using h.symm)
      | exact b1 (by simpa [aa, bb, cc] using h.symm)
      | exact c1 (by simpa [aa, bb, cc] using h.symm)
      | exact haD (h ▸ hD hbD hcD)
      | exact haD (h ▸ hD hcD hbD)
      | (refine haD ?_; rw [hl _ _ _ bb h]; exact hD hcD hbD)
      | (refine haD ?_; rw [hl _ _ _ cc h]; exact hD hbD hcD)
      | (refine haD ?_; rw [hl' _ _ _ bb h]; exact hD hbD hcD)
      | (refine haD ?_; rw [hl' _ _ _ cc h]; exact hD hcD hbD)
  -- the square `1, b, bc, c`
  have hcom : b * c = c * b := by
    have h1 : b * c * (b * c) = 1 := bcbc
    calc b * c = (b * c)⁻¹ := (inv_eq_of_mul_eq_one_left h1).symm
      _ = c * b := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left bb, inv_eq_of_mul_eq_one_left cc]
  have e1 : X.Adj 1 b := (hadj _ _).2 ⟨b, by simp, by simp⟩
  have e2 : X.Adj b (b * c) := (hadj _ _).2 ⟨c, by simp, rfl⟩
  have e3 : X.Adj (b * c) c := (hadj _ _).2 ⟨b, by simp, by rw [hcom, mul_assoc, bb, mul_one]⟩
  have e4 : X.Adj c 1 := (hadj _ _).2 ⟨c, by simp, cc.symm⟩
  have hbc1 : b * c ≠ 1 := fun h => hbc (by
    rw [← mul_one b, ← cc, ← mul_assoc, h, one_mul])
  have hcyc : (Walk.cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    refine ⟨?_, ?_⟩
    · simp [hbc, c1, b1, hbc1]
    · simp [Ne.symm b1, Ne.symm c1, b1, hbc, c1, Ne.symm hbc1]
  have hg4 : X.girth ≤ 4 := hcyc.girth_le_length
  obtain ⟨v, w, hw, hl⟩ := exists_girth_eq_length.2 (show ¬ X.IsAcyclic from fun h => h _ hcyc)
  have hg3 : X.girth ≠ 3 := by
    intro h3
    rw [hl] at h3
    obtain ⟨s, hs, h5⟩ := (hadj _ _).1 (w.adj_getVert_succ (i := 0) (by omega))
    obtain ⟨t, ht, h6⟩ := (hadj _ _).1 (w.adj_getVert_succ (i := 1) (by omega))
    obtain ⟨r, hr, h7⟩ := (hadj _ _).1 (w.adj_getVert_succ (i := 2) (by omega)).symm
    have h8 : w.getVert 3 = v := by rw [← h3, Walk.getVert_length]
    simp only [zero_add, Nat.reduceAdd, Walk.getVert_zero] at h5 h6 h7
    rw [h8] at h7
    refine htri s hs t ht ?_
    have h9 : v * (s * t) = v * r := by rw [← mul_assoc, ← h5, ← h6, h7]
    rwa [mul_left_cancel h9]
  have h3 := hw.three_le_length
  have hham := GirthOther.hamiltonian_of_girth_four hconn hcub htr (by omega)
  refine hham fun h => ?_
  have h10 : Fintype.card G ≤ 1 := h.le
  exact b1 (Fintype.card_le_one_iff.1 h10 b 1)

/-- **Every even order.** If `(ab)³ = 1`, `⟨b, c⟩ ∩ a⟨b, c⟩a = 1` and `|bc|` is even, there is a
Hamilton cycle. There is no condition on `|ac|`. -/
theorem hamilton_cycle_of_free_even_all {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : Even (orderOf (b * c))) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨j, hj⟩ := hm
  have h0 := orderOf_pos (b * c)
  rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with h | h | h
  · refine hamilton_cycle_of_order_two a b c ha hb hc hab hac hbc hgen (by omega) fun haD => ?_
    have aa : a * a = 1 := by rw [← pow_two, ← ha, pow_orderOf_eq_one]
    have h1 := hfree a haD (by rw [aa, one_mul]; exact haD)
    rw [h1, orderOf_one] at ha; omega
  · exact Order4.hamilton_cycle_of_order4 a b c ha hb hc hab hac hbc hgen h3 (Or.inr (by omega))
  · exact hamilton_cycle_of_free_even a b c ha hb hc hab hac hbc hgen h3 hfree ⟨j, hj⟩ (by omega)

end ExplodeSharp
