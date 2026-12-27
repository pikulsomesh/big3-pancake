import OrderFive.Side
import OrderFive.Connected
import OrderFive.Checked.G24
import Explicit.Main

/-! **Theorem F** of `lovasz/order5/ORDER5.md`: `|ac| = |bc| = 5` and `⟨b, c⟩ ∩ a⟨b, c⟩a = 1` give a Hamilton cycle. -/

namespace OrderFive

universe u

open Tits HardCase Tiling OrderSix PathTheorem

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

/-- The case that the word number 15 (two points `xᵢ` on a pentagon) is not a power of `abac`. -/
theorem side (O : Ok a b c 5 5) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) (h15 : ¬ Holds a b c 15) : HC a b c := by
  classical
  by_contra hne
  have I := O.I
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have two : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun h h' => orderOf_eq_prime (by rwa [pow_two]) h'
  have ha := two I.a2 I.a1
  have hb := two I.b2 I.b1
  have hc := two I.c2 I.c1
  let cs := (triM 5 5 (by norm_num) le_rfl).toCoxeterSystem
  obtain ⟨π, hπ⟩ := exists_map (by norm_num) le_rfl cs I.a2 I.b2 I.c2 O.h3
    (by rw [← O.hm]; exact pow_orderOf_eq_one _) (by rw [← O.hl]; exact pow_orderOf_eq_one _)
  have S := ps_of hπ O X hgen hne L
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, L.braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, a_not O⟩
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) :=
    Finset.univ.filter fun p => p ∈ loopPoints a b c (Subgroup.closure {b, c})
  have hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}) := fun p => by simp [Z]
  have hne' : ¬ @HC G _ _ (fun a b => Classical.propDecidable (a = b)) a b c := by convert hne
  have hcut := fun (B : Finset (G ⧸ Subgroup.closure {b, c})) (_ : Disjoint B Z) h => cut5 S O X hgen hne' hZ H B h
  have hd := S.hd (by rw [O.hm])
  refine hne ?_
  by_cases h14 : Holds a b c 14
  · -- the points outside the loop are connected
    have pw1 : ∀ u' d d' x, ∀ n : ℤ, (u' = 1 ∨ u' = cs.simple 0) → d ∈ D cs → d' ∈ D cs → x ∈ F cs →
        π (1 * d * x * (u' * d')⁻¹) = turn a b c ^ n → ∃ k : ℤ, 1 * d * x * (u' * d')⁻¹ = tau cs ^ k :=
      fun u' d d' x n h1 h2 h3 h4 h5 => pwF hπ O X hgen hne (Or.inl rfl) h1 (fun _ _ => h15)
        (fun h _ => absurd h (okW hπ O).1.a1.symm) h2 h3 h4 h5
    have hF : LoopFX a b c (Subgroup.closure {b, c}) := by
      refine ⟨S.face_of pw1, S.edge_of pw1, fun g ⟨i, h⟩ h1 h2 x hx _ h4 => S.other_of (Or.inl rfl) pw1 h1 h2 hx ?_ h4⟩
      obtain ⟨d, hd, e⟩ := S.liftD h
      exact ⟨i, d, hd, by rw [one_mul, e]; simp⟩
    have HX := L.flatX rfl S.h2k S.hring hF hZ
    exact loop_connected_hamiltonian a b c ha hb hc I.ab I.ac I.bc hgen O.h3 hbip L.even hd S.h2k S.hring Z hZ
      (fun p hp => connected O h14 HX X hp) hcut
  · refine loop_sides_hamiltonian a b c ha hb hc I.ab I.ac I.bc hgen O.h3 hbip L.even hd S.hk
      (by rw [O.hm]; decide) S.h2k S.hring (S.loopF_of ?_) Z hZ hcut
    exact fun u u' d d' x n h1 h2 h3 h4 h5 h6 => pwF hπ O X hgen hne h1 h2 (fun _ _ => h15) (fun _ _ => h14) h3 h4 h5 h6

omit [Fintype G] [DecidableEq G] in
lemma ev_ew_swap (x : ℕ) : ev a b c (ew x) = ev b a c (dw x) := by rw [ev_ew, ev_dw]

/-- If the word number 15 is a power of `abac`, then `a` and `b` can be exchanged. -/
theorem swap (O : Ok a b c 5 5) (X : Odd3 χ a b c) (h15 : Holds a b c 15) : Ok b a c 5 5 := by
  have hR := invRel_spec O.I h15.choose_spec
  have I' := swap_invs O.I
  have h3 : (b * a) ^ 3 = 1 := by
    have : (b * a) ^ 3 = ((a * b) ^ 3)⁻¹ := by
      rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left O.I.a2, inv_eq_of_mul_eq_one_left O.I.b2]
    rw [this, O.h3, inv_one]
  refine ⟨I', h3, O.hm, O.hl, ?_⟩
  intro x hx hy
  by_contra h1
  obtain ⟨i, hi, rfl⟩ := exists_dw I' (by rw [O.hl]; norm_num) hx
  obtain ⟨j, hj, h2⟩ := exists_dw I' (by rw [O.hl]; norm_num) (Subgroup.inv_mem _ hy)
  rw [O.hl] at hi hj
  have h0 : ev b a c (dw 0) = 1 := by simp [ev_dw]
  have X' : Odd3 χ b a c := ⟨X.xb, X.xa, X.xc⟩
  have hrel : ev a b c (ow i j) = 1 := by
    rw [ow, ev_cons, ev_append, ev_cons, ev_ew_swap, ev_ew_swap, h2]
    simp only [let1]
    group
  refine runW_spec O hR swap_ok (mem_listO ?_ hi ?_ hj ?_) hrel
  · rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd h0 h1
    · exact h
  · rcases Nat.eq_zero_or_pos j with rfl | h
    · refine absurd ?_ h1
      rw [h0, eq_comm, inv_eq_one] at h2
      have e : ev b a c (dw i) = b⁻¹ * (b * ev b a c (dw i) * b) * b⁻¹ := by group
      rw [e, h2, mul_one, inv_eq_of_mul_eq_one_left O.I.b2, O.I.b2]
    · exact h
  · have := congrArg χ hrel
    rw [ow, ev_cons, ev_append, ev_cons, ev_ew_swap, ev_ew_swap] at this
    simp only [let1, map_mul, X.xb, X'.dw, map_one] at this
    apply neg_pow_even
    rw [pow_add]
    simpa using this

/-- If the word number 15 is a power of `abac` for `a, b, c` and for `b, a, c`, the group is one of the finite groups. -/
theorem both (O : Ok a b c 5 5) (hgen : Subgroup.closure {a, b, c} = ⊤) (O' : Ok b a c 5 5) (h : Holds a b c 15)
    (h' : Holds b a c 15) : HC a b c := by
  have h1 := invRel_spec O.I h.choose_spec
  have h2 := invRel_spec O'.I h'.choose_spec
  refine cycle_24 O hgen fun w hw => ?_
  simp only [R24, List.mem_cons, List.not_mem_nil, or_false] at hw
  have e1 := h1 _ (List.mem_cons_self ..)
  have e2 := h1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have e3 := h2 _ (List.mem_cons_self ..)
  have e4 := h2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [places, List.getD_cons_succ, List.getD_cons_zero, List.cons_append, List.nil_append, ev_cons, ev_nil,
    let0, let1, let2, mul_one] at e1 e2 e3 e4
  rcases hw with rfl | rfl | rfl | rfl <;> simp only [ev_cons, ev_nil, let0, let1, let2, mul_one]
  exacts [e4, e3, e2, e1]

/-- **Theorem F**: a Hamilton cycle if `(ab)³ = 1`, `|ac| = |bc| = 5` and `⟨b, c⟩ ∩ a⟨b, c⟩a = 1`. -/
theorem hamilton_cycle_of_orders_5_5 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : orderOf (a * c) = 5) (hm : orderOf (b * c) = 5)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := invs_of_order ha hb hc hab hac hbc
  have O : Ok a b c 5 5 := ⟨I, h3, hl, hm, hfree⟩
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  have c1 : Nat.card (Subgroup.closure {b, c}) = 10 := by rw [card_dihedral I, hm]
  have c2 : Nat.card (Subgroup.closure {a, c}) = 10 := by rw [card_dihedral (swap_invs I), hl]
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {a, c})
  rw [c1] at h1
  rw [c2] at h2
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hv
  swap
  · refine hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_
    rw [h1, hm]; simpa using hv
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  by_cases h15 : Holds a b c 15
  swap
  · exact side O L hgen hbip h15
  have O' := swap O X h15
  by_cases h15' : Holds b a c 15
  · exact both O hgen O' h15 h15'
  have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  rw [hs] at hgen hbip ⊢
  have L' : Loop b a c χ := ⟨⟨O'.I, L.braid.symm, hgen, L.xb, L.xa, L.xc⟩, by
    rwa [show Nat.card (G ⧸ Subgroup.closure {a, c}) = Nat.card (G ⧸ Subgroup.closure {b, c}) by omega]⟩
  exact side O' L' hgen hbip h15'

end OrderFive

#print axioms OrderFive.hamilton_cycle_of_orders_5_5
