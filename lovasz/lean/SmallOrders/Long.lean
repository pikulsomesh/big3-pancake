import SmallOrders.Conn

/-! A Hamilton cycle by the loop `(abac)ᵏ` when `|ac|` is large (or anything else).

This is the proof of Theorem R in `NoShort/TheoremR.lean`, with one change. There `m` is odd and the faces of
the loop show that the points outside the loop fall into at most two components with an even number of points
each. That argument needs relations longer than `|ac|`. Here expansion shows that there is one component. So
the parity of `m` does not matter, and the bound for the relations does not depend on `|ac|`. -/

open Finset
open Classical

namespace SmallOrders

open NoShort

universe u

variable {m l N : ℕ} {G : Type u} [Group G] [Fintype G] {f : Tri m l →* G}

theorem hamilton_long [DecidableEq G] (hm : 5 ≤ m) (hl : 4 ≤ l) (hN : 128 * m + 16 ≤ N)
    (hS : NoShortRel f (ta m l) (tb m l) (tc m l) N) (hf : Function.Surjective f) {ε : ℝ} (hε : 0 < ε)
    (hE : ∀ χ : G →* ℤˣ, χ (f (ta m l)) = -1 → χ (f (tb m l)) = -1 → χ (f (tc m l)) = -1 →
      Exp (f (ta m l)) (DD f (tb m l) (tc m l)) ε)
    {J : ℕ} (hJ : 32 * (m : ℝ) ^ 2 < ε * J) (hJN : 4 * J + 12 ≤ N) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({f (ta m l), f (tb m l), f (tc m l)} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
  obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
  have E := tri_geo d (show 3 ≤ m by omega) hl
  have hm0 : 0 < m := by omega
  have H := E.pts hS hf (by omega)
  have ho : ∀ x : G, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun x h1 h2 =>
    orderOf_eq_prime (by rw [pow_two, h1]) h2
  obtain ⟨n1, n2, -, -, -, -⟩ := b_ne d hm hl
  have hc0 : tc m l ≠ 1 := fun h => E.bc_c 0 (by rw [h]; simp)
  have hb1 : f (tb m l) ≠ 1 := fun h1 => n1 (inj_D hS bD (Subgroup.one_mem _) (by rw [h1, map_one]))
  have hc1 : f (tc m l) ≠ 1 := fun h1 => hc0 (inj_D hS cD (Subgroup.one_mem _) (by rw [h1, map_one]))
  have hbc : f (tb m l) ≠ f (tc m l) := fun h1 => n2 (inj_D hS bD cD h1)
  have ha1 : f (ta m l) ≠ 1 := fun h1 => H.a_notMem (by rw [h1]; exact Subgroup.one_mem _)
  have hab : f (ta m l) ≠ f (tb m l) := fun h1 => H.a_notMem (by rw [h1]; exact f_mem f bD)
  have hac : f (ta m l) ≠ f (tc m l) := fun h1 => H.a_notMem (by rw [h1]; exact f_mem f cD)
  have I : TheoremD.Invs (f (ta m l)) (f (tb m l)) (f (tc m l)) :=
    ⟨H.a2, H.b2, H.c2, ha1, hb1, hc1, hab, hac, hbc⟩
  have oa := ho _ H.a2 ha1; have ob := ho _ H.b2 hb1; have oc := ho _ H.c2 hc1
  have h3 : (f (ta m l) * f (tb m l)) ^ 3 = 1 := by rw [← map_mul, ← map_pow, E.ab3, map_one]
  by_cases hv : Even (Nat.card (G ⧸ DD f (tb m l) (tc m l)))
  swap
  · exact HardCase.cycle_of_odd I oa ob oc H.gen h3 hv
  by_cases hbip : (SimpleGraph.mulCayley ({f (ta m l), f (tb m l), f (tc m l)} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite _ _ _ oa ob oc hab hac hbc H.gen h3 hbip
  obtain ⟨χ, L⟩ := HardCase.exists_loop oa ob oc hab hac hbc H.gen h3 hbip hv
  have Q : NoShort.Quot m l N f χ := ⟨hm, hl, by omega, hS, hf, fun g => by
    have s : ∀ i, sgn m l (PresentedGroup.of i) = -1 := sgn_gen
    induction g using tri_induction with
    | ha => rw [L.xa]; exact (s 0).symm
    | hb => rw [L.xb]; exact (s 1).symm
    | hc => rw [L.xc]; exact (s 2).symm
    | h1 => simp
    | hmul x y hx hy => rw [map_mul, map_mul, map_mul, hx, hy]⟩
  -- orders
  have hom : orderOf (f (tb m l) * f (tc m l)) = m := by
    have h1 : ∀ i, (f (tb m l) * f (tc m l)) ^ i = 1 → m ∣ i := fun i h => by
      rw [← map_mul, ← map_pow] at h
      exact E.bc_ord i (inj_D hS (Subgroup.pow_mem _ (Subgroup.mul_mem _ bD cD) i) (Subgroup.one_mem _)
        (by rw [h, map_one]))
    exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (by rw [← map_mul, ← map_pow, E.bcm, map_one]))
      (h1 _ (pow_orderOf_eq_one _))
  have hD : Nat.card (DD f (tb m l) (tc m l)) = 2 * m := by
    rw [PathTheorem.card_dihedral I, hom]
  have hdeg := (E.degree hS hf hm0 (by omega)).2
  have hring := Q.ring H
  let Z : Finset (G ⧸ DD f (tb m l) (tc m l)) := univ.filter fun p =>
    p ∈ HardCase.loopPoints (f (ta m l)) (f (tb m l)) (f (tc m l)) (DD f (tb m l) (tc m l))
  have hZ : ∀ p, p ∈ Z ↔ p ∈ HardCase.loopPoints (f (ta m l)) (f (tb m l)) (f (tc m l))
      (DD f (tb m l) (tc m l)) := fun p => by simp [Z]
  -- a triple with a point outside the loop has at most one point on it
  have hone : ∀ g, ∀ p ∈ HardCase.tri (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) g, p ∉ Z →
      ((HardCase.tri (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) g).filter (· ∈ Z)).card ≤ 1 := by
    intro g p hp hpZ
    by_contra h
    push Not at h
    obtain ⟨q, hq, r, hr, hqr⟩ := one_lt_card.1 h
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨i, hi⟩ := hring g ⟨q, hq1, r, hr1, hqr, (hZ q).1 hq2, (hZ r).1 hr2⟩
    have h4 := HardCase.tri_of_mem H (g := HardCase.turn (f (ta m l)) (f (tb m l)) (f (tc m l)) ^ i) hi
    rw [mul_inv_cancel_left] at h4
    rw [h4] at hp
    apply hpZ
    rw [hZ]
    simp only [HardCase.tri, mem_insert, mem_singleton] at hp
    rw [Quot.mem_loop]
    rw [Quot.turn_eq] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨i, 1, Or.inl rfl, by rw [map_one, mul_one, zpow_natCast]⟩
    · exact ⟨i, ta m l, Or.inr rfl, by rw [zpow_natCast]⟩
    · refine ⟨(i + 1 : ℕ), 1, Or.inl rfl, ?_⟩
      rw [map_one, mul_one, zpow_natCast, pow_succ, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
      have h5 := tau_next (tau m l ^ i)
      have h6 := f_mem f h5
      rw [map_mul, map_inv] at h6
      exact (QuotientGroup.eq.2 h6).symm
  have hd : 6 ≤ (HardCase.nbrs (f (ta m l)) (DD f (tb m l) (tc m l))).ncard := by rw [hdeg, hD]; omega
  obtain ⟨HP, hZe, hZ4, hZ1⟩ := HardCase.loop_setup L rfl hd Q.two_k (fun g hg => by
    obtain ⟨i, hi⟩ := hring g hg
    refine ⟨i, ?_⟩
    have h := HardCase.tri_of_mem H (g := HardCase.turn (f (ta m l)) (f (tb m l)) (f (tc m l)) ^ i) hi
    rw [mul_inv_cancel_left] at h
    exact h) hZ
  -- the points outside the loop are connected
  have hcon : (HardCase.outGraph (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z).Preconnected := by
    intro x y
    let X : Finset (G ⧸ DD f (tb m l) (tc m l)) := univ.filter fun p => ∃ h : p ∉ Z,
      (HardCase.outGraph (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z).Reachable x ⟨p, h⟩
    have hX : Closed (f (ta m l)) (DD f (tb m l) (tc m l)) Z X := by
      constructor
      · rw [disjoint_left]; intro p hp
        exact (mem_filter.1 hp).2.1
      · intro g hg
        by_cases hgZ : ((g * f (ta m l) : G) : G ⧸ DD f (tb m l) (tc m l)) ∈ Z
        · exact Or.inr hgZ
        · left
          obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
          refine mem_filter.2 ⟨mem_univ _, hgZ, h2.trans (SimpleGraph.Adj.reachable ?_)⟩
          exact ⟨fun h => H.ne1 g (congrArg Subtype.val h), g, by simp [HardCase.tri], by simp [HardCase.tri]⟩
    have hx : x.1 ∈ X := mem_filter.2 ⟨mem_univ _, x.2, SimpleGraph.Reachable.refl _⟩
    have h1 := connected Q H hε (hE χ L.xa L.xb L.xc) (J := J) (by rw [hD]; push_cast; nlinarith) (by omega) Z hZ X hX ⟨_, hx⟩
    have h2 : y.1 ∈ X := by rw [h1]; exact mem_compl.2 y.2
    exact (mem_filter.1 h2).2.2
  have hcc : ∀ C C' : (HardCase.outGraph (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z).ConnectedComponent,
      C = C' := by
    intro C C'
    induction C using SimpleGraph.ConnectedComponent.ind
    induction C' using SimpleGraph.ConnectedComponent.ind
    exact SimpleGraph.ConnectedComponent.sound (hcon _ _)
  have hfew : Nat.card (HardCase.outGraph (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z).ConnectedComponent <
      (HardCase.nbrs (f (ta m l)) (DD f (tb m l) (tc m l))).ncard := by
    have : Subsingleton (HardCase.outGraph (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z).ConnectedComponent :=
      ⟨hcc⟩
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  have heven : ∀ C : (HardCase.outGraph (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z).ConnectedComponent,
      Even C.supp.ncard := by
    intro C
    have h1 : C.supp = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 (hcc _ _)
    rw [h1, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [Nat.card_eq_fintype_card] at hv
    exact (Nat.even_sub (card_le_univ Z)).2 (iff_of_true (by convert hv) hZe)
  have hZ2 : ∀ B : Finset (G ⧸ DD f (tb m l) (tc m l)), Disjoint B Z →
      (∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧
        (HardCase.outGraph (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z).Reachable x y) →
      HardCase.Z2 (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z B := by
    -- (Z2)
    intro S hSZ ⟨x, y, hx, hy, hxy⟩
    have hne : (fl (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z S).Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      have key : ∀ u v : {p // p ∉ Z}, (HardCase.outGraph (f (ta m l)) (f (tb m l))
          (DD f (tb m l) (tc m l)) Z).Reachable u v → u.1 ∈ S → v.1 ∈ S := by
        rintro u v ⟨w⟩
        induction w with
        | nil => exact id
        | @cons u v w' h _ ih =>
          intro hu
          refine ih ?_
          obtain ⟨-, g, h1, h2⟩ := h
          by_contra h3
          have : g ∈ fl (f (ta m l)) (f (tb m l)) (DD f (tb m l) (tc m l)) Z S :=
            mem_fl.2 ⟨⟨_, h1, hu⟩, _, h2, h3, v.2⟩
          rw [h0] at this; exact notMem_empty _ this
      exact hy (key x y hxy hx)
    have hZ2 := few_crossing H (Subgroup.zpowers (f (tau m l))) Z ?_ ?_ (64 * m) ?_ ?_ S hSZ hne
    · unfold HardCase.Z2
      refine hZ2.trans (le_of_eq ?_)
      unfold fl; congr
    · rintro _ ⟨i, rfl⟩ p
      have key : ∀ (i : ℤ) p, p ∈ Z → f (tau m l) ^ i • p ∈ Z := by
        intro i p hp
        rw [hZ, Quot.mem_loop] at hp ⊢
        obtain ⟨j, s, hs, rfl⟩ := hp
        exact ⟨i + j, s, hs, by rw [zpow_add, mul_assoc]; rfl⟩
      refine ⟨fun h => ?_, key i p⟩
      have := key (-i) _ h
      rwa [zpow_neg, inv_smul_smul] at this
    · have h1 : Z.card = 2 * orderOf (f (tau m l)) := by
        have := Q.two_k
        rw [Quot.turn_eq] at this
        rw [← this, ← Set.ncard_coe_finset]; congr 1; ext p; simp [hZ]
      rw [h1, Nat.card_zpowers]
    · intro S hS' hSne hk
      have h1 := fl_edges H hS' hone
      have h2 := E.edges_le' hS hf hm0 (by omega) S hSne (by omega)
      obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := card_pos.2 hSne; omega⟩
      rw [hD] at h1 ⊢
      rw [hn] at h1 h2
      have h3 : (n + 1) * (3 * (2 * m)) = n * (6 * m) + 6 * m := by ring
      have h4 : n * 24 ≤ n * (6 * m) := Nat.mul_le_mul_left n (by omega)
      omega
    · intro S h1 h2
      refine lt_of_lt_of_le ?_ (E.large_cut hS hf hm0 (k := 64 * m) (by omega) (by omega) S h1 h2)
      rw [hD]
      clear_value Z
      clear * - hm
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show 3 * (2 * (5 + z)) - 12 = 18 + 6 * z by omega]
      nlinarith [Nat.zero_le (z * z)]
  obtain ⟨S, hS1, hcard⟩ := HardCase.theoremLplus HP hd hv hZe hZ4 hZ1 hfew heven hZ2
  have hZc : (Z : Set (G ⧸ DD f (tb m l) (tc m l))) =
      HardCase.loopPoints (f (ta m l)) (f (tb m l)) (f (tc m l)) _ := by
    ext p; simp [hZ]
  rw [hZc] at hS1
  rw [← Set.ncard_coe_finset Z, hZc] at hcard
  exact L.hamiltonian (L.one_cycle_of_distinct Q.two_k) S hS1 hcard

end SmallOrders
