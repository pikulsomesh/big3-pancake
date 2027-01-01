import FewOuter.Main

/-! Switching a tree of hexagons in a 2-factor does not change where the `c`-edges are left out. With the
tree for a reflection `r` in `D ∩ aDa` that commutes with `a` and `b` modulo rotations, this gives a Hamilton
cycle that leaves out the `c`-edges exactly on `D`. -/

namespace EvenHalf

open Finset HardCase PathTheorem CoreLoop Explode EvenOverlap
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `CoreLoop.one_cycle_of_tree`, with the places of `c`. -/
theorem one_cycle_of_tree {V : Type*} {v : G → V} {S : Finset G} [Fintype G] [Fintype V] (H : Hex a b D)
    (I : Invs a b c) {col₀ : G → G} (h0 : Valid a b c col₀) (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ (fac a b c col₀).Reachable x y)
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col₀ x = a)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col, Valid a b c col ∧ (∀ x, (fac a b c col).Reachable 1 x) ∧ ∀ x, col x = c ↔ col₀ x = c := by
  have hne : Nonempty V := ⟨v 1⟩
  have key : ∀ T : Finset G, T ⊆ S → ∃ col, Sw a b c col₀ T col ∧ ∀ x, col x = c ↔ col₀ x = c := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨col₀, ⟨h0, fun _ _ h => h, by simp, fun _ => Or.inl rfl⟩, fun _ => Iff.rfl⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col, h', hcol⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have heS := hT (Finset.mem_insert_self _ _)
      obtain ⟨f, hf⟩ := h.free hS (fun e' => if e' = e then 1 else 0)
        (fun e' => if e' = e then 2 else 0)
      have h3 := hf e heS
      simp only [ite_true] at h3
      have hfT : ∀ e' ∈ T, f (v e') = f (v (e' * a)) ∧ f (v e') = f (v (e' * b * a)) := by
        intro e' he'
        have h4 := hf e' (hT (Finset.mem_insert_of_mem he'))
        have hne : e' ≠ e := fun h => he (h ▸ he')
        simp only [hne, ite_false] at h4
        exact ⟨(sub_eq_zero.1 h4.1).symm, (sub_eq_zero.1 h4.2).symm⟩
      obtain ⟨col', h4, h5, h6⟩ := h'.insert_col H I h0 e (hfree e heS) (fun x => f (v x))
        ⟨fun x y hxy => congrArg f ((hv x y).2 hxy), hfT⟩
        (by intro h; linarith [h3.1, h3.2]) (by intro h; linarith [h3.1, h3.2])
        (by intro h; linarith [h3.1, h3.2])
      refine ⟨col', h4, fun x => ?_⟩
      by_cases hx : x ∈ hexagon a b e
      · rw [h5 x hx, hfree e heS x hx]
        exact ⟨fun h => absurd h I.bc, fun h => absurd h I.ac⟩
      · rw [h6 x hx, hcol]
  obtain ⟨col, hG, hcol⟩ := key S subset_rfl
  obtain ⟨Q, hQ⟩ := exists_relV hsurj fun x y hxy => hG.keep x y ((hv x y).1 hxy)
  exact ⟨col, hG.valid, fun x => (hQ _ _).1 (h Q (fun e he =>
    ⟨(hQ _ _).2 (hG.rT e he).1, (hQ _ _).2 (hG.rT e he).2⟩) _ _), hcol⟩

/-- A reflection in `D ∩ aDa` that commutes with `a` and `b` modulo rotations. -/
theorem exists_col [Fintype G] {χ : G →* ℤˣ} (H : Pts a b c D) (I : Invs a b c) (xb : χ b = -1)
    (xc : χ c = -1) {n : ℤ} (R : Ref a b c D n) (hv : Even (Nat.card (G ⧸ D)))
    (hd : 177031 ≤ (nbrs a D).ncard) :
    ∃ col, Valid a b c col ∧ (∀ x, (fac a b c col).Reachable 1 x) ∧ ∀ x, col x = c ↔ x ∈ D := by
  have hv' : (nbrs a D).ncard + 211 ≤ Nat.card (G ⧸ D) := by
    have h0 := H.D_eq
    subst h0
    have h1 := FewOuter.points_le_refl I n ((R.ref n).2 (by rw [sub_self]; exact dvd_zero _))
      fun i hi => (even_two_mul n).trans_dvd ((R.rot i).1 hi)
    have h2 := FewOuter.nbrs_add_far (a := a) (D := Subgroup.closure {b, c})
    by_contra h
    have h4 : FewOuter.far a (Subgroup.closure {b, c}) ≤ 210 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (le_refl (FewOuter.far a (Subgroup.closure {b, c}))))
      (Nat.add_le_add_right h4 1)
    omega
  have hn := R.degree H
  obtain ⟨S, hS, hcard⟩ := EvenAll.exists_tree_central H I R xb xc hn (by omega) hv (by omega)
  obtain ⟨col, h1, h2, h3⟩ := one_cycle_of_tree H.toHex I (ex_valid H) (v := cy a b c D)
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

end EvenHalf
