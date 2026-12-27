import CReflect.OddPart

/-! Hamilton cycles from a walk that leaves an odd number of cycles and a forest of hexagons. -/

namespace CReflect

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Finset

universe u

variable {G : Type u} [Group G] {a b c : G} {n r : ℕ} {x : ℕ → G}

open Classical in
/-- The walk `a x₀ ⋯ a x_{r-1}` visits `r` different points, ends in the normal subgroup `⟨(bc)ⁿ⟩`
and leaves an odd number of cycles at its points. A forest of triples that joins everything after
the points of the walk are contracted to one point gives a Hamilton cycle. -/
theorem hamilton_of_forest [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (haD : a ∉ Subgroup.closure {b, c})
    (W : Closes a b c n r x) {κ : ℤ} (hw : walk a x r = ((b * c) ^ n) ^ κ)
    (hodd : Odd (left b c n r x κ)) (hr : 0 < r)
    (hrv : r < Nat.card (G ⧸ Subgroup.closure {b, c})) {S : Finset G}
    (hS : JoinsAll a b (walkPoints a (Subgroup.closure {b, c}) r x :
      Set (G ⧸ Subgroup.closure {b, c})) S)
    (hcard : 2 * S.card + r = Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  obtain ⟨n', O, hle, hsame⟩ := odd_part W I braid xb xc hw hodd
  have hn := W.pos
  replace W := W.coreWalk
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have H : Pts a b c D := ⟨⟨I.a2, I.b2, braid, hbD⟩, I.c2, rfl, hgen, haD⟩
  have h0 := W.valid I hbD hcD
  have hZ := W.card_points
  set Z := walkPoints a D r x with hZdef
  have hiff := (W.cycles I hbD hcD braid xb xc hn hr xa rfl).1
  let v : G → {p // p ∉ Z} ⊕ Unit := fun y => vtx Z () (y : G ⧸ D)
  have hv1 : ∀ (y : G) (h : (y : G ⧸ D) ∉ Z), v y = Sum.inl ⟨y, h⟩ := fun y h => vtx_inl.2 rfl
  have hv2 : ∀ (y : G), (y : G ⧸ D) ∈ Z → v y = Sum.inr () := fun y h => vtx_inr.2 ⟨h, rfl⟩
  have hvp : ∀ y y' : G, (y : G ⧸ D) = y' → v y = v y' := fun y y' h => by simp only [v, h]
  have hsurj : Function.Surjective v := by
    rintro (⟨p, hp⟩ | ⟨⟩)
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨y, hv1 y hp⟩
    · exact ⟨1, hv2 1 (mem_walkPoints.2 ⟨0, hr, rfl⟩)⟩
  have hcardV : Fintype.card ({p // p ∉ Z} ⊕ Unit) + r = Nat.card (G ⧸ D) + 1 := by
    have := card_le_univ Z
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype_compl, Fintype.card_coe,
      Nat.card_eq_fintype_card]
    omega
  have hcardS : 2 * S.card + 1 ≤ Fintype.card ({p // p ∉ Z} ⊕ Unit) := by omega
  have hJ : JoinsV a b v S := by
    intro R hR p q
    obtain ⟨y, rfl⟩ := hsurj p
    obtain ⟨y', rfl⟩ := hsurj q
    refine hS (R.comap fun p => vtx Z () p) ⟨fun p hp q hq => ?_, hR⟩ (y : G ⧸ D) y'
    show R (vtx Z () p) (vtx Z () q)
    rw [vtx_inr.2 ⟨hp, rfl⟩, vtx_inr.2 ⟨hq, rfl⟩]
  have hvb : ∀ y, v (y * b) = v y := fun y => hvp _ _ (H.pb y)
  obtain ⟨p, hp⟩ : ∃ p, p ∉ Z := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (fun p _ => hcon p : (univ : Finset (G ⧸ D)) ⊆ Z)
    rw [card_univ, ← Nat.card_eq_fintype_card] at this
    omega
  obtain ⟨e, he, y, hy, hyv⟩ := exists_touch hJ (w := Sum.inr ()) (w' := Sum.inl ⟨p, hp⟩) (by simp)
  obtain ⟨S', hyS, hS'c, hJ', -⟩ := rebase H.toHex (fun _ _ y _ => hvb y) hJ he hy
  have hS'c' : 2 * S'.card + 1 ≤ Fintype.card ({p // p ∉ Z} ⊕ Unit) := by omega
  have hfree : ∀ e ∈ S', ∀ y ∈ hexagon a b e, W.col y = a := by
    intro e he
    refine free_of_card W H I (card_le_one.2 fun p hp q hq => ?_)
    obtain ⟨n1, n2, n3⟩ := tree_ne hJ' hS'c' he
    simp only [tri, mem_filter, mem_insert, mem_singleton] at hp hq
    obtain ⟨hp, hpZ⟩ := hp
    obtain ⟨hq, hqZ⟩ := hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd ((hv2 _ hpZ).trans (hv2 _ hqZ).symm) (by assumption)
        | exact absurd ((hv2 _ hqZ).trans (hv2 _ hpZ).symm) (by assumption)
  obtain ⟨n1, n2, n3⟩ := tree_ne hJ' hS'c' hyS
  refine lift_tree O H I h0 xb xc (fun κ hκ y => W.col_mul hbD hcD (hle hκ) y) hsurj
    (fun y y' => ?_) hyS
    (circle_outer W hbD hcD fun h => n1 (hyv.trans (hv2 _ h).symm))
    (circle_outer W hbD hcD fun h => n2 (hyv.trans (hv2 _ h).symm))
    (fun y' hy' κ hκ => (circle_outer W hbD hcD fun h => hy' ?_).single O H I h0 hκ) hfree hJ' hS'c'
  · constructor
    · intro h
      by_cases hy : (y : G ⧸ D) ∈ Z
      · rw [hv2 y hy] at h
        exact hsame _ _ hy (vtx_inr.1 h.symm).1
      · rw [hv1 y hy] at h
        exact ⟨1, one_mem _, by
          rw [one_mul]; exact W.reach_outer I hbD hcD rfl hy (vtx_inl.1 h.symm).symm⟩
    · rintro ⟨κ, hκ, h⟩
      rw [← hvp _ _ (ker_mk W hbD hcD (hle hκ) y)]
      rcases W.reach_point' I hbD hcD h with h | h
      · exact hvp _ _ h
      · rw [hv2 _ h.1, hv2 _ h.2]
  · exact (hv2 _ h).trans hyv.symm

open Classical in
/-- The same after the points with letter `b` are contracted to one point
and those with letter `c` to another. The triples have at most one point on the walk. -/
theorem hamilton_of_forest_two [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (haD : a ∉ Subgroup.closure {b, c})
    (W : Closes a b c n r x) {κ : ℤ} (hw : walk a x r = ((b * c) ^ n) ^ κ)
    (hodd : Odd (left b c n r x κ))
    (hxb : ∃ i < r, x i = b) (hxc : ∃ i < r, x i = c) {S : Finset G}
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
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  obtain ⟨n', O, hle, hsame⟩ := odd_part W I braid xb xc hw hodd
  have hn := W.pos
  replace W := W.coreWalk
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have H : Pts a b c D := ⟨⟨I.a2, I.b2, braid, hbD⟩, I.c2, rfl, hgen, haD⟩
  have h0 := W.valid I hbD hcD
  have hZ := W.card_points
  obtain ⟨ib, hib, hxb⟩ := hxb
  obtain ⟨ic, hic, hxc⟩ := hxc
  have hr : 0 < r := by omega
  set Z := walkPoints a D r x with hZdef
  have hiff := (W.cycles I hbD hcD braid xb xc hn hr xa rfl).1
  have hpZ : ∀ i < r, ((walk a x (i + 1) : G) : G ⧸ D) ∈ Z := fun i hi =>
    W.mem_of_end hbD hcD ⟨hi, 1, one_mem _, Or.inr (one_mul _).symm⟩
  let l' : G ⧸ D → Prop := fun p => p ∈ pointsOf a b c r x b
  have hl' : ∀ i < r, (l' (walk a x (i + 1) : G) ↔ x i = b) := by
    intro i hi
    constructor
    · intro h
      obtain ⟨j, hj, hx, h⟩ := mem_pointsOf.1 h
      rwa [W.distinct' hbD hcD i j hi hj h]
    · exact fun h => mem_pointsOf.2 ⟨i, hi, h, rfl⟩
  have hbZ : ∀ p ∈ pointsOf a b c r x b, p ∈ Z := fun p hp => by
    obtain ⟨i, hi, -, rfl⟩ := mem_pointsOf.1 hp; exact hpZ i hi
  have hcZ : ∀ p ∈ pointsOf a b c r x c, p ∈ Z ∧ ¬ l' p := fun p hp => by
    obtain ⟨i, hi, h1, rfl⟩ := mem_pointsOf.1 hp
    exact ⟨hpZ i hi, fun h => hbc (((hl' i hi).1 h).symm.trans h1)⟩
  let w : G ⧸ D → {p // p ∉ Z} ⊕ Bool := fun p => vtx Z (decide (l' p)) p
  let v : G → {p // p ∉ Z} ⊕ Bool := fun y => w (y : G ⧸ D)
  have hv1 : ∀ (y : G) (h : (y : G ⧸ D) ∉ Z), v y = Sum.inl ⟨y, h⟩ := fun y h => vtx_inl.2 rfl
  have hw2 : ∀ p ∈ Z, w p = Sum.inr (decide (l' p)) := fun p h => vtx_inr.2 ⟨h, rfl⟩
  have hv2 : ∀ (y : G), (y : G ⧸ D) ∈ Z → v y = Sum.inr (decide (l' y)) := fun y h => hw2 _ h
  have hvr : ∀ (y : G) j, v y = Sum.inr j → (y : G ⧸ D) ∈ Z ∧ decide (l' y) = j := fun y j h =>
    vtx_inr.1 h
  have hvp : ∀ y y' : G, (y : G ⧸ D) = y' → v y = v y' := fun y y' h => by simp only [v, h]
  obtain ⟨yb, hyb⟩ : ∃ y, v y = Sum.inr true :=
    ⟨walk a x (ib + 1), by rw [hv2 _ (hpZ ib hib)]; simpa using (hl' ib hib).2 hxb⟩
  obtain ⟨yc, hyc⟩ : ∃ y, v y = Sum.inr false :=
    ⟨walk a x (ic + 1), by
      rw [hv2 _ (hpZ ic hic)]; simpa using fun h => hbc (((hl' ic hic).1 h).symm.trans hxc)⟩
  have hsurj : Function.Surjective v := by
    rintro (⟨p, hp⟩ | (_ | _))
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨y, hv1 y hp⟩
    · exact ⟨yc, hyc⟩
    · exact ⟨yb, hyb⟩
  have hcardV : Fintype.card ({p // p ∉ Z} ⊕ Bool) + r = Nat.card (G ⧸ D) + 2 := by
    have := card_le_univ Z
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe,
      Nat.card_eq_fintype_card]
    omega
  have hJ : JoinsV a b v S := by
    intro R hR p q
    obtain ⟨y, rfl⟩ := hsurj p
    obtain ⟨y', rfl⟩ := hsurj q
    refine hS (R.comap w) (fun p hp q hq => ?_) (fun p hp q hq => ?_) hR (y : G ⧸ D) y'
    · show R _ _
      have e1 : l' p := hp
      have e2 : l' q := hq
      rw [hw2 p (hbZ p hp), hw2 q (hbZ q hq), decide_eq_true e1, decide_eq_true e2]
    · show R _ _
      rw [hw2 p (hcZ p hp).1, hw2 q (hcZ q hq).1, decide_eq_false (hcZ p hp).2,
        decide_eq_false (hcZ q hq).2]
  obtain ⟨e, he, y, hy, hyv⟩ := exists_touch hJ (w := Sum.inr true) (w' := Sum.inr false) (by simp)
  obtain ⟨S', hyS, hS'c, hJ', hS'⟩ :=
    rebase H.toHex (fun _ _ y _ => hvp _ _ (H.pb y)) hJ he hy
  have hyZ := (hvr _ _ hyv).1
  have hytri := tri_hexagon H hy
  have hout : ∀ q ∈ tri a b D y, (y : G ⧸ D) ≠ q → q ∉ Z := fun q hq hne hqZ =>
    hne (card_le_one.1 (hfree e he) _ (mem_filter.2 ⟨by rw [← hytri]; simp [tri], hyZ⟩) _
      (mem_filter.2 ⟨by rwa [← hytri], hqZ⟩))
  have P : SplitMod a b c D (Ker b c n') W.col v (Sum.inr true) (Sum.inr false)
      (fun y => l' (y : G ⧸ D)) S' y := by
    refine ⟨fun κ hκ y => W.col_mul hbD hcD (hle hκ) y,
      fun κ hκ y => hvp _ _ (ker_mk W hbD hcD (hle hκ) y),
      fun y y' h => ?_, ⟨yb, yc, hyb, hyc, ?_⟩, fun y y' h => ?_, fun y' h1 h2 κ hκ => ?_, hyS, hyv,
      circle_outer W hbD hcD (hout _ (by simp [tri]) (H.ne1 y)),
      circle_outer W hbD hcD (hout _ (by simp [tri]) (H.ne2 y)), fun y _ => ?_, fun y _ => ?_,
      fun y hy => ?_, fun y h => ?_, fun y h => ?_, fun e he e' he' y hy y' hy' h => ?_,
      fun e' he' y' hy' => ?_⟩
    · by_cases hy : (y : G ⧸ D) ∈ Z
      · rw [hv2 y hy] at h
        exact hsame _ _ hy (hvr _ _ h.symm).1
      · rw [hv1 y hy] at h
        exact ⟨1, one_mem _, by
          rw [one_mul]; exact W.reach_outer I hbD hcD rfl hy (vtx_inl.1 h.symm).symm⟩
    · exact hsame _ _ (hvr _ _ hyb).1 (hvr _ _ hyc).1
    · rcases W.reach_point' I hbD hcD h with h | h
      · exact Or.inl (hvp _ _ h)
      · refine Or.inr ?_
        rw [hv2 _ h.1, hv2 _ h.2]
        constructor
        · cases decide (l' (y : G ⧸ D)) <;> simp
        · cases decide (l' (y' : G ⧸ D)) <;> simp
    · refine (circle_outer W hbD hcD fun h => ?_).single O H I h0 hκ
      rw [hv2 _ h] at h1 h2
      cases hh : decide (l' (y' : G ⧸ D)) <;> simp_all
    · rw [H.pb]
    · rw [QuotientGroup.mk_mul_of_mem y hcD]
    · have h5 : ∃ i, CoreWalk.End a (Ker b c n) x r y i := by_contra fun h => hy (W.col_else h)
      obtain ⟨i, hi⟩ := h5
      rw [W.col_end hbD hcD hi, ← hl' i hi.1, ← W.end_point hbD hcD hi]
    · exact of_decide_eq_true (hvr _ _ h).2
    · exact of_decide_eq_false (hvr _ _ h).2
    · by_cases hyZ : (y : G ⧸ D) ∈ Z
      · rw [hv2 y hyZ] at h
        have := (hvr _ _ h.symm).2
        exact (decide_eq_decide.1 this).symm
      · rw [hv1 y hyZ] at h
        rw [vtx_inl.1 h.symm]
    · obtain ⟨e'', he'', h5⟩ := hS' e' he'
      exact free_of_card W H I (hfree e'' he'') y' (h5 y' hy')
  exact P.one_cycle O H I h0 xa xb xc hsurj (by simp) hJ' (by omega)

end CReflect
