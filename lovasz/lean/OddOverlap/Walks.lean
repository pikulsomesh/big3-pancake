import OddOverlap.Lift

/-! Theorem D of `ODD_OVERLAP.md`: walks that close up modulo a normal subgroup `K ≤ ⟨bc⟩` of odd
order, without the condition on the greatest common divisor. -/

namespace OddOverlap

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop Finset

universe u

variable {G : Type u} [Group G] {a b c : G}

section trees
variable {V : Type*} {v : G → V} {S : Finset G} {D : Subgroup G}

/-- Some triple of the tree contains a given vertex. -/
lemma exists_touch (h : JoinsV a b v S) {w w' : V} (hw : w ≠ w') :
    ∃ e ∈ S, ∃ y ∈ hexagon a b e, v y = w := by
  by_contra hcon
  push Not at hcon
  have := h ⟨fun x y => (x = w ↔ y = w), ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩⟩ (fun e he => ?_) w w'
  · exact hw ((this.1 rfl).symm)
  · have h1 := hcon e he e (mem_hexagon_self e)
    have h2 := hcon e he (e * a) (mem_hexagon.2 (by simp))
    have h3 := hcon e he (e * b * a) (mem_hexagon.2 (by simp))
    exact ⟨iff_of_false h1 h2, iff_of_false h1 h3⟩

open Classical in
/-- A hexagon of the tree may be given by any of its elements. -/
lemma rebase (H : Hex a b D) (hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x)
    (h : JoinsV a b v S) {e y : G} (he : e ∈ S) (hy : y ∈ hexagon a b e) :
    ∃ S' : Finset G, y ∈ S' ∧ S'.card ≤ S.card ∧ JoinsV a b v S' ∧
      ∀ e' ∈ S', ∃ e'' ∈ S, ∀ x ∈ hexagon a b e', x ∈ hexagon a b e'' := by
  refine ⟨insert y (S.erase e), mem_insert_self _ _, ?_, ?_, ?_⟩
  · have h1 := card_insert_le y (S.erase e)
    have h2 := card_erase_add_one he
    omega
  · intro R hR
    refine h R fun e' he' => ?_
    by_cases hee : e' = e
    · subst hee
      obtain ⟨h1, h2⟩ := hR y (mem_insert_self _ _)
      have hya := hexagon_a H hy
      have hyb : y * b ∈ hexagon a b e' := by
        rw [mem_hexagon] at hy ⊢
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
      have hyba := hexagon_a H hyb
      have b1 := hvb _ he' _ hy
      have b2 := hvb _ he' _ hya
      have b3 := hvb _ he' _ hyba
      have key : ∀ x ∈ hexagon a b y, R (v y) (v x) := by
        intro x hx
        rcases mem_hexagon.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact R.refl _
        · rw [b1]
        · exact h1
        · rw [b2]; exact h1
        · exact h2
        · rw [b3]; exact h2
      have m := hexagon_symm' H hy
      have m1 := key _ m
      have m2 := key _ (hexagon_a H m)
      have m3 := key _ (hexagon_eq H m (mem_hexagon.2 (by simp) : e' * b * a ∈ hexagon a b e'))
      exact ⟨R.trans (R.symm m1) m2, R.trans (R.symm m1) m3⟩
    · exact hR e' (mem_insert_of_mem (mem_erase.2 ⟨hee, he'⟩))
  · intro e' he'
    rcases mem_insert.1 he' with rfl | he'
    · exact ⟨e, he, fun x hx => hexagon_eq H hy hx⟩
    · exact ⟨e', mem_of_mem_erase he', fun x hx => hx⟩

end trees

open Classical in
/-- The vertex of a point: itself outside `Z`, and `j` in `Z`. -/
noncomputable def vtx {D : Subgroup G} {J : Type*} (Z : Finset (G ⧸ D)) (j : J) (p : G ⧸ D) :
    {p // p ∉ Z} ⊕ J := if h : p ∈ Z then Sum.inr j else Sum.inl ⟨p, h⟩

lemma vtx_inl {D : Subgroup G} {J : Type*} {Z : Finset (G ⧸ D)} {j : J} {p : G ⧸ D}
    {q : {p // p ∉ Z}} : vtx Z j p = Sum.inl q ↔ p = q := by
  unfold vtx
  split_ifs with h
  · exact ⟨fun h => by simp at h, fun h' => absurd (h' ▸ h) q.2⟩
  · rw [Sum.inl.injEq, Subtype.ext_iff]

lemma vtx_inr {D : Subgroup G} {J : Type*} {Z : Finset (G ⧸ D)} {j i : J} {p : G ⧸ D} :
    vtx Z j p = Sum.inr i ↔ p ∈ Z ∧ j = i := by
  unfold vtx
  split_ifs with h <;> simp [h]

section walks
variable {n r : ℕ} {x : ℕ → G}

/-- `K` has odd order: the remaining hypothesis of Theorem D. -/
lemma oddNormal (W : Closes a b c n r x) (hodd : Odd (orderOf ((b * c) ^ n))) :
    OddNormal a b c n := ⟨W.pos, W.dvd, W.normal, hodd⟩

variable {D : Subgroup G}

lemma walk_same (W : CoreWalk a b c D (Ker b c n) n r x) (I : Invs a b c) (hb : b ∈ D) (hc : c ∈ D)
    (braid : a * b * a = b * a * b) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) (hn : 0 < n)
    (hD : D = Subgroup.closure {b, c}) {y y' : G} (hy : (y : G ⧸ D) ∈ walkPoints a D r x)
    (hy' : (y' : G ⧸ D) ∈ walkPoints a D r x) :
    ∃ κ ∈ Ker b c n, (fac a b c W.col).Reachable (κ * y) y' := by
  obtain ⟨k, hk, h1⟩ := W.exists_reach I hb hc braid xb xc hn hD hy
  obtain ⟨k', hk', h2⟩ := W.exists_reach I hb hc braid xb xc hn hD hy'
  refine ⟨k' * k⁻¹, mul_mem hk' (inv_mem hk), ?_⟩
  have := W.reach_mul hb hc (mul_mem hk' (inv_mem hk)) h1
  rw [inv_mul_cancel_right] at this
  exact this.symm.trans h2

lemma circle_outer (W : CoreWalk a b c D (Ker b c n) n r x) (hb : b ∈ D) (hc : c ∈ D) {y : G}
    (hy : (y : G ⧸ D) ∉ walkPoints a D r x) : Circle a D W.col y := fun d hd =>
  W.col_else fun ⟨i, h⟩ => hy (by
    have := W.mem_of_end hb hc h
    rwa [QuotientGroup.mk_mul_of_mem y hd] at this)

open Classical in
/-- A hexagon with at most one point on the walk is untouched. -/
lemma free_of_card (W : CoreWalk a b c D (Ker b c n) n r x) (H : Pts a b c D) (I : Invs a b c) {e : G}
    (he : ((tri a b D e).filter fun p => p ∈ walkPoints a D r x).card ≤ 1) :
    ∀ y ∈ hexagon a b e, W.col y = a := by
  intro y hy
  by_contra hya
  have h1 : ∃ i, CoreWalk.End a (Ker b c n) x r y i := by_contra fun h => hya (W.col_else h)
  obtain ⟨j, hj⟩ := W.end_a I h1
  obtain ⟨i, hi⟩ := h1
  have k1 : (y : G ⧸ D) ∈ tri a b D e := by rw [← tri_hexagon H hy]; simp [tri]
  have k2 : ((y * a : G) : G ⧸ D) ∈ tri a b D e := by rw [← tri_hexagon H hy]; simp [tri]
  exact H.ne1 y (card_le_one.1 he _ (mem_filter.2 ⟨k1, W.mem_of_end H.b_mem H.c_mem hi⟩) _
    (mem_filter.2 ⟨k2, W.mem_of_end H.b_mem H.c_mem hj⟩))

lemma ker_mk (W : CoreWalk a b c D (Ker b c n) n r x) (hb : b ∈ D) (hc : c ∈ D) {κ : G}
    (hκ : κ ∈ Ker b c n) (u : G) : ((κ * u : G) : G ⧸ D) = u := W.mk_mul hb hc hκ u

open Classical in
/-- **Theorem D, first case.** The walk `a x₀ ⋯ a x_{r-1}` visits `r` different points and ends in
the normal subgroup `⟨(bc)ⁿ⟩` of odd order. A forest of triples that joins everything after the
points of the walk are contracted to one point gives a Hamilton cycle. The number of cycles that are
left at the points of the walk plays no role. -/
theorem hamilton_of_forest [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (haD : a ∉ Subgroup.closure {b, c})
    (W : Closes a b c n r x) (hodd : Odd (orderOf ((b * c) ^ n))) (hr : 0 < r)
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
  have O := oddNormal W hodd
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
  refine lift_tree O H I h0 xb xc (fun κ hκ y => W.col_mul hbD hcD hκ y) hsurj (fun y y' => ?_) hyS
    (circle_outer W hbD hcD fun h => n1 (hyv.trans (hv2 _ h).symm))
    (circle_outer W hbD hcD fun h => n2 (hyv.trans (hv2 _ h).symm))
    (fun y' hy' κ hκ => (circle_outer W hbD hcD fun h => hy' ?_).single O H I h0 hκ) hfree hJ' hS'c'
  · constructor
    · intro h
      by_cases hy : (y : G ⧸ D) ∈ Z
      · rw [hv2 y hy] at h
        exact walk_same W I hbD hcD braid xb xc hn rfl hy (vtx_inr.1 h.symm).1
      · rw [hv1 y hy] at h
        exact ⟨1, one_mem _, by
          rw [one_mul]; exact W.reach_outer I hbD hcD rfl hy (vtx_inl.1 h.symm).symm⟩
    · rintro ⟨κ, hκ, h⟩
      rw [← hvp _ _ (ker_mk W hbD hcD hκ y)]
      rcases W.reach_point' I hbD hcD h with h | h
      · exact hvp _ _ h
      · rw [hv2 _ h.1, hv2 _ h.2]
  · exact (hv2 _ h).trans hyv.symm

open Classical in
/-- **Theorem D, second case.** The same after the points with letter `b` are contracted to one point
and those with letter `c` to another. The triples have at most one point on the walk. -/
theorem hamilton_of_forest_two [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (haD : a ∉ Subgroup.closure {b, c})
    (W : Closes a b c n r x) (hodd : Odd (orderOf ((b * c) ^ n)))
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
  have O := oddNormal W hodd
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
  have P : SplitMod a b c D (Ker b c n) W.col v (Sum.inr true) (Sum.inr false)
      (fun y => l' (y : G ⧸ D)) S' y := by
    refine ⟨fun κ hκ y => W.col_mul hbD hcD hκ y, fun κ hκ y => hvp _ _ (ker_mk W hbD hcD hκ y),
      fun y y' h => ?_, ⟨yb, yc, hyb, hyc, ?_⟩, fun y y' h => ?_, fun y' h1 h2 κ hκ => ?_, hyS, hyv,
      circle_outer W hbD hcD (hout _ (by simp [tri]) (H.ne1 y)),
      circle_outer W hbD hcD (hout _ (by simp [tri]) (H.ne2 y)), fun y _ => ?_, fun y _ => ?_,
      fun y hy => ?_, fun y h => ?_, fun y h => ?_, fun e he e' he' y hy y' hy' h => ?_,
      fun e' he' y' hy' => ?_⟩
    · by_cases hy : (y : G ⧸ D) ∈ Z
      · rw [hv2 y hy] at h
        exact walk_same W I hbD hcD braid xb xc hn rfl hy (hvr _ _ h.symm).1
      · rw [hv1 y hy] at h
        exact ⟨1, one_mem _, by
          rw [one_mul]; exact W.reach_outer I hbD hcD rfl hy (vtx_inl.1 h.symm).symm⟩
    · exact walk_same W I hbD hcD braid xb xc hn rfl (hvr _ _ hyb).1 (hvr _ _ hyc).1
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
        beta_reduce; rw [vtx_inl.1 h.symm]
    · obtain ⟨e'', he'', h5⟩ := hS' e' he'
      exact free_of_card W H I (hfree e'' he'') y' (h5 y' hy')
  exact P.one_cycle O H I h0 xa xb xc hsurj (by simp) hJ' (by omega)

lemma ncard_nbrs_le [Finite G] {D : Subgroup G} : (nbrs a D).ncard ≤ Nat.card (G ⧸ D) :=
  Set.ncard_le_card _

open Classical in
/-- **Theorem D, large degree.** The walk visits `r` different points, `4 ≤ r ≤ d/12`, where `d` is
the number of neighbours of a point, it ends in the normal subgroup `⟨(bc)ⁿ⟩` of odd order, and `r`
is even or both letters occur. Then there is a Hamilton cycle. -/
theorem hamilton_of_core_walk [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (W : Closes a b c n r x) (hodd : Odd (orderOf ((b * c) ^ n)))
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
    have := ncard_nbrs_le (a := a) (D := Subgroup.closure {b, c})
    exact hamilton_of_forest ha hb hc hab hac hbc hgen h3 haD W hodd (by omega) (by omega) hS hScard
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
    · obtain ⟨m, hm⟩ := id hr
      obtain ⟨S, h1, h2, h4⟩ := contraction_two H hv hdis.symm hb0 (by omega)
        (by rwa [union_comm, hc1]) (by rwa [union_comm, hc1])
      exact ⟨S, h1.symm, by rwa [union_comm], by omega⟩
  rw [hunion] at hfree
  exact hamilton_of_forest_two ha hb hc hab hac hbc hgen h3 haD W hodd hxb hxc hS hfree hScard

/-- **Theorem D, even walks, longer.** If `r` is even, `d ≥ 40` and `2 ≤ r ≤ d/2`, there is a
Hamilton cycle. -/
theorem hamilton_of_even_core_walk [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (W : Closes a b c n r x) (hodd : Odd (orderOf ((b * c) ^ n))) (hr : Even r) (hr2 : 2 ≤ r)
    (hd : 40 ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (hrd : 2 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have haD : a ∉ Subgroup.closure {b, c} := notMem_of_degree (by omega)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hcard := W.coreWalk.card_points
  obtain ⟨S, hS, hScard⟩ := FaceAny.forest H (Z := walkPoints a (Subgroup.closure {b, c}) r x)
    hd hv (by rwa [hcard]) (by rwa [hcard]) (by rwa [hcard])
  rw [hcard] at hScard
  have := ncard_nbrs_le (a := a) (D := Subgroup.closure {b, c})
  exact hamilton_of_forest ha hb hc hab hac hbc hgen h3 haD W hodd (by omega) (by omega) hS hScard

end walks

end OddOverlap
