import CoreLoop.Cycles
import CoreLoop.Weights

/-! Hamilton cycles from a walk that closes up modulo `K ≤ ⟨bc⟩` and leaves `g` cycles, for large
degree (`w11/REDUCTION.md`, Theorem 5). -/

namespace CoreLoop

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem Finset

universe u

variable {G : Type u} [Group G] {a b c : G}

/-- The hypotheses on the walk: `ζ = (bc)ⁿ` with `n ∣ |bc|` generates a normal subgroup, the letters
are `b` and `c`, the `r` points are different, and the walk ends in `⟨ζ⟩`. This is `Data` without the
condition that one cycle is left. -/
structure Closes (a b c : G) (n r : ℕ) (x : ℕ → G) : Prop where
  pos : 0 < n
  dvd : n ∣ orderOf (b * c)
  normal : (Subgroup.zpowers ((b * c) ^ n)).Normal
  letters : ∀ i, x i = b ∨ x i = c
  closed : walk a x r ∈ Subgroup.zpowers ((b * c) ^ n)
  distinct : ∀ i < r, ∀ j < r, ((walk a x i : G) : G ⧸ Subgroup.closure {b, c}) = (walk a x j : G) →
    i = j

lemma Closes.coreWalk {n r : ℕ} {x : ℕ → G} (W : Closes a b c n r x) :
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

section Lift
variable {D : Subgroup G} {Z : Finset (G ⧸ D)} {J : Type u} [Fintype J] {pt : J → G ⧸ D}

open Classical in
/-- From the tree of triples of points to a tree of hexagons. `v` sends an element to its vertex. -/
lemma exists_hexagons [Fintype G] (H : Pts a b c D) (j₀ : J) (hpt : ∀ j, pt j ∈ Z)
    (hd : 32 * (Z.card + Fintype.card J + 2) ≤ (nbrs a D).ncard)
    (hodd : Odd (Fintype.card ({p // p ∉ Z} ⊕ J))) (v : G → {p // p ∉ Z} ⊕ J)
    (hv : ∀ (g : G) (h : (g : G ⧸ D) ∉ Z), v g = Sum.inl ⟨g, h⟩)
    (lift : ∀ j (y : G), (y : G ⧸ D) = pt j → ∃ e, v e = Sum.inr j ∧
      ∀ s, ((e * s : G) : G ⧸ D) = (y * s : G)) :
    ∃ S : Finset G, JoinsV a b v S ∧ 2 * S.card + 1 ≤ Fintype.card ({p // p ∉ Z} ⊕ J) ∧
      ∀ e ∈ S, (∀ p ∈ tri a b D e, p ∉ Z) ∨ ∃ j, (e : G ⧸ D) = pt j ∧ v e = Sum.inr j ∧
        ∀ p ∈ tri a b D e, p ∈ Z → p = pt j := by
  obtain ⟨O, L, hO, hL, hcard, hjoin⟩ := exists_tree j₀ H hpt hd hodd
  have hex : ∀ t : J × G, ∃ e, t ∈ L → v e = Sum.inr t.1 ∧ (e : G ⧸ D) = pt t.1 ∧
      tri a b D e = tri a b D t.2 := by
    intro t
    by_cases ht : t ∈ L
    swap
    · exact ⟨1, fun h => absurd h ht⟩
    obtain ⟨y, hy, htri⟩ := H.exists_flag (hL t ht).1
    obtain ⟨e, he, hs⟩ := lift t.1 y hy
    refine ⟨e, fun _ => ⟨he, ?_, ?_⟩⟩
    · have := hs 1; rw [mul_one, mul_one] at this; exact this.trans hy
    · have h1 := hs 1
      rw [mul_one, mul_one] at h1
      rw [← htri, tri, tri, h1, hs a, mul_assoc e, hs (b * a), ← mul_assoc y]
  choose f hf using hex
  refine ⟨O ∪ L.image f, ?_, ?_, ?_⟩
  · intro R hR
    -- three relations give all pairs
    have key : ∀ (e : G) (w : G ⧸ D → {p // p ∉ Z} ⊕ J), v e = w e → v (e * a) = w (e * a : G) →
        v (e * b * a) = w (e * b * a : G) → R (v e) (v (e * a)) → R (v e) (v (e * b * a)) →
        ∀ p ∈ tri a b D e, ∀ q ∈ tri a b D e, R (w p) (w q) := by
      intro e w h1 h2 h3 h4 h5 p hp q hq
      rw [h1, h2] at h4
      rw [h1, h3] at h5
      have h6 : ∀ p ∈ tri a b D e, R (w e) (w p) := by
        intro p hp
        simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [R.refl _, h4, h5]
      exact R.trans (R.symm (h6 p hp)) (h6 q hq)
    have m1 : ∀ e : G, ((e * a : G) : G ⧸ D) ∈ tri a b D e := fun e => by simp [tri]
    have m2 : ∀ e : G, ((e * b * a : G) : G ⧸ D) ∈ tri a b D e := fun e => by simp [tri]
    refine hjoin R (fun g hg => ?_) (fun t ht => ?_)
    · obtain ⟨h1, h2⟩ := hR g (mem_union_left _ hg)
      have hw : ∀ u : G, (u : G ⧸ D) ∈ tri a b D g → v u = ver Z j₀ u := fun u hu => by
        rw [hv u (hO g hg _ hu)]; exact (ver_inl.2 rfl).symm
      exact key g _ (hw _ (by simp [tri])) (hw _ (m1 g)) (hw _ (m2 g)) h1 h2
    · obtain ⟨h1, h2⟩ := hR (f t) (mem_union_right _ (mem_image_of_mem f ht))
      obtain ⟨k1, k2, k3⟩ := hf t ht
      have hw : ∀ u : G, (u : G ⧸ D) ∈ tri a b D (f t) → (u : G ⧸ D) ≠ f t →
          v u = ver Z t.1 u := fun u hu hne => by
        have : (u : G ⧸ D) ∉ Z := fun h => hne (((hL t ht).2 _ (k3 ▸ hu) h).trans k2.symm)
        rw [hv u this]; exact (ver_inl.2 rfl).symm
      rw [← k3]
      refine key (f t) _ ?_ (hw _ (m1 _) (H.ne1 _).symm) (hw _ (m2 _) (H.ne2 _).symm) h1 h2
      rw [k1, k2]; exact (ver_inr.2 ⟨hpt _, rfl⟩).symm
  · have h1 := card_union_le O (L.image f)
    have h2 : (L.image f).card ≤ L.card := card_image_le
    omega
  · intro e he
    rcases mem_union.1 he with he | he
    · exact Or.inl (hO e he)
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 he
      obtain ⟨k1, k2, k3⟩ := hf t ht
      exact Or.inr ⟨t.1, k2, k1, fun p hp => (hL t ht).2 p (k3 ▸ hp)⟩

/-- The triple does not change along a hexagon. -/
lemma tri_hexagon (H : Pts a b c D) {e y : G} (hy : y ∈ hexagon a b e) :
    tri a b D y = tri a b D e := by
  rcases mem_hexagon.1 hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.tri_a, H.tri_b]

end Lift

open Classical in
/-- **Large degree, no condition on the number of cycles.** `ζ = (bc)ⁿ` generates a normal subgroup
`K` and the walk `a x₀ ⋯ a x_{r-1} = ζ^κ` visits `r ≥ 1` different points. Let
`g = gcd(κ + β - γ, |K|)`, where `β`, `γ` count the letters `b`, `c`; this is the number of cycles that
are left at the points of the walk. If `32 (r + g + 3) ≤ d`, where `d` is the number of neighbours of
a point, and if `r - g` is odd or both letters occur, then there is a Hamilton cycle. -/
theorem hamilton_of_large_degree [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {n r : ℕ} {x : ℕ → G} (W : Closes a b c n r x) (hr : 0 < r)
    {κ : ℤ} (hκ : walk a x r = ((b * c) ^ n) ^ κ)
    {g : ℕ} (hg : g = Int.gcd (κ + ∑ i ∈ range r, if x i = b then (1 : ℤ) else -1)
      (orderOf ((b * c) ^ n)))
    (hletters : Odd (r + g) ∨ (∃ i < r, x i = b) ∧ ∃ i < r, x i = c)
    (hd : 32 * (r + g + 3) ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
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
  have hn := W.pos
  replace W := W.coreWalk
  set D := Subgroup.closure {b, c} with hD
  set K := Subgroup.zpowers ((b * c) ^ n) with hK
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have H : Pts a b c D := ⟨⟨I.a2, I.b2, braid, hbD⟩, I.c2, rfl, hgen, notMem_of_degree (by omega)⟩
  have h0 := W.valid I hbD hcD
  have hZ := W.card_points
  -- the cycles
  obtain ⟨J₀, _, q, hJ, hiff, hout, hq, hqs⟩ : ∃ (J₀ : Type u) (_ : Fintype J₀) (q : G → J₀),
      Fintype.card J₀ = g ∧
      (∀ g g' : G, (fac a b c W.col).Reachable g g' →
        ((g : G ⧸ D) ∈ walkPoints a D r x ↔ (g' : G ⧸ D) ∈ walkPoints a D r x)) ∧
      (∀ g g' : G, (g : G ⧸ D) ∉ walkPoints a D r x →
        ((fac a b c W.col).Reachable g g' ↔ (g : G ⧸ D) = g')) ∧
      (∀ g g' : G, (g : G ⧸ D) ∈ walkPoints a D r x → (g' : G ⧸ D) ∈ walkPoints a D r x →
        ((fac a b c W.col).Reachable g g' ↔ q g = q g')) ∧
      ∀ (g : G), (g : G ⧸ D) ∈ walkPoints a D r x → ∀ j, ∃ k ∈ K, q (k * g) = j := by
    obtain ⟨hiff, hout, q, hq, -, hqs⟩ := W.cycles I hbD hcD braid xb xc hn hr xa rfl
    refine ⟨_, Fintype.ofFinite _, q, ?_, hiff, hout, hq, fun y hy j => ?_⟩
    · have hg0 : turns b ((b * c) ^ n) x r * walk a x r =
          ((b * c) ^ n) ^ (κ + ∑ i ∈ range r, if x i = b then (1 : ℤ) else -1) := by
        rw [turns_eq, hκ, ← zpow_add, add_comm]
      rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _), hg0, card_cycles hK, hg]
    · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective j
      obtain ⟨k', hk'⟩ := QuotientGroup.mk_surjective (q y)
      refine ⟨(k * k'⁻¹ : K), (k * k'⁻¹).2, ?_⟩
      rw [hqs _ _ hy, ← hk']
      exact congrArg QuotientGroup.mk (inv_mul_cancel_right k k')
  have hmk : ∀ k ∈ K, ∀ u : G, ((k * u : G) : G ⧸ D) = u := fun k hk u => W.mk_mul hbD hcD hk u
  set Z := walkPoints a D r x with hZdef
  have hcardZ : Fintype.card {p // p ∉ Z} + r = Nat.card (G ⧸ D) := by
    have := card_le_univ Z
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.card_eq_fintype_card]; omega
  have hpZ : ∀ i < r, ((walk a x (i + 1) : G) : G ⧸ D) ∈ Z := fun i hi =>
    W.mem_of_end hbD hcD ⟨hi, 1, K.one_mem, Or.inr (one_mul _).symm⟩
  -- the hexagons with at most one point on the walk are untouched
  have hfree : ∀ e : G, ((∀ p ∈ tri a b D e, p ∉ Z) ∨ ∃ P, ∀ p ∈ tri a b D e, p ∈ Z → p = P) →
      ∀ y ∈ hexagon a b e, W.col y = a := by
    intro e he y hy
    by_contra hya
    have h1 : ∃ i, CoreWalk.End a K x r y i := by_contra fun h => hya (W.col_else h)
    obtain ⟨j, hj⟩ := W.end_a I h1
    obtain ⟨i, hi⟩ := h1
    have k1 : (y : G ⧸ D) ∈ tri a b D e := by rw [← tri_hexagon H hy]; simp [tri]
    have k2 : ((y * a : G) : G ⧸ D) ∈ tri a b D e := by rw [← tri_hexagon H hy]; simp [tri]
    have k3 := W.mem_of_end hbD hcD hi
    have k4 := W.mem_of_end hbD hcD hj
    rcases he with he | ⟨P, he⟩
    · exact he _ k1 k3
    · exact H.ne1 y ((he _ k1 k3).trans (he _ k2 k4).symm)
  by_cases hodd : Odd (r + g)
  · -- the tree case
    let v : G → {p // p ∉ Z} ⊕ J₀ := fun y => ver Z (q y) (y : G ⧸ D)
    have hv1 : ∀ (y : G) (h : (y : G ⧸ D) ∉ Z), v y = Sum.inl ⟨y, h⟩ := fun y h => ver_inl.2 rfl
    have hv2 : ∀ (y : G), (y : G ⧸ D) ∈ Z → v y = Sum.inr (q y) := fun y h => ver_inr.2 ⟨h, rfl⟩
    have hP := hpZ 0 hr
    have hlift : ∀ (j : J₀) (y : G), (y : G ⧸ D) ∈ Z → ∃ e, v e = Sum.inr j ∧
        ∀ s, ((e * s : G) : G ⧸ D) = (y * s : G) := by
      intro j y hy
      obtain ⟨k, hk, h⟩ := hqs y hy j
      refine ⟨k * y, ?_, fun s => by rw [mul_assoc]; exact hmk k hk _⟩
      rw [hv2 _ (by rw [hmk k hk]; exact hy), h]
    obtain ⟨S, h1, h2, h4⟩ := exists_hexagons H (Z := Z) (q 1) (pt := fun _ => _) (fun _ => hP)
      (by rw [hZ, hJ]; omega)
      (by
        rw [Fintype.card_sum, hJ]
        obtain ⟨s, hs⟩ := hv
        obtain ⟨t, ht⟩ := hodd
        exact ⟨s + g - t - 1 , by omega⟩) v hv1 (fun j y hy => hlift j y (hy ▸ hP))
    refine one_cycle_of_tree H.toHex I h0 (v := v) ?_ (fun y y' => ?_)
      (fun e he => hfree e ((h4 e he).imp_right fun ⟨j, _, _, h⟩ => ⟨_, h⟩)) h1 h2
    · rintro (⟨p, hp⟩ | j)
      · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
        exact ⟨y, hv1 y hp⟩
      · obtain ⟨e, he, -⟩ := hlift j _ hP
        exact ⟨e, he⟩
    · by_cases hy : (y : G ⧸ D) ∈ Z <;> by_cases hy' : (y' : G ⧸ D) ∈ Z
      · rw [hv2 y hy, hv2 y' hy', hq y y' hy hy', Sum.inr.injEq]
      · rw [hv2 y hy, hv1 y' hy']
        exact ⟨fun h => by simp at h, fun h => absurd ((hiff _ _ h).1 hy) hy'⟩
      · rw [hv1 y hy, hv2 y' hy']
        exact ⟨fun h => by simp at h, fun h => absurd ((hiff _ _ h).2 hy') hy⟩
      · rw [hv1 y hy, hv1 y' hy', hout y y' hy, Sum.inl.injEq, Subtype.mk.injEq]
  -- the case of one circuit
  obtain ⟨⟨ib, hib, hxb⟩, ic, hic, hxc⟩ := hletters.resolve_left hodd
  let l' : G ⧸ D → Prop := fun p => ∃ i < r, p = (walk a x (i + 1) : G) ∧ x i = b
  let l : G → Prop := fun y => l' (y : G ⧸ D)
  let Pb : G ⧸ D := (walk a x (ib + 1) : G)
  let Pc : G ⧸ D := (walk a x (ic + 1) : G)
  have hPb : Pb ∈ Z := hpZ ib hib
  have hPc : Pc ∈ Z := hpZ ic hic
  have hl' : ∀ i < r, (l' (walk a x (i + 1) : G) ↔ x i = b) := by
    intro i hi
    constructor
    · rintro ⟨j, hj, h, hx⟩
      rwa [W.distinct' hbD hcD i j hi hj h]
    · exact fun h => ⟨i, hi, rfl, h⟩
  have hlb : l' Pb := (hl' ib hib).2 hxb
  have hlc : ¬ l' Pc := fun h => hbc (((hl' ic hic).1 h).symm.trans hxc)
  let q' : G → Option J₀ := fun y => if q y = q 1 ∧ ¬ l y then none else some (q y)
  let v : G → {p // p ∉ Z} ⊕ Option J₀ := fun y => ver Z (q' y) (y : G ⧸ D)
  have hv1 : ∀ (y : G) (h : (y : G ⧸ D) ∉ Z), v y = Sum.inl ⟨y, h⟩ := fun y h => ver_inl.2 rfl
  have hv2 : ∀ (y : G), (y : G ⧸ D) ∈ Z → v y = Sum.inr (q' y) := fun y h => ver_inr.2 ⟨h, rfl⟩
  have hvr : ∀ (y : G) j, v y = Sum.inr j → (y : G ⧸ D) ∈ Z ∧ q' y = j := fun y j h =>
    ver_inr.1 h
  have qn : ∀ y, q' y = none → q y = q 1 ∧ ¬ l y := by
    intro y h; by_contra h'; simp [q', h'] at h
  have qs : ∀ y j, q' y = some j → q y = j ∧ (j = q 1 → l y) := by
    intro y j h
    by_cases h' : q y = q 1 ∧ ¬ l y
    · simp [q', h'] at h
    · simp only [q', ite_eq_right h', Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun h => by by_contra h3; exact h' ⟨h, h3⟩⟩
  let pt : Option J₀ → G ⧸ D := fun j => if j = none then Pc else Pb
  have hpt : ∀ j, pt j ∈ Z := fun j => by simp only [pt]; split_ifs <;> assumption
  have hlift : ∀ (j : Option J₀) (y : G), (y : G ⧸ D) = pt j → ∃ e, v e = Sum.inr j ∧
      ∀ s, ((e * s : G) : G ⧸ D) = (y * s : G) := by
    intro j y hy
    have hyZ : (y : G ⧸ D) ∈ Z := hy ▸ hpt j
    obtain ⟨k, hk, h⟩ := hqs y hyZ (j.getD (q 1))
    refine ⟨k * y, ?_, fun s => by rw [mul_assoc]; exact hmk k hk _⟩
    rw [hv2 _ (by rw [hmk k hk]; exact hyZ)]
    congr 1
    have h5 : l (k * y) ↔ l' (pt j) := by simp only [l]; rw [hmk k hk, hy]
    cases j with
    | none =>
      have h6 : ¬ l (k * y) := by rw [h5]; exact hlc
      have h7 : q (k * y) = q 1 := h
      simp only [q', h6, h7, not_false_iff, and_self, ite_true]
    | some j =>
      have h6 : l (k * y) := by rw [h5]; simpa [pt] using hlb
      have h7 : q (k * y) = j := h
      simp only [q', h6, h7, not_true, and_false, ite_false]
  obtain ⟨S, h1, h2, h4⟩ := exists_hexagons H (Z := Z) (some (q 1)) (pt := pt) hpt
    (by rw [hZ, Fintype.card_option, hJ]; omega)
    (by
      rw [Fintype.card_sum, Fintype.card_option, hJ]
      obtain ⟨s, hs⟩ := hv
      obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.1 hodd
      exact ⟨s + g - t, by omega⟩) v hv1 hlift
  have hfree' : ∀ e ∈ S, ∀ y ∈ hexagon a b e, W.col y = a := fun e he =>
    hfree e ((h4 e he).imp_right fun ⟨j, _, _, h⟩ => ⟨_, h⟩)
  obtain ⟨yb, hyb⟩ := QuotientGroup.mk_surjective Pb
  obtain ⟨yc, hyc⟩ := QuotientGroup.mk_surjective Pc
  obtain ⟨u₁, hu₁, -⟩ := hlift (some (q 1)) yb (by simpa [pt] using hyb)
  obtain ⟨u₂, hu₂, -⟩ := hlift none yc (by simpa [pt] using hyc)
  -- the vertex of an element of a hexagon at a point of the walk
  have hhex : ∀ e ∈ S, ∀ y ∈ hexagon a b e, (y : G ⧸ D) ∈ Z →
      ∃ j, v y = Sum.inr j ∧ (l y ↔ l' (pt j)) := by
    intro e he y hy hyZ
    have hyt : (y : G ⧸ D) ∈ tri a b D e := by rw [← tri_hexagon H hy]; simp [tri]
    rcases h4 e he with h | ⟨j, k1, k2, k3⟩
    · exact absurd hyZ (h _ hyt)
    have hye : (y : G ⧸ D) = e := (k3 _ hyt hyZ).trans k1.symm
    refine ⟨j, ?_, by simp only [l]; rw [hye, k1]⟩
    have hR : (fac a b c W.col).Reachable e y := by
      rcases mem_hexagon.1 hy with h | h | h | h | h | h
      · rw [h]
      · rw [h]
        exact (I.adj h0 (by simp) e (by
          rw [hfree' e he e (mem_hexagon_self e)]; exact I.ab.symm)).reachable
      · rw [h] at hye; exact absurd hye.symm (H.ne1 e)
      · rw [h, H.pb] at hye; exact absurd hye.symm (H.ne1 e)
      · rw [h] at hye; exact absurd hye.symm (H.ne2 e)
      · rw [h, H.pb] at hye; exact absurd hye.symm (H.ne2 e)
    have heZ : (e : G ⧸ D) ∈ Z := hye ▸ hyZ
    have k5 := (hq _ _ heZ hyZ).1 hR
    have k6 : l y ↔ l e := by simp only [l]; rw [hye]
    rw [← k2, hv2 e heZ, hv2 y hyZ]
    simp only [q', k5, k6]
  have P : Split a b c W.col v (Sum.inr (some (q 1))) (Sum.inr none) l S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨u₁, u₂, hu₁, hu₂, ?_⟩, ?_, ?_, ?_, hfree'⟩
    · -- a vertex is on one cycle
      intro y y' h
      by_cases hy : (y : G ⧸ D) ∈ Z
      · rw [hv2 y hy] at h
        obtain ⟨hy', h5⟩ := hvr y' _ h.symm
        refine (hq _ _ hy hy').2 ?_
        rcases h6 : q' y with _ | j
        · rw [h6] at h5
          exact (qn _ h6).1.trans (qn _ h5).1.symm
        · rw [h6] at h5
          exact (qs _ _ h6).1.trans (qs _ _ h5).1.symm
      · rw [hv1 y hy] at h
        exact (hout y y' hy).2 (ver_inl.1 h.symm).symm
    · intro y y' h
      by_cases hy : (y : G ⧸ D) ∈ Z
      · have hy' := (hiff _ _ h).1 hy
        have h5 := (hq _ _ hy hy').1 h
        rw [hv2 y hy, hv2 y' hy']
        by_cases h6 : q y' = q 1
        · right
          simp only [q', h5, h6, true_and]
          constructor <;> split_ifs <;> simp
        · left; simp only [q', h5, h6, false_and]
      · left
        have h5 := (hout y y' hy).1 h
        rw [hv1 y hy, hv1 y' (h5 ▸ hy)]
        congr 2
    · intro y _; simp only [l]; rw [QuotientGroup.mk_mul_of_mem y hbD]
    · intro y _; simp only [l]; rw [QuotientGroup.mk_mul_of_mem y hcD]
    · intro y hy
      have h5 : ∃ i, CoreWalk.End a K x r y i := by_contra fun h => hy (W.col_else h)
      obtain ⟨i, hi⟩ := h5
      rw [W.col_end hbD hcD hi, ← hl' i hi.1, ← W.end_point hbD hcD hi]
    · obtain ⟨m1, m2⟩ := hvr _ _ hu₁
      obtain ⟨m3, m4⟩ := hvr _ _ hu₂
      exact (hq _ _ m1 m3).2 ((qs _ _ m2).1.trans (qn _ m4).1.symm)
    · intro y h; exact (qs _ _ (hvr _ _ h).2).2 rfl
    · intro y h; exact (qn _ (hvr _ _ h).2).2
    · intro e he e' he' y hy y' hy' h
      by_cases hyZ : (y : G ⧸ D) ∈ Z
      · obtain ⟨j, k1, k2⟩ := hhex e he y hy hyZ
        have hyZ' := (hvr y' j (h.symm.trans k1)).1
        obtain ⟨j', k1', k2'⟩ := hhex e' he' y' hy' hyZ'
        have : j = j' := Sum.inr.inj (k1.symm.trans (h.trans k1'))
        rw [k2, k2', this]
      · rw [hv1 y hyZ] at h
        simp only [l]; rw [ver_inl.1 h.symm]
  refine P.one_cycle I h0 H.toHex ?_ (by simp) xa xb xc h1 h2
  rintro (⟨p, hp⟩ | j)
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨y, hv1 y hp⟩
  · obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (pt j)
    obtain ⟨e, he, -⟩ := hlift j y hy
    exact ⟨e, he⟩

end CoreLoop
