import ShortChains.Bags

/-! Closed chains of 4 hexagons: from a tree on bags to a Hamilton cycle (`SHORT_CHAINS.md`,
Proposition 1, steps 1 and 2, and Proposition 2, if there is no 3-chain). -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc T B

/-- The hexagon number `i k + 2` at `P_k`. -/
lemma clu_P {k : ZMod 4} (hk : i k + 3 ≤ orderOf (c * b)) :
    (∀ x ∈ hexagon a b (g k * (c * b) ^ (i k + 2)), col0 a b c g i neg x = a) ∧
    (∀ s, ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ (i k + 2)) s : G)) ∧
    ∀ s s', (Bs a b c D g i) (nb a b (g k * (c * b) ^ (i k + 2)) s : G)
      (nb a b (g k * (c * b) ^ (i k + 2)) s' : G) → s = s' := by
  obtain ⟨h1, h2⟩ := free_P H xb xc T B (k := k) (j := i k + 2) (by omega) (by omega)
  refine ⟨untouched H B h1 h2, nb_off H xb xc T B (by omega) (by omega) (by omega), ?_⟩
  intro s s' h
  by_contra hs
  have : s' = !s := by cases s <;> cases s' <;> simp_all
  subst this
  exact sep H xb xc T B h2 (nb_ne' H _ s) (On.nb H _ _) (On.nb H _ _) h

/-- A hexagon at `U_k` whose two other points are off the curve, in no band, and not in `Y`. -/
lemma clu_U [Finite G] {k : ZMod 4} (hn : neg k) {J : ℕ} (hJ : Common a D J)
    (Y : Set (G ⧸ D)) (hY : Y.ncard ≤ 2) (hm : 4 * J + 12 ≤ orderOf (c * b)) :
    ∃ j, (∀ x ∈ hexagon a b (nxt a b c g i k * (c * b) ^ j), col0 a b c g i neg x = a) ∧
      ∀ s, ¬ OnC a b c D g i neg (nb a b (nxt a b c g i k * (c * b) ^ j) s : G) ∧
        (∀ q, ¬ Bnd a b c D g i (nb a b (nxt a b c g i k * (c * b) ^ j) s : G) q) ∧
        ((nb a b (nxt a b c g i k * (c * b) ^ j) s : G) : G ⧸ D) ∉ Y := by
  set u := nxt a b c g i k with hu
  let X : Set (G ⧸ D) := ({p | OnC a b c D g i neg p} ∪ Y) ∪
    ⋃ l, {q | Nb a D (u : G ⧸ D) q ∧ Nb a D (g l : G ⧸ D) q}
  have hX : X.ncard ≤ 10 + 4 * J := by
    have h1 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ Y)
      (⋃ l, {q | Nb a D (u : G ⧸ D) q ∧ Nb a D (g l : G ⧸ D) q})
    have h2 := Set.ncard_union_le {p | OnC a b c D g i neg p} Y
    have h3 := card_onC (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h4 := ncard_iUnion_le' (n := J)
      (s := fun l => {q | Nb a D (u : G ⧸ D) q ∧ Nb a D (g l : G ⧸ D) q})
      fun l => hJ _ _ (third H xb xc T B hn)
    rw [ZMod.card] at h4
    exact h1.trans (by omega)
  have hon : ∀ j s, On a b D (nb a b (u * (c * b) ^ j) s : G) (hx a b (u * (c * b) ^ j)) :=
    fun j s => On.nb H _ _
  have hne : ∀ j s, (u : G ⧸ D) ≠ (nb a b (u * (c * b) ^ j) s : G) := fun j s h => by
    refine nb_ne H (u * (c * b) ^ j) s ?_
    rw [← h, p_pow H]
  have hou : ∀ j, On a b D (u : G ⧸ D) (hx a b (u * (c * b) ^ j)) := fun j => ⟨_, rfl, p_pow H _ _⟩
  by_contra hcon
  have hbad : ∀ t : Fin (orderOf (c * b) - 1), ∃ s,
      ((nb a b (u * (c * b) ^ (t.1 + 1)) s : G) : G ⧸ D) ∈ X := by
    intro t
    by_contra ht
    push Not at ht
    have hj : t.1 + 1 < orderOf (c * b) := by have := t.2; omega
    obtain ⟨h1, h2⟩ := free_U H xb xc T B hn (j := t.1 + 1) (by omega) hj
    refine hcon ⟨t.1 + 1, untouched H B h1 h2, fun s => ⟨fun h => ht s (Or.inl (Or.inl h)),
      fun q hq => ?_, fun h => ht s (Or.inl (Or.inr h))⟩⟩
    obtain ⟨l, hl⟩ := hq
    exact ht s (Or.inr (Set.mem_iUnion.2 ⟨l, nb_of_on H (hne _ s) (hou _) (hon _ s),
      BK.nbr H xb xc T B hl⟩))
  choose s hs using hbad
  have hinj : Function.Injective fun t : Fin (orderOf (c * b) - 1) =>
      (⟨_, hs t⟩ : X) := by
    intro t t' h
    have h1 := Subtype.ext_iff.1 h
    simp only at h1
    have h2 := T.two (hne (t.1 + 1) (s t)) (hou _) (hon _ _) (hou (t'.1 + 1)) (by
      rw [h1]; exact hon _ _)
    have := hx_num H xb xc (by have := t.2; omega) (by have := t'.2; omega) h2
    exact Fin.ext (by omega)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h1
  omega

omit xb xc T in
lemma onP_iff (k : ZMod 4) (j : ℕ) : ((g k * (c * b) ^ j : G) : G ⧸ D) = g k := p_pow H _ _

/-- One cluster. -/
lemma clu_unit_P {k : ZMod 4} (hk : i k + 3 ≤ orderOf (c * b)) :
    Clu a b c D g i neg (fun _ => ()) fun _ : Unit => g k * (c * b) ^ (i k + 2) := by
  obtain ⟨h1, h2, h3⟩ := clu_P H xb xc T B hk
  refine ⟨fun _ => Or.inl ⟨k, p_pow H _ _⟩, fun _ => rfl, fun _ => h1, fun q => h2 q.2, ?_⟩
  rintro ⟨_, s⟩ ⟨_, s'⟩ h
  rw [h3 s s' h]

lemma clu_unit_U {k : ZMod 4} (hn : neg k) {j : ℕ}
    (h1 : ∀ x ∈ hexagon a b (nxt a b c g i k * (c * b) ^ j), col0 a b c g i neg x = a)
    (h2 : ∀ s, ¬ OnC a b c D g i neg (nb a b (nxt a b c g i k * (c * b) ^ j) s : G) ∧
        ∀ q, ¬ Bnd a b c D g i (nb a b (nxt a b c g i k * (c * b) ^ j) s : G) q) :
    Clu a b c D g i neg (fun _ => ()) fun _ : Unit => nxt a b c g i k * (c * b) ^ j := by
  refine ⟨fun _ => Or.inr ⟨k, hn, p_pow H _ _⟩, fun _ => rfl, fun _ => h1, fun q => (h2 q.2).1, ?_⟩
  rintro ⟨_, s⟩ ⟨_, s'⟩ h
  rcases (bs_iff H xb xc T B).1 h with h | h | ⟨r, h, -⟩
  · by_contra hs
    have : s' = !s := by cases s <;> cases s' <;> simp_all
    subst this
    exact nb_ne' H _ s h
  · exact absurd h ((h2 s).2 _)
  · exact absurd h ((h2 s).2 _)

/-- Two clusters. -/
lemma clu_bool {k k' : ZMod 4} (hk : i k + 3 ≤ orderOf (c * b)) (hn : neg k') {j : ℕ}
    (h1 : ∀ x ∈ hexagon a b (nxt a b c g i k' * (c * b) ^ j), col0 a b c g i neg x = a)
    (h2 : ∀ s, ¬ OnC a b c D g i neg (nb a b (nxt a b c g i k' * (c * b) ^ j) s : G) ∧
        (∀ q, ¬ Bnd a b c D g i (nb a b (nxt a b c g i k' * (c * b) ^ j) s : G) q) ∧
        ((nb a b (nxt a b c g i k' * (c * b) ^ j) s : G) : G ⧸ D) ∉
          Set.range fun s => ((nb a b (g k * (c * b) ^ (i k + 2)) s : G) : G ⧸ D)) :
    Clu a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D)))
      fun z : Bool => if z then nxt a b c g i k' * (c * b) ^ j else g k * (c * b) ^ (i k + 2) := by
  have cP := clu_unit_P H xb xc T B hk
  have cU := clu_unit_U H xb xc T B hn h1 fun s => ⟨(h2 s).1, (h2 s).2.1⟩
  have mix : ∀ s s', ¬ (Bs a b c D g i) (nb a b (nxt a b c g i k' * (c * b) ^ j) s : G)
      (nb a b (g k * (c * b) ^ (i k + 2)) s' : G) := by
    intro s s' h
    rcases (bs_iff H xb xc T B).1 h with h | h | ⟨r, h, -⟩
    · exact (h2 s).2.2 ⟨s', h.symm⟩
    · exact absurd h ((h2 s).2.1 _)
    · exact absurd h ((h2 s).2.1 _)
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun q => ?_, ?_⟩
  · cases z
    · exact cP.onC ()
    · exact cU.onC ()
  · cases z
    · simp only [Bool.false_eq_true, ite_false, p_pow H]
      simpa using ⟨k, rfl⟩
    · simp only [ite_true, p_pow H]
      simpa using fun l => third H xb xc T B (l := l) hn
  · cases z
    · exact cP.free ()
    · exact cU.free ()
  · obtain ⟨z, s⟩ := q
    cases z
    · exact cP.off ((), s)
    · exact cU.off ((), s)
  · rintro ⟨z, s⟩ ⟨z', s'⟩ h
    cases z <;> cases z'
    · have := cP.sep ((), s) ((), s') h
      rw [(Prod.mk.inj this).2]
    · exact absurd ((Bs a b c D g i).symm h) (mix s' s)
    · exact absurd h (mix s s')
    · have := cU.sep ((), s) ((), s') h
      rw [(Prod.mk.inj this).2]

omit H xb xc T B in
/-- The number of vertices: those on the curve, and the components off the curve. -/
lemma card_VT [Finite G] {Z : Type} [Finite Z] {f : G ⧸ D → Z} {e : Z → G}
    (K : Clu a b c D g i neg f e) : Nat.card (VT a b c D g i neg f) =
      Nat.card Z + ((Quotient.mk (Bs a b c D g i)) '' {p | ¬ OnC a b c D g i neg p}).ncard := by
  have h : Set.range (lab a b c D g i neg f) = Sum.inl '' Set.univ ∪
      Sum.inr '' ((Quotient.mk (Bs a b c D g i)) '' {p | ¬ OnC a b c D g i neg p}) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      by_cases h : OnC a b c D g i neg p
      · rw [lab_on f h]; exact Or.inl ⟨_, trivial, rfl⟩
      · rw [lab_off f h]; exact Or.inr ⟨_, ⟨p, h, rfl⟩, rfl⟩
    · rintro (⟨z, -, rfl⟩ | ⟨_, ⟨p, h, rfl⟩, rfl⟩)
      · exact ⟨_, by rw [lab_on f (K.onC z), K.val z]⟩
      · exact ⟨p, lab_off f h⟩
  have : Finite (Quotient (Bs a b c D g i)) := inferInstance
  rw [Nat.card_coe_set_eq, h, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]
  rw [Set.disjoint_left]
  rintro _ ⟨z, -, rfl⟩ ⟨q, -, h⟩
  cases h

include I xa

/-- **Propositions 1 (steps 1 and 2) and 2 for a closed chain of 4 hexagons.** `H`, `I`, `χ`: the
setting, with the Cayley graph bipartite; `T`: no closed chains of 2 or 3 hexagons; `B`: the curve
in the sense chosen by `exists_sense`. -/
theorem bags_of_curve [Fintype G] {J : ℕ} (hJ : Common a D J)
    (hm : 15000 * J ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D)))
    (hs : (∃ k, neg k) ∧ (∃ k, i k + 3 ≤ orderOf (c * b)) ∨ (∀ k, ¬ neg k) ∧ ∀ k, i k = 0) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J2 := two_le_J H xb xc B hJ
  -- one vertex for the long cycle
  have unit : ∀ {e : Unit → G}, Clu a b c D g i neg (fun _ => ()) e →
      Odd (Nat.card (VT a b c D g i neg fun _ => ())) →
      ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
    intro e K hodd
    refine ⟨BagT a b c D g i neg (fun _ => ()) e, Set.finite_range _, _, _,
      bags_of_clu H xb xc T B (by simp) K hJ hm, ?_, fun S h1 h2 h3 => ?_⟩
    · rw [card_bags K, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at hodd
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - 1, by omega⟩
    · exact hamilton_unit H I xa xb xc T B K
        (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3
  rcases hs with ⟨⟨k', hk'⟩, k, hk⟩ | ⟨h1, h2⟩
  · obtain ⟨j, u1, u2⟩ := clu_U H xb xc T B hk' hJ
      (Set.range fun s => ((nb a b (g k * (c * b) ^ (i k + 2)) s : G) : G ⧸ D))
      ((ncard_range_le _).trans (by simp)) (by omega)
    have cU := clu_unit_U H xb xc T B hk' u1 fun s => ⟨(u2 s).1, (u2 s).2.1⟩
    rcases Nat.even_or_odd (Nat.card (VT a b c D g i neg fun _ => ())) with hp | hp
    · have cB := clu_bool H xb xc T B hk hk' u1 u2
      have e1 := card_VT cU
      have e2 := card_VT cB
      rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1
      rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
      have e3 := card_bags cB
      refine ⟨BagT a b c D g i neg _ _, Set.finite_range _, _, _,
        bags_of_clu H xb xc T B (by simp) cB hJ hm, ?_, fun S h1 h2 h3 => ?_⟩
      · rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e3
        obtain ⟨n, hn⟩ := hp
        exact ⟨n - 2, by omega⟩
      · exact hamilton_bool H I xa xb xc T B cB
          (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3
    · exact unit cU hp
  · -- nothing is exploded and all steps are positive: the number of cycles is `v - 3`
    have cP := clu_unit_P H xb xc T B (k := 0) (by rw [h2]; omega)
    refine unit cP ?_
    have hno : ∀ p q, ¬ Bnd a b c D g i p q := by
      rintro p q ⟨k, j, s, h0, hj, -⟩
      rw [h2] at hj; omega
    have hinj : Function.Injective (Quotient.mk (Bs a b c D g i)) := by
      intro p q h
      rcases (bs_iff H xb xc T B).1 (Quotient.exact h) with h | h | ⟨r, h, -⟩
      exacts [h, absurd h (hno _ _), absurd h (hno _ _)]
    have e1 := card_VT cP
    rw [Set.ncard_image_of_injective _ hinj, Nat.card_eq_fintype_card (α := Unit),
      Fintype.card_unit] at e1
    have e2 : {p | OnC a b c D g i neg p} = Set.range fun k => (g k : G ⧸ D) := by
      ext p
      constructor
      · rintro (⟨k, h⟩ | ⟨k, h, -⟩)
        exacts [⟨k, h.symm⟩, absurd h (h1 k)]
      · rintro ⟨k, h⟩; exact Or.inl ⟨k, h.symm⟩
    have e3 : {p | OnC a b c D g i neg p}.ncard = 4 := by
      rw [e2, ← Set.image_univ, Set.ncard_image_of_injective _ fun k l h => B.inj k l h,
        Set.ncard_univ, Nat.card_zmod]
    have e4 := Set.ncard_add_ncard_compl {p | OnC a b c D g i neg p}
    rw [show {p | OnC a b c D g i neg p}ᶜ = {p | ¬ OnC a b c D g i neg p} from rfl, e3] at e4
    obtain ⟨n, hn⟩ := hv
    exact ⟨n - 2, by omega⟩

end

/-- **Closed chains of 4 hexagons, reduced to a tree on bags.** A finite group is generated by
distinct involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩`. Suppose that there is no closed chain
of at most 3 hexagons (`NoChain 3`; this contains `D ∩ aDa = 1`), that there is one of 4 hexagons,
that two different points have at most `J` common neighbours, that `15000 J ≤ |bc|`, that the Cayley
graph is bipartite and the number of points is even. Then there are a small set `X₀` of points and
an odd number of bags as in Proposition 3 (`Bags`), so that every tree on the bags of hexagons
without a point in `X₀` gives a 2-factor with one cycle. -/
theorem exists_bags {G : Type u} [Group G] [Fintype G] {a b c : G} (I : Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (braid : a * b * a = b * a * b)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hN : NoChain 3 a b (Subgroup.closure {b, c})) (hC : ¬ NoChain 4 a b (Subgroup.closure {b, c}))
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 15000 * J ≤ orderOf (b * c)) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ Subgroup.closure {b, c}))
      (bag : G ⧸ Subgroup.closure {b, c} → W),
      Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (b * c) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b (Subgroup.closure {b, c}) e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ Subgroup.closure {b, c})) S →
        2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := fun h => hN [a] (by simp) (by simp)
    (by simpa using ⟨h, I.a1, I.ab⟩) (by simp [I.a2])
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  generalize Subgroup.closure {b, c} = D at *
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  rw [hcb] at hm ⊢
  have T := lin_of_noChain H hN
  -- the relation
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2, h3, h4, h⟩ : ∃ x₁ x₂ x₃ x₄ : G, (x₁ ∈ D ∧ x₁ ≠ 1 ∧ x₁ ≠ b) ∧
      (x₂ ∈ D ∧ x₂ ≠ 1 ∧ x₂ ≠ b) ∧ (x₃ ∈ D ∧ x₃ ≠ 1 ∧ x₃ ≠ b) ∧ (x₄ ∈ D ∧ x₄ ≠ 1 ∧ x₄ ≠ b) ∧
      a * x₁ * (a * x₂) * (a * x₃) * (a * x₄) = 1 := by
    unfold NoChain at hC
    push Not at hC
    obtain ⟨l, l1, l2, l3, l4⟩ := hC
    have l5 : l.length = 4 := by
      by_contra h
      exact hN l l1 (by omega) l3 l4
    match l, l5 with
    | [x₁, x₂, x₃, x₄], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l3
      exact ⟨x₁, x₂, x₃, x₄, l3.1, l3.2.1, l3.2.2.1, l3.2.2.2, by simpa [mul_assoc] using l4⟩
  obtain ⟨y, adj, hne⟩ := exists_steps H h1 h2 h3 h4 h
  -- `m ≥ 30000`
  obtain ⟨g₀, i₀, neg₀, B₀⟩ := exists_bas H xa xb xc T adj hne
  have J2 := two_le_J H xb xc B₀ hJ
  obtain ⟨g, i, neg, B, hs⟩ := exists_sense H xa xb xc T adj hne (by omega)
  obtain ⟨W, hW, X₀, bag, k1, k2, k3⟩ := bags_of_curve H I xa xb xc T B hJ hm hv hs
  exact ⟨W, hW, X₀, bag, k1, k2, by omega, k3⟩

/-- **Hamilton cycles from Proposition 3.** As `exists_bags`, with no condition on parity; `tree` is
the statement of Proposition 3 for this group. -/
theorem hamilton_cycle_of_trees {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hN : NoChain 3 a b (Subgroup.closure {b, c})) (hC : ¬ NoChain 4 a b (Subgroup.closure {b, c}))
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J) (hm : 15000 * J ≤ orderOf (b * c))
    (tree : ∀ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ Subgroup.closure {b, c}))
      (bag : G ⧸ Subgroup.closure {b, c} → W),
      Bags a (Subgroup.closure {b, c}) X₀ bag (orderOf (b * c)) → Odd (Nat.card W) →
      30000 ≤ orderOf (b * c) →
      ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b (Subgroup.closure {b, c}) e, p ∉ X₀) ∧
        JoinsV a b (fun x : G => bag (x : G ⧸ Subgroup.closure {b, c})) S ∧
        2 * S.card + 1 ≤ Nat.card W) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨W, hW, X₀, bag, k1, k2, k3, k4⟩ := exists_bags I hgen braid hbip hv hN hC hJ hm
  obtain ⟨S, s1, s2, s3⟩ := tree W hW X₀ bag k1 k2 k3
  obtain ⟨col, h1, h2⟩ := k4 S s1 s2 s3
  exact I.hamiltonian h1 h2

end ShortChains
