import ShortChains.Main
import BagTree.Tree
import ManyNeighbours.Lines

/-! Points and hexagons without 3-chains, and the bags of a closed chain of 4 hexagons, without a
condition on common neighbours (`MANY_NEIGHBOURS.md`, section 3). -/

namespace ManyNeighbours

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- the hexagons -/
abbrev Hx (a b : G) : Type u := G ⧸ Subgroup.closure {a, b}

/-- the points of a hexagon -/
noncomputable def trh [Fintype G] (a b : G) (D : Subgroup G) (h : Hx a b) : Finset (G ⧸ D) :=
  Finset.univ.filter fun p => On a b D p h

section
variable [Fintype G]

lemma mem_trh {p : G ⧸ D} {h : Hx a b} : p ∈ trh a b D h ↔ On a b D p h := by
  unfold trh; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

variable (H : Pts a b c D)
include H

lemma trh_hx (e : G) : trh a b D (hx a b e) = tri a b D e := by
  ext p; rw [mem_trh, mem_tri_hx H]; rfl

variable (xb : χ b = -1) (xc : χ c = -1)
include xb xc

/-- A point is on exactly `m` hexagons. -/
lemma deg_hx (p : G ⧸ D) :
    (Finset.univ.filter fun h : Hx a b => p ∈ trh a b D h).card = orderOf (c * b) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  conv_rhs => rw [← Finset.card_range (orderOf (c * b))]
  symm
  refine Finset.card_bij (fun j _ => hx a b (x * (c * b) ^ j)) (fun j _ => ?_) (fun j hj l hl h => ?_)
    fun h hh => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_trh.2 ⟨_, rfl, p_pow H _ _⟩⟩
  · exact hx_num H xb xc (Finset.mem_range.1 hj) (Finset.mem_range.1 hl) h
  · obtain ⟨y, rfl, hy⟩ := mem_trh.1 (Finset.mem_filter.1 hh).2
    obtain ⟨j, hj, rfl | rfl⟩ := mem_coset H hy
    · exact ⟨j, Finset.mem_range.2 hj, rfl⟩
    · rw [← pow_b H, hx_b H]
      by_cases h : j + 1 = orderOf (c * b)
      · refine ⟨0, Finset.mem_range.2 (orderOf_pos _), ?_⟩
        rw [h, pow_orderOf_eq_one, pow_zero]
      · exact ⟨j + 1, Finset.mem_range.2 (by omega), rfl⟩

variable (T : Lin (On a b D))
include T

theorem geo : Geo (trh a b D) (orderOf (c * b)) := by
  refine ⟨fun h => ?_, fun p => (deg_hx H xb xc p).le, fun h1 h2 h3 h4 h5 => ?_,
    fun h1 h2 h3 a1 a2 a3 a4 a5 a6 => ?_⟩
  · obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
    exact (congrArg Finset.card (trh_hx H e)).trans (H.tri_card e)
  · exact T.two h1 (mem_trh.1 h2) (mem_trh.1 h3) (mem_trh.1 h4) (mem_trh.1 h5)
  · exact T.tri h1 h2 h3 (mem_trh.1 a1) (mem_trh.1 a2) (mem_trh.1 a3) (mem_trh.1 a4) (mem_trh.1 a5)
      (mem_trh.1 a6)

end

lemma cut_hx [Fintype G] (H : Pts a b c D) (hF : BagTree.Free a D)
    (hD : Nat.card D = 2 * orderOf (c * b)) (C : Finset (G ⧸ D))
    (h1 : orderOf (c * b) ≤ 100 * C.card) (h2 : orderOf (c * b) ≤ 100 * Cᶜ.card) :
    orderOf (c * b) * orderOf (c * b) ≤ 200 * (Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C).card := by
  have h3 := BagTree.cr_big' H hF hD C h1 (h2.trans (le_of_eq (by congr!)))
  set L := Finset.univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ C) ∧ ∃ p ∈ trh a b D t, p ∉ C
  have h4 : cr a b D C ≤ L.card * 6 := by
    have h5 : cr a b D C = (Finset.univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ C) ∧
        ∃ p ∈ tri a b D e, p ∉ C).card := by rw [Explode.cr_def]
    rw [h5, Finset.card_eq_sum_card_fiberwise (f := fun e => hx a b e) (t := L)]
    · refine Finset.sum_le_card_nsmul _ _ 6 fun h _ => ?_
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
      refine (Finset.card_le_card fun x hx' => ?_).trans (card_hx H e)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx').2⟩
    · intro e he
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [trh_hx H]; exact this
  have h6 : orderOf (c * b) * (orderOf (c * b) * 6) = 6 * (orderOf (c * b) * orderOf (c * b)) := by
    ring
  omega

/-! ### The bags of a curve -/

section
variable {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (hZ : Fintype.card Z ≤ 2)
  (K : Clu a b c D g i neg f e)

noncomputable instance : Fintype (BagT a b c D g i neg f e) :=
  @Fintype.ofFinite _ (Set.finite_range _)

/-- the points to avoid -/
noncomputable def Xf (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (e : Z → G) : Finset (G ⧸ D) :=
  (Set.toFinite (X0 a b c D g i neg e)).toFinset

omit [Fintype Z] in
lemma mem_Xf {p : G ⧸ D} : p ∈ Xf a b c D g i neg e ↔ p ∈ X0 a b c D g i neg e := by
  simp [Xf]

/-- the bag of a band -/
noncomputable def lbd (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (f : G ⧸ D → Z) (e : Z → G) (q : Σ k, Fin (i k)) :
    BagT a b c D g i neg f e :=
  bagOf a b c D g i neg f e ((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) true : G) : G ⧸ D)

include H xb xc T B

omit [Fintype Z] in
/-- Points of a component have one bag. -/
lemma bag_same {p q : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) (hq : ¬ OnC a b c D g i neg q)
    (h : (Bs a b c D g i) p q) :
    bagOf a b c D g i neg f e p = bagOf a b c D g i neg f e q := by
  refine Subtype.ext ?_
  simp only [bagOf]
  rw [lab_off f hp, lab_off f hq, Quotient.sound h]

omit [Fintype Z] in
/-- The bag of a band is the bag of its ends. -/
lemma lbd_eq {k : ZMod 4} {p q : G ⧸ D} (h : BK a b c D g i k p q) : ∃ j : Fin (i k),
    p = (nb a b (g k * (c * b) ^ (j.1 + 1)) true : G) ∧ q = (nb a b (g k * (c * b) ^ (j.1 + 1)) false : G) ∨
      p = (nb a b (g k * (c * b) ^ (j.1 + 1)) false : G) ∧
        q = (nb a b (g k * (c * b) ^ (j.1 + 1)) true : G) := by
  obtain ⟨j, s, h0, hj, h1, h2⟩ := h
  refine ⟨⟨j - 1, by omega⟩, ?_⟩
  simp only [Nat.sub_add_cancel h0]
  cases s
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

omit [Fintype Z] in
lemma band_bag {k : ZMod 4} {p q : G ⧸ D} (h : BK a b c D g i k p q) :
    ∃ j : Fin (i k), lbd a b c D g i neg f e ⟨k, j⟩ = bagOf a b c D g i neg f e p := by
  have h1 : Bnd a b c D g i p q := ⟨k, h⟩
  have h2 := Bnd.off H xb xc T B h1
  have h3 := Bnd.off H xb xc T B h1.symm
  obtain ⟨j, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩ := lbd_eq H xb xc T B h
  · exact ⟨j, by rw [lbd, ← h4]⟩
  · exact ⟨j, by rw [lbd, ← h5]; exact bag_same H xb xc T B h3 h2 ((bs_iff H xb xc T B).2 (Or.inr (Or.inl h1.symm)))⟩

include K

/-- the bags of the cluster points -/
noncomputable def clb (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (f : G ⧸ D → Z) (e : Z → G) (x : BagT a b c D g i neg f e) : ℕ :=
  (Finset.univ.filter fun q : Z × Bool => bagOf a b c D g i neg f e (tp a b D e q) = x).card

/-- the number of bands of a bag, for bands at the points `P_k`, `k ∈ S` -/
noncomputable def nbd (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (f : G ⧸ D → Z) (e : Z → G) (S : Finset (ZMod 4))
    (x : BagT a b c D g i neg f e) : ℕ :=
  (Finset.univ.filter fun q : Σ k, Fin (i k) => q.1 ∈ S ∧ lbd a b c D g i neg f e q = x).card

omit [Fintype Z] in
/-- Three points of one component: two bands at one point. -/
lemma two_bands_of {p q r : G ⧸ D} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r)
    (hpq : (Bs a b c D g i) p q) (hqr : (Bs a b c D g i) q r) :
    ∃ s t t', (Bs a b c D g i) p s ∧ Bnd a b c D g i s t ∧ Bnd a b c D g i s t' ∧ t ≠ t' := by
  rcases (bs_iff H xb xc T B).1 hpq with h | h | ⟨s, h, h'⟩
  · exact absurd h h1
  · rcases (bs_iff H xb xc T B).1 hqr with h' | h' | ⟨s, h', h''⟩
    · exact absurd h' h2
    · exact ⟨q, p, r, hpq, h.symm, h', h3⟩
    · exact ⟨s, q, r, (Bs a b c D g i).trans hpq
        ((bs_iff H xb xc T B).2 (Or.inr (Or.inl h'))), h'.symm, h'', h2⟩
  · exact ⟨s, p, q, (bs_iff H xb xc T B).2 (Or.inr (Or.inl h)), h.symm, h', h1⟩

/-- **The size of a bag**: the bags of the cluster points, or the bands. -/
lemma bag_size {k₀ k₁ : ZMod 4} (hk : ∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁)
    (x : BagT a b c D g i neg f e) :
    (bp (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤ clb a b c D g i neg f e x ∨
    (bp (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤
      1 + nbd a b c D g i neg f e Finset.univ x ∧
    (bp (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤
      2 + nbd a b c D g i neg f e {k₀, k₁} x ∧
    (bp (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) x).card ≤ 3 := by
  set Q := bp (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) x with hQ
  have mQ : ∀ {p}, p ∈ Q → p ∉ X0 a b c D g i neg e ∧ bagOf a b c D g i neg f e p = x :=
    fun {p} hp => ⟨fun h => (mem_bp.1 hp).1 (mem_Xf.2 h), (mem_bp.1 hp).2⟩
  by_cases hc : ∃ p ∈ Q, p ∈ Set.range (tp a b D e)
  · left
    obtain ⟨p, hp, q, hq⟩ := hc
    have h1 : Q ⊆ (Finset.univ.filter fun q : Z × Bool =>
        bagOf a b c D g i neg f e (tp a b D e q) = x).image (tp a b D e) := by
      intro r hr
      have h2 : r ∈ Set.range (tp a b D e) := by
        rcases bag_eq K (mQ hp).1 (mQ hr).1 ((mQ hp).2.trans (mQ hr).2.symm) with h | h
        · exact h.2
        · by_contra hcon
          exact (mQ hr).1 (Or.inr ⟨q, by rw [hq]; exact (Bs a b c D g i).symm h,
            fun h' => hcon ⟨q, h'.symm⟩⟩)
      obtain ⟨q', rfl⟩ := h2
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (mQ hr).2⟩)
    exact (Finset.card_le_card h1).trans Finset.card_image_le
  right
  push Not at hc
  have hB : ∀ p ∈ Q, ∀ q ∈ Q, (Bs a b c D g i) p q := fun p hp q hq =>
    (bag_eq K (mQ hp).1 (mQ hq).1 ((mQ hp).2.trans (mQ hq).2.symm)).resolve_left
      fun h => hc p hp h.1
  have offQ : ∀ p ∈ Q, ¬ OnC a b c D g i neg p := fun p hp h => (mQ hp).1 (Or.inl h)
  have h3 : Q.card ≤ 3 := by
    rcases Q.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · rw [h]; simp
    · have h1 := three_points H xb xc T B p
      rw [BagTree.ncard_setOf] at h1
      exact (Finset.card_le_card fun q hq =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hB p hp q hq⟩).trans h1
  -- a band of the component is a band of the bag
  have hband : ∀ p ∈ Q, ∀ s t k, (Bs a b c D g i) p s → BK a b c D g i k s t →
      ∃ j : Fin (i k), lbd a b c D g i neg f e ⟨k, j⟩ = x := by
    intro p hp s t k h1 h2
    obtain ⟨j, hj⟩ := band_bag (f := f) (e := e) (neg := neg) H xb xc T B h2
    refine ⟨j, hj.trans ?_⟩
    rw [← (mQ hp).2]
    exact bag_same H xb xc T B (BK.off H xb xc T B h2) (offQ p hp) ((Bs a b c D g i).symm h1)
  refine ⟨?_, ?_, h3⟩
  · rcases (by omega : Q.card ≤ 1 ∨ Q.card = 2 ∨ Q.card = 3) with h | h | h
    · omega
    · obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.1 h
      have hp : p ∈ Q := by rw [he]; simp
      have hq : q ∈ Q := by rw [he]; simp
      obtain ⟨s, t, k, h1, h2⟩ : ∃ s t k, (Bs a b c D g i) p s ∧ BK a b c D g i k s t := by
        rcases (bs_iff H xb xc T B).1 (hB p hp q hq) with h | ⟨k, h⟩ | ⟨r, ⟨k, h⟩, -⟩
        exacts [absurd h hpq, ⟨p, q, k, (Bs a b c D g i).refl _, h⟩,
          ⟨p, r, k, (Bs a b c D g i).refl _, h⟩]
      obtain ⟨j, hj⟩ := hband p hp s t k h1 h2
      have : 0 < nbd a b c D g i neg f e Finset.univ x :=
        Finset.card_pos.2 ⟨⟨k, j⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hj⟩⟩
      omega
    · obtain ⟨p, q, r, h1, h2, h3, he⟩ := Finset.card_eq_three.1 h
      have hp : p ∈ Q := by rw [he]; simp
      have hq : q ∈ Q := by rw [he]; simp
      have hr : r ∈ Q := by rw [he]; simp
      obtain ⟨s, t, t', a1, ⟨k, a2⟩, ⟨k', a3⟩, a4⟩ := two_bands_of H xb xc T B K h1 h3 h2
        (hB p hp q hq) (hB q hq r hr)
      have hkk : k' ≠ k := by
        rcases BK.k H xb xc T B a2 a3 with ⟨-, h⟩ | h
        · exact absurd h a4
        · rw [h]; exact (s1 k).2.1
      obtain ⟨j, hj⟩ := hband p hp s t k a1 a2
      obtain ⟨j', hj'⟩ := hband p hp s t' k' a1 a3
      have : 1 < nbd a b c D g i neg f e Finset.univ x := by
        rw [nbd, Finset.one_lt_card]
        exact ⟨⟨k, j⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hj⟩, ⟨k', j'⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hj'⟩,
          fun h => hkk (congrArg Sigma.fst h).symm⟩
      omega
  · rcases (by omega : Q.card ≤ 2 ∨ Q.card = 3) with h | h
    · omega
    · obtain ⟨p, q, r, h1, h2, h3, he⟩ := Finset.card_eq_three.1 h
      have hp : p ∈ Q := by rw [he]; simp
      have hq : q ∈ Q := by rw [he]; simp
      have hr : r ∈ Q := by rw [he]; simp
      obtain ⟨s, t, t', a1, ⟨k, a2⟩, ⟨k', a3⟩, a4⟩ := two_bands_of H xb xc T B K h1 h3 h2
        (hB p hp q hq) (hB q hq r hr)
      have hkk : k' = k + 2 := by
        rcases BK.k H xb xc T B a2 a3 with ⟨-, h⟩ | h
        · exact absurd h a4
        · exact h
      obtain ⟨j, hj⟩ := hband p hp s t k a1 a2
      obtain ⟨j', hj'⟩ := hband p hp s t' k' a1 a3
      have : 0 < nbd a b c D g i neg f e {k₀, k₁} x := by
        refine Finset.card_pos.2 ?_
        have hm : k ∈ ({k₀, k₁} : Finset (ZMod 4)) ∨ k' ∈ ({k₀, k₁} : Finset (ZMod 4)) := by
          rw [hkk]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hk k with h | h | h | h <;> simp [h]
        rcases hm with hm | hm
        · exact ⟨⟨k, j⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, hj⟩⟩
        · exact ⟨⟨k', j'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, hj'⟩⟩
      omega

omit H xb xc T B K in
lemma sum_clb : ∑ x, clb a b c D g i neg f e x = Fintype.card Z * 2 := by
  simp only [clb]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool]

omit H xb xc T B K [Fintype Z] in
lemma sum_nbd (S : Finset (ZMod 4)) : ∑ x, nbd a b c D g i neg f e S x = ∑ k ∈ S, i k := by
  simp only [nbd, ← Finset.filter_filter]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have : (Finset.univ.filter fun q : Σ k, Fin (i k) => q.1 ∈ S) =
      S.sigma fun k => (Finset.univ : Finset (Fin (i k))) := by
    ext q; simp
  rw [this, Finset.card_sigma]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.card_univ, Fintype.card_fin]

include hZ

/-- **The bags of the curve satisfy the hypotheses of the tree theorem.** -/
theorem bagged (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 1000000 ≤ orderOf (c * b)) {k₀ k₁ : ZMod 4} (hkk : k₀ ≠ k₁)
    (hk : ∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁)
    (h2 : ∑ k, i k ≤ 2 * orderOf (c * b))
    (h3 : 1000 * (i k₀ + i k₁ + 4) ≤ 514 * orderOf (c * b)) :
    Bagged (fun t : {t : Hx a b // Usable (trh a b D) (Xf a b c D g i neg e)
      (bagOf a b c D g i neg f e) t} => trh a b D t.1) (Xf a b c D g i neg e)
      (bagOf a b c D g i neg f e) (orderOf (c * b)) := by
  have cX : (Xf a b c D g i neg e).card ≤ 16 := by
    rw [Xf, ← Set.ncard_eq_toFinset_card (X0 a b c D g i neg e)]; exact card_X0 H xb xc T B hZ
  have hsz := bag_size H xb xc T B K hk
  have s1 : ∑ x, clb a b c D g i neg f e x ≤ 4 := by rw [sum_clb]; omega
  have G0 := geo H xb xc T
  have hmem : ∀ q, tp a b D e q ∉ X0 a b c D g i neg e := by
    rintro q (h | ⟨q', h1, h2⟩)
    · exact K.off q h
    · exact h2 (by rw [K.sep _ _ h1])
  refine toBagged G0 hm (deg_hx H xb xc) ?_ (cut_hx H hF hD) cX ?_ (fun x => ?_) (fun p hp => ?_)
    ?_ ?_ ?_
  · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rwa [BagTree.nbrs_card' H hF hD] at h1
  · -- every bag has a point
    rintro ⟨_, p, rfl⟩
    simp only [mem_Xf]
    by_cases hp : p ∈ X0 a b c D g i neg e
    · rcases hp with hp | ⟨q, h1, -⟩
      · refine ⟨tp a b D e (f p, true), hmem _, Subtype.ext ?_⟩
        simp only [bagOf]
        rw [lab_off f (K.off _), con_true K, ShortChains.lab_on f hp]
        rfl
      · refine ⟨tp a b D e q, hmem _, Subtype.ext ?_⟩
        simp only [bagOf]
        by_cases h2 : OnC a b c D g i neg p
        · exfalso
          rcases (bs_iff H xb xc T B).1 h1 with h3 | h3 | ⟨r, h3, -⟩
          · exact K.off q (h3 ▸ h2)
          · exact Bnd.off H xb xc T B h3 h2
          · exact Bnd.off H xb xc T B h3 h2
        · rw [lab_off f (K.off _), lab_off f h2]
          congr 2
          exact (Quotient.sound h1).symm
    · exact ⟨p, hp, rfl⟩
  · rcases hsz x with h | ⟨-, -, h⟩
    · exact h.trans ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans s1)
    · omega
  · -- lines that are not usable
    set Y := (Xf a b c D g i neg e ∪ (Finset.univ.image (tp a b D e))).erase p with hY
    have hYc : Y.card ≤ 20 := by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ((Finset.card_union_le _ _).trans ?_)
      have := (Finset.card_image_le (s := (Finset.univ : Finset (Z × Bool))) (f := tp a b D e))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at this
      omega
    have h1 : (Finset.univ.filter fun t => p ∈ trh a b D t ∧ ¬ Usable (trh a b D)
        (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) t) ⊆
        Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨-, hpt, hu⟩ := Finset.mem_filter.1 ht
      have key : ∀ q ∈ trh a b D t, q ≠ p → (q ∈ Xf a b c D g i neg e ∨ q ∈ Set.range (tp a b D e)) →
          t ∈ Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
        intro q hq hqp h
        refine Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hqp, Finset.mem_union.2 (h.imp id ?_)⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt, hq⟩⟩
        rintro ⟨r, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      by_cases hx : ∃ q ∈ trh a b D t, q ∈ Xf a b c D g i neg e
      · obtain ⟨q, hq, h⟩ := hx
        exact key q hq (fun h' => hp (h' ▸ h)) (Or.inl h)
      push Not at hx
      have hxn := hx
      clear hx
      obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
          bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e r ∧ q ≠ r := by
        by_contra hcon
        push Not at hcon
        exact hu ⟨hxn, hcon⟩
      rcases bag_eq K (fun h => hxn q hq (mem_Xf.2 h)) (fun h => hxn r hr (mem_Xf.2 h)) hqr with
        ⟨h2, h3⟩ | h2
      · by_cases hqp : q = p
        · exact key r hr (fun h => hne (hqp.trans h.symm)) (Or.inr h3)
        · exact key q hq hqp (Or.inr h2)
      · -- an exploded hexagon contains a point of the curve
        exfalso
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
        refine sep H xb xc T B (e := x) (fun k j h0 hj h4 => ?_) hne (mem_trh.1 hq) (mem_trh.1 hr) h2
        refine hxn (g k : G ⧸ D) (mem_trh.2 ?_) (mem_Xf.2 (Or.inl (Or.inl ⟨k, rfl⟩)))
        change On a b D _ (hx a b x)
        rw [h4]; exact onP H xb xc B k j
    refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le.trans
      (Finset.sum_le_card_nsmul _ _ 1 fun q hq => ?_)).trans (by rw [smul_eq_mul]; omega))
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, a3, a4⟩ := Finset.mem_filter.1 ht'
    exact G0.two (Finset.mem_erase.1 hq).1.symm a1 a2 a3 a4
  · have h4 := sum_nbd (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f)
      (e := e) Finset.univ
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      ((Finset.sum_add_distrib (f := fun x => nbd a b c D g i neg f e Finset.univ x)
        (g := fun x => clb a b c D g i neg f e x)).trans_le (Nat.add_le_add (h4.trans_le h2) s1))
    rcases hsz x with h | ⟨h, -, -⟩ <;> omega
  · have h4 := sum_nbd (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f)
      (e := e) {k₀, k₁}
    rw [Finset.sum_pair hkk] at h4
    refine le_trans (Nat.mul_le_mul_left 1000 ?_) h3
    refine le_trans (Finset.sum_le_sum fun x _ => ?_)
      ((Finset.sum_add_distrib (f := fun x => nbd a b c D g i neg f e {k₀, k₁} x)
        (g := fun x => clb a b c D g i neg f e x)).trans_le (Nat.add_le_add h4.le s1))
    rcases hsz x with h | ⟨-, h, -⟩ <;> omega
  · refine le_trans (Finset.sum_le_sum fun x _ => ?_) s1
    rcases hsz x with h | ⟨-, -, h⟩ <;> omega

omit hZ K xb xc T B in
/-- A tree of usable lines gives a set of elements that joins the bags. -/
lemma joins_of_forest {V : Type u} [Fintype V] {X : Finset (G ⧸ D)} {bag : G ⧸ D → V}
    {S : Finset {t : Hx a b // Usable (trh a b D) X bag t}}
    (hS : IsForest (fun t : {t : Hx a b // Usable (trh a b D) X bag t} =>
      (trh a b D t.1).image bag) S) (hc : 2 * S.card + 1 = Fintype.card V) :
    ∃ S' : Finset G, (∀ e ∈ S', ∀ p ∈ tri a b D e, p ∉ X) ∧
      JoinsV a b (fun x : G => bag (x : G ⧸ D)) S' ∧ 2 * S'.card + 1 ≤ Nat.card V := by
  have hrep : ∀ t : {t : Hx a b // Usable (trh a b D) X bag t}, hx a b t.1.out = t.1 :=
    fun t => QuotientGroup.out_eq' t.1
  have htri : ∀ t : {t : Hx a b // Usable (trh a b D) X bag t}, trh a b D t.1 = tri a b D t.1.out :=
    fun t => by rw [← trh_hx H, hrep]
  refine ⟨S.image fun t => t.1.out, ?_, ?_, ?_⟩
  · intro x hx' p hp
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [← htri] at hp
    exact t.2.1 p hp
  · intro Q hQ
    have h1 : classes (joinS (fun t : {t : Hx a b // Usable (trh a b D) X bag t} =>
        (trh a b D t.1).image bag) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (fun t : {t : Hx a b // Usable (trh a b D) X bag t} =>
        (trh a b D t.1).image bag) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ t.1.out (Finset.mem_image_of_mem _ he)
      have key : ∀ x ∈ (trh a b D t.1).image bag, Q (bag (t.1.out : G ⧸ D)) x := by
        intro x hxe
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hxe
        rw [htri] at hp
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [Q.refl _, q1, q2]
      exact Q.trans (Q.symm (key x hxe)) (key y hye)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · rw [Nat.card_eq_fintype_card, ← hc]
    have := Finset.card_image_le (s := S) (f := fun t => t.1.out)
    omega

end

end ManyNeighbours
