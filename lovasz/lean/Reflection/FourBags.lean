import Reflection.Four

/-! Theorem B of `ODD_OVERLAP.md` for 4-chains, second part: the bags (as in `SmallTurns.Reduce`),
and the lift to `G`. -/

namespace OddShort.Four

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (OddNormal Ker pull pull_valid pull_iff pull_same pull_ker pull_down Circle)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop} {l₀ : ZMod 4} {σ : Prop}

/-- The bags: the clean points and pairs without the first points of the clusters. -/
abbrev Wt (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    (l₀ : ZMod 4) (σ : Prop) (e : Sp a b c D g i neg l₀ σ → G) : Type u :=
  {A : Cl a b c D g i neg // ∀ z, A.1 ≠ cl a b c D g i (nb a b (e z) false : G)}

section
variable {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)

include K

/-- The vertex of a cluster point. -/
def cv (z : Sp a b c D g i neg l₀ σ) (s : Bool) : Cl a b c D g i neg :=
  ⟨cl a b c D g i (nb a b (e z) s : G), _, (K.ho z).cln s, rfl⟩

/-- The bag of the cluster of `z`. -/
def wz (_H : Pts a b c D) (z : Sp a b c D g i neg l₀ σ) : Wt a b c D g i neg l₀ σ e :=
  ⟨cv K z true, fun z' h => by have := (K.inj h).2; cases this⟩

/-- Each cluster is contracted. -/
noncomputable def ph (H : Pts a b c D) :
    Vt a b c D g i neg l₀ σ → Wt a b c D g i neg l₀ σ e := fun x => match x with
  | Sum.inr z => wz K H z
  | Sum.inl A => if h : ∃ z, A.1 = cl a b c D g i (nb a b (e z) false : G) then wz K H h.choose
    else ⟨A, by push Not at h; exact h⟩

/-- The bag of a point; `z₀` is used for the points where it plays no role. -/
noncomputable def bag3 (H : Pts a b c D) (z₀ : Sp a b c D g i neg l₀ σ) (p : G ⧸ D) :
    Wt a b c D g i neg l₀ σ e :=
  if h : Dirty a b c D g i neg p then wz K H z₀ else ph K H (Sum.inl ⟨_, p, h, rfl⟩)

lemma ph_false (H : Pts a b c D) {A : Cl a b c D g i neg} {z : Sp a b c D g i neg l₀ σ}
    (h : A.1 = cl a b c D g i (nb a b (e z) false : G)) : ph K H (Sum.inl A) = wz K H z := by
  have h1 : ∃ z, A.1 = cl a b c D g i (nb a b (e z) false : G) := ⟨z, h⟩
  simp only [ph]
  rw [dite_eq_left h1, ← (K.inj (h.symm.trans h1.choose_spec)).1]

lemma ph_other (H : Pts a b c D) {A : Cl a b c D g i neg}
    (h : ∀ z, A.1 ≠ cl a b c D g i (nb a b (e z) false : G)) :
    ph K H (Sum.inl A) = ⟨A, h⟩ := by
  simp only [ph]
  rw [dite_eq_right (by push Not; exact h)]

/-- **The number of vertices and of bags.** -/
theorem card_bags3 [Finite G] (_H : Pts a b c D) : Nat.card (Vt a b c D g i neg l₀ σ) =
    Nat.card (Wt a b c D g i neg l₀ σ e) + 2 * Nat.card (Sp a b c D g i neg l₀ σ) := by
  let F : Wt a b c D g i neg l₀ σ e ⊕ Sp a b c D g i neg l₀ σ → Cl a b c D g i neg := fun x =>
    match x with
    | Sum.inl A => A.1
    | Sum.inr z => cv K z false
  have hF : Function.Bijective F := by
    constructor
    · rintro (A | z) (A' | z') h <;> simp only [F] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (Subtype.ext_iff.1 h) (A.2 z')
      · exact absurd (Subtype.ext_iff.1 h).symm (A'.2 z)
      · exact congrArg Sum.inr (K.inj (Subtype.ext_iff.1 h)).1
    · intro A
      by_cases h : ∃ z, A.1 = cl a b c D g i (nb a b (e z) false : G)
      · obtain ⟨z, h⟩ := h
        exact ⟨Sum.inr z, Subtype.ext h.symm⟩
      · push Not at h
        exact ⟨Sum.inl ⟨A, h⟩, rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective F hF)
  have f1 : Finite (Cl a b c D g i neg) := inferInstance
  have f2 : Finite (Sp a b c D g i neg l₀ σ) := inferInstance
  rw [Nat.card_sum] at h
  rw [Nat.card_sum, ← h]; ring

/-- Two clean points of one bag: they are one point, or a pair, or in one cluster. -/
lemma bag3_eq (H : Pts a b c D) {z₀ : Sp a b c D g i neg l₀ σ} {p q : G ⧸ D}
    (hp : ¬ Dirty a b c D g i neg p) (hq : ¬ Dirty a b c D g i neg q)
    (h : bag3 K H z₀ p = bag3 K H z₀ q) :
    (∃ z s s', p ∈ cl a b c D g i (nb a b (e z) s : G) ∧ q ∈ cl a b c D g i (nb a b (e z) s' : G)) ∨
      cl a b c D g i p = cl a b c D g i q := by
  unfold bag3 at h
  rw [dite_eq_right hp, dite_eq_right hq] at h
  have hw : ∀ z, (wz K H z).1.1 = cl a b c D g i (nb a b (e z) true : G) := fun z => rfl
  have mem : ∀ {p : G ⧸ D} {A}, cl a b c D g i p = A → p ∈ A := fun h => h ▸ Or.inl rfl
  by_cases c1 : ∃ z, cl a b c D g i p = cl a b c D g i (nb a b (e z) false : G) <;>
    by_cases c2 : ∃ z, cl a b c D g i q = cl a b c D g i (nb a b (e z) false : G)
  · obtain ⟨z, c1⟩ := c1
    obtain ⟨z', c2⟩ := c2
    rw [ph_false K H c1, ph_false K H c2] at h
    have h1 := congrArg (fun w => w.1.1) h
    simp only [hw] at h1
    obtain rfl := (K.inj h1).1
    exact Or.inl ⟨z, false, false, mem c1, mem c2⟩
  · obtain ⟨z, c1⟩ := c1
    push Not at c2
    rw [ph_false K H c1, ph_other K H c2] at h
    have h1 := congrArg (fun w => w.1.1) h
    simp only [hw] at h1
    exact Or.inl ⟨z, false, true, mem c1, mem h1.symm⟩
  · obtain ⟨z, c2⟩ := c2
    push Not at c1
    rw [ph_false K H (A := ⟨_, q, hq, rfl⟩) c2, ph_other K H c1] at h
    have h1 := congrArg (fun w => w.1.1) h
    simp only [hw] at h1
    exact Or.inl ⟨z, true, false, mem h1, mem c2⟩
  · push Not at c1 c2
    rw [ph_other K H c1, ph_other K H c2] at h
    exact Or.inr (congrArg (fun w => w.1.1) h)

end

/-! ### (B1) and (B2) -/

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)

include xa xb xc T B I in
/-- **(B1) and (B2) hold for the bags of a 3-chain.** -/
theorem bags3 [Finite G] {J : ℕ} (hJ : Common a D J)
    (hm : 500000 * J ≤ orderOf (c * b)) (z₀ : Sp a b c D g i neg l₀ σ)
    (cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ 80 * J + 41) :
    Bags a D (Set.toFinite {p | Dirty a b c D g i neg p}).toFinset (bag3 K H z₀)
      (orderOf (c * b)) := by
  have J1 := one_le_common H hJ
  have cX := card_dirty H xb xc T B hJ
  have hSf : Finite (Sp a b c D g i neg l₀ σ) := inferInstance
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
  rw [Nat.card_eq_fintype_card] at cS
  -- a clean point has at most one partner
  have two : ∀ {p}, ¬ Dirty a b c D g i neg p → (cl a b c D g i p).ncard ≤ 2 := by
    intro p hp
    have hs : ∃ q₀, cl a b c D g i p ⊆ {p, q₀} := by
      by_cases h1 : ∃ q₀, Bd a b c D g i p q₀
      · obtain ⟨q₀, h1⟩ := h1
        exact ⟨q₀, fun q hq => hq.imp id fun h => (((clean_iff.1 hp).2 q₀ h1).2.1 q h)⟩
      · push Not at h1
        exact ⟨p, fun q hq => Or.inl (hq.resolve_right (h1 q))⟩
    obtain ⟨q₀, hs⟩ := hs
    have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
    have h2 := Set.ncard_insert_le p {q₀}
    rw [Set.ncard_singleton] at h2
    omega
  have cln : ∀ z s {q}, q ∈ cl a b c D g i (nb a b (e z) s : G) →
      cl a b c D g i q = cl a b c D g i (nb a b (e z) s : G) := by
    rintro z s q (rfl | h)
    · rfl
    · exact (cl_band h ((K.ho z).cln s)).symm
  refine ⟨?_, fun x => ?_, fun p hp => ?_, ?_, ?_⟩
  · rintro ⟨⟨_, p, hp, rfl⟩, hA⟩
    simp only [Set.Finite.mem_toFinset]
    refine ⟨p, hp, ?_⟩
    unfold bag3
    rw [dite_eq_right hp, ph_other K H hA]
  · simp only [Set.Finite.mem_toFinset]
    by_cases h0 : ∃ p, ¬ Dirty a b c D g i neg p ∧ bag3 K H z₀ p = x
    swap
    · have : {p | p ∉ {p | Dirty a b c D g i neg p} ∧ bag3 K H z₀ p = x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun p hp => h0 ⟨p, hp⟩
      rw [this, Set.ncard_empty]; exact Nat.zero_le _
    obtain ⟨p, hp, hpx⟩ := h0
    by_cases hz : ∃ z s, p ∈ cl a b c D g i (nb a b (e z) s : G)
    · obtain ⟨z, s, hz⟩ := hz
      have h1 : {p | p ∉ {p | Dirty a b c D g i neg p} ∧ bag3 K H z₀ p = x} ⊆
          cl a b c D g i (nb a b (e z) false : G) ∪ cl a b c D g i (nb a b (e z) true : G) := by
        intro q hq
        have : ∃ s, q ∈ cl a b c D g i (nb a b (e z) s : G) := by
          rcases bag3_eq K H hp hq.1 (hpx.trans hq.2.symm) with ⟨z', s₁, s₂, h1, h2⟩ | h
          · obtain rfl := (K.inj ((cln z s hz).symm.trans (cln z' s₁ h1))).1
            exact ⟨s₂, h2⟩
          · exact ⟨s, by rw [← cln z s hz, h]; exact Or.inl rfl⟩
        obtain ⟨s', h⟩ := this
        cases s'
        exacts [Or.inl h, Or.inr h]
      have h2 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h3 := two ((K.ho z).cln false)
      have h4 := two ((K.ho z).cln true)
      exact h2.trans (by omega)
    · refine (Set.ncard_le_ncard (t := cl a b c D g i p) (fun q hq => ?_) (Set.toFinite _)).trans
        ((two hp).trans (by omega))
      rcases bag3_eq K H hp hq.1 (hpx.trans hq.2.symm) with ⟨z', s₁, s₂, h1, h2⟩ | h
      · exact absurd ⟨z', s₁, h1⟩ hz
      · exact cl_eq h
  · simp only [Set.Finite.mem_toFinset] at hp ⊢
    have h : {q | Nb a D p q ∧ (q ∈ {p | Dirty a b c D g i neg p} ∨
        ∃ r, r ∉ {p | Dirty a b c D g i neg p} ∧ r ≠ q ∧ bag3 K H z₀ r = bag3 K H z₀ q)} ⊆
        ({p | Dirty a b c D g i neg p} ∪
          Set.range fun t : Sp a b c D g i neg l₀ σ × Bool => ((nb a b (e t.1) t.2 : G) : G ⧸ D)) ∪
          ⋃ k, {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q} := by
      rintro q ⟨h1, h2⟩
      by_cases hq : Dirty a b c D g i neg q
      · exact Or.inl (Or.inl hq)
      obtain ⟨r, hr, hrq, hb⟩ := h2.resolve_left hq
      rcases bag3_eq K H hq hr hb.symm with ⟨z, s, s', h3 | ⟨k, h4⟩, -⟩ | h3
      · exact Or.inl (Or.inr ⟨(z, s), h3.symm⟩)
      · exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, BK3.nbr H xb xc T B h4.symm⟩)
      · obtain ⟨k, h4⟩ := (cl_eq h3).resolve_left hrq
        exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, BK3.nbr H xb xc T B h4⟩)
    have h1 := Set.ncard_le_ncard h (Set.toFinite _)
    have h2 := h1.trans (Set.ncard_union_le _ _)
    have h3 := Set.ncard_union_le {p | Dirty a b c D g i neg p}
      (Set.range fun t : Sp a b c D g i neg l₀ σ × Bool => ((nb a b (e t.1) t.2 : G) : G ⧸ D))
    have h5 := ncard_range_le
      fun t : Sp a b c D g i neg l₀ σ × Bool => ((nb a b (e t.1) t.2 : G) : G ⧸ D)
    have h4 := ncard_iUnion_le' (n := J)
      (s := fun k => {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q})
      fun k => hJ _ _ fun h => hp (Or.inl (Or.inl ⟨k, h⟩))
    rw [ZMod.card] at h4
    rw [Fintype.card_prod, Fintype.card_bool] at h5
    omega
  · rw [← Set.ncard_eq_toFinset_card {p | Dirty a b c D g i neg p}]; omega
  · simp only [Set.Finite.mem_toFinset]
    -- the points of the clusters
    let pt : (Sp a b c D g i neg l₀ σ × Bool) → Option (ZMod 4) → G ⧸ D := fun t k => match k with
      | none => (nb a b (e t.1) t.2 : G)
      | some k => oth a b c D g i k (nb a b (e t.1) t.2 : G)
    have hpt : ∀ z s q, q ∈ cl a b c D g i (nb a b (e z) s : G) → ∃ k, q = pt (z, s) k := by
      rintro z s q (rfl | ⟨k, h⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some k, (oth_eq H xb xc T B h).symm⟩
    have h : {s : (G ⧸ D) × (G ⧸ D) | s.1 ∉ {p | Dirty a b c D g i neg p} ∧
        s.2 ∉ {p | Dirty a b c D g i neg p} ∧
        s.1 ≠ s.2 ∧ bag3 K H z₀ s.1 = bag3 K H z₀ s.2} ⊆
        (Set.range fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 4) ×
            Option (ZMod 4))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)) ∪
          Set.range fun t : (ZMod 4 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D)) := by
      rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
      rcases bag3_eq K H h1 h2 h4 with ⟨z, s, s', h5, h6⟩ | h5
      · obtain ⟨k, h5⟩ := hpt z s p h5
        obtain ⟨k', h6⟩ := hpt z s' q h6
        exact Or.inl ⟨(z, ((s, s'), (k, k'))), Prod.ext h5.symm h6.symm⟩
      · obtain ⟨k, j, s, h0, hj, h5, h6⟩ := (cl_eq h5).resolve_left (Ne.symm h3)
        exact Or.inr ⟨((k, ⟨j, by have := B.turn k; omega⟩), s), Prod.ext h5.symm h6.symm⟩
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h3 := ncard_range_le fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 4) ×
            Option (ZMod 4))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)
    have h4 := ncard_range_le fun t : (ZMod 4 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D))
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fin,
      Fintype.card_option] at h3 h4
    omega

/-! ### From a tree to a Hamilton cycle -/

include H xb xc T B

lemma vt_surj [Finite G] : Function.Surjective (vt a b c D g i neg l₀ σ) := by
  rintro (⟨_, p, hp, rfl⟩ | ⟨z, x, h1, h2⟩)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    have hr : rep a b c D g i x = (x : G ⧸ D) := rep_not (not_inner H xb xc T B fun k h =>
      hp (by rw [h]; exact dirtyP H xb xc T B k))
    refine ⟨x, ?_⟩
    rw [vt_clean (by rw [hr]; exact hp)]
    exact congrArg Sum.inl (Subtype.ext (by simp only [hr]))
  · exact ⟨x, inr_vt h1 h2⟩

/-- The bag of the point of an element of an untouched hexagon. -/
lemma bag3_ph [Finite G] (z₀ : Sp a b c D g i neg l₀ σ) {x : G}
    (h : ¬ Dirty a b c D g i neg (x : G ⧸ D)) :
    bag3 K H z₀ (x : G ⧸ D) = ph K H (vt a b c D g i neg l₀ σ x) := by
  have hr : rep a b c D g i x = (x : G ⧸ D) := rep_not (not_inner H xb xc T B fun k h' =>
    h (by rw [h']; exact dirtyP H xb xc T B k))
  unfold bag3
  rw [dite_eq_right h, vt_clean (by rw [hr]; exact h)]
  congr 2
  exact Subtype.ext (by simp only [hr])

/-- The hexagons of a tree on the bags and those of the clusters join all vertices. -/
theorem joins3 [Finite G] [Fintype (Sp a b c D g i neg l₀ σ)] (z₀ : Sp a b c D g i neg l₀ σ)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, ¬ Dirty a b c D g i neg p)
    (hS : JoinsV a b (fun x : G => bag3 K H z₀ (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Wt a b c D g i neg l₀ σ e)) :
    (∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a) ∧
    JoinsV a b (vt a b c D g i neg l₀ σ) (S ∪ Finset.univ.image e) ∧
    2 * (S ∪ Finset.univ.image e).card + 1 ≤ Nat.card (Vt a b c D g i neg l₀ σ) := by
  -- hexagons without dirty points are untouched
  have hfr : ∀ s ∈ S, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a := by
    intro s hs
    have h1 : ∀ k, ¬ On a b D (g k : G ⧸ D) (hx a b s) := fun k h =>
      hX s hs _ ((mem_tri_hx H).2 h) (dirtyP H xb xc T B k)
    refine untouched H B (fun k h => h1 k ?_) (fun k j _ _ h => h1 k ?_)
    · rw [h]; exact on3 H xb xc B k
    · rw [h]; exact onP3 H xb xc B k j
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 hs with hs | hs
    · exact hfr s hs
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      exact (K.ho z).free
  · refine joins_union (φ := ph K H) (ψ := fun w => Sum.inl w.1) (fun s hs => ?_) hS
      (fun R hR x => ?_)
    · have h : ∀ x, hx a b x = hx a b s → bag3 K H z₀ (x : G ⧸ D) =
          ph K H (vt a b c D g i neg l₀ σ x) := fun x hx' =>
        bag3_ph H xb xc T B K z₀ (hX s hs _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩))
      exact ⟨h s rfl, h _ (hx_a H s), h _ (by rw [hx_a H, hx_b H])⟩
    · have hv : ∀ z s, vt a b c D g i neg l₀ σ (nb a b (e z) s) = Sum.inl (cv K z s) := by
        intro z s
        have h1 := (K.ho z).cln s
        have hr : rep a b c D g i (nb a b (e z) s) = ((nb a b (e z) s : G) : G ⧸ D) :=
          rep_not (not_inner H xb xc T B fun k h => h1 (by rw [h]; exact dirtyP H xb xc T B k))
        rw [vt_clean (by rw [hr]; exact h1)]
        exact congrArg Sum.inl (Subtype.ext (by simp only [hr, cv]))
      have hz : ∀ z, R (Sum.inr z) (Sum.inl (cv K z false)) ∧
          R (Sum.inr z) (Sum.inl (cv K z true)) := by
        intro z
        have h1 := hR (e z) (Finset.mem_image_of_mem _ (Finset.mem_univ z))
        rw [(K.ho z).val] at h1
        rw [← hv z false, ← hv z true]
        exact h1
      rcases x with A | z
      · by_cases h : ∃ z, A.1 = cl a b c D g i (nb a b (e z) false : G)
        · obtain ⟨z, h⟩ := h
          rw [ph_false K H h]
          have : A = cv K z false := Subtype.ext h
          rw [this]
          exact R.trans (R.symm (hz z).1) (hz z).2
        · push Not at h
          rw [ph_other K H h]
      · exact (hz z).2
  · rw [card_bags3 K H]
    have h1 := Finset.card_union_le S (Finset.univ.image e)
    have h2 : (Finset.univ.image e).card ≤ Fintype.card (Sp a b c D g i neg l₀ σ) :=
      Finset.card_image_le
    rw [Nat.card_eq_fintype_card (α := Sp a b c D g i neg l₀ σ)]
    omega

end

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H I xa xb xc T B

/-- The split adds one vertex. -/
lemma card_split [Finite G] (hn : neg l₀) : Nat.card (Vt a b c D g i neg l₀ True) =
    Nat.card (Vt a b c D g i neg l₀ False) + 1 := by
  have C := B.cv H xb xc T
  have nU : ∀ k, ((nxt a b c g i l₀ : G) : G ⧸ D) ≠ g k := fun k => third3 H xb xc T B hn
  have rU : rep a b c D g i (nxt a b c g i l₀) = ((nxt a b c g i l₀ : G) : G ⧸ D) :=
    rep_not (not_inner H xb xc T B nU)
  have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
    rw [rU]; exact dirtyU H xb xc T B hn
  have sF : ∀ x, spl a b c D g i neg l₀ False x = false := fun x =>
    spl_false.2 fun h => h.1
  have sU : spl a b c D g i neg l₀ True (nxt a b c g i l₀) = false := by
    refine spl_false.2 ?_
    rintro ⟨-, -, k, hk⟩; exact nU k hk
  have h1 : {z | ∃ x, Dirty a b c D g i neg (rep a b c D g i x) ∧
      z = (cyl a b c g i neg x, spl a b c D g i neg l₀ True x)} =
      insert (cyl a b c g i neg (nxt a b c g i l₀), true) {z | ∃ x, Dirty a b c D g i neg
        (rep a b c D g i x) ∧ z = (cyl a b c g i neg x, spl a b c D g i neg l₀ False x)} := by
    ext ⟨C₀, β⟩
    constructor
    · rintro ⟨x, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      cases hs : spl a b c D g i neg l₀ True x
      · exact Or.inr ⟨x, h2, by rw [sF]⟩
      · exact Or.inl (Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 hs).2.1) rfl)
    · rintro (h | ⟨x, h2, h3⟩)
      · -- an element at a point `P_k` of this cycle
        rw [h]
        have hPU : Re a b c g i neg (g l₀) (nxt a b c g i l₀) := to_nxt H I xa xb xc C l₀
        have hd : Dirty a b c D g i neg (rep a b c D g i (g l₀)) := by
          rcases sameV_reach H xb xc T B hPU with h4 | h4
          · exact h4.1
          · exact absurd dU h4.2.1
        refine ⟨g l₀, hd, Prod.ext (SimpleGraph.ConnectedComponent.sound hPU.symm) ?_⟩
        exact (spl_true.2 ⟨trivial, hPU, l₀, rfl⟩).symm
      · rw [sF] at h3
        rw [h3]
        cases hs : spl a b c D g i neg l₀ True x
        · exact ⟨x, h2, by rw [hs]⟩
        · exact ⟨_, dU, Prod.ext
            (SimpleGraph.ConnectedComponent.sound (spl_true.1 hs).2.1) sU.symm⟩
  have h2 : Nat.card (Sp a b c D g i neg l₀ True) = Nat.card (Sp a b c D g i neg l₀ False) + 1 := by
    have h3 := congrArg Set.ncard h1
    rw [Set.ncard_insert_of_notMem ?_ (Set.toFinite _)] at h3
    · exact h3
    · rintro ⟨x, -, h4⟩
      rw [sF] at h4
      exact absurd (congrArg Prod.snd h4) (by simp)
  rw [Nat.card_sum, Nat.card_sum, h2]; ring

end

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)
include H I xa xb xc T B

/-- The 2-factor is not changed at free points. -/
lemma fr_col {x : G} (h : Fr a b c D g i neg (x : G ⧸ D)) : col0 a b c g i neg x = a := by
  have C := B.cv H xb xc T
  refine ShortChains.col_a (fun h1 => ?_) fun h1 => ?_
  · exact h.1 (Or.inl (InC.on H C h1))
  · obtain ⟨u, hu, h2, -⟩ := InB.pt H C h1
    obtain ⟨k, j, s, h0, hj, h3, -⟩ := cut_bd H hu (by rw [← h2]; exact h.1)
    exact h.2 _ ⟨k, j, s, h0, hj, h2.trans h3, rfl⟩

/-- The 2-factor at a clean point with a cut edge. -/
lemma cut_col {u w : G} (hu : Cut a b c g i neg u) (hc : ¬ Dirty a b c D g i neg (u : G ⧸ D))
    (hw : w ∈ D) : col0 a b c g i neg (u * w) = a ∨
      col0 a b c g i neg (u * w) = b ∧ (w = 1 ∨ w = b) := by
  have C := B.cv H xb xc T
  have hx' : ((u * w : G) : G ⧸ D) = u := QuotientGroup.mk_mul_of_mem u hw
  by_cases h1 : InB a b c g i neg (u * w)
  · refine Or.inr ⟨ShortChains.col_b H C h1, ?_⟩
    obtain ⟨u', hu', h2, h3⟩ := InB.pt H C h1
    rw [hx'] at h2
    obtain rfl := clean_cut H xa xb xc T B hu hu' h2 hc
    rcases h3 with h3 | h3
    · exact Or.inl (by simpa using h3)
    · exact Or.inr (mul_left_cancel h3)
  · refine Or.inl (ShortChains.col_a (fun h2 => ?_) h1)
    obtain ⟨l, hl⟩ := InC.on H C h2
    exact hc (Or.inl (Or.inl ⟨l, by rw [← hx', hl]⟩))

include K

/-- The vertices at the hexagons of the special vertices. -/
lemma vt_nb [Finite G] {z : Sp a b c D g i neg l₀ σ} {s : Bool} {x : G}
    (h : (x : G ⧸ D) = (nb a b (e z) s : G)) :
    vt a b c D g i neg l₀ σ x = Sum.inl (cv K z s) := by
  have h1 := (K.ho z).cln s
  have hr : rep a b c D g i x = ((nb a b (e z) s : G) : G ⧸ D) := by
    rw [← h]
    exact rep_not (not_inner H xb xc T B fun k h' => h1 (by
      rw [← h, h']; exact dirtyP H xb xc T B k))
  rw [vt_clean (by rw [hr]; exact h1)]
  exact congrArg Sum.inl (Subtype.ext (by simp only [hr, cv]))

lemma vt_hex [Finite G] {z : Sp a b c D g i neg l₀ σ}
    (hb : vt a b c D g i neg l₀ σ (e z * b) = vt a b c D g i neg l₀ σ (e z)) {x : G}
    (hx' : x ∈ hexagon a b (e z)) : (vt a b c D g i neg l₀ σ x = Sum.inr z ∧ (x : G ⧸ D) = e z) ∨
      ∃ s, vt a b c D g i neg l₀ σ x = Sum.inl (cv K z s) ∧
        (x : G ⧸ D) = (nb a b (e z) s : G) := by
  rw [hx_iff H] at hx'
  rcases hx_pts H hx' with (rfl | rfl) | ⟨s, h⟩
  · exact Or.inl ⟨(K.ho z).val, rfl⟩
  · exact Or.inl ⟨hb.trans (K.ho z).val, H.pb _⟩
  · exact Or.inr ⟨s, vt_nb H I xa xb xc T B K h, h⟩

/-- The split of the cycle of the curve into two vertices, taken from the proof of
`SmallTurns.hamilton3`. -/
theorem split3 [Fintype G] [Fintype (Sp a b c D g i neg l₀ σ)] (hσ : σ) (hn : neg l₀)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, ¬ Dirty a b c D g i neg p)
    (h1 : ∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a) :
    ∃ z₁ z₂ : Sp a b c D g i neg l₀ σ, z₁.1.2 = false ∧ z₂.1.2 = true ∧
      (∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = true → z = z₂) ∧
      Split a b c (col0 a b c g i neg) (vt a b c D g i neg l₀ σ) (Sum.inr z₁) (Sum.inr z₂)
        (fun x => ¬ ∃ k, (x : G ⧸ D) = g k) (S ∪ Finset.univ.image e) := by
  have C := B.cv H xb xc T
  -- the two parts of the split cycle
  have nU : ∀ k, ((nxt a b c g i l₀ : G) : G ⧸ D) ≠ g k := fun k => third3 H xb xc T B hn
  have rU : rep a b c D g i (nxt a b c g i l₀) = ((nxt a b c g i l₀ : G) : G ⧸ D) :=
    rep_not (not_inner H xb xc T B nU)
  have hIP : ¬ Inner b c g i (g l₀) := by
    rintro ⟨k', j, h0, hj, h2⟩
    have h3 : hx a b (g l₀) = hx a b (g k' * (c * b) ^ j) := by
      rcases h2 with h2 | h2 <;> rw [h2]
      rw [hx_b H]
    have h4 := on_self H (g l₀)
    have t := B.turn k'
    rw [h3] at h4
    obtain rfl := exP H xb xc T B h0 (by omega) (by omega) h4
    have := hx_num0 H xb xc (by omega) h3.symm
    omega
  have rP : rep a b c D g i (g l₀) = (g l₀ : G ⧸ D) := rep_not hIP
  have sU : spl a b c D g i neg l₀ σ (nxt a b c g i l₀) = false := by
    refine spl_false.2 ?_
    rintro ⟨-, -, k, hk⟩; exact nU k hk
  have hPU : Re a b c g i neg (g l₀) (nxt a b c g i l₀) := to_nxt H I xa xb xc C l₀
  have sP : spl a b c D g i neg l₀ σ (g l₀) = true := by
    exact spl_true.2 ⟨hσ, hPU, l₀, rfl⟩
  have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
    rw [rU]; exact dirtyU H xb xc T B hn
  have dP : Dirty a b c D g i neg (rep a b c D g i (g l₀)) := by
    rw [rP]; exact dirtyP H xb xc T B l₀
  let z₁ : Sp a b c D g i neg l₀ σ := ⟨(cyl a b c g i neg (nxt a b c g i l₀), false), _, dU, by
    rw [sU]⟩
  let z₂ : Sp a b c D g i neg l₀ σ := ⟨(cyl a b c g i neg (nxt a b c g i l₀), true), _, dP, by
    rw [sP]; exact Prod.ext (SimpleGraph.ConnectedComponent.sound hPU.symm) rfl⟩
  have hdir : ∀ x, Dirty a b c D g i neg (rep a b c D g i x) →
      Re a b c g i neg x (nxt a b c g i l₀) →
      vt a b c D g i neg l₀ σ x = Sum.inr z₁ ∨ vt a b c D g i neg l₀ σ x = Sum.inr z₂ := by
    intro x h4 h5
    have h6 : cyl a b c g i neg (nxt a b c g i l₀) = cyl a b c g i neg x :=
      SimpleGraph.ConnectedComponent.sound h5.symm
    cases hs : spl a b c D g i neg l₀ σ x
    · exact Or.inl (inr_vt h4 (by rw [hs, ← h6]))
    · exact Or.inr (inr_vt h4 (by rw [hs, ← h6]))
  -- a vertex with the mark `true` lies at the points `P_k`, the others of this cycle do not
  have hat : ∀ {x z}, vt a b c D g i neg l₀ σ x = Sum.inr z → z.1.2 = true →
      ∃ k, (x : G ⧸ D) = g k := by
    intro x z h hz
    have h4 := congrArg Prod.snd (vt_inr h).2
    rw [hz] at h4
    exact (spl_true.1 h4.symm).2.2
  have P : Split a b c (col0 a b c g i neg) (vt a b c D g i neg l₀ σ) (Sum.inr z₁) (Sum.inr z₂)
      (fun x => ¬ ∃ k, (x : G ⧸ D) = g k) (S ∪ Finset.univ.image e) := by
    refine ⟨fun x y h => reach_of_vt H I xa xb xc T B h, fun x y h => ?_, fun x _ => by rw [H.pb],
      fun x _ => by rw [pc H], fun x hx => ?_, ?_, fun x h => ?_, fun x h => ?_,
      fun s hs s' hs' x hx y hy h => ?_, h1⟩
    · rcases vt_reach (l₀ := l₀) (σ := σ) H xb xc T B h with h4 | ⟨h4, h5, -, h6⟩
      · exact Or.inl h4
      · exact Or.inr ⟨hdir x h4 h6, hdir y h5 (h.symm.trans h6)⟩
    · by_cases h1 : InC b c g i x
      · rw [col_c H C h1]
        simpa [I.bc.symm] using InC.on H C h1
      · by_cases h2 : InB a b c g i neg x
        · rw [col_b H C h2]
          obtain ⟨u, hu, h3, -⟩ := InB.pt H C h2
          simpa [h3] using Cut.not_P H C hu
        · exact absurd (ShortChains.col_a h1 h2) hx
    · exact ⟨nxt a b c g i l₀, g l₀, inr_vt dU (by rw [sU]), inr_vt dP (by
        rw [sP]; exact Prod.ext (SimpleGraph.ConnectedComponent.sound hPU.symm) rfl), hPU.symm⟩
    · rintro hk
      obtain ⟨h4, h5⟩ := vt_inr h
      have h6 := congrArg Prod.snd h5
      have h7 : Re a b c g i neg (nxt a b c g i l₀) x :=
        SimpleGraph.ConnectedComponent.exact (congrArg Prod.fst h5)
      exact spl_false.1 h6.symm ⟨hσ, h7.symm, hk⟩
    · exact not_not.2 (hat h rfl)
    · -- an element of an untouched hexagon of the tree at a point `P_k` is that of the split vertex
      have key : ∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, (∃ k, (x : G ⧸ D) = g k) →
          ∃ z, vt a b c D g i neg l₀ σ x = Sum.inr z ∧ z.1.2 = true := by
        rintro s hs x hx ⟨k, hk⟩
        rw [hx_iff H] at hx
        rcases Finset.mem_union.1 hs with hs | hs
        · exact absurd (dirtyP H xb xc T B k)
            (hX s hs _ ((mem_tri_hx H).2 ⟨x, hx, hk⟩))
        · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
          have hf := (K.ho z).free
          rcases hx_pts H hx with h4 | ⟨s, h4⟩
          · have h5 : (e z : G ⧸ D) = g k := by
              rw [← hk]; rcases h4 with rfl | rfl
              · rfl
              · exact (H.pb _).symm
            refine ⟨z, ?_, ((K.ho z).atP k h5).resolve_right (not_not.2 hσ)⟩
            rcases h4 with rfl | rfl
            · exact (K.ho z).val
            · rw [← (K.ho z).val]
              have hI : ∀ y ∈ hexagon a b (e z), ¬ Inner b c g i y := fun y hy h' => by
                have := hf y hy
                rw [col_c H C (Inner.inC H h')] at this; exact I.ac this.symm
              have h6 : Re a b c g i neg (e z * b) (e z) := by
                have h7 := step H I C (x := e z) (s := b) (by simp) (by
                  rw [hf _ (mem_hexagon_self _)]; exact I.ab.symm)
                exact h7.symm
              have r1 : rep a b c D g i (e z * b) = (e z : G ⧸ D) := by
                rw [rep_not (hI _ ((hx_iff H).2 (hx_b H _))), H.pb]
              have r2 : rep a b c D g i (e z) = (e z : G ⧸ D) := rep_not (hI _ (mem_hexagon_self _))
              have d : Dirty a b c D g i neg (e z : G ⧸ D) := by
                rw [h5]; exact dirtyP H xb xc T B k
              rw [vt_dirty (by rw [r1]; exact d), vt_dirty (by rw [r2]; exact d)]
              refine congrArg Sum.inr (Subtype.ext (Prod.ext
                (SimpleGraph.ConnectedComponent.sound h6) ?_))
              unfold spl
              refine decide_eq_decide.2 ?_
              rw [H.pb]
              exact and_congr_right fun _ => and_congr_left fun _ =>
                ⟨fun h => h6.symm.trans h, fun h => h6.trans h⟩
          · exact absurd (dirtyP H xb xc T B k) (by
              rw [← hk, h4]; exact (K.ho z).cln s)
      refine not_congr ⟨fun hk => ?_, fun hk => ?_⟩
      · obtain ⟨z, h4, h5⟩ := key s hs x hx hk
        exact hat (h.symm.trans h4) h5
      · obtain ⟨z, h4, h5⟩ := key s' hs' y hy hk
        exact hat (h.trans h4) h5
  refine ⟨z₁, z₂, rfl, rfl, ?_, P⟩
  rintro ⟨z, y, k1, k2⟩ k3
  refine Subtype.ext ?_
  simp only at k3 ⊢
  rw [k2] at k3 ⊢
  exact Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 k3).2.1) k3

end

end

/-! ### In `G` -/

section lift
variable {G Q : Type u} [Group G] [Group Q] [Fintype G] [Fintype Q] {a b c : G} {D : Subgroup G}
  {n : ℕ} {π : G →* Q} {χ : G →* ℤˣ} {χq : Q →* ℤˣ}
  {g : ZMod 4 → Q} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop} {l₀ : ZMod 4} {σ : Prop}
  (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
  (hker : π.ker = Ker b c n)
  (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (T : Lin (On (π a) (π b) (D.map π))) (Bq : Bas (π a) (π b) (π c) (D.map π) χq 4 g i neg)
include O H I xb xc hπ hker Hq Iq ya yb yc T Bq

/-- The cycles of clean points are single in `G`. -/
lemma single_cl {x : G} {A : Cl (π a) (π b) (π c) (D.map π) g i neg}
    (h : vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (π x) = Sum.inl A) :
    ∀ κ ∈ Ker b c n,
      (fac a b c (pull π a b c (col0 (π a) (π b) (π c) g i neg))).Reachable x (κ * x) := by
  have C := Bq.cv Hq yb yc T
  have h0 := ShortChains.col0_valid Hq C
  have hv := pull_valid Iq h0
  have hinv : ∀ κ ∈ Ker b c n, ∀ x, pull π a b c (col0 (π a) (π b) (π c) g i neg) (κ * x) =
      pull π a b c (col0 (π a) (π b) (π c) g i neg) x := fun κ hκ x =>
    pull_ker (by rw [← hker] at hκ; exact hκ) x
  -- an element of a clean point on this cycle
  obtain ⟨q, q1, q2, q3⟩ := rep_reach Hq Iq ya yb yc T Bq (π x)
  obtain ⟨y, rfl⟩ := hπ q
  have hc : ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg (π y : Q ⧸ D.map π) := fun h1 => by
    rw [vt_dirty (by rw [← q2]; exact h1)] at h; cases h
  have h2 := pull_same Iq h0 I q3
  rw [hker] at h2
  refine OddOverlap.single_transfer hinv h2 ?_
  by_cases hf : ∀ q, ¬ Bd (π a) (π b) (π c) (D.map π) g i (π y : Q ⧸ D.map π) q
  · -- a single circle
    have hF : Fr (π a) (π b) (π c) (D.map π) g i neg (π y : Q ⧸ D.map π) :=
      ⟨fun h => hc (Or.inl h), hf⟩
    have h3 : Circle (π a) (D.map π) (col0 (π a) (π b) (π c) g i neg) (π y) := fun d hd =>
      fr_col Hq Iq ya yb yc T Bq (by rw [QuotientGroup.mk_mul_of_mem _ hd]; exact hF)
    exact fun κ hκ => (OddOverlap.pull_circle Iq h0 I h3).single O H I hv hκ
  · -- a pair
    push Not at hf
    obtain ⟨p, hp⟩ := hf
    have hc' := clean_band hp hc
    obtain ⟨k, j, s, j0, hj, e1, e2⟩ := hp
    obtain ⟨z, hz⟩ := hπ (g k * (π c * π b) ^ j)
    have hcl : ∀ s, ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg
        (nb (π a) (π b) (g k * (π c * π b) ^ j) s : Q) := fun s' => by
      by_cases hs : s = s'
      · subst hs; rwa [← e1]
      · obtain rfl := bool_ne hs; rwa [← e2]
    obtain ⟨b0, b1, b2⟩ := band_ends Hq Iq ya yb yc C j0 hj
    have hin : ∀ q, q = π z ∨ q = π z * π b → col0 (π a) (π b) (π c) g i neg q = π c := fun q hq =>
      ShortChains.col_c Hq C (Inner.inC Hq ⟨k, j, j0, hj, by rwa [hz] at hq⟩)
    have hk : ∀ w : G, π w = 1 → w ∈ Ker b c n := fun w hw => by rw [← hker]; exact hw
    have hk' : ∀ w : G, π w = π b → w * b ∈ Ker b c n := fun w hw => hk _ (by
      rw [map_mul, hw, Iq.b2])
    -- the inner edge is on the cycle
    have hzy : (fac (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg)).Reachable (π y) (π z) := by
      have s0 := step_a Hq Iq C (x := π z) (Or.inl (Inner.inC Hq ⟨k, j, j0, hj, by
        rw [hz]; exact Or.inl rfl⟩))
      have s1 : (fac (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg)).Reachable
          (nb (π a) (π b) (g k * (π c * π b) ^ j) false) (π z) := by
        rw [← hz]; exact s0.symm
      have s2 := full_clean Hq Iq ya yb yc T Bq hc e1.symm
      refine s2.trans ?_
      cases s
      · exact s1
      · exact b1.symm.trans s1
    have h4 := pull_same Iq h0 I hzy
    rw [hker] at h4
    refine OddOverlap.single_transfer hinv h4
      (OddOverlap.pair_single O H I hv xb xc hinv ?_ ?_ ?_ ?_)
    · rw [pull_iff Iq h0 I (by simp)]; exact hin _ (Or.inl rfl)
    · rw [pull_iff Iq h0 I (by simp), map_mul]; exact hin _ (Or.inr rfl)
    · intro w hw
      rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp)]
      have hu : Cut (π a) (π b) (π c) g i neg (π z * π a * π b) :=
        Or.inl ⟨k, j, j0, hj, Or.inr (by rw [hz])⟩
      have h3 := cut_col Hq Iq ya yb yc T Bq hu (by rw [Hq.pb, hz]; exact hcl false)
        (mul_mem Hq.b_mem (Subgroup.mem_map_of_mem π hw))
      rw [show π z * π a * π b * (π b * π w) = π (z * a * w) by
        rw [← mul_assoc, Hq.bb]; simp] at h3
      refine h3.imp id (And.imp id fun h4 => ?_)
      rcases h4 with h4 | h4
      · refine Or.inr (hk' w ?_)
        rw [← mul_one (π b), ← h4, ← mul_assoc, Iq.b2, one_mul]
      · exact Or.inl (hk w (by simpa using h4))
    · intro w hw
      rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp)]
      have hu : Cut (π a) (π b) (π c) g i neg (π z * π b * π a) :=
        Or.inl ⟨k, j, j0, hj, Or.inl (by rw [hz])⟩
      have h3 := cut_col Hq Iq ya yb yc T Bq hu (by rw [hz]; exact hcl true)
        (Subgroup.mem_map_of_mem π hw)
      rw [show π z * π b * π a * π w = π (z * b * a * w) by simp] at h3
      exact h3.imp id (And.imp id (Or.imp (hk w) (hk' w)))

include xa

/-- **The lift for 4-chains.** -/
theorem lift4 {e : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ → Q}
    (K : Chx (π a) (π b) (π c) (D.map π) g i neg l₀ σ e)
    (hn : σ → neg l₀) (z₀ : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ)
    {S : Finset Q}
    (hX : ∀ s ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) s, ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg p)
    (hS : JoinsV (π a) (π b) (fun x : Q => bag3 K Hq z₀ (x : Q ⧸ D.map π)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Wt (π a) (π b) (π c) (D.map π) g i neg l₀ σ e)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have C := Bq.cv Hq yb yc T
  have h0 := ShortChains.col0_valid Hq C
  have := Fintype.ofFinite (Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ)
  have := Fintype.ofFinite (Vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ)
  obtain ⟨h1, h2, h3⟩ := joins3 Hq yb yc T Bq K z₀ hX hS hcard
  rw [Nat.card_eq_fintype_card] at h3
  have hsurj : Function.Surjective (vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ) :=
    vt_surj Hq yb yc T Bq
  set F : Finset (Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ) :=
    Finset.univ.filter fun z => z.1.2 = false with hFd
  have hT : ∀ f ∈ F.image e, ∃ z, z.1.2 = false ∧ f = e z := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hf
    exact ⟨z, (Finset.mem_filter.1 hz).2, rfl⟩
  have hTm : ∀ z, z.1.2 = false → e z ∈ F.image e := fun z hz =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
  have hTS : F.image e ⊆ S ∪ Finset.univ.image e :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans Finset.subset_union_right
  have hcirc : ∀ f ∈ F.image e, ∀ s, Circle (π a) (D.map π) (col0 (π a) (π b) (π c) g i neg)
      (nb (π a) (π b) f s) := by
    intro f hf s d hd
    obtain ⟨z, hz, rfl⟩ := hT f hf
    exact fr_col Hq Iq ya yb yc T Bq (by
      rw [QuotientGroup.mk_mul_of_mem _ hd]; exact K.fr z hz s)
  have reb : ∀ z, Re (π a) (π b) (π c) g i neg (e z) (e z * π b) := fun z =>
    ShortChains.step Hq Iq C (by simp) (by
      rw [(K.ho z).free _ (mem_hexagon_self _)]; exact Iq.ab.symm)
  -- the hexagons of `T` meet different vertices
  have dis : (∀ z, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z * π b) =
      vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z)) →
      ∀ f ∈ F.image e, ∀ f' ∈ F.image e, f ≠ f' → ∀ x ∈ hexagon (π a) (π b) f,
      ∀ y ∈ hexagon (π a) (π b) f', vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ x ≠
        vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ y := by
    intro hb f hf f' hf' hne x hx y hy h
    obtain ⟨z, -, rfl⟩ := hT f hf
    obtain ⟨z', -, rfl⟩ := hT f' hf'
    have hz : z ≠ z' := fun h => hne (by rw [h])
    rcases vt_hex Hq Iq ya yb yc T Bq K (hb z) hx with ⟨h4, -⟩ | ⟨s, h4, -⟩ <;>
      rcases vt_hex Hq Iq ya yb yc T Bq K (hb z') hy with ⟨h5, -⟩ | ⟨s', h5, -⟩ <;> rw [h4, h5] at h
    · exact hz (Sum.inr.inj h)
    · cases h
    · cases h
    · exact hz (K.inj (Subtype.ext_iff.1 (Sum.inl.inj h))).1
  by_cases hσ : σ
  swap
  · -- no cycle is split
    have hiff : ∀ x y, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ x =
        vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ y ↔ Re (π a) (π b) (π c) g i neg x y :=
      fun x y => ⟨reach_of_vt Hq Iq ya yb yc T Bq, fun h =>
        (vt_reach Hq yb yc T Bq h).resolve_right fun h => hσ h.2.2.1⟩
    have all : ∀ z : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ, z.1.2 = false := by
      rintro ⟨z, y, k1, k2⟩
      simp only; rw [k2]; exact spl_false.2 fun h => hσ h.1
    refine Reflection.lift_many O H I xb xc hπ hker Iq ⟨h0, hsurj, hiff, h1, h2, h3⟩ hTS
      (fun f hf => hcirc f hf false) (fun f hf => hcirc f hf true)
      (dis fun z => ((hiff _ _).2 (reb z)).symm) fun x hx => ?_
    rcases hv : vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (π x) with A | z
    · exact single_cl O H I xb xc hπ hker Hq Iq ya yb yc T Bq hv
    · exact absurd (hv.trans (K.ho z).val.symm) (hx _ (hTm z (all z)))
  obtain ⟨z₁, z₂, k1, k2, k3, P⟩ := split3 Hq Iq ya yb yc T Bq K hσ (hn hσ) hX h1
  have hb : ∀ z, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z * π b) =
      vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z) := fun z =>
    P.vb Iq h0 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
      (mem_hexagon_self _)
  refine Reflection.lift_many_split O H I xa xb xc hπ hker Iq h0 P hsurj h2 h3 hTS (hTm z₁ k1)
    (K.ho z₁).val (fun f hf x hx h => ?_) (fun f hf x hx => ?_)
    (fun f hf => hcirc f hf false) (fun f hf => hcirc f hf true) (fun x hx _ => ?_) (dis hb)
    fun x hx hx' => ?_
  · obtain ⟨z, hz, rfl⟩ := hT f hf
    rcases vt_hex Hq Iq ya yb yc T Bq K (hb z) hx with ⟨h4, -⟩ | ⟨s, h4, -⟩ <;> rw [h4] at h
    · rw [Sum.inr.inj h, k2] at hz; cases hz
    · cases h
  · obtain ⟨z, hz, rfl⟩ := hT f hf
    rintro ⟨k, hk⟩
    rcases vt_hex Hq Iq ya yb yc T Bq K (hb z) hx with ⟨-, h4⟩ | ⟨s, -, h4⟩
    · have := ((K.ho z).atP k (h4.symm.trans hk)).resolve_right (not_not.2 hσ)
      rw [hz] at this; cases this
    · exact (K.ho z).cln s (by rw [← h4, hk]; exact dirtyP Hq yb yc T Bq k)
  · rintro ⟨k, hk⟩
    have key : ∀ s, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ x =
        vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (nb (π a) (π b) (e z₁) s) → False := by
      intro s h
      have h4 := (hcirc _ (hTm z₁ k1) s).stay Iq Hq.b_mem Hq.c_mem h0
        (reach_of_vt Hq Iq ya yb yc T Bq h.symm)
      exact (K.ho z₁).cln s (by rw [h4, hk]; exact dirtyP Hq yb yc T Bq k)
    rcases hx with h | h
    exacts [key false h, key true h]
  · rcases hv : vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (π x) with A | z
    · exact single_cl O H I xb xc hπ hker Hq Iq ya yb yc T Bq hv
    · cases hz : z.1.2
      · exact absurd (hv.trans (K.ho z).val.symm) (hx' _ (hTm z hz))
      · exact absurd (by rw [hv, k3 z hz]) hx

end lift

end OddShort.Four
