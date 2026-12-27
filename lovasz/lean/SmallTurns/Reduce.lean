import SmallTurns.Choice

/-! The bags for a 3-chain, and the reduction to a tree on them (`SMALL_TURNS.md`, section 4). This
is `ShortChains.Reduce` with hexagons whose other points are only clean (`Chx`): the hexagon of the
split vertex may meet two clean pairs, so its bag may have 4 points. -/

namespace SmallTurns

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

/-- The bags: the clean points and pairs without the first points of the clusters. -/
abbrev Wt (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (l₀ : ZMod 3) (σ : Prop) (e : Sp a b c D g i neg l₀ σ → G) : Type u :=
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
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)

include xa xb xc T B I in
/-- **(B1) and (B2) hold for the bags of a 3-chain.** -/
theorem bags3 [Finite G] {J : ℕ} (hJ : Common a D J)
    (hm : 200000 * J ≤ orderOf (c * b)) (z₀ : Sp a b c D g i neg l₀ σ)
    (cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ 36 * J + 25) :
    Bags a D (Set.toFinite {p | Dirty a b c D g i neg p}).toFinset (bag3 K H z₀)
      (orderOf (c * b)) := by
  have J1 := one_le_J H xb xc B hJ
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
    let pt : (Sp a b c D g i neg l₀ σ × Bool) → Option (ZMod 3) → G ⧸ D := fun t k => match k with
      | none => (nb a b (e t.1) t.2 : G)
      | some k => oth a b c D g i k (nb a b (e t.1) t.2 : G)
    have hpt : ∀ z s q, q ∈ cl a b c D g i (nb a b (e z) s : G) → ∃ k, q = pt (z, s) k := by
      rintro z s q (rfl | ⟨k, h⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some k, (oth_eq H xb xc T B h).symm⟩
    have h : {s : (G ⧸ D) × (G ⧸ D) | s.1 ∉ {p | Dirty a b c D g i neg p} ∧
        s.2 ∉ {p | Dirty a b c D g i neg p} ∧
        s.1 ≠ s.2 ∧ bag3 K H z₀ s.1 = bag3 K H z₀ s.2} ⊆
        (Set.range fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 3) ×
            Option (ZMod 3))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)) ∪
          Set.range fun t : (ZMod 3 × Fin (orderOf (c * b))) × Bool =>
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
    have h3 := ncard_range_le fun t : Sp a b c D g i neg l₀ σ × ((Bool × Bool) × (Option (ZMod 3) ×
            Option (ZMod 3))) => (pt (t.1, t.2.1.1) t.2.2.1, pt (t.1, t.2.1.2) t.2.2.2)
    have h4 := ncard_range_le fun t : (ZMod 3 × Fin (orderOf (c * b))) × Bool =>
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
    refine untouched3 H B (fun k h => h1 k ?_) (fun k j _ _ h => h1 k ?_)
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

include I xa

/-- **Proposition 2 for 3-chains.** `σ` says whether the cycle of `U_{l₀}` is split. -/
theorem hamilton3 [Fintype G] (hn : neg l₀) (z₀ : Sp a b c D g i neg l₀ σ)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, ¬ Dirty a b c D g i neg p)
    (hS : JoinsV a b (fun x : G => bag3 K H z₀ (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Wt a b c D g i neg l₀ σ e)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have C := B.cv3 H xb xc T
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
  have := Fintype.ofFinite (Vt a b c D g i neg l₀ σ)
  obtain ⟨h1, h2, h3⟩ := joins3 H xb xc T B K z₀ hX hS hcard
  rw [Nat.card_eq_fintype_card] at h3
  have hsurj : Function.Surjective (vt a b c D g i neg l₀ σ) := vt_surj H xb xc T B
  by_cases hσ : σ
  swap
  · refine one_cycle_of_tree H.toHex I (col0_valid H C) hsurj
      (fun x y => ⟨reach_of_vt H I xa xb xc T B, fun h => ?_⟩) h1 h2 h3
    exact (vt_reach H xb xc T B h).resolve_right fun h => hσ h.2.2.1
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
            refine ⟨z, ?_, (K.ho z).atP k h5⟩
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
  exact P.one_cycle I (col0_valid H C) H.toHex hsurj
    (fun h => by have := congrArg (fun z => z.1.2) (Sum.inr.inj h); simp [z₁, z₂] at this)
    xa xb xc h2 h3

/-- The split adds one vertex. -/
lemma card_split [Finite G] (hn : neg l₀) : Nat.card (Vt a b c D g i neg l₀ True) =
    Nat.card (Vt a b c D g i neg l₀ False) + 1 := by
  have C := B.cv3 H xb xc T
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

/-- **From the chosen 3-chain to a tree on bags**, with no condition on the turns. -/
theorem bags_of_curve3 [Fintype G] {sg : ZMod 3 → Bool}
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hE : ∀ k, neg k ↔ sg k = false)
    (hB : Best a b c (fun k => i k + 1) sg)
    (hx : (∀ k, sg k = false) → ∀ k, i k + 3 ≤ orderOf (c * b)) {J : ℕ} (hJ : Common a D J)
    (hm : 200000 * J ≤ orderOf (c * b)) (hn : ∃ l, neg l) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J1 := one_le_J H xb xc B hJ
  obtain ⟨l₀, hl⟩ := hn
  have main : ∀ σ : Prop, Odd (Nat.card (Vt a b c D g i neg l₀ σ)) →
      ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag (orderOf (c * b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
    intro σ hodd
    have cS := (card_sp' (l₀ := l₀) (σ := σ) H hF xa xb xc T B hE hB I ⟨l₀, hl⟩).trans
      (Nat.succ_le_succ (card_dirty H xb xc T B hJ))
    obtain ⟨e, K⟩ := exists_chx (l₀ := l₀) (σ := σ) H hF xa xb xc T B hE hB I hJ hl hx (by omega)
    have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
      rw [rep_not (not_inner H xb xc T B fun k => third3 H xb xc T B hl)]
      exact dirtyU H xb xc T B hl
    let z₀ : Sp a b c D g i neg l₀ σ := ⟨_, _, dU, rfl⟩
    refine ⟨Wt a b c D g i neg l₀ σ e, inferInstance, _, bag3 K H z₀,
      bags3 H I xa xb xc T B K hJ hm z₀ cS, ?_, fun S h1 h2 h3 => ?_⟩
    · have h1 := card_bags3 K H
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - Nat.card (Sp a b c D g i neg l₀ σ), by omega⟩
    · exact hamilton3 H I xa xb xc T B K hl z₀
        (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3
  have h1 := card_split H I xa xb xc T B hl
  rcases Nat.even_or_odd (Nat.card (Vt a b c D g i neg l₀ False)) with h | h
  · exact main True (by rw [h1]; exact h.add_one)
  · exact main False h

end

end SmallTurns
