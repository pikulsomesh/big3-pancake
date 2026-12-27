import ChainsQ.Comp
import SmallTurns.Choice

/-! Clusters for a 3-chain and the reduction to a tree on bags: `ShortChains.Clusters` for 3-chains.
Only the vertices of the curve get a cluster. -/

namespace ChainsQ.Mix

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop}

/-! ### Clusters -/

/-- The two other points of the hexagon `e z`. -/
def tp (a b : G) (D : Subgroup G) {Z : Type} (e : Z → G) (q : Z × Bool) : G ⧸ D :=
  (nb a b (e q.1) q.2 : G)

/-- **Clusters.** `Z` is the set of vertices on the curve (one, or two if the long cycle is split;
`f` says to which one a point of the curve belongs). Each of them gets an untouched hexagon `e z`,
and all the other points of these hexagons lie in different components off the curve. -/
structure Clu (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    {Z : Type} (f : G ⧸ D → Z) (e : Z → G) : Prop where
  onC : ∀ z, OnC a b c D g i neg (e z : G ⧸ D)
  val : ∀ z, f (e z : G ⧸ D) = z
  free : ∀ z, ∀ x ∈ hexagon a b (e z), col0 a b c g i neg x = a
  off : ∀ q, ¬ OnC a b c D g i neg (tp a b D e q)
  sep : ∀ q q', (Bs a b c D g i) (tp a b D e q) (tp a b D e q') → q = q'

/-- The points that the tree has to avoid: the curve, and the points that share a component with a
cluster point. -/
def X0 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    {Z : Type} (e : Z → G) : Set (G ⧸ D) :=
  {p | OnC a b c D g i neg p ∨ ∃ q, (Bs a b c D g i) p (tp a b D e q) ∧ p ≠ tp a b D e q}

/-- Each cluster is contracted to the vertex of its last point. -/
noncomputable def con (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    {Z : Type} (e : Z → G) (x : Z ⊕ Quotient (Bs a b c D g i)) : Quotient (Bs a b c D g i) :=
  match x with
  | Sum.inl z => Quotient.mk _ (tp a b D e (z, true))
  | Sum.inr q => if h : ∃ z, q = Quotient.mk _ (tp a b D e (z, false)) then
      Quotient.mk _ (tp a b D e (h.choose, true)) else q

/-- The bags. -/
abbrev BagT (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    {Z : Type} (f : G ⧸ D → Z) (e : Z → G) : Type u :=
  Set.range fun p : G ⧸ D => con a b c D g i e (lab a b c D g i neg f p)

/-- The bag of a point. -/
noncomputable def bagOf (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) {Z : Type} (f : G ⧸ D → Z) (e : Z → G) (p : G ⧸ D) :
    BagT a b c D g i neg f e := ⟨_, p, rfl⟩

/-- The vertices that occur. -/
abbrev VT (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    {Z : Type} (f : G ⧸ D → Z) : Type u := Set.range (lab a b c D g i neg f)

noncomputable def verT (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) {Z : Type} (f : G ⧸ D → Z) (x : G) : VT a b c D g i neg f :=
  ⟨ver a b c D g i neg f x, rep a b c D g i x, rfl⟩

section
variable {Z : Type} {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)
include K

lemma con_false (z : Z) : con a b c D g i e (Sum.inr (Quotient.mk _ (tp a b D e (z, false)))) =
    Quotient.mk _ (tp a b D e (z, true)) := by
  have h : ∃ z', (Quotient.mk (Bs a b c D g i) (tp a b D e (z, false))) =
      Quotient.mk _ (tp a b D e (z', false)) := ⟨z, rfl⟩
  have h1 := K.sep _ _ (Quotient.exact h.choose_spec)
  simp only [con]
  rw [dite_eq_left h]
  congr 3
  exact (congrArg Prod.fst h1).symm

omit K in
lemma con_other {q : Quotient (Bs a b c D g i)}
    (h : ∀ z, q ≠ Quotient.mk _ (tp a b D e (z, false))) : con a b c D g i e (Sum.inr q) = q := by
  simp only [con]
  rw [dite_eq_right (by push Not; exact h)]

lemma con_true (z : Z) : con a b c D g i e (Sum.inr (Quotient.mk _ (tp a b D e (z, true)))) =
    Quotient.mk _ (tp a b D e (z, true)) :=
  con_other fun z' h => by have := K.sep _ _ (Quotient.exact h); simp at this

lemma con_ne (x : Z ⊕ Quotient (Bs a b c D g i)) (z : Z) :
    con a b c D g i e x ≠ Quotient.mk _ (tp a b D e (z, false)) := by
  have h1 : ∀ z', (Quotient.mk (Bs a b c D g i) (tp a b D e (z', true))) ≠
      Quotient.mk _ (tp a b D e (z, false)) := fun z' h => by
    have := K.sep _ _ (Quotient.exact h); simp at this
  rcases x with z' | q
  · exact h1 z'
  · by_cases h : ∃ z', q = Quotient.mk _ (tp a b D e (z', false))
    · obtain ⟨z', rfl⟩ := h
      rw [con_false K]; exact h1 z'
    · push Not at h
      rw [con_other h]; exact h z

/-- **The number of vertices and of bags.** -/
theorem card_bags [Finite G] [Finite Z] :
    Nat.card (VT a b c D g i neg f) = Nat.card (BagT a b c D g i neg f e) + 2 * Nat.card Z := by
  -- the vertices are `Z`, the first cluster points, and the bags
  let F : (Z ⊕ Z) ⊕ BagT a b c D g i neg f e → Z ⊕ Quotient (Bs a b c D g i) := fun x =>
    match x with
    | Sum.inl (Sum.inl z) => Sum.inl z
    | Sum.inl (Sum.inr z) => Sum.inr (Quotient.mk _ (tp a b D e (z, false)))
    | Sum.inr q => Sum.inr q.1
  have hF : Function.Injective F := by
    rintro ((z | z) | ⟨q, p, hq⟩) ((z' | z') | ⟨q', p', hq'⟩) h <;> simp only [F] at h
    · rw [Sum.inl.inj h]
    · cases h
    · cases h
    · cases h
    · have := K.sep _ _ (Quotient.exact (Sum.inr.inj h))
      rw [(Prod.mk.inj this).1]
    · exact absurd (hq'.trans (Sum.inr.inj h).symm) (con_ne K _ _)
    · cases h
    · exact absurd (hq.trans (Sum.inr.inj h)) (con_ne K _ _)
    · obtain rfl : q = q' := Sum.inr.inj h
      rfl
  have hr : Set.range F = Set.range (lab a b c D g i neg f) := by
    have hw : ∀ q : Z × Bool, (Sum.inr (Quotient.mk _ (tp a b D e q)) :
        Z ⊕ Quotient (Bs a b c D g i)) ∈ Set.range (lab a b c D g i neg f) := fun q =>
      ⟨tp a b D e q, lab_off f (K.off q)⟩
    ext x
    constructor
    · rintro ⟨(z | z) | ⟨q, p, hq⟩, rfl⟩
      · exact ⟨_, by rw [lab_on f (K.onC z), K.val z]⟩
      · exact hw (z, false)
      · simp only [F]
        rw [← hq]
        simp only
        rcases h : lab a b c D g i neg f p with z | q'
        · exact hw (z, true)
        · by_cases h1 : ∃ z', q' = Quotient.mk _ (tp a b D e (z', false))
          · obtain ⟨z', rfl⟩ := h1
            rw [con_false K]; exact hw (z', true)
          · push Not at h1
            rw [con_other h1]; exact ⟨p, h⟩
    · rintro ⟨p, rfl⟩
      rcases h : lab a b c D g i neg f p with z | q'
      · exact ⟨Sum.inl (Sum.inl z), rfl⟩
      · by_cases h1 : ∃ z', q' = Quotient.mk _ (tp a b D e (z', false))
        · obtain ⟨z', rfl⟩ := h1
          exact ⟨Sum.inl (Sum.inr z'), rfl⟩
        · push Not at h1
          exact ⟨Sum.inr ⟨q', p, by simp only; rw [h, con_other h1]⟩, rfl⟩
  have h1 := Nat.card_congr (Equiv.ofInjective F hF)
  have hfin : Finite (BagT a b c D g i neg f e) := Set.finite_range _
  rw [hr, Nat.card_sum, Nat.card_sum] at h1
  rw [← h1]; ring

end

/-! ### From a tree on the bags to a Hamilton cycle -/

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  (R : Nice a b c D g i neg)
include H xb xc T B R

lemma verT_surj [Finite G] {Z : Type} (f : G ⧸ D → Z) : Function.Surjective (verT a b c D g i neg f) := by
  have key : ∀ x : G, (∀ l, (x : G ⧸ D) ≠ g l) → ¬ Inner b c g i x := fun x h h' => by
    obtain ⟨l, hl⟩ := InC.on H (B.cv3 H xb xc T) (Inner.inC H h')
    exact h l hl
  rintro ⟨_, p, rfl⟩
  suffices h : ∃ x : G, ver a b c D g i neg f x = lab a b c D g i neg f p by
    obtain ⟨x, h⟩ := h; exact ⟨x, Subtype.ext h⟩
  by_cases h : ∃ l, p = g l
  · obtain ⟨l, rfl⟩ := h
    refine ⟨g l, ver_not f ?_⟩
    rintro ⟨k', j, h0, hj, h2⟩
    have h3 : hx a b (g l) = hx a b (g k' * (c * b) ^ j) := by
      rcases h2 with h2 | h2 <;> rw [h2]
      rw [hx_b H]
    obtain rfl : l = k' := by
      refine B.inj _ _ ?_
      rcases h2 with h2 | h2 <;> have := congrArg (fun x : G => (x : G ⧸ D)) h2 <;>
        simpa only [H.pb, p_pow H] using this
    have := hx_num0 H xb xc (by have := B.turn l; omega) h3.symm
    omega
  · push Not at h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨x, ver_not f (key x h)⟩

include I xa

/-- **The two directions of the long cycle** (`SHORT_CHAINS.md`, Lemma 3 (ii)), as `Split` wants
them, for every set `S` of untouched hexagons. -/
theorem split [Finite G] {f : G ⧸ D → Bool} (hf : ∀ p, f p = decide (¬ ∃ k, p = (g k : G ⧸ D)))
    {S : Finset G}
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a)
    {z₁ z₂ : VT a b c D g i neg f}
    (h1 : z₁.1 = Sum.inl true) (h2 : z₂.1 = Sum.inl false) :
    Split a b c (col0 a b c g i neg)
      (verT a b c D g i neg f) z₁ z₂
      (fun x => ¬ ∃ k, (x : G ⧸ D) = g k) S := by
  have C := B.cv3 H xb xc T
  have e1 : ∀ x, verT a b c D g i neg f x = z₁ ↔ ver a b c D g i neg f x = Sum.inl true :=
    fun x => by rw [← h1]; exact Subtype.ext_iff
  have e2 : ∀ x, verT a b c D g i neg f x = z₂ ↔ ver a b c D g i neg f x = Sum.inl false :=
    fun x => by rw [← h2]; exact Subtype.ext_iff
  have hnI : ∀ {x}, col0 a b c g i neg x = a → ¬ Inner b c g i x := fun {x} h h' => by
    rw [col_c H C (Inner.inC H h')] at h; exact I.ac h.symm
  refine ⟨fun x y h => reach_of_ver H I xa xb xc T B R f (Or.inl (Subtype.ext_iff.1 h)),
    fun x y h => ?_, fun x _ => ?_, fun x _ => ?_, fun x hx => ?_, ?_, fun x h => ?_, fun x h => ?_,
    fun s hs s' hs' x hx y hy h => ?_, hfree⟩
  · refine (ver_reach H xb xc T B R f h).imp (fun h => Subtype.ext h) ?_
    rintro ⟨z, z', h1, h2⟩
    rw [e1, e2, e1, e2, h1, h2]
    cases z <;> cases z' <;> simp
  · rw [H.pb]
  · rw [pc H]
  · by_cases h1 : InC b c g i x
    · rw [col_c H C h1]
      simpa [I.bc.symm] using InC.on H C h1
    · by_cases h2 : InB a b c g i neg x
      · rw [col_b H C h2]
        obtain ⟨u, hu, h3, -⟩ := InB.pt H C h2
        simpa [h3] using Cut.not_P H C hu
      · exact absurd (ShortChains.col_a h1 h2) hx
  · obtain ⟨x, hx⟩ := verT_surj H xb xc T B R f z₁
    obtain ⟨y, hy⟩ := verT_surj H xb xc T B R f z₂
    exact ⟨x, y, hx, hy, reach_of_ver H I xa xb xc T B R f (Or.inr ⟨_, _, (e1 x).1 hx, (e2 y).1 hy⟩)⟩
  · have := (ver_inl H xb xc T B R f ((e1 x).1 h)).2.2
    simpa [hf] using this
  · have := (ver_inl H xb xc T B R f ((e2 x).1 h)).2.2
    simpa [hf] using this
  · have h1 := hnI (hfree s hs x hx)
    have h2 := hnI (hfree s' hs' y hy)
    have h := Subtype.ext_iff.1 h
    change ver a b c D g i neg f x = ver a b c D g i neg f y at h
    rw [ver_not f h1, ver_not f h2] at h
    have key : ∀ x y : G, lab a b c D g i neg f (x : G ⧸ D) = lab a b c D g i neg f (y : G ⧸ D) →
        (∃ k, (x : G ⧸ D) = g k) → ∃ k, (y : G ⧸ D) = g k := by
      intro x y h h3
      rw [lab_on f (Or.inl h3)] at h
      by_cases h4 : OnC a b c D g i neg (y : G ⧸ D)
      · rw [lab_on f h4] at h
        have h5 := Sum.inl.inj h
        rw [hf, hf] at h5; simp only [h3, not_true, decide_false] at h5
        simpa using h5.symm
      · rw [lab_off f h4] at h; cases h
    exact not_congr ⟨key x y h, key y x h.symm⟩

/-- The hexagons of a tree on the bags and those of the clusters join all vertices. -/
theorem joins_of_bags [Finite G] {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G}
    (K : Clu a b c D g i neg f e) {S : Finset G}
    (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e)
    (hS : JoinsV a b (fun x : G => bagOf a b c D g i neg f e (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg f e)) :
    (∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a) ∧
    JoinsV a b (verT a b c D g i neg f) (S ∪ Finset.univ.image e) ∧
    2 * (S ∪ Finset.univ.image e).card + 1 ≤ Nat.card (VT a b c D g i neg f) := by
  have C := B.cv3 H xb xc T
  have hnI : ∀ {x}, col0 a b c g i neg x = a → ¬ Inner b c g i x := fun {x} h h' => by
    rw [col_c H C (Inner.inC H h')] at h; exact I.ac h.symm
  -- hexagons off the curve are untouched
  have hfr : ∀ s ∈ S, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a := by
    intro s hs
    have h1 : ∀ k, ¬ On a b D (g k : G ⧸ D) (hx a b s) := fun k h =>
      hX s hs _ ((mem_tri_hx H).2 h) (Or.inl (Or.inl ⟨k, rfl⟩))
    refine untouched3 H B (fun k h => h1 k ?_) (fun k j _ _ h => h1 k ?_)
    · rw [h]; exact on3 H xb xc B k
    · rw [h]; exact onP3 H xb xc B k j
  have hver : ∀ s, (∀ x ∈ hexagon a b s, col0 a b c g i neg x = a) → ∀ x, hx a b x = hx a b s →
      verT a b c D g i neg f x = ⟨lab a b c D g i neg f (x : G ⧸ D), _, rfl⟩ := fun s hs x hx' =>
    Subtype.ext (ver_not f (hnI (hs x ((hx_iff H).2 hx'))))
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 hs with hs | hs
    · exact hfr s hs
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      exact K.free z
  · -- the vertex of a bag
    have hψ : ∀ w : BagT a b c D g i neg f e, (Sum.inr w.1 : Z ⊕ Quotient (Bs a b c D g i)) ∈
        Set.range (lab a b c D g i neg f) := by
      rintro ⟨_, p, rfl⟩
      simp only
      rcases h : lab a b c D g i neg f p with z | q'
      · exact ⟨tp a b D e (z, true), lab_off f (K.off _)⟩
      · by_cases h1 : ∃ z', q' = Quotient.mk _ (tp a b D e (z', false))
        · obtain ⟨z', rfl⟩ := h1
          rw [con_false K]; exact ⟨tp a b D e (z', true), lab_off f (K.off _)⟩
        · push Not at h1
          rw [con_other h1]; exact ⟨p, h⟩
    have hφ : ∀ v : VT a b c D g i neg f, con a b c D g i e v.1 ∈ Set.range fun p : G ⧸ D =>
        con a b c D g i e (lab a b c D g i neg f p) := by
      rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩
    refine joins_union (v := verT a b c D g i neg f) (φ := fun v => ⟨_, hφ v⟩)
      (ψ := fun w => ⟨_, hψ w⟩) (fun s hs => ?_) hS (fun R hR x => ?_)
    · have h := hver s (hfr s hs)
      rw [h s rfl, h (s * a) (hx_a H s), h (s * b * a) (by rw [hx_a H, hx_b H])]
      exact ⟨rfl, rfl, rfl⟩
    · have hz : ∀ z : Z, ∀ (v₀ v₁ v₂ : VT a b c D g i neg f), v₀.1 = Sum.inl z →
          v₁.1 = Sum.inr (Quotient.mk _ (tp a b D e (z, false))) →
          v₂.1 = Sum.inr (Quotient.mk _ (tp a b D e (z, true))) → R v₀ v₁ ∧ R v₀ v₂ := by
        intro z v₀ v₁ v₂ h0 h1 h2
        obtain ⟨r1, r2⟩ := hR (e z) (Finset.mem_image_of_mem _ (Finset.mem_univ z))
        have h := hver (e z) (K.free z)
        rw [h _ rfl, h (e z * a) (hx_a H _)] at r1
        rw [h _ rfl, h (e z * b * a) (by rw [hx_a H, hx_b H])] at r2
        have e0 : v₀ = ⟨lab a b c D g i neg f (e z : G ⧸ D), _, rfl⟩ :=
          Subtype.ext (h0.trans (by simp only [lab_on f (K.onC z), K.val z]))
        have e1 : v₁ = ⟨lab a b c D g i neg f ((e z * a : G) : G ⧸ D), _, rfl⟩ :=
          Subtype.ext (h1.trans (lab_off f (K.off (z, false))).symm)
        have e2 : v₂ = ⟨lab a b c D g i neg f ((e z * b * a : G) : G ⧸ D), _, rfl⟩ :=
          Subtype.ext (h2.trans (lab_off f (K.off (z, true))).symm)
        rw [e0, e1, e2]
        exact ⟨r1, r2⟩
      have m0 : ∀ z : Z, (Sum.inl z : Z ⊕ Quotient (Bs a b c D g i)) ∈
          Set.range (lab a b c D g i neg f) := fun z =>
        ⟨_, by rw [lab_on f (K.onC z), K.val z]⟩
      have m1 : ∀ q, (Sum.inr (Quotient.mk _ (tp a b D e q)) : Z ⊕ Quotient (Bs a b c D g i)) ∈
          Set.range (lab a b c D g i neg f) := fun q => ⟨_, lab_off f (K.off q)⟩
      obtain ⟨x, hxr⟩ := x
      rcases x with z | q
      · exact (hz z _ ⟨_, m1 (z, false)⟩ _ rfl rfl rfl).2
      · by_cases h1 : ∃ z', q = Quotient.mk _ (tp a b D e (z', false))
        · obtain ⟨z, rfl⟩ := h1
          obtain ⟨r1, r2⟩ := hz z ⟨_, m0 z⟩ ⟨_, hxr⟩
            ⟨Sum.inr (con a b c D g i e (Sum.inr (Quotient.mk _ (tp a b D e (z, false))))),
              hψ ⟨_, hφ ⟨_, hxr⟩⟩⟩ rfl rfl (by simp only [con_false K])
          exact R.trans (R.symm r1) r2
        · push Not at h1
          have : (⟨Sum.inr q, hxr⟩ : VT a b c D g i neg f) =
              ⟨Sum.inr (con a b c D g i e (Sum.inr q)), hψ ⟨_, hφ ⟨_, hxr⟩⟩⟩ :=
            Subtype.ext (by simp only [con_other h1])
          exact this ▸ R.refl _
  · rw [card_bags K]
    have h1 := Finset.card_union_le S (Finset.univ.image e)
    have h2 : (Finset.univ.image e).card ≤ Fintype.card Z := Finset.card_image_le
    rw [Nat.card_eq_fintype_card (α := Z)]
    omega

/-- **Proposition 2, one vertex for the long cycle.** -/
theorem hamilton_unit [Fintype G] {e : Unit → G}
    (K : Clu a b c D g i neg (fun _ => ()) e) {S : Finset G}
    (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e)
    (hS : JoinsV a b (fun x : G => bagOf a b c D g i neg (fun _ => ()) e (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg (fun _ => ()) e)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨h1, h2, h3⟩ := joins_of_bags H I xa xb xc T B R K hX hS hcard
  have : Finite (VT a b c D g i neg (fun _ : G ⧸ D => ())) := Set.finite_range _
  have := Fintype.ofFinite (VT a b c D g i neg (fun _ : G ⧸ D => ()))
  rw [Nat.card_eq_fintype_card] at h3
  refine one_cycle_of_tree H.toHex I (col0_valid H (B.cv3 H xb xc T)) (verT_surj H xb xc T B R _)
    (fun x y => ⟨fun h => reach_of_ver H I xa xb xc T B R _ (Or.inl (Subtype.ext_iff.1 h)),
      fun h => Subtype.ext ?_⟩) h1 h2 h3
  rcases ver_reach H xb xc T B R (fun _ => ()) h with h | ⟨z, z', h1, h2⟩
  · exact h
  · exact h1.trans h2.symm

/-- **Proposition 2, the long cycle split into two vertices.** -/
theorem hamilton_bool [Fintype G] {e : Bool → G}
    (K : Clu a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e) {S : Finset G}
    (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e)
    (hS : JoinsV a b (fun x : G =>
      bagOf a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e (x : G ⧸ D)) S)
    (hcard : 2 * S.card + 1 ≤
      Nat.card (BagT a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) e)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨h1, h2, h3⟩ := joins_of_bags H I xa xb xc T B R K hX hS hcard
  have : Finite (VT a b c D g i neg (fun p : G ⧸ D => decide (¬ ∃ k, p = (g k : G ⧸ D)))) :=
    Set.finite_range _
  have := Fintype.ofFinite (VT a b c D g i neg (fun p : G ⧸ D => decide (¬ ∃ k, p = (g k : G ⧸ D))))
  rw [Nat.card_eq_fintype_card] at h3
  have m0 : ∀ z : Bool, (Sum.inl z : Bool ⊕ Quotient (Bs a b c D g i)) ∈
      Set.range (lab a b c D g i neg fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) := fun z =>
    ⟨_, by rw [lab_on _ (K.onC z), K.val z]⟩
  exact (split H I xa xb xc T B R (fun _ => rfl) h1 (z₁ := ⟨_, m0 true⟩) (z₂ := ⟨_, m0 false⟩) rfl rfl).one_cycle
    I (col0_valid H (B.cv3 H xb xc T)) H.toHex (verT_surj H xb xc T B R _)
    (fun h => by have := Subtype.ext_iff.1 h; simp at this) xa xb xc h2 h3

end

end ChainsQ.Mix
