import Shifts.Expander
import Shifts.Even

/-!
# Alternating groups, and classes that move many points

Two published theorems are explicit hypotheses: `PublishedExpanderConnected` on expander graphs and
`PublishedFixedPointFree` on character values of symmetric groups.
-/

open Equiv Finset

universe u v

namespace Shifts

/-- **Published** (M. Larsen and A. Shalev, *Characters of symmetric groups: sharp bounds and
applications*, Invent. Math. 174 (2008), 645–687). They prove `|χ(σ)| ≤ χ(1)^(1/2 + o(1))` for every
`σ` in the symmetric group of degree `m` without fixed points and every irreducible character `χ`, as
`m → ∞`. The characters that are not trivial on the alternating group have degree at least `m - 1` for
`m ≥ 5`, so the quotient `|χ(σ)| / χ(1)` tends to `0`, uniformly in `χ` and `σ`. Not proved here. -/
def PublishedFixedPointFree : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ (β : Type) [Fintype β] [DecidableEq β], m₀ ≤ Fintype.card β →
    ∀ σ : Perm β, (∀ x, σ x ≠ x) → RatioBound (alternatingGroup β) σ ε

/-- A tour for an action that comes from a homomorphism. -/
lemma Tour.map {G' G V : Type*} [Group G'] [Group G] [MulAction G' V] [MulAction G V] (φ : G' →* G)
    (hφ : ∀ (g : G') (v : V), g • v = φ g • v) {T : Set G'} {S : Set G} (hT : ∀ t ∈ T, φ t ∈ S)
    {H : Subgroup G'} {x : V} {κ : Perm V} (h : Tour T H (MulAction.orbit H x) κ) :
    Tour S (H.map φ) (MulAction.orbit (H.map φ) x) κ := by
  have e : MulAction.orbit (H.map φ) x = MulAction.orbit H x := by
    ext y
    constructor
    · rintro ⟨⟨_, g, hg, rfl⟩, rfl⟩
      exact ⟨⟨g, hg⟩, hφ g x⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨⟨φ g, g, hg, rfl⟩, (hφ g x).symm⟩
  rw [e]
  refine ⟨h.out, fun y hy => ?_, h.one⟩
  obtain ⟨t, ht, htH, e⟩ := h.arc y hy
  exact ⟨φ t, hT t ht, ⟨t, htH, rfl⟩, by rw [e, hφ]⟩

lemma card_support_of_isConj {α : Type*} [Fintype α] [DecidableEq α] {σ τ : Perm α}
    (h : IsConj σ τ) : σ.support.card = τ.support.card := by
  rw [← Perm.sum_cycleType, ← Perm.sum_cycleType, Perm.isConj_iff_cycleType_eq.1 h]

/-- `1` and the permutations with the same cycle type as `σ`. -/
def cls {α : Type*} (σ : Perm α) : Set (Perm α) := {τ | τ = 1 ∨ IsConj σ τ}

section cls
variable {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}

lemma cls_inv : ∀ s ∈ cls σ, s⁻¹ ∈ cls σ := by
  rintro s (rfl | h)
  · exact Or.inl inv_one
  · refine Or.inr (h.trans ?_)
    rw [Perm.isConj_iff_cycleType_eq, Perm.cycleType_inv]

omit [Fintype α] [DecidableEq α] in
lemma cls_conj : ∀ g : Perm α, ∀ s ∈ cls σ, g * s * g⁻¹ ∈ cls σ := by
  rintro g s (rfl | h)
  · exact Or.inl (by simp)
  · exact Or.inr (h.trans (isConj_iff.2 ⟨g, rfl⟩))

lemma cls_card : ∀ s ∈ cls σ, s.support.card ≤ σ.support.card := by
  rintro s (rfl | h)
  · simp
  · rw [card_support_of_isConj h]

lemma cls_even (hσ : σ ∈ alternatingGroup α) : ∀ s ∈ cls σ, s ∈ alternatingGroup α := by
  rintro s (rfl | h)
  · exact one_mem _
  · obtain ⟨g, rfl⟩ := isConj_iff.1 h
    exact (inferInstance : (alternatingGroup α).Normal).conj_mem _ hσ g

end cls

/-- The even permutations of the points that `σ` moves. -/
theorem large_bottom (hpub : PublishedExpanderConnected) (hls : PublishedFixedPointFree) :
    ∃ m₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Perm α), σ ∈ alternatingGroup α →
      m₀ ≤ σ.support.card → ∀ (V : Type) [Finite V] [MulAction (Perm α) V],
        EdgeFull (cls σ) (evenFix σ.support) V := by
  classical
  obtain ⟨ε, hε, h⟩ := tour_of_ratio.{0} hpub
  obtain ⟨m₀, hm⟩ := hls ε hε
  refine ⟨m₀, ?_⟩
  intro α _ _ σ hσ hcard V _ _ x r hr hrA hrx
  let ψ : Perm {y // y ∈ σ.support} →* Perm α := Perm.ofSubtype
  let _ : MulAction (Perm {y // y ∈ σ.support}) V := MulAction.compHom V ψ
  have hψ : ∀ g (v : V), g • v = ψ g • v := fun g v => rfl
  have hsign : ∀ τ, τ ∈ alternatingGroup {y // y ∈ σ.support} ↔ ψ τ ∈ alternatingGroup α := by
    intro τ
    rw [Perm.mem_alternatingGroup, Perm.mem_alternatingGroup, Perm.sign_ofSubtype]
  -- every permutation of the points that `σ` moves comes from the small group
  have hlift : ∀ g ∈ fixOut σ.support, ∃ g', ψ g' = g := by
    intro g hg
    have h1 : ∀ y, g y ∈ σ.support ↔ y ∈ σ.support := by
      intro y
      constructor
      · intro h'
        by_contra hy
        rw [hg y hy] at h'; exact hy h'
      · exact apply_mem hg
    refine ⟨g.subtypePerm h1, Perm.ofSubtype_subtypePerm h1 fun y hy => ?_⟩
    by_contra h'
    exact hy (hg y h')
  have hmap : (alternatingGroup {y // y ∈ σ.support}).map ψ = evenFix σ.support := by
    ext g
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fun y hy => Perm.ofSubtype_apply_of_not_mem g hy, (hsign g).1 hg⟩
    · intro hg
      obtain ⟨g', rfl⟩ := hlift g hg.1
      exact ⟨g', (hsign g').2 hg.2, rfl⟩
  let T : Finset (Perm {y // y ∈ σ.support}) := univ.filter fun τ => IsConj σ (ψ τ)
  have hT : ∀ τ, τ ∈ T ↔ IsConj σ (ψ τ) := fun τ => by simp [T]
  have hres := h (Perm {y // y ∈ σ.support}) V (alternatingGroup _) T (fun g s hs => ?_) (fun s hs => ?_)
    (fun s hs => ?_) (fun s hs => ?_) x
  · rcases hr with rfl | hr
    · exact absurd (one_smul _ x) hrx
    obtain ⟨r', rfl⟩ := hlift r hrA.1
    obtain ⟨κ, k1, k2⟩ := hres.1 r' ((hT r').2 hr) hrx
    refine ⟨κ, ?_, k2⟩
    rw [← hmap]
    exact k1.map ψ hψ fun t ht => Or.inr ((hT t).1 ht)
  · rw [hT] at hs ⊢
    rw [map_mul, map_mul, map_inv]
    exact hs.trans (isConj_iff.2 ⟨ψ g, rfl⟩)
  · rw [hT] at hs ⊢
    rw [map_inv]
    refine hs.trans ?_
    rw [Perm.isConj_iff_cycleType_eq, Perm.cycleType_inv]
  · rw [hsign]
    exact cls_even hσ _ (Or.inr ((hT s).1 hs))
  · refine hm _ (by rwa [Fintype.card_coe]) s fun y hy => ?_
    -- `ψ s` moves as many points as `σ`, so it moves all of them
    have h1 := card_support_of_isConj ((hT s).1 hs)
    rw [Perm.support_ofSubtype, card_map] at h1
    have h2 : s.support = univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_coe]; convert h1.symm)
    have h3 : y ∈ s.support := by rw [h2]; exact mem_univ y
    exact Perm.mem_support.1 h3 hy

/-- **Theorem 12.** There is a number `m₀` with the following property. Let the alternating group of a
finite set act transitively on the vertices of a graph with at least three vertices, and let `σ` be an
even permutation that moves at least `m₀` points. If every permutation with the cycle type of `σ` moves
each vertex to a neighbour or fixes it, the graph has a Hamilton cycle, and every edge from `x` to
`τ • x` with `τ` of this type is on one. -/
theorem alternating_large_support (hpub : PublishedExpanderConnected)
    (hls : PublishedFixedPointFree) :
    ∃ m₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (X : Type v) [Fintype X] [DecidableEq X]
      [MulAction (alternatingGroup α) X] [MulAction.IsPretransitive (alternatingGroup α) X]
      (Γ : SimpleGraph X) (σ : alternatingGroup α), m₀ ≤ (σ : Perm α).support.card →
      3 ≤ Fintype.card X →
      (∀ τ : alternatingGroup α, IsConj (σ : Perm α) τ → ∀ x : X, τ • x = x ∨ Γ.Adj x (τ • x)) →
      Γ.IsHamiltonian ∧ ∀ τ : alternatingGroup α, IsConj (σ : Perm α) τ → ∀ x : X, τ • x ≠ x →
        ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, τ • x) ∈ p.edges := by
  classical
  obtain ⟨m₀, h⟩ := large_bottom hpub hls
  refine ⟨max m₀ 2, ?_⟩
  intro α _ _ X _ _ _ _ Γ σ hσ h3 hadj
  have hm : m₀ ≤ (σ : Perm α).support.card := (le_max_left _ _).trans hσ
  have h2 : 2 ≤ (σ : Perm α).support.card := (le_max_right _ _).trans hσ
  have hσ1 : (σ : Perm α) ≠ 1 := by
    intro h; rw [h, Perm.support_one] at h2; simp at h2
  have hσA : (σ : Perm α) ∈ fixOut (σ : Perm α).support := fun y hy => Perm.notMem_support.1 hy
  have h1 : (1 : Perm α) ∈ cls (σ : Perm α) := Or.inl rfl
  have hσc : (σ : Perm α) ∈ cls (σ : Perm α) := Or.inr (IsConj.refl _)
  have hgen : evenFix (σ : Perm α).support ≤
      Subgroup.closure (cls (σ : Perm α) ∩ evenFix (σ : Perm α).support) :=
    gen_of_edgeFull (h α σ σ.2 hm (Perm α)) ⟨σ, hσc, ⟨hσA, σ.2⟩, hσ1⟩
  have hup : ∀ (V : Type) [Finite V] [MulAction (Perm α) V],
      alternatingGroup α ≤ Subgroup.closure (cls (σ : Perm α) ∩ alternatingGroup α) ∧
        EdgeFull (cls (σ : Perm α)) (alternatingGroup α) V := by
    intro V _ _
    have := even_up h1 cls_inv cls_conj (cls_even σ.2) h2 cls_card hσc hσA hσ1 hgen
      (h α σ σ.2 hm V) univ (subset_univ _)
    rwa [evenFix_univ] at this
  have hfull : AllEdges {s : alternatingGroup α | (s : Perm α) ∈ cls (σ : Perm α)} X :=
    even_allEdges fun L => (hup (Perm α ⧸ L)).2
  have hadj' : ∀ s ∈ {s : alternatingGroup α | (s : Perm α) ∈ cls (σ : Perm α)}, ∀ x : X,
      s • x = x ∨ Γ.Adj x (s • x) := by
    rintro s (hs | hs) x
    · rw [show s = 1 from Subtype.ext hs]; exact Or.inl (one_smul _ x)
    · exact hadj s hs x
  have hmove : ∃ r ∈ {s : alternatingGroup α | (s : Perm α) ∈ cls (σ : Perm α)}, ∃ x : X,
      r • x ≠ x := by
    by_contra hc
    push Not at hc
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card X)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (alternatingGroup α) x y
    have hle : (⊤ : Subgroup (alternatingGroup α)) ≤ MulAction.stabilizer _ x := by
      rw [← closure_subtype (hup (Perm α)).1, Subgroup.closure_le]
      exact fun s hs => hc s hs x
    exact hxy (hle (Subgroup.mem_top g)).symm
  exact ⟨hfull.isHamiltonian h3 hadj' hmove, fun τ hτ x hx => hfull.cycle h3 hadj' (Or.inr hτ) hx⟩

/-- **One conjugacy class.** In the same situation it is enough that the conjugates of `σ` in the
alternating group move each vertex to a neighbour or fix it, if `σ` fixes at least two points. -/
theorem alternating_one_class (hpub : PublishedExpanderConnected) (hls : PublishedFixedPointFree) :
    ∃ m₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (X : Type v) [Fintype X] [DecidableEq X]
      [MulAction (alternatingGroup α) X] [MulAction.IsPretransitive (alternatingGroup α) X]
      (Γ : SimpleGraph X) (σ : alternatingGroup α), m₀ ≤ (σ : Perm α).support.card →
      (σ : Perm α).support.card + 2 ≤ Fintype.card α → 3 ≤ Fintype.card X →
      (∀ g : alternatingGroup α, ∀ x : X,
        (g * σ * g⁻¹) • x = x ∨ Γ.Adj x ((g * σ * g⁻¹) • x)) →
      Γ.IsHamiltonian ∧ ∀ τ : alternatingGroup α, IsConj (σ : Perm α) τ → ∀ x : X, τ • x ≠ x →
        ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, τ • x) ∈ p.edges := by
  obtain ⟨m₀, h⟩ := alternating_large_support.{v} hpub hls
  refine ⟨m₀, ?_⟩
  intro α _ _ X _ _ _ _ Γ σ hσ hfix h3 hadj
  refine h α X Γ σ hσ h3 fun τ hτ x => ?_
  -- two points that `σ` fixes
  have hc : 1 < ((σ : Perm α).support)ᶜ.card := by rw [card_compl]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
  rw [mem_compl, Perm.notMem_support] at ha hb
  have hcomm : (σ : Perm α) * swap a b = swap a b * σ := by
    rw [Equiv.mul_swap_eq_swap_mul, ha, hb]
  obtain ⟨g, hg⟩ := isConj_iff.1 hτ
  rcases Int.units_eq_one_or (Perm.sign g) with hs | hs
  · have : τ = ⟨g, Perm.mem_alternatingGroup.2 hs⟩ * σ * (⟨g, Perm.mem_alternatingGroup.2 hs⟩)⁻¹ :=
      Subtype.ext hg.symm
    rw [this]; exact hadj _ x
  · have hs' : g * swap a b ∈ alternatingGroup α := by
      rw [Perm.mem_alternatingGroup, map_mul, hs, Perm.sign_swap hab]; rfl
    have : τ = ⟨g * swap a b, hs'⟩ * σ * (⟨g * swap a b, hs'⟩)⁻¹ := by
      apply Subtype.ext
      show (τ : Perm α) = g * swap a b * σ * (g * swap a b)⁻¹
      rw [mul_assoc g, ← hcomm, mul_inv_rev, ← hg]
      group
    rw [this]; exact hadj _ x

end Shifts

#print axioms Shifts.alternating_large_support
#print axioms Shifts.alternating_one_class
