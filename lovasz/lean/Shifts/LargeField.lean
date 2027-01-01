import Shifts.Expander
import Shifts.Extend
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Any non-central class in `SL(n, q)`, for large `q`

Two published theorems are explicit hypotheses: `PublishedExpanderConnected` on expander graphs and
`PublishedGluckSL` on character values.
-/

open Equiv Finset

universe u v

namespace Shifts

/-- **From small character ratios to Hamilton cycles.** `G` is a finite group and `T` is a nonempty set
of elements, closed under conjugation and inverses, whose character ratios are at most `ε` for every
irreducible representation that is not trivial. `G` acts transitively on the vertices of a graph, and
each element of `T` moves each vertex to a neighbour or fixes it. Then the graph is Hamiltonian, and
every edge from `x` to `r • x` with `r ∈ T` is on a Hamilton cycle. -/
theorem cycle_of_ratio (hpub : PublishedExpanderConnected) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (G : Type) [Group G] [Finite G] (T : Finset G),
      (∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T) → (∀ s ∈ T, s⁻¹ ∈ T) → T.Nonempty →
      (∀ s ∈ T, RatioBound ⊤ s ε) → ∀ (X : Type v) [Fintype X] [DecidableEq X] [MulAction G X]
      [MulAction.IsPretransitive G X] (Γ : SimpleGraph X), 3 ≤ Fintype.card X →
      (∀ s ∈ T, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) →
      Γ.IsHamiltonian ∧ ∀ r ∈ T, ∀ x : X, r • x ≠ x →
        ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  obtain ⟨ε, hε, h⟩ := tour_of_ratio.{0} hpub
  refine ⟨ε, hε, ?_⟩
  intro G _ _ T hTc hTi hT hr X _ _ _ _ Γ h3 hadj
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card X)
  obtain ⟨L, i, hi, he⟩ := exists_extension (MonoidHom.id G) Function.injective_id x
  have htop : (MonoidHom.id G).range = ⊤ := MonoidHom.range_eq_top.2 Function.surjective_id
  have hfull : AllEdges (T : Set G) X :=
    AllEdges.of_edgeFull (S := (T : Set G)) (MonoidHom.id G) i hi he (by
      rw [htop]
      exact fun z r hr' _ hrz => (h G (G ⧸ L) ⊤ T hTc hTi (fun _ _ => trivial) hr z).1 r hr' hrz)
  have hmove : ∃ r ∈ (T : Set G), ∃ z : X, r • z ≠ z := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    obtain ⟨r, hr', hrx⟩ := (h G (G ⧸ L) ⊤ T hTc hTi (fun _ _ => trivial) hr (i x)).2 hT (i (g • x))
      ⟨⟨g, trivial⟩, (he g x).symm⟩ fun e => hxy (hi e).symm
    exact ⟨r, hr', x, fun e => hrx (by rw [← MonoidHom.id_apply G r, ← he, e])⟩
  exact ⟨hfull.isHamiltonian h3 hadj hmove, fun r hr' x hrx => hfull.cycle h3 hadj hr' hrx⟩

open Matrix

/-- **Published** (D. Gluck, *Sharper character value estimates for groups of Lie type*, J. Algebra 174
(1995), 229–266, in the form quoted in the introduction of Bezrukavnikov, Liebeck, Shalev and Tiep,
*Character bounds for finite groups of Lie type*, 2018), stated for the groups `SL(n, q)`: there is an
absolute constant `c` such that `|χ(s)| ≤ c q^(-1/2) χ(1)` for every `s` that is not central and every
irreducible character `χ` that is not trivial. (For `q ≥ 4` the trivial character is the only one of
degree 1.) Not proved here. -/
def PublishedGluckSL : Prop :=
  ∃ c : ℝ, ∀ (F : Type) [Field F] [Fintype F] (n : Type) [Fintype n] [DecidableEq n],
    4 ≤ Fintype.card F → 2 ≤ Fintype.card n → ∀ s : SpecialLinearGroup n F,
      s ∉ Subgroup.center (SpecialLinearGroup n F) → RatioBound ⊤ s (c / √(Fintype.card F))

/-- **Theorem 10.** There is a number `q₀` with the following property. Let `F` be a finite field with
at least `q₀` elements, let `SL(n, F)`, `n ≥ 2`, act transitively on the vertices of a graph with at
least three vertices, and let `s` be an element that is not central. If each conjugate of `s` moves each
vertex to a neighbour or fixes it, the graph has a Hamilton cycle, and every edge from `x` to
`g s g⁻¹ • x` is on one. -/
theorem special_linear_large_field (hpub : PublishedExpanderConnected) (hgl : PublishedGluckSL) :
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F] (n : Type) [Fintype n] [DecidableEq n],
      q₀ ≤ Fintype.card F → 2 ≤ Fintype.card n → ∀ (X : Type v) [Fintype X] [DecidableEq X]
      [MulAction (SpecialLinearGroup n F) X] [MulAction.IsPretransitive (SpecialLinearGroup n F) X]
      (Γ : SimpleGraph X) (s : SpecialLinearGroup n F),
      s ∉ Subgroup.center (SpecialLinearGroup n F) → 3 ≤ Fintype.card X →
      (∀ g : SpecialLinearGroup n F, ∀ x : X,
        (g * s * g⁻¹) • x = x ∨ Γ.Adj x ((g * s * g⁻¹) • x)) →
      Γ.IsHamiltonian ∧ ∀ (g : SpecialLinearGroup n F) (x : X), (g * s * g⁻¹) • x ≠ x →
        ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, (g * s * g⁻¹) • x) ∈ p.edges := by
  classical
  obtain ⟨ε, hε, h⟩ := cycle_of_ratio.{v} hpub
  obtain ⟨c, hc⟩ := hgl
  obtain ⟨m, hm⟩ := exists_nat_ge ((c / ε) ^ 2)
  refine ⟨max 4 m, ?_⟩
  intro F _ _ n _ _ hq hn X _ _ _ _ Γ s hs h3 hadj
  have hq4 : 4 ≤ Fintype.card F := (le_max_left _ _).trans hq
  have hqm : m ≤ Fintype.card F := (le_max_right _ _).trans hq
  have hqpos : (0 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have hsmall : c / √(Fintype.card F) ≤ ε := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hqpos), ← div_le_iff₀' hε]
    refine Real.le_sqrt_of_sq_le (hm.trans ?_)
    exact_mod_cast hqm
  have : Finite (SpecialLinearGroup n F) := by
    have : Finite (Matrix n n F) := inferInstanceAs (Finite (n → n → F))
    exact Finite.of_injective (fun s : SpecialLinearGroup n F => (s : Matrix n n F))
      Subtype.val_injective
  have : Fintype (SpecialLinearGroup n F) := Fintype.ofFinite _
  let T : Finset (SpecialLinearGroup n F) := univ.filter fun t => ∃ g, t = g * s * g⁻¹ ∨ t = g * s⁻¹ * g⁻¹
  have hmem : ∀ t, t ∈ T ↔ ∃ g, t = g * s * g⁻¹ ∨ t = g * s⁻¹ * g⁻¹ := fun t => by simp [T]
  have hcenter : ∀ {a : SpecialLinearGroup n F}, a ∉ Subgroup.center (SpecialLinearGroup n F) →
      ∀ g, g * a * g⁻¹ ∉ Subgroup.center (SpecialLinearGroup n F) := by
    intro a ha g h
    have := (inferInstance : (Subgroup.center (SpecialLinearGroup n F)).Normal).conj_mem _ h g⁻¹
    apply ha
    simpa [mul_assoc] using this
  have hs' : s⁻¹ ∉ Subgroup.center (SpecialLinearGroup n F) := fun h => hs (inv_mem_iff.1 h)
  have hres := h (SpecialLinearGroup n F) T (fun g t ht => ?_) (fun t ht => ?_)
    ⟨s, (hmem s).2 ⟨1, Or.inl (by simp)⟩⟩ (fun t ht => ?_) X Γ h3 (fun t ht x => ?_)
  · exact ⟨hres.1, fun g x hx => hres.2 _ ((hmem _).2 ⟨g, Or.inl rfl⟩) x hx⟩
  · obtain ⟨k, rfl | rfl⟩ := (hmem t).1 ht
    · exact (hmem _).2 ⟨g * k, Or.inl (by group)⟩
    · exact (hmem _).2 ⟨g * k, Or.inr (by group)⟩
  · obtain ⟨k, rfl | rfl⟩ := (hmem t).1 ht
    · exact (hmem _).2 ⟨k, Or.inr (by group)⟩
    · exact (hmem _).2 ⟨k, Or.inl (by group)⟩
  · have ht' : t ∉ Subgroup.center (SpecialLinearGroup n F) := by
      obtain ⟨k, rfl | rfl⟩ := (hmem t).1 ht
      · exact hcenter hs k
      · exact hcenter hs' k
    exact (hc F n hq4 hn t ht').mono hsmall
  · obtain ⟨k, rfl | rfl⟩ := (hmem t).1 ht
    · exact hadj k x
    · -- a step by the inverse is a step back
      by_cases hx : (k * s⁻¹ * k⁻¹) • x = x
      · exact Or.inl hx
      right
      have e : (k * s * k⁻¹) • (k * s⁻¹ * k⁻¹) • x = x := by
        rw [← mul_smul]
        have : k * s * k⁻¹ * (k * s⁻¹ * k⁻¹) = 1 := by group
        rw [this, one_smul]
      rcases hadj k ((k * s⁻¹ * k⁻¹) • x) with h1 | h1
      · exact absurd (h1.symm.trans e) hx
      · rw [e] at h1; exact h1.symm

end Shifts

#print axioms Shifts.special_linear_large_field
