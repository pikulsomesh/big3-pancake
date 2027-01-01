import Shifts.Expander
import Shifts.Extend
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# One conjugacy class with small character values, and `SL(n, q)`

Published theorems are explicit hypotheses: `PublishedExpanderConnected` on expander graphs, and
`PublishedGluckSL` and `PublishedSupportSL` on character values.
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

/-- Characters are constant on conjugacy classes. -/
lemma RatioBound.conj {G : Type*} [Group G] {N : Subgroup G} {s : G} {ε : ℝ} (h : RatioBound N s ε)
    (g : G) : RatioBound N (g * s * g⁻¹) ε := by
  intro E _ _ _ ρ h1 h2
  have e : LinearMap.trace ℂ E (ρ (g * s * g⁻¹)) = LinearMap.trace ℂ E (ρ s) := by
    rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
    congr 2; group
  rw [e]; exact h E ρ h1 h2

/-- **Theorem 10.** There is an `ε > 0` with the following property. Let `s` be an element of a finite
group `G` such that `|χ(s)| ≤ ε χ(1)` and `|χ(s⁻¹)| ≤ ε χ(1)` for every irreducible character `χ` that is
not trivial. Let `G` act transitively on the vertices of a graph with at least three vertices, so that
each conjugate of `s` moves each vertex to a neighbour or fixes it. Then the graph has a Hamilton
cycle, and every edge from `x` to `g s g⁻¹ • x` is on one. -/
theorem class_cycle_of_ratio (hpub : PublishedExpanderConnected) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (G : Type) [Group G] [Finite G] (s : G), RatioBound ⊤ s ε →
      RatioBound ⊤ s⁻¹ ε → ∀ (X : Type v) [Fintype X] [DecidableEq X] [MulAction G X]
      [MulAction.IsPretransitive G X] (Γ : SimpleGraph X), 3 ≤ Fintype.card X →
      (∀ (g : G) (x : X), (g * s * g⁻¹) • x = x ∨ Γ.Adj x ((g * s * g⁻¹) • x)) →
      Γ.IsHamiltonian ∧ ∀ (g : G) (x : X), (g * s * g⁻¹) • x ≠ x →
        ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, (g * s * g⁻¹) • x) ∈ p.edges := by
  classical
  obtain ⟨ε, hε, h⟩ := cycle_of_ratio.{v} hpub
  refine ⟨ε, hε, ?_⟩
  intro G _ _ s hs hs' X _ _ _ _ Γ h3 hadj
  have : Fintype G := Fintype.ofFinite _
  let T : Finset G := univ.filter fun t => ∃ g, t = g * s * g⁻¹ ∨ t = g * s⁻¹ * g⁻¹
  have hmem : ∀ t, t ∈ T ↔ ∃ g, t = g * s * g⁻¹ ∨ t = g * s⁻¹ * g⁻¹ := fun t => by simp [T]
  have hres := h G T (fun g t ht => ?_) (fun t ht => ?_) ⟨s, (hmem s).2 ⟨1, Or.inl (by simp)⟩⟩
    (fun t ht => ?_) X Γ h3 (fun t ht x => ?_)
  · exact ⟨hres.1, fun g x hx => hres.2 _ ((hmem _).2 ⟨g, Or.inl rfl⟩) x hx⟩
  · obtain ⟨k, rfl | rfl⟩ := (hmem t).1 ht
    · exact (hmem _).2 ⟨g * k, Or.inl (by group)⟩
    · exact (hmem _).2 ⟨g * k, Or.inr (by group)⟩
  · obtain ⟨k, rfl | rfl⟩ := (hmem t).1 ht
    · exact (hmem _).2 ⟨k, Or.inr (by group)⟩
    · exact (hmem _).2 ⟨k, Or.inl (by group)⟩
  · obtain ⟨k, rfl | rfl⟩ := (hmem t).1 ht
    · exact hs.conj k
    · exact hs'.conj k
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

/-! ### Special linear groups -/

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

/-- No eigenspace of `s`, over any larger field, has codimension less than `k`. The largest such `k` is
called the support of `s`. -/
def SupportGe {F n : Type} [Field F] [Fintype n] [DecidableEq n] (k : ℕ)
    (s : SpecialLinearGroup n F) : Prop :=
  ∀ (K : Type) [Field K] [Algebra F K] (c : K),
    k ≤ ((s : Matrix n n F).map (algebraMap F K) - c • (1 : Matrix n n K)).rank

/-- **Published** (M. Larsen, A. Shalev and P. H. Tiep, *The Waring problem for finite simple groups*,
Ann. of Math. 174 (2011), 1885–1950, Theorem 4.3.6, as quoted in Liebeck's survey *Character ratios for
finite groups of Lie type, and applications*), stated for the groups `SL(n, q)`. They prove
`|χ(s)| < q^(-√k / 481) χ(1)` for every `s` of support at least `k` and every irreducible character `χ`
that is not trivial. So the quotient is as small as we like if the support is large, for all `q` at
once. Not proved here. -/
def PublishedSupportSL : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ (F : Type) [Field F] [Fintype F] (n : Type) [Fintype n]
    [DecidableEq n] (s : SpecialLinearGroup n F), SupportGe k s → RatioBound ⊤ s ε

lemma rank_smul_le {K n : Type} [Field K] [Fintype n] [DecidableEq n] (a : K) (A : Matrix n n K) :
    (a • A).rank ≤ A.rank := by
  have : a • A = (a • (1 : Matrix n n K)) * A := by rw [smul_mul_assoc, one_mul]
  rw [this]; exact rank_mul_le_right _ _

lemma SupportGe.inv {F n : Type} [Field F] [Fintype n] [DecidableEq n] {k : ℕ}
    {s : SpecialLinearGroup n F} (h : SupportGe k s) : SupportGe k s⁻¹ := by
  intro K _ _ c
  let A := (s : Matrix n n F).map (algebraMap F K)
  let B := ((s⁻¹ : SpecialLinearGroup n F) : Matrix n n F).map (algebraMap F K)
  have hAB : A * B = 1 := by
    have h1 : (s : Matrix n n F) * ((s⁻¹ : SpecialLinearGroup n F) : Matrix n n F) = 1 := by
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
    have h2 := congrArg (fun M : Matrix n n F => M.map (algebraMap F K)) h1
    simpa [Matrix.map_mul, A, B] using h2
  show k ≤ (B - c • (1 : Matrix n n K)).rank
  by_cases hc : c = 0
  · rw [hc, zero_smul, sub_zero]
    refine (h K 0).trans ?_
    rw [zero_smul, sub_zero]
    have h3 : B.rank = Fintype.card n :=
      rank_of_isUnit B ((isUnit_iff_exists).2 ⟨A, mul_eq_one_comm.1 hAB, hAB⟩)
    rw [h3]; exact rank_le_card_width _
  · refine (h K c⁻¹).trans ?_
    have e : A - c⁻¹ • (1 : Matrix n n K) = (-c)⁻¹ • (A * (B - c • (1 : Matrix n n K))) := by
      rw [mul_sub, hAB, mul_smul_comm, mul_one, smul_sub, smul_smul, inv_neg, neg_mul,
        inv_mul_cancel₀ hc, neg_smul, neg_smul, one_smul]
      abel
    change (A - c⁻¹ • (1 : Matrix n n K)).rank ≤ _
    rw [e]
    exact (rank_smul_le _ _).trans (rank_mul_le_right _ _)

instance {F n : Type} [Field F] [Finite F] [Fintype n] [DecidableEq n] :
    Finite (SpecialLinearGroup n F) := by
  have : Finite (Matrix n n F) := inferInstanceAs (Finite (n → n → F))
  exact Finite.of_injective (fun s : SpecialLinearGroup n F => (s : Matrix n n F))
    Subtype.val_injective

/-- **Theorem 11, large fields.** There is a number `q₀` with the following property. Let `F` be a finite
field with at least `q₀` elements, let `SL(n, F)`, `n ≥ 2`, act transitively on the vertices of a graph
with at least three vertices, and let `s` be an element that is not central. If each conjugate of `s`
moves each vertex to a neighbour or fixes it, the graph has a Hamilton cycle, and every edge from `x`
to `g s g⁻¹ • x` is on one. -/
theorem special_linear_large_field (hpub : PublishedExpanderConnected) (hgl : PublishedGluckSL) :
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F] (n : Type) [Fintype n] [DecidableEq n],
      q₀ ≤ Fintype.card F → 2 ≤ Fintype.card n → ∀ (X : Type v) [Fintype X] [DecidableEq X]
      [MulAction (SpecialLinearGroup n F) X] [MulAction.IsPretransitive (SpecialLinearGroup n F) X]
      (Γ : SimpleGraph X) (s : SpecialLinearGroup n F),
      s ∉ Subgroup.center (SpecialLinearGroup n F) → 3 ≤ Fintype.card X →
      (∀ (g : SpecialLinearGroup n F) (x : X),
        (g * s * g⁻¹) • x = x ∨ Γ.Adj x ((g * s * g⁻¹) • x)) →
      Γ.IsHamiltonian ∧ ∀ (g : SpecialLinearGroup n F) (x : X), (g * s * g⁻¹) • x ≠ x →
        ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, (g * s * g⁻¹) • x) ∈ p.edges := by
  obtain ⟨ε, hε, h⟩ := class_cycle_of_ratio.{v} hpub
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
  have hs' : s⁻¹ ∉ Subgroup.center (SpecialLinearGroup n F) := fun h => hs (inv_mem_iff.1 h)
  exact h (SpecialLinearGroup n F) s ((hc F n hq4 hn s hs).mono hsmall)
    ((hc F n hq4 hn s⁻¹ hs').mono hsmall) X Γ h3 hadj

/-- **Theorem 11, all fields.** There is a number `k₀` with the following property. Let `F` be any finite
field, let `SL(n, F)` act transitively on the vertices of a graph with at least three vertices, and let
`s` be an element of support at least `k₀`. If each conjugate of `s` moves each vertex to a neighbour or
fixes it, the graph has a Hamilton cycle, and every edge from `x` to `g s g⁻¹ • x` is on one. -/
theorem special_linear_large_support (hpub : PublishedExpanderConnected)
    (hlst : PublishedSupportSL) :
    ∃ k₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F] (n : Type) [Fintype n] [DecidableEq n]
      (X : Type v) [Fintype X] [DecidableEq X] [MulAction (SpecialLinearGroup n F) X]
      [MulAction.IsPretransitive (SpecialLinearGroup n F) X] (Γ : SimpleGraph X)
      (s : SpecialLinearGroup n F), SupportGe k₀ s → 3 ≤ Fintype.card X →
      (∀ (g : SpecialLinearGroup n F) (x : X),
        (g * s * g⁻¹) • x = x ∨ Γ.Adj x ((g * s * g⁻¹) • x)) →
      Γ.IsHamiltonian ∧ ∀ (g : SpecialLinearGroup n F) (x : X), (g * s * g⁻¹) • x ≠ x →
        ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, (g * s * g⁻¹) • x) ∈ p.edges := by
  obtain ⟨ε, hε, h⟩ := class_cycle_of_ratio.{v} hpub
  obtain ⟨k, hk⟩ := hlst ε hε
  refine ⟨k, ?_⟩
  intro F _ _ n _ _ X _ _ _ _ Γ s hs h3 hadj
  exact h (SpecialLinearGroup n F) s (hk F n s hs) (hk F n s⁻¹ hs.inv) X Γ h3 hadj

end Shifts

#print axioms Shifts.special_linear_large_field
#print axioms Shifts.special_linear_large_support
