import Straight.Chain

/-! On some hexagons the two matchings are exchanged (`STRAIGHT.md`, section 6). A closed chain may
then leave every hexagon on either side. -/

namespace Straight

universe u

open Finset SimpleGraph HardCase
open Classical

set_option linter.unusedSectionVars false

/-- The same hexagons, with the two matchings exchanged on the hexagons of `S`. -/
noncomputable def Hexes.swap {E : Type*} (Z : Hexes E) (S : E → Prop) (hα : ∀ x, S (Z.α x) ↔ S x)
    (hβ : ∀ x, S (Z.β x) ↔ S x) : Hexes E where
  τ := Z.τ
  α x := if S x then Z.β x else Z.α x
  β x := if S x then Z.α x else Z.β x
  ττ := Z.ττ
  αα x := by by_cases h : S x <;> simp [h, hα, hβ, Z.αα, Z.ββ]
  ββ x := by by_cases h : S x <;> simp [h, hα, hβ, Z.αα, Z.ββ]
  braid x := by by_cases h : S x <;> simp [h, hα, hβ, Z.braid]
  τ_ne := Z.τ_ne
  α_ne x := by by_cases h : S x <;> simp [h, Z.α_ne, Z.β_ne]
  β_ne x := by by_cases h : S x <;> simp [h, Z.α_ne, Z.β_ne]
  αβ_ne x := by
    by_cases h : S x
    · simpa [h] using (Z.αβ_ne x).symm
    · simpa [h] using Z.αβ_ne x
  o_ne x := by
    by_cases h : S x
    · simpa [h, hα, hβ, ← Z.braid] using Z.o_ne x
    · simpa [h, hα, hβ] using Z.o_ne x
  τα_ne x := by by_cases h : S x <;> simp [h, Z.τα_ne, Z.τβ_ne]
  τβ_ne x := by by_cases h : S x <;> simp [h, Z.τα_ne, Z.τβ_ne]

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ}
  {S : E → Prop} {hα : ∀ x, S (Z.α x) ↔ S x} {hβ : ∀ x, S (Z.β x) ↔ S x}

lemma swap_α {x : E} : (Z.swap S hα hβ).α x = if S x then Z.β x else Z.α x := rfl
lemma swap_β {x : E} : (Z.swap S hα hβ).β x = if S x then Z.α x else Z.β x := rfl

lemma swap_o (x : E) : (Z.swap S hα hβ).o x = Z.o x := by
  change (Z.swap S hα hβ).α ((Z.swap S hα hβ).β ((Z.swap S hα hβ).α x)) = _
  by_cases h : S x
  · simp only [swap_α, swap_β, h, hα, hβ, ite_true]; exact (Z.o_eq x).symm
  · simp only [swap_α, swap_β, h, hα, hβ, ite_false]; rfl

lemma swap_tri (x : E) : tri (Z.swap S hα hβ) pt x = tri Z pt x := by
  by_cases h : S x
  · simp only [tri, swap_α, swap_β, h, ite_true]; rw [pair_comm]
  · simp only [tri, swap_α, swap_β, h, ite_false]

/-- The points stay the same. -/
lemma PS.swap (H : PS Z pt n) : PS (Z.swap S hα hβ) pt n := by
  have hSo : ∀ x, S (Z.o x) ↔ S x := fun x => by
    change S (Z.α (Z.β (Z.α x))) ↔ _; rw [hα, hβ, hα]
  refine ⟨⟨H.pτ, fun x => by rw [swap_o]; exact H.po x, fun x => ?_, fun x => ?_, fun x => ?_, H.fib,
    fun f q k1 k2 => H.circ f q k1 fun x hx => by rw [← k2 x hx, swap_o], fun R hR => H.con R ?_⟩, ?_⟩
  · by_cases h : S x <;> simp [swap_α, h, H.pα, H.pβ]
  · by_cases h : S x <;> simp [swap_β, h, H.pα, H.pβ]
  · by_cases h : S x
    · simpa [swap_α, swap_β, h] using (H.pαβ x).symm
    · simpa [swap_α, swap_β, h] using H.pαβ x
  · intro x hx
    by_cases h : S x
    · have := hR (Z.o x) (by rwa [H.po])
      rwa [swap_α, ite_eq_left ((hSo x).2 h), H.pβo] at this
    · have := hR x hx
      rwa [swap_α, ite_eq_right h] at this
  · intro x y h1 h2
    simp only [swap_α] at h2
    by_cases hx : S x <;> by_cases hy : S y <;> simp only [hx, hy, ite_true, ite_false] at h2
    · have := H.one (Z.o x) (Z.o y) (by rw [H.po, H.po, h1]) (by rw [H.pαo, H.pαo, h2])
      rw [← Z.oo x, this, Z.oo]
    · have := H.one (Z.o x) y (by rw [H.po, h1]) (by rw [H.pαo, h2])
      exact absurd ((hSo x).2 hx) (this ▸ hy)
    · have := H.one x (Z.o y) (by rw [H.po, h1]) (by rw [H.pαo, h2])
      exact absurd ((hSo y).2 hy) (this ▸ hx)
    · exact H.one x y h1 h2

/-- The symmetries stay the same. -/
lemma Symm.swap {Γ : Type*} [Group Γ] [MulAction Γ Q] (Y : Symm Z pt (fun _ => True) n Γ) :
    Symm (Z.swap S hα hβ) pt (fun _ => True) n Γ where
  act γ := by
    obtain ⟨σ, hσ⟩ := Y.act γ
    exact ⟨σ, fun x => by rw [swap_tri, swap_tri, hσ]⟩
  trans x y h := by
    obtain ⟨γ, h1, h2⟩ := Y.trans x y h
    refine ⟨γ, h1, ?_⟩
    simp only [swap_α, swap_β]
    by_cases hx : S x <;> by_cases hy : S y <;> simp only [hx, hy, ite_true, ite_false] <;> tauto
  crα _ := Iff.rfl
  crβ _ := Iff.rfl
  kind := Or.inl fun _ => trivial

/-- **A switch along a closed chain of hexagons**, where the two matchings are exchanged on some of
the hexagons. -/
theorem PS.cycle_chain_swap {V : Type u} [Fintype V] {Γ : Type*} [Group Γ] [MulAction Γ Q] {π : E → V}
    {C₀ C₁ : E → Prop} (H : PS Z pt n) (Y : Symm Z pt (fun _ => True) n Γ)
    (K : Chain (Z.swap S hα hβ) pt C₀ C₁)
    (hv : Even (Fintype.card Q)) (h0 : 0 < (univ.filter C₁).card) (he : Even (univ.filter C₁).card)
    (hn : 12 * (univ.filter C₁).card ≤ n) (hπ : ∀ x y, π x = π y ↔ y = x ∨ y = Z.τ x)
    (hsur : Function.Surjective π) (X : SimpleGraph V) (hXα : ∀ x, X.Adj (π x) (π (Z.α x)))
    (hXβ : ∀ x, X.Adj (π x) (π (Z.β x))) (hne : ∀ x, π (Z.α x) ≠ π (Z.β x))
    (hne4 : ∀ x, π (Z.α x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.α x) ≠ π (Z.β (Z.τ x)) ∧
      π (Z.β x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.β x) ≠ π (Z.β (Z.τ x))) (v : V) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  refine PS.cycle_chain (Z := Z.swap S hα hβ) H.swap Y.swap K hv h0 he hn hπ hsur X
    (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) v
  · by_cases h : S x <;> simp only [swap_α, h, ite_true, ite_false]
    exacts [hXβ x, hXα x]
  · by_cases h : S x <;> simp only [swap_β, h, ite_true, ite_false]
    exacts [hXα x, hXβ x]
  · by_cases h : S x <;> simp only [swap_α, swap_β, h, ite_true, ite_false]
    exacts [(hne x).symm, hne x]
  · obtain ⟨k1, k2, k3, k4⟩ := hne4 x
    change _ ≠ π ((Z.swap S hα hβ).α (Z.τ x)) ∧ _ ≠ π ((Z.swap S hα hβ).β (Z.τ x)) ∧
      _ ≠ π ((Z.swap S hα hβ).α (Z.τ x)) ∧ _ ≠ π ((Z.swap S hα hβ).β (Z.τ x))
    simp only [swap_α, swap_β]
    by_cases h : S x <;> by_cases h' : S (Z.τ x) <;> simp only [h, h', ite_true, ite_false]
    exacts [⟨k4, k3, k2, k1⟩, ⟨k3, k4, k1, k2⟩, ⟨k2, k1, k4, k3⟩, ⟨k1, k2, k3, k4⟩]

end Straight
