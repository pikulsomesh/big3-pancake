import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! A cubic graph with a rotation at each vertex, given by its darts, and a cycle in it that turns
left and right in turn. This is the setting of the zigzag proof (`Zigzag`), without the group. The
vertices ("hexagons") are the orbits of `τ`, and `α` reverses a dart. -/

set_option linter.unusedSectionVars false

namespace HexMap

universe u

/-- `D` is the set of darts of the cycle that have the face of the cycle on one fixed side, and `π`
says how they follow each other. -/
structure Zig (G : Type u) where
  α : G → G
  τ : G → G
  aa : ∀ g, α (α g) = g
  ttt : ∀ g, τ (τ (τ g)) = g
  a1 : ∀ g, α g ≠ g
  t1 : ∀ g, τ g ≠ g
  univ : ∀ {A : Set G}, A.Nonempty → (∀ g ∈ A, α g ∈ A) → (∀ g ∈ A, τ g ∈ A) → ∀ g, g ∈ A
  trans : ∀ g y, ∃ f : Equiv.Perm G, ((∀ h, f (α h) = α (f h)) ∧ ∀ h, f (τ h) = τ (f h)) ∧
    (f g = y ∨ f (α g) = y)
  f1 : ∀ g, τ (α g) ≠ g
  f2 : ∀ g, τ (α (τ (α g))) ≠ g
  D : Finset G
  π : G → G
  base : G
  base_mem : base ∈ D
  Da : ∀ {d}, d ∈ D → α d ∈ D
  Dp : ∀ {d}, d ∈ D → π d ∈ D
  Dpa : ∀ {d}, d ∈ D → α (τ (α d)) = τ (α (π d))
  conn : ∀ {A : Set G}, base ∈ A → (∀ d ∈ D, d ∈ A → α d ∈ A) →
    (∀ d ∈ D, d ∈ A ↔ π d ∈ A) → ∀ d ∈ D, d ∈ A
  disj1 : ∀ {d e}, d ∈ D → e ∈ D → d ≠ τ (α e)
  disj2 : ∀ {d e}, d ∈ D → e ∈ D → d ≠ τ (α (τ (α e)))
  site : ∀ {d}, d ∈ D → ¬ ∃ e ∈ D, α (τ (τ d)) = e ∨ α (τ (τ d)) = τ (α e) ∨
    α (τ (τ d)) = τ (α (τ (α e)))

variable {G : Type u}

namespace Zig
variable (H : Zig G)

/-- The next dart of the face. -/
def φ (g : G) : G := H.τ (H.α g)
/-- The dart before in the face. -/
def ψ (g : G) : G := H.α (H.τ (H.τ g))

lemma φψ (g : G) : H.φ (H.ψ g) = g := by rw [φ, ψ, H.aa, H.ttt]
lemma ψφ (g : G) : H.ψ (H.φ g) = g := by rw [φ, ψ, H.ttt, H.aa]
lemma aat (g : G) : H.τ (H.α g) = H.φ g := rfl
lemma φa (g : G) : H.φ (H.α g) = H.τ g := by rw [φ, H.aa]
lemma a_inj {g h : G} (e : H.α g = H.α h) : g = h := by rw [← H.aa g, e, H.aa]
lemma t_inj {g h : G} (e : H.τ g = H.τ h) : g = h := by rw [← H.ttt g, e, H.ttt]
lemma φ_inj {g h : G} (e : H.φ g = H.φ h) : g = h := by rw [← H.ψφ g, e, H.ψφ]

lemma gt_ne (g : G) : H.τ g ≠ g ∧ H.τ (H.τ g) ≠ g :=
  ⟨H.t1 g, fun h => H.t1 g (by nth_rw 1 [← h]; exact H.ttt g)⟩

/-- The two maps as permutations. -/
def αe : Equiv.Perm G := ⟨H.α, H.α, H.aa, H.aa⟩
def τe : Equiv.Perm G := ⟨H.τ, fun g => H.τ (H.τ g), H.ttt, H.ttt⟩
def φe : Equiv.Perm G := ⟨H.φ, H.ψ, H.ψφ, H.φψ⟩

/-- The darts at the vertices of the cycle. -/
def C : Set G := {g | ∃ d ∈ H.D, g = d ∨ g = H.φ d ∨ g = H.φ (H.φ d)}

lemma D_mem_C {d : G} (hd : d ∈ H.D) : d ∈ H.C := ⟨d, hd, Or.inl rfl⟩

lemma φp {d : G} (hd : d ∈ H.D) : H.α (H.φ d) = H.φ (H.π d) := H.Dpa hd

lemma Dx_a {d : G} (hd : d ∈ H.D) : ∃ d' ∈ H.D, H.α (H.φ d) = H.φ d' := ⟨_, H.Dp hd, H.φp hd⟩

lemma tφ {d : G} (hd : d ∈ H.D) : H.τ (H.φ (H.π d)) = H.φ (H.φ d) := by
  rw [← H.φp hd]; rfl

lemma pp {d : G} (hd : d ∈ H.D) : H.π (H.π d) = d := by
  have h := H.φp (H.Dp hd)
  rw [← H.φp hd, H.aa] at h
  exact (H.φ_inj h).symm

lemma C_t {g : G} (hg : g ∈ H.C) : H.τ g ∈ H.C := by
  obtain ⟨d, hd, rfl | rfl | rfl⟩ := hg
  · exact ⟨H.α g, H.Da hd, Or.inr (Or.inl (H.φa g).symm)⟩
  · refine ⟨H.π d, H.Dp hd, Or.inr (Or.inr ?_)⟩
    rw [← H.tφ (H.Dp hd), H.pp hd]
  · refine ⟨H.α (H.π d), H.Da (H.Dp hd), Or.inl ?_⟩
    rw [← H.tφ hd, φ, H.ttt]

lemma C_t_iff {g : G} : H.τ g ∈ H.C ↔ g ∈ H.C :=
  ⟨fun h => by have := H.C_t (H.C_t h); rwa [H.ttt] at this, H.C_t⟩

lemma ψ_notMem {d : G} (hd : d ∈ H.D) : H.ψ d ∉ H.C := H.site hd

lemma disj3 {d e : G} (hd : d ∈ H.D) (he : e ∈ H.D) : H.φ d ≠ H.φ (H.φ e) := fun h =>
  H.disj1 hd he (H.φ_inj h)

/-- The edges that lead from the rest of the graph to the cycle. -/
lemma site_iff {g : G} (hg : g ∉ H.C) : H.α g ∈ H.C ↔ ∃ d ∈ H.D, g = H.ψ d := by
  constructor
  · rintro ⟨d, hd, h | h | h⟩
    · exact absurd (by rw [← H.aa g, h]; exact H.D_mem_C (H.Da hd)) hg
    · exact absurd (by
        rw [← H.aa g, h, H.φp hd]; exact ⟨_, H.Dp hd, Or.inr (Or.inl rfl)⟩) hg
    · refine ⟨H.α (H.π d), H.Da (H.Dp hd), ?_⟩
      rw [← H.aa g, h, ← H.tφ hd]; rfl
  · rintro ⟨d, hd, rfl⟩
    rw [ψ, H.aa]
    exact H.C_t (H.C_t (H.D_mem_C hd))

lemma ncard_C [DecidableEq G] : H.C.ncard = 3 * H.D.card := by
  have h1 : H.C = ((H.D ∪ (H.D.image H.φ ∪ H.D.image fun g => H.φ (H.φ g)) : Finset G) : Set G) := by
    ext g
    simp only [C, Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨d, hd, rfl | rfl | rfl⟩
      exacts [Or.inl hd, Or.inr (Or.inl ⟨d, hd, rfl⟩), Or.inr (Or.inr ⟨d, hd, rfl⟩)]
    · rintro (hd | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
      exacts [⟨g, hd, Or.inl rfl⟩, ⟨d, hd, Or.inr (Or.inl rfl)⟩, ⟨d, hd, Or.inr (Or.inr rfl)⟩]
  rw [h1, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ fun _ _ => H.φ_inj,
    Finset.card_image_of_injective _ fun _ _ h => H.φ_inj (H.φ_inj h)]
  · ring
  · rw [Finset.disjoint_left]
    intro g h2 h3
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨e, he, h⟩ := Finset.mem_image.1 h3
    exact H.disj3 hd he h.symm
  · rw [Finset.disjoint_left]
    intro g h2 h3
    rcases Finset.mem_union.1 h3 with h3 | h3
    · obtain ⟨e, he, h⟩ := Finset.mem_image.1 h3
      exact H.disj1 h2 he h.symm
    · obtain ⟨e, he, h⟩ := Finset.mem_image.1 h3
      exact H.disj2 h2 he h.symm

end Zig

variable [DecidableEq G]

/-- A fixed-point-free involution forces even size. -/
lemma even_of_invol {α : Type*} [DecidableEq α] (A : Finset α) (σ : α → α)
    (h1 : ∀ g ∈ A, σ g ∈ A) (h2 : ∀ g ∈ A, σ (σ g) = g) (h3 : ∀ g ∈ A, σ g ≠ g) :
    2 ∣ A.card := by
  have h : ∑ _g ∈ A, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun g _ => σ g) (fun _ _ => by decide) (fun g hg _ => h3 g hg)
      (fun g hg => h1 g hg) (fun g hg => h2 g hg)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

/-- `A` is a union of vertices. -/
def TC (H : Zig G) (A : Finset G) : Prop := ∀ g ∈ A, H.τ g ∈ A

/-- The edges from `A` to `V \ A`. -/
def cut (H : Zig G) (V A : Finset G) : Finset G := A.filter (fun g => H.α g ∈ V ∧ H.α g ∉ A)

variable {H : Zig G}

lemma mem_cut {V A : Finset G} {g : G} : g ∈ cut H V A ↔ g ∈ A ∧ H.α g ∈ V ∧ H.α g ∉ A := by
  simp [cut]

lemma TC.inter {A B : Finset G} (h : TC H A) (h' : TC H B) : TC H (A ∩ B) := fun g hg => by
  rw [Finset.mem_inter] at hg ⊢; exact ⟨h g hg.1, h' g hg.2⟩

lemma TC.union {A B : Finset G} (h : TC H A) (h' : TC H B) : TC H (A ∪ B) := fun g hg => by
  rw [Finset.mem_union] at hg ⊢; exact hg.imp (h g) (h' g)

namespace Zig
variable (H)
include H

omit [DecidableEq G] in
lemma TC_iff {A : Finset G} (h : TC H A) {g : G} : H.τ g ∈ A ↔ g ∈ A :=
  ⟨fun hg => by have := h _ (h _ hg); rwa [H.ttt] at this, h g⟩

lemma TC.sdiff {A B : Finset G} (h : TC H A) (h' : TC H B) : TC H (A \ B) := fun g hg => by
  rw [Finset.mem_sdiff] at hg ⊢; exact ⟨h g hg.1, fun hh => hg.2 ((H.TC_iff h').1 hh)⟩

variable [Fintype G]

open Classical in
/-- The part of `G` off the cycle. -/
noncomputable def V (H : Zig G) : Finset G := Finset.univ.filter (fun g => g ∉ H.C)

omit [DecidableEq G] in
lemma mem_V {g : G} : g ∈ H.V ↔ g ∉ H.C := by simp [V]

omit [DecidableEq G] in
lemma TC_V : TC H H.V := fun g hg => by
  rw [H.mem_V] at hg ⊢; rwa [H.C_t_iff]

end Zig
end HexMap
