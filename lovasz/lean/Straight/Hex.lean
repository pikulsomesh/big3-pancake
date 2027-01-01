import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Two pairings of a finite set and the circles they form, when one of them may be changed on
disjoint hexagons (`STRAIGHT.md`, section 2).

`τ` pairs the vertices by the links. `b` is a second pairing that joins opposite vertices on every
free hexagon. A state chooses for every free hexagon one of its two perfect matchings `α`, `β`, or
keeps the three diagonals. -/

open Finset

set_option linter.unusedSectionVars false

namespace Straight

/-- Links `τ`, a second pairing `b`, and the two matchings `α`, `β` of the free hexagons. -/
structure Sys (E : Type*) where
  τ : E → E
  α : E → E
  β : E → E
  b : E → E
  Fr : E → Prop
  ττ : ∀ x, τ (τ x) = x
  τ_ne : ∀ x, τ x ≠ x
  bb : ∀ x, b (b x) = x
  b_ne : ∀ x, b x ≠ x
  αα : ∀ x, Fr x → α (α x) = x
  ββ : ∀ x, Fr x → β (β x) = x
  Frα : ∀ x, Fr x → Fr (α x)
  Frβ : ∀ x, Fr x → Fr (β x)
  braid : ∀ x, Fr x → α (β (α x)) = β (α (β x))
  α_ne : ∀ x, Fr x → α x ≠ x
  β_ne : ∀ x, Fr x → β x ≠ x
  αβ_ne : ∀ x, Fr x → α x ≠ β x
  b_eq : ∀ x, Fr x → b x = α (β (α x))

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- In characteristic two, a function that changes by `c` under a pairing of `L` has a sum that
depends on `c` and the size of `L` only. -/
lemma half {L : Finset E} {σ : E → E} (h1 : ∀ x ∈ L, σ x ∈ L) (h2 : ∀ x ∈ L, σ (σ x) = x)
    (h3 : ∀ x ∈ L, σ x ≠ x) {c : ZMod 2} {g : E → ZMod 2} (hg : ∀ x ∈ L, g (σ x) = g x + c) :
    ∑ x ∈ L, g x = c * ((L.card / 2 : ℕ) : ZMod 2) := by
  have hc : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hc c with rfl | rfl
  · rw [zero_mul]
    refine sum_involution (fun x _ => σ x) (fun x hx => ?_) (fun x hx _ => h3 x hx) h1 h2
    rw [hg x hx, add_zero, CharTwo.add_self_eq_zero]
  · have h01 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
    have e1 : (L.filter fun x => g x = 1).card = (L.filter fun x => ¬ g x = 1).card := by
      refine card_nbij' σ σ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, h⟩ := mem_filter.1 (mem_coe.1 hx)
        refine mem_coe.2 (mem_filter.2 ⟨h1 x hx, ?_⟩)
        rw [hg x hx, h]; decide
      · intro x hx
        obtain ⟨hx, h⟩ := mem_filter.1 (mem_coe.1 hx)
        refine mem_coe.2 (mem_filter.2 ⟨h1 x hx, ?_⟩)
        rw [hg x hx, h01 _ h, zero_add]
      · exact fun x hx => h2 x (mem_filter.1 (mem_coe.1 hx)).1
      · exact fun x hx => h2 x (mem_filter.1 (mem_coe.1 hx)).1
    have e2 := card_filter_add_card_filter_not (s := L) (fun x => g x = 1)
    have e3 : ∑ x ∈ L, g x = ((L.filter fun x => g x = 1).card : ZMod 2) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : g x = 1
      · simp [h]
      · simp [h01 _ h]
    rw [e3, one_mul, show L.card / 2 = (L.filter fun x => g x = 1).card by omega]

/-- Two pairings give the same sum against a function that is constant on both. -/
lemma sum_eq {σ σ' : E → E} (h1 : ∀ x, σ (σ x) = x) (h2 : ∀ x, σ x ≠ x)
    (h1' : ∀ x, σ' (σ' x) = x) (h2' : ∀ x, σ' x ≠ x) {f g g' : E → ZMod 2} {c : ZMod 2}
    (hf : ∀ x, f (σ x) = f x) (hf' : ∀ x, f (σ' x) = f x) (hg : ∀ x, g (σ x) = g x + c)
    (hg' : ∀ x, g' (σ' x) = g' x + c) : ∑ x, f x * g x = ∑ x, f x * g' x := by
  have h01 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  have key : ∀ g : E → ZMod 2, ∑ x, f x * g x = ∑ x ∈ univ.filter fun x => f x = 1, g x := by
    intro g
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = 1
    · simp [h]
    · simp [h01 _ h]
  rw [key, key, half (σ := σ) (c := c) _ (fun x _ => h1 x) (fun x _ => h2 x) fun x _ => hg x,
    half (σ := σ') (c := c) _ (fun x _ => h1' x) (fun x _ => h2' x) fun x _ => hg' x]
  · intro x hx; simpa [hf' x] using hx
  · intro x hx; simpa [hf x] using hx

namespace Sys
variable (Y : Sys E)

section Rules
variable {Y} {x : E} (h : Y.Fr x)
include h

lemma Frb : Y.Fr (Y.b x) := by
  rw [Y.b_eq x h]; exact Y.Frα _ (Y.Frβ _ (Y.Frα _ h))

lemma αb : Y.α (Y.b x) = Y.β (Y.α x) := by
  rw [Y.b_eq x h, Y.αα _ (Y.Frβ _ (Y.Frα _ h))]

lemma βb : Y.β (Y.b x) = Y.α (Y.β x) := by
  rw [Y.b_eq x h, Y.braid x h, Y.ββ _ (Y.Frα _ (Y.Frβ _ h))]

lemma bα : Y.b (Y.α x) = Y.α (Y.β x) := by
  rw [Y.b_eq _ (Y.Frα _ h), Y.αα _ h]

lemma bβ : Y.b (Y.β x) = Y.β (Y.α x) := by
  rw [Y.b_eq _ (Y.Frβ _ h), Y.braid _ (Y.Frβ _ h), Y.ββ _ h]

lemma bαβ : Y.b (Y.α (Y.β x)) = Y.α x := by rw [← bα h, Y.bb]

lemma bβα : Y.b (Y.β (Y.α x)) = Y.β x := by rw [← bβ h, Y.bb]

lemma αβα : Y.α (Y.β (Y.α x)) = Y.b x := (Y.b_eq x h).symm

lemma βαβ : Y.β (Y.α (Y.β x)) = Y.b x := by rw [← Y.braid x h, Y.b_eq x h]

end Rules

lemma not_Frb {x : E} (h : ¬ Y.Fr x) : ¬ Y.Fr (Y.b x) := fun h' => h (by
  have := Frb h'
  rwa [Y.bb] at this)

/-- The six vertices of the hexagon of `t`. -/
def hex (t : E) : Finset E := {t, Y.α t, Y.β t, Y.α (Y.β t), Y.β (Y.α t), Y.b t}

lemma mem_hex {t x : E} : x ∈ Y.hex t ↔ x = t ∨ x = Y.α t ∨ x = Y.β t ∨ x = Y.α (Y.β t) ∨
    x = Y.β (Y.α t) ∨ x = Y.b t := by
  simp [hex]

lemma self_mem (t : E) : t ∈ Y.hex t := Y.mem_hex.2 (Or.inl rfl)

variable {Y}

lemma hex_Fr {t x : E} (h : Y.Fr t) (hx : x ∈ Y.hex t) : Y.Fr x := by
  rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h, Y.Frα _ h, Y.Frβ _ h, Y.Frα _ (Y.Frβ _ h), Y.Frβ _ (Y.Frα _ h), Frb h]

lemma hex_α {t x : E} (h : Y.Fr t) (hx : x ∈ Y.hex t) : Y.α x ∈ Y.hex t := by
  rw [mem_hex]
  rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · rw [Y.αα _ h]; simp
  · simp
  · rw [Y.αα _ (Y.Frβ _ h)]; simp
  · rw [αβα h]; simp
  · rw [αb h]; simp

lemma hex_β {t x : E} (h : Y.Fr t) (hx : x ∈ Y.hex t) : Y.β x ∈ Y.hex t := by
  rw [mem_hex]
  rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · rw [Y.ββ _ h]; simp
  · rw [βαβ h]; simp
  · rw [Y.ββ _ (Y.Frα _ h)]; simp
  · rw [βb h]; simp

lemma hex_sub {t x : E} (h : Y.Fr t) (hx : x ∈ Y.hex t) : Y.hex x ⊆ Y.hex t := by
  intro y hy
  have hxF := hex_Fr h hx
  rcases Y.mem_hex.1 hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx
  · exact hex_α h hx
  · exact hex_β h hx
  · exact hex_α h (hex_β h hx)
  · exact hex_β h (hex_α h hx)
  · rw [Y.b_eq _ hxF]; exact hex_α h (hex_β h (hex_α h hx))

lemma hex_symm {t x : E} (h : Y.Fr t) (hx : x ∈ Y.hex t) : t ∈ Y.hex x := by
  rw [mem_hex]
  rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · right; left; exact (Y.αα _ h).symm
  · right; right; left; exact (Y.ββ _ h).symm
  · right; right; right; right; left; rw [Y.αα _ (Y.Frβ _ h), Y.ββ _ h]
  · right; right; right; left; rw [Y.ββ _ (Y.Frα _ h), Y.αα _ h]
  · right; right; right; right; right; exact (Y.bb _).symm

lemma hex_eq {t x : E} (h : Y.Fr t) (hx : x ∈ Y.hex t) : Y.hex x = Y.hex t :=
  Subset.antisymm (hex_sub h hx) (hex_sub (hex_Fr h hx) (hex_symm h hx))

lemma sum_hex {M : Type*} [AddCommMonoid M] {t : E} (h : Y.Fr t) (F : E → M) :
    ∑ x ∈ Y.hex t, F x =
      F t + (F (Y.α t) + (F (Y.β t) + (F (Y.α (Y.β t)) + (F (Y.β (Y.α t)) + F (Y.b t))))) := by
  have hα := Y.Frα _ h
  have hβ := Y.Frβ _ h
  have hα' : ∀ {u v}, Y.Fr u → Y.Fr v → Y.α u = Y.α v → u = v := fun hu hv e => by
    rw [← Y.αα _ hu, e, Y.αα _ hv]
  have hβ' : ∀ {u v}, Y.Fr u → Y.Fr v → Y.β u = Y.β v → u = v := fun hu hv e => by
    rw [← Y.ββ _ hu, e, Y.ββ _ hv]
  have n1 : t ≠ Y.α t := (Y.α_ne _ h).symm
  have n2 : t ≠ Y.β t := (Y.β_ne _ h).symm
  have n3 : t ≠ Y.α (Y.β t) := fun e => Y.αβ_ne _ h (by
    conv_lhs => rw [e]
    exact Y.αα _ hβ)
  have n4 : t ≠ Y.β (Y.α t) := fun e => Y.αβ_ne _ h (by
    conv_rhs => rw [e]
    exact (Y.ββ _ hα).symm)
  have n5 : t ≠ Y.b t := (Y.b_ne _).symm
  have n6 : Y.α t ≠ Y.β t := Y.αβ_ne _ h
  have n7 : Y.α t ≠ Y.α (Y.β t) := fun e => n2 (hα' h hβ e)
  have n8 : Y.α t ≠ Y.β (Y.α t) := (Y.β_ne _ hα).symm
  have n9 : Y.α t ≠ Y.b t := fun e => by
    rw [Y.b_eq _ h] at e; exact n4 (hα' h (Y.Frβ _ hα) e)
  have n10 : Y.β t ≠ Y.α (Y.β t) := (Y.α_ne _ hβ).symm
  have n11 : Y.β t ≠ Y.β (Y.α t) := fun e => n1 (hβ' h hα e)
  have n12 : Y.β t ≠ Y.b t := fun e => by
    rw [← βαβ h] at e; exact n3 (hβ' h (Y.Frα _ hβ) e)
  have n13 : Y.α (Y.β t) ≠ Y.β (Y.α t) := fun e => by
    have h1 := congrArg Y.α e
    rw [Y.αα _ hβ, αβα h] at h1; exact n12 h1
  have n14 : Y.α (Y.β t) ≠ Y.b t := fun e => by
    rw [← βαβ h] at e; exact Y.β_ne _ (Y.Frα _ hβ) e.symm
  have n15 : Y.β (Y.α t) ≠ Y.b t := fun e => by
    rw [← αβα h] at e; exact Y.α_ne _ (Y.Frβ _ hα) e.symm
  unfold hex
  rw [sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton]
  all_goals simp only [mem_insert, mem_singleton, not_or]
  exacts [n15, ⟨n13, n14⟩, ⟨n10, n11, n12⟩, ⟨n6, n7, n8, n9⟩, ⟨n1, n2, n3, n4, n5⟩]

end Sys

end Straight
