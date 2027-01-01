import Straight.State
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.ReduceModChar

/-! Functions on the vertices with values in a field of characteristic two, and weights on the free
hexagons. The weight `(μ, l)` of a hexagon interpolates between its states: `(1, 0)` is `α`, `(0, 1)`
is `β` and `(1, 1)` keeps the diagonals. -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E : Type*} [Fintype E] [DecidableEq E] {Y : Sys E} {F : Type*} [Field F] [CharP F 2]

/-- `f` respects the links, the pairs of `b` off the free hexagons, and the weights `w` on the free
hexagons of `D`. On every free hexagon its sum is zero. -/
structure Sol (Y : Sys E) (w : E → F × F) (D : E → Prop) (f : E → F) : Prop where
  lk : ∀ x, f (Y.τ x) = f x
  out : ∀ x, ¬ Y.Fr x → f (Y.b x) = f x
  sum : ∀ x, Y.Fr x →
    f x + (f (Y.α x) + (f (Y.β x) + (f (Y.α (Y.β x)) + (f (Y.β (Y.α x)) + f (Y.b x))))) = 0
  eq : ∀ x, Y.Fr x → D x →
    (w x).1 * (f x + f (Y.α x)) = (w x).2 * (f (Y.b x) + f (Y.α (Y.β x)))

namespace Sol
variable {w : E → F × F} {D : E → Prop} {f g : E → F}

lemma zero : Y.Sol w D (0 : E → F) where
  lk _ := rfl
  out _ _ := rfl
  sum _ _ := by simp
  eq _ _ _ := by simp

lemma add (hf : Y.Sol w D f) (hg : Y.Sol w D g) : Y.Sol w D (f + g) where
  lk x := by simp only [Pi.add_apply, hf.lk, hg.lk]
  out x h := by simp only [Pi.add_apply, hf.out x h, hg.out x h]
  sum x h := by
    have h1 := hf.sum x h
    have h2 := hg.sum x h
    simp only [Pi.add_apply]; linear_combination h1 + h2
  eq x h h' := by
    have h1 := hf.eq x h h'
    have h2 := hg.eq x h h'
    simp only [Pi.add_apply]; linear_combination h1 + h2

lemma smul (k : F) (hf : Y.Sol w D f) : Y.Sol w D (k • f) where
  lk x := by simp only [Pi.smul_apply, hf.lk]
  out x h := by simp only [Pi.smul_apply, hf.out x h]
  sum x h := by
    have h1 := hf.sum x h
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination k * h1
  eq x h h' := by
    have h1 := hf.eq x h h'
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination k * h1

/-- Only the weights on the free hexagons of `D` matter. -/
lemma congr {w' : E → F × F} {D' : E → Prop} (hf : Y.Sol w D f)
    (h : ∀ x, Y.Fr x → D' x → D x ∧ w' x = w x) : Y.Sol w' D' f where
  lk := hf.lk
  out := hf.out
  sum := hf.sum
  eq x h1 h2 := by
    obtain ⟨h3, h4⟩ := h x h1 h2
    rw [h4]; exact hf.eq x h1 h3

end Sol

/-- The space of these functions. -/
def sol (Y : Sys E) (w : E → F × F) (D : E → Prop) : Submodule F (E → F) where
  carrier := {f | Y.Sol w D f}
  add_mem' hf hg := Sol.add hf hg
  zero_mem' := Sol.zero
  smul_mem' k _ hf := Sol.smul k hf

lemma mem_sol {w : E → F × F} {D : E → Prop} {f : E → F} : f ∈ Y.sol w D ↔ Y.Sol w D f := Iff.rfl

/-- The weight of a state. -/
def wt (F : Type*) [Field F] (i : Fin 3) : F × F := if i = 0 then (1, 0) else if i = 1 then (0, 1) else (1, 1)

lemma wt0 : wt F 0 = (1, 0) := rfl
lemma wt1 : wt F 1 = (0, 1) := rfl
lemma wt2 : wt F 2 = (1, 1) := rfl

lemma two_F : (2 : F) = 0 := CharTwo.two_eq_zero

lemma addF (z : F) : z + z = 0 := CharTwo.add_self_eq_zero z

/-- For the weights of a state these are the functions that are constant on links and pairs. -/
lemma sol_state {st : E → Fin 3} (hs : Y.Inv st) {f : E → F} :
    Y.Sol (fun x => wt F (st x)) (fun _ => True) f ↔
      (∀ x, f (Y.τ x) = f x) ∧ ∀ x, f (Y.pair st x) = f x := by
  have h2 := two_F (F := F)
  constructor
  · intro hf
    refine ⟨hf.lk, fun x => ?_⟩
    by_cases hx : Y.Fr x
    · have h1 := hf.eq x hx trivial
      rcases fin3 (st x) with h0 | h0 | h0
      · rw [pair_zero hx h0]
        simp only [h0, wt0, one_mul, zero_mul] at h1
        linear_combination h1 - f x * h2
      · rw [pair_one hx h0]
        have h3 := hf.eq _ (Y.Frα _ hx) trivial
        rw [(hs _ hx).1, Y.αα _ hx, bα hx] at h3
        have h4 := hf.eq _ (Y.Frβ _ (Y.Frα _ hx)) trivial
        have e : Y.α (Y.β (Y.β (Y.α x))) = x := by rw [Y.ββ _ (Y.Frα _ hx), Y.αα _ hx]
        rw [(hs _ (Y.Frα _ hx)).2, (hs _ hx).1, bβα hx, e] at h4
        simp only [h0, wt1, one_mul, zero_mul] at h4
        linear_combination -h4 - f x * h2
      · rw [pair_two h0]
        have h3 := hf.sum x hx
        have h4 := hf.eq _ (Y.Frβ _ (Y.Frα _ hx)) trivial
        have e : Y.α (Y.β (Y.β (Y.α x))) = x := by rw [Y.ββ _ (Y.Frα _ hx), Y.αα _ hx]
        rw [(hs _ (Y.Frα _ hx)).2, (hs _ hx).1, bβα hx, e, αβα hx] at h4
        simp only [h0, wt2, one_mul] at h1 h4
        grind
    · have := hf.out x hx
      rwa [pair_out hx]
  · rintro ⟨h1, h3⟩
    have six : ∀ x, Y.Fr x → (st x = 0 ∧ f (Y.α x) = f x ∧ f (Y.α (Y.β x)) = f (Y.β x) ∧
        f (Y.β (Y.α x)) = f (Y.b x)) ∨ (st x = 1 ∧ f (Y.β x) = f x ∧ f (Y.β (Y.α x)) = f (Y.α x) ∧
        f (Y.α (Y.β x)) = f (Y.b x)) ∨ (st x = 2 ∧ f (Y.b x) = f x ∧ f (Y.α (Y.β x)) = f (Y.α x) ∧
        f (Y.β (Y.α x)) = f (Y.β x)) := by
      intro x hx
      have hα := Y.Frα _ hx
      have hβ := Y.Frβ _ hx
      have p0 := h3 x
      have p1 := h3 (Y.α x)
      have p2 := h3 (Y.β x)
      have p3 := h3 (Y.b x)
      have s1 := (hs _ hx).1
      have s2 := (hs _ hx).2
      have s3 := hs.b hx
      rcases fin3 (st x) with h0 | h0 | h0
      · left
        rw [pair_zero hx h0] at p0
        rw [pair_zero hβ (s2.trans h0)] at p2
        rw [pair_zero (Frb hx) (s3.trans h0), αb hx] at p3
        exact ⟨h0, p0, p2, p3⟩
      · right; left
        rw [pair_one hx h0] at p0
        rw [pair_one hα (s1.trans h0)] at p1
        rw [pair_one (Frb hx) (s3.trans h0), βb hx] at p3
        exact ⟨h0, p0, p1, p3⟩
      · right; right
        rw [pair_two h0] at p0
        rw [pair_two (s1.trans h0), bα hx] at p1
        rw [pair_two (s2.trans h0), bβ hx] at p2
        exact ⟨h0, p0, p1, p2⟩
    refine ⟨h1, fun x hx => ?_, fun x hx => ?_, fun x hx _ => ?_⟩
    · have := h3 x
      rwa [pair_out hx] at this
    · rcases six x hx with ⟨-, e1, e2, e3⟩ | ⟨-, e1, e2, e3⟩ | ⟨-, e1, e2, e3⟩ <;> rw [e1, e2, e3]
      · linear_combination (f x + f (Y.β x) + f (Y.b x)) * h2
      · linear_combination (f x + f (Y.α x) + f (Y.b x)) * h2
      · linear_combination (f x + f (Y.α x) + f (Y.β x)) * h2
    · rcases six x hx with ⟨h0, e1, e2, e3⟩ | ⟨h0, e1, e2, e3⟩ | ⟨h0, e1, e2, e3⟩ <;>
        simp only [h0, wt0, wt1, wt2, one_mul, zero_mul, e1, e2, e3]
      · linear_combination f x * h2
      · linear_combination -f (Y.b x) * h2

/-- The three relations on a free hexagon. -/
lemma Sol.three {w : E → F × F} {D : E → Prop} {f : E → F} (hf : Y.Sol w D f) {x : E} {p : F × F}
    (hx : Y.Fr x) (hw : ∀ y ∈ Y.hex x, D y ∧ w y = p) :
    p.1 * (f x + f (Y.α x)) = p.2 * (f (Y.b x) + f (Y.α (Y.β x))) ∧
      p.1 * (f (Y.β (Y.α x)) + f (Y.b x)) = p.2 * (f (Y.β x) + f x) ∧
      p.1 * (f (Y.α (Y.β x)) + f (Y.β x)) = p.2 * (f (Y.α x) + f (Y.β (Y.α x))) := by
  have hα := Y.Frα _ hx
  have hβ := Y.Frβ _ hx
  have hβα := Y.Frβ _ hα
  have hαβ := Y.Frα _ hβ
  have m1 := hw x (Y.self_mem x)
  have m2 := hw (Y.β (Y.α x)) (by rw [mem_hex]; simp)
  have m3 := hw (Y.α (Y.β x)) (by rw [mem_hex]; simp)
  have h1 := hf.eq x hx m1.1
  have h3 := hf.eq _ hβα m2.1
  have h4 := hf.eq _ hαβ m3.1
  have e : Y.α (Y.β (Y.β (Y.α x))) = x := by rw [Y.ββ _ hα, Y.αα _ hx]
  have e' : Y.α (Y.β (Y.α (Y.β x))) = Y.β (Y.α x) := by rw [βαβ hx, αb hx]
  rw [m1.2] at h1
  rw [m2.2, bβα hx, e, αβα hx] at h3
  rw [m3.2, bαβ hx, e', Y.αα _ hβ] at h4
  exact ⟨h1, h3, h4⟩

/-- The pairing of two functions with the same weight on a hexagon is zero. -/
lemma isot {m l : F} (h : m ≠ 0 ∨ l ≠ 0) {f0 f1 f2 f3 f4 f5 g0 g1 g2 g3 g4 g5 : F}
    (e1 : m * (f0 + f1) = l * (f3 + f4)) (e2 : m * (f2 + f3) = l * (f5 + f0))
    (e3 : m * (f4 + f5) = l * (f1 + f2)) (e4 : f0 + f1 + f2 + f3 + f4 + f5 = 0)
    (d1 : m * (g0 + g1) = l * (g3 + g4)) (d2 : m * (g2 + g3) = l * (g5 + g0))
    (d3 : m * (g4 + g5) = l * (g1 + g2)) (d4 : g0 + g1 + g2 + g3 + g4 + g5 = 0) :
    f0 * g0 + f1 * g1 + f2 * g2 + f3 * g3 + f4 * g4 + f5 * g5 = 0 := by
  have h2 := two_F (F := F)
  by_cases hm : m = 0
  · have hl : l ≠ 0 := h.resolve_left fun h => h hm
    have c : ∀ {u v : F}, 0 = l * (u + v) → u = v := fun {u v} h => by
      have := (mul_eq_zero.1 h.symm).resolve_left hl
      linear_combination this - v * h2
    rw [hm, zero_mul] at e1 e2 e3 d1 d2 d3
    rw [c e1, c e2, c e3, c d1, c d2, c d3]
    linear_combination (f4 * g4 + f0 * g0 + f2 * g2) * h2
  · obtain ⟨k, rfl⟩ : ∃ k, l = m * k := ⟨l / m, by field_simp⟩
    have c : ∀ {u v : F}, m * u = m * k * v → u = k * v := fun {u v} h => by
      rw [mul_assoc] at h; exact mul_left_cancel₀ hm h
    have a1 := c e1
    have a2 := c e2
    have a3 := c e3
    have b1 := c d1
    have b2 := c d2
    have b3 := c d3
    clear e1 e2 e3 d1 d2 d3 c h hm
    grind

/-- The involution without fixed points kills the sum of an invariant function. -/
lemma sum_inv {L : Finset E} {σ : E → E} (h1 : ∀ x ∈ L, σ x ∈ L) (h2 : ∀ x ∈ L, σ (σ x) = x)
    (h3 : ∀ x ∈ L, σ x ≠ x) {f : E → F} (hf : ∀ x ∈ L, f (σ x) = f x) : ∑ x ∈ L, f x = 0 :=
  sum_involution (fun x _ => σ x) (fun x hx => by rw [hf x hx, addF]) (fun x hx _ => h3 x hx) h1 h2

/-- Two functions with the same weights outside of one hexagon have pairing zero on this hexagon. -/
lemma pairing {w w' : E → F × F} {D D' : E → Prop} {f g : E → F} (hf : Y.Sol w D f) (hg : Y.Sol w' D' g)
    {t : E} (ht : Y.Fr t) (hw : ∀ x, Y.Fr x → x ∉ Y.hex t → (w x ≠ 0 ∧ D x ∧ D' x ∧ w' x = w x ∧
      ∀ y ∈ Y.hex x, w y = w x)) :
    f t * g t + (f (Y.α t) * g (Y.α t) + (f (Y.β t) * g (Y.β t) + (f (Y.α (Y.β t)) * g (Y.α (Y.β t)) +
      (f (Y.β (Y.α t)) * g (Y.β (Y.α t)) + f (Y.b t) * g (Y.b t))))) = 0 := by
  have h3 : ∑ x, f x * g x = 0 :=
    sum_inv (σ := Y.τ) (fun x _ => mem_univ _) (fun x _ => Y.ττ x) (fun x _ => Y.τ_ne x)
      fun x _ => by rw [hf.lk, hg.lk]
  have h4 : ∑ x ∈ univ.filter (fun x => ¬ Y.Fr x), f x * g x = 0 := by
    refine sum_inv (σ := Y.b) (fun x hx => ?_) (fun x _ => Y.bb x) (fun x _ => Y.b_ne x) fun x hx => ?_
    · exact mem_filter.2 ⟨mem_univ _, Y.not_Frb (mem_filter.1 hx).2⟩
    · rw [hf.out x (mem_filter.1 hx).2, hg.out x (mem_filter.1 hx).2]
  set L : Finset E := univ.filter fun x => Y.Fr x ∧ x ∉ Y.hex t with hL
  have mL : ∀ x, x ∈ L ↔ Y.Fr x ∧ x ∉ Y.hex t := fun x => by simp [hL]
  have cα : ∀ x ∈ L, Y.α x ∈ L := fun x hx => by
    obtain ⟨h1, h2⟩ := (mL x).1 hx
    exact (mL _).2 ⟨Y.Frα _ h1, fun h => h2 ((hex_α_iff ht h1).1 h)⟩
  have cβ : ∀ x ∈ L, Y.β x ∈ L := fun x hx => by
    obtain ⟨h1, h2⟩ := (mL x).1 hx
    exact (mL _).2 ⟨Y.Frβ _ h1, fun h => h2 ((hex_β_iff ht h1).1 h)⟩
  have h5 : ∑ x ∈ L, f x * g x = 0 := by
    let u : E → F := fun x => f x * g x
    have s1 : ∑ x ∈ L, u (Y.β (Y.α x)) = ∑ x ∈ L, u x :=
      sum_nbij' (fun x => Y.β (Y.α x)) (fun x => Y.α (Y.β x)) (fun x hx => cβ _ (cα _ hx))
        (fun x hx => cα _ (cβ _ hx)) (fun x hx => by
          have h1 := ((mL x).1 hx).1
          rw [Y.ββ _ (Y.Frα _ h1), Y.αα _ h1]) (fun x hx => by
          have h1 := ((mL x).1 hx).1
          rw [Y.αα _ (Y.Frβ _ h1), Y.ββ _ h1]) fun _ _ => rfl
    have s2 : ∑ x ∈ L, u (Y.α (Y.β x)) = ∑ x ∈ L, u x :=
      sum_nbij' (fun x => Y.α (Y.β x)) (fun x => Y.β (Y.α x)) (fun x hx => cα _ (cβ _ hx))
        (fun x hx => cβ _ (cα _ hx)) (fun x hx => by
          have h1 := ((mL x).1 hx).1
          rw [Y.αα _ (Y.Frβ _ h1), Y.ββ _ h1]) (fun x hx => by
          have h1 := ((mL x).1 hx).1
          rw [Y.ββ _ (Y.Frα _ h1), Y.αα _ h1]) fun _ _ => rfl
    have s3 : ∑ x ∈ L, (u x + u (Y.β (Y.α x)) + u (Y.α (Y.β x))) = 0 := by
      refine sum_inv (σ := Y.b) (fun x hx => ?_) (fun x _ => Y.bb x) (fun x _ => Y.b_ne x) fun x hx => ?_
      · rw [Y.b_eq _ ((mL x).1 hx).1]; exact cα _ (cβ _ (cα _ hx))
      · obtain ⟨h1, h2⟩ := (mL x).1 hx
        obtain ⟨n0, -, -, -, -⟩ := hw x h1 h2
        have hh : ∀ y ∈ Y.hex x, Y.Fr y ∧ y ∉ Y.hex t := fun y hy =>
          ⟨hex_Fr h1 hy, fun h => h2 (hex_sub ht h (hex_symm h1 hy))⟩
        obtain ⟨a1, a2, a3⟩ := hf.three h1 (p := w x) fun y hy =>
          ⟨(hw y (hh y hy).1 (hh y hy).2).2.1, (hw x h1 h2).2.2.2.2 y hy⟩
        obtain ⟨b1, b2, b3⟩ := hg.three h1 (p := w x) fun y hy => by
          obtain ⟨-, -, c1, c2, -⟩ := hw y (hh y hy).1 (hh y hy).2
          exact ⟨c1, c2.trans ((hw x h1 h2).2.2.2.2 y hy)⟩
        have a4 := hf.sum x h1
        have b4 := hg.sum x h1
        have n1 : (w x).1 ≠ 0 ∨ (w x).2 ≠ 0 := by
          by_contra h; rw [not_or, not_not, not_not] at h
          exact n0 (Prod.ext h.1 h.2)
        have key := isot (F := F) n1 a1 a2 a3 (by linear_combination a4) b1 b2 b3 (by linear_combination b4)
        change u (Y.b x) + u (Y.β (Y.α (Y.b x))) + u (Y.α (Y.β (Y.b x))) =
          u x + u (Y.β (Y.α x)) + u (Y.α (Y.β x))
        rw [αb h1, Y.ββ _ (Y.Frα _ h1), βb h1, Y.αα _ (Y.Frβ _ h1)]
        have h2 := two_F (F := F)
        simp only [u]
        linear_combination key - (f x * g x + f (Y.β (Y.α x)) * g (Y.β (Y.α x)) +
          f (Y.α (Y.β x)) * g (Y.α (Y.β x))) * h2
    rw [sum_add_distrib, sum_add_distrib, s1, s2] at s3
    have h2 := two_F (F := F)
    linear_combination s3 - (∑ x ∈ L, u x) * h2
  have h6 : ∑ x ∈ Y.hex t, f x * g x = 0 := by
    have e1 := sum_filter_add_sum_filter_not univ (fun x => Y.Fr x) fun x => f x * g x
    have e2 := sum_filter_add_sum_filter_not (univ.filter fun x => Y.Fr x) (fun x => x ∈ Y.hex t)
      fun x => f x * g x
    rw [filter_filter, filter_filter, ← hL, h5, add_zero] at e2
    have e3 : (univ.filter fun x => Y.Fr x ∧ x ∈ Y.hex t) = Y.hex t := by
      ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hex_Fr ht h, h⟩⟩
    rw [e3] at e2
    rw [h4, add_zero, h3] at e1
    rw [e2, e1]
  rwa [sum_hex ht] at h6

end Sys

end Straight
