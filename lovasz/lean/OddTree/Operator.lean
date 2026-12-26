import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OddTree
open SimpleGraph Finset
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V]

lemma add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

/-- The operator `1 + A(G)` over GF(2). -/
noncomputable def L (G : SimpleGraph V) (f : V → ZMod 2) (u : V) : ZMod 2 :=
  f u + ∑ v, if G.Adj u v then f v else 0

/-- What adding or deleting the edge `xy` changes in `L`. -/
noncomputable def sw (x y : V) (f : V → ZMod 2) (u : V) : ZMod 2 :=
  (if u = x then f y else 0) + if u = y then f x else 0

def NS (G : SimpleGraph V) : Prop := ∀ f, (∀ u, L G f u = 0) → f = 0

lemma L_bot (f : V → ZMod 2) (u : V) : L (⊥ : SimpleGraph V) f u = f u := by simp [L]

lemma L_add (G : SimpleGraph V) (f g : V → ZMod 2) (u : V) : L G (f + g) u = L G f u + L G g u := by
  have : ∀ v, (if G.Adj u v then f v + g v else 0) =
      (if G.Adj u v then f v else 0) + if G.Adj u v then g v else 0 := by
    intro v; split_ifs <;> simp
  simp only [L, Pi.add_apply, this, sum_add_distrib]; ring

lemma L_smul (G : SimpleGraph V) (t : ZMod 2) (f : V → ZMod 2) (u : V) :
    L G (fun v => t * f v) u = t * L G f u := by
  have : ∀ v, (if G.Adj u v then t * f v else 0) = t * if G.Adj u v then f v else 0 := by
    intro v; split_ifs <;> simp
  simp only [L, this, ← mul_sum]; ring

lemma sum_sw (x y u : V) (hxy : x ≠ y) (f : V → ZMod 2) :
    (∑ v, if (edge x y).Adj u v then f v else 0) = sw x y f u := by
  have : ∀ v, (if (edge x y).Adj u v then f v else 0) =
      (if v = y then (if u = x then f v else 0) else 0) +
      if v = x then (if u = y then f v else 0) else 0 := by
    intro v
    simp only [edge_adj]
    by_cases h1 : v = y <;> by_cases h2 : v = x <;> by_cases h3 : u = x <;> by_cases h4 : u = y <;>
      simp_all
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sw]

lemma L_sup (G : SimpleGraph V) {x y : V} (hxy : x ≠ y) (h : ¬ G.Adj x y) (f : V → ZMod 2) (u : V) :
    L (G ⊔ edge x y) f u = L G f u + sw x y f u := by
  rw [← sum_sw x y u hxy, L, L, add_assoc, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun v _ => ?_
  have : ¬ (G.Adj u v ∧ (edge x y).Adj u v) := by
    rw [edge_adj]; rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    exacts [h a, h a.symm]
  rw [sup_adj]; by_cases h1 : G.Adj u v <;> by_cases h2 : (edge x y).Adj u v <;> simp_all

lemma del_sup (G : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    G.deleteEdges {s(x, y)} ⊔ edge x y = G := by
  ext u v
  simp only [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
    exacts [h1.1, h, h.symm]
  · intro h1
    by_cases h2 : u = x ∧ v = y ∨ u = y ∧ v = x
    exacts [Or.inr ⟨h2, h1.ne⟩, Or.inl ⟨h1, h2⟩]

lemma not_adj_del (G : SimpleGraph V) (x y : V) : ¬ (G.deleteEdges {s(x, y)}).Adj x y := by
  simp [deleteEdges_adj]

lemma L_del (G : SimpleGraph V) {x y : V} (h : G.Adj x y) (f : V → ZMod 2) (u : V) :
    L (G.deleteEdges {s(x, y)}) f u = L G f u + sw x y f u := by
  conv_rhs => rw [← del_sup G h, L_sup _ h.ne (not_adj_del G x y)]
  rw [add_assoc, add_self, add_zero]

/-- Symmetry of `1 + A(G)` on a set of vertices closed under adjacency. -/
lemma symm_on (G : SimpleGraph V) (B : V → Prop) (hB : ∀ u v, B u → G.Adj u v → B v)
    (f g : V → ZMod 2) : ∑ u with B u, (g u * L G f u + f u * L G g u) = 0 := by
  have key : ∀ f g : V → ZMod 2, ∑ u with B u, g u * (∑ v, if G.Adj u v then f v else 0) =
      ∑ u with B u, ∑ v with B v, if G.Adj u v then g u * f v else 0 := by
    intro f g
    refine sum_congr rfl fun u hu => ?_
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · simp [h, hB u v (mem_filter.1 hu).2 h]
    · simp [h]
  have e : ∀ u, g u * L G f u + f u * L G g u =
      g u * (∑ v, if G.Adj u v then f v else 0) + f u * (∑ v, if G.Adj u v then g v else 0) := by
    intro u; have := add_self (f u * g u); simp only [L]; linear_combination this
  simp only [e]
  rw [sum_add_distrib, key f g, key g f, sum_comm, ← sum_add_distrib]
  refine sum_eq_zero fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun v _ => ?_
  by_cases h : G.Adj u v
  · simp only [h, h.symm, ite_true, mul_comm (g v)]; exact add_self _
  · have h' : ¬ G.Adj v u := fun a => h a.symm
    simp [h, h']

/-- Two solutions on a component, apart from the equation at `p`. -/
lemma isotropic (G : SimpleGraph V) (p : V) (f g : V → ZMod 2)
    (hf : ∀ u, G.Reachable p u → u ≠ p → L G f u = 0)
    (hg : ∀ u, G.Reachable p u → u ≠ p → L G g u = 0) : g p * L G f p = f p * L G g p := by
  have h := symm_on G (G.Reachable p) (fun u v a b => a.trans b.reachable) f g
  rw [sum_eq_single p] at h
  · have := add_self (f p * L G g p); linear_combination h - this
  · intro u hu hp
    have := (mem_filter.1 hu).2
    rw [hf u this hp, hg u this hp]; ring
  · intro h; simp at h

lemma sum_symm (G : SimpleGraph V) (f g : V → ZMod 2) :
    ∑ u, g u * L G f u = ∑ u, f u * L G g u := by
  have h := symm_on G (fun _ => True) (fun _ _ _ _ => trivial) f g
  simp only [filter_true, sum_add_distrib] at h
  have := add_self (∑ u, f u * L G g u); linear_combination h - this

/-- Columns of the inverse. -/
lemma exists_col {G : SimpleGraph V} (h : NS G) (p : V) :
    ∃ x : V → ZMod 2, ∀ u, L G x u = if u = p then 1 else 0 := by
  let φ : (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun f u => L G f u
      map_add' := fun f g => funext fun u => L_add G f g u
      map_smul' := fun t f => funext fun u => L_smul G t f u }
  have hi : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun f hf => h f fun u => congrFun hf u
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hi) (fun u => if u = p then (1 : ZMod 2) else 0)
  exact ⟨x, fun u => congrFun hx u⟩

lemma col_symm {G : SimpleGraph V} {p q : V} {x y : V → ZMod 2}
    (hx : ∀ u, L G x u = if u = p then 1 else 0) (hy : ∀ u, L G y u = if u = q then 1 else 0) :
    x q = y p := by
  have h := sum_symm G x y
  simpa [hx, hy] using h.symm

/-- If toggling the edge `ab` destroys the inverse. -/
lemma bad_edge {G : SimpleGraph V} (hG : NS G) {a b : V} {x y f : V → ZMod 2}
    (hx : ∀ u, L G x u = if u = a then 1 else 0) (hy : ∀ u, L G y u = if u = b then 1 else 0)
    (hf : f ≠ 0) (h : ∀ u, L G f u + sw a b f u = 0) : 1 + x b = x a * y b := by
  have e : f = fun u => f b * x u + f a * y u := by
    have : f + ((fun u => f b * x u) + fun u => f a * y u) = 0 := by
      apply hG; intro u
      rw [L_add, L_add, L_smul, L_smul, hx, hy]
      have := h u; simp only [sw] at this
      split_ifs at this ⊢ <;> simpa using this
    funext u
    have h1 := congrFun this u
    simp only [Pi.add_apply, Pi.zero_apply] at h1
    have := add_self (f b * x u + f a * y u); linear_combination h1 - this
  have ha := congrFun e a
  have hb := congrFun e b
  have hs : x b = y a := col_symm hx hy
  have hn : ¬ (f a = 0 ∧ f b = 0) := by
    rintro ⟨h1, h2⟩; apply hf; rw [e, h1, h2]; funext u; simp
  rw [← hs] at ha
  generalize f a = s at *; generalize f b = t at *
  generalize x a = p at *; generalize x b = q at *; generalize y b = r at *
  clear e hs h hf hx hy
  revert s t p q r; decide

end OddTree
