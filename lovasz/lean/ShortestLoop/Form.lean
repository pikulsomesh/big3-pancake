import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! A quadratic form on the cycle space of a cubic bipartite graph whose edges have three colours.

Put all pairs (vertex, colour) on a line, the three pairs of a vertex next to each other, and draw
every edge as a chord. The number of crossings of a set of chords is a quadratic function of the
set (`QF`). Its polar form is the intersection number (`QF_add`). For a closed cycle the value is
given by the length and the turns of the cycle; that is proved in `Cycle.lean`. -/

open Finset

namespace ShortestLoop

/-- Three involutions `r 0`, `r 1`, `r 2` that exchange the two classes of `χ`. -/
structure Col3 {V : Type*} (r : Fin 3 → V → V) (χ : V → Bool) : Prop where
  inv : ∀ x v, r x (r x v) = v
  flip : ∀ x v, χ (r x v) = !χ v

/-- Sets of edges, as functions on (vertex, colour), with an even number of edges at each vertex. -/
structure IsZ {V : Type*} (r : Fin 3 → V → V) (z : V → Fin 3 → ZMod 2) : Prop where
  sym : ∀ x v, z (r x v) x = z v x
  even : ∀ v, z v 0 + z v 1 + z v 2 = 0

lemma two (t : ZMod 2) : t + t = 0 := by revert t; decide

lemma eq_of_add {s t : ZMod 2} (h : s + t = 0) : s = t := by revert s t; decide

lemma sq (t : ZMod 2) : t * t = t := by revert t; decide

lemma IsZ.add {V : Type*} {r : Fin 3 → V → V} {z z' : V → Fin 3 → ZMod 2} (h : IsZ r z)
    (h' : IsZ r z') : IsZ r (z + z') :=
  ⟨fun x v => by simp only [Pi.add_apply, h.sym, h'.sym], fun v => by
    simp only [Pi.add_apply]; linear_combination h.even v + h'.even v⟩

lemma IsZ.zero {V : Type*} {r : Fin 3 → V → V} : IsZ r (0 : V → Fin 3 → ZMod 2) :=
  ⟨fun _ _ => rfl, fun _ => by simp⟩

/-! ### Sums over pairs -/

section Pairs
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Sum over all pairs with the first index lower than the second. -/
def sumlt (p : ι → ℕ) (F : ι → ι → ZMod 2) : ZMod 2 :=
  ∑ e, ∑ e', if p e' < p e then F e' e else 0

lemma sumlt_add (p : ι → ℕ) (F F' : ι → ι → ZMod 2) :
    sumlt p (fun e' e => F e' e + F' e' e) = sumlt p F + sumlt p F' := by
  unfold sumlt
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
  split_ifs <;> simp

lemma sumlt_swap {p : ι → ℕ} (hp : Function.Injective p) (F : ι → ι → ZMod 2) :
    sumlt p (fun e' e => F e' e + F e e') = ∑ e, ∑ e', F e' e + ∑ e, F e e := by
  classical
  rw [sumlt_add]
  have h2 : sumlt p (fun e' e => F e e') = ∑ e, ∑ e', if p e < p e' then F e' e else 0 := by
    unfold sumlt; rw [sum_comm]
  rw [h2]
  unfold sumlt
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have h3 : F e e = ∑ e', if e' = e then F e' e else 0 := by simp
  rw [h3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e' _ => ?_
  by_cases h : e' = e
  · subst h; simp [two]
  · have := hp.ne h
    rcases lt_or_gt_of_ne this with h' | h'
    · rw [if_pos h', if_neg (by omega), if_neg h]
    · rw [if_neg (by omega), if_pos h', if_neg h]; simp

lemma sumlt_order {p q : ι → ℕ} (hp : Function.Injective p) (hq : Function.Injective q)
    {F : ι → ι → ZMod 2} (hF : ∀ e e', F e e' = F e' e) : sumlt p F = sumlt q F := by
  classical
  let U : ι → ι → ZMod 2 := fun e' e => if q e' < q e then F e' e else 0
  have h1 : sumlt p F = sumlt p (fun e' e => U e' e + U e e') := by
    unfold sumlt
    refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
    split_ifs with h
    · have h' : q e' ≠ q e := fun h' => by rw [hq h'] at h; exact lt_irrefl _ h
      simp only [U]
      rcases lt_or_gt_of_ne h' with h' | h'
      · rw [if_pos h', if_neg (by omega), add_zero]
      · rw [if_neg (by omega), if_pos h', zero_add, hF]
    · rfl
  rw [h1, sumlt_swap hp]
  simp only [U, lt_irrefl, if_false, sum_const_zero, add_zero]
  rfl

lemma sumlt_equiv (σ : ι ≃ κ) (p : κ → ℕ) (F : κ → κ → ZMod 2) :
    sumlt p F = sumlt (p ∘ σ) (fun e' e => F (σ e') (σ e)) := by
  unfold sumlt
  rw [← σ.sum_comp]
  refine sum_congr rfl fun e _ => ?_
  rw [← σ.sum_comp]
  rfl

end Pairs

/-! ### Crossings -/

variable {V : Type*}

/-- `c p q = 1` if `p` is to the right of `q`, for an order of the pairs in which the three pairs of
a vertex are next to each other, in the order of the colours. -/
structure Ord (c : V × Fin 3 → V × Fin 3 → ZMod 2) : Prop where
  add : ∀ p q, p ≠ q → c p q + c q p = 1
  ne : ∀ v w, v ≠ w → ∀ x y x' y', c (v, x) (w, y) = c (v, x') (w, y')
  same : ∀ v x y, c (v, x) (v, y) = if y < x then 1 else 0

/-- Crossing of the chords `pp'` and `qq'`. -/
def cr (c : V × Fin 3 → V × Fin 3 → ZMod 2) (p p' q q' : V × Fin 3) : ZMod 2 :=
  c p q + c p q' + c p' q + c p' q'

/-- An order of the kind above. -/
noncomputable def ord [Fintype V] (p q : V × Fin 3) : ZMod 2 :=
  if 3 * (Fintype.equivFin V q.1).val + q.2.val < 3 * (Fintype.equivFin V p.1).val + p.2.val
  then 1 else 0

lemma pos_inj [Fintype V] : Function.Injective
    (fun p : V × Fin 3 => 3 * (Fintype.equivFin V p.1).val + p.2.val) := by
  rintro ⟨v, x⟩ ⟨w, y⟩ h
  simp only at h
  have h1 := x.2; have h2 := y.2
  have h3 : (Fintype.equivFin V v).val = (Fintype.equivFin V w).val := by omega
  have h4 : x = y := Fin.ext (by omega)
  rw [h4, (Fintype.equivFin V).injective (Fin.ext h3)]

lemma ord_ord [Fintype V] : Ord (ord (V := V)) where
  add p q h := by
    have := pos_inj.ne h
    unfold ord
    rcases lt_or_gt_of_ne this with h | h
    · rw [if_neg (by omega), if_pos h, zero_add]
    · rw [if_pos h, if_neg (by omega), add_zero]
  ne v w h x y x' y' := by
    have h1 : (Fintype.equivFin V v).val ≠ (Fintype.equivFin V w).val :=
      fun h' => h ((Fintype.equivFin V).injective (Fin.ext h'))
    have := x.2; have := y.2; have := x'.2; have := y'.2
    unfold ord
    congr 1
    simp only [eq_iff_iff]
    omega
  same v x y := by
    unfold ord
    congr 1
    simp only [eq_iff_iff, Fin.lt_def]
    omega

/-! ### The quadratic form -/

/-- Edges, named by their end in the class `χ = true` and their colour. -/
abbrev Ed (χ : V → Bool) := {v : V // χ v = true} × Fin 3

section Form
variable [Fintype V] (c : V × Fin 3 → V × Fin 3 → ZMod 2) (r : Fin 3 → V → V) (χ : V → Bool)

/-- Numbers for the edges. -/
noncomputable def epos (e : Ed χ) : ℕ :=
  3 * (Fintype.equivFin V e.1.1).val + e.2.val

lemma epos_inj : Function.Injective (epos χ) := by
  rintro ⟨⟨v, h⟩, x⟩ ⟨⟨w, h'⟩, y⟩ he
  have := @pos_inj V _ (v, x) (w, y) he
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  rfl

/-- The first and the second end of an edge. -/
def e1 (e : Ed χ) : V × Fin 3 := (e.1.1, e.2)
/-- The first and the second end of an edge. -/
def e2 (e : Ed χ) : V × Fin 3 := (r e.2 e.1.1, e.2)

/-- Crossing of two edges. -/
def X (e e' : Ed χ) : ZMod 2 := cr c (e1 χ e) (e2 r χ e) (e1 χ e') (e2 r χ e')

/-- The quadratic form. -/
noncomputable def QF (z : V → Fin 3 → ZMod 2) : ZMod 2 :=
  sumlt (epos χ) (fun e' e => X c r χ e' e * (z e'.1.1 e'.2 * z e.1.1 e.2))
    + ∑ e : Ed χ, c (e1 χ e) (e2 r χ e) * z e.1.1 e.2
    + ∑ g : {v : V // χ v = true}, (z g.1 0 + z g.1 1 * z g.1 2)

/-- The intersection number of two cycles. Near an edge of colour 2 (or 1) shared by the two
cycles the second can be pushed off the first; what remains is this count of vertices. -/
def I (z z' : V → Fin 3 → ZMod 2) : ZMod 2 := ∑ v, z v 2 * z' v 1

variable {c r χ}

lemma sum_class (f : V → ZMod 2) (x : Fin 3) (h : Col3 r χ) :
    ∑ v, f v = ∑ g : {v : V // χ v = true}, (f g.1 + f (r x g.1)) := by
  classical
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun v => χ v = true) f]
  congr 1
  · rw [← sum_subtype_eq_sum_filter]; simp
  · symm
    refine sum_bij (fun g _ => r x g.1) (fun g _ => by simp [h.flip, g.2])
      (fun g _ g' _ hg => Subtype.ext (by rw [← h.inv x g.1, hg, h.inv]))
      (fun v hv => ⟨⟨r x v, by simpa [h.flip] using hv⟩, mem_univ _, h.inv x v⟩) (fun _ _ => rfl)

lemma sum_darts (h : Col3 r χ) (f : V × Fin 3 → ZMod 2) :
    ∑ e : Ed χ, (f (e1 χ e) + f (e2 r χ e)) = ∑ v, ∑ x, f (v, x) := by
  rw [Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun x _ => (sum_class (fun v => f (v, x)) x h).symm

lemma e_ne (h : Col3 r χ) (e e' : Ed χ) : e1 χ e ≠ e2 r χ e' := fun h' => by
  have := congrArg (fun p => χ p.1) h'
  simp [e1, e2, h.flip, e.1.2, e'.1.2] at this

lemma X_symm (hc : Ord c) (h : Col3 r χ) (e e' : Ed χ) : X c r χ e e' = X c r χ e' e := by
  by_cases he : e = e'
  · rw [he]
  have h1 : e1 χ e ≠ e1 χ e' := fun h' => he <| by
    obtain ⟨⟨v, hv⟩, x⟩ := e; obtain ⟨⟨w, hw⟩, y⟩ := e'
    simp only [e1, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'; rfl
  have h2 : e2 r χ e ≠ e2 r χ e' := fun h' => he <| by
    obtain ⟨⟨v, hv⟩, x⟩ := e; obtain ⟨⟨w, hw⟩, y⟩ := e'
    simp only [e2, Prod.mk.injEq] at h'
    obtain ⟨h', rfl⟩ := h'
    have : v = w := by rw [← h.inv x v, h', h.inv]
    subst this; rfl
  apply eq_of_add
  unfold X cr
  have t : (1 : ZMod 2) + 1 = 0 := by decide
  linear_combination hc.add _ _ h1 + hc.add _ _ h2 + hc.add _ _ (e_ne h e e')
    + hc.add _ _ (e_ne h e' e).symm + 2 * t

lemma X_self (hc : Ord c) (h : Col3 r χ) (e : Ed χ) : X c r χ e e = 1 := by
  have h1 : c (e1 χ e) (e1 χ e) = 0 := by
    rw [show e1 χ e = (e.1.1, e.2) from rfl, hc.same]; simp
  have h2 : c (e2 r χ e) (e2 r χ e) = 0 := by
    rw [show e2 r χ e = (r e.2 e.1.1, e.2) from rfl, hc.same]; simp
  unfold X cr
  rw [h1, h2]
  linear_combination hc.add _ _ (e_ne h e e)

/-- The sum of `c` over the pairs of ends of two sets of edges. -/
lemma sum_X (h : Col3 r χ) {z z' : V → Fin 3 → ZMod 2} (hz : IsZ r z) (hz' : IsZ r z')
    (c : V × Fin 3 → V × Fin 3 → ZMod 2) :
    ∑ e : Ed χ, ∑ e' : Ed χ, X c r χ e' e * (z e'.1.1 e'.2 * z' e.1.1 e.2)
      = ∑ w, ∑ y, ∑ v, ∑ x, c (v, x) (w, y) * (z v x * z' w y) := by
  rw [← sum_darts h (fun q => ∑ v, ∑ x, c (v, x) q * (z v x * z' q.1 q.2))]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_darts h (fun p => c p (e1 χ e) * (z p.1 p.2 * z' (e1 χ e).1 (e1 χ e).2)),
    ← sum_darts h (fun p => c p (e2 r χ e) * (z p.1 p.2 * z' (e2 r χ e).1 (e2 r χ e).2)),
    ← sum_add_distrib]
  refine sum_congr rfl fun e' _ => ?_
  simp only [X, cr, e1, e2, hz.sym, hz'.sym]
  ring

lemma sum_ord (hc : Ord c) {z z' : V → Fin 3 → ZMod 2} (hz : IsZ r z) (hz' : IsZ r z') :
    ∑ w, ∑ y, ∑ v, ∑ x, c (v, x) (w, y) * (z v x * z' w y)
      = ∑ v, (z v 0 * z' v 0 + z v 2 * z' v 1) := by
  classical
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm, sum_eq_single w]
  · simp only [Fin.sum_univ_three, hc.same]
    have h1 := hz.even w
    have h2 := hz'.even w
    simp only [Fin.lt_def]
    norm_num
    have : z w 1 + z w 2 = z w 0 := eq_of_add (by linear_combination hz.even w)
    linear_combination z' w 0 * this
  · intro v _ hv
    have : ∀ x y, c (v, x) (w, y) = c (v, 0) (w, 0) := fun x y => hc.ne v w hv _ _ _ _
    simp only [this, Fin.sum_univ_three]
    linear_combination c (v, 0) (w, 0) * (z' w 0 + z' w 1 + z' w 2) * hz.even v
  · simp

/-- The polar form of `QF` is the intersection number. -/
theorem QF_add (hc : Ord c) (h : Col3 r χ) {z z' : V → Fin 3 → ZMod 2} (hz : IsZ r z)
    (hz' : IsZ r z') : QF c r χ (z + z') = QF c r χ z + QF c r χ z' + I z z' := by
  have e1' : sumlt (epos χ) (fun e' e => X c r χ e' e * ((z + z') e'.1.1 e'.2 * (z + z') e.1.1 e.2))
      = sumlt (epos χ) (fun e' e => X c r χ e' e * (z e'.1.1 e'.2 * z e.1.1 e.2))
      + sumlt (epos χ) (fun e' e => X c r χ e' e * (z' e'.1.1 e'.2 * z' e.1.1 e.2))
      + sumlt (epos χ) (fun e' e => X c r χ e' e * (z e'.1.1 e'.2 * z' e.1.1 e.2)
          + X c r χ e e' * (z e.1.1 e.2 * z' e'.1.1 e'.2)) := by
    rw [← sumlt_add, ← sumlt_add]
    congr 1
    funext e' e
    rw [X_symm hc h e e']
    simp only [Pi.add_apply]; ring
  have e3 := sum_X h hz hz' c
  rw [sum_ord hc hz hz', sum_add_distrib] at e3
  have e4 : ∑ v, z v 0 * z' v 0 = 0 := by
    rw [sum_class _ 0 h]
    exact sum_eq_zero fun g _ => by rw [hz.sym, hz'.sym, two]
  have e5 : ∑ e : Ed χ, X c r χ e e * (z e.1.1 e.2 * z' e.1.1 e.2)
      = ∑ g : {v : V // χ v = true}, (z g.1 1 * z' g.1 2 + z' g.1 1 * z g.1 2) := by
    simp only [X_self hc h, one_mul]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => ?_
    rw [Fin.sum_univ_three]
    have h1 : z g.1 0 = z g.1 1 + z g.1 2 := eq_of_add (by linear_combination hz.even g.1)
    have h2 : z' g.1 0 = z' g.1 1 + z' g.1 2 := eq_of_add (by linear_combination hz'.even g.1)
    rw [h1, h2]
    linear_combination two (z g.1 1 * z' g.1 1) + two (z g.1 2 * z' g.1 2)
  unfold QF
  rw [e1', sumlt_swap (epos_inj χ) (fun e' e => X c r χ e' e * (z e'.1.1 e'.2 * z' e.1.1 e.2)), e3,
    e4, e5, zero_add]
  simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  unfold I
  linear_combination two (∑ g : {v : V // χ v = true}, z g.1 1 * z' g.1 2)
    + two (∑ g : {v : V // χ v = true}, z' g.1 1 * z g.1 2)

lemma QF_zero : QF c r χ 0 = 0 := by simp [QF, sumlt]

lemma I_self (hc : Ord c) (h : Col3 r χ) {z : V → Fin 3 → ZMod 2} (hz : IsZ r z) : I z z = 0 := by
  have h1 := QF_add hc h hz hz
  have h2 : z + z = 0 := by funext v x; exact two _
  rw [h2, QF_zero] at h1
  rw [two, zero_add] at h1
  exact h1.symm

lemma I_symm (hc : Ord c) (h : Col3 r χ) {z z' : V → Fin 3 → ZMod 2} (hz : IsZ r z)
    (hz' : IsZ r z') : I z z' = I z' z := by
  have h1 := QF_add hc h hz hz'
  have h2 := QF_add hc h hz' hz
  rw [add_comm z'] at h2
  linear_combination h2 - h1

/-! ### Independence of the choices -/

/-- The value does not depend on the order. -/
theorem QF_ord {c' : V × Fin 3 → V × Fin 3 → ZMod 2} (hc : Ord c) (hc' : Ord c') (h : Col3 r χ)
    {z : V → Fin 3 → ZMod 2} (hz : IsZ r z) : QF c r χ z = QF c' r χ z := by
  classical
  let f := Fintype.equivFin V
  let D : V × Fin 3 → V × Fin 3 → ZMod 2 := fun p q => c p q + c' p q
  let U : V × Fin 3 → V × Fin 3 → ZMod 2 := fun p q => if f p.1 < f q.1 then D p q else 0
  have hD0 : ∀ v x y, D (v, x) (v, y) = 0 := fun v x y => by
    simp only [D, hc.same, hc'.same, two]
  have hDs : ∀ p q, D p q = D q p := fun p q => by
    by_cases hpq : p = q
    · rw [hpq]
    · apply eq_of_add
      have t : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [D]
      linear_combination hc.add _ _ hpq + hc'.add _ _ hpq + t
  have hU : ∀ p q, D p q = U p q + U q p := fun p q => by
    simp only [U]
    rcases lt_trichotomy (f p.1) (f q.1) with h' | h' | h'
    · rw [if_pos h', if_neg (not_lt.2 h'.le), add_zero]
    · obtain ⟨v, x⟩ := p; obtain ⟨w, y⟩ := q
      have : v = w := f.injective h'
      subst this
      simp [hD0]
    · rw [if_neg (not_lt.2 h'.le), if_pos h', zero_add, hDs]
  have e1' : sumlt (epos χ) (fun e' e => X c r χ e' e * (z e'.1.1 e'.2 * z e.1.1 e.2))
      + sumlt (epos χ) (fun e' e => X c' r χ e' e * (z e'.1.1 e'.2 * z e.1.1 e.2))
      = sumlt (epos χ) (fun e' e => X U r χ e' e * (z e'.1.1 e'.2 * z e.1.1 e.2)
          + X U r χ e e' * (z e.1.1 e.2 * z e'.1.1 e'.2)) := by
    rw [← sumlt_add]
    congr 1
    funext e' e
    have : X c r χ e' e + X c' r χ e' e = X U r χ e' e + X U r χ e e' := by
      simp only [X, cr]
      linear_combination hU (e1 χ e') (e1 χ e) + hU (e1 χ e') (e2 r χ e) + hU (e2 r χ e') (e1 χ e)
        + hU (e2 r χ e') (e2 r χ e)
    linear_combination (z e'.1.1 e'.2 * z e.1.1 e.2) * this
  rw [sumlt_swap (epos_inj χ) (fun e' e => X U r χ e' e * (z e'.1.1 e'.2 * z e.1.1 e.2)),
    sum_X h hz hz U] at e1'
  have e2' : ∑ w, ∑ y, ∑ v, ∑ x, U (v, x) (w, y) * (z v x * z w y) = 0 := by
    refine sum_eq_zero fun w _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun v _ => ?_
    have : ∀ x y, U (v, x) (w, y) = U (v, 0) (w, 0) := fun x y => by
      by_cases hvw : v = w
      · subst hvw; simp [U]
      · simp only [U, D, hc.ne v w hvw x y 0 0, hc'.ne v w hvw x y 0 0]
    simp only [this, Fin.sum_univ_three]
    linear_combination U (v, 0) (w, 0) * (z w 0 + z w 1 + z w 2) * hz.even v
  have e3' : ∀ e : Ed χ, X U r χ e e * (z e.1.1 e.2 * z e.1.1 e.2)
      = c (e1 χ e) (e2 r χ e) * z e.1.1 e.2 + c' (e1 χ e) (e2 r χ e) * z e.1.1 e.2 := fun e => by
    rw [sq]
    have h1 : U (e1 χ e) (e1 χ e) = 0 := by simp [U]
    have h2 : U (e2 r χ e) (e2 r χ e) = 0 := by simp [U]
    have h3 := hU (e1 χ e) (e2 r χ e)
    simp only [X, cr, h1, h2]
    simp only [D] at h3
    linear_combination -(z e.1.1 e.2) * h3
  rw [e2', sum_congr rfl fun e _ => e3' e, sum_add_distrib, zero_add] at e1'
  apply eq_of_add
  unfold QF
  linear_combination e1' + two (∑ e : Ed χ, c (e1 χ e) (e2 r χ e) * z e.1.1 e.2)
    + two (∑ e : Ed χ, c' (e1 χ e) (e2 r χ e) * z e.1.1 e.2)
    + two (∑ g : {v : V // χ v = true}, (z g.1 0 + z g.1 1 * z g.1 2))

/-- The value does not change if the two classes are exchanged. -/
theorem QF_flip (hc : Ord c) (h : Col3 r χ) {z : V → Fin 3 → ZMod 2} (hz : IsZ r z) :
    QF c r (fun v => !χ v) z = QF c r χ z := by
  classical
  have h' : Col3 r (fun v => !χ v) := ⟨h.inv, fun x v => by simp [h.flip]⟩
  let σ : Ed χ ≃ Ed (fun v => !χ v) :=
    { toFun := fun e => (⟨r e.2 e.1.1, by simp [h.flip, e.1.2]⟩, e.2)
      invFun := fun e => (⟨r e.2 e.1.1, by simpa [h.flip] using e.1.2⟩, e.2)
      left_inv := fun e => by simp [h.inv]
      right_inv := fun e => by simp [h.inv] }
  have s1 : ∀ e, e1 (fun v => !χ v) (σ e) = e2 r χ e := fun e => rfl
  have s2 : ∀ e, e2 r (fun v => !χ v) (σ e) = e1 χ e := fun e => by
    simp only [e2, e1, σ, Equiv.coe_fn_mk, h.inv]
  have s3 : ∀ e, z (σ e).1.1 (σ e).2 = z e.1.1 e.2 := fun e => hz.sym _ _
  have p1 : sumlt (epos fun v => !χ v)
      (fun e' e => X c r (fun v => !χ v) e' e * (z e'.1.1 e'.2 * z e.1.1 e.2))
      = sumlt (epos χ) (fun e' e => X c r χ e' e * (z e'.1.1 e'.2 * z e.1.1 e.2)) := by
    rw [sumlt_equiv σ, sumlt_order ((epos_inj _).comp σ.injective) (epos_inj χ)]
    · congr 1
      funext e' e
      rw [s3, s3]
      simp only [X, cr, s1, s2]
      ring
    · intro e e'
      rw [X_symm hc h', mul_comm (z _ _)]
  have p2 : ∑ e : Ed (fun v => !χ v), c (e1 _ e) (e2 r _ e) * z e.1.1 e.2
      = ∑ e : Ed χ, c (e1 χ e) (e2 r χ e) * z e.1.1 e.2 := by
    rw [← σ.sum_comp]
    have : ∑ e : Ed χ, z e.1.1 e.2 = 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_eq_zero fun g _ => by rw [Fin.sum_univ_three]; exact hz.even _
    rw [← add_zero (∑ e : Ed χ, c (e1 χ e) (e2 r χ e) * z e.1.1 e.2), ← this, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [s1, s2, s3]
    linear_combination z e.1.1 e.2 * hc.add _ _ (e_ne h e e)
      - two (c (e1 χ e) (e2 r χ e) * z e.1.1 e.2)
  let τ : {v : V // χ v = true} ≃ {v : V // (!χ v) = true} :=
    { toFun := fun g => ⟨r 0 g.1, by simp [h.flip, g.2]⟩
      invFun := fun g => ⟨r 0 g.1, by simpa [h.flip] using g.2⟩
      left_inv := fun g => by simp [h.inv]
      right_inv := fun g => by simp [h.inv] }
  have p3 : ∑ g : {v : V // (!χ v) = true}, (z g.1 0 + z g.1 1 * z g.1 2)
      = ∑ g : {v : V // χ v = true}, (z g.1 0 + z g.1 1 * z g.1 2) := by
    apply eq_of_add
    rw [← τ.sum_comp, ← sum_add_distrib, ← I_self hc h hz, I, sum_class _ 0 h]
    refine sum_congr rfl fun g _ => ?_
    show z (r 0 g.1) 0 + z (r 0 g.1) 1 * z (r 0 g.1) 2 + _ = _
    rw [hz.sym]
    linear_combination two (z g.1 0)
  unfold QF
  rw [p1, p2, p3]

/-- The value does not change under a bijection that respects the colours and the classes. -/
theorem QF_equiv (hc : Ord c) (h : Col3 r χ) (φ : V ≃ V) (hφ : ∀ x v, φ (r x v) = r x (φ v))
    (hχ : ∀ v, χ (φ v) = χ v) {z : V → Fin 3 → ZMod 2} (hz : IsZ r z) :
    QF c r χ (fun v => z (φ v)) = QF c r χ z := by
  classical
  have hz1 : IsZ r (fun v => z (φ v)) := ⟨fun x v => by simp only [hφ, hz.sym], fun v => hz.even _⟩
  let c' : V × Fin 3 → V × Fin 3 → ZMod 2 := fun p q => c (φ p.1, p.2) (φ q.1, q.2)
  have hc' : Ord c' := ⟨fun p q hpq => hc.add _ _ fun h' => hpq (by
      simp only [Prod.mk.injEq, φ.injective.eq_iff] at h'; exact Prod.ext h'.1 h'.2),
    fun v w hvw x y x' y' => hc.ne _ _ (φ.injective.ne hvw) _ _ _ _, fun v x y => hc.same _ _ _⟩
  rw [QF_ord hc hc' h hz1]
  let τ : {v : V // χ v = true} ≃ {v : V // χ v = true} := φ.subtypeEquiv fun v => by rw [hχ]
  let σ : Ed χ ≃ Ed χ := τ.prodCongr (Equiv.refl _)
  have s1 : ∀ e e', X c r χ (σ e) (σ e') = X c' r χ e e' := fun e e' => by
    show cr c (φ e.1.1, e.2) (r e.2 (φ e.1.1), e.2) (φ e'.1.1, e'.2) (r e'.2 (φ e'.1.1), e'.2) = _
    rw [← hφ, ← hφ]; rfl
  unfold QF
  congr 1
  · congr 1
    · conv_rhs => rw [sumlt_equiv σ, sumlt_order ((epos_inj _).comp σ.injective) (epos_inj χ)
        (fun e e' => by rw [X_symm hc h, mul_comm (z _ _)])]
      congr 1
      funext e' e
      rw [s1]; rfl
    · conv_rhs => rw [← σ.sum_comp]
      refine sum_congr rfl fun e _ => ?_
      show c (φ e.1.1, e.2) (φ (r e.2 e.1.1), e.2) * _ = c (φ e.1.1, e.2) (r e.2 (φ e.1.1), e.2) * _
      rw [hφ]; rfl
  · conv_rhs => rw [← τ.sum_comp]
    rfl

end Form

end ShortestLoop
