import Shifts.Products
import Mathlib.Algebra.BigOperators.Fin

/-!
# Groups of monomial matrices acting on any set

`A` is a commutative group, for example the group of the `m`-th roots of unity, `C` is a subgroup of
`A`, and `ι` is a finite index set. A *monomial map* takes each basis vector `e i` to `a i • e (π i)`,
with a permutation `π` and elements `a i` of `A`. Those with `∏ a i ∈ C` form a group. For
`A = μ_m`, `C = {c | c ^ (m / p) = 1}` and `n` basis vectors it is the reflection group `G(m, p, n)`;
`A = {1, -1}` gives the Weyl groups of type `B` (`C = A`) and `D` (`C = 1`). Its *reflections* are the
maps that multiply one basis vector by an element of `C`, and those that take `e i` to `a • e j` and
`e j` to `a⁻¹ • e i` and fix the other basis vectors.

Let the group act transitively on the vertices of a finite graph so that each reflection moves each
vertex to a neighbour or leaves it where it is. Then the graph has a Hamilton cycle, through any given
edge from `x` to `r • x` with `r` a reflection.
-/

open Equiv

namespace Shifts

universe v

/-- The monomial map that takes `e i` to `coef i • e (perm i)`. -/
@[ext] structure Mono (A ι : Type*) where
  coef : ι → A
  perm : Perm ι

namespace Mono
variable {A ι : Type*}

section group
variable [Group A]

instance : Mul (Mono A ι) := ⟨fun g h => ⟨fun i => h.coef i * g.coef (h.perm i), g.perm * h.perm⟩⟩
instance : One (Mono A ι) := ⟨⟨1, 1⟩⟩
instance : Inv (Mono A ι) := ⟨fun g => ⟨fun i => (g.coef (g.perm⁻¹ i))⁻¹, g.perm⁻¹⟩⟩

lemma mul_coef (g h : Mono A ι) (i : ι) : (g * h).coef i = h.coef i * g.coef (h.perm i) := rfl
lemma mul_perm (g h : Mono A ι) : (g * h).perm = g.perm * h.perm := rfl
lemma one_coef (i : ι) : (1 : Mono A ι).coef i = 1 := rfl
lemma one_perm : (1 : Mono A ι).perm = 1 := rfl
lemma inv_coef (g : Mono A ι) (i : ι) : g⁻¹.coef i = (g.coef (g.perm⁻¹ i))⁻¹ := rfl
lemma inv_perm (g : Mono A ι) : g⁻¹.perm = g.perm⁻¹ := rfl

instance : Group (Mono A ι) where
  mul_assoc f g h := Mono.ext (funext fun i => by
    simp only [mul_coef, mul_perm, Perm.mul_apply, mul_assoc]) (mul_assoc _ _ _)
  one_mul g := Mono.ext (funext fun i => mul_one _) (one_mul _)
  mul_one g := Mono.ext (funext fun i => one_mul _) (mul_one _)
  inv_mul_cancel g := Mono.ext (funext fun i => by
    rw [mul_coef, inv_coef, show g.perm⁻¹ (g.perm i) = i from g.perm.symm_apply_apply i,
      mul_inv_cancel]; rfl) (inv_mul_cancel _)

lemma conj_coef (g s : Mono A ι) (i : ι) :
    (g * s * g⁻¹).coef (g.perm i) = (g.coef i)⁻¹ * (s.coef i * g.coef (s.perm i)) := by
  rw [mul_coef, mul_coef, inv_coef, inv_perm,
    show g.perm⁻¹ (g.perm i) = i from g.perm.symm_apply_apply i]

end group

variable [CommGroup A] [Fintype ι]

/-- The product of the coefficients. -/
def det : Mono A ι →* A where
  toFun g := ∏ i, g.coef i
  map_one' := Finset.prod_const_one
  map_mul' g h := by
    simp only [mul_coef]
    rw [Finset.prod_mul_distrib, mul_comm, Equiv.prod_comp h.perm g.coef]

lemma det_apply (g : Mono A ι) : det g = ∏ i, g.coef i := rfl

lemma det_single {g : Mono A ι} {i : ι} (h : ∀ k, k ≠ i → g.coef k = 1) : det g = g.coef i :=
  Fintype.prod_eq_single i fun k hk => h k hk

lemma det_pair [DecidableEq ι] {g : Mono A ι} {i j : ι} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → g.coef k = 1) : det g = g.coef i * g.coef j :=
  Fintype.prod_eq_mul i j hij fun k hk => h k hk.1 hk.2

end Mono

open Mono

variable {A ι : Type*} [CommGroup A] [Fintype ι] [DecidableEq ι]

/-- The reflections: one basis vector is multiplied by an element of `C`, or two basis vectors are
exchanged up to inverse factors. -/
def monoRefl (C : Subgroup A) : Set (Mono A ι) :=
  {s | (s.perm = 1 ∧ ∃ i, s.coef i ∈ C ∧ ∀ k, k ≠ i → s.coef k = 1) ∨
    ∃ i j, i ≠ j ∧ s.perm = swap i j ∧ s.coef i * s.coef j = 1 ∧
      ∀ k, k ≠ i → k ≠ j → s.coef k = 1}

/-- The monomial maps with product of coefficients in `C` that fix all basis vectors outside `J`. -/
def monoOn (C : Subgroup A) (J : Finset ι) : Subgroup (Mono A ι) where
  carrier := {g | (∀ i, i ∉ J → g.coef i = 1 ∧ g.perm i = i) ∧ det g ∈ C}
  one_mem' := ⟨fun _ _ => ⟨rfl, rfl⟩, by rw [map_one]; exact C.one_mem⟩
  mul_mem' := fun {g h} hg hh => ⟨fun i hi => by
    rw [mul_coef, mul_perm, Perm.mul_apply, (hh.1 i hi).1, (hh.1 i hi).2, one_mul]
    exact hg.1 i hi, by rw [map_mul]; exact C.mul_mem hg.2 hh.2⟩
  inv_mem' := fun {g} hg => ⟨fun i hi => by
    have h : g.perm⁻¹ i = i := by rw [Perm.inv_eq_iff_eq]; exact (hg.1 i hi).2.symm
    rw [inv_coef, inv_perm, h, (hg.1 i hi).1, inv_one]
    exact ⟨rfl, rfl⟩, by rw [map_inv]; exact C.inv_mem hg.2⟩

variable {C : Subgroup A} {J : Finset ι}

/-- The reflections in `monoOn C J`. -/
def reflOn (C : Subgroup A) (J : Finset ι) : Set (monoOn C J) := {s | (s : Mono A ι) ∈ monoRefl C}

omit [Fintype ι] in
lemma monoRefl_one [Nonempty ι] : (1 : Mono A ι) ∈ monoRefl C :=
  Or.inl ⟨rfl, Classical.arbitrary ι, C.one_mem, fun _ _ => rfl⟩

omit [Fintype ι] in
lemma monoRefl_conj (g : Mono A ι) : ∀ s ∈ monoRefl C, g * s * g⁻¹ ∈ monoRefl C := by
  rintro s (⟨h1, i, h2, h3⟩ | ⟨i, j, hij, h1, h2, h3⟩)
  · have hc : ∀ m, (g * s * g⁻¹).coef (g.perm m) = s.coef m := by
      intro m
      rw [conj_coef, h1, Perm.one_apply, mul_comm (s.coef m), inv_mul_cancel_left]
    refine Or.inl ⟨?_, g.perm i, by rw [hc]; exact h2, fun k hk => ?_⟩
    · rw [mul_perm, mul_perm, inv_perm, h1, mul_one, mul_inv_cancel]
    · obtain ⟨m, rfl⟩ := g.perm.surjective k
      rw [hc]; exact h3 m fun h => hk (by rw [h])
  · refine Or.inr ⟨g.perm i, g.perm j, g.perm.injective.ne hij, ?_, ?_, fun k hk hk' => ?_⟩
    · rw [mul_perm, mul_perm, inv_perm, h1, swap_apply_apply]
    · rw [conj_coef, conj_coef, h1, swap_apply_left, swap_apply_right]
      have h : ∀ x y p q : A, x⁻¹ * (p * y) * (y⁻¹ * (q * x)) = p * q := fun x y p q => by
        have : x⁻¹ * (p * y) * (y⁻¹ * (q * x)) = x⁻¹ * (p * q) * x := by group
        rw [this, mul_comm, mul_inv_cancel_left]
      rw [h, h2]
    · obtain ⟨m, rfl⟩ := g.perm.surjective k
      have hi : m ≠ i := fun h => hk (by rw [h])
      have hj : m ≠ j := fun h => hk' (by rw [h])
      rw [conj_coef, h1, swap_apply_of_ne_of_ne hi hj, h3 m hi hj, one_mul, inv_mul_cancel]

omit [Fintype ι] in
lemma monoRefl_inv : ∀ s ∈ monoRefl (ι := ι) C, s⁻¹ ∈ monoRefl (ι := ι) C := by
  rintro s (⟨h1, i, h2, h3⟩ | ⟨i, j, hij, h1, h2, h3⟩)
  · have hc : ∀ m, s⁻¹.coef m = (s.coef m)⁻¹ := by
      intro m; rw [inv_coef, h1, inv_one, Perm.one_apply]
    exact Or.inl ⟨by rw [inv_perm, h1, inv_one], i, by rw [hc]; exact C.inv_mem h2, fun k hk => by
      rw [hc, h3 k hk, inv_one]⟩
  · refine Or.inr ⟨i, j, hij, by rw [inv_perm, h1, swap_inv], ?_, fun k hk hk' => ?_⟩
    · rw [inv_coef, inv_coef, h1, swap_inv, swap_apply_left, swap_apply_right, ← mul_inv, mul_comm, h2,
        inv_one]
    · rw [inv_coef, h1, swap_inv, swap_apply_of_ne_of_ne hk hk', h3 k hk hk', inv_one]

lemma reflOn_one [Nonempty ι] : (1 : monoOn C J) ∈ reflOn C J := monoRefl_one
lemma reflOn_inv : ∀ s ∈ reflOn C J, s⁻¹ ∈ reflOn C J := fun _ hs => monoRefl_inv _ hs
lemma reflOn_conj : ∀ g : monoOn C J, ∀ s ∈ reflOn C J, g * s * g⁻¹ ∈ reflOn C J :=
  fun g _ hs => monoRefl_conj (g : Mono A ι) _ hs

/-- The map that takes `e i` to `a • e j` and `e j` to `a⁻¹ • e i`. -/
def twist (i j : ι) (a : A) : Mono A ι :=
  ⟨fun k => if k = i then a else if k = j then a⁻¹ else 1, swap i j⟩

section twist
variable {i j : ι} {a : A}

omit [Fintype ι] in
lemma twist_left : (twist i j a).coef i = a := ite_eq_left rfl

omit [Fintype ι] in
lemma twist_right (h : i ≠ j) : (twist i j a).coef j = a⁻¹ := by
  show (if j = i then a else if j = j then a⁻¹ else 1) = a⁻¹
  rw [ite_eq_right h.symm, ite_eq_left rfl]

omit [Fintype ι] in
lemma twist_other {k : ι} (h : k ≠ i) (h' : k ≠ j) : (twist i j a).coef k = 1 := by
  show (if k = i then a else if k = j then a⁻¹ else 1) = 1
  rw [ite_eq_right h, ite_eq_right h']

omit [Fintype ι] in
lemma twist_perm : (twist i j a).perm = swap i j := rfl

omit [Fintype ι] in
lemma twist_mem (h : i ≠ j) : twist i j a ∈ monoRefl C :=
  Or.inr ⟨i, j, h, rfl, by rw [twist_left, twist_right h, mul_inv_cancel], fun _ => twist_other⟩

lemma twist_on (h : i ≠ j) (hi : i ∈ J) (hj : j ∈ J) : twist i j a ∈ monoOn C J := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have h1 : k ≠ i := fun h => hk (h ▸ hi)
    have h2 : k ≠ j := fun h => hk (h ▸ hj)
    exact ⟨twist_other h1 h2, swap_apply_of_ne_of_ne h1 h2⟩
  · rw [det_pair h fun _ => twist_other, twist_left, twist_right h, mul_inv_cancel]
    exact C.one_mem

end twist

/-- The map that multiplies `e i` by `c`. -/
def scale (i : ι) (c : A) : Mono A ι := ⟨fun k => if k = i then c else 1, 1⟩

section scale
variable {i : ι} {c : A}

omit [Fintype ι] in
lemma scale_same : (scale i c).coef i = c := ite_eq_left rfl

omit [Fintype ι] in
lemma scale_other {k : ι} (h : k ≠ i) : (scale i c).coef k = 1 := ite_eq_right h

lemma det_scale : det (scale i c) = c := by
  rw [det_single fun _ => scale_other, scale_same]

omit [Fintype ι] in
lemma scale_mem (hc : c ∈ C) : scale i c ∈ monoRefl C :=
  Or.inl ⟨rfl, i, by rw [scale_same]; exact hc, fun _ => scale_other⟩

lemma scale_on (hc : c ∈ C) (hi : i ∈ J) : scale i c ∈ monoOn C J :=
  ⟨fun _ hk => ⟨scale_other fun h => hk (h ▸ hi), rfl⟩, by rw [det_scale]; exact hc⟩

end scale

/-- What is proved by induction on `J`. -/
def MonoGood (C : Subgroup A) (J : Finset ι) : Prop :=
  Subgroup.closure (reflOn C J) = ⊤ ∧ ∀ (V : Type v) [MulAction (monoOn C J) V] [Finite V]
    [MulAction.IsPretransitive (monoOn C J) V], AllEdges (reflOn C J) V

/-- The maps in `monoOn C J` that map the line of `e k` to itself. -/
def lineOn (C : Subgroup A) (J : Finset ι) (k : ι) : Subgroup (monoOn C J) where
  carrier := {g | (g : Mono A ι).perm k = k}
  one_mem' := rfl
  mul_mem' := fun {g h} hg hh => by
    show (g : Mono A ι).perm ((h : Mono A ι).perm k) = k
    rw [show (h : Mono A ι).perm k = k from hh]; exact hg
  inv_mem' := fun {g} hg => by
    show (g : Mono A ι).perm⁻¹ k = k
    rw [Perm.inv_eq_iff_eq]; exact (show (g : Mono A ι).perm k = k from hg).symm

/-- The maps in `monoOn C J` that multiply `e k` by an element of `C`. -/
def partOn (C : Subgroup A) (J : Finset ι) (k : ι) : Subgroup (monoOn C J) where
  carrier := {g | (g : Mono A ι).perm k = k ∧ (g : Mono A ι).coef k ∈ C}
  one_mem' := ⟨rfl, C.one_mem⟩
  mul_mem' := fun {g h} hg hh => by
    refine ⟨(lineOn C J k).mul_mem hg.1 hh.1, ?_⟩
    show (h : Mono A ι).coef k * (g : Mono A ι).coef ((h : Mono A ι).perm k) ∈ C
    rw [hh.1]; exact C.mul_mem hh.2 hg.2
  inv_mem' := fun {g} hg => by
    have h := (lineOn C J k).inv_mem hg.1
    refine ⟨h, ?_⟩
    show ((g : Mono A ι).coef ((g : Mono A ι).perm⁻¹ k))⁻¹ ∈ C
    rw [show (g : Mono A ι).perm⁻¹ k = k from h]; exact C.inv_mem hg.2

/-- The maps in `monoOn C J` that fix all basis vectors other than `e k`. -/
def scalesOn (C : Subgroup A) (J : Finset ι) (k : ι) : Subgroup (monoOn C J) where
  carrier := {g | (g : Mono A ι).perm = 1 ∧ ∀ i, i ≠ k → (g : Mono A ι).coef i = 1}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := fun {g h} hg hh => by
    refine ⟨?_, fun i hi => ?_⟩
    · show (g : Mono A ι).perm * (h : Mono A ι).perm = 1
      rw [hg.1, hh.1, mul_one]
    · show (h : Mono A ι).coef i * (g : Mono A ι).coef ((h : Mono A ι).perm i) = 1
      rw [hh.1, hh.2 i hi, one_mul]; exact hg.2 i hi
  inv_mem' := fun {g} hg => by
    refine ⟨?_, fun i hi => ?_⟩
    · show (g : Mono A ι).perm⁻¹ = 1
      rw [hg.1, inv_one]
    · show ((g : Mono A ι).coef ((g : Mono A ι).perm⁻¹ i))⁻¹ = 1
      rw [hg.1, inv_one, Perm.one_apply, hg.2 i hi, inv_one]

/-- **From `J` without `k` to `J`.** -/
lemma partOn_full [Nonempty ι] {k : ι} (hk : k ∈ J) (ih : MonoGood.{v} C (J.erase k)) :
    partOn C J k ≤ Subgroup.closure (reflOn C J ∩ partOn C J k) ∧
      ∀ (V : Type v) [MulAction (monoOn C J) V] [Finite V], EdgeFull (reflOn C J) (partOn C J k) V := by
  have hle : monoOn C (J.erase k) ≤ monoOn C J := fun g hg =>
    ⟨fun i hi => hg.1 i fun h => hi (Finset.mem_of_mem_erase h), hg.2⟩
  let φ : monoOn C (J.erase k) →* monoOn C J := Subgroup.inclusion hle
  -- the elements that fix `e k`
  have hfix : ∀ g : monoOn C J, (g : Mono A ι).perm k = k → (g : Mono A ι).coef k = 1 →
      ∃ g', g = φ g' := by
    intro g h1 h2
    refine ⟨⟨g, fun i hi => ?_, g.2.2⟩, rfl⟩
    by_cases hik : i = k
    · rw [hik]; exact ⟨h2, h1⟩
    · exact g.2.1 i fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
  have hdet : ∀ n ∈ scalesOn C J k, (n : Mono A ι).coef k ∈ C := fun n hn => by
    rw [← det_single hn.2]; exact n.2.2
  refine full_of_mul reflOn_one reflOn_inv reflOn_conj (N := scalesOn C J k) ih.1 ih.2 φ
    (fun g => ?_) (fun _ ht => ht) (fun n hn => ⟨by
      show (n : Mono A ι).perm k = k
      rw [hn.1]; rfl, hdet n hn⟩) (fun n hn => Or.inl ⟨hn.1, k, hdet n hn, hn.2⟩)
    (fun h hh n hn => ?_) (fun g hg => ?_) fun s hs hsH => ?_
  · obtain ⟨h1, h2⟩ := g.2.1 k (Finset.notMem_erase k J)
    exact ⟨h2, by rw [show ((φ g : monoOn C J) : Mono A ι).coef k = 1 from h1]; exact C.one_mem⟩
  · refine ⟨?_, fun i hi => ?_⟩
    · show (h : Mono A ι).perm * (n : Mono A ι).perm * (h : Mono A ι).perm⁻¹ = 1
      rw [hn.1, mul_one, mul_inv_cancel]
    · obtain ⟨m, rfl⟩ := (h : Mono A ι).perm.surjective i
      have hm : m ≠ k := fun e => hi (by rw [e]; exact hh.1)
      show ((h : Mono A ι) * (n : Mono A ι) * (h : Mono A ι)⁻¹).coef _ = 1
      rw [conj_coef, hn.1, Perm.one_apply, hn.2 m hm, one_mul, inv_mul_cancel]
  · let n : monoOn C J := ⟨scale k ((g : Mono A ι).coef k), scale_on hg.2 hk⟩
    have hn : n ∈ scalesOn C J k := ⟨rfl, fun _ => scale_other⟩
    have hkk : (g : Mono A ι).perm k = k := hg.1
    obtain ⟨g', h⟩ := hfix (n⁻¹ * g) (by
      show (1 : Perm ι)⁻¹ ((g : Mono A ι).perm k) = k
      rw [hkk, inv_one]; rfl) (by
      show (g : Mono A ι).coef k * ((scale k ((g : Mono A ι).coef k)).coef
        ((1 : Perm ι)⁻¹ ((g : Mono A ι).perm k)))⁻¹ = 1
      rw [hkk, inv_one, Perm.one_apply, scale_same, mul_inv_cancel])
    exact ⟨n, hn, g', by rw [← h, mul_inv_cancel_left]⟩
  · by_cases h1 : (s : Mono A ι).coef k = 1
    · obtain ⟨s', rfl⟩ := hfix s hsH.1 h1
      exact Or.inr ⟨s', hs, rfl⟩
    · left
      rcases id hs with ⟨h2, i, h3, h4⟩ | ⟨i, j, hij, h2, h3, h4⟩
      · have : i = k := by
          by_contra h
          exact h1 (h4 k (Ne.symm h))
        exact ⟨h2, this ▸ h4⟩
      · exfalso
        have h5 : swap i j k = k := by rw [← h2]; exact hsH.1
        refine h1 (h4 k ?_ ?_)
        · rintro rfl; rw [swap_apply_left] at h5; exact hij h5.symm
        · rintro rfl; rw [swap_apply_right] at h5; exact hij h5

/-- **Reflections meet every coset.** -/
lemma partOn_coset {k : ι} (hk : k ∈ J) (g : monoOn C J) (hg : (g : Mono A ι).perm k ≠ k) :
    ∃ s ∈ reflOn C J, ∃ h ∈ partOn C J k, s = h * g := by
  obtain ⟨i, hi⟩ := (g : Mono A ι).perm.surjective k
  have hik : i ≠ k := fun h => hg (by rw [← h, hi, h])
  have hiJ : i ∈ J := by
    by_contra h
    exact hik ((g.2.1 i h).2.symm.trans hi)
  let s : monoOn C J := ⟨twist i k ((g : Mono A ι).coef i), twist_on hik hiJ hk⟩
  have hgi : (g : Mono A ι).perm⁻¹ k = i := by rw [← hi]; exact (g : Mono A ι).perm.symm_apply_apply i
  refine ⟨s, twist_mem hik, s * g⁻¹, ⟨?_, ?_⟩, by rw [inv_mul_cancel_right]⟩
  · show swap i k ((g : Mono A ι).perm⁻¹ k) = k
    rw [hgi, swap_apply_left]
  · show ((g : Mono A ι).coef ((g : Mono A ι).perm⁻¹ k))⁻¹ *
      (twist i k ((g : Mono A ι).coef i)).coef ((g : Mono A ι).perm⁻¹ k) ∈ C
    rw [hgi, twist_left, inv_mul_cancel]
    exact C.one_mem

/-- The maps in `monoOn C J` with product of coefficients 1. -/
def detOne (C : Subgroup A) (J : Finset ι) : Subgroup (monoOn C J) := (det.comp (monoOn C J).subtype).ker

omit [DecidableEq ι] in
lemma mem_detOne {g : monoOn C J} : g ∈ detOne C J ↔ det (g : Mono A ι) = 1 := MonoidHom.mem_ker

/-- **Two basis vectors.** The edges made by maps that exchange them. -/
lemma tour_of_two {i j : ι} (hij : i ≠ j) (hi : i ∈ J) (hJ : ∀ k ∈ J, k = i ∨ k = j)
    {V : Type v} [MulAction (monoOn C J) V] [Finite V] [MulAction.IsPretransitive (monoOn C J) V]
    {x : V} {r : monoOn C J} (hr : r ∈ reflOn C J) (hrij : (r : Mono A ι).perm ≠ 1) (hrx : r • x ≠ x) :
    ∃ τ : Perm V, Tour (reflOn C J) ⊤ (Set.univ : Set V) τ ∧ τ x = r • x := by
  have : Nonempty ι := ⟨i⟩
  -- a map in the group is diagonal or exchanges the two
  have hperm : ∀ g : monoOn C J, (g : Mono A ι).perm = 1 ∨ (g : Mono A ι).perm = swap i j := by
    intro g
    have hout : ∀ k, k ≠ i → k ≠ j → (g : Mono A ι).perm k = k := fun k h1 h2 =>
      (g.2.1 k fun h => (hJ k h).elim h1 h2).2
    have hin : ∀ k, k = i ∨ k = j → (g : Mono A ι).perm k = i ∨ (g : Mono A ι).perm k = j := by
      intro k hk
      by_contra hc
      push Not at hc
      have h1 := (g : Mono A ι).perm.injective (hout _ hc.1 hc.2)
      rw [h1] at hc
      exact hk.elim hc.1 hc.2
    have hne : (g : Mono A ι).perm i ≠ (g : Mono A ι).perm j := (g : Mono A ι).perm.injective.ne hij
    rcases hin i (Or.inl rfl) with h1 | h1 <;> rcases hin j (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · left; ext k
      by_cases hki : k = i
      · rw [hki, h1]; rfl
      by_cases hkj : k = j
      · rw [hkj, h2]; rfl
      · rw [hout k hki hkj]; rfl
    · right; ext k
      by_cases hki : k = i
      · rw [hki, h1, swap_apply_left]
      by_cases hkj : k = j
      · rw [hkj, h2, swap_apply_right]
      · rw [hout k hki hkj, swap_apply_of_ne_of_ne hki hkj]
    · exact absurd (h1.trans h2.symm) hne
  have hswap : swap i j ≠ 1 := fun h => hij (swap_eq_one_iff.1 h)
  have hoff : ∀ g : monoOn C J, ∀ k, k ≠ i → k ≠ j → (g : Mono A ι).coef k = 1 := fun g k h1 h2 =>
    (g.2.1 k fun h => (hJ k h).elim h1 h2).1
  -- outside the diagonal maps, all maps of determinant 1 are reflections
  have hrefl : ∀ g ∈ detOne C J, (g : Mono A ι).perm ≠ 1 → g ∈ reflOn C J := fun g hg h =>
    Or.inr ⟨i, j, hij, (hperm g).resolve_left h, by
      rw [← det_pair hij (hoff g)]; exact mem_detOne.1 hg, hoff g⟩
  have hrdet : ∀ s ∈ reflOn C J, (s : Mono A ι).perm ≠ 1 → s ∈ detOne C J := by
    rintro s (⟨h1, -⟩ | ⟨a, b, hab, h1, h2, h3⟩) h
    · exact absurd h1 h
    · rw [mem_detOne, det_pair hab h3, h2]
  have hrN := hrdet r hr hrij
  have hgen : detOne C J ≤ Subgroup.closure (reflOn C J ∩ detOne C J) := by
    intro g hg
    by_cases h : (g : Mono A ι).perm = 1
    · have h1 : r * g ∈ detOne C J := mul_mem hrN hg
      have h2 : r * g ∈ reflOn C J := hrefl _ h1 (by
        show (r : Mono A ι).perm * (g : Mono A ι).perm ≠ 1
        rw [h, mul_one]; exact hrij)
      have h3 : g = r⁻¹ * (r * g) := by rw [inv_mul_cancel_left]
      rw [h3]
      exact mul_mem (inv_mem (Subgroup.subset_closure ⟨hr, hrN⟩)) (Subgroup.subset_closure ⟨h2, h1⟩)
    · exact Subgroup.subset_closure ⟨hrefl g hg h, hg⟩
  have hfull : EdgeFull (reflOn C J) (detOne C J) V := by
    have key := edgeFull_range (S := reflOn C J) (detOne C J).subtype (V := V) fun B _ _ _ φ _ _ => by
      intro y s hs hsy
      let D : Subgroup (detOne C J) :=
        { carrier := {g | ((g : monoOn C J) : Mono A ι).perm = 1}
          one_mem' := rfl
          mul_mem' := fun {g h} hg hh => by
            show ((g : monoOn C J) : Mono A ι).perm * ((h : monoOn C J) : Mono A ι).perm = 1
            rw [hg, hh, mul_one]
          inv_mem' := fun {g} hg => by
            show ((g : monoOn C J) : Mono A ι).perm⁻¹ = 1
            rw [hg, inv_one] }
      have : D.Normal := ⟨fun g hg h => by
        show ((h : monoOn C J) : Mono A ι).perm * ((g : monoOn C J) : Mono A ι).perm *
          ((h : monoOn C J) : Mono A ι).perm⁻¹ = 1
        rw [show ((g : monoOn C J) : Mono A ι).perm = 1 from hg, mul_one, mul_inv_cancel]⟩
      refine tour_outside D (fun k hk => hrefl k k.2 hk) (fun hsD => hsy ?_) hsy
      -- a diagonal reflection of determinant 1 is trivial
      have hsD : ((s : monoOn C J) : Mono A ι).perm = 1 := hsD
      have : s = 1 := by
        rcases (show ((s : monoOn C J) : Mono A ι) ∈ monoRefl C from hs) with
          ⟨-, k, -, h3⟩ | ⟨a, b, hab, h1, -, -⟩
        · have h4 := det_single h3
          rw [mem_detOne.1 s.2] at h4
          apply Subtype.ext; apply Subtype.ext
          refine Mono.ext (funext fun m => ?_) hsD
          by_cases hm : m = k
          · rw [hm]; exact h4.symm
          · exact h3 m hm
        · exact absurd (swap_eq_one_iff.1 (h1.symm.trans hsD)) hab
      rw [this, one_smul]
    rwa [Subgroup.range_subtype] at key
  have h3 := tour_of_adjacent (K := ⊤) reflOn_one reflOn_inv reflOn_conj le_top hgen hfull (x := x)
    (fun u _ v _ _ => by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (monoOn C J) u v
      let s : monoOn C J := ⟨scale i (det (g : Mono A ι)), scale_on g.2.2 hi⟩
      refine ⟨s, scale_mem g.2.2, trivial, ⟨⟨s * g⁻¹, ?_⟩, ?_⟩⟩
      · rw [mem_detOne]
        show det (scale i (det (g : Mono A ι)) * (g : Mono A ι)⁻¹) = 1
        rw [map_mul, det_scale, map_inv, mul_inv_cancel]
      · show (s * g⁻¹) • g • u = s • u
        rw [mul_smul, inv_smul_smul]) hr hrN hrx
  rwa [orbit_top_eq] at h3

/-- **Theorem 16, inductive form.** -/
theorem mono_good [Nonempty ι] (J : Finset ι) : MonoGood.{v} (A := A) C J := by
  induction J using Finset.strongInduction with
  | H J ih =>
  have hih : ∀ k ∈ J, MonoGood.{v} C (J.erase k) := fun k hk => ih _ (Finset.erase_ssubset hk)
  have hgen : Subgroup.closure (reflOn C J) = ⊤ := by
    refine top_unique fun g _ => ?_
    rcases J.eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · have : g = 1 := by
        apply Subtype.ext
        have h1 : ∀ i, i ∉ J := fun i h => by rw [h0] at h; exact absurd h (Finset.notMem_empty i)
        exact Mono.ext (funext fun i => (g.2.1 i (h1 i)).1) (Perm.ext fun i => (g.2.1 i (h1 i)).2)
      rw [this]; exact one_mem _
    have h1 := (partOn_full hk (hih k hk)).1.trans (Subgroup.closure_mono Set.inter_subset_left)
    -- elements that move the line of `e k`
    have key : ∀ g : monoOn C J, (g : Mono A ι).perm k ≠ k → g ∈ Subgroup.closure (reflOn C J) := by
      intro g hg
      obtain ⟨s, hs, h, hh, e⟩ := partOn_coset hk g hg
      have : g = h⁻¹ * s := by rw [e, inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem (h1 hh)) (Subgroup.subset_closure hs)
    by_cases hg : (g : Mono A ι).perm k = k
    · by_cases hJ : ∃ i ∈ J, i ≠ k
      · obtain ⟨i, hi, hik⟩ := hJ
        let s : monoOn C J := ⟨twist i k 1, twist_on hik hi hk⟩
        have h2 := key (s * g) (by
          show swap i k ((g : Mono A ι).perm k) ≠ k
          rw [hg, swap_apply_right]; exact hik)
        have : g = s⁻¹ * (s * g) := by rw [inv_mul_cancel_left]
        rw [this]
        exact mul_mem (inv_mem (Subgroup.subset_closure (twist_mem hik))) h2
      · push Not at hJ
        refine h1 ⟨hg, ?_⟩
        rw [← det_single (i := k) fun i hi => (g.2.1 i fun h => hi (hJ i h)).1]
        exact g.2.2
    · exact key g hg
  refine ⟨hgen, fun V _ _ _ x r hr hrx => ?_⟩
  -- the case of a basis vector whose line is mapped to itself
  have main : ∀ k ∈ J, ∀ i ∈ J, i ≠ k → r ∈ partOn C J k →
      ∃ τ : Perm V, Tour (reflOn C J) ⊤ (Set.univ : Set V) τ ∧ τ x = r • x := by
    intro k hk i hi hik hrk
    obtain ⟨h1, h2⟩ := partOn_full.{v} hk (hih k hk)
    refine tour_of_parts reflOn_one reflOn_inv reflOn_conj (H := partOn C J k) (M := lineOn C J k)
      (fun h hh => hh.1) (fun h => ?_) (fun m hm h hh => ?_) (fun s hs hsM => Or.inl ⟨hsM, ?_⟩) h1
      (h2 V) (fun g hg => partOn_coset hk g hg) hr hrk hrx
    · have h3 : (⟨twist i k 1, twist_on hik hi hk⟩ : monoOn C J) ∈ lineOn C J k :=
        h ▸ Subgroup.mem_top _
      have h4 : swap i k k = k := h3
      rw [swap_apply_right] at h4
      exact hik h4
    · have h3 : (m : Mono A ι).perm k = k := hm
      refine ⟨mul_mem (mul_mem hm hh.1) (inv_mem hm), ?_⟩
      have h4 := conj_coef (m : Mono A ι) (h : Mono A ι) k
      rw [h3, hh.1, mul_comm ((h : Mono A ι).coef k), inv_mul_cancel_left] at h4
      show ((m : Mono A ι) * (h : Mono A ι) * (m : Mono A ι)⁻¹).coef k ∈ C
      rw [h4]; exact hh.2
    · rcases id hs with ⟨h2, a, h3, h4⟩ | ⟨a, b, hab, h2, h3, h4⟩
      · by_cases h : k = a
        · rw [h]; exact h3
        · rw [h4 k h]; exact C.one_mem
      · have h5 : swap a b k = k := by rw [← h2]; exact hsM
        rw [h4 k]
        · exact C.one_mem
        · rintro rfl; rw [swap_apply_left] at h5; exact hab h5.symm
        · rintro rfl; rw [swap_apply_right] at h5; exact hab h5
  rcases id hr with ⟨h1, i, h2, h3⟩ | ⟨i, j, hij, h1, h2, h3⟩
  · have hi : i ∈ J := by
      by_contra hi
      apply hrx
      have : r = 1 := by
        apply Subtype.ext
        refine Mono.ext (funext fun m => ?_) h1
        by_cases hm : m = i
        · rw [hm]; exact (r.2.1 i hi).1
        · exact h3 m hm
      rw [this, one_smul]
    by_cases hJ : ∃ k ∈ J, k ≠ i
    · obtain ⟨k, hk, hki⟩ := hJ
      exact main i hi k hk hki ⟨by rw [h1]; rfl, h2⟩
    · -- a single basis vector: every element is a reflection
      push Not at hJ
      have hall : ∀ g : monoOn C J, g ∈ reflOn C J := by
        intro g
        have h4 : ∀ k, k ≠ i → (g : Mono A ι).coef k = 1 ∧ (g : Mono A ι).perm k = k :=
          fun k hk => g.2.1 k fun h => hk (hJ k h)
        refine Or.inl ⟨Perm.ext fun k => ?_, i, ?_, fun k hk => (h4 k hk).1⟩
        · by_cases hk : k = i
          · rw [hk]
            by_contra hc
            exact hc ((g : Mono A ι).perm.injective (h4 _ hc).2)
          · exact (h4 k hk).2
        · rw [← det_single fun k hk => (h4 k hk).1]; exact g.2.2
      have := EdgeFull.of_subset (V := V) (K := ⊤) reflOn_one (fun k _ => hall k) x r hr trivial hrx
      rwa [orbit_top_eq] at this
  · have hi : i ∈ J := by
      by_contra hi
      have := (r.2.1 i hi).2
      rw [h1, swap_apply_left] at this
      exact hij this.symm
    have hj : j ∈ J := by
      by_contra hj
      have := (r.2.1 j hj).2
      rw [h1, swap_apply_right] at this
      exact hij this
    by_cases hJ : ∃ k ∈ J, k ≠ i ∧ k ≠ j
    · obtain ⟨k, hk, hki, hkj⟩ := hJ
      exact main k hk i hi (Ne.symm hki) ⟨by rw [h1, swap_apply_of_ne_of_ne hki hkj], by
        rw [h3 k hki hkj]; exact C.one_mem⟩
    · push Not at hJ
      exact tour_of_two hij hi (fun k hk => or_iff_not_imp_left.2 (hJ k hk)) hr (by
        rw [h1]; exact fun h => hij (swap_eq_one_iff.1 h)) hrx

/-- The group of all monomial maps with product of coefficients in `C`. -/
def monoGroup (C : Subgroup A) : Subgroup (Mono A ι) := C.comap det

/-- The reflections in `monoGroup C`. -/
def monoReflections (C : Subgroup A) : Set (monoGroup (ι := ι) C) :=
  {s | (s : Mono A ι) ∈ monoRefl C}

/-- **Theorem 16.** Every edge is on a tour, for every transitive action of `monoGroup C`; and
`monoGroup C` is generated by reflections. -/
theorem mono_allEdges [Nonempty ι] (C : Subgroup A) :
    Subgroup.closure (monoReflections (ι := ι) C) = ⊤ ∧
      ∀ (V : Type v) [MulAction (monoGroup (ι := ι) C) V] [Finite V]
        [MulAction.IsPretransitive (monoGroup (ι := ι) C) V],
          AllEdges (monoReflections (ι := ι) C) V := by
  have h : ∀ K : Subgroup (Mono A ι), monoOn C Finset.univ = K →
      Subgroup.closure {s : K | (s : Mono A ι) ∈ monoRefl (ι := ι) C} = ⊤ ∧
        ∀ (V : Type v) [MulAction K V] [Finite V] [MulAction.IsPretransitive K V],
          AllEdges {s : K | (s : Mono A ι) ∈ monoRefl (ι := ι) C} V := by
    rintro _ rfl
    exact mono_good Finset.univ
  exact h _ (Subgroup.ext fun g => ⟨fun h => h.2, fun h => ⟨fun i hi => absurd (Finset.mem_univ i) hi, h⟩⟩)

/-- **Monomial groups.** The group of all monomial maps with coefficients in the commutative group `A`
and product of coefficients in `C` acts transitively on the vertices of a finite graph with at least
three vertices, and each reflection in it moves each vertex to a neighbour or fixes it. Every edge from
`x` to `r • x` with `r` a reflection is on a Hamilton cycle. -/
theorem monomial_cycle_through_edge [Nonempty ι] (C : Subgroup A) {X : Type v} [Fintype X]
    [DecidableEq X] [MulAction (monoGroup (ι := ι) C) X]
    [MulAction.IsPretransitive (monoGroup (ι := ι) C) X] (h3 : 3 ≤ Fintype.card X)
    {Γ : SimpleGraph X} (hadj : ∀ s ∈ monoReflections (ι := ι) C, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x))
    {r : monoGroup (ι := ι) C} (hr : r ∈ monoReflections C) {x : X} (hrx : r • x ≠ x) :
    ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges :=
  ((mono_allEdges C).2 X).cycle h3 hadj hr hrx

/-- The graph is Hamiltonian. -/
theorem isHamiltonian_of_monomial [Nonempty ι] (C : Subgroup A) {X : Type v} [Fintype X]
    [DecidableEq X] [MulAction (monoGroup (ι := ι) C) X]
    [MulAction.IsPretransitive (monoGroup (ι := ι) C) X] (h3 : 3 ≤ Fintype.card X)
    {Γ : SimpleGraph X}
    (hadj : ∀ s ∈ monoReflections (ι := ι) C, ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) :
    Γ.IsHamiltonian := by
  obtain ⟨h1, h2⟩ := mono_allEdges.{v} (ι := ι) C
  refine (h2 X).isHamiltonian h3 hadj ?_
  by_contra hc
  push Not at hc
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card X)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (monoGroup (ι := ι) C) x y
  have hle : Subgroup.closure (monoReflections (ι := ι) C) ≤ MulAction.stabilizer _ x :=
    (Subgroup.closure_le _).2 fun s hs => hc s hs x
  exact hxy (hle (h1 ▸ Subgroup.mem_top g)).symm

end Shifts

#print axioms Shifts.monomial_cycle_through_edge
#print axioms Shifts.isHamiltonian_of_monomial
