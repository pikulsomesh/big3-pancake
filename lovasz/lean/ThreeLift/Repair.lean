import ThreeLift.Twist

/-! Repairing merged bags one or two at a time (`THREE_ORDERS.md`, section 7). `Y'` lies over `Y` and its
functions are multiplied by `c ≠ 1` under the symmetry `ζ`. A bag is good if all these functions vanish on it. A hexagon
with one point in a good bag and two points in untouched bad bags can be switched so that these become good. -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

/-- **Two cuts.** `A` is closed under two involutions `τ`, `p`, and the sign `σ` alternates along both. A function
`D` is constant on the pairs of `τ` in `A`, and on the pairs of `p` in `A` except at two pairs, where the sign
is `1` at `u` and `-1` at `w`. If `D` is constant as soon as there is no exception, then `u` and `w` have the same value, and
so have their partners. -/
lemma arcs {E M : Type*} [Fintype E] [DecidableEq E] {A : Finset E} {τ p : E → E} (h1 : ∀ x ∈ A, τ x ∈ A)
    (h2 : ∀ x, τ (τ x) = x) (h3 : ∀ x, τ x ≠ x) (hp : ∀ x ∈ A, p x ∈ A) (p2 : ∀ x, p (p x) = x) (p3 : ∀ x, p x ≠ x)
    {σ : E → ℚ} (sτ : ∀ x ∈ A, σ (τ x) = - σ x) (sp : ∀ x ∈ A, σ (p x) = - σ x) {u w : E} (hu : u ∈ A) (hw : w ∈ A)
    (su : σ u = 1) (sw : σ w = -1) (hne : w ≠ p u) {D : E → M} (Dτ : ∀ x ∈ A, D (τ x) = D x)
    (Dp : ∀ x ∈ A, x ≠ u → x ≠ p u → x ≠ w → x ≠ p w → D (p x) = D x)
    (hc : (∀ x ∈ A, D (p x) = D x) → ∀ x ∈ A, ∀ y ∈ A, D x = D y) : D w = D u ∧ D (p w) = D (p u) := by
  have n1 : w ≠ u := fun h => by rw [h, su] at sw; norm_num at sw
  have key : ∀ m : M, (if D u = m then (1 : ℚ) else 0) - (if D (p u) = m then 1 else 0) -
      (if D w = m then 1 else 0) + (if D (p w) = m then 1 else 0) = 0 := by
    intro m
    let F : E → ℚ := fun x => if D x = m then σ x else 0
    have e1 : ∑ x ∈ A, F x = 0 := by
      refine sum_involution (fun x _ => τ x) (fun x hx => ?_) (fun x _ _ => h3 x) (fun x hx => h1 x hx) fun x _ => h2 x
      simp only [F, Dτ x hx, sτ x hx]
      split_ifs <;> ring
    let Z : Finset E := {u, p u, w, p w}
    have hZA : Z ⊆ A := by
      intro x hx
      simp only [Z, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hu, hp _ hu, hw, hp _ hw]
    have e2 : ∑ x ∈ A \ Z, F x = 0 := by
      refine sum_involution (fun x _ => p x) (fun x hx => ?_) (fun x _ _ => p3 x) (fun x hx => ?_) fun x _ => p2 x
      · obtain ⟨k1, k2⟩ := mem_sdiff.1 hx
        simp only [Z, mem_insert, mem_singleton, not_or] at k2
        simp only [F, Dp x k1 k2.1 k2.2.1 k2.2.2.1 k2.2.2.2, sp x k1]
        split_ifs <;> ring
      · obtain ⟨k1, k2⟩ := mem_sdiff.1 hx
        refine mem_sdiff.2 ⟨hp x k1, fun h => k2 ?_⟩
        simp only [Z, mem_insert, mem_singleton] at h ⊢
        rcases h with h | h | h | h
        · right; left; rw [← h, p2]
        · left; rw [← p2 x, h, p2]
        · right; right; right; rw [← h, p2]
        · right; right; left; rw [← p2 x, h, p2]
    rw [← sum_sdiff hZA, e2, zero_add] at e1
    have a1 : u ∉ ({p u, w, p w} : Finset E) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(p3 u).symm, n1.symm, fun h => hne (by rw [h, p2])⟩
    have a2 : p u ∉ ({w, p w} : Finset E) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne.symm, fun h => n1 (by rw [← p2 w, ← h, p2])⟩
    have a3 : w ∉ ({p w} : Finset E) := by
      simp only [mem_singleton]; exact (p3 w).symm
    rw [show Z = insert u (insert (p u) (insert w {p w})) from rfl, sum_insert a1, sum_insert a2, sum_insert a3,
      sum_singleton] at e1
    simp only [F, sp u hu, sp w hw, su, sw, neg_neg] at e1
    split_ifs at e1 ⊢ <;> linarith
  by_cases h : D w = D u
  · refine ⟨h, ?_⟩
    have := key (D (p u))
    rw [h] at this
    by_contra h4
    simp only [h4, ite_true, ite_false] at this
    split_ifs at this <;> linarith
  · exfalso
    have k1 := key (D u)
    have k2 := key (D w)
    have k3 : D (p u) = D u := by
      by_contra h4
      simp only [h, h4, ite_true, ite_false] at k1
      split_ifs at k1 <;> linarith
    have k4 : D (p w) = D w := by
      by_contra h4
      have h5 : ¬ D u = D w := fun h6 => h h6.symm
      simp only [k3, h4, h5, ite_true, ite_false] at k2
      linarith
    refine h (hc (fun x hx => ?_) w hw u hu)
    by_cases c1 : x = u
    · rw [c1, k3]
    by_cases c2 : x = p u
    · rw [c2, p2, k3]
    by_cases c3 : x = w
    · rw [c3, k4]
    by_cases c4 : x = p w
    · rw [c4, p2, k4]
    exact Dp x hx c1 c2 c3 c4

namespace Sys

variable {E E' V : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] {Y : Sys E} {Y' : Sys E'}
  {P : E → Prop} {bag : E → V} {F : Type*} [Field F]

/-- The function satisfies all conditions of `Tw` over the bags of `S`. -/
structure Lw (Y' : Sys E') (π : E' → E) (ζ : E' → E') (P : E → Prop) (bag : E → V) (st : E → Fin 3) (c : F)
    (S : Set V) (f : E' → F) : Prop where
  lk : ∀ x, f (Y'.τ x) = f x
  pr : ∀ x, bag (π x) ∈ S → f (Y'.pair (fun x => st (π x)) x) = f x
  tw : ∀ x, f (ζ x) = c * f x
  out : ∀ x, P (π x) → f x = 0

/-- The bags of `S` are good for the state `st`. -/
def Good (Y' : Sys E') (π : E' → E) (ζ : E' → E') (P : E → Prop) (bag : E → V) (st : E → Fin 3) (c : F)
    (S : Set V) : Prop :=
  ∀ f : E' → F, Lw Y' π ζ P bag st c S f → ∀ x, bag (π x) ∈ S → f x = 0

section
variable {π : E' → E} {ζ : E' → E'} {c : F} {st : E → Fin 3} {S : Set V}

lemma Lw.iter {f : E' → F} (hf : Lw Y' π ζ P bag st c S f) (j : ℕ) (x : E') : f (ζ^[j] x) = c ^ j * f x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', hf.tw, ih, pow_succ]; ring

lemma Lw.mono {T : Set V} {f : E' → F} (h : T ⊆ S) (hf : Lw Y' π ζ P bag st c S f) : Lw Y' π ζ P bag st c T f :=
  ⟨hf.lk, fun x hx => hf.pr x (h hx), hf.tw, hf.out⟩

lemma Tw.lw {f : E' → F} (hf : Tw Y' π ζ P st c f) : Lw Y' π ζ P bag st c S f :=
  ⟨hf.lk, fun x _ => hf.pr x, hf.tw, hf.out⟩

lemma Good.union {T : Set V} (h1 : Good Y' π ζ P bag st c S) (h2 : Good Y' π ζ P bag st c T) :
    Good Y' π ζ P bag st c (S ∪ T) := fun f hf x hx => by
  rcases hx with hx | hx
  exacts [h1 f (hf.mono Set.subset_union_left) x hx, h2 f (hf.mono Set.subset_union_right) x hx]

variable (O : Over Y' Y π ζ) (B : Y.Bags P bag)
include O B

/-- A solution over `S` can be continued by zero. -/
lemma Lw.cutoff (hs : Y.Inv st) (h2 : Y.Sup bag st S) {f : E' → F} (hf : Lw Y' π ζ P bag st c S f) :
    Tw Y' π ζ P st c fun x => if bag (π x) ∈ S then f x else 0 where
  lk x := by simp only [O.πτ, B.bτ, hf.lk]
  pr x := by
    by_cases h : bag (π x) ∈ S
    · have h3 : bag (π (Y'.pair (fun x => st (π x)) x)) ∈ S := by rw [O.pair]; exact B.pair_in hs h2 h
      simp only [h, h3, ite_true, hf.pr x h]
    · have h3 : bag (π (Y'.pair (fun x => st (π x)) x)) ∉ S := fun h3 => h (by
        rw [O.pair] at h3
        have := B.pair_in hs h2 h3
        rwa [pair_pair hs] at this)
      simp only [h, h3, ite_false]
  tw x := by
    simp only [O.πζ, hf.tw]
    split_ifs
    exacts [rfl, (mul_zero c).symm]
  out x hx := by simp only [hf.out x hx, ite_self]

/-- The quotient of two solutions is a function on `Y`. -/
lemma descend (hc : c ≠ 0) {f f₀ : E' → F} (hf : ∀ x, f (ζ x) = c * f x) (hf₀ : ∀ x, f₀ (ζ x) = c * f₀ x) :
    ∃ D : E → F, ∀ x, D (π x) = f x / f₀ x := by
  have it : ∀ {g : E' → F}, (∀ x, g (ζ x) = c * g x) → ∀ (j : ℕ) x, g (ζ^[j] x) = c ^ j * g x := fun {g} hg j x => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hg, ih, pow_succ]; ring
  refine ⟨fun y => f (Function.surjInv O.surj y) / f₀ (Function.surjInv O.surj y), fun x => ?_⟩
  obtain ⟨j, hj⟩ := O.fib x (Function.surjInv O.surj (π x)) (Function.surjInv_eq O.surj (π x)).symm
  change f (Function.surjInv O.surj (π x)) / f₀ (Function.surjInv O.surj (π x)) = _
  rw [hj, it hf, it hf₀, mul_div_mul_left _ _ (pow_ne_zero j hc)]

/-- On an untouched bag a solution that is not zero has no zero. -/
lemma Lw.nowhere {v : V} (hv : ∀ x : E', bag (π x) = v → Y'.pair (fun x => st (π x)) x = Y'.b x) {f : E' → F}
    (hf : Lw Y' π ζ P bag st c {v} f) {x₀ : E'} (h0 : f x₀ ≠ 0) (hb : bag (π x₀) = v) {x : E'} (hx : ¬ P (π x))
    (hxb : bag (π x) = v) : f x ≠ 0 := by
  have hp : ∀ x, bag (π x) = v → f (Y'.b x) = f x := fun x hx => by rw [← hv x hx]; exact hf.pr x hx
  have hbb : ∀ x, bag (π (Y'.b x)) = bag (π x) := fun x => by rw [O.πb, B.bb]
  have h2 := B.const (fun y => if ∃ x, π x = y ∧ bag (π x) = v ∧ f x ≠ 0 then 1 else 0) (fun y => ?_) (fun y => ?_)
    (π x₀) (π x) (fun h => h0 (hf.out _ h)) hx (hb.trans hxb.symm)
  · have h3 : ∃ x, π x = π x₀ ∧ bag (π x) = v ∧ f x ≠ 0 := ⟨x₀, rfl, hb, h0⟩
    simp only [h3, ite_true] at h2
    by_cases h4 : ∃ x', π x' = π x ∧ bag (π x') = v ∧ f x' ≠ 0
    · obtain ⟨x', h5, -, h6⟩ := h4
      obtain ⟨j, rfl⟩ := O.fib x x' h5.symm
      rw [hf.iter] at h6
      exact right_ne_zero_of_mul h6
    · simp only [h4, ite_false] at h2; exact absurd h2 one_ne_zero
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨x, h3, h4, h5⟩
      exact ⟨Y'.τ x, by rw [O.πτ, h3, Y.ττ], by rwa [O.πτ, B.bτ], by rwa [hf.lk]⟩
    · rintro ⟨x, h3, h4, h5⟩
      exact ⟨Y'.τ x, by rw [O.πτ, h3], by rwa [O.πτ, B.bτ], by rwa [hf.lk]⟩
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨x, h3, h4, h5⟩
      exact ⟨Y'.b x, by rw [O.πb, h3, Y.bb], by rwa [hbb], by rwa [hp x h4]⟩
    · rintro ⟨x, h3, h4, h5⟩
      exact ⟨Y'.b x, by rw [O.πb, h3], by rwa [hbb], by rwa [hp x h4]⟩

/-- **A bad bag that is cut once.** If an untouched bag has a solution that is not zero, a solution with one
exception has no exception. -/
lemma cut_bad (hc : c ≠ 0) {v : V} {f₀ : E' → F} (hf₀ : Lw Y' π ζ P bag (fun _ => 2) c {v} f₀) {x₀ : E'} (h0 : f₀ x₀ ≠ 0)
    (hb : bag (π x₀) = v) {u : E} (hu : bag u = v) (hPu : ¬ P u) {f : E' → F} (fτ : ∀ x, f (Y'.τ x) = f x)
    (ft : ∀ x, f (ζ x) = c * f x) (fp : ∀ x, bag (π x) = v → π x ≠ u → π x ≠ Y.b u → f (Y'.b x) = f x) {x : E'}
    (hx : π x = u) : f (Y'.b x) = f x := by
  have h2 : ∀ x : E', Y'.pair (fun _ => 2) x = Y'.b x := fun x => pair_two rfl
  have hf₀b : ∀ x, bag (π x) = v → f₀ (Y'.b x) = f₀ x := fun x hx => by rw [← h2]; exact hf₀.pr x hx
  obtain ⟨D, hD⟩ := descend O B hc ft hf₀.tw
  have h3 := cut_ends (A := univ.filter fun y => bag y = v) (τ := Y.τ) (p := Y.b) (u := u) (f := D)
    (fun y hy => by simpa [B.bτ] using hy) Y.ττ Y.τ_ne (by simpa using hu) Y.bb Y.b_ne
    (fun y hy _ _ => by simpa [B.bb] using hy) (fun y _ => ?_) fun y hy n1 n2 => ?_
  · rw [← hx, ← O.πb, hD, hD, hf₀b x (by rw [hx]; exact hu)] at h3
    exact (div_left_inj' (hf₀.nowhere O B (fun x _ => h2 x) h0 hb (by rw [hx]; exact hPu) (by rw [hx]; exact hu))).1 h3
  · obtain ⟨y, rfl⟩ := O.surj y
    rw [← O.πτ, hD, hD, fτ, hf₀.lk]
  · obtain ⟨y, rfl⟩ := O.surj y
    have hy' : bag (π y) = v := by simpa using hy
    rw [← O.πb, hD, hD, fp y hy' n1 n2, hf₀b y hy']

/-- **A bad bag that is cut twice.** -/
lemma arcs_bad (hc : c ≠ 0) {v : V} {f₀ : E' → F} (hf₀ : Lw Y' π ζ P bag (fun _ => 2) c {v} f₀) {x₀ : E'} (h0 : f₀ x₀ ≠ 0)
    (hb : bag (π x₀) = v) (hPv : ∀ y, bag y = v → ¬ P y) {u w : E} (hu : bag u = v) (hw : bag w = v) (hne : w ≠ Y.b u)
    {σ : E → ℚ} (hσ : ∀ x, bag x = v → σ (Y.τ x) = - σ x ∧ σ (Y.b x) = - σ x) (su : σ u = 1) (sw : σ w = -1) :
    ∃ ρ : E' → E' → F, (∀ x y, π x = u → π y = w → ρ x y ≠ 0) ∧
      ∀ f : E' → F, (∀ x, f (Y'.τ x) = f x) → (∀ x, f (ζ x) = c * f x) →
      (∀ x, bag (π x) = v → π x ≠ u → π x ≠ Y.b u → π x ≠ w → π x ≠ Y.b w → f (Y'.b x) = f x) →
      ∀ x y, π x = u → π y = w → f y = ρ x y * f x ∧ f (Y'.b y) = ρ x y * f (Y'.b x) := by
  have h2 : ∀ x : E', Y'.pair (fun _ => 2) x = Y'.b x := fun x => pair_two rfl
  have hf₀b : ∀ x, bag (π x) = v → f₀ (Y'.b x) = f₀ x := fun x hx => by rw [← h2]; exact hf₀.pr x hx
  have hnz : ∀ x, bag (π x) = v → f₀ x ≠ 0 := fun x hx => hf₀.nowhere O B (fun x _ => h2 x) h0 hb (hPv _ hx) hx
  refine ⟨fun x y => f₀ y / f₀ x, fun x y hx hy => div_ne_zero (hnz y (by rw [hy]; exact hw))
    (hnz x (by rw [hx]; exact hu)), fun f fτ ft fp x y hx hy => ?_⟩
  obtain ⟨D, hD⟩ := descend O B hc ft hf₀.tw
  have hx' : bag (π x) = v := by rw [hx]; exact hu
  have hy' : bag (π y) = v := by rw [hy]; exact hw
  have h3 := arcs (A := univ.filter fun y => bag y = v) (τ := Y.τ) (p := Y.b) (σ := σ) (u := u) (w := w) (D := D)
    (fun y hy => by simpa [B.bτ] using hy) Y.ττ Y.τ_ne (fun y hy => by simpa [B.bb] using hy) Y.bb Y.b_ne
    (fun y hy => (hσ y (by simpa using hy)).1) (fun y hy => (hσ y (by simpa using hy)).2) (by simpa using hu)
    (by simpa using hw) su sw hne (fun y _ => ?_) (fun y hy n1 n2 n3 n4 => ?_) fun h y hy z hz => ?_
  · rw [← hx, ← hy, ← O.πb, ← O.πb, hD, hD, hD, hD, hf₀b x hx', hf₀b y hy'] at h3
    have n1 := hnz x hx'
    have n2 := hnz y hy'
    obtain ⟨k1, k2⟩ := h3
    rw [div_eq_div_iff n2 n1] at k1 k2
    constructor
    · field_simp; linear_combination k1
    · field_simp; linear_combination k2
  · obtain ⟨y, rfl⟩ := O.surj y
    rw [← O.πτ, hD, hD, fτ, hf₀.lk]
  · obtain ⟨y, rfl⟩ := O.surj y
    have hy' : bag (π y) = v := by simpa using hy
    rw [← O.πb, hD, hD, fp y hy' n1 n2 n3 n4, hf₀b y hy']
  · have hy' : bag y = v := by simpa using hy
    have hz' : bag z = v := by simpa using hz
    have h4 := B.const (fun x => if bag x = v ∧ D x = D z then 1 else 0) (fun x => ?_) (fun x => ?_) y z (hPv y hy')
      (hPv z hz') (hy'.trans hz'.symm)
    · simp only [hy', hz', true_and, and_self, ite_true] at h4
      by_contra h5
      simp only [h5, ite_false] at h4
      exact zero_ne_one h4
    · simp only [B.bτ]
      refine if_congr (and_congr_right fun hxv => ?_) rfl rfl
      obtain ⟨x, rfl⟩ := O.surj x
      rw [← O.πτ, hD, hD, fτ, hf₀.lk]
    · simp only [B.bb]
      refine if_congr (and_congr_right fun hxv => ?_) rfl rfl
      rw [h x (by simpa using hxv)]

omit O in
/-- Switching a hexagon adds its two other bags to the switched part. -/
lemma Bags.sup_upd (h2 : Y.Sup bag st S) {t : E} (ht : Y.Fr t) (h0 : bag t ∈ S) (i : Fin 3) :
    Y.Sup bag (Y.upd st t i) (S ∪ {bag (Y.α t), bag (Y.β t)}) := fun x hx h3 => by
  by_cases hxt : x ∈ Y.hex t
  · rcases Y.mem_hex.1 hxt with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h0
    · simp
    · simp
    · rw [B.bα ht]; simp
    · rw [B.bβ ht]; simp
    · rw [B.bb]; exact Or.inl h0
  · rw [upd_out hxt] at h3; exact Or.inl (h2 x hx h3)

/-- A solution on an untouched bag with a zero is zero on the bag. -/
lemma Lw.vanish {v : V} {f : E' → F} (fτ : ∀ x, f (Y'.τ x) = f x) (ft : ∀ x, f (ζ x) = c * f x)
    (fP : ∀ x, P (π x) → f x = 0) (fp : ∀ x, bag (π x) = v → f (Y'.b x) = f x) {y : E'} (hy : bag (π y) = v)
    (hPy : ¬ P (π y)) (h0 : f y = 0) {x : E'} (hx : bag (π x) = v) : f x = 0 := by
  by_contra h
  have h2 : ∀ x : E', Y'.pair (fun _ => 2) x = Y'.b x := fun x => pair_two rfl
  exact Lw.nowhere (st := fun _ => 2) O B (fun x _ => h2 x) ⟨fτ, fun x hx => by rw [h2]; exact fp x hx, ft, fP⟩ h hx
    hPy hy h0

section
variable (hs : Y.Inv st) (h2 : Y.Sup bag st S) {t : E} (ht : Y.Fr t) (h0 : bag t ∈ S) (ha : bag (Y.α t) ∉ S)
  (hb : bag (Y.β t) ∉ S)
include hs h2 ht h0 ha hb

/-- The hexagon is not switched yet. -/
lemma st_two : st t = 2 := by
  by_contra h3
  exact ha (h2 _ (Y.Frα _ ht) (by rwa [(hs _ ht).1]))

/-- The vertices of the hexagon over `S`. -/
lemma hex_S {x : E} (hx : x ∈ Y.hex t) (hxS : bag x ∈ S) : x = t ∨ x = Y.b t := by
  rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hxS ha
  · exact absurd hxS hb
  · exact absurd (B.bα ht ▸ hxS) ha
  · exact absurd (B.bβ ht ▸ hxS) hb
  · exact Or.inr rfl

/-- A function that solves the old state off the hexagon, and has the same value at two opposite vertices over `t`,
solves the old state over `S`. -/
lemma back {f : E' → F} (fτ : ∀ x, f (Y'.τ x) = f x) (ft : ∀ x, f (ζ x) = c * f x) (fP : ∀ x, P (π x) → f x = 0)
    (fp : ∀ x, bag (π x) ∈ S → π x ∉ Y.hex t → f (Y'.pair (fun x => st (π x)) x) = f x)
    (h3 : ∀ x, π x = t → f (Y'.b x) = f x) : Lw Y' π ζ P bag st c S f := by
  refine ⟨fτ, fun x hx => ?_, ft, fP⟩
  by_cases hxt : π x ∈ Y.hex t
  · have h4 : st (π x) = 2 := (hs.hex ht hxt).trans (st_two O B hs h2 ht h0 ha hb)
    have h5 : Y'.pair (fun x => st (π x)) x = Y'.b x := pair_two h4
    rw [h5]
    rcases hex_S O B hs h2 ht h0 ha hb hxt hx with h6 | h6
    · exact h3 x h6
    · have h7 := h3 (Y'.b x) (by rw [O.πb, h6, Y.bb])
      rw [Y'.bb] at h7; exact h7.symm
  · exact fp x hx hxt

/-- If a solution after the switch has the same value at two opposite vertices over `S`, it solves the old state
over `S`. -/
lemma Lw.back {i : Fin 3} {f : E' → F}
    (hf : Lw Y' π ζ P bag (Y.upd st t i) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f)
    (h3 : ∀ x, π x = t → f (Y'.b x) = f x) : Lw Y' π ζ P bag st c S f :=
  Sys.back O B hs h2 ht h0 ha hb hf.lk hf.tw hf.out
    (fun x hx hxt => by rw [← pair_upd_over (i := i) hxt]; exact hf.pr x (Or.inl hx)) h3

/-- The values of a solution on the switched hexagon. -/
lemma Lw.on_hex {i : Fin 3} {f : E' → F} (hf : Lw Y' π ζ P bag (Y.upd st t i) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f)
    {x : E'} (hx : π x ∈ Y.hex t) : (i = 0 → f (Y'.α x) = f x) ∧ (i = 1 → f (Y'.β x) = f x) := by
  have hF := (O.πF x).2 (hex_Fr ht hx)
  have hxS : bag (π x) ∈ S ∪ {bag (Y.α t), bag (Y.β t)} := by
    rcases Y.mem_hex.1 hx with h | h | h | h | h | h <;> rw [h]
    · exact Or.inl h0
    · simp
    · simp
    · rw [B.bα ht]; simp
    · rw [B.bβ ht]; simp
    · rw [B.bb]; exact Or.inl h0
  have h3 := hf.pr x hxS
  constructor
  · rintro rfl
    have h4 : Y'.pair (fun x => Y.upd st t 0 (π x)) x = Y'.α x := pair_zero hF (upd_in hx)
    rwa [h4] at h3
  · rintro rfl
    have h4 : Y'.pair (fun x => Y.upd st t 1 (π x)) x = Y'.β x := pair_one hF (upd_in hx)
    rwa [h4] at h3

/-- Off the hexagon a solution after the switch is constant on the pairs `b` over the two new bags. -/
lemma Lw.new {i : Fin 3} {f : E' → F} (hf : Lw Y' π ζ P bag (Y.upd st t i) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f)
    {x : E'} (hx : bag (π x) = bag (Y.α t) ∨ bag (π x) = bag (Y.β t)) (hxt : π x ∉ Y.hex t) :
    f (Y'.b x) = f x := by
  have hxS : bag (π x) ∉ S := by rcases hx with h | h <;> rw [h] <;> assumption
  have h3 := hf.pr x (Or.inr hx)
  rwa [pair_upd_over hxt, O.pair_b h2 hxS] at h3

/-- If a solution after the switch is zero on the hexagon, and the old state is good, it is zero. -/
lemma Lw.zero_of_hex {i : Fin 3} (hG : Good Y' π ζ P bag st c S) {f : E' → F}
    (hf : Lw Y' π ζ P bag (Y.upd st t i) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f)
    (h3 : ∀ x, π x ∈ Y.hex t → f x = 0) {x : E'} (hx : bag (π x) ∈ S ∪ {bag (Y.α t), bag (Y.β t)}) : f x = 0 := by
  have mα := hex_α ht (Y.self_mem t)
  have mβ := hex_β ht (Y.self_mem t)
  have hbh : ∀ y, π y ∈ Y.hex t → π (Y'.b y) ∈ Y.hex t := fun y hy => by
    rw [O.πb, Y.b_eq _ (hex_Fr ht hy)]; exact hex_α ht (hex_β ht (hex_α ht hy))
  have hnew : ∀ y, bag (π y) = bag (Y.α t) ∨ bag (π y) = bag (Y.β t) → f (Y'.b y) = f y := fun y hy => by
    by_cases hyt : π y ∈ Y.hex t
    · rw [h3 y hyt, h3 _ (hbh y hyt)]
    · exact hf.new O B hs h2 ht h0 ha hb hy hyt
  rcases hx with hx | hx
  · refine hG f (hf.back O B hs h2 ht h0 ha hb fun y hy => ?_) x hx
    rw [h3 y (by rw [hy]; exact Y.self_mem t), h3 _ (hbh y (by rw [hy]; exact Y.self_mem t))]
  · rcases hx with hx | hx
    · obtain ⟨y, hy⟩ := O.surj (Y.α t)
      exact Lw.vanish O B hf.lk hf.tw hf.out (fun z hz => hnew z (Or.inl hz)) (y := y) (by rw [hy])
        (by rw [hy]; exact B.PF _ (Y.Frα _ ht)) (h3 y (by rw [hy]; exact mα)) hx
    · obtain ⟨y, hy⟩ := O.surj (Y.β t)
      exact Lw.vanish O B hf.lk hf.tw hf.out (fun z hz => hnew z (Or.inr hz)) (y := y) (by rw [hy])
        (by rw [hy]; exact B.PF _ (Y.Frβ _ ht)) (h3 y (by rw [hy]; exact mβ)) hx

/-- The values on the hexagon are determined by the values over `t`. -/
lemma hex_zero_of {f : E' → F} (h3 : ∀ x, π x = t → f x = 0 ∧ f (Y'.α x) = 0 ∧ f (Y'.β x) = 0 ∧
    f (Y'.α (Y'.β x)) = 0 ∧ f (Y'.β (Y'.α x)) = 0 ∧ f (Y'.b x) = 0) {x : E'} (hx : π x ∈ Y.hex t) : f x = 0 := by
  have hα := Y.Frα _ ht
  have hβ := Y.Frβ _ ht
  have hxF := (O.πF x).2 (hex_Fr ht hx)
  rcases Y.mem_hex.1 hx with h4 | h4 | h4 | h4 | h4 | h4
  · exact (h3 x h4).1
  · have h5 := (h3 (Y'.α x) (by rw [O.πα, h4, Y.αα _ ht])).2.1
    rwa [Y'.αα _ hxF] at h5
  · have h5 := (h3 (Y'.β x) (by rw [O.πβ, h4, Y.ββ _ ht])).2.2.1
    rwa [Y'.ββ _ hxF] at h5
  · have h5 := (h3 (Y'.β (Y'.α x)) (by rw [O.πβ, O.πα, h4, Y.αα _ hβ, Y.ββ _ ht])).2.2.2.1
    rwa [Y'.ββ _ (Y'.Frα _ hxF), Y'.αα _ hxF] at h5
  · have h5 := (h3 (Y'.α (Y'.β x)) (by rw [O.πα, O.πβ, h4, Y.ββ _ hα, Y.αα _ ht])).2.2.2.2.1
    rwa [Y'.αα _ (Y'.Frβ _ hxF), Y'.ββ _ hxF] at h5
  · have h5 := (h3 (Y'.b x) (by rw [O.πb, h4, Y.bb])).2.2.2.2.2
    rwa [Y'.bb] at h5

/-- **Two bad bags at once.** -/
theorem repair_two (hc : c ≠ 0) (hG : Good Y' π ζ P bag st c S) (hab : bag (Y.β t) ≠ bag (Y.α t))
    (hv : ¬ Good Y' π ζ P bag (fun _ => 2) c {bag (Y.α t)}) (hw : ¬ Good Y' π ζ P bag (fun _ => 2) c {bag (Y.β t)}) :
    Good Y' π ζ P bag (Y.upd st t 0) c (S ∪ {bag (Y.α t), bag (Y.β t)}) := by
  intro f hf
  have hα := Y.Frα _ ht
  have hβ := Y.Frβ _ ht
  have mα := hex_α ht (Y.self_mem t)
  have mβ := hex_β ht (Y.self_mem t)
  have mb : Y.b t ∈ Y.hex t := by rw [Y.b_eq _ ht]; exact hex_α ht (hex_β ht mα)
  have hbα := B.bα ht
  have hbβ := B.bβ ht
  simp only [Good, not_forall] at hv hw
  obtain ⟨f₁, hf₁, x₁, hb₁, n₁⟩ := hv
  obtain ⟨f₂, hf₂, x₂, hb₂, n₂⟩ := hw
  have c1 : ∀ x, π x = Y.α t → f (Y'.b x) = f x := fun x hx =>
    cut_bad O B hc hf₁ n₁ hb₁ rfl (B.PF _ hα) hf.lk hf.tw (fun y hy k1 k2 => by
      refine hf.new O B hs h2 ht h0 ha hb (Or.inl hy) fun hyt => ?_
      rcases Y.mem_hex.1 hyt with h | h | h | h | h | h
      · rw [h] at hy; exact ha (hy ▸ h0)
      · exact k1 h
      · rw [h] at hy; exact hab hy
      · exact k2 (by rw [h, Sys.bα ht])
      · rw [h, hbβ] at hy; exact hab hy
      · rw [h, B.bb] at hy; exact ha (hy ▸ h0)) hx
  have c2 : ∀ x, π x = Y.β t → f (Y'.b x) = f x := fun x hx =>
    cut_bad O B hc hf₂ n₂ hb₂ rfl (B.PF _ hβ) hf.lk hf.tw (fun y hy k1 k2 => by
      refine hf.new O B hs h2 ht h0 ha hb (Or.inr hy) fun hyt => ?_
      rcases Y.mem_hex.1 hyt with h | h | h | h | h | h
      · rw [h] at hy; exact hb (hy ▸ h0)
      · rw [h] at hy; exact hab hy.symm
      · exact k1 h
      · rw [h, hbα] at hy; exact hab hy.symm
      · exact k2 (by rw [h, Sys.bβ ht])
      · rw [h, B.bb] at hy; exact hb (hy ▸ h0)) hx
  have hp : ∀ x, π x ∈ Y.hex t → f (Y'.α x) = f x := fun x hx => (hf.on_hex O B hs h2 ht h0 ha hb hx).1 rfl
  have vals : ∀ x, π x = t → f (Y'.α x) = f x ∧ f (Y'.α (Y'.β x)) = f x ∧ f (Y'.β x) = f x ∧
      f (Y'.β (Y'.α x)) = f x ∧ f (Y'.b x) = f x := by
    intro x hx
    have hF := (O.πF x).2 (hx ▸ ht)
    have e1 := hp x (hx ▸ Y.self_mem t)
    have e2 := hp (Y'.β x) (by rw [O.πβ, hx]; exact mβ)
    have e3 := hp (Y'.b x) (by rw [O.πb, hx]; exact mb)
    rw [Sys.αb hF] at e3
    have e4 := c1 (Y'.α x) (by rw [O.πα, hx])
    have e5 := c2 (Y'.β x) (by rw [O.πβ, hx])
    rw [Sys.bα hF] at e4
    rw [Sys.bβ hF] at e5
    have k4 := e4.trans e1
    have k5 := e2.symm.trans k4
    have k2 := e5.trans k5
    exact ⟨e1, k4, k5, k2, e3.symm.trans k2⟩
  have hz : ∀ x, π x = t → f x = 0 := fun x hx =>
    hG f (hf.back O B hs h2 ht h0 ha hb fun y hy => (vals y hy).2.2.2.2) x (by rw [hx]; exact h0)
  refine fun x hx => hf.zero_of_hex O B hs h2 ht h0 ha hb hG (fun y hy => ?_) hx
  refine hex_zero_of O B hs h2 ht h0 ha hb (fun z hz' => ?_) hy
  obtain ⟨e1, e2, e3, e4, e5⟩ := vals z hz'
  have := hz z hz'
  rw [this] at e1 e2 e3 e4 e5
  exact ⟨this, e1, e3, e2, e4, e5⟩

/-- **A bad bag with two points on the hexagon.** One of the two states of the hexagon works. -/
theorem repair_one [CharP F 2] (hc : c ≠ 0) (hG : Good Y' π ζ P bag st c S) (hP : ∀ y, P y → bag y ∈ S)
    (hab : bag (Y.β t) = bag (Y.α t)) (hv : ¬ Good Y' π ζ P bag (fun _ => 2) c {bag (Y.α t)}) {σ : E → ℚ}
    (hσ : ∀ x, bag x = bag (Y.α t) → σ (Y.τ x) = - σ x ∧ σ (Y.b x) = - σ x) (s1 : σ (Y.α t) = 1)
    (s2 : σ (Y.β t) = -1) :
    ∃ i : Fin 3, Good Y' π ζ P bag (Y.upd st t i) c (S ∪ {bag (Y.α t), bag (Y.β t)}) := by
  have h20 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hα := Y.Frα _ ht
  have hβ := Y.Frβ _ ht
  have mα := hex_α ht (Y.self_mem t)
  have mβ := hex_β ht (Y.self_mem t)
  have mb : Y.b t ∈ Y.hex t := by rw [Y.b_eq _ ht]; exact hex_α ht (hex_β ht mα)
  have hv' := hv
  simp only [Good, not_forall] at hv'
  obtain ⟨f₀, hf₀, x₀, hb₀, n₀⟩ := hv'
  obtain ⟨ρ, hρ0, hρ⟩ := arcs_bad O B hc hf₀ n₀ hb₀ (fun y hy hPy => ha (hy ▸ hP y hPy)) rfl hab
    (fun h => by rw [Sys.bα ht] at h; exact Y.α_ne _ hβ h.symm) hσ s1 s2
  -- the two new values are determined by the two old ones
  have arc : ∀ {i : Fin 3} {f : E' → F}, Lw Y' π ζ P bag (Y.upd st t i) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f →
      ∀ x, π x = t → f (Y'.β x) = ρ (Y'.α x) (Y'.β x) * f (Y'.α x) ∧
        f (Y'.β (Y'.α x)) = ρ (Y'.α x) (Y'.β x) * f (Y'.α (Y'.β x)) := by
    intro i f hf x hx
    have hF := (O.πF x).2 (hx ▸ ht)
    have := hρ f hf.lk hf.tw (fun y hy k1 k2 k3 k4 => by
      refine hf.new O B hs h2 ht h0 ha hb (Or.inl hy) fun hyt => ?_
      rcases Y.mem_hex.1 hyt with h | h | h | h | h | h
      · rw [h] at hy; exact ha (hy ▸ h0)
      · exact k1 h
      · exact k3 h
      · exact k2 (by rw [h, Sys.bα ht])
      · exact k4 (by rw [h, Sys.bβ ht])
      · rw [h, B.bb] at hy; exact ha (hy ▸ h0)) (Y'.α x) (Y'.β x) (by rw [O.πα, hx]) (by rw [O.πβ, hx])
    rwa [Sys.bα hF, Sys.bβ hF] at this
  have hit : ∀ (j : ℕ) x, Y'.b (ζ^[j] x) = ζ^[j] (Y'.b x) := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← O.ζb, ih]
  -- the two states
  have valA : ∀ {f : E' → F}, Lw Y' π ζ P bag (Y.upd st t 0) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f →
      ∀ x, π x = t → f (Y'.α x) = f x ∧ f (Y'.α (Y'.β x)) = f (Y'.β x) ∧ f (Y'.β (Y'.α x)) = f (Y'.b x) ∧
        f (Y'.b x) = ρ (Y'.α x) (Y'.β x) * (ρ (Y'.α x) (Y'.β x) * f x) := by
    intro f hf x hx
    have hF := (O.πF x).2 (hx ▸ ht)
    have hp : ∀ x, π x ∈ Y.hex t → f (Y'.α x) = f x := fun x hx => (hf.on_hex O B hs h2 ht h0 ha hb hx).1 rfl
    have e1 := hp x (hx ▸ Y.self_mem t)
    have e2 := hp (Y'.β x) (by rw [O.πβ, hx]; exact mβ)
    have e3 := hp (Y'.b x) (by rw [O.πb, hx]; exact mb)
    rw [Sys.αb hF] at e3
    obtain ⟨a1, a2⟩ := arc hf x hx
    refine ⟨e1, e2, e3, ?_⟩
    rw [← e3, a2, e2, a1, e1]
  have valB : ∀ {f : E' → F}, Lw Y' π ζ P bag (Y.upd st t 1) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f →
      ∀ x, π x = t → f (Y'.β x) = f x ∧ f (Y'.β (Y'.α x)) = f (Y'.α x) ∧ f (Y'.α (Y'.β x)) = f (Y'.b x) ∧
        f x = ρ (Y'.α x) (Y'.β x) * (ρ (Y'.α x) (Y'.β x) * f (Y'.b x)) := by
    intro f hf x hx
    have hF := (O.πF x).2 (hx ▸ ht)
    have hp : ∀ x, π x ∈ Y.hex t → f (Y'.β x) = f x := fun x hx => (hf.on_hex O B hs h2 ht h0 ha hb hx).2 rfl
    have e1 := hp x (hx ▸ Y.self_mem t)
    have e2 := hp (Y'.α x) (by rw [O.πα, hx]; exact mα)
    have e3 := hp (Y'.b x) (by rw [O.πb, hx]; exact mb)
    rw [Sys.βb hF] at e3
    obtain ⟨a1, a2⟩ := arc hf x hx
    refine ⟨e1, e2, e3, ?_⟩
    rw [← e3, ← a2, e2, ← a1, e1]
  -- a solution that is zero over `t` is zero
  have zA : ∀ {f : E' → F}, Lw Y' π ζ P bag (Y.upd st t 0) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f →
      (∀ x, π x = t → f (Y'.b x) = f x) → ∀ x, bag (π x) ∈ S ∪ {bag (Y.α t), bag (Y.β t)} → f x = 0 := by
    intro f hf h3 x hx
    have hz : ∀ y, π y = t → f y = 0 := fun y hy =>
      hG f (hf.back O B hs h2 ht h0 ha hb h3) y (by rw [hy]; exact h0)
    refine hf.zero_of_hex O B hs h2 ht h0 ha hb hG (fun y hy => ?_) hx
    refine hex_zero_of O B hs h2 ht h0 ha hb (fun z hz' => ?_) hy
    obtain ⟨e1, e2, e3, -⟩ := valA hf z hz'
    have a1 := (arc hf z hz').1
    have e0 := hz z hz'
    have e5 := h3 z hz'
    rw [e0] at e1 e5
    rw [e1, mul_zero] at a1
    exact ⟨e0, e1, a1, e2.trans a1, e3.trans e5, e5⟩
  have zB : ∀ {f : E' → F}, Lw Y' π ζ P bag (Y.upd st t 1) c (S ∪ {bag (Y.α t), bag (Y.β t)}) f →
      (∀ x, π x = t → f (Y'.b x) = f x) → ∀ x, bag (π x) ∈ S ∪ {bag (Y.α t), bag (Y.β t)} → f x = 0 := by
    intro f hf h3 x hx
    have hz : ∀ y, π y = t → f y = 0 := fun y hy =>
      hG f (hf.back O B hs h2 ht h0 ha hb h3) y (by rw [hy]; exact h0)
    refine hf.zero_of_hex O B hs h2 ht h0 ha hb hG (fun y hy => ?_) hx
    refine hex_zero_of O B hs h2 ht h0 ha hb (fun z hz' => ?_) hy
    obtain ⟨e1, e2, e3, -⟩ := valB hf z hz'
    have a1 := (arc hf z hz').1
    have e0 := hz z hz'
    have e5 := h3 z hz'
    rw [e0] at e1 e5
    rw [e1] at a1
    have a3 := (mul_eq_zero.1 a1.symm).resolve_left (hρ0 _ _ (by rw [O.πα, hz']) (by rw [O.πβ, hz']))
    exact ⟨e0, a3, e1, e3.trans e5, e2.trans a3, e5⟩
  by_contra hcon
  have nA : ¬ Good Y' π ζ P bag (Y.upd st t 0) c (S ∪ {bag (Y.α t), bag (Y.β t)}) := fun h => hcon ⟨0, h⟩
  have nB : ¬ Good Y' π ζ P bag (Y.upd st t 1) c (S ∪ {bag (Y.α t), bag (Y.β t)}) := fun h => hcon ⟨1, h⟩
  simp only [Good, not_forall] at nA nB
  obtain ⟨fA, hA, xA, hxA, n1⟩ := nA
  obtain ⟨fB, hB, xB, hxB, n2⟩ := nB
  obtain ⟨x, hx⟩ := O.surj t
  set r := ρ (Y'.α x) (Y'.β x) with hr
  have r0 : r ≠ 0 := hρ0 _ _ (by rw [O.πα, hx]) (by rw [O.πβ, hx])
  -- one vertex over `t` is enough
  have one : ∀ {f : E' → F}, (∀ x, f (ζ x) = c * f x) → f (Y'.b x) = f x → ∀ y, π y = t → f (Y'.b y) = f y := by
    intro f ft h3 y hy
    obtain ⟨j, rfl⟩ := O.fib x y (hx.trans hy.symm)
    have it : ∀ (j : ℕ) x, f (ζ^[j] x) = c ^ j * f x := fun j x => by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', ft, ih, pow_succ]; ring
    rw [hit, it, it, h3]
  have vA := (valA hA x hx).2.2.2
  have vB := (valB hB x hx).2.2.2
  rw [← hr] at vA vB
  have a0 : fA x ≠ 0 := fun h3 => n1 (zA hA (one hA.tw (by rw [vA, h3]; ring)) xA hxA)
  have b0 : fB x ≠ 0 := fun h3 => n2 (zB hB (one hB.tw (by
    rw [h3] at vB
    have := (mul_eq_zero.1 vB.symm).resolve_left r0
    rw [(mul_eq_zero.1 this).resolve_left r0, h3])) xB hxB)
  -- a combination that solves the old state
  let g : E' → F := fun y => fB x * fA y + r * r * fA x * fB y
  have gt : ∀ y, g (ζ y) = c * g y := fun y => by simp only [g, hA.tw, hB.tw]; ring
  have hg : Lw Y' π ζ P bag st c S g := by
    refine Sys.back O B hs h2 ht h0 ha hb (fun y => by simp only [g, hA.lk, hB.lk]) gt
      (fun y hy => by simp only [g, hA.out y hy, hB.out y hy, mul_zero, add_zero]) (fun y hy hyt => ?_)
      (one gt ?_)
    · have k1 := hA.pr y (Or.inl hy)
      have k2 := hB.pr y (Or.inl hy)
      rw [pair_upd_over hyt] at k1 k2
      simp only [g, k1, k2]
    · simp only [g]
      rw [vA]
      linear_combination -fA x * vB
  have h3 := hG g hg x (by rw [hx]; exact h0)
  have h4 : fA x * fB x * (1 + r * r) = 0 := by
    simp only [g] at h3; linear_combination h3
  have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero a0 b0)
  refine n1 (zA hA (one hA.tw ?_) xA hxA)
  rw [vA]; linear_combination fA x * h5 - fA x * h20

/-- **One hexagon in reserve.** The bags of `S` are on one circle of the state `st`, and a hexagon has one point
on it and its two other points in different untouched good bags. Assume that on a bag that is cut at one of the
two other points of the hexagon a solution is multiplied by `k` across the cut, where `k ≠ 0` and `k² ≠ 1`. Then for
one of two states, `st` and `st` with this hexagon switched, `S` and the two new bags are good. -/
theorem reserve [CharP F 2] (hc : c ≠ 0) (h1 : Y.One P bag st S) (hab : bag (Y.α t) ≠ bag (Y.β t))
    (hZa : Good Y' π ζ P bag (fun _ => 2) c {bag (Y.α t)}) (hZb : Good Y' π ζ P bag (fun _ => 2) c {bag (Y.β t)})
    {k : F} (k0 : k ≠ 0) (k2 : k * k ≠ 1)
    (hK : ∀ u, u = Y.α t ∨ u = Y.β t → ∀ f : E' → F, (∀ x, f (Y'.τ x) = f x) → (∀ x, f (ζ x) = c * f x) →
      (∀ x, bag (π x) = bag u → π x ≠ u → π x ≠ Y.b u → f (Y'.b x) = f x) → ∀ x, π x = u → f (Y'.b x) = k * f x) :
    ∃ st' : E → Fin 3, Y.Inv st' ∧ Y.Sup bag st' (S ∪ {bag (Y.α t), bag (Y.β t)}) ∧
      Good Y' π ζ P bag st' c (S ∪ {bag (Y.α t), bag (Y.β t)}) := by
  have hnew : ∀ f : E' → F, (∀ x, f (Y'.τ x) = f x) → (∀ x, f (ζ x) = c * f x) → (∀ x, P (π x) → f x = 0) →
      (∀ x, bag (π x) = bag (Y.α t) ∨ bag (π x) = bag (Y.β t) → f (Y'.b x) = f x) →
      ∀ x, bag (π x) = bag (Y.α t) ∨ bag (π x) = bag (Y.β t) → f x = 0 := by
    intro f fτ ft fP fp x hx
    have e : ∀ x : E', Y'.pair (fun _ => 2) x = Y'.b x := fun x => pair_two rfl
    rcases hx with hx | hx
    · exact hZa f ⟨fτ, fun y hy => by rw [e]; exact fp y (Or.inl hy), ft, fP⟩ x hx
    · exact hZb f ⟨fτ, fun y hy => by rw [e]; exact fp y (Or.inr hy), ft, fP⟩ x hx
  by_cases hG : Good Y' π ζ P bag st c S
  · refine ⟨st, hs, fun x hx h3 => Or.inl (h2 x hx h3), fun f hf x hx => ?_⟩
    rcases hx with hx | hx
    · exact hG f (hf.mono Set.subset_union_left) x hx
    · refine hnew f hf.lk hf.tw hf.out (fun y hy => ?_) x hx
      have h3 := hf.pr y (Or.inr hy)
      rwa [O.pair_b h2 (by rcases hy with h | h <;> rw [h] <;> assumption)] at h3
  simp only [Good, not_forall] at hG
  obtain ⟨f₁, hf₁, x₀, hb₀, n₀⟩ := hG
  have hf₀ := hf₁.cutoff O B hs h2
  have n₀' : (fun x => if bag (π x) ∈ S then f₁ x else 0) x₀ ≠ 0 := by simpa only [hb₀, ite_true] using n₀
  refine ⟨Y.upd st t 0, inv_upd hs ht 0, B.sup_upd h2 ht h0 0, fun f hf => ?_⟩
  have hopp : ∀ x, π x = t → f (Y'.b x) = f x := fun x hx => by
    have h3 := O.opp B hc hs h2 h0 (st_two O B hs h2 ht h0 ha hb)
      (fun y hy hyS => hex_S O B hs h2 ht h0 ha hb hy hyS)
      (hf.cutoff O B (inv_upd hs ht 0) (B.sup_upd h2 ht h0 0)) hf₀ hx
      (O.nowhere B hs h1 hf₀ n₀' hb₀ (by rw [hx]; exact B.PF _ ht) (by rw [hx]; exact h0))
    have h4 : bag (π x) ∈ S ∪ {bag (Y.α t), bag (Y.β t)} := by rw [hx]; exact Or.inl h0
    have h5 : bag (π (Y'.b x)) ∈ S ∪ {bag (Y.α t), bag (Y.β t)} := by rw [O.πb, B.bb]; exact h4
    simpa only [h4, h5, ite_true] using h3
  have hcut : ∀ u, u = Y.α t ∨ u = Y.β t → ∀ x, π x = u → f (Y'.b x) = k * f x := by
    intro u hu
    have hbα := B.bα ht
    have hbβ := B.bβ ht
    refine hK u hu f hf.lk hf.tw fun x hx m1 m2 => ?_
    refine hf.new O B hs h2 ht h0 ha hb (by rcases hu with rfl | rfl; exacts [Or.inl hx, Or.inr hx]) fun hxt => ?_
    have huS : bag u ∉ S := by rcases hu with rfl | rfl; exacts [ha, hb]
    rcases Y.mem_hex.1 hxt with h3 | h3 | h3 | h3 | h3 | h3
    · rw [h3] at hx; exact huS (hx ▸ h0)
    · rcases hu with rfl | rfl
      exacts [m1 h3, hab (h3 ▸ hx)]
    · rcases hu with rfl | rfl
      exacts [hab (h3 ▸ hx).symm, m1 h3]
    · rcases hu with rfl | rfl
      · exact m2 (by rw [h3, Sys.bα ht])
      · rw [h3, hbα] at hx; exact hab hx
    · rcases hu with rfl | rfl
      · rw [h3, hbβ] at hx; exact hab hx.symm
      · exact m2 (by rw [h3, Sys.bβ ht])
    · rw [h3, B.bb] at hx; exact huS (hx ▸ h0)
  have mβ := hex_β ht (Y.self_mem t)
  have mα := hex_α ht (Y.self_mem t)
  have mb : Y.b t ∈ Y.hex t := by rw [Y.b_eq _ ht]; exact hex_α ht (hex_β ht mα)
  have hp : ∀ x, π x ∈ Y.hex t → f (Y'.α x) = f x := fun x hx => (hf.on_hex O B hs h2 ht h0 ha hb hx).1 rfl
  have hzh : ∀ x, π x ∈ Y.hex t → f x = 0 := fun x hx => hex_zero_of O B hs h2 ht h0 ha hb (fun y hy => by
    have hF := (O.πF y).2 (hy ▸ ht)
    have e1 := hp y (hy ▸ Y.self_mem t)
    have e2 := hp (Y'.β y) (by rw [O.πβ, hy]; exact mβ)
    have e3 := hp (Y'.b y) (by rw [O.πb, hy]; exact mb)
    rw [Sys.αb hF] at e3
    have e4 := hcut _ (Or.inl rfl) (Y'.α y) (by rw [O.πα, hy])
    have e5 := hcut _ (Or.inr rfl) (Y'.β y) (by rw [O.πβ, hy])
    rw [Sys.bα hF, e2, e1] at e4
    rw [Sys.bβ hF, e3, hopp y hy] at e5
    rw [hopp y hy] at e3
    have h3 : (k * k - 1) * f y = 0 := by rw [e4] at e5; linear_combination -e5
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 k2)
    rw [h4] at e1 e3 e4 e5
    rw [mul_zero] at e4
    exact ⟨h4, e1, e4, e2.trans e4, e3, (hopp y hy).trans h4⟩) hx
  -- so `f` solves the old state over `S`, and has a zero there
  have hfb := hf.back O B hs h2 ht h0 ha hb hopp
  obtain ⟨y, hy⟩ := O.surj t
  intro x hx
  by_contra n
  rcases hx with hx | hx
  · have hfs := hfb.cutoff O B hs h2
    have n' : (fun x => if bag (π x) ∈ S then f x else 0) x ≠ 0 := by simpa only [hx, ite_true] using n
    refine O.nowhere B hs h1 hfs n' hx (x := y) (by rw [hy]; exact B.PF _ ht) (by rw [hy]; exact h0) ?_
    simp only [hzh y (by rw [hy]; exact Y.self_mem t), ite_self]
  · refine n (hnew f hf.lk hf.tw hf.out (fun z hz => ?_) x hx)
    by_cases hzt : π z ∈ Y.hex t
    · rw [hzh z hzt]
      refine hzh _ ?_
      rw [O.πb, Y.b_eq _ (hex_Fr ht hzt)]; exact hex_α ht (hex_β ht (hex_α ht hzt))
    · exact hf.new O B hs h2 ht h0 ha hb hz hzt

end

/-- A state that is switched only over `S` does not matter off `S`. -/
lemma good_off (h2 : Y.Sup bag st S) {v : V} (hv : v ∉ S) (h : Good Y' π ζ P bag (fun _ => 2) c {v}) :
    Good Y' π ζ P bag st c {v} := fun f hf x hx => by
  have hx' : bag (π x) = v := hx
  refine h f ⟨hf.lk, fun y hy => ?_, hf.tw, hf.out⟩ x hx
  have e : Y'.pair (fun _ => 2) y = Y'.b y := pair_two rfl
  have hy' : bag (π y) = v := hy
  have h3 := hf.pr y hy
  rw [O.pair_b h2 (by rwa [hy'])] at h3
  rw [e, h3]

/-- **All bags are good.** The bags of `S₀` are good for a state. As long as all bags that are left are bad, some
hexagon has one point in the good part and its two other points in bags that are left; if these are the same bag, a sign
that alternates along it is different at the two points. Then some state has no solution but zero. -/
theorem repair_all [CharP F 2] [Finite V] (hc : c ≠ 0) {S₀ : Set V} {st₀ : E → Fin 3} (hs : Y.Inv st₀)
    (h2 : Y.Sup bag st₀ S₀) (hG : Good Y' π ζ P bag st₀ c S₀) (hP : ∀ y, P y → bag y ∈ S₀)
    (hw : ∀ S, S₀ ⊆ S → (∀ v, v ∉ S → ¬ Good Y' π ζ P bag (fun _ => 2) c {v}) → ∀ v, v ∉ S →
      ∃ t, Y.Fr t ∧ bag t ∈ S ∧ bag (Y.α t) ∉ S ∧ bag (Y.β t) ∉ S ∧
        (bag (Y.β t) = bag (Y.α t) → ∃ σ : E → ℚ,
          (∀ x, bag x = bag (Y.α t) → σ (Y.τ x) = - σ x ∧ σ (Y.b x) = - σ x) ∧
            σ (Y.α t) = 1 ∧ σ (Y.β t) = -1)) :
    ∃ st : E → Fin 3, Y.Inv st ∧ Good Y' π ζ P bag st c Set.univ := by
  have key : ∀ (n : ℕ) (S : Set V) (st : E → Fin 3), (Sᶜ).ncard = n → S₀ ⊆ S → Y.Inv st → Y.Sup bag st S →
      Good Y' π ζ P bag st c S → ∃ st : E → Fin 3, Y.Inv st ∧ Good Y' π ζ P bag st c Set.univ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S st hn hS hs h2 hG
      have hlt : ∀ {T : Set V} {v : V}, S ⊆ T → v ∈ T → v ∉ S → (Tᶜ).ncard < n := fun {T v} h3 h4 h5 => by
        rw [← hn]
        exact Set.ncard_lt_ncard ⟨Set.compl_subset_compl.2 h3, fun h6 => h6 h5 h4⟩ (Set.toFinite _)
      by_cases hall : ∀ v, v ∈ S
      · refine ⟨st, hs, ?_⟩
        rwa [show (Set.univ : Set V) = S from (Set.eq_univ_of_forall hall).symm]
      push Not at hall
      obtain ⟨v, hv⟩ := hall
      by_cases hgood : ∃ v, v ∉ S ∧ Good Y' π ζ P bag (fun _ => 2) c {v}
      · obtain ⟨v, hv, hvG⟩ := hgood
        exact ih _ (hlt (T := S ∪ {v}) Set.subset_union_left (Or.inr rfl) hv) _ st rfl
          (hS.trans Set.subset_union_left) hs (fun x hx h3 => Or.inl (h2 x hx h3))
          (hG.union (good_off O B h2 hv hvG))
      push Not at hgood
      obtain ⟨t, ht, k0, ka, kb, kσ⟩ := hw S hS hgood v hv
      have hmem : bag (Y.α t) ∈ S ∪ {bag (Y.α t), bag (Y.β t)} := by simp
      by_cases hab : bag (Y.β t) = bag (Y.α t)
      · obtain ⟨σ, hσ, s1, s2⟩ := kσ hab
        obtain ⟨i, hi⟩ := repair_one O B hs h2 ht k0 ka kb hc hG (fun y hy => hS (hP y hy)) hab (hgood _ ka) hσ s1 s2
        exact ih _ (hlt Set.subset_union_left hmem ka) _ _ rfl (hS.trans Set.subset_union_left) (inv_upd hs ht i)
          (B.sup_upd h2 ht k0 i) hi
      · exact ih _ (hlt Set.subset_union_left hmem ka) _ _ rfl (hS.trans Set.subset_union_left) (inv_upd hs ht 0)
          (B.sup_upd h2 ht k0 0) (repair_two O B hs h2 ht k0 ka kb hc hG hab (hgood _ ka) (hgood _ kb))
  exact key _ S₀ st₀ rfl subset_rfl hs h2 hG

end

end Sys

end Straight
