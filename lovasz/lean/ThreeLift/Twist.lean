import ThreeLift.Absorb
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Functions that are multiplied by `c ≠ 1` under a symmetry: one hexagon in reserve is enough
(`THREE_ORDERS.md`, section 7). -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E E' V : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] {Y : Sys E} {Y' : Sys E'}
  {P : E → Prop} {bag : E → V}

/-- `Y'` lies over `Y`, and the fibres are the orbits of `ζ`, of odd size. -/
structure Over (Y' : Sys E') (Y : Sys E) (π : E' → E) (ζ : E' → E') : Prop where
  πτ : ∀ x, π (Y'.τ x) = Y.τ (π x)
  πα : ∀ x, π (Y'.α x) = Y.α (π x)
  πβ : ∀ x, π (Y'.β x) = Y.β (π x)
  πb : ∀ x, π (Y'.b x) = Y.b (π x)
  πF : ∀ x, Y'.Fr x ↔ Y.Fr (π x)
  πζ : ∀ x, π (ζ x) = π x
  fib : ∀ x y, π x = π y → ∃ j : ℕ, y = ζ^[j] x
  surj : Function.Surjective π
  odd : ∀ y, Odd (univ.filter fun x => π x = y).card

/-- A function that is constant on the links and the pairs of a state, is multiplied by `c` under `ζ`, and
vanishes over `P`. -/
structure Tw {F : Type*} [Field F] (Y' : Sys E') (π : E' → E) (ζ : E' → E') (P : E → Prop) (st : E → Fin 3) (c : F)
    (f : E' → F) : Prop where
  lk : ∀ x, f (Y'.τ x) = f x
  pr : ∀ x, f (Y'.pair (fun x => st (π x)) x) = f x
  tw : ∀ x, f (ζ x) = c * f x
  out : ∀ x, P (π x) → f x = 0

section
variable {π : E' → E} {ζ : E' → E'} (O : Over Y' Y π ζ)
include O

lemma Over.pair (st : E → Fin 3) (x : E') : π (Y'.pair (fun x => st (π x)) x) = Y.pair st (π x) := by
  by_cases h : Y'.Fr x
  · have h' := (O.πF x).1 h
    rcases fin3 (st (π x)) with h0 | h0 | h0
    · rw [pair_zero h h0, pair_zero h' h0, O.πα]
    · rw [pair_one h h0, pair_one h' h0, O.πβ]
    · have e : Y'.pair (fun x => st (π x)) x = Y'.b x := pair_two h0
      rw [e, pair_two h0, O.πb]
  · rw [pair_out h, pair_out fun h' => h ((O.πF x).2 h'), O.πb]

lemma Over.inv {st : E → Fin 3} (hs : Y.Inv st) : Y'.Inv fun x => st (π x) := fun x hx => by
  have := hs _ ((O.πF x).1 hx)
  refine ⟨?_, ?_⟩
  · change st (π (Y'.α x)) = st (π x); rw [O.πα]; exact this.1
  · change st (π (Y'.β x)) = st (π x); rw [O.πβ]; exact this.2

variable {F : Type*} [Field F] {c : F}

omit O in
lemma Tw.iter {st : E → Fin 3} {f : E' → F} (hf : Tw Y' π ζ P st c f) (j : ℕ) (x : E') :
    f (ζ^[j] x) = c ^ j * f x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', hf.tw, ih, pow_succ]; ring

lemma Over.fib0 {st : E → Fin 3} {f : E' → F} (hf : Tw Y' π ζ P st c f) {x y : E'} (h : π x = π y)
    (h0 : f x = 0) : f y = 0 := by
  obtain ⟨j, rfl⟩ := O.fib x y h
  rw [hf.iter, h0, mul_zero]

variable (B : Y.Bags P bag) {st : E → Fin 3} {S : Set V}
include B

/-- A solution that is not zero has no zero on the circle. -/
lemma Over.nowhere (hs : Y.Inv st) (h1 : Y.One P bag st S) {f : E' → F} (hf : Tw Y' π ζ P st c f) {x₀ : E'} (h0 : f x₀ ≠ 0)
    (hb : bag (π x₀) ∈ S) {x : E'} (hx : ¬ P (π x)) (hxb : bag (π x) ∈ S) : f x ≠ 0 := by
  have h2 := h1 (fun y => if ∃ x, π x = y ∧ f x ≠ 0 then 1 else 0) (fun y => ?_) (fun y => ?_) (π x₀) (π x)
    (fun h => h0 (hf.out _ h)) hx hb hxb
  · have h3 : ∃ x, π x = π x₀ ∧ f x ≠ 0 := ⟨x₀, rfl, h0⟩
    simp only [h3, ite_true] at h2
    by_cases h4 : ∃ x', π x' = π x ∧ f x' ≠ 0
    · obtain ⟨x', h5, h6⟩ := h4
      exact fun h7 => h6 (O.fib0 hf h5.symm h7)
    · simp only [h4, ite_false] at h2; exact absurd h2 one_ne_zero
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨x, h3, h4⟩
      exact ⟨Y'.τ x, by rw [O.πτ, h3, Y.ττ], by rwa [hf.lk]⟩
    · rintro ⟨x, h3, h4⟩
      exact ⟨Y'.τ x, by rw [O.πτ, h3], by rwa [hf.lk]⟩
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨x, h3, h4⟩
      refine ⟨Y'.pair (fun x => st (π x)) x, ?_, by rwa [hf.pr]⟩
      rw [O.pair, h3, pair_pair hs]
    · rintro ⟨x, h3, h4⟩
      exact ⟨Y'.pair (fun x => st (π x)) x, by rw [O.pair, h3], by rwa [hf.pr]⟩

omit B in
lemma Over.pair_b (h2 : Y.Sup bag st S) {x : E'} (hx : bag (π x) ∉ S) :
    Y'.pair (fun x => st (π x)) x = Y'.b x := by
  by_cases hF : Y'.Fr x
  · exact pair_two (by_contra fun h5 => hx (h2 _ ((O.πF x).1 hF) h5))
  · exact pair_out hF

omit O B in
lemma pair_upd_over {t : E} {i : Fin 3} {x : E'} (hx : π x ∉ Y.hex t) :
    Y'.pair (fun x => Y.upd st t i (π x)) x = Y'.pair (fun x => st (π x)) x := by
  have h3 : Y.upd st t i (π x) = st (π x) := upd_out hx
  unfold pair; simp only [h3]

omit B in
/-- On an orbit of `ζ` the quotient of two solutions is constant, and the orbit is odd. -/
lemma Over.fib_sum [CharP F 2] (hc : c ≠ 0) {st' : E → Fin 3} {f f₀ : E' → F} (hf : Tw Y' π ζ P st' c f)
    (hf₀ : Tw Y' π ζ P st c f₀) (y : E') :
    ∑ z ∈ univ.filter (fun z => π z = π y), (if bag (π z) ∈ S then f z / f₀ z else 0) =
      if bag (π y) ∈ S then f y / f₀ y else 0 := by
  have h20 : (2 : F) = 0 := CharTwo.two_eq_zero
  have h3 : ∀ z ∈ univ.filter (fun z => π z = π y), (if bag (π z) ∈ S then f z / f₀ z else 0) =
      if bag (π y) ∈ S then f y / f₀ y else 0 := fun z hz => by
    have hz' : π z = π y := by simpa using hz
    obtain ⟨j, rfl⟩ := O.fib y z hz'.symm
    simp only [hz', hf.iter, hf₀.iter]
    rw [mul_div_mul_left _ _ (pow_ne_zero j hc)]
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul]
  obtain ⟨m, hm⟩ := O.odd (π y)
  have h4 : (univ.filter fun z => π z = π y).card = 2 * m + 1 := by convert hm
  rw [h4]; push_cast; rw [h20]; ring

/-- The quotient of a solution after the switch by a solution before it has the same value at two opposite
vertices of the hexagon. -/
lemma Over.opp [CharP F 2] (hc : c ≠ 0) (hs : Y.Inv st) (h2 : Y.Sup bag st S) {t : E} (h0 : bag t ∈ S)
    (st2 : st t = 2) (hSt : ∀ x ∈ Y.hex t, bag x ∈ S → x = t ∨ x = Y.b t) {f f₀ : E' → F}
    (hf : Tw Y' π ζ P (Y.upd st t 0) c f) (hf₀ : Tw Y' π ζ P st c f₀) {x : E'} (hx : π x = t) (hf₀x : f₀ x ≠ 0) :
    f (Y'.b x) = f x := by
  have h20 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hpt : Y.pair st t = Y.b t := pair_two st2
  have hf₀b : f₀ (Y'.b x) = f₀ x := by
    have h3 := hf₀.pr x
    have h4 : Y'.pair (fun x => st (π x)) x = Y'.b x := pair_two (by change st (π x) = 2; rw [hx]; exact st2)
    rwa [h4] at h3
  let D : E' → F := fun x => if bag (π x) ∈ S then f x / f₀ x else 0
  have e1 : ∑ x, D x = 0 := by
    refine sum_involution (fun x _ => Y'.τ x) (fun x _ => ?_) (fun x _ _ => Y'.τ_ne x) (fun _ _ => mem_univ _)
      fun x _ => Y'.ττ x
    simp only [D, O.πτ, B.bτ, hf.lk, hf₀.lk]
    exact CharTwo.add_self_eq_zero _
  have e2 : ∑ x ∈ univ.filter (fun x => ¬ (π x = t ∨ π x = Y.b t)), D x = 0 := by
    refine sum_involution (fun x _ => Y'.pair (fun x => st (π x)) x) (fun x hx => ?_)
      (fun x _ _ => pair_ne x) (fun x hx => ?_) fun x _ => pair_pair (O.inv hs) x
    · have hx' : ¬ (π x = t ∨ π x = Y.b t) := by simpa using hx
      have h3 : D (Y'.pair (fun x => st (π x)) x) = D x := by
        simp only [D, O.pair]
        by_cases hxS : bag (π x) ∈ S
        · have hxt : π x ∉ Y.hex t := fun hxt => hx' (hSt _ hxt hxS)
          have h4 := hf.pr x
          rw [pair_upd_over hxt] at h4
          simp only [B.pair_in hs h2 hxS, hxS, ite_true, h4, hf₀.pr]
        · have h4 : bag (Y.pair st (π x)) ∉ S := fun h4 => hxS (by
            have := B.pair_in hs h2 h4; rwa [pair_pair hs] at this)
          simp only [h4, hxS, ite_false]
      rw [h3]; exact CharTwo.add_self_eq_zero _
    · have hx' : ¬ (π x = t ∨ π x = Y.b t) := by simpa using hx
      simp only [mem_filter, mem_univ, true_and, O.pair]
      rintro (h3 | h3)
      · exact hx' (Or.inr (by rw [← hpt, ← h3, pair_pair hs]))
      · exact hx' (Or.inl (by
          have h4 := congrArg (Y.pair st) h3
          rwa [pair_pair hs, ← hpt, pair_pair hs] at h4))
  have e3 : ∑ x ∈ univ.filter (fun x => π x = t ∨ π x = Y.b t), D x = 0 := by
    have := sum_filter_add_sum_filter_not univ (fun x => π x = t ∨ π x = Y.b t) D
    rw [e1, e2, add_zero] at this; exact this
  rw [filter_or, sum_union (disjoint_left.2 fun z h3 h4 => Y.b_ne t (by
    rw [← (mem_filter.1 h4).2, (mem_filter.1 h3).2]))] at e3
  have e4 : ∑ z ∈ univ.filter (fun z => π z = π x), D z = D x := O.fib_sum hc hf hf₀ x
  have e5 : ∑ z ∈ univ.filter (fun z => π z = π (Y'.b x)), D z = D (Y'.b x) := O.fib_sum hc hf hf₀ (Y'.b x)
  rw [hx] at e4
  rw [O.πb, hx] at e5
  rw [e4, e5] at e3
  have h5 : bag (π (Y'.b x)) ∈ S := by rw [O.πb, B.bb, hx]; exact h0
  have h6 : bag (π x) ∈ S := by rw [hx]; exact h0
  simp only [D, h5, h6, ite_true, hf₀b] at e3
  rw [← add_div, div_eq_zero_iff] at e3
  have h7 := e3.resolve_right hf₀x
  linear_combination h7 - f x * h20

/-- After the switch a solution vanishes on the hexagon. -/
lemma Over.hex_zero [CharP F 2] {t : E} (ht : Y.Fr t) {f : E' → F} (hf : Tw Y' π ζ P (Y.upd st t 0) c f)
    {k : F} (k0 : k ≠ 0) (k2 : k * k ≠ 1)
    (hcut : ∀ u, u = Y.α t ∨ u = Y.β t → ∀ x, π x = u → f (Y'.b x) = k * f x)
    (hopp : ∀ x, π x = t → f (Y'.b x) = f x) : ∀ x, π x ∈ Y.hex t → f x = 0 := by
  have hα := Y.Frα _ ht
  have hβ := Y.Frβ _ ht
  have mα := hex_α ht (Y.self_mem t)
  have mβ := hex_β ht (Y.self_mem t)
  have mb : Y.b t ∈ Y.hex t := by rw [Y.b_eq _ ht]; exact hex_α ht (hex_β ht mα)
  have hp : ∀ x, π x ∈ Y.hex t → f (Y'.α x) = f x := fun x hx => by
    have h3 := hf.pr x
    have h4 : Y'.pair (fun x => Y.upd st t 0 (π x)) x = Y'.α x :=
      pair_zero ((O.πF x).2 (hex_Fr ht hx)) (upd_in hx)
    rwa [h4] at h3
  have aux : ∀ y, π y = t → f y = 0 ∧ f (Y'.α y) = 0 ∧ f (Y'.β y) = 0 ∧ f (Y'.α (Y'.β y)) = 0 ∧
      f (Y'.β (Y'.α y)) = 0 ∧ f (Y'.b y) = 0 := by
    intro x hx
    have hF := (O.πF x).2 (hx ▸ ht)
    have e1 := hp x (hx ▸ Y.self_mem t)
    have e2 := hp (Y'.β x) (by rw [O.πβ, hx]; exact mβ)
    have e3 := hp (Y'.b x) (by rw [O.πb, hx]; exact mb)
    rw [Sys.αb hF] at e3
    have e4 := hcut _ (Or.inl rfl) (Y'.α x) (by rw [O.πα, hx])
    have e5 := hcut _ (Or.inr rfl) (Y'.β x) (by rw [O.πβ, hx])
    rw [Sys.bα hF, e2, e1] at e4
    rw [Sys.bβ hF, e3, hopp x hx] at e5
    rw [hopp x hx] at e3
    have h3 : (k * k - 1) * f x = 0 := by rw [e4] at e5; linear_combination -e5
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 k2)
    rw [h4] at e1 e3 e4 e5
    rw [mul_zero] at e4
    exact ⟨h4, e1, e4, e2.trans e4, e3, (hopp x hx).trans h4⟩
  intro x hx
  have hxF := (O.πF x).2 (hex_Fr ht hx)
  rcases Y.mem_hex.1 hx with h3 | h3 | h3 | h3 | h3 | h3
  · exact (aux x h3).1
  · have h4 := (aux (Y'.α x) (by rw [O.πα, h3, Y.αα _ ht])).2.1
    rwa [Y'.αα _ hxF] at h4
  · have h4 := (aux (Y'.β x) (by rw [O.πβ, h3, Y.ββ _ ht])).2.2.1
    rwa [Y'.ββ _ hxF] at h4
  · have h4 := (aux (Y'.β (Y'.α x)) (by rw [O.πβ, O.πα, h3, Y.αα _ hβ, Y.ββ _ ht])).2.2.2.1
    rwa [Y'.ββ _ (Y'.Frα _ hxF), Y'.αα _ hxF] at h4
  · have h4 := (aux (Y'.α (Y'.β x)) (by rw [O.πα, O.πβ, h3, Y.ββ _ hα, Y.αα _ ht])).2.2.2.2.1
    rwa [Y'.αα _ (Y'.Frβ _ hxF), Y'.ββ _ hxF] at h4
  · have h4 := (aux (Y'.b x) (by rw [O.πb, h3, Y.bb])).2.2.2.2.2
    rwa [Y'.bb] at h4

/-- **One hexagon in reserve.** The bags of `S` are on one circle of the state `st`, and a hexagon has one point
on it and its two other points in untouched bags. Assume that a function that is multiplied by `c` has to vanish on an
untouched bag, and that on a bag that is cut at one of the two other points of the hexagon it is multiplied by `k`
across the cut, where `k ≠ 0` and `k² ≠ 1`. Then for one of two states, `st` and `st` with this hexagon switched,
every solution that is multiplied by `c` is zero. -/
theorem Over.reserve [CharP F 2] (hc : c ≠ 0) (hs : Y.Inv st) (h1 : Y.One P bag st S) (h2 : Y.Sup bag st S) {t : E}
    (ht : Y.Fr t) (h0 : bag t ∈ S) (ha : bag (Y.α t) ∉ S) (hb : bag (Y.β t) ∉ S)
    (hab : bag (Y.α t) ≠ bag (Y.β t))
    (hZ : ∀ v, v ∉ S → ∀ f : E' → F, (∀ x, f (Y'.τ x) = f x) → (∀ x, f (ζ x) = c * f x) →
      (∀ x, bag (π x) = v → f (Y'.b x) = f x) → ∀ x, bag (π x) = v → f x = 0)
    {k : F} (k0 : k ≠ 0) (k2 : k * k ≠ 1)
    (hK : ∀ u, u = Y.α t ∨ u = Y.β t → ∀ f : E' → F, (∀ x, f (Y'.τ x) = f x) → (∀ x, f (ζ x) = c * f x) →
      (∀ x, bag (π x) = bag u → π x ≠ u → π x ≠ Y.b u → f (Y'.b x) = f x) → ∀ x, π x = u → f (Y'.b x) = k * f x) :
    ∃ st' : E → Fin 3, Y.Inv st' ∧ ∀ f : E' → F, Tw Y' π ζ P st' c f → ∀ x, f x = 0 := by
  have hbα := B.bα ht
  have hbβ := B.bβ ht
  have st2 : st t = 2 := by_contra fun h3 => ha (h2 _ (Y.Frα _ ht) (by rwa [(hs _ ht).1]))
  -- solutions for `st` vanish off the circle
  have hout : ∀ f : E' → F, Tw Y' π ζ P st c f → ∀ x, bag (π x) ∉ S → f x = 0 := fun f hf x hx =>
    hZ _ hx f hf.lk hf.tw (fun y hy => by
      have h3 := hf.pr y
      rwa [O.pair_b h2 (hy ▸ hx)] at h3) x rfl
  by_cases hall : ∀ f : E' → F, Tw Y' π ζ P st c f → ∀ x, f x = 0
  · exact ⟨st, hs, hall⟩
  push Not at hall
  obtain ⟨f₀, hf₀, x₀, hx₀⟩ := hall
  have hx₀S : bag (π x₀) ∈ S := by_contra fun h3 => hx₀ (hout f₀ hf₀ x₀ h3)
  refine ⟨Y.upd st t 0, inv_upd hs ht 0, fun f hf => ?_⟩
  have hSt : ∀ x ∈ Y.hex t, bag x ∈ S → x = t ∨ x = Y.b t := by
    intro x hx hxS
    rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hxS ha
    · exact absurd hxS hb
    · exact absurd (hbα ▸ hxS) ha
    · exact absurd (hbβ ▸ hxS) hb
    · exact Or.inr rfl
  have hcut : ∀ u, u = Y.α t ∨ u = Y.β t → ∀ x, π x = u → f (Y'.b x) = k * f x := by
    intro u hu
    refine hK u hu f hf.lk hf.tw fun x hx n1 n2 => ?_
    have huS : bag u ∉ S := by rcases hu with rfl | rfl; exacts [ha, hb]
    have hxt : π x ∉ Y.hex t := by
      intro hxt
      rcases Y.mem_hex.1 hxt with h3 | h3 | h3 | h3 | h3 | h3
      · rw [h3] at hx; exact huS (hx ▸ h0)
      · rcases hu with rfl | rfl
        exacts [n1 h3, hab (h3 ▸ hx)]
      · rcases hu with rfl | rfl
        exacts [hab (h3 ▸ hx).symm, n1 h3]
      · rcases hu with rfl | rfl
        · exact n2 (by rw [h3, Sys.bα ht])
        · rw [h3, hbα] at hx; exact hab hx
      · rcases hu with rfl | rfl
        · rw [h3, hbβ] at hx; exact hab hx.symm
        · exact n2 (by rw [h3, Sys.bβ ht])
      · rw [h3, B.bb] at hx; exact huS (hx ▸ h0)
    have h3 := hf.pr x
    rwa [pair_upd_over hxt, O.pair_b h2 (hx ▸ huS)] at h3
  have hopp : ∀ x, π x = t → f (Y'.b x) = f x := fun x hx =>
    O.opp B hc hs h2 h0 st2 hSt hf hf₀ hx
      (O.nowhere B hs h1 hf₀ hx₀ hx₀S (by rw [hx]; exact B.PF _ ht) (by rw [hx]; exact h0))
  have hzh := O.hex_zero B ht hf k0 k2 hcut hopp
  -- so `f` is a solution for `st`
  have hfs : Tw Y' π ζ P st c f := by
    refine ⟨hf.lk, fun x => ?_, hf.tw, hf.out⟩
    by_cases hx : π x ∈ Y.hex t
    · rw [hzh x hx]
      refine hzh _ ?_
      rw [O.pair, pair_two ((hs.hex ht hx).trans st2), Y.b_eq _ (hex_Fr ht hx)]
      exact hex_α ht (hex_β ht (hex_α ht hx))
    · rw [← pair_upd_over (i := 0) hx]; exact hf.pr x
  obtain ⟨y, hy⟩ := O.surj t
  intro x
  by_contra hx
  have hxS : bag (π x) ∈ S := by_contra fun h3 => hx (hout f hfs x h3)
  exact O.nowhere B hs h1 hfs hx hxS (x := y) (by rw [hy]; exact B.PF _ ht) (by rw [hy]; exact h0)
    (hzh y (by rw [hy]; exact Y.self_mem t))

end

end Sys

end Straight
