import Straight.State
import Mathlib.Tactic.Linarith

/-! Putting a family of bags on one circle (`THREE_ORDERS.md`, section 7). -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

/-- **Two cut ends.** `A` is closed under the involution `τ`, and under the involution `p` except at the two
elements `u` and `p u`. Both have no fixed points. A function that is constant on the pairs of `τ` in `A` and on
the other pairs of `p` in `A` has the same value at `u` and `p u`. -/
lemma cut_ends {E M : Type*} [Fintype E] [DecidableEq E] {A : Finset E} {τ p : E → E} (h1 : ∀ x ∈ A, τ x ∈ A)
    (h2 : ∀ x, τ (τ x) = x) (h3 : ∀ x, τ x ≠ x) {u : E} (hu : u ∈ A) (p2 : ∀ x, p (p x) = x) (p3 : ∀ x, p x ≠ x)
    (hp : ∀ x ∈ A, x ≠ u → x ≠ p u → p x ∈ A) {f : E → M} (fτ : ∀ x ∈ A, f (τ x) = f x)
    (fp : ∀ x ∈ A, x ≠ u → x ≠ p u → f (p x) = f x) : f (p u) = f u := by
  by_contra hne
  let L := A.filter fun x => f x = f u
  have hL : ∀ x, x ∈ L ↔ x ∈ A ∧ f x = f u := fun x => by simp [L]
  have huL : u ∈ L := (hL _).2 ⟨hu, rfl⟩
  have e1 : ∑ x ∈ L, (1 : ZMod 2) = 0 := by
    rw [half (σ := τ) (c := 0) (g := fun _ => 1) (fun x hx => ?_) (fun x _ => h2 x) (fun x _ => h3 x)
      fun x _ => by rw [add_zero], zero_mul]
    obtain ⟨k1, k2⟩ := (hL x).1 hx
    exact (hL _).2 ⟨h1 x k1, (fτ x k1).trans k2⟩
  have e2 : ∑ x ∈ L.erase u, (1 : ZMod 2) = 0 := by
    rw [half (σ := p) (c := 0) (g := fun _ => 1) (fun x hx => ?_) (fun x _ => p2 x) (fun x _ => p3 x)
      fun x _ => by rw [add_zero], zero_mul]
    obtain ⟨n1, hx⟩ := mem_erase.1 hx
    obtain ⟨k1, k2⟩ := (hL x).1 hx
    have n2 : x ≠ p u := fun h => hne (h ▸ k2)
    exact mem_erase.2 ⟨fun h => n2 (by rw [← h, p2]), (hL _).2 ⟨hp x k1 n1 n2, (fp x k1 n1 n2).trans k2⟩⟩
  rw [← add_sum_erase _ _ huL, e2, add_zero] at e1
  exact one_ne_zero e1

namespace Sys

variable {E V : Type*} [Fintype E] [DecidableEq E] {Y : Sys E} {P : E → Prop} {bag : E → V}

/-- The circles of the links and of the pairs `b` that are off `P` are the bags. -/
structure Bags (Y : Sys E) (P : E → Prop) (bag : E → V) : Prop where
  PF : ∀ x, Y.Fr x → ¬ P x
  bτ : ∀ x, bag (Y.τ x) = bag x
  bb : ∀ x, bag (Y.b x) = bag x
  const : ∀ f : E → ℚ, (∀ x, f (Y.τ x) = f x) → (∀ x, f (Y.b x) = f x) →
    ∀ x y, ¬ P x → ¬ P y → bag x = bag y → f x = f y

/-- The bags in `S` are on one circle of the state. -/
def One (Y : Sys E) (P : E → Prop) (bag : E → V) (st : E → Fin 3) (S : Set V) : Prop :=
  ∀ f : E → ℚ, (∀ x, f (Y.τ x) = f x) → (∀ x, f (Y.pair st x) = f x) →
    ∀ x y, ¬ P x → ¬ P y → bag x ∈ S → bag y ∈ S → f x = f y

/-- Only hexagons in `S` are switched. -/
def Sup (Y : Sys E) (bag : E → V) (st : E → Fin 3) (S : Set V) : Prop :=
  ∀ x, Y.Fr x → st x ≠ 2 → bag x ∈ S

variable {st : E → Fin 3} {S : Set V} (B : Y.Bags P bag)
include B

lemma Bags.bα {t : E} (ht : Y.Fr t) : bag (Y.α (Y.β t)) = bag (Y.α t) := by rw [← Sys.bα ht, B.bb]
lemma Bags.bβ {t : E} (ht : Y.Fr t) : bag (Y.β (Y.α t)) = bag (Y.β t) := by rw [← Sys.bβ ht, B.bb]

lemma Bags.pair_in (hs : Y.Inv st) (h2 : Y.Sup bag st S) {x : E} (hx : bag x ∈ S) : bag (Y.pair st x) ∈ S := by
  by_cases h : Y.Fr x
  · rcases fin3 (st x) with h0 | h0 | h0
    · rw [pair_zero h h0]
      exact h2 _ (Y.Frα _ h) (by rw [(hs _ h).1, h0]; decide)
    · rw [pair_one h h0]
      exact h2 _ (Y.Frβ _ h) (by rw [(hs _ h).2, h0]; decide)
    · rw [pair_two h0, B.bb]; exact hx
  · rw [pair_out h, B.bb]; exact hx

omit B in
lemma Sup.pair_b (h2 : Y.Sup bag st S) {x : E} (hx : bag x ∉ S) : Y.pair st x = Y.b x := by
  by_cases h : Y.Fr x
  · exact pair_two (by_contra fun h0 => hx (h2 x h h0))
  · exact pair_out h

/-- **One step.** One point of a free hexagon is on the circle, and the two others are in bags off the circle. If
these bags are different, or if they agree and a sign that alternates along the bag is different at the two
points, the hexagon can be switched, and the circle then contains these bags too. -/
theorem Bags.step (hs : Y.Inv st) (h1 : Y.One P bag st S) (h2 : Y.Sup bag st S) {t : E} (ht : Y.Fr t)
    (h0 : bag t ∈ S) (ha : bag (Y.α t) ∉ S) (hb : bag (Y.β t) ∉ S)
    (h : bag (Y.β t) = bag (Y.α t) → ∃ σ : E → ℚ,
      (∀ x, bag x = bag (Y.α t) → σ (Y.τ x) = - σ x ∧ σ (Y.b x) = - σ x) ∧ σ (Y.α t) = 1 ∧ σ (Y.β t) = -1) :
    Y.Inv (Y.upd st t 0) ∧ Y.One P bag (Y.upd st t 0) (S ∪ {bag (Y.α t), bag (Y.β t)}) ∧
      Y.Sup bag (Y.upd st t 0) (S ∪ {bag (Y.α t), bag (Y.β t)}) := by
  have hα := Y.Frα _ ht
  have hβ := Y.Frβ _ ht
  have mα := hex_α ht (Y.self_mem t)
  have mβ := hex_β ht (Y.self_mem t)
  have mb : Y.b t ∈ Y.hex t := by rw [Y.b_eq _ ht]; exact hex_α ht (hex_β ht mα)
  have st2 : st t = 2 := by_contra fun h3 => ha (h2 _ hα (by rwa [(hs _ ht).1]))
  have hbα := B.bα ht
  have hbβ := B.bβ ht
  refine ⟨inv_upd hs ht 0, fun f fτ fp => ?_, fun x hx h3 => ?_⟩
  swap
  · by_cases hxt : x ∈ Y.hex t
    · rcases Y.mem_hex.1 hxt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl h0
      · simp
      · simp
      · rw [hbα]; simp
      · rw [hbβ]; simp
      · rw [B.bb]; exact Or.inl h0
    · rw [upd_out hxt] at h3; exact Or.inl (h2 x hx h3)
  -- the values on the hexagon
  have f1 : f (Y.α t) = f t := by
    have := fp t; rwa [pair_zero ht (upd_in (Y.self_mem t))] at this
  have f2 : f (Y.α (Y.β t)) = f (Y.β t) := by
    have := fp (Y.β t); rwa [pair_zero hβ (upd_in mβ)] at this
  have f3 : f (Y.β (Y.α t)) = f (Y.b t) := by
    have := fp (Y.b t); rwa [pair_zero (Frb ht) (upd_in mb), αb ht] at this
  have fo : ∀ x, x ∉ Y.hex t → f (Y.pair st x) = f x := fun x hx => by
    have := fp x; rwa [pair_upd hx] at this
  have fb : ∀ x, x ∉ Y.hex t → bag x ∉ S → f (Y.b x) = f x := fun x hx hxS => by
    rw [← h2.pair_b hxS]; exact fo x hx
  have f4 : f (Y.b t) = f t := by
    have h3 := cut_ends (A := univ.filter fun x => bag x ∈ S) (τ := Y.τ) (p := Y.pair st) (u := t) (f := f)
      (fun x hx => by simpa [B.bτ] using hx) Y.ττ Y.τ_ne (by simpa using h0) (pair_pair hs) pair_ne
      (fun x hx _ _ => by simpa using B.pair_in hs h2 (by simpa using hx)) (fun x _ => fτ x) fun x hx n1 n2 => ?_
    · rwa [pair_two st2] at h3
    refine fo x fun hxt => ?_
    rw [pair_two st2] at n2
    have hx' : bag x ∈ S := by simpa using hx
    rcases Y.mem_hex.1 hxt with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n1 rfl
    · exact ha hx'
    · exact hb hx'
    · exact ha (hbα ▸ hx')
    · exact hb (hbβ ▸ hx')
    · exact n2 rfl
  have f5 : f (Y.β t) = f t := by
    by_cases hv : bag (Y.β t) = bag (Y.α t)
    · -- both ends are in one bag
      obtain ⟨σ, hσ, s1, s2⟩ := h hv
      have s3 : σ (Y.α (Y.β t)) = -1 := by
        have := (hσ (Y.α t) rfl).2; rwa [Sys.bα ht, s1] at this
      have s4 : σ (Y.β (Y.α t)) = 1 := by
        have := (hσ (Y.β t) hv).2; rw [Sys.bβ ht, s2, neg_neg] at this; exact this
      let F : E → ℚ := fun x => if bag x = bag (Y.α t) then σ x * f x else 0
      have e1 : ∑ x, F x = 0 := by
        refine sum_involution (fun x _ => Y.τ x) (fun x _ => ?_) (fun x _ _ => Y.τ_ne x) (fun _ _ => mem_univ _)
          fun x _ => Y.ττ x
        by_cases hx : bag x = bag (Y.α t)
        · simp only [F, B.bτ, hx, ite_true, (hσ x hx).1, fτ]; ring
        · simp only [F, B.bτ, hx, ite_false, add_zero]
      have e2 : ∑ x ∈ univ.filter (fun x => x ∉ Y.hex t), F x = 0 := by
        refine sum_involution (fun x _ => Y.b x) (fun x hx => ?_) (fun x _ _ => Y.b_ne x) (fun x hx => ?_)
          fun x _ => Y.bb x
        · by_cases hxv : bag x = bag (Y.α t)
          · simp only [F, B.bb, hxv, ite_true, (hσ x hxv).2, fb x (by simpa using hx) (hxv ▸ ha)]; ring
          · simp only [F, B.bb, hxv, ite_false, add_zero]
        · have hx' : x ∉ Y.hex t := by simpa using hx
          have h3 : Y.pair (fun _ => 2) x = Y.b x := pair_two rfl
          have := pair_mem (st := fun _ => 2) ht hx'
          rw [h3] at this; simpa using this
      have e3 : ∑ x ∈ Y.hex t, F x = 0 := by
        rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ Y.hex t), e2, add_zero] at e1
        rwa [show (univ.filter fun x => x ∈ Y.hex t) = Y.hex t by ext; simp] at e1
      have n1 : bag t ≠ bag (Y.α t) := fun h3 => ha (h3 ▸ h0)
      rw [sum_hex ht] at e3
      simp only [F, n1, B.bb, hbα, hbβ, hv, ite_true, ite_false, s1, s2, s3, s4, f1, f2, f3, f4] at e3
      linarith
    · have h3 := cut_ends (A := univ.filter fun x => bag x = bag (Y.α t)) (τ := Y.τ) (p := Y.b) (u := Y.α t) (f := f)
        (fun x hx => by simpa [B.bτ] using hx) Y.ττ Y.τ_ne (by simp) Y.bb Y.b_ne
        (fun x hx _ _ => by simpa [B.bb] using hx) (fun x _ => fτ x) fun x hx n1 n2 => ?_
      · rw [Sys.bα ht, f2, f1] at h3; exact h3
      have hx' : bag x = bag (Y.α t) := by simpa using hx
      refine fb x (fun hxt => ?_) (hx' ▸ ha)
      rw [Sys.bα ht] at n2
      rcases Y.mem_hex.1 hxt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha (hx' ▸ h0)
      · exact n1 rfl
      · exact hv hx'
      · exact n2 rfl
      · exact hv (hbβ ▸ hx')
      · rw [B.bb] at hx'; exact ha (hx' ▸ h0)
  have fh : ∀ x ∈ Y.hex t, f x = f t := by
    intro x hx
    rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, f1, f5, f2.trans f5, f3.trans f4, f4]
  -- every bag on the circle has the value `f t`
  have hS : ∀ x, ¬ P x → bag x ∈ S → f x = f t := fun x hx hxS => by
    refine h1 f fτ (fun y => ?_) x t hx (B.PF _ ht) hxS h0
    by_cases hy : y ∈ Y.hex t
    · have h3 := hs.hex ht hy
      rw [pair_two (h3.trans st2), fh y hy]
      refine fh _ ?_
      have hyF := hex_Fr ht hy
      rw [Y.b_eq _ hyF]; exact hex_α ht (hex_β ht (hex_α ht hy))
    · exact fo y hy
  have hN : ∀ u ∈ Y.hex t, bag u ∉ S → ∀ x, ¬ P x → bag x = bag u → f x = f t := fun u hu huS x hx hxu => by
    have h3 := B.const (fun y => if bag y = bag u then f y else 0) (fun y => by simp only [B.bτ, fτ])
      (fun y => ?_) x u hx (B.PF _ (hex_Fr ht hu)) hxu
    · simp only [hxu, ite_true] at h3; rw [h3, fh u hu]
    · by_cases hy : bag y = bag u
      · simp only [B.bb, hy, ite_true]
        by_cases hyt : y ∈ Y.hex t
        · rw [fh y hyt]
          refine fh _ ?_
          have hyF := hex_Fr ht hyt
          rw [Y.b_eq _ hyF]; exact hex_α ht (hex_β ht (hex_α ht hyt))
        · exact fb y hyt (hy ▸ huS)
      · simp only [B.bb, hy, ite_false]
  have all : ∀ x, ¬ P x → bag x ∈ S ∪ {bag (Y.α t), bag (Y.β t)} → f x = f t := fun x hx hxS => by
    rcases hxS with h3 | h3 | h3
    exacts [hS x hx h3, hN _ mα ha x hx h3, hN _ mβ hb x hx h3]
  exact fun x y hx hy hxS hyS => (all x hx hxS).trans (all y hy hyS).symm

end Sys

end Straight
