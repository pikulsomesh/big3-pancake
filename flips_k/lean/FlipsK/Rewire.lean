import FlipsK.Cycle
import Mathlib.Logic.Relation

/-!
# Changing one of two pairings

`a` and `b` are pairings (involutions without fixed points) of a finite set. Alternating them splits the set into
closed cycles. We change `b` on a subset `I` and keep track of what stays connected.
-/

namespace FlipsK

abbrev Conn {V : Type*} (R : V → V → Prop) := Relation.EqvGen R

namespace Conn
variable {V W : Type*} {R S : V → V → Prop}
theorem rfl' {x} : Conn R x x := Relation.EqvGen.refl _
theorem symm {x y} (h : Conn R x y) : Conn R y x := Relation.EqvGen.symm _ _ h
theorem trans {x y z} (h : Conn R x y) (h' : Conn R y z) : Conn R x z := Relation.EqvGen.trans _ _ _ h h'
theorem of {x y} (h : R x y) : Conn R x y := .rel _ _ h
theorem bind {f : V → W} {T : W → W → Prop} (h : ∀ x y, R x y → Conn T (f x) (f y)) {x y}
    (c : Conn R x y) : Conn T (f x) (f y) := by
  induction c with
  | rel _ _ e => exact h _ _ e
  | refl => exact rfl'
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
theorem lift (h : ∀ x y, R x y → Conn S x y) {x y} (c : Conn R x y) : Conn S x y :=
  bind (f := id) h c
theorem mono (h : ∀ x y, R x y → S x y) {x y} (c : Conn R x y) : Conn S x y :=
  lift (fun x y e => of (h x y e)) c
end Conn


section
variable {X : Type*} {a b b' : X → X}

/-- one step of either pairing -/
def Rn (a b : X → X) (x y : X) : Prop := y = a x ∨ y = b x

/-- the steps that do not use `b` inside `I` -/
def Out (a b : X → X) (I : Set X) (x y : X) : Prop := y = a x ∨ (x ∉ I ∧ y = b x)

theorem out_rn {I : Set X} (h : ∀ x, x ∉ I → b' x = b x) {x y : X} (c : Conn (Out a b I) x y) :
    Conn (Rn a b') x y :=
  c.mono fun x y e => e.imp id fun e => by rw [h x e.1]; exact e.2

/-- Leave `I` through `e` and follow the cycle until it is back in `I`. This pairs up the points of `I`. -/
theorem ret [Finite X] (ha : Function.Involutive a) (hb : Function.Involutive b) (fa : ∀ x, a x ≠ x)
    (fb : ∀ x, b x ≠ x) (I : Set X) (hI : ∀ x, x ∈ I → b x ∈ I) :
    ∃ M : X → X, ∀ e ∈ I, M e ∈ I ∧ M e ≠ e ∧ M (M e) = e ∧ Conn (Out a b I) e (M e) ∧
      (a e ∉ I → a (M e) ∉ I) := by
  classical
  have hI' : ∀ x, x ∉ I → b x ∉ I := fun x h h' => h (by have := hI _ h'; rwa [hb x] at this)
  have hTi : Function.Injective (a ∘ b) := ha.injective.comp hb.injective
  have ex : ∀ e ∈ I, ∃ i, (a ∘ b)^[i] (a e) ∈ I := by
    intro e he
    have hp := hTi.mem_periodicPts (a e)
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hp
    have hq : (a ∘ b)^[Function.minimalPeriod (a ∘ b) (a e)] (a e) = a e := Function.iterate_minimalPeriod
    obtain ⟨N, hN⟩ : ∃ N, Function.minimalPeriod (a ∘ b) (a e) = N + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
    rw [hN, Function.iterate_succ_apply'] at hq
    refine ⟨N, ?_⟩
    have h1 : b ((a ∘ b)^[N] (a e)) = e := ha.injective hq
    rw [← hb ((a ∘ b)^[N] (a e)), h1]
    exact hI e he
  let M : X → X := fun e => if h : e ∈ I then (a ∘ b)^[Nat.find (ex e h)] (a e) else e
  have hM : ∀ e (h : e ∈ I), M e = (a ∘ b)^[Nat.find (ex e h)] (a e) := fun e h => dif_pos h
  refine ⟨M, fun e he => ?_⟩
  have h1 : M e ∈ I := by rw [hM e he]; exact Nat.find_spec (ex e he)
  have hmin : ∀ j, j < Nat.find (ex e he) → (a ∘ b)^[j] (a e) ∉ I := fun j hj => Nat.find_min (ex e he) hj
  have back : ∀ j, j ≤ Nat.find (ex e he) → (a ∘ b)^[j] (a (M e)) = a ((a ∘ b)^[Nat.find (ex e he) - j] (a e)) := by
    intro j
    induction j with
    | zero => intro _; rw [hM e he]; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega),
        show Nat.find (ex e he) - j = Nat.find (ex e he) - (j + 1) + 1 by omega, Function.iterate_succ_apply']
      simp only [Function.comp_apply]
      rw [ha, hb]
  have hb1 : ∀ j, j < Nat.find (ex e he) → (a ∘ b)^[j] (a (M e)) ∉ I := by
    intro j hj
    rw [back j hj.le, show Nat.find (ex e he) - j = Nat.find (ex e he) - (j + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.comp_apply, ha]
    exact hI' _ (hmin _ (by omega))
  have hb2 : (a ∘ b)^[Nat.find (ex e he)] (a (M e)) = e := by
    rw [back _ le_rfl, Nat.sub_self]; exact ha e
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hM e he] at h
    have conj : ∀ i, (a ∘ b)^[i] (a e) = a ((b ∘ a)^[i] e) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl
    rw [conj] at h
    exact no_flip ha hb fa fb (Nat.find (ex e he)) e (by rw [← ha ((b ∘ a)^[_] e), h])
  · have hf : Nat.find (ex (M e) h1) = Nat.find (ex e he) := by
      rw [Nat.find_eq_iff]
      exact ⟨by rw [hb2]; exact he, fun j hj => hb1 j hj⟩
    rw [hM (M e) h1, hf, hb2]
  · rw [hM e he]
    have : ∀ j, j ≤ Nat.find (ex e he) → Conn (Out a b I) e ((a ∘ b)^[j] (a e)) := by
      intro j
      induction j with
      | zero => intro _; exact .of (.inl rfl)
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply']
        exact ((ih (by omega)).trans (.of (.inr ⟨hmin j (by omega), rfl⟩))).trans (.of (.inl rfl))
    exact this _ le_rfl
  · intro hae
    by_cases h0 : Nat.find (ex e he) = 0
    · exact absurd (by simpa [h0] using Nat.find_spec (ex e he)) hae
    · exact hb1 0 (by omega)

/-- **Merging.** Suppose `b` is changed only on `I`, and every old cycle meets `I` in at most one pair. Then what was
connected stays connected. -/
theorem family [Finite X] (ha : Function.Involutive a) (hb : Function.Involutive b) (fa : ∀ x, a x ≠ x)
    (fb : ∀ x, b x ≠ x) (I : Set X) (hI : ∀ x, x ∈ I → b x ∈ I) (hoff : ∀ x, x ∉ I → b' x = b x)
    (H : ∀ v ∈ I, ∀ w ∈ I, Conn (Rn a b) v w → w = v ∨ w = b v) {x y : X} (h : Conn (Rn a b) x y) :
    Conn (Rn a b') x y := by
  obtain ⟨M, hM⟩ := ret ha hb fa fb I hI
  refine h.lift fun x y e => ?_
  rcases e with rfl | rfl
  · exact .of (.inl rfl)
  · by_cases hx : x ∈ I
    · obtain ⟨h1, h2, _, h3, _⟩ := hM x hx
      have := H x hx _ h1 (out_rn (fun _ _ => rfl) h3)
      rw [this.resolve_left h2] at h3
      exact out_rn hoff h3
    · exact .of (.inr (hoff x hx).symm)

/-- **Replacing.** Suppose `b` is changed only on `I`, and all of `I` is connected afterwards. Then what was
connected stays connected. -/
theorem replace (I : Set X) (hI : ∀ x, x ∈ I → b x ∈ I) (hoff : ∀ x, x ∉ I → b' x = b x)
    (H : ∀ v ∈ I, ∀ w ∈ I, Conn (Rn a b') v w) {x y : X} (h : Conn (Rn a b) x y) : Conn (Rn a b') x y := by
  refine h.lift fun x y e => ?_
  rcases e with rfl | rfl
  · exact .of (.inl rfl)
  · by_cases hx : x ∈ I
    · exact H _ hx _ (hI _ hx)
    · exact .of (.inr (hoff x hx).symm)
end

end FlipsK
