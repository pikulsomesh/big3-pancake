import Straight.State
import Girth6.Factor

/-! Leaving out the links of one point, and the Hamilton cycle that comes from one circle
(`STRAIGHT.md`, sections 1 and 2). -/

open Finset

set_option linter.unusedSectionVars false

namespace Straight

/-- A cubic graph on `E` whose vertices lie on disjoint hexagons: the links `τ` and the two perfect
matchings `α`, `β` of the hexagons. -/
structure Hexes (E : Type*) where
  τ : E → E
  α : E → E
  β : E → E
  ττ : ∀ x, τ (τ x) = x
  αα : ∀ x, α (α x) = x
  ββ : ∀ x, β (β x) = x
  braid : ∀ x, α (β (α x)) = β (α (β x))
  τ_ne : ∀ x, τ x ≠ x
  α_ne : ∀ x, α x ≠ x
  β_ne : ∀ x, β x ≠ x
  αβ_ne : ∀ x, α x ≠ β x
  o_ne : ∀ x, α (β (α x)) ≠ x
  τα_ne : ∀ x, τ x ≠ α x
  τβ_ne : ∀ x, τ x ≠ β x

namespace Hexes
variable {E : Type*} (Z : Hexes E)

/-- The opposite vertex of the hexagon. -/
def o (x : E) : E := Z.α (Z.β (Z.α x))

lemma oo (x : E) : Z.o (Z.o x) = x := by simp only [o, Z.αα, Z.ββ]

lemma o_eq (x : E) : Z.o x = Z.β (Z.α (Z.β x)) := Z.braid x

lemma oα (x : E) : Z.o (Z.α x) = Z.α (Z.β x) := by simp only [o, Z.αα]

lemma oβ (x : E) : Z.o (Z.β x) = Z.β (Z.α x) := by simp only [o_eq, Z.ββ]

lemma αo (x : E) : Z.α (Z.o x) = Z.β (Z.α x) := by simp only [o, Z.αα]

lemma βo (x : E) : Z.β (Z.o x) = Z.α (Z.β x) := by simp only [o_eq, Z.ββ]

/-- A union `P` of circles of links and diagonals that meets every hexagon in at most two
vertices, and the hexagons (`cr`) on which the pattern at `P` crosses. -/
structure Good (P cr : E → Prop) : Prop where
  Pτ : ∀ x, P x → P (Z.τ x)
  Po : ∀ x, P x → P (Z.o x)
  Pα : ∀ x, P x → ¬ P (Z.α x)
  Pβ : ∀ x, P x → ¬ P (Z.β x)
  crα : ∀ x, cr x → cr (Z.α x)
  crβ : ∀ x, cr x → cr (Z.β x)

open Classical in
/-- The pairing after the links of `P` are left out: diagonals, except on the hexagons that meet
`P`. There the other four vertices are joined through `P`, or directly if `cr` fails. -/
noncomputable def base (P cr : E → Prop) (x : E) : E :=
  if P x then Z.o x else if P (Z.α x) then (if cr x then Z.β (Z.α x) else Z.β x)
  else if P (Z.β x) then (if cr x then Z.α (Z.β x) else Z.α x) else Z.o x

variable {Z} {P cr : E → Prop} (W : Z.Good P cr)
include W

lemma Good.Po_iff {x : E} : P (Z.o x) ↔ P x :=
  ⟨fun h => by have := W.Po _ h; rwa [Z.oo] at this, W.Po x⟩

lemma Good.Pτ_iff {x : E} : P (Z.τ x) ↔ P x :=
  ⟨fun h => by have := W.Pτ _ h; rwa [Z.ττ] at this, W.Pτ x⟩

lemma Good.crα_iff {x : E} : cr (Z.α x) ↔ cr x :=
  ⟨fun h => by have := W.crα _ h; rwa [Z.αα] at this, W.crα x⟩

lemma Good.crβ_iff {x : E} : cr (Z.β x) ↔ cr x :=
  ⟨fun h => by have := W.crβ _ h; rwa [Z.ββ] at this, W.crβ x⟩

lemma Good.not_both {x : E} (h : P (Z.α x)) : ¬ P (Z.β x) := fun h' => by
  have h1 := W.Po _ h
  rw [Z.oα] at h1
  exact W.Pα _ h' h1

omit W in
lemma base_P {x : E} (h : P x) : Z.base P cr x = Z.o x := by simp [base, h]

lemma Good.base_α {x : E} (h : P (Z.α x)) (hc : cr x) : Z.base P cr x = Z.β (Z.α x) := by
  have : ¬ P x := fun h' => W.Pα _ h' h
  simp [base, h, this, hc]

lemma Good.base_α' {x : E} (h : P (Z.α x)) (hc : ¬ cr x) : Z.base P cr x = Z.β x := by
  have : ¬ P x := fun h' => W.Pα _ h' h
  simp [base, h, this, hc]

lemma Good.base_β {x : E} (h : P (Z.β x)) (hc : cr x) : Z.base P cr x = Z.α (Z.β x) := by
  have h1 : ¬ P x := fun h' => W.Pβ _ h' h
  have h2 : ¬ P (Z.α x) := fun h' => W.not_both h' h
  simp [base, h, h1, h2, hc]

lemma Good.base_β' {x : E} (h : P (Z.β x)) (hc : ¬ cr x) : Z.base P cr x = Z.α x := by
  have h1 : ¬ P x := fun h' => W.Pβ _ h' h
  have h2 : ¬ P (Z.α x) := fun h' => W.not_both h' h
  simp [base, h, h1, h2, hc]

omit W in
lemma base_free {x : E} (h1 : ¬ P x) (h2 : ¬ P (Z.α x)) (h3 : ¬ P (Z.β x)) :
    Z.base P cr x = Z.o x := by simp [base, h1, h2, h3]

lemma Good.base_base (x : E) : Z.base P cr (Z.base P cr x) = x := by
  by_cases h1 : P x
  · rw [base_P h1, base_P (W.Po _ h1), Z.oo]
  by_cases h2 : P (Z.α x)
  · by_cases hc : cr x
    · rw [W.base_α h2 hc, W.base_β (x := Z.β (Z.α x)) (by rwa [Z.ββ]) (W.crβ _ (W.crα _ hc)),
        Z.ββ, Z.αα]
    · rw [W.base_α' h2 hc, W.base_α' (x := Z.β x) (by rw [← Z.oα]; exact W.Po _ h2)
        (fun h => hc (W.crβ_iff.1 h)), Z.ββ]
  by_cases h3 : P (Z.β x)
  · by_cases hc : cr x
    · rw [W.base_β h3 hc, W.base_α (x := Z.α (Z.β x)) (by rwa [Z.αα]) (W.crα _ (W.crβ _ hc)),
        Z.αα, Z.ββ]
    · rw [W.base_β' h3 hc, W.base_β' (x := Z.α x) (by rw [← Z.oβ]; exact W.Po _ h3)
        (fun h => hc (W.crα_iff.1 h)), Z.αα]
  rw [base_free h1 h2 h3, base_free (fun h => h1 (W.Po_iff.1 h)), Z.oo]
  · rw [Z.αo, ← Z.oβ]; exact fun h => h3 (W.Po_iff.1 h)
  · rw [Z.βo, ← Z.oα]; exact fun h => h2 (W.Po_iff.1 h)

lemma Good.base_ne (x : E) : Z.base P cr x ≠ x := by
  by_cases h1 : P x
  · rw [base_P h1]; exact Z.o_ne x
  by_cases h2 : P (Z.α x)
  · by_cases hc : cr x
    · rw [W.base_α h2 hc]; intro h
      have := congrArg Z.β h
      rw [Z.ββ] at this; exact Z.αβ_ne _ this
    · rw [W.base_α' h2 hc]; exact Z.β_ne _
  by_cases h3 : P (Z.β x)
  · by_cases hc : cr x
    · rw [W.base_β h3 hc]; intro h
      have := congrArg Z.α h
      rw [Z.αα] at this; exact Z.αβ_ne _ this.symm
    · rw [W.base_β' h3 hc]; exact Z.α_ne _
  rw [base_free h1 h2 h3]; exact Z.o_ne x

/-- The hexagons that do not meet `P` are free. -/
def Free (Z : Hexes E) (P : E → Prop) (x : E) : Prop := ¬ P x ∧ ¬ P (Z.α x) ∧ ¬ P (Z.β x)

/-- The two pairings after the links of `P` are left out. -/
noncomputable def Good.sys : Sys E where
  τ := Z.τ
  α := Z.α
  β := Z.β
  b := Z.base P cr
  Fr := Z.Free P
  ττ := Z.ττ
  τ_ne := Z.τ_ne
  bb := W.base_base
  b_ne := W.base_ne
  αα x _ := Z.αα x
  ββ x _ := Z.ββ x
  Frα x h := ⟨h.2.1, by rw [Z.αα]; exact h.1, by rw [← Z.oβ, W.Po_iff]; exact h.2.2⟩
  Frβ x h := ⟨h.2.2, by rw [← Z.oα, W.Po_iff]; exact h.2.1, by rw [Z.ββ]; exact h.1⟩
  braid x _ := Z.braid x
  α_ne x _ := Z.α_ne x
  β_ne x _ := Z.β_ne x
  αβ_ne x _ := Z.αβ_ne x
  b_eq x h := base_free h.1 h.2.1 h.2.2

end Hexes

/-! ### From one circle to a Hamilton cycle -/

/-- A graph in which every vertex `x` has two partners `u x`, `w x`, such that only constant
functions respect them, has a Hamilton cycle. -/
theorem ham_of_partners {E : Type*} [Fintype E] [DecidableEq E] (X : SimpleGraph E) (u w : E → E)
    (hu : ∀ x, X.Adj x (u x)) (hw : ∀ x, X.Adj x (w x)) (hne : ∀ x, u x ≠ w x)
    (hsu : ∀ x, x = u (u x) ∨ x = w (u x)) (hsw : ∀ x, x = u (w x) ∨ x = w (w x))
    (hcon : ∀ f : E → ZMod 2, (∀ x, f (u x) = f x) → (∀ x, f (w x) = f x) → ∀ x y, f x = f y)
    (v : E) : ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  classical
  let A : SimpleGraph E :=
    { Adj := fun x y => y = u x ∨ y = w x
      symm := ⟨by
        rintro x y (rfl | rfl)
        exacts [hsu x, hsw x]⟩
      loopless := ⟨by
        rintro x (h | h)
        · exact (hu x).ne h
        · exact (hw x).ne h⟩ }
  have hA : ∀ x y, A.Adj x y ↔ y = u x ∨ y = w x := fun _ _ => Iff.rfl
  have hle : A ≤ X := by
    rintro x y (rfl | rfl)
    exacts [hu x, hw x]
  have hnb : ∀ x, A.neighborSet x = {u x, w x} := fun x => by
    ext y; simp [SimpleGraph.mem_neighborSet, hA]
  refine Girth6.ham_cycle hle (fun x _ => ?_) (fun x => ⟨u x, Or.inl rfl⟩) v fun z => ?_
  · rw [hnb]; exact Set.ncard_pair (hne x)
  · have hstep : ∀ x y, A.Adj x y →
        (if A.Reachable v y then (1 : ZMod 2) else 0) = if A.Reachable v x then 1 else 0 := by
      intro x y h
      have : A.Reachable v y ↔ A.Reachable v x :=
        ⟨fun h' => h'.trans h.symm.reachable, fun h' => h'.trans h.reachable⟩
      simp only [this]
    have h1 := hcon (fun x => if A.Reachable v x then 1 else 0) (fun x => hstep x _ (Or.inl rfl))
      (fun x => hstep x _ (Or.inr rfl)) z v
    by_contra h2
    simp only [h2, ite_false, SimpleGraph.Reachable.refl, ite_true] at h1
    exact absurd h1 (by decide)

namespace Hexes
variable {E : Type*} [Fintype E] [DecidableEq E] {Z : Hexes E} {P : E → Prop}

/-- **From one circle to a Hamilton cycle.** The links of `P` are left out, every other hexagon is in
one of its two states, and the circle through the vertices off `P` is only one. -/
theorem Good.ham (W : Z.Good P fun _ => True) {st : E → Fin 3} (hs : W.sys.Inv st)
    (h2 : ∀ x, Z.Free P x → st x ≠ 2) (h : W.sys.OC P st) (X : SimpleGraph E)
    (hτ : ∀ x, X.Adj x (Z.τ x)) (hα : ∀ x, X.Adj x (Z.α x)) (hβ : ∀ x, X.Adj x (Z.β x)) (v : E) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  classical
  have key : ∀ x, ¬ P x → ¬ P (Z.α x) → ¬ P (Z.β x) →
      (W.sys.pair st x = Z.α x ∨ W.sys.pair st x = Z.β x) ∧ Z.Free P (W.sys.pair st x) := by
    intro x h1 h3 h4
    have hF : W.sys.Fr x := ⟨h1, h3, h4⟩
    rcases Sys.fin3 (st x) with h0 | h0 | h0
    · rw [Sys.pair_zero hF h0]; exact ⟨Or.inl rfl, W.sys.Frα _ hF⟩
    · rw [Sys.pair_one hF h0]; exact ⟨Or.inr rfl, W.sys.Frβ _ hF⟩
    · exact absurd h0 (h2 x hF)
  let u : E → E := fun x => if P x then Z.α x else Z.τ x
  let w : E → E := fun x => if P x then Z.β x else if P (Z.α x) then Z.α x else
    if P (Z.β x) then Z.β x else W.sys.pair st x
  have u1 : ∀ {x}, P x → u x = Z.α x := fun h => by simp only [u, h, ite_true]
  have u2 : ∀ {x}, ¬ P x → u x = Z.τ x := fun h => by simp only [u, h, ite_false]
  have w1 : ∀ {x}, P x → w x = Z.β x := fun h => by simp only [w, h, ite_true]
  have w2 : ∀ {x}, ¬ P x → P (Z.α x) → w x = Z.α x := fun h h' => by
    simp only [w, h, h', ite_true, ite_false]
  have w3 : ∀ {x}, ¬ P x → P (Z.β x) → w x = Z.β x := fun {x} h h' => by
    have h'' : ¬ P (Z.α x) := fun h1 => W.not_both h1 h'
    simp only [w, h, h', h'', ite_true, ite_false]
  have w4 : ∀ {x}, ¬ P x → ¬ P (Z.α x) → ¬ P (Z.β x) → w x = W.sys.pair st x := fun h h' h'' => by
    simp only [w, h, h', h'', ite_false]
  have hwc : ∀ x, w x = Z.α x ∨ w x = Z.β x := by
    intro x
    by_cases h1 : P x
    · exact Or.inr (w1 h1)
    by_cases h3 : P (Z.α x)
    · exact Or.inl (w2 h1 h3)
    by_cases h4 : P (Z.β x)
    · exact Or.inr (w3 h1 h4)
    rw [w4 h1 h3 h4]; exact (key x h1 h3 h4).1
  refine ham_of_partners X u w (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (fun f fu fw => ?_) v
  · by_cases h1 : P x
    · rw [u1 h1]; exact hα x
    · rw [u2 h1]; exact hτ x
  · rcases hwc x with h1 | h1 <;> rw [h1]
    exacts [hα x, hβ x]
  · by_cases h1 : P x
    · rw [u1 h1, w1 h1]; exact Z.αβ_ne x
    · rw [u2 h1]
      rcases hwc x with h3 | h3 <;> rw [h3]
      exacts [Z.τα_ne x, Z.τβ_ne x]
  · by_cases h1 : P x
    · right; rw [u1 h1, w2 (W.Pα _ h1) (by rwa [Z.αα]), Z.αα]
    · left; rw [u2 h1, u2 (fun h => h1 (W.Pτ_iff.1 h)), Z.ττ]
  · by_cases h1 : P x
    · right; rw [w1 h1, w3 (W.Pβ _ h1) (by rwa [Z.ββ]), Z.ββ]
    by_cases h3 : P (Z.α x)
    · left; rw [w2 h1 h3, u1 h3, Z.αα]
    by_cases h4 : P (Z.β x)
    · right; rw [w3 h1 h4, w1 h4, Z.ββ]
    · right
      obtain ⟨h5, h6, h7⟩ := (key x h1 h3 h4).2
      rw [w4 h1 h3 h4, w4 h5 h6 h7, Sys.pair_pair hs]
  · -- a function that respects the partners is constant
    have h3 := h (fun x => if P x then 0 else f x) (fun x => ?_) (fun x => ?_)
    · have h4 : ∀ x, ∃ y, ¬ P y ∧ f y = f x := fun x => by
        by_cases h1 : P x
        · exact ⟨Z.α x, W.Pα _ h1, by have := fu x; rwa [u1 h1] at this⟩
        · exact ⟨x, h1, rfl⟩
      intro x y
      obtain ⟨x', hx, hx'⟩ := h4 x
      obtain ⟨y', hy, hy'⟩ := h4 y
      have := h3 x' y' hx hy
      simp only [hx, hy, ite_false] at this
      rw [← hx', ← hy', this]
    · change (if P (Z.τ x) then 0 else f (Z.τ x)) = if P x then 0 else f x
      by_cases h1 : P x
      · simp only [h1, W.Pτ _ h1, ite_true]
      · have h4 := fu x
        rw [u2 h1] at h4
        simp only [h1, W.Pτ_iff, ite_false, h4]
    · change (if P (W.sys.pair st x) then 0 else f (W.sys.pair st x)) = if P x then 0 else f x
      by_cases hF : Z.Free P x
      · have h4 := fw x
        rw [w4 hF.1 hF.2.1 hF.2.2] at h4
        simp only [hF.1, (key x hF.1 hF.2.1 hF.2.2).2.1, ite_false, h4]
      have hb : W.sys.pair st x = Z.base P (fun _ => True) x := Sys.pair_out (Y := W.sys) hF
      rw [hb]
      by_cases h1 : P x
      · rw [base_P h1]; simp only [h1, W.Po _ h1, ite_true]
      by_cases h3 : P (Z.α x)
      · rw [W.base_α h3 trivial]
        have h4 := fw x
        have h5 := fw (Z.α x)
        rw [w2 h1 h3] at h4
        rw [w1 h3] at h5
        simp only [h1, W.Pβ _ h3, ite_false, h5, h4]
      by_cases h4 : P (Z.β x)
      · rw [W.base_β h4 trivial]
        have h5 := fw x
        have h6 := fu (Z.β x)
        rw [w3 h1 h4] at h5
        rw [u1 h4] at h6
        simp only [h1, W.Pα _ h4, ite_false, h5, h6]
      · exact absurd ⟨h1, h3, h4⟩ hF

end Hexes

end Straight
