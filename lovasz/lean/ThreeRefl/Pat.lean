import Straight.Explode

/-! Leaving out the links of a closed curve that uses two kinds of hexagons: two opposite vertices of the
hexagon lose their links, or two vertices that are joined by an `α`-edge (`THREE_ORDERS.md`, section 6). -/

open Finset

set_option linter.unusedSectionVars false

namespace ThreeRefl

open Straight

variable {E : Type*}

/-- The vertices `Q` that lose their links. On every hexagon that meets `Q` these are two opposite
vertices, or, for the vertices in `A`, two vertices joined by an `α`-edge. -/
structure Pat (Z : Hexes E) (Q A : E → Prop) : Prop where
  Qτ : ∀ x, Q x → Q (Z.τ x)
  AQ : ∀ x, A x → Q x
  Aα : ∀ x, A x → A (Z.α x)
  Aβ : ∀ x, A x → ¬ Q (Z.β x)
  Ao : ∀ x, A x → ¬ Q (Z.o x)
  Io : ∀ x, Q x → ¬ A x → Q (Z.o x)
  Iα : ∀ x, Q x → ¬ A x → ¬ Q (Z.α x)
  Iβ : ∀ x, Q x → ¬ A x → ¬ Q (Z.β x)

open Classical in
/-- The pairing after the links of `Q` are left out: diagonals, except next to `Q`, where the other
vertices are joined through `Q`, or by the edge that is left. -/
noncomputable def base (Z : Hexes E) (Q A : E → Prop) (x : E) : E :=
  if Q x then (if A x then Z.α x else Z.o x)
  else if Q (Z.α x) then Z.β (Z.α x)
  else if Q (Z.β x) ∧ ¬ A (Z.β x) then Z.α (Z.β x)
  else if A (Z.o x) then Z.β x else Z.o x

/-- The hexagons that do not meet `Q` are free. -/
def Free (Z : Hexes E) (Q : E → Prop) (x : E) : Prop :=
  ¬ Q x ∧ ¬ Q (Z.α x) ∧ ¬ Q (Z.β x) ∧ ¬ Q (Z.o x)

namespace Pat
variable {Z : Hexes E} {Q A : E → Prop} (W : Pat Z Q A)
include W

lemma Qτ_iff {x : E} : Q (Z.τ x) ↔ Q x :=
  ⟨fun h => by have := W.Qτ _ h; rwa [Z.ττ] at this, W.Qτ x⟩

lemma nQβ {x : E} (h : Q x) : ¬ Q (Z.β x) := by
  by_cases hA : A x
  exacts [W.Aβ x hA, W.Iβ x h hA]

lemma nA {x : E} (h : ¬ Q x) : ¬ A (Z.α x) := fun h' => h (by
  have := W.AQ _ (W.Aα _ h')
  rwa [Z.αα] at this)

/-- A vertex `α (β x)` in `Q` comes with `α x` or `β x`. -/
lemma Qαβ {x : E} (h : Q (Z.α (Z.β x))) : Q (Z.α x) ∨ A (Z.β x) := by
  by_cases hA : A (Z.α (Z.β x))
  · right; have := W.Aα _ hA; rwa [Z.αα] at this
  · left; have := W.Io _ h hA; rwa [Z.oα, Z.ββ] at this

/-- A vertex `β (α x)` in `Q` comes with `β x` or the opposite vertex of `x`. -/
lemma Qβα {x : E} (h : Q (Z.β (Z.α x))) : (Q (Z.β x) ∧ ¬ A (Z.β x)) ∨ A (Z.o x) := by
  by_cases hA : A (Z.β (Z.α x))
  · right; exact W.Aα _ hA
  · left
    have h1 := W.Io _ h hA
    rw [Z.oβ, Z.αα] at h1
    refine ⟨h1, fun h2 => ?_⟩
    have := W.Ao _ h2
    rw [Z.oβ] at this; exact this h

lemma Qo {x : E} (h : ¬ Q x) (h' : Q (Z.o x)) : A (Z.o x) := by
  by_contra hA
  have := W.Io _ h' hA
  rw [Z.oo] at this; exact h this

omit W in
lemma base_A {x : E} (h : Q x) (hA : A x) : base Z Q A x = Z.α x := by simp [base, h, hA]

omit W in
lemma base_I {x : E} (h : Q x) (hA : ¬ A x) : base Z Q A x = Z.o x := by simp [base, h, hA]

omit W in
lemma base_α {x : E} (h : ¬ Q x) (h1 : Q (Z.α x)) : base Z Q A x = Z.β (Z.α x) := by simp [base, h, h1]

omit W in
lemma base_β {x : E} (h : ¬ Q x) (h1 : ¬ Q (Z.α x)) (h2 : Q (Z.β x)) (h3 : ¬ A (Z.β x)) :
    base Z Q A x = Z.α (Z.β x) := by simp [base, h, h1, h2, h3]

lemma base_o {x : E} (h : A (Z.o x)) : base Z Q A x = Z.β x ∧ ¬ Q x ∧ ¬ Q (Z.α x) ∧ ¬ Q (Z.β x) := by
  have h1 : ¬ Q x := by have := W.Ao _ h; rwa [Z.oo] at this
  have h2 : ¬ Q (Z.β x) := by
    have := W.Ao _ (W.Aα _ h)
    rwa [Z.oα, Z.βo, Z.αα] at this
  have h3 : ¬ Q (Z.α x) := by
    have := W.Aβ _ (W.Aα _ h)
    rwa [Z.αo, Z.ββ] at this
  exact ⟨by simp [base, h, h1, h2, h3], h1, h3, h2⟩

omit W in
lemma base_else {x : E} (h : ¬ Q x) (h1 : ¬ Q (Z.α x)) (h2 : ¬ (Q (Z.β x) ∧ ¬ A (Z.β x)))
    (h3 : ¬ A (Z.o x)) : base Z Q A x = Z.o x := by
  simp only [base, h, h1, h2, h3, ite_false]

/-- The five cases of a vertex. -/
lemma cases (x : E) : (Q x ∧ A x) ∨ (Q x ∧ ¬ A x) ∨ (¬ Q x ∧ Q (Z.α x)) ∨
    (¬ Q x ∧ ¬ Q (Z.α x) ∧ Q (Z.β x) ∧ ¬ A (Z.β x)) ∨ A (Z.o x) ∨
    (¬ Q x ∧ ¬ Q (Z.α x) ∧ ¬ (Q (Z.β x) ∧ ¬ A (Z.β x)) ∧ ¬ A (Z.o x)) := by tauto

lemma base_base (x : E) : base Z Q A (base Z Q A x) = x := by
  rcases W.cases x with ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, h1⟩ | ⟨h, h1, h2, h3⟩ | h | ⟨h, h1, h2, h3⟩
  · rw [base_A h hA, base_A (W.AQ _ (W.Aα _ hA)) (W.Aα _ hA), Z.αα]
  · rw [base_I h hA, base_I (W.Io _ h hA) fun h' => W.Ao _ h' (by rwa [Z.oo]), Z.oo]
  · have hA := W.nA h
    rw [base_α h h1, base_β (W.nQβ h1) (fun h' => ?_) (by rwa [Z.ββ]) (by rwa [Z.ββ]), Z.ββ, Z.αα]
    rcases W.Qαβ h' with h2 | h2
    · rw [Z.αα] at h2; exact h h2
    · exact W.nQβ h1 (W.AQ _ h2)
  · rw [base_β h h1 h2 h3, base_α (W.Iα _ h2 h3) (by rwa [Z.αα]), Z.αα, Z.ββ]
  · obtain ⟨e, -⟩ := W.base_o h
    have h' : A (Z.o (Z.β x)) := by
      have := W.Aα _ h
      rwa [Z.αo, ← Z.oβ] at this
    rw [e, (W.base_o h').1, Z.ββ]
  · rw [base_else h h1 h2 h3, base_else (fun h' => h3 (W.Qo h h')) (fun h' => ?_) (fun h' => ?_)
      (fun h' => ?_), Z.oo]
    · rw [Z.αo] at h'
      exact (W.Qβα h').elim h2 h3
    · rw [Z.βo] at h'
      have := W.Io _ h'.1 h'.2
      rw [Z.oα, Z.ββ] at this; exact h1 this
    · rw [Z.oo] at h'; exact h (W.AQ _ h')

omit W in
lemma βα_ne (x : E) : Z.β (Z.α x) ≠ x := fun h => by
  have := congrArg Z.β h
  rw [Z.ββ] at this; exact Z.αβ_ne _ this

omit W in
lemma αβ_ne' (x : E) : Z.α (Z.β x) ≠ x := fun h => by
  have := congrArg Z.α h
  rw [Z.αα] at this; exact Z.αβ_ne _ this.symm

lemma base_ne (x : E) : base Z Q A x ≠ x := by
  rcases W.cases x with ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, h1⟩ | ⟨h, h1, h2, h3⟩ | h | ⟨h, h1, h2, h3⟩
  · rw [base_A h hA]; exact Z.α_ne x
  · rw [base_I h hA]; exact Z.o_ne x
  · rw [base_α h h1]; exact βα_ne x
  · rw [base_β h h1 h2 h3]; exact αβ_ne' x
  · rw [(W.base_o h).1]; exact Z.β_ne x
  · rw [base_else h h1 h2 h3]; exact Z.o_ne x

lemma free_α {x : E} (h : Free Z Q x) : Free Z Q (Z.α x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, by rwa [Z.αα], fun h => ?_, fun h => ?_⟩
  · rcases W.Qβα h with h | h
    exacts [h3 h.1, h4 (W.AQ _ h)]
  · rw [Z.oα] at h
    rcases W.Qαβ h with h | h
    exacts [h2 h, h3 (W.AQ _ h)]

lemma free_β {x : E} (h : Free Z Q x) : Free Z Q (Z.β x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h3, fun h => ?_, by rwa [Z.ββ], fun h => ?_⟩
  · rcases W.Qαβ h with h | h
    exacts [h2 h, h3 (W.AQ _ h)]
  · rw [Z.oβ] at h
    rcases W.Qβα h with h | h
    exacts [h3 h.1, h4 (W.AQ _ h)]

lemma base_free {x : E} (h : Free Z Q x) : base Z Q A x = Z.o x :=
  base_else h.1 h.2.1 (fun h' => h.2.2.1 h'.1) fun h' => h.2.2.2 (W.AQ _ h')

/-- The two pairings after the links of `Q` are left out. -/
noncomputable def sys : Sys E where
  τ := Z.τ
  α := Z.α
  β := Z.β
  b := base Z Q A
  Fr := Free Z Q
  ττ := Z.ττ
  τ_ne := Z.τ_ne
  bb := W.base_base
  b_ne := W.base_ne
  αα x _ := Z.αα x
  ββ x _ := Z.ββ x
  Frα _ h := W.free_α h
  Frβ _ h := W.free_β h
  braid x _ := Z.braid x
  α_ne x _ := Z.α_ne x
  β_ne x _ := Z.β_ne x
  αβ_ne x _ := Z.αβ_ne x
  b_eq _ h := W.base_free h

/-- **From one circle to a Hamilton cycle.** The links of `Q` are left out, every free hexagon is in one of
its two states, and the circle through the vertices off `Q` is only one. -/
theorem ham [Fintype E] [DecidableEq E] {st : E → Fin 3} (hs : W.sys.Inv st)
    (h2 : ∀ x, Free Z Q x → st x ≠ 2) (h : W.sys.OC Q st) (X : SimpleGraph E)
    (hτ : ∀ x, X.Adj x (Z.τ x)) (hα : ∀ x, X.Adj x (Z.α x)) (hβ : ∀ x, X.Adj x (Z.β x)) (v : E) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  classical
  have key : ∀ x, Free Z Q x →
      (W.sys.pair st x = Z.α x ∨ W.sys.pair st x = Z.β x) ∧ Free Z Q (W.sys.pair st x) := by
    intro x hF
    have hF' : W.sys.Fr x := hF
    rcases Sys.fin3 (st x) with h0 | h0 | h0
    · rw [Sys.pair_zero hF' h0]; exact ⟨Or.inl rfl, W.free_α hF⟩
    · rw [Sys.pair_one hF' h0]; exact ⟨Or.inr rfl, W.free_β hF⟩
    · exact absurd h0 (h2 x hF)
  let u : E → E := fun x => if Q x then Z.α x else Z.τ x
  let w : E → E := fun x => if Q x then Z.β x else if Q (Z.α x) then Z.α x else
    if Q (Z.β x) ∨ A (Z.o x) then Z.β x else W.sys.pair st x
  have u1 : ∀ {x}, Q x → u x = Z.α x := fun h => by simp only [u, h, ite_true]
  have u2 : ∀ {x}, ¬ Q x → u x = Z.τ x := fun h => by simp only [u, h, ite_false]
  have w1 : ∀ {x}, Q x → w x = Z.β x := fun h => by simp only [w, h, ite_true]
  have w2 : ∀ {x}, ¬ Q x → Q (Z.α x) → w x = Z.α x := fun h h' => by
    simp only [w, h, h', ite_true, ite_false]
  have w3 : ∀ {x}, ¬ Q x → ¬ Q (Z.α x) → Q (Z.β x) ∨ A (Z.o x) → w x = Z.β x := fun {x} h h' h'' => by
    simp only [w, h, h', h'', ite_true, ite_false]
  have w4 : ∀ {x}, Free Z Q x → w x = W.sys.pair st x := fun {x} h => by
    have h1 : ¬ (Q (Z.β x) ∨ A (Z.o x)) := fun h' => h'.elim h.2.2.1 fun h' => h.2.2.2 (W.AQ _ h')
    simp only [w, h.1, h.2.1, h1, ite_false]
  have hfree : ∀ {x}, ¬ Q x → ¬ Q (Z.α x) → ¬ (Q (Z.β x) ∨ A (Z.o x)) → Free Z Q x :=
    fun h1 h3 h4 => ⟨h1, h3, fun h => h4 (Or.inl h), fun h => h4 (Or.inr (W.Qo h1 h))⟩
  have hwc : ∀ x, w x = Z.α x ∨ w x = Z.β x := by
    intro x
    by_cases h1 : Q x
    · exact Or.inr (w1 h1)
    by_cases h3 : Q (Z.α x)
    · exact Or.inl (w2 h1 h3)
    by_cases h4 : Q (Z.β x) ∨ A (Z.o x)
    · exact Or.inr (w3 h1 h3 h4)
    rw [w4 (hfree h1 h3 h4)]; exact (key x (hfree h1 h3 h4)).1
  refine ham_of_partners X u w (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (fun f fu fw => ?_) v
  · by_cases h1 : Q x
    · rw [u1 h1]; exact hα x
    · rw [u2 h1]; exact hτ x
  · rcases hwc x with h1 | h1 <;> rw [h1]
    exacts [hα x, hβ x]
  · by_cases h1 : Q x
    · rw [u1 h1, w1 h1]; exact Z.αβ_ne x
    · rw [u2 h1]
      rcases hwc x with h3 | h3 <;> rw [h3]
      exacts [Z.τα_ne x, Z.τβ_ne x]
  · by_cases h1 : Q x
    · by_cases hA : A x
      · left; rw [u1 h1, u1 (W.AQ _ (W.Aα _ hA)), Z.αα]
      · right; rw [u1 h1, w2 (W.Iα _ h1 hA) (by rwa [Z.αα]), Z.αα]
    · left; rw [u2 h1, u2 (fun h => h1 (W.Qτ_iff.1 h)), Z.ττ]
  · by_cases h1 : Q x
    · right
      rw [w1 h1, w3 (W.nQβ h1) (fun h3 => ?_) (Or.inl (by rwa [Z.ββ])), Z.ββ]
      rcases W.Qαβ h3 with h4 | h4
      · by_cases hA : A x
        · have := W.Ao _ (W.Aα _ hA)
          rw [Z.oα] at this; exact this h3
        · exact W.Iα _ h1 hA h4
      · exact W.nQβ h1 (W.AQ _ h4)
    by_cases h3 : Q (Z.α x)
    · left; rw [w2 h1 h3, u1 h3, Z.αα]
    by_cases h4 : Q (Z.β x)
    · right; rw [w3 h1 h3 (Or.inl h4), w1 h4, Z.ββ]
    by_cases h5 : A (Z.o x)
    · right
      have h' : A (Z.o (Z.β x)) := by
        have := W.Aα _ h5
        rwa [Z.αo, ← Z.oβ] at this
      obtain ⟨-, -, h6, -⟩ := W.base_o h'
      rw [w3 h1 h3 (Or.inr h5), w3 h4 h6 (Or.inr h'), Z.ββ]
    · right
      have hF := hfree h1 h3 (by tauto)
      rw [w4 hF, w4 (key x hF).2, Sys.pair_pair hs]
  · -- a function that respects the partners is constant
    have h3 := h (fun x => if Q x then 0 else f x) (fun x => ?_) (fun x => ?_)
    · have h4 : ∀ x, ∃ y, ¬ Q y ∧ f y = f x := fun x => by
        by_cases h1 : Q x
        · exact ⟨Z.β x, W.nQβ h1, by have := fw x; rwa [w1 h1] at this⟩
        · exact ⟨x, h1, rfl⟩
      intro x y
      obtain ⟨x', hx, hx'⟩ := h4 x
      obtain ⟨y', hy, hy'⟩ := h4 y
      have := h3 x' y' hx hy
      simp only [hx, hy, ite_false] at this
      rw [← hx', ← hy', this]
    · change (if Q (Z.τ x) then 0 else f (Z.τ x)) = if Q x then 0 else f x
      by_cases h1 : Q x
      · simp only [h1, W.Qτ _ h1, ite_true]
      · have h4 := fu x
        rw [u2 h1] at h4
        simp only [h1, W.Qτ_iff, ite_false, h4]
    · change (if Q (W.sys.pair st x) then 0 else f (W.sys.pair st x)) = if Q x then 0 else f x
      by_cases hF : Free Z Q x
      · have h4 := fw x
        rw [w4 hF] at h4
        simp only [hF.1, (key x hF).2.1, ite_false, h4]
      have hb : W.sys.pair st x = base Z Q A x := Sys.pair_out (Y := W.sys) hF
      rw [hb]
      rcases W.cases x with ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, h1⟩ | ⟨h, h1, h2, h3⟩ | h | ⟨h, h1, h2, h3⟩
      · rw [base_A h hA]; simp only [h, W.AQ _ (W.Aα _ hA), ite_true]
      · rw [base_I h hA]; simp only [h, W.Io _ h hA, ite_true]
      · rw [base_α h h1]
        have h4 := fw x
        have h5 := fw (Z.α x)
        rw [w2 h h1] at h4
        rw [w1 h1] at h5
        simp only [h, W.nQβ h1, ite_false, h5, h4]
      · rw [base_β h h1 h2 h3]
        have h5 := fw x
        have h6 := fu (Z.β x)
        rw [w3 h h1 (Or.inl h2)] at h5
        rw [u1 h2] at h6
        simp only [h, W.Iα _ h2 h3, ite_false, h5, h6]
      · obtain ⟨e, h1, h3, h4⟩ := W.base_o h
        rw [e]
        have h5 := fw x
        rw [w3 h1 h3 (Or.inr h)] at h5
        simp only [h1, h4, ite_false, h5]
      · have h4 : Q (Z.β x) := by
          by_contra h4
          exact hF (hfree h h1 (by tauto))
        have hA : A (Z.β x) := by tauto
        rw [base_else h h1 h2 h3]
        have h5 := fw x
        have h6 := fu (Z.β x)
        have h7 := fw (Z.α (Z.β x))
        have h8 := W.Aα _ hA
        rw [w3 h h1 (Or.inl h4)] at h5
        rw [u1 h4] at h6
        rw [w1 (W.AQ _ h8), ← Z.o_eq] at h7
        have h9 : ¬ Q (Z.o x) := fun h9 => h3 (W.Qo h h9)
        simp only [h, h9, ite_false, h5, h6, h7]

end Pat

end ThreeRefl
