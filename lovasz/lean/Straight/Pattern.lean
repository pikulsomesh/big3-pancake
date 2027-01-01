import Straight.Main

/-! The pairing and the Hamilton cycle for a switch along a closed chain of hexagons (`STRAIGHT.md`,
section 6). Every vertex is on two hexagons and is written twice, as in `Straight.Flags`.

The hexagons of the chain are of two kinds, `A` and `B`. `P` are the copies of the vertices of the chain;
on every hexagon of the chain they are the two ends of one `β`-edge. In the 2-factor, the hexagons of
`A` have the three `α`-edges and this `β`-edge, and those of `B` the other two `β`-edges. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

/-- The hexagons `A`, `B` of a chain, and the copies `P` of its vertices. -/
structure Pattern {E : Type*} (Z : Hexes E) (P A B : E → Prop) : Prop where
  Pτ : ∀ x, P x → P (Z.τ x)
  Pβ : ∀ x, P x → P (Z.β x)
  Pα : ∀ x, P x → ¬ P (Z.α x)
  Aα : ∀ x, A x → A (Z.α x)
  Aβ : ∀ x, A x → A (Z.β x)
  Bα : ∀ x, B x → B (Z.α x)
  Bβ : ∀ x, B x → B (Z.β x)
  AB : ∀ x, A x → ¬ B x
  PAB : ∀ x, P x → A x ∨ B x
  Aτ : ∀ x, P x → A x → B (Z.τ x)
  Bτ : ∀ x, P x → B x → A (Z.τ x)

/-- The pairing off `P` that the edges on the hexagons of the chain give, and diagonals elsewhere. -/
noncomputable def cbase {E : Type*} (Z : Hexes E) (P A B : E → Prop) (x : E) : E :=
  if B x then Z.β x else if A x then (if P x then Z.β x else if P (Z.α x) then Z.o x else Z.α x)
  else Z.o x

namespace Pattern

section Basic
variable {E : Type*} {Z : Hexes E} {P A B : E → Prop} (W : Pattern Z P A B)
include W

lemma Pτ_iff {x : E} : P (Z.τ x) ↔ P x :=
  ⟨fun h => by have := W.Pτ _ h; rwa [Z.ττ] at this, W.Pτ x⟩
lemma Pβ_iff {x : E} : P (Z.β x) ↔ P x :=
  ⟨fun h => by have := W.Pβ _ h; rwa [Z.ββ] at this, W.Pβ x⟩
lemma Aα_iff {x : E} : A (Z.α x) ↔ A x :=
  ⟨fun h => by have := W.Aα _ h; rwa [Z.αα] at this, W.Aα x⟩
lemma Aβ_iff {x : E} : A (Z.β x) ↔ A x :=
  ⟨fun h => by have := W.Aβ _ h; rwa [Z.ββ] at this, W.Aβ x⟩
lemma Bα_iff {x : E} : B (Z.α x) ↔ B x :=
  ⟨fun h => by have := W.Bα _ h; rwa [Z.αα] at this, W.Bα x⟩
lemma Bβ_iff {x : E} : B (Z.β x) ↔ B x :=
  ⟨fun h => by have := W.Bβ _ h; rwa [Z.ββ] at this, W.Bβ x⟩
lemma Ao_iff {x : E} : A (Z.o x) ↔ A x := by unfold Hexes.o; rw [W.Aα_iff, W.Aβ_iff, W.Aα_iff]
lemma Bo_iff {x : E} : B (Z.o x) ↔ B x := by unfold Hexes.o; rw [W.Bα_iff, W.Bβ_iff, W.Bα_iff]

lemma base_B {x : E} (h : B x) : cbase Z P A B x = Z.β x := by simp [cbase, h]
lemma base_AP {x : E} (h : A x) (h1 : P x) : cbase Z P A B x = Z.β x := by
  simp [cbase, h, h1]
lemma base_A {x : E} (h : A x) (h1 : ¬ P x) (h2 : ¬ P (Z.α x)) : cbase Z P A B x = Z.α x := by
  simp [cbase, W.AB x h, h, h1, h2]
lemma base_Ao {x : E} (h : A x) (h2 : P (Z.α x)) : cbase Z P A B x = Z.o x := by
  have h1 : ¬ P x := fun h1 => W.Pα x h1 h2
  simp [cbase, W.AB x h, h, h1, h2]
omit W in
lemma base_free {x : E} (h : ¬ A x) (h' : ¬ B x) : cbase Z P A B x = Z.o x := by simp [cbase, h, h']

/-- Opposite vertices of a vertex next to `P`. -/
lemma Po {x : E} (h : P (Z.α x)) : ¬ P (Z.o x) ∧ P (Z.α (Z.o x)) := by
  have h1 : P (Z.α (Z.o x)) := by rw [Z.αo]; exact W.Pβ _ h
  exact ⟨fun h2 => W.Pα _ h2 h1, h1⟩

lemma base_base (x : E) : cbase Z P A B (cbase Z P A B x) = x := by
  by_cases hB : B x
  · rw [W.base_B hB, W.base_B (W.Bβ _ hB), Z.ββ]
  by_cases hA : A x
  · by_cases h1 : P x
    · rw [W.base_AP hA h1, W.base_AP (W.Aβ _ hA) (W.Pβ _ h1), Z.ββ]
    by_cases h2 : P (Z.α x)
    · rw [W.base_Ao hA h2, W.base_Ao (W.Ao_iff.2 hA) (W.Po h2).2, Z.oo]
    · rw [W.base_A hA h1 h2, W.base_A (W.Aα _ hA) h2 (by rwa [Z.αα]), Z.αα]
  · rw [base_free hA hB, base_free (fun h => hA (W.Ao_iff.1 h)) (fun h => hB (W.Bo_iff.1 h)), Z.oo]

lemma base_ne (x : E) : cbase Z P A B x ≠ x := by
  unfold cbase
  split_ifs
  exacts [Z.β_ne x, Z.β_ne x, Z.o_ne x, Z.α_ne x, Z.o_ne x]

/-- The two pairings for a chain. The hexagons outside the chain are free. -/
noncomputable def sys : Sys E where
  τ := Z.τ
  α := Z.α
  β := Z.β
  b := cbase Z P A B
  Fr x := ¬ A x ∧ ¬ B x
  ττ := Z.ττ
  τ_ne := Z.τ_ne
  bb := W.base_base
  b_ne := W.base_ne
  αα x _ := Z.αα x
  ββ x _ := Z.ββ x
  Frα x h := ⟨fun h1 => h.1 (W.Aα_iff.1 h1), fun h1 => h.2 (W.Bα_iff.1 h1)⟩
  Frβ x h := ⟨fun h1 => h.1 (W.Aβ_iff.1 h1), fun h1 => h.2 (W.Bβ_iff.1 h1)⟩
  braid x _ := Z.braid x
  α_ne x _ := Z.α_ne x
  β_ne x _ := Z.β_ne x
  αβ_ne x _ := Z.αβ_ne x
  b_eq x h := base_free h.1 h.2

end Basic

variable {E V : Type u} [Fintype E] [Fintype V] {Z : Hexes E} {π : E → V} {P A B : E → Prop}

/-- **From one circle to a Hamilton cycle.** At a vertex of the chain both edges on the hexagon of the
kind `A` are used, at every other vertex one edge of each copy. -/
theorem ham (W : Pattern Z P A B) (hπ : ∀ x y, π x = π y ↔ y = x ∨ y = Z.τ x)
    (hsur : Function.Surjective π) {st : E → Fin 3} (hst : W.sys.Inv st)
    (h2 : ∀ x, W.sys.Fr x → st x ≠ 2) (h : W.sys.OC P st) (X : SimpleGraph V)
    (hXα : ∀ x, X.Adj (π x) (π (Z.α x))) (hXβ : ∀ x, X.Adj (π x) (π (Z.β x)))
    (hne : ∀ x, π (Z.α x) ≠ π (Z.β x))
    (hne4 : ∀ x, π (Z.α x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.α x) ≠ π (Z.β (Z.τ x)) ∧
      π (Z.β x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.β x) ≠ π (Z.β (Z.τ x))) (v : V) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  have hπτ : ∀ x, π (Z.τ x) = π x := fun x => ((hπ x _).2 (Or.inr rfl)).symm
  have hs : ∀ v, ∃ x, π x = v ∧ (P x → A x) := fun v => by
    obtain ⟨x, rfl⟩ := hsur v
    by_cases h1 : P x → A x
    · exact ⟨x, rfl, h1⟩
    · push Not at h1
      exact ⟨Z.τ x, hπτ x, fun _ => W.Bτ x h1.1 ((W.PAB x h1.1).resolve_left h1.2)⟩
  choose s hs1 hs2 using hs
  have hsP : ∀ x, P (s (π x)) ↔ P x := fun x => by
    rcases (hπ (s (π x)) x).1 (hs1 _) with h1 | h1
    · rw [← h1]
    · nth_rw 2 [h1]; exact W.Pτ_iff.symm
  -- the state at a free hexagon
  have free : ∀ x, W.sys.Fr x →
      (W.sys.pair st x = Z.α x ∨ W.sys.pair st x = Z.β x) ∧ W.sys.Fr (W.sys.pair st x) := by
    intro x hF
    rcases Sys.fin3 (st x) with h0 | h0 | h0
    · rw [Sys.pair_zero hF h0]; exact ⟨Or.inl rfl, W.sys.Frα _ hF⟩
    · rw [Sys.pair_one hF h0]; exact ⟨Or.inr rfl, W.sys.Frβ _ hF⟩
    · exact absurd h0 (h2 x hF)
  have out : ∀ x, ¬ W.sys.Fr x → W.sys.pair st x = cbase Z P A B x := fun x hF =>
    Sys.pair_out (Y := W.sys) hF
  have FrP : ∀ {x}, W.sys.Fr x → ¬ P x := fun {x} hF h1 => (W.PAB x h1).elim hF.1 hF.2
  -- the partner on the hexagon
  let m : E → E := fun x => if A x then Z.α x else if B x then Z.β x else W.sys.pair st x
  have m1 : ∀ {x}, A x → m x = Z.α x := fun h1 => by simp only [m, h1, ite_true]
  have m2 : ∀ {x}, B x → m x = Z.β x := fun {x} h1 => by
    have h' : ¬ A x := fun h4 => W.AB x h4 h1
    simp only [m, h1, h', ite_true, ite_false]
  have m3 : ∀ {x}, W.sys.Fr x → m x = W.sys.pair st x := fun {x} hF => by
    have h3 : ¬ A x := hF.1
    have h4 : ¬ B x := hF.2
    simp only [m, h3, h4, ite_false]
  have cases3 : ∀ x, A x ∨ B x ∨ W.sys.Fr x := fun x => by
    by_cases h1 : A x
    · exact Or.inl h1
    by_cases h3 : B x
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr ⟨h1, h3⟩)
  -- it is a neighbour, and the relation is symmetric off `P`
  have key : ∀ x, ¬ P x → (m x = Z.α x ∨ m x = Z.β x) ∧ (P (m x) → A (m x)) ∧
      (¬ P (m x) → m (m x) = x) := by
    intro x h1
    rcases cases3 x with h3 | h3 | h3
    · rw [m1 h3]
      exact ⟨Or.inl rfl, fun _ => W.Aα _ h3, fun _ => by rw [m1 (W.Aα _ h3), Z.αα]⟩
    · rw [m2 h3]
      exact ⟨Or.inr rfl, fun h4 => absurd (W.Pβ_iff.1 h4) h1, fun _ => by rw [m2 (W.Bβ _ h3), Z.ββ]⟩
    · obtain ⟨h5, h6⟩ := free x h3
      rw [m3 h3]
      exact ⟨h5, fun h9 => absurd h9 (FrP h6), fun _ => by rw [m3 h6, Sys.pair_pair hst]⟩
  have mα : ∀ x, A x → m (Z.α x) = x := fun x h3 => by rw [m1 (W.Aα _ h3), Z.αα]
  -- the two partners of a vertex
  let p₁ : V → V := fun v => if P (s v) then π (Z.α (s v)) else π (m (s v))
  let p₂ : V → V := fun v => if P (s v) then π (Z.β (s v)) else π (m (Z.τ (s v)))
  have u1 : ∀ {v}, P (s v) → p₁ v = π (Z.α (s v)) := fun h => by simp only [p₁, h, ite_true]
  have u2 : ∀ {v}, ¬ P (s v) → p₁ v = π (m (s v)) := fun h => by simp only [p₁, h, ite_false]
  have w1 : ∀ {v}, P (s v) → p₂ v = π (Z.β (s v)) := fun h => by simp only [p₂, h, ite_true]
  have w2 : ∀ {v}, ¬ P (s v) → p₂ v = π (m (Z.τ (s v))) := fun h => by
    simp only [p₂, h, ite_false]
  have hτP : ∀ {v}, ¬ P (s v) → ¬ P (Z.τ (s v)) := fun h h' => h (W.Pτ_iff.1 h')
  -- the partner of a copy off `P` is a partner of the vertex
  have off : ∀ y, ¬ P y → π (m y) = p₁ (π y) ∨ π (m y) = p₂ (π y) := fun y h1 => by
    have h3 : ¬ P (s (π y)) := fun h4 => h1 ((hsP y).1 h4)
    rw [u2 h3, w2 h3]
    rcases (hπ (s (π y)) y).1 (hs1 _) with h4 | h4
    · left; rw [← h4]
    · right; rw [← h4]
  have on : ∀ y, P y → A y → s (π y) = y := fun y h1 h3 => by
    rcases (hπ (s (π y)) y).1 (hs1 _) with h4 | h4
    · exact h4.symm
    · have h5 := (hsP y).2 h1
      rw [h4] at h3
      exact absurd (W.Aτ _ h5 (hs2 _ h5)) (W.AB _ h3)
  have sym : ∀ x, ¬ P x → π x = p₁ (π (m x)) ∨ π x = p₂ (π (m x)) := fun x h1 => by
    obtain ⟨k1, k2, k3⟩ := key x h1
    by_cases h3 : P (m x)
    · have h4 := on _ h3 (k2 h3)
      rw [u1 (by rwa [h4]), w1 (by rwa [h4]), h4]
      rcases k1 with h5 | h5 <;> rw [h5]
      · left; rw [Z.αα]
      · right; rw [Z.ββ]
    · have := off _ h3
      rwa [k3 h3] at this
  refine ham_of_partners X p₁ p₂ (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_)
    (fun v => ?_) (fun f fu fw => ?_) v
  · by_cases h1 : P (s v)
    · rw [u1 h1]; have := hXα (s v); rwa [hs1] at this
    · rw [u2 h1]
      rcases (key _ h1).1 with h3 | h3 <;> rw [h3]
      · have := hXα (s v); rwa [hs1] at this
      · have := hXβ (s v); rwa [hs1] at this
  · by_cases h1 : P (s v)
    · rw [w1 h1]; have := hXβ (s v); rwa [hs1] at this
    · rw [w2 h1]
      rcases (key _ (hτP h1)).1 with h3 | h3 <;> rw [h3]
      · have := hXα (Z.τ (s v)); rwa [hπτ, hs1] at this
      · have := hXβ (Z.τ (s v)); rwa [hπτ, hs1] at this
  · by_cases h1 : P (s v)
    · rw [u1 h1, w1 h1]; exact hne _
    · rw [u2 h1, w2 h1]
      obtain ⟨n1, n2, n3, n4⟩ := hne4 (s v)
      rcases (key _ h1).1 with h3 | h3 <;> rcases (key _ (hτP h1)).1 with h4 | h4 <;> rw [h3, h4]
      exacts [n1, n2, n3, n4]
  · by_cases h1 : P (s v)
    · have h3 := off _ (W.Pα _ h1)
      rw [mα _ (hs2 _ h1), hs1] at h3
      rwa [u1 h1]
    · have h3 := sym _ h1
      rw [hs1] at h3
      rwa [u2 h1]
  · by_cases h1 : P (s v)
    · have h3 := on _ (W.Pβ _ h1) (W.Aβ _ (hs2 _ h1))
      right
      rw [w1 h1, w1 (by rw [h3]; exact W.Pβ _ h1), h3, Z.ββ, hs1]
    · have h3 := sym _ (hτP h1)
      rw [hπτ, hs1] at h3
      rwa [w2 h1]
  · -- a function that respects the partners is constant
    have fm : ∀ x, ¬ P x → f (π (m x)) = f (π x) := fun x h1 => by
      rcases off x h1 with h3 | h3 <;> rw [h3]
      exacts [fu _, fw _]
    have fP : ∀ y, P y → A y → f (π (Z.α y)) = f (π y) ∧ f (π (Z.β y)) = f (π y) :=
      fun y h1 h3 => by
        have h4 := on y h1 h3
        refine ⟨?_, ?_⟩
        · have h5 := fu (π y); rwa [u1 (by rwa [h4]), h4] at h5
        · have h5 := fw (π y); rwa [w1 (by rwa [h4]), h4] at h5
    have h3 := h (fun x => if P x then 0 else f (π x)) (fun x => ?_) (fun x => ?_)
    · have h4 : ∀ v, ∃ y, ¬ P y ∧ f (π y) = f v := fun v => by
        by_cases h1 : P (s v)
        · refine ⟨_, W.Pα _ h1, ?_⟩
          rw [(fP _ h1 (hs2 _ h1)).1, hs1]
        · exact ⟨s v, h1, by rw [hs1]⟩
      intro x y
      obtain ⟨x', hx, hx'⟩ := h4 x
      obtain ⟨y', hy, hy'⟩ := h4 y
      have := h3 x' y' hx hy
      simp only [hx, hy, ite_false] at this
      rw [← hx', ← hy', this]
    · change (if P (Z.τ x) then 0 else f (π (Z.τ x))) = if P x then 0 else f (π x)
      simp only [W.Pτ_iff, hπτ]
    · by_cases h1 : P x
      · have h4 : W.sys.pair st x = Z.β x := by
          rw [out x fun hF => FrP hF h1]
          rcases W.PAB x h1 with h5 | h5
          exacts [W.base_AP h5 h1, W.base_B h5]
        rw [h4]; simp only [h1, W.Pβ _ h1, ite_true]
      have h4 := fm x h1
      rcases cases3 x with h5 | h5 | h5
      · by_cases h6 : P (Z.α x)
        · rw [out _ fun hF => hF.1 h5, W.base_Ao h5 h6]
          have h7 := fP _ h6 (W.Aα _ h5)
          rw [Z.αα] at h7
          have h8 := (fP _ (W.Pβ _ h6) (W.Aβ _ (W.Aα _ h5))).1
          change f (π (Z.o x)) = _ at h8
          simp only [h1, (W.Po h6).1, ite_false]
          rw [h8, h7.2, ← h7.1]
        · rw [out _ fun hF => hF.1 h5, W.base_A h5 h1 h6, ← m1 h5]
          have h7 : ¬ P (m x) := by rwa [m1 h5]
          simp only [h1, h7, ite_false, h4]
      · rw [out _ fun hF => hF.2 h5, W.base_B h5, ← m2 h5]
        have h7 : ¬ P (m x) := by rwa [m2 h5, W.Pβ_iff]
        simp only [h1, h7, ite_false, h4]
      · rw [← m3 h5]
        have h7 : ¬ P (m x) := by rw [m3 h5]; exact FrP (free x h5).2
        simp only [h1, h7, ite_false, h4]

end Pattern

end Straight
