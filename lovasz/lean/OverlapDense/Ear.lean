import OddOverlap.Quot

/-! An ear: a hexagon `e` that is switched in a 2-factor with one cycle, while the rest of its two
points `eaD`, `ebaD` is untouched. Undoing the switch at `e` gives a 2-factor with at most three
cycles. -/

namespace OverlapDense

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap

universe u

/-- A 2-factor with one cycle and an ear at the hexagon of `e`. -/
structure Ear {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (col : G → G) (e : G) : Prop where
  valid : Valid a b c col
  one : ∀ x, (fac a b c col).Reachable 1 x
  on : ∀ x ∈ hexagon a b e, col x = b
  s₁ : ∀ d ∈ D, e * a * d ∉ hexagon a b e → col (e * a * d) = a
  s₂ : ∀ d ∈ D, e * b * a * d ∉ hexagon a b e → col (e * b * a * d) = a

section unswitch
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {col : G → G} {e : G}

open Classical in
/-- The 2-factor before the switch at `e`. -/
noncomputable def undo (a b : G) (col : G → G) (e x : G) : G := if x ∈ hexagon a b e then a else col x

lemma hex_a (H : Pts a b c D) {x : G} (hx : x ∈ hexagon a b e) : x * a ∈ hexagon a b e := by
  rw [mem_hexagon] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [H.aa, H.aba, H.bb, true_or, or_true]

lemma hex_b (H : Pts a b c D) {x : G} (hx : x ∈ hexagon a b e) : x * b ∈ hexagon a b e := by
  rw [mem_hexagon] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]

lemma undo_in {x : G} (hx : x ∈ hexagon a b e) : undo a b col e x = a := by simp [undo, hx]

lemma undo_out {x : G} (hx : x ∉ hexagon a b e) : undo a b col e x = col x := by simp [undo, hx]

lemma undo_valid (h0 : Valid a b c col) (on : ∀ x ∈ hexagon a b e, col x = b) (H : Pts a b c D) :
    Valid a b c (undo a b col e) := by
  intro x
  by_cases hx : x ∈ hexagon a b e
  · rw [undo_in hx]; exact ⟨by simp, undo_in (hex_a H hx)⟩
  · rw [undo_out hx]
    refine ⟨(h0 x).1, ?_⟩
    by_cases hx' : x * col x ∈ hexagon a b e
    · exfalso
      have h3 := (h0 x).2
      rw [on _ hx'] at h3
      have := hex_b H hx'
      rw [← h3, H.bb] at this
      exact hx this
    · rw [undo_out hx', (h0 x).2]

lemma Ear.circle₁ (E : Ear a b c D col e) : Circle a D (undo a b col e) (e * a) := fun d hd => by
  by_cases h : e * a * d ∈ hexagon a b e
  · exact undo_in h
  · rw [undo_out h]; exact E.s₁ d hd h

lemma Ear.circle₂ (E : Ear a b c D col e) : Circle a D (undo a b col e) (e * b * a) := fun d hd => by
  by_cases h : e * b * a * d ∈ hexagon a b e
  · exact undo_in h
  · rw [undo_out h]; exact E.s₂ d hd h

/-- There are at most three cycles before the switch. -/
lemma cover (h0 : Valid a b c col) (one : ∀ x, (fac a b c col).Reachable 1 x)
    (on : ∀ x ∈ hexagon a b e, col x = b) (H : Pts a b c D) (I : Invs a b c) (x : G) :
    (fac a b c (undo a b col e)).Reachable e x ∨ (fac a b c (undo a b col e)).Reachable (e * a) x ∨
      (fac a b c (undo a b col e)).Reachable (e * b * a) x := by
  have hv := undo_valid h0 on H
  have hb : ∀ y ∈ hexagon a b e, (fac a b c (undo a b col e)).Reachable y (y * b) := fun y hy =>
    (I.adj hv (by simp) y (by rw [undo_in hy]; exact I.ab.symm)).reachable
  have hhex : ∀ x ∈ hexagon a b e, (fac a b c (undo a b col e)).Reachable e x ∨
      (fac a b c (undo a b col e)).Reachable (e * a) x ∨
      (fac a b c (undo a b col e)).Reachable (e * b * a) x := by
    intro x hx
    rcases mem_hexagon.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (.refl _)
    · exact Or.inl (hb _ (mem_hexagon.2 (by simp)))
    · exact Or.inr (Or.inl (.refl _))
    · exact Or.inr (Or.inl (hb _ (mem_hexagon.2 (by simp))))
    · exact Or.inr (Or.inr (.refl _))
    · exact Or.inr (Or.inr (hb _ (mem_hexagon.2 (by simp))))
  obtain ⟨w⟩ := (one e).symm.trans (one x)
  have key : ∀ {y z : G} (_ : (fac a b c col).Walk y z),
      ((fac a b c (undo a b col e)).Reachable e y ∨
        (fac a b c (undo a b col e)).Reachable (e * a) y ∨
        (fac a b c (undo a b col e)).Reachable (e * b * a) y) →
      ((fac a b c (undo a b col e)).Reachable e z ∨
        (fac a b c (undo a b col e)).Reachable (e * a) z ∨
        (fac a b c (undo a b col e)).Reachable (e * b * a) z) := by
    intro y z w
    induction w with
    | nil => exact id
    | @cons y y' z hadj _ ih =>
      intro hy
      refine ih ?_
      obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
      by_cases h2 : s = undo a b col e y
      · by_cases h3 : y ∈ hexagon a b e
        · rw [h2, undo_in h3]; exact hhex _ (hex_a H h3)
        · rw [undo_out h3] at h2; exact absurd h2 h1
      · have h3 := (I.adj hv hs y h2).reachable
        exact hy.imp (·.trans h3) (·.imp (·.trans h3) (·.trans h3))
  exact key w (Or.inl (.refl _))

end unswitch

end OverlapDense
