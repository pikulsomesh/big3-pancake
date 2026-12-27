import ChainsQ.Clus

/-! Three partial matchings on a set of points, given by involutions `o 0, o 1, o 2` (a point without a
partner is fixed). Each pair of `o 0` and of `o 1` has exactly one *low* end, and a low point has only one
partner. Then a component has at most 6 points, and at most 4 without those that have three partners. -/

namespace ChainsQ.Mix

universe u

open Finset
open Classical

structure Inv3 {P : Type u} (o : ZMod 3 → P → P) (Low : P → Prop) : Prop where
  inv : ∀ k p, o k (o k p) = p
  low : ∀ k p, k ≠ 2 → o k p ≠ p → (Low p ↔ ¬ Low (o k p))
  one : ∀ p k k', Low p → o k p ≠ p → o k' p ≠ p → k = k'
  ex : ∀ p, Low p → ∃ k, k ≠ 2 ∧ o k p ≠ p

variable {P : Type u} {o : ZMod 3 → P → P} {Low : P → Prop}

/-- The partner of a low point; the point itself, if it is not low. -/
noncomputable def root (o : ZMod 3 → P → P) (Low : P → Prop) (p : P) : P :=
  if h : ∃ k, Low p ∧ o k p ≠ p then o h.choose p else p

/-- a point with three partners -/
def Tri (o : ZMod 3 → P → P) (p : P) : Prop := ∀ k, o k p ≠ p

lemma z3 (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

section
variable (F : Inv3 o Low)

lemma root_not {p : P} (h : ¬ Low p) : root o Low p = p := by
  unfold root; rw [dite_eq_right]; exact fun ⟨_, h1, _⟩ => h h1

include F

lemma root_low {p : P} {k : ZMod 3} (h : Low p) (hk : o k p ≠ p) : root o Low p = o k p := by
  have h1 : ∃ k, Low p ∧ o k p ≠ p := ⟨k, h, hk⟩
  unfold root
  rw [dite_eq_left h1, F.one p _ k h h1.choose_spec.2 hk]

lemma two_low {p : P} (h : Low p) : o 2 p = p := by
  by_contra h1
  obtain ⟨k, h2, h3⟩ := F.ex p h
  exact h2 (F.one p k 2 h h3 h1)

lemma low_two {p : P} (h : ¬ Low p) : ¬ Low (o 2 p) := fun h1 => by
  have h2 := two_low F h1
  rw [F.inv] at h2
  rw [← h2] at h1; exact h h1

lemma root_nl (p : P) : ¬ Low (root o Low p) := by
  by_cases h : Low p
  · obtain ⟨k, h2, h3⟩ := F.ex p h
    rw [root_low F h h3]; exact (F.low k p h2 h3).1 h
  · rwa [root_not h]

lemma root_step (k : ZMod 3) (p : P) :
    root o Low (o k p) = root o Low p ∨ root o Low (o k p) = o 2 (root o Low p) := by
  by_cases h0 : o k p = p
  · rw [h0]; exact Or.inl rfl
  have h0' : o k (o k p) ≠ o k p := by rw [F.inv]; exact fun h => h0 h.symm
  by_cases hk : k = 2
  · subst hk
    have h1 : ¬ Low p := fun h => h0 (two_low F h)
    rw [root_not h1, root_not (low_two F h1)]; exact Or.inr rfl
  left
  by_cases h : Low p
  · rw [root_low F h h0, root_not ((F.low k p hk h0).1 h)]
  · have h1 : Low (o k p) := by by_contra h1; exact h ((F.low k p hk h0).2 h1)
    rw [root_low F h1 h0', F.inv, root_not h]

/-- The points of a component have at most two roots. -/
lemma root_eqv {r : P → P → Prop} (hr : ∀ p q, r p q → ∃ k, q = o k p) {p q : P}
    (h : Relation.EqvGen r p q) :
    root o Low q = root o Low p ∨ root o Low q = o 2 (root o Low p) := by
  induction h with
  | rel p q h => obtain ⟨k, rfl⟩ := hr p q h; exact root_step F k p
  | refl p => exact Or.inl rfl
  | symm p q _ ih =>
    rcases ih with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (F.inv _ _).symm
  | trans p q s _ _ ih ih' =>
    rcases ih with h | h <;> rcases ih' with h' | h' <;> rw [h', h]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (F.inv _ _)

/-- A point is its root, or a partner of its root. -/
lemma of_root (p : P) : p = root o Low p ∨ Low p ∧ (p = o 0 (root o Low p) ∨ p = o 1 (root o Low p)) := by
  by_cases h : Low p
  · right
    refine ⟨h, ?_⟩
    obtain ⟨k, h2, h3⟩ := F.ex p h
    rw [root_low F h h3]
    rcases z3 k with rfl | rfl | rfl
    · exact Or.inl (F.inv _ _).symm
    · exact Or.inr (F.inv _ _).symm
    · exact absurd rfl h2
  · exact Or.inl (root_not h).symm

variable {C : Finset P}
  (hC : ∀ p ∈ C, ∀ q ∈ C, root o Low q = root o Low p ∨ root o Low q = o 2 (root o Low p))
include hC

/-- All points of a component, from one of them. -/
lemma comp_sub {p : P} (hp : p ∈ C) {q : P} (hq : q ∈ C) :
    (q = root o Low p ∨ q = o 2 (root o Low p)) ∨ Low q ∧ (q = o 0 (root o Low p) ∨
      q = o 1 (root o Low p) ∨ q = o 0 (o 2 (root o Low p)) ∨ q = o 1 (o 2 (root o Low p))) := by
  have h1 := hC p hp q hq
  have h2 := of_root F q
  rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> tauto

lemma comp_six : C.card ≤ 6 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  set R := root o Low p
  have : C ⊆ {R, o 2 R, o 0 R, o 1 R, o 0 (o 2 R), o 1 (o 2 R)} := fun q hq => by
    have := comp_sub F hC hp hq
    simp only [mem_insert, mem_singleton]; tauto
  exact (card_le_card this).trans card_le_six

lemma comp_two {p q : P} (hp : p ∈ C) (hq : q ∈ C) (h1 : ¬ Low p) (h2 : ¬ Low q) (hne : p ≠ q) :
    q = o 2 p := by
  have := comp_sub F hC hp hq
  rw [root_not h1] at this
  rcases this with (h | h) | h
  exacts [absurd h.symm hne, h, absurd h.1 h2]

lemma comp_low : C.card ≤ 2 + (C.filter Low).card := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  set R := root o Low p
  have : C ⊆ {R, o 2 R} ∪ C.filter Low := fun q hq => by
    rcases comp_sub F hC hp hq with h | h
    · exact mem_union_left _ (by simpa using h)
    · exact mem_union_right _ (mem_filter.2 ⟨hq, h.1⟩)
  exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_le_two _))

lemma comp_one {E : P → Prop} (hE : ∀ p, o 2 p ≠ p → E p ∨ E (o 2 p)) :
    C.card ≤ 1 + (C.filter Low).card + (C.filter E).card := by
  have h1 : C.card ≤ (C.filter fun q => ¬ Low q).card + (C.filter Low).card := by
    rw [add_comm, card_filter_add_card_filter_not]
  have h2 : (C.filter fun q => ¬ Low q).card ≤ 1 + (C.filter E).card := by
    by_cases h : (C.filter fun q => ¬ Low q).card ≤ 1
    · omega
    obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.1 (not_le.1 h)
    obtain ⟨p1, p2⟩ := mem_filter.1 hp
    obtain ⟨q1, q2⟩ := mem_filter.1 hq
    have h3 := comp_two F hC p1 q1 p2 q2 hne
    have h4 : 0 < (C.filter E).card := by
      refine card_pos.2 ?_
      rcases hE p (by rw [← h3]; exact hne.symm) with h | h
      · exact ⟨p, mem_filter.2 ⟨p1, h⟩⟩
      · exact ⟨q, mem_filter.2 ⟨q1, h3 ▸ h⟩⟩
    have h5 : (C.filter fun q => ¬ Low q) ⊆ {p, q} := fun s hs => by
      obtain ⟨s1, s2⟩ := mem_filter.1 hs
      by_cases h : p = s
      · simp [h]
      · rw [h3, ← comp_two F hC p1 s1 p2 s2 h]; simp
    have := (card_le_card h5).trans card_le_two
    omega
  omega

/-- **At most 4 points without three partners.** -/
lemma comp_four : (C.filter fun q => ¬ Tri o q).card ≤ 4 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  set R := root o Low p with hR
  have sub : ∀ q ∈ C.filter fun q => ¬ Tri o q, ¬ Tri o q ∧
      (q = R ∨ q = o 2 R ∨ q = o 0 R ∨ q = o 1 R ∨ q = o 0 (o 2 R) ∨ q = o 1 (o 2 R)) := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    have := comp_sub F hC hp h1
    exact ⟨h2, by tauto⟩
  have fin : ∀ x y z w : P, (∀ q, ¬ Tri o q → (q = R ∨ q = o 2 R ∨ q = o 0 R ∨ q = o 1 R ∨
      q = o 0 (o 2 R) ∨ q = o 1 (o 2 R)) → q = x ∨ q = y ∨ q = z ∨ q = w) →
      (C.filter fun q => ¬ Tri o q).card ≤ 4 := fun x y z w h =>
    (card_le_card (t := {x, y, z, w}) fun q hq => by
      have := h q (sub q hq).1 (sub q hq).2
      simpa only [mem_insert, mem_singleton] using this).trans card_le_four
  have tri : ∀ q, ¬ Tri o q → o 0 q = q ∨ o 1 q = q ∨ o 2 q = q := by
    intro q h
    unfold Tri at h
    push Not at h
    obtain ⟨k, hk⟩ := h
    rcases z3 k with rfl | rfl | rfl
    exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
  by_cases h2 : o 2 R = R
  · refine fin R (o 0 R) (o 1 R) R fun q _ h => ?_
    rw [h2] at h; tauto
  have h2' : o 2 (o 2 R) ≠ o 2 R := by rw [F.inv]; exact fun h => h2 h.symm
  have nt : ∀ {x q : P}, Tri o x → ¬ Tri o q → q ≠ x := fun h h' h1 => h' (h1 ▸ h)
  by_cases tR : Tri o R <;> by_cases tS : Tri o (o 2 R)
  · refine fin (o 0 R) (o 1 R) (o 0 (o 2 R)) (o 1 (o 2 R)) fun q hq h => ?_
    have := nt tR hq
    have := nt tS hq
    tauto
  · rcases tri _ tS with h3 | h3 | h3
    · refine fin (o 2 R) (o 0 R) (o 1 R) (o 1 (o 2 R)) fun q hq h => ?_
      have := nt tR hq
      rw [h3] at h; tauto
    · refine fin (o 2 R) (o 0 R) (o 1 R) (o 0 (o 2 R)) fun q hq h => ?_
      have := nt tR hq
      rw [h3] at h; tauto
    · exact absurd h3 h2'
  · rcases tri _ tR with h3 | h3 | h3
    · refine fin R (o 1 R) (o 0 (o 2 R)) (o 1 (o 2 R)) fun q hq h => ?_
      have := nt tS hq
      rw [h3] at h; tauto
    · refine fin R (o 0 R) (o 0 (o 2 R)) (o 1 (o 2 R)) fun q hq h => ?_
      have := nt tS hq
      rw [h3] at h; tauto
    · exact absurd h3 h2
  · rcases tri _ tR with h3 | h3 | h3
    · rcases tri _ tS with h4 | h4 | h4
      · refine fin R (o 2 R) (o 1 R) (o 1 (o 2 R)) fun q hq h => ?_
        rw [h3, h4] at h; tauto
      · refine fin R (o 2 R) (o 1 R) (o 0 (o 2 R)) fun q hq h => ?_
        rw [h3, h4] at h; tauto
      · exact absurd h4 h2'
    · rcases tri _ tS with h4 | h4 | h4
      · refine fin R (o 2 R) (o 0 R) (o 1 (o 2 R)) fun q hq h => ?_
        rw [h3, h4] at h; tauto
      · refine fin R (o 2 R) (o 0 R) (o 0 (o 2 R)) fun q hq h => ?_
        rw [h3, h4] at h; tauto
      · exact absurd h4 h2'
    · exact absurd h3 h2

end

end ChainsQ.Mix
