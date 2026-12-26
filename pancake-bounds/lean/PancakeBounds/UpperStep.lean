import PancakeBounds.UpperPotential

/-!
# One round of the method of Gates and Papadimitriou

Each round uses `m ≤ 4` flips and raises the potential by at least `3 m`. The rounds `two_blocks`,
`free_below` and `free_above` gain exactly 12 with 4 flips; `run_above` and `run_below` gain 7 with
2 flips.
-/

namespace Pancake.Upper

variable {n : ℕ}

/-- some flips pay for themselves -/
def Progress (s : List (ZMod n)) : Prop :=
  ∃ m s', 1 ≤ m ∧ Reach m s s' ∧ 3 * m + S s ≤ S s'

/-- a pancake has only two neighbours -/
theorem nbr {x a b c : ZMod n} (ha : Ad x a) (hb : Ad x b) (hc : Ad x c) (h : a ≠ b) :
    c = a ∨ c = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp_all

theorem flipR {α : Type*} {s p q r : List α} (h : s = p ++ q) (g : p.reverse ++ q = r) : Reach 1 s r := by
  subst h; subst g; exact Reach.one p q

/-- the pancake above `y` does not belong there: bring the top pancake to `y` -/
theorem simple {t y z : ZMod n} {A B : List (ZMod n)} (h : Ad t y) (g : ¬ Ad z y) :
    Progress (t :: A ++ z :: y :: B) := by
  refine ⟨1, z :: A.reverse ++ t :: y :: B, le_rfl, flipR (p := t :: A ++ [z]) (q := y :: B)
    (by simp) (by simp), ?_⟩
  rw [S_cut g, S_join h]
  have := S_reverse (t :: A ++ [z])
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at this ⊢
  rw [this]; omega

/-- a single pancake on top, and both neighbours lie under a neighbour of their own -/
theorem two_blocks {t x' x y' y : ZMod n} {A M C : List (ZMod n)}
    (h1 : Ad t x) (h2 : Ad t y) (h3 : Ad x' x) (h4 : Ad y' y)
    (g1 : ∀ v ∈ (A ++ [x']).head?, ¬ Ad t v) (g2 : ∀ v ∈ (M ++ [y']).head?, ¬ Ad x v)
    (g3 : ∀ v ∈ C.head?, ¬ Ad y v) :
    Progress (t :: (A ++ [x', x]) ++ (M ++ [y', y]) ++ C) := by
  refine ⟨4, (M ++ [y', y]) ++ [t] ++ (A ++ [x', x]).reverse ++ C, by norm_num, ?_, ?_⟩
  · have e1 : Reach 1 (t :: (A ++ [x', x]) ++ (M ++ [y', y]) ++ C)
        ((A ++ [x', x]).reverse ++ [t] ++ (M ++ [y', y]) ++ C) :=
      flipR (p := t :: (A ++ [x', x])) (q := (M ++ [y', y]) ++ C) (by simp) (by simp)
    have e2 : Reach 1 ((A ++ [x', x]).reverse ++ [t] ++ (M ++ [y', y]) ++ C)
        ((A ++ [x', x]) ++ [t] ++ (M ++ [y', y]) ++ C) :=
      flipR (p := (A ++ [x', x]).reverse) (q := [t] ++ (M ++ [y', y]) ++ C) (by simp) (by simp)
    have e3 : Reach 1 ((A ++ [x', x]) ++ [t] ++ (M ++ [y', y]) ++ C)
        ((M ++ [y', y]).reverse ++ [t] ++ (A ++ [x', x]).reverse ++ C) :=
      flipR (p := (A ++ [x', x]) ++ [t] ++ (M ++ [y', y])) (q := C) (by simp) (by simp)
    have e4 : Reach 1 ((M ++ [y', y]).reverse ++ [t] ++ (A ++ [x', x]).reverse ++ C)
        ((M ++ [y', y]) ++ [t] ++ (A ++ [x', x]).reverse ++ C) :=
      flipR (p := (M ++ [y', y]).reverse) (q := [t] ++ (A ++ [x', x]).reverse ++ C) (by simp)
        (by simp)
    exact ((e1.trans e2).trans e3).trans e4
  · have c1 : S (t :: (A ++ [x', x])) = S (A ++ [x', x]) := by
      rw [show t :: (A ++ [x', x]) = [t] ++ (A ++ [x', x]) from rfl, S_append]
      have : J [t] (A ++ [x', x]) = 0 := by
        cases A with
        | nil => exact ite_eq_right (g1 x' (by simp))
        | cons v A => exact ite_eq_right (g1 v (by simp))
      rw [this]; simp
    have c2 : J (t :: (A ++ [x', x])) (M ++ [y', y]) = 0 := by
      rw [show t :: (A ++ [x', x]) = (t :: (A ++ [x'])) ++ [x] by simp]
      cases M with
      | nil => exact (J_concat _ _ _ _).trans (ite_eq_right (g2 y' (by simp)))
      | cons v M => exact (J_concat _ _ _ _).trans (ite_eq_right (g2 v (by simp)))
    have c3 : J (t :: (A ++ [x', x]) ++ (M ++ [y', y])) C = 0 := by
      rw [show t :: (A ++ [x', x]) ++ (M ++ [y', y]) =
        (t :: (A ++ [x', x]) ++ (M ++ [y'])) ++ [y] by simp]
      cases C with
      | nil => simp [J]
      | cons v C => exact (J_concat _ _ _ _).trans (ite_eq_right (g3 v (by simp)))
    have b1 : S (t :: (A ++ [x', x]) ++ (M ++ [y', y]) ++ C) =
        S (A ++ [x', x]) + S (M ++ [y', y]) + S C := by
      rw [S_append, c3, S_append, c2, c1]; ring
    have r : (A ++ [x', x]).reverse = x :: x' :: A.reverse := by simp
    have d1 : S ((M ++ [y', y]) ++ [t]) = S (M ++ [y', y]) + 5 := by
      rw [S_append, show M ++ [y', y] = (M ++ [y']) ++ [y] by simp, J_concat,
        ite_eq_left h2.symm]
      simp [fp, h4.symm]
    have d2 : J ((M ++ [y', y]) ++ [t]) (A ++ [x', x]).reverse = 7 := by
      rw [r, J_concat, ite_eq_left h1]
      simp [fp, h2, h3.symm]
    have k1 := S_ge ((M ++ [y', y]) ++ [t] ++ (A ++ [x', x]).reverse) C
    have k2 := S_append ((M ++ [y', y]) ++ [t]) (A ++ [x', x]).reverse
    have k3 := S_reverse (A ++ [x', x])
    omega

/-- `u` belongs below the top run `T = T' e' e`, and already lies under its other neighbour -/
theorem run_above {e' e z u : ZMod n} {T A B : List (ZMod n)}
    (h1 : Ad e' e) (h2 : Ad e u) (h3 : Ad z u)
    (g1 : ∀ v ∈ (A ++ [z]).head?, ¬ Ad e v) (g2 : ∀ v ∈ B.head?, ¬ Ad u v) :
    Progress ((T ++ [e', e]) ++ (A ++ [z, u]) ++ B) := by
  refine ⟨2, (A ++ [z, u]) ++ (T ++ [e', e]).reverse ++ B, by norm_num, ?_, ?_⟩
  · have e1 : Reach 1 ((T ++ [e', e]) ++ (A ++ [z, u]) ++ B)
        ((A ++ [z, u]).reverse ++ (T ++ [e', e]).reverse ++ B) :=
      flipR rfl (by simp)
    have e2 : Reach 1 ((A ++ [z, u]).reverse ++ (T ++ [e', e]).reverse ++ B)
        ((A ++ [z, u]) ++ (T ++ [e', e]).reverse ++ B) :=
      flipR (p := (A ++ [z, u]).reverse) (q := (T ++ [e', e]).reverse ++ B) (by simp) (by simp)
    exact e1.trans e2
  · have c2 : J (T ++ [e', e]) (A ++ [z, u]) = 0 := by
      rw [show T ++ [e', e] = (T ++ [e']) ++ [e] by simp]
      cases A with
      | nil => exact (J_concat _ _ _ _).trans (ite_eq_right (g1 z (by simp)))
      | cons v M => exact (J_concat _ _ _ _).trans (ite_eq_right (g1 v (by simp)))
    have c3 : J ((T ++ [e', e]) ++ (A ++ [z, u])) B = 0 := by
      rw [show (T ++ [e', e]) ++ (A ++ [z, u]) = ((T ++ [e', e]) ++ (A ++ [z])) ++ [u] by simp]
      cases B with
      | nil => simp [J]
      | cons v C => exact (J_concat _ _ _ _).trans (ite_eq_right (g2 v (by simp)))
    have d2 : J (A ++ [z, u]) (T ++ [e', e]).reverse = 7 := by
      rw [show (T ++ [e', e]).reverse = e :: e' :: T.reverse by simp,
        show A ++ [z, u] = (A ++ [z]) ++ [u] by simp, J_concat, ite_eq_left h2.symm]
      simp [fp, h1.symm, h3.symm]
    have k1 := S_append ((T ++ [e', e]) ++ (A ++ [z, u])) B
    have k2 := S_append (T ++ [e', e]) (A ++ [z, u])
    have k3 := S_ge ((A ++ [z, u]) ++ (T ++ [e', e]).reverse) B
    have k4 := S_append (A ++ [z, u]) (T ++ [e', e]).reverse
    have k5 := S_reverse (T ++ [e', e])
    omega

/-- `u` belongs below the top run, and lies above its other neighbour -/
theorem run_below {e' e z u w : ZMod n} {T A B : List (ZMod n)}
    (h1 : Ad e' e) (h2 : Ad e u) (h3 : Ad u w)
    (g1 : ∀ v ∈ (A ++ [z]).head?, ¬ Ad e v) (g2 : ¬ Ad z u) :
    Progress ((T ++ [e', e]) ++ (A ++ [z]) ++ u :: w :: B) := by
  refine ⟨2, (A ++ [z]).reverse ++ (T ++ [e', e]) ++ u :: w :: B, by norm_num, ?_, ?_⟩
  · have e1 : Reach 1 ((T ++ [e', e]) ++ (A ++ [z]) ++ u :: w :: B)
        ((T ++ [e', e]).reverse ++ (A ++ [z]) ++ u :: w :: B) :=
      flipR (p := T ++ [e', e]) (q := (A ++ [z]) ++ u :: w :: B) (by simp) (by simp)
    have e2 : Reach 1 ((T ++ [e', e]).reverse ++ (A ++ [z]) ++ u :: w :: B)
        ((A ++ [z]).reverse ++ (T ++ [e', e]) ++ u :: w :: B) :=
      flipR (p := (T ++ [e', e]).reverse ++ (A ++ [z])) (q := u :: w :: B) (by simp) (by simp)
    exact e1.trans e2
  · have c2 : J (T ++ [e', e]) (A ++ [z]) = 0 := by
      rw [show T ++ [e', e] = (T ++ [e']) ++ [e] by simp]
      cases A with
      | nil => exact (J_concat _ _ _ _).trans (ite_eq_right (g1 z (by simp)))
      | cons v M => exact (J_concat _ _ _ _).trans (ite_eq_right (g1 v (by simp)))
    have c3 : J ((T ++ [e', e]) ++ (A ++ [z])) (u :: w :: B) = 0 := by
      rw [← List.append_assoc, J_concat, ite_eq_right g2]
    have d2 : J ((A ++ [z]).reverse ++ (T ++ [e', e])) (u :: w :: B) = 7 := by
      rw [show (A ++ [z]).reverse ++ (T ++ [e', e]) = ((A ++ [z]).reverse ++ (T ++ [e'])) ++ [e] by
        simp, J_concat, ite_eq_left h2]
      simp [fp, h1.symm, h3]
    have k1 := S_append ((T ++ [e', e]) ++ (A ++ [z])) (u :: w :: B)
    have k2 := S_append (T ++ [e', e]) (A ++ [z])
    have k3 := S_append ((A ++ [z]).reverse ++ (T ++ [e', e])) (u :: w :: B)
    have k4 := S_ge (A ++ [z]).reverse (T ++ [e', e])
    have k5 := S_reverse (A ++ [z])
    omega

theorem gain12 {t t' e' e u y' y : ZMod n} {T : List (ZMod n)} {Y T1 : List (ZMod n)}
    (hT : T = t :: t' :: T1) {T2 : List (ZMod n)} (hT' : T = T2 ++ [e', e])
    (h0 : Ad t t') (h1 : Ad e' e) (h2 : Ad e u) (h3 : Ad t y) (h4 : Ad y' y) :
    S ((Y ++ [y', y]) ++ T ++ [u]) = S (Y ++ [y', y]) + S T + 12 := by
  have a1 : J (Y ++ [y', y]) T = 7 := by
    rw [hT, show Y ++ [y', y] = (Y ++ [y']) ++ [y] by simp, J_concat, ite_eq_left h3.symm]
    simp [fp, h0, h4.symm]
  have a2 : J ((Y ++ [y', y]) ++ T) [u] = 5 := by
    rw [hT', show (Y ++ [y', y]) ++ (T2 ++ [e', e]) = ((Y ++ [y', y]) ++ (T2 ++ [e'])) ++ [e] by
      simp, J_concat, ite_eq_left h2]
    simp [fp, h1.symm]
  rw [S_append, a2, S_append, a1]; simp

/-- the pancake `u` below the run is free, the other neighbour `y` lies above `u` -/
theorem free_below {t t' e' e u y' y : ZMod n} {T T1 T2 Y A B : List (ZMod n)}
    (hT : T = t :: t' :: T1) (hT' : T = T2 ++ [e', e])
    (h0 : Ad t t') (h1 : Ad e' e) (h2 : Ad e u) (h3 : Ad t y) (h4 : Ad y' y)
    (b : S (T ++ (Y ++ [y', y]) ++ A ++ [u] ++ B) = S T + S (Y ++ [y', y]) + S A + S B) :
    Progress (T ++ (Y ++ [y', y]) ++ A ++ [u] ++ B) := by
  have k := gain12 (Y := Y) hT hT' h0 h1 h2 h3 h4
  generalize Y ++ [y', y] = Z at *
  refine ⟨4, A ++ (Z ++ T ++ [u]).reverse ++ B, by norm_num, ?_, ?_⟩
  · have e1 : Reach 1 (T ++ Z ++ A ++ [u] ++ B) ([u] ++ A.reverse ++ Z.reverse ++ T.reverse ++ B) :=
      flipR rfl (by simp)
    have e2 : Reach 1 ([u] ++ A.reverse ++ Z.reverse ++ T.reverse ++ B)
        (Z ++ A ++ [u] ++ T.reverse ++ B) :=
      flipR (p := [u] ++ A.reverse ++ Z.reverse) (q := T.reverse ++ B) (by simp) (by simp)
    have e3 : Reach 1 (Z ++ A ++ [u] ++ T.reverse ++ B)
        (T ++ [u] ++ A.reverse ++ Z.reverse ++ B) :=
      flipR rfl (by simp)
    have e4 : Reach 1 (T ++ [u] ++ A.reverse ++ Z.reverse ++ B)
        (A ++ (Z ++ T ++ [u]).reverse ++ B) :=
      flipR (p := T ++ [u] ++ A.reverse) (q := Z.reverse ++ B) (by simp) (by simp)
    exact ((e1.trans e2).trans e3).trans e4
  · have k1 := S_ge (A ++ (Z ++ T ++ [u]).reverse) B
    have k2 := S_ge A (Z ++ T ++ [u]).reverse
    have k3 := S_reverse (Z ++ T ++ [u])
    omega

/-- the pancake `u` below the run is free, the other neighbour `y` lies below `u` -/
theorem free_above {t t' e' e u y' y : ZMod n} {T T1 T2 Y A B : List (ZMod n)}
    (hT : T = t :: t' :: T1) (hT' : T = T2 ++ [e', e])
    (h0 : Ad t t') (h1 : Ad e' e) (h2 : Ad e u) (h3 : Ad t y) (h4 : Ad y' y)
    (b : S (T ++ A ++ [u] ++ (Y ++ [y', y]) ++ B) = S T + S A + S (Y ++ [y', y]) + S B) :
    Progress (T ++ A ++ [u] ++ (Y ++ [y', y]) ++ B) := by
  have k := gain12 (Y := Y) hT hT' h0 h1 h2 h3 h4
  generalize Y ++ [y', y] = Z at *
  refine ⟨4, (Z ++ T ++ [u]) ++ A.reverse ++ B, by norm_num, ?_, ?_⟩
  · have e1 : Reach 1 (T ++ A ++ [u] ++ Z ++ B) ([u] ++ A.reverse ++ T.reverse ++ Z ++ B) :=
      flipR (p := T ++ A ++ [u]) (q := Z ++ B) (by simp) (by simp)
    have e2 : Reach 1 ([u] ++ A.reverse ++ T.reverse ++ Z ++ B) (A ++ [u] ++ T.reverse ++ Z ++ B) :=
      flipR (p := [u] ++ A.reverse) (q := T.reverse ++ Z ++ B) (by simp) (by simp)
    have e3 : Reach 1 (A ++ [u] ++ T.reverse ++ Z ++ B) (Z.reverse ++ T ++ [u] ++ A.reverse ++ B) :=
      flipR rfl (by simp)
    have e4 : Reach 1 (Z.reverse ++ T ++ [u] ++ A.reverse ++ B)
        ((Z ++ T ++ [u]) ++ A.reverse ++ B) :=
      flipR (p := Z.reverse) (q := T ++ [u] ++ A.reverse ++ B) (by simp) (by simp)
    exact ((e1.trans e2).trans e3).trans e4
  · have k1 := S_ge ((Z ++ T ++ [u]) ++ A.reverse) B
    have k2 := S_ge (Z ++ T ++ [u]) A.reverse
    have k3 := S_reverse A
    omega

end Pancake.Upper
