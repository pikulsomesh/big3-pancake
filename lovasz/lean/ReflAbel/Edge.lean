import ReflAbel.Joins
import CoreLoop.Main

/-! The two cases in which the curve fails: `c = r` and `c = (cb)² r`. Here a closed walk with two or four points and a
tree of hexagons is enough. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop Finset
open Tor (P Q R)
open Classical

universe u

variable {G : Type u} [Group G] {a b c r : G} {χ : G →* ℤˣ} {t : ℕ}

/-- A closed walk in the group. -/
lemma flat [Finite G] {n : ℕ} {x : ℕ → G} (hx : ∀ i, x i = b ∨ x i = c) (h1 : walk a x n = 1)
    (hd : ∀ i < n, ∀ j < n, ((walk a x i : G) : G ⧸ Subgroup.closure {b, c}) = (walk a x j : G) → i = j) :
    Data a b c (orderOf (b * c)) n x := by
  have h := pow_orderOf_eq_one (b * c)
  refine ⟨orderOf_pos _, dvd_rfl, ?_, hx, ?_, hd, ?_⟩
  · rw [h, Subgroup.zpowers_one_eq_bot]; infer_instance
  · rw [h1]; exact Subgroup.one_mem _
  · rw [h]; exact Subgroup.one_mem _

/-- The hexagons of the star. -/
noncomputable def star0 (a b c : G) (t : ℕ) : Finset G :=
  ((Ico 1 (t / 2)).image fun j : ℕ => el a b c (2 * j) (1 - 2 * j)) ∪
  ((Ico 1 (t / 2)).image fun j : ℕ => el a b c (1 - 2 * j) 0) ∪
  ((Ico 1 (t / 2)).image fun j : ℕ => el a b c 0 (2 * j)) ∪ {el a b c 0 1}

lemma card_star0 : (star0 a b c t).card ≤ 3 * (t / 2 - 1) + 1 := by
  unfold star0
  have e : (Ico 1 (t / 2)).card = t / 2 - 1 := by simp
  have h1 := card_union_le ((Ico 1 (t / 2)).image fun j : ℕ => el a b c (2 * j) (1 - 2 * j))
    ((Ico 1 (t / 2)).image fun j : ℕ => el a b c (1 - 2 * j) 0)
  have h2 := card_image_le (s := Ico 1 (t / 2)) (f := fun j : ℕ => el a b c (2 * j) (1 - 2 * j))
  have h3 := card_image_le (s := Ico 1 (t / 2)) (f := fun j : ℕ => el a b c (1 - 2 * j) 0)
  have h4 := card_image_le (s := Ico 1 (t / 2)) (f := fun j : ℕ => el a b c 0 (2 * j))
  refine (card_union_le _ _).trans ?_
  rw [card_singleton]
  have h5 := card_union_le (((Ico 1 (t / 2)).image fun j : ℕ => el a b c (2 * j) (1 - 2 * j)) ∪
    ((Ico 1 (t / 2)).image fun j : ℕ => el a b c (1 - 2 * j) 0)) ((Ico 1 (t / 2)).image fun j : ℕ => el a b c 0 (2 * j))
  omega

section
variable {u : ℤ} (T : Tor a b c r (Subgroup.closure {b, c}) χ u t) (ht : Even t)
include T ht

/-- What the star joins. -/
lemma star_joins {S : Setoid (G ⧸ Subgroup.closure {b, c})} (p : G ⧸ Subgroup.closure {b, c})
    (h0 : S (P a b c (Subgroup.closure {b, c}) 0) p) (h1 : S (Q a b c (Subgroup.closure {b, c}) 0) p)
    (hS : ∀ i j : ℤ, el a b c i j ∈ star0 a b c t → S (P a b c _ i) (Q a b c _ j) ∧ S (P a b c _ i) (R a b c _ (i + j)))
    (h2 : S (P a b c (Subgroup.closure {b, c}) 1) p) (h3 : S (R a b c (Subgroup.closure {b, c}) 0) p) :
    ∀ x, S x p := by
  have t2 := T.t2
  obtain ⟨n, hn⟩ := ht
  have a1 := hS 0 1 (by unfold star0; simp)
  have k1 : S (Q a b c _ 1) p := S.trans (S.symm a1.1) h0
  have k2 : S (R a b c _ 1) p := S.trans (S.symm a1.2) h0
  have e1 : ∀ j : ℕ, 1 ≤ j → j < t / 2 → S (P a b c _ (2 * j)) p ∧ S (Q a b c _ (1 - 2 * j)) p := fun j j1 j2 => by
    have := hS (2 * j) (1 - 2 * j) (by
      unfold star0
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_Ico.2 ⟨j1, j2⟩)))))
    rw [show (2 * j + (1 - 2 * j) : ℤ) = 1 by ring] at this
    have h := S.trans this.2 k2
    exact ⟨h, S.trans (S.symm this.1) h⟩
  have e2 : ∀ j : ℕ, 1 ≤ j → j < t / 2 → S (P a b c _ (1 - 2 * j)) p ∧ S (R a b c _ (1 - 2 * j)) p := fun j j1 j2 => by
    have := hS (1 - 2 * j) 0 (by
      unfold star0
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_Ico.2 ⟨j1, j2⟩)))))
    rw [add_zero] at this
    have h := S.trans this.1 h1
    exact ⟨h, S.trans (S.symm this.2) h⟩
  have e3 : ∀ j : ℕ, 1 ≤ j → j < t / 2 → S (Q a b c _ (2 * j)) p ∧ S (R a b c _ (2 * j)) p := fun j j1 j2 => by
    have := hS 0 (2 * j) (by
      unfold star0
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_Ico.2 ⟨j1, j2⟩))))
    rw [zero_add] at this
    exact ⟨S.trans (S.symm this.1) h0, S.trans (S.symm this.2) h0⟩
  have all : ∀ m : ℕ, m < t → S (P a b c _ m) p ∧ S (Q a b c _ m) p ∧ S (R a b c _ m) p := by
    intro m hm
    by_cases m0 : m = 0
    · subst m0; exact ⟨h0, h1, h3⟩
    by_cases m1 : m = 1
    · subst m1; exact ⟨by simpa using h2, by simpa using k1, by simpa using k2⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · have q1 := e1 j (by omega) (by omega)
      have q3 := e3 j (by omega) (by omega)
      push_cast
      exact ⟨q1.1, q3.1, q3.2⟩
    · have q1 := e1 (n - j) (by omega) (by omega)
      have q2 := e2 (n - j) (by omega) (by omega)
      have hd : (t : ℤ) ∣ (1 - 2 * (n - j : ℕ)) - ((2 * j + 1 : ℕ) : ℤ) := ⟨-1, by push_cast [Nat.cast_sub (show j ≤ n by omega)]; rw [hn]; push_cast; ring⟩
      rw [T.P_eq.2 hd] at q2
      rw [T.Q_eq.2 hd] at q1
      rw [T.R_eq.2 hd] at q2
      exact ⟨q2.1, q1.2, q2.2⟩
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨i, h⟩ := T.cover g
  obtain ⟨m, hm, h1⟩ := red (t := t) (by omega) i
  obtain ⟨b1, b2, b3⟩ := all m hm
  rcases h with h | h | h <;> rw [h]
  · rwa [T.P_eq.2 h1]
  · rwa [T.Q_eq.2 h1]
  · rwa [T.R_eq.2 h1]

end

/-- From a tree that may be too small. -/
lemma of_small [Fintype G] (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {n : ℕ} {x : ℕ → G}
    (W : Data a b c (orderOf (b * c)) n x) (hn : 0 < n) {S : Finset G}
    (hS : JoinsAll a b (walkPoints a (Subgroup.closure {b, c}) n x :
      Set (G ⧸ Subgroup.closure {b, c})) S) {l : ℕ} (hl : S.card ≤ l)
    (hcard : 2 * l + n = Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h1 : l ≤ Fintype.card G := by
    have := Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective (s := Subgroup.closure {b, c}))
    rw [Nat.card_eq_fintype_card (α := G)] at this
    omega
  obtain ⟨S', h2, h4⟩ := Finset.exists_superset_card_eq hl h1
  exact hamilton_of_forest ha hb hc hab hac hbc hgen h3 W hn (S := S')
    (fun R hR => hS R ⟨hR.1, fun g hg => hR.2 g (h2 hg)⟩) (by omega)

section
variable [Fintype G] (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (ht : Even t)
include ha hb hc hab hac hbc hgen h3 ht

theorem edge0 (T : Tor a b c r (Subgroup.closure {b, c}) χ 0 t) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have t2 := T.t2
  have hr : c = r := by have := T.cr; rwa [zpow_zero, one_mul] at this
  have hac' : a * c = c * a := by rw [hr]; exact T.ar
  have w0 : walk a (fun _ => c) 0 = 1 := rfl
  have w1 : walk a (fun _ => c) 1 = a * c := by simp [walk]
  have w2 : walk a (fun _ => c) 2 = 1 := by
    simp only [walk, one_mul]; rw [hac', mul_assoc c a a, T.H.a2, mul_one, T.H.c2]
  have p1 : ((walk a (fun _ => c) 1 : G) : G ⧸ Subgroup.closure {b, c}) = Q a b c _ 0 := by
    rw [w1, QuotientGroup.mk_mul_of_mem _ T.H.c_mem, Q, zpow_zero, one_mul]
  have p0 : ((walk a (fun _ => c) 0 : G) : G ⧸ Subgroup.closure {b, c}) = P a b c _ 0 := by rw [w0, P, zpow_zero]
  have W : Data a b c (orderOf (b * c)) 2 (fun _ => c) := flat (fun _ => Or.inr rfl) w2 (by
    intro i hi j hj h
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · rfl
    · rw [p0, p1] at h; exact (T.P_ne_Q _ _ h).elim
    · rw [p0, p1] at h; exact (T.P_ne_Q _ _ h.symm).elim
    · rfl)
  refine of_small ha hb hc hab hac hbc hgen h3 W two_pos (S := insert (el a b c 1 (-1)) (star0 a b c t))
    (l := 3 * (t / 2) - 1) ?_ ?_ ?_
  · rintro S ⟨q1, q2⟩
    have m0 : P a b c (Subgroup.closure {b, c}) 0 ∈ (walkPoints a (Subgroup.closure {b, c}) 2 (fun _ => c) :
        Set (G ⧸ Subgroup.closure {b, c})) := by
      rw [walkPoints]; exact mem_coe.2 (mem_image.2 ⟨0, by simp, p0⟩)
    have m1 : Q a b c (Subgroup.closure {b, c}) 0 ∈ (walkPoints a (Subgroup.closure {b, c}) 2 (fun _ => c) :
        Set (G ⧸ Subgroup.closure {b, c})) := by
      rw [walkPoints]; exact mem_coe.2 (mem_image.2 ⟨1, by simp, p1⟩)
    have hS : ∀ i j : ℤ, el a b c i j ∈ insert (el a b c 1 (-1)) (star0 a b c t) →
        S (P a b c _ i) (Q a b c _ j) ∧ S (P a b c _ i) (R a b c _ (i + j)) := fun i j h => by
      have := q2 _ h
      unfold el at this
      rwa [T.p0, T.q0, T.r0] at this
    -- the hexagon with `P 1` and `R 0`, joined through `Q (-1)`
    have h4 := hS 1 (-1) (mem_insert_self _ _)
    have h5 : S (Q a b c _ (-1)) (P a b c _ 0) := by
      have hq := (hS 0 1 (mem_insert_of_mem (by unfold star0; simp)))
      obtain ⟨n, hn⟩ := ht
      by_cases h : t = 2
      · have : Q a b c (Subgroup.closure {b, c}) (-1) = Q a b c _ 1 := T.Q_eq.2 ⟨-1, by rw [h]; norm_num⟩
        rw [this]; exact S.symm hq.1
      · have := hS (2 * (1 : ℕ)) (1 - 2 * (1 : ℕ)) (mem_insert_of_mem (by
          unfold star0
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.2 ⟨1, mem_Ico.2 ⟨le_rfl, by omega⟩, rfl⟩)))))
        norm_num at this hq
        exact S.trans (S.symm this.1) (S.trans this.2 (S.symm hq.2))
    have h6 : S (P a b c _ 1) (P a b c _ 0) := S.trans h4.1 h5
    have := star_joins T ht (S := S) (P a b c _ 0) (S.refl _) (q1 _ m1 _ m0)
      (fun i j h => hS i j (mem_insert_of_mem h)) h6 (by
        have := h4.2; norm_num at this; exact S.trans (S.symm this) h6)
    exact fun x y => S.trans (this x) (S.symm (this y))
  · have h1 := card_insert_le (el a b c 1 (-1)) (star0 a b c t)
    have h2 := card_star0 (a := a) (b := b) (c := c) (t := t)
    omega
  · rw [T.card_points]; obtain ⟨n, hn⟩ := ht; omega

theorem edge1 (T : Tor a b c r (Subgroup.closure {b, c}) χ 1 t) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have t2 := T.t2
  have hr : r = b * c * b := by
    have h1 := T.cr
    have h2 : X b c * (b * c * b) = c := by
      simp only [X, pow_two, mul_assoc]
      rw [← mul_assoc b b, T.H.b2, one_mul, ← mul_assoc c c, T.H.c2, one_mul, T.H.b2, mul_one]
    rw [zpow_one] at h1
    exact mul_left_cancel (h1.symm.trans h2.symm)
  have hac' : a * (b * c * b) = b * c * b * a := by rw [← hr]; exact T.ar
  let x : ℕ → G := fun i => if Even i then c else b
  have x0 : x 0 = c := by simp [x]
  have x1 : x 1 = b := by simp [x]
  have x2 : x 2 = c := by simp [x]
  have x3 : x 3 = b := by simp [x]; intro h; exact absurd h (by decide)
  have w1 : walk a x 1 = a * c := by simp [walk, x0]
  have w2 : walk a x 2 = a * c * a * b := by simp [walk, x0, x1]
  have w3 : walk a x 3 = a * c * a * b * a * c := by simp [walk, x0, x1, x2]
  have w4 : walk a x 4 = 1 := by
    have e : walk a x 4 = a * c * a * b * a * c * a * b := by simp [walk, x0, x1, x2, x3]
    have br := T.H.braid
    rw [e]
    calc a * c * a * b * a * c * a * b = a * c * (a * b * a) * c * a * b := by simp only [mul_assoc]
      _ = a * c * b * (a * (b * c * b)) * b * a * b := by
        rw [br]; simp only [mul_assoc]; rw [← mul_assoc b b (a * b), T.H.b2, one_mul]
      _ = a * (c * (b * b) * c) * (b * a * b) * a * b := by rw [hac']; simp only [mul_assoc]
      _ = 1 := by
        rw [T.H.b2, mul_one, T.H.c2, mul_one, ← br]
        rw [show a * (a * b * a) * a * b = (a * a) * b * (a * a) * b by simp only [mul_assoc], T.H.a2, one_mul, mul_one, T.H.b2]
  have p0 : ((walk a x 0 : G) : G ⧸ Subgroup.closure {b, c}) = P a b c _ 0 := by rw [P, zpow_zero]; rfl
  have p1 : ((walk a x 1 : G) : G ⧸ Subgroup.closure {b, c}) = Q a b c _ 0 := by
    rw [w1, QuotientGroup.mk_mul_of_mem _ T.H.c_mem, Q, zpow_zero, one_mul]
  have p2 : ((walk a x 2 : G) : G ⧸ Subgroup.closure {b, c}) = P a b c _ 1 := by
    have h := T.q1 0 0
    rw [zpow_zero, zpow_zero, one_mul, one_mul, zero_add, T.H.bb, Q, ← T.smul_a, T.aQ] at h
    rw [w2, QuotientGroup.mk_mul_of_mem _ T.H.b_mem, mul_assoc]; exact h
  have p3 : ((walk a x 3 : G) : G ⧸ Subgroup.closure {b, c}) = R a b c _ 0 := by
    have h := T.r1 0 0
    rw [zpow_zero, zpow_zero, one_mul, one_mul, show (0 + 0 + 1 - 1 : ℤ) = 0 by ring, R, ← T.smul_a, T.aR, T.H.pb,
      QuotientGroup.mk_mul_of_mem _ (T.XD 0)] at h
    have br := T.H.braid
    have e : a * c * a * b * a = a * (c * b * a) * b := by
      calc _ = a * c * (a * b * a) := by simp only [mul_assoc]
        _ = _ := by rw [br]; simp only [mul_assoc]
    rw [w3, QuotientGroup.mk_mul_of_mem _ T.H.c_mem, e, QuotientGroup.mk_mul_of_mem _ T.H.b_mem]; exact h
  have P01 : P a b c (Subgroup.closure {b, c}) 0 ≠ P a b c _ 1 := fun h => by
    have := Int.le_of_dvd one_pos ((dvd_neg.1 (by simpa using T.P_eq.1 h)))
    omega
  have W : Data a b c (orderOf (b * c)) 4 x := flat (fun i => by by_cases h : Even i <;> simp [x, h]) w4 (by
    intro i hi j hj h
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | (exfalso; simp only [p0, p1, p2, p3] at h
           first
            | exact P01 h
            | exact P01 h.symm
            | exact T.P_ne_Q _ _ h
            | exact T.P_ne_Q _ _ h.symm
            | exact T.P_ne_R _ _ h
            | exact T.P_ne_R _ _ h.symm
            | exact T.Q_ne_R _ _ h
            | exact T.Q_ne_R _ _ h.symm))
  refine of_small ha hb hc hab hac hbc hgen h3 W four_pos (S := star0 a b c t) (l := 3 * (t / 2) - 2) ?_ ?_ ?_
  · rintro S ⟨q1, q2⟩
    have mm : ∀ i < 4, ((walk a x i : G) : G ⧸ Subgroup.closure {b, c}) ∈
        (walkPoints a (Subgroup.closure {b, c}) 4 x : Set (G ⧸ Subgroup.closure {b, c})) := fun i hi => by
      rw [walkPoints]; exact mem_coe.2 (mem_image.2 ⟨i, by simpa using hi, rfl⟩)
    have m0 := mm 0 (by norm_num)
    have m1 := mm 1 (by norm_num)
    have m2 := mm 2 (by norm_num)
    have m3 := mm 3 (by norm_num)
    rw [p0] at m0; rw [p1] at m1; rw [p2] at m2; rw [p3] at m3
    have := star_joins T ht (S := S) (P a b c _ 0) (S.refl _) (q1 _ m1 _ m0) (fun i j h => by
      have := q2 _ h
      unfold el at this
      rwa [T.p0, T.q0, T.r0] at this) (q1 _ m2 _ m0) (q1 _ m3 _ m0)
    exact fun x y => S.trans (this x) (S.symm (this y))
  · have h2 := card_star0 (a := a) (b := b) (c := c) (t := t)
    omega
  · rw [T.card_points]; obtain ⟨n, hn⟩ := ht; omega

end
end ReflAbel
