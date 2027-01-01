import ReflAbel.Tree

/-! The tree joins all cycles, and the number of cycles. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns Finset
open Dense (Uc Rx Ord cy Cy cy_iff)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {v t : ℕ}

namespace Tor

lemma f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

/-- The number of points. -/
lemma card_points {u : ℤ} [Finite G] (T : Tor a b c r D χ u t) : Nat.card (G ⧸ D) = 3 * t := by
  have t2 := T.t2
  let f : Fin 3 × Fin t → G ⧸ D := fun q =>
    if q.1 = 0 then P a b c D (q.2 : ℕ) else if q.1 = 1 then Q a b c D (q.2 : ℕ) else R a b c D (q.2 : ℕ)
  have small : ∀ i j : Fin t, (t : ℤ) ∣ ((i : ℕ) : ℤ) - (j : ℕ) → i = j := fun i j h => by
    have h1 := i.2
    have h2 := j.2
    have := dv h (by omega) (by omega)
    exact Fin.ext (by omega)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      have hx := f3 x
      have hy := f3 y
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [f] at h
      · rw [small _ _ (T.P_eq.1 h)]
      · exact (T.P_ne_Q _ _ h).elim
      · exact (T.P_ne_R _ _ h).elim
      · exact (T.P_ne_Q _ _ h.symm).elim
      · rw [small _ _ (T.Q_eq.1 h)]
      · exact (T.Q_ne_R _ _ h).elim
      · exact (T.P_ne_R _ _ h.symm).elim
      · exact (T.Q_ne_R _ _ h.symm).elim
      · rw [small _ _ (T.R_eq.1 h)]
    · intro p
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨i, h⟩ := T.cover g
      obtain ⟨m, hm, h1⟩ := red (t := t) (by omega) i
      rcases h with h | h | h
      · exact ⟨(0, ⟨m, hm⟩), by simp only [f]; rw [h]; simpa using (T.P_eq.2 h1).symm⟩
      · exact ⟨(1, ⟨m, hm⟩), by simp only [f]; rw [h]; simpa using (T.Q_eq.2 h1).symm⟩
      · exact ⟨(2, ⟨m, hm⟩), by simp only [f]; rw [h]; simpa using (T.R_eq.2 h1).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fin, Nat.card_fin]

variable (T : Tor a b c r D χ v t) (I : Invs a b c) [Fintype G] (v2 : 2 ≤ v) (vt : v < t) (ht : Even t)
include T I v2 vt ht

lemma ord_P {n : ℤ} : Ord a b c D (cu a b c) 2 (P a b c D n) ↔ ¬ (t : ℤ) ∣ n - 0 ∧ ¬ (t : ℤ) ∣ n - v := by
  have key : ∀ k s, ((ct a b c k s : G) : G ⧸ D) = P a b c D v ∨ ((ct a b c k s : G) : G ⧸ D) = Q a b c D v ∨
      ((ct a b c k s : G) : G ⧸ D) = R a b c D (1 - v) := fun k s => by
    rcases z3 k with rfl | rfl | rfl <;> cases s
    exacts [Or.inr (Or.inr T.Uc0f), Or.inr (Or.inl T.Uc0t), Or.inr (Or.inl T.Uc1f), Or.inl T.Uc1t, Or.inl T.Uc2f,
      Or.inr (Or.inr T.Uc2t)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 0 ((T.P_eq.2 h).trans T.cP0.symm),
      fun h => h2 1 1 true one_pos one_lt_two ((T.P_eq.2 h).trans T.Uc1t.symm)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k h => ?_, fun k j s h0 hj h => ?_⟩
    · rcases z3 k with rfl | rfl | rfl
      · exact h1 (T.P_eq.1 (h.trans T.cP0))
      · exact T.P_ne_R _ _ (h.trans T.cP1)
      · exact T.P_ne_Q _ _ (h.trans T.cP2)
    · obtain rfl : j = 1 := by omega
      rcases key k s with e | e | e
      exacts [h2 (T.P_eq.1 (h.trans e)), T.P_ne_Q _ _ (h.trans e), T.P_ne_R _ _ (h.trans e)]

lemma ord_Q {n : ℤ} : Ord a b c D (cu a b c) 2 (Q a b c D n) ↔ ¬ (t : ℤ) ∣ n - 0 ∧ ¬ (t : ℤ) ∣ n - v := by
  have key : ∀ k s, ((ct a b c k s : G) : G ⧸ D) = P a b c D v ∨ ((ct a b c k s : G) : G ⧸ D) = Q a b c D v ∨
      ((ct a b c k s : G) : G ⧸ D) = R a b c D (1 - v) := fun k s => by
    rcases z3 k with rfl | rfl | rfl <;> cases s
    exacts [Or.inr (Or.inr T.Uc0f), Or.inr (Or.inl T.Uc0t), Or.inr (Or.inl T.Uc1f), Or.inl T.Uc1t, Or.inl T.Uc2f,
      Or.inr (Or.inr T.Uc2t)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 2 ((T.Q_eq.2 h).trans T.cP2.symm),
      fun h => h2 0 1 true one_pos one_lt_two ((T.Q_eq.2 h).trans T.Uc0t.symm)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k h => ?_, fun k j s h0 hj h => ?_⟩
    · rcases z3 k with rfl | rfl | rfl
      · exact T.P_ne_Q _ _ (h.trans T.cP0).symm
      · exact T.Q_ne_R _ _ (h.trans T.cP1)
      · exact h1 (T.Q_eq.1 (h.trans T.cP2))
    · obtain rfl : j = 1 := by omega
      rcases key k s with e | e | e
      exacts [T.P_ne_Q _ _ (h.trans e).symm, h2 (T.Q_eq.1 (h.trans e)), T.Q_ne_R _ _ (h.trans e)]

lemma ord_R {n : ℤ} : Ord a b c D (cu a b c) 2 (R a b c D n) ↔ ¬ (t : ℤ) ∣ n - 1 ∧ ¬ (t : ℤ) ∣ n - (1 - v) := by
  have key : ∀ k s, ((ct a b c k s : G) : G ⧸ D) = P a b c D v ∨ ((ct a b c k s : G) : G ⧸ D) = Q a b c D v ∨
      ((ct a b c k s : G) : G ⧸ D) = R a b c D (1 - v) := fun k s => by
    rcases z3 k with rfl | rfl | rfl <;> cases s
    exacts [Or.inr (Or.inr T.Uc0f), Or.inr (Or.inl T.Uc0t), Or.inr (Or.inl T.Uc1f), Or.inl T.Uc1t, Or.inl T.Uc2f,
      Or.inr (Or.inr T.Uc2t)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 1 ((T.R_eq.2 h).trans T.cP1.symm),
      fun h => h2 0 1 false one_pos one_lt_two ((T.R_eq.2 h).trans T.Uc0f.symm)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k h => ?_, fun k j s h0 hj h => ?_⟩
    · rcases z3 k with rfl | rfl | rfl
      · exact T.P_ne_R _ _ (h.trans T.cP0).symm
      · exact h1 (T.R_eq.1 (h.trans T.cP1))
      · exact T.Q_ne_R _ _ (h.trans T.cP2).symm
    · obtain rfl : j = 1 := by omega
      rcases key k s with e | e | e
      exacts [T.P_ne_R _ _ (h.trans e).symm, T.Q_ne_R _ _ (h.trans e).symm, h2 (T.R_eq.1 (h.trans e))]

/-- **The tree joins all cycles.** -/
theorem joins : JoinsV a b (cy a b c (cu a b c) 2) (star a b c (JJ v t) ∪ four a b c v t) := by
  have Rr := T.rg (T.ndvd (by omega) vt)
  have ht' := ht
  obtain ⟨n, hn⟩ := ht'
  have v0 : 0 < v := by omega
  intro S hS
  -- the class of the curve
  let Gd : G → Prop := fun x => S (cy a b c (cu a b c) 2 x) (cy a b c (cu a b c) 2 1)
  have re : ∀ {x y : G}, Rx a b c (cu a b c) 2 x y → Gd y → Gd x := fun h h' => by
    simp only [Gd]; rw [cy_iff.2 h]; exact h'
  have one : ∀ {x : G}, Rx a b c (cu a b c) 2 x 1 → Gd x := fun h => re h (S.refl _)
  have hx1 : ∀ e ∈ star a b c (JJ v t) ∪ four a b c v t, Gd e ∨ Gd (e * a) ∨ Gd (e * b * a) →
      Gd e ∧ Gd (e * a) ∧ Gd (e * b * a) := by
    intro e he h
    obtain ⟨h1, h2⟩ := hS e he
    have h3 : Gd e := by
      rcases h with h | h | h
      exacts [h, S.trans h1 h, S.trans h2 h]
    exact ⟨h3, S.trans (S.symm h1) h3, S.trans (S.symm h2) h3⟩
  let Gp : G ⧸ D → Prop := fun p => ∀ x : G, (x : G ⧸ D) = p → Gd x
  have sp : ∀ {x : G}, Ord a b c D (cu a b c) 2 (x : G ⧸ D) → Gd x → Gp (x : G ⧸ D) := fun {x} h h' y hy =>
    re (ord_full T.H I T.xa T.xb T.xc Rr h hy).symm h'
  have small : ∀ {x : ℤ}, (t : ℤ) ∣ x → -(3 * t : ℤ) < x → x < 3 * t →
      x = -(2 * t : ℤ) ∨ x = -t ∨ x = 0 ∨ x = t ∨ x = 2 * t := fun h => dv h
  -- from a hexagon of the tree to its points
  have gP : ∀ i j : ℤ, ¬ (t : ℤ) ∣ i - 0 → ¬ (t : ℤ) ∣ i - v → Gd (el a b c i j) → Gp (P a b c D i) := fun i j h1 h2 h => by
    have e := T.p0 i j
    rw [← e]; exact sp (by rw [e]; exact (T.ord_P I v2 vt ht).2 ⟨h1, h2⟩) h
  have gQ : ∀ i j : ℤ, ¬ (t : ℤ) ∣ j - 0 → ¬ (t : ℤ) ∣ j - v → Gd (el a b c i j * a) → Gp (Q a b c D j) := fun i j h1 h2 h => by
    have e := T.q0 i j
    rw [← e]; exact sp (by rw [e]; exact (T.ord_Q I v2 vt ht).2 ⟨h1, h2⟩) h
  have gR : ∀ i j l : ℤ, l = i + j → ¬ (t : ℤ) ∣ l - 1 → ¬ (t : ℤ) ∣ l - (1 - v) → Gd (el a b c i j * b * a) →
      Gp (R a b c D l) := by
    rintro i j l rfl h1 h2 h
    have e := T.r0 i j
    rw [← e]; exact sp (by rw [e]; exact (T.ord_R I v2 vt ht).2 ⟨h1, h2⟩) h
  have inS : ∀ j ∈ JJ v t, el a b c (2 * j) (1 - 2 * j) ∈ star a b c (JJ v t) ∪ four a b c v t ∧
      el a b c (1 - 2 * j) 0 ∈ star a b c (JJ v t) ∪ four a b c v t ∧
      el a b c 0 (2 * j) ∈ star a b c (JJ v t) ∪ four a b c v t := by
    intro j hj
    unfold star
    refine ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hj))),
      mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hj))),
      mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hj))⟩
  -- the points of the star
  have st : ∀ m : ℕ, m < t → m ≠ 0 → m ≠ 1 → m ≠ v → m + v ≠ t + 1 →
      Gp (P a b c D m) ∧ Gp (Q a b c D m) ∧ Gp (R a b c D m) := by
    intro m hm h0 h1 hv hv'
    obtain ⟨j, hj, h⟩ := star_num v2 vt ht hm h0 h1 hv hv'
    obtain ⟨j0, j1, j2, j3⟩ := mem_JJ v2 vt ht hj
    obtain ⟨i1, i2, i3⟩ := inS j hj
    have e1 := hx1 _ i1 (Or.inr (Or.inr (one (T.curve_e1 v0 vt I _))))
    have e2 := hx1 _ i2 (Or.inr (Or.inl (one (T.curve_e2 v0 vt I _))))
    have e3 := hx1 _ i3 (Or.inl (one (T.curve_e3 v0 vt I _)))
    have nd : ∀ x : ℤ, -(t : ℤ) < x → x < t → x ≠ 0 → ¬ (t : ℤ) ∣ x := fun x h1 h2 h3 h => by
      have := small h (by omega) (by omega); omega
    have nd' : ∀ x : ℤ, -(2 * t : ℤ) < x → x < 2 * t → x ≠ 0 → x ≠ t → x ≠ -t → ¬ (t : ℤ) ∣ x := fun x h1 h2 h3 h4 h5 h => by
      have := small h (by omega) (by omega); omega
    rcases h with h | h
    · rw [T.P_eq.2 h, T.Q_eq.2 h, T.R_eq.2 h]
      refine ⟨gP _ _ ?_ ?_ e1.1, gQ _ _ ?_ ?_ e3.2.1, gR _ _ _ (by ring) ?_ ?_ e3.2.2⟩ <;>
        exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [T.P_eq.2 h, T.Q_eq.2 h, T.R_eq.2 h]
      refine ⟨gP _ _ ?_ ?_ e2.1, gQ _ _ ?_ ?_ e1.2.1, gR _ _ _ (by ring) ?_ ?_ e2.2.2⟩ <;>
        exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have st' : ∀ x : ℤ, ∀ m : ℕ, m < t → x - m = 0 ∨ x - m = t ∨ x - m = -t → m ≠ 0 → m ≠ 1 → m ≠ v → m + v ≠ t + 1 →
      Gp (P a b c D x) ∧ Gp (Q a b c D x) ∧ Gp (R a b c D x) := by
    intro x m hm hx h0 h1 hv hv'
    have h : (t : ℤ) ∣ x - m := by
      rcases hx with hx | hx | hx <;> rw [hx]
      exacts [dvd_zero _, Dvd.intro _ (mul_neg_one _)]
    rw [T.P_eq.2 h, T.Q_eq.2 h, T.R_eq.2 h]
    exact st m hm h0 h1 hv hv'
  have nd' : ∀ x : ℤ, -(2 * t : ℤ) < x → x < 2 * t → x ≠ 0 → x ≠ t → x ≠ -t → ¬ (t : ℤ) ∣ x := fun x h1 h2 h3 h4 h5 h => by
    have := small h (by omega) (by omega); omega
  have ptQ : ∀ i j : ℤ, ((el a b c i j * a : G) : G ⧸ D) = Q a b c D j := T.q0
  have ptR : ∀ i j : ℤ, ((el a b c i j * b * a : G) : G ⧸ D) = R a b c D (i + j) := T.r0
  have eqR : ∀ {i j : ℤ}, i - j = 0 ∨ i - j = t ∨ i - j = -t → R a b c D i = R a b c D j := fun {i j} h => by
    refine T.R_eq.2 ?_
    rcases h with h | h | h <;> rw [h]
    exacts [dvd_zero _, Dvd.intro _ (mul_neg_one _)]
  have eqQ : ∀ {i j : ℤ}, i - j = 0 ∨ i - j = t ∨ i - j = -t → Q a b c D i = Q a b c D j := fun {i j} h => by
    refine T.Q_eq.2 ?_
    rcases h with h | h | h <;> rw [h]
    exacts [dvd_zero _, Dvd.intro _ (mul_neg_one _)]
  -- the other points
  have rest : Gp (P a b c D 1) ∧ Gp (P a b c D (1 - v)) ∧ Gp (Q a b c D 1) ∧ Gp (Q a b c D (1 - v)) ∧ Gp (R a b c D 0) ∧
      Gp (R a b c D v) ∧ Gd (ct a b c 0 true) ∧ Gd (ct a b c 0 false) := by
    by_cases h2v : 2 * v = t
    · have i1 : el a b c v 0 ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_left h2v]; simp
      have i2 : el a b c v 1 * (c * b) ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_left h2v]; simp
      have i3 : el a b c (1 - v) 1 ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_left h2v]; simp
      have i4 : el a b c 1 (-1) ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_left h2v]; simp
      have e1 := hx1 _ i1 (Or.inr (Or.inl (one (T.curve_e2 v0 vt I _))))
      have g1 : Gp (R a b c D v) := gR _ _ _ (by ring) (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e1.2.2
      have gF : Gd (ct a b c 0 false) := re (by
        have := T.band_F v0 vt I (j := v - 1) (by omega)
        rwa [show (-v + (v - 1 : ℕ) + 1 : ℤ) = 0 by omega] at this) e1.1
      have g2 : Gp (R a b c D 2) := by
        by_cases h : v = 2
        · subst h; exact g1
        · exact (st' 2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2
      have e2 := hx1 _ i2 (Or.inr (Or.inl (g2 _ ((T.r1 v 1).trans (by congr 1; ring)))))
      have gT : Gd (ct a b c 0 true) := re (T.band_T1 v0 vt I (by omega)) e2.1
      have g3 : Gp (Q a b c D (1 - v)) := by
        have h1 := e2.2.2
        have e : ((el a b c v 1 * (c * b) * b * a : G) : G ⧸ D) = Q a b c D (1 - v) :=
          (T.q1 v 1).trans (eqQ (by omega))
        rw [← e]
        exact sp (by
          rw [e]; exact (T.ord_Q I v2 vt ht).2 ⟨nd' _ (by omega) (by omega) (by omega) (by omega) (by omega),
            nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩) h1
      have g4 : Gp (Q a b c D (-1)) := by
        by_cases h : v = 2
        · have : Q a b c D (-1) = Q a b c D (1 - v) := by congr 1; omega
          rw [this]; exact g3
        · exact (st' (-1) (t - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
      have e4 := hx1 _ i4 (Or.inr (Or.inl (g4 _ (ptQ _ _))))
      have g5 : Gp (P a b c D 1) := gP _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e4.1
      have g6 : Gp (R a b c D 0) := gR _ _ _ (by ring) (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e4.2.2
      have g7 : Gp (R a b c D (1 - v + 1)) := by
        by_cases h : v = 2
        · have : R a b c D (1 - v + 1) = R a b c D 0 := by congr 1; omega
          rw [this]; exact g6
        · exact (st' (1 - v + 1) (v + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2
      have e3 := hx1 _ i3 (Or.inr (Or.inr (g7 _ (ptR _ _))))
      exact ⟨g5, gP _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e3.1,
        gQ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e3.2.1, g3, g6, g1, gT, gF⟩
    · have i1 : el a b c v (1 - v) ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_right h2v]; simp
      have i2 : el a b c v (-v) ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_right h2v]; simp
      have i3 : el a b c (1 - v) 1 ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_right h2v]; simp
      have i4 : el a b c 1 (v - 1) ∈ star a b c (JJ v t) ∪ four a b c v t := by
        refine mem_union_right _ ?_; unfold four; rw [ite_eq_right h2v]; simp
      have e1 := hx1 _ i1 (Or.inr (Or.inr (one (T.curve_e1 v0 vt I _))))
      have g1 : Gp (Q a b c D (1 - v)) := gQ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e1.2.1
      have gF : Gd (ct a b c 0 false) := re (by
        have := T.band_F v0 vt I (j := 0) (by omega)
        rwa [show (-v + (0 : ℕ) + 1 : ℤ) = 1 - v by omega] at this) e1.1
      have tT : Gd (el a b c v (-v)) → Gd (ct a b c 0 true) := re (by
        have := T.band_T v0 vt I (j := t - v - 1) (by omega)
        have e : X b c ^ (((t - v - 1 : ℕ) : ℤ) + 1) = X b c ^ (-v : ℤ) := by
          rw [show ((t - v - 1 : ℕ) : ℤ) + 1 = -v + t by omega, zpow_add, T.X_one.2 dvd_rfl, mul_one]
        rwa [e] at this)
      -- the consequences of each hexagon
      have f2 : Gp (Q a b c D (-v)) → Gp (R a b c D 0) ∧ Gd (ct a b c 0 true) := fun h => by
        have e2 := hx1 _ i2 (Or.inr (Or.inl (h _ (ptQ _ _))))
        exact ⟨gR _ _ _ (by ring) (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e2.2.2, tT e2.1⟩
      have f3 : Gp (R a b c D (1 - v + 1)) → Gp (P a b c D (1 - v)) ∧ Gp (Q a b c D 1) := fun h => by
        have e3 := hx1 _ i3 (Or.inr (Or.inr (h _ (ptR _ _))))
        exact ⟨gP _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e3.1,
          gQ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e3.2.1⟩
      have f4 : Gp (Q a b c D (v - 1)) → Gp (P a b c D 1) ∧ Gp (R a b c D v) := fun h => by
        have e4 := hx1 _ i4 (Or.inr (Or.inl (h _ (ptQ _ _))))
        exact ⟨gP _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e4.1,
          gR _ _ _ (by ring) (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) e4.2.2⟩
      by_cases h : v = 2
      · obtain ⟨k1, k2⟩ := f2 (st' (-v) (t - v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
        obtain ⟨k3, k4⟩ := f3 (by rw [show (1 - v + 1 : ℤ) = 0 by omega]; exact k1)
        obtain ⟨k5, k6⟩ := f4 (by rw [show (v - 1 : ℤ) = 1 by omega]; exact k4)
        exact ⟨k5, k3, k4, g1, k1, k6, k2, gF⟩
      have key : Gp (P a b c D 1) ∧ Gp (R a b c D v) ∧ Gp (P a b c D (1 - v)) ∧ Gp (Q a b c D 1) := by
        by_cases h' : 2 * v = t + 2
        · obtain ⟨k5, k6⟩ := f4 (by rw [eqQ (i := v - 1) (j := 1 - v) (by omega)]; exact g1)
          obtain ⟨k3, k4⟩ := f3 (by rw [eqR (i := 1 - v + 1) (j := v) (by omega)]; exact k6)
          exact ⟨k5, k6, k3, k4⟩
        · obtain ⟨k5, k6⟩ := f4 (st' (v - 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
          obtain ⟨k3, k4⟩ := f3
            (st' (1 - v + 1) (t + 2 - v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2
          exact ⟨k5, k6, k3, k4⟩
      obtain ⟨k5, k6, k3, k4⟩ := key
      have k7 : Gp (Q a b c D (-v)) := by
        by_cases h' : v + 1 = t
        · rw [eqQ (i := -v) (j := 1) (by omega)]; exact k4
        · exact (st' (-v) (t - v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
      obtain ⟨k1, k2⟩ := f2 k7
      exact ⟨k5, k3, k4, g1, k1, k6, k2, gF⟩
  -- all elements
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := rest
  have all : ∀ x : G, Gd x := by
    intro x
    rcases T.cases v0 vt I x with h | h | h | h
    · obtain ⟨i, hi⟩ := T.cover x
      obtain ⟨m, hm, h1⟩ := red (t := t) (by omega) i
      have dv0 : ∀ {z : ℤ}, (m : ℤ) - z = 0 ∨ (m : ℤ) - z = t ∨ (m : ℤ) - z = -t → (t : ℤ) ∣ m - z := fun hz => by
        rcases hz with hz | hz | hz <;> rw [hz]
        exacts [dvd_zero _, Dvd.intro _ (mul_neg_one _)]
      rcases hi with hi | hi | hi
      · rw [T.P_eq.2 h1] at hi
        rw [hi, T.ord_P I v2 vt ht] at h
        have h0 : m ≠ 0 := fun h' => h.1 (dv0 (by omega))
        have hv : m ≠ v := fun h' => h.2 (dv0 (by omega))
        by_cases hm1 : m = 1
        · rw [hm1] at hi; exact p1 x hi
        by_cases hm2 : m + v = t + 1
        · exact p2 x (hi.trans (T.P_eq.2 (dv0 (by omega))))
        · exact (st m hm h0 hm1 hv hm2).1 x hi
      · rw [T.Q_eq.2 h1] at hi
        rw [hi, T.ord_Q I v2 vt ht] at h
        have h0 : m ≠ 0 := fun h' => h.1 (dv0 (by omega))
        have hv : m ≠ v := fun h' => h.2 (dv0 (by omega))
        by_cases hm1 : m = 1
        · rw [hm1] at hi; exact p3 x hi
        by_cases hm2 : m + v = t + 1
        · exact p4 x (hi.trans (T.Q_eq.2 (dv0 (by omega))))
        · exact (st m hm h0 hm1 hv hm2).2.1 x hi
      · rw [T.R_eq.2 h1] at hi
        rw [hi, T.ord_R I v2 vt ht] at h
        have h0 : m ≠ 1 := fun h' => h.1 (dv0 (by omega))
        have hv : m + v ≠ t + 1 := fun h' => h.2 (dv0 (by omega))
        by_cases hm1 : m = 0
        · rw [hm1] at hi; exact p5 x hi
        by_cases hm2 : m = v
        · rw [hm2] at hi; exact p6 x hi
        · exact (st m hm hm1 h0 hm2 hv).2.2 x hi
    · exact one h
    · exact re h p7
    · exact re h p8
  intro x y
  induction x using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
  induction y using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
  exact S.trans (all x) (S.symm (all y))

end Tor
end ReflAbel
