import Dense.RingCyc

/-! The free hexagons at the ring points: their two other points are on two different cycles, no one
of which is a short cycle of a ring, and a cycle contains at most two such points. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y : ℕ}

/-- A point off the curve and in no band of `P_q` and `P_{q+1}`. -/
def Only (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (q : ZMod 3) (p : G ⧸ D) : Prop :=
  (∀ k, p ≠ g k) ∧ ∀ j s, 0 < j → j < y → p ≠ (Uc a b c g q j s : G) ∧ p ≠ (Uc a b c g (q + 1) j s : G)

/-- A value of a ring, the larger one of the two. -/
structure Rv (a b c : G) (y κ : ℕ) : Prop where
  o1 : Od a b c y κ
  o2 : Od a b c y (y - κ)
  le : y ≤ 2 * κ

lemma z3c : ∀ q : ZMod 3, q + 2 + 1 = q ∧ q + 1 + 1 = q + 2 ∧ q ≠ q + 1 ∧ q ≠ q + 2 ∧
    q + 1 ≠ q + 2 := by decide

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (R : Rg a b c D χ g y) [Finite G]
include H xa xb xc T R

/-- Two bands with a common point. -/
lemma meet {k k' : ZMod 3} {j j' : ℕ} {s s' : Bool} (h0 : 0 < j) (hj : j < y) (h0' : 0 < j')
    (hj' : j' < y) (h : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g k' j' s') :
    (k' = k ∧ j' = j ∧ s' = s) ∨ (k' = k + 1 ∧ s = false ∧ j' = y - j ∧ Od a b c y (y - j)) ∨
      (k = k' + 1 ∧ s = true ∧ j' = y - j ∧ Od a b c y j) := by
  rcases t3 k k' with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Uc_same H xa xb xc T R h0 hj h0' hj' h
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, h1, h2⟩ := Uc_next H xa xb xc T R h0 hj h0' hj' h
    obtain rfl : j' = y - j := by omega
    exact Or.inr (Or.inl ⟨rfl, rfl, rfl, h2⟩)
  · have e := (z3c k).1.symm
    have h' : ((Uc a b c g (k + 2) j' s' : G) : G ⧸ D) = Uc a b c g (k + 2 + 1) j s := by
      rw [← e]; exact h.symm
    obtain ⟨-, rfl, h1, h2⟩ := Uc_next H xa xb xc T R h0' hj' h0 hj h'
    exact Or.inr (Or.inr ⟨e, rfl, by omega, h2⟩)

omit [Finite G] in
/-- A point of a band of `P_{q+2}` and of no other. -/
lemma only_od {q : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y)
    (h : Only a b c D g y q (Uc a b c g (q + 2) j s : G)) :
    (s = true → ¬ Od a b c y j) ∧ (s = false → ¬ Od a b c y (y - j)) := by
  constructor
  · rintro rfl h1
    have e := ring_eq H R (q + 1) h1
    rw [(z3c q).2.1] at e
    exact (h.2 (y - j) false (by omega) (by omega)).2 (by rw [e, p_pow H])
  · rintro rfl h1
    have e := ring_eq H R (q + 2) h1
    rw [(z3c q).1, show y - (y - j) = j by omega] at e
    exact (h.2 (y - j) true (by omega) (by omega)).1 (by rw [e, p_pow H])

lemma ring_clo {κ : ℕ} (h : Rv a b c y κ) : Clo a b c D g y
    {p | ∃ k j t, (j = κ ∨ j = y - κ) ∧ p = (Uc a b c g k j t : G)} := by
  have h1 := h.o1.1
  have h2 := h.o1.2.1
  rintro p ⟨k, j, t, hj, rfl⟩
  have j0 : 0 < j := by omega
  have j1 : j < y := by omega
  refine ⟨Uc_notP H xa xb xc T R t j0 j1, fun k' j' s' h0' hj' e => ?_⟩
  rcases meet H xa xb xc T R j0 j1 h0' hj' e with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
  · exact ⟨k', j', _, hj, rfl⟩
  · exact ⟨k', _, _, by omega, rfl⟩
  · exact ⟨k', _, _, by omega, rfl⟩

lemma only_clo {q : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y)
    (h : Only a b c D g y q (Uc a b c g (q + 2) j s : G)) : Clo a b c D g y
    {p | (∃ t, p = (Uc a b c g (q + 2) j t : G)) ∨
      (Od a b c y (y - j) ∧ ∃ t, p = (Uc a b c g q (y - j) t : G)) ∨
      (Od a b c y j ∧ ∃ t, p = (Uc a b c g (q + 1) (y - j) t : G))} := by
  obtain ⟨c1, c2⟩ := only_od H xa xb xc T R h0 hj h
  have nb' : ¬ (Od a b c y j ∧ Od a b c y (y - j)) := by
    rintro ⟨e1, e2⟩
    cases s
    exacts [c2 rfl e2, c1 rfl e1]
  obtain ⟨z1, z2, z3, z4, z5⟩ := z3c q
  have zi : ∀ {k k' : ZMod 3}, k + 1 = k' + 1 → k = k' := fun h => add_right_cancel h
  have ey : y - (y - j) = j := by omega
  rintro p (⟨t, rfl⟩ | ⟨ho, t, rfl⟩ | ⟨ho, t, rfl⟩)
  · refine ⟨Uc_notP H xa xb xc T R t h0 hj, fun k' j' s' h0' hj' e => ?_⟩
    rcases meet H xa xb xc T R h0 hj h0' hj' e with ⟨rfl, rfl, -⟩ | ⟨rfl, -, rfl, h1⟩ | ⟨h1, -, rfl, h2⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, _, by rw [z1]⟩)
    · obtain rfl := zi (z2.trans h1)
      exact Or.inr (Or.inr ⟨h2, _, rfl⟩)
  · refine ⟨Uc_notP H xa xb xc T R t (by omega) (by omega), fun k' j' s' h0' hj' e => ?_⟩
    rcases meet H xa xb xc T R (by omega) (by omega) h0' hj' e with
      ⟨rfl, rfl, -⟩ | ⟨-, -, -, h1⟩ | ⟨h1, -, rfl, -⟩
    · exact Or.inr (Or.inl ⟨ho, _, rfl⟩)
    · rw [ey] at h1; exact absurd ⟨h1, ho⟩ nb'
    · obtain rfl := zi (z1.trans h1)
      exact Or.inl ⟨_, by rw [ey]⟩
  · refine ⟨Uc_notP H xa xb xc T R t (by omega) (by omega), fun k' j' s' h0' hj' e => ?_⟩
    rcases meet H xa xb xc T R (by omega) (by omega) h0' hj' e with
      ⟨rfl, rfl, -⟩ | ⟨rfl, -, rfl, -⟩ | ⟨-, -, -, h1⟩
    · exact Or.inr (Or.inr ⟨ho, _, rfl⟩)
    · exact Or.inl ⟨_, by rw [z2, ey]⟩
    · exact absurd ⟨ho, h1⟩ nb'

/-- Such a point is ordinary or on a band of `P_{q+2}`. -/
lemma only_cases {q : ZMod 3} {p : G ⧸ D} (h : Only a b c D g y q p) : Ord a b c D g y p ∨
    ∃ j s, 0 < j ∧ j < y ∧ p = (Uc a b c g (q + 2) j s : G) := by
  by_cases h1 : ∃ j s, 0 < j ∧ j < y ∧ p = (Uc a b c g (q + 2) j s : G)
  · exact Or.inr h1
  · push Not at h1
    refine Or.inl ⟨h.1, fun k j s h0 hj => ?_⟩
    rcases t3 q k with rfl | rfl | rfl
    exacts [(h.2 j s h0 hj).1, (h.2 j s h0 hj).2, h1 j s h0 hj]

/-- Two such points on one cycle: they are equal, or the ends of a band. -/
theorem only_reach {q : ZMod 3} {x x' : G} (h : Only a b c D g y q (x : G ⧸ D))
    (h' : Only a b c D g y q (x' : G ⧸ D)) (hr : Rx a b c g y x x') : (x' : G ⧸ D) = x ∨
    ∃ j s, 0 < j ∧ j < y ∧ (x : G ⧸ D) = Uc a b c g (q + 2) j s ∧
      (x' : G ⧸ D) = Uc a b c g (q + 2) j (!s) := by
  rcases only_cases H xa xb xc T R h with h1 | ⟨j, s, h0, hj, e⟩
  · exact Or.inl (ord_eq H xa xb xc T R h1 h'.1 hr)
  · have h2 := clo_reach H xa xb xc T R (only_clo H xa xb xc T R h0 hj (e ▸ h)) hr h'.1
      (Or.inl ⟨s, e⟩)
    rcases h2 with ⟨t, h2⟩ | ⟨-, t, h2⟩ | ⟨-, t, h2⟩
    · by_cases ht : t = s
      · exact Or.inl (by rw [h2, ht, e])
      · obtain rfl : t = !s := by cases s <;> cases t <;> simp_all
        exact Or.inr ⟨j, s, h0, hj, e, h2⟩
    · exact absurd h2 (h'.2 _ _ (by omega) (by omega)).1
    · exact absurd h2 (h'.2 _ _ (by omega) (by omega)).2

/-- The short cycles of different rings are different. -/
theorem ring_reach {q : ZMod 3} {κ κ' : ℕ} (h : Rv a b c y κ) (h' : Rv a b c y κ')
    (hr : Rx a b c g y (Uc a b c g (q + 1) κ true) (Uc a b c g (q + 1) κ' true)) : κ = κ' := by
  have h0 := h.o1.1
  have h1 := h.o1.2.1
  have h2 := h.le
  have h2' := h'.le
  obtain ⟨k, j, t, hj, e⟩ := clo_reach H xa xb xc T R (ring_clo H xa xb xc T R h) hr
    (Uc_notP H xa xb xc T R true h'.o1.1 h'.o1.2.1) ⟨_, κ, true, Or.inl rfl, rfl⟩
  rcases meet H xa xb xc T R h'.o1.1 h'.o1.2.1 (by omega) (by omega) e with
    ⟨-, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ <;> omega

/-- They contain no such point. -/
theorem only_ring {q : ZMod 3} {κ : ℕ} {x : G} (h : Rv a b c y κ)
    (hx : Only a b c D g y q (x : G ⧸ D)) :
    ¬ Rx a b c g y x (Uc a b c g (q + 1) κ true) := by
  intro hr
  have h0 := h.o1.1
  have h1 := h.o1.2.1
  rcases only_cases H xa xb xc T R hx with h2 | ⟨j, s, j0, j1, e⟩
  · have := ord_eq H xa xb xc T R h2 (Uc_notP H xa xb xc T R true h0 h1) hr
    exact h2.2 _ _ _ h0 h1 this.symm
  · obtain ⟨k, j', t, hj, e'⟩ := clo_reach H xa xb xc T R (ring_clo H xa xb xc T R h) hr.symm
      hx.1 ⟨_, κ, true, Or.inl rfl, rfl⟩
    rw [e] at hx e'
    obtain ⟨c1, c2⟩ := only_od H xa xb xc T R j0 j1 hx
    have h3 : j = κ ∨ j = y - κ := by
      rcases meet H xa xb xc T R j0 j1 (by omega) (by omega) e' with
        ⟨-, h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, -, h3, -⟩ <;> omega
    have h4 : Od a b c y j ∧ Od a b c y (y - j) := by
      rcases h3 with rfl | rfl
      · exact ⟨h.o1, h.o2⟩
      · exact ⟨h.o2, by rw [show y - (y - κ) = κ by omega]; exact h.o1⟩
    cases s
    exacts [c2 rfl h4.2, c1 rfl h4.1]

/-- The two other points of a free hexagon. -/
lemma Xl_only {k l : ℕ} (F : Fr a b c y k l) (q : ZMod 3) (t : Bool) :
    Only a b c D g y q (nb a b (Xl a b c g q k l) t : G) := by
  refine ⟨fun k' => ?_, fun j s h0 hj => ⟨?_, ?_⟩⟩ <;> rw [← pt_W H]
  · exact Xl_notP H xa xb xc T R F q k'
  · exact Xl_prev H xa xb xc T R F q h0 hj
  · exact Xl_next H xa xb xc T R F q h0 (Or.inl hj)

/-- They are on different cycles. -/
theorem Xl_two {k l : ℕ} (F : Fr a b c y k l) (q : ZMod 3) :
    ¬ Rx a b c g y (nb a b (Xl a b c g q k l) false) (nb a b (Xl a b c g q k l) true) := by
  intro hr
  rcases only_reach H xa xb xc T R (Xl_only H xa xb xc T R F q false)
    (Xl_only H xa xb xc T R F q true) hr with h | ⟨j, s, h0, hj, h1, h2⟩
  · exact nb_ne' H _ _ h
  · refine Xl_noP H xa xb xc T R F q (q + 2) ?_
    have h3 := T (nb_ne' H (Xl a b c g q k l) false) (On.nb H _ _) (On.nb H _ _)
      (h' := hx a b (g (q + 2) * (c * b) ^ j))
      (by rw [h1, Uc, pt_W H]; exact On.nb H _ _) (by rw [Bool.not_false, h2, Uc, pt_W H]; exact On.nb H _ _)
    rw [h3]; exact onP3 H xb xc R.B _ _

/-- The hexagon is untouched. -/
lemma Xl_free {k l : ℕ} (F : Fr a b c y k l) (q : ZMod 3) :
    ∀ x ∈ hexagon a b (Xl a b c g q k l), col0 a b c g (fun _ => y - 1) (fun _ => False) x = a := by
  have h1 := Xl_noP H xa xb xc T R F q
  refine untouched3 H R.B (fun k h => h1 k ?_) (fun k j _ _ h => h1 k ?_)
  · rw [h]; exact on3 H xb xc R.B k
  · rw [h]; exact onP3 H xb xc R.B k j

/-- Different hexagons at the point have different other points. -/
lemma Xl_inj {k l l' : ℕ} (hk : Od a b c y k) (hl : l < k) (hl' : l' < k) {q : ZMod 3} {t t' : Bool}
    (h : ((nb a b (Xl a b c g q k l) t : G) : G ⧸ D) = nb a b (Xl a b c g q k l') t') :
    l = l' ∧ t = t' := by
  have t0 := R.big
  have := hk.2.1
  have e : ∀ l, ((Xl a b c g q k l : G) : G ⧸ D) = Uc a b c g (q + 1) k true := fun l => p_pow H _ _
  have o : ∀ l, On a b D ((Uc a b c g (q + 1) k true : G) : G ⧸ D) (hx a b (Xl a b c g q k l)) :=
    fun l => ⟨_, rfl, e l⟩
  have h1 := T (by rw [← e l]; exact nb_ne H _ t) (On.nb H _ _) (o l)
    (by rw [h]; exact On.nb H _ _) (o l')
  obtain rfl := hx_num H xb xc (by omega) (by omega) h1
  refine ⟨rfl, ?_⟩
  by_contra hs
  obtain rfl : t' = !t := by cases t <;> cases t' <;> simp_all
  exact nb_ne' H _ _ h

end

end Dense
