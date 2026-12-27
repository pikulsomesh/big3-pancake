import ReflDense.Lines

/-! No normal partition if the pairs of points in one bag are neighbours of two given points, and
neighbours have few common neighbours. -/

namespace ReflDense

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_bp)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m n e L : ℕ}

/-- the points that share a line with `p` -/
noncomputable def nbr (tr : T → Finset P) (p : P) : Finset P :=
  univ.filter fun q => q ≠ p ∧ ∃ t, p ∈ tr t ∧ q ∈ tr t

lemma mem_nbr {p q : P} : q ∈ nbr tr p ↔ q ≠ p ∧ ∃ t, p ∈ tr t ∧ q ∈ tr t := by simp [nbr]

lemma nbr_symm {p q : P} (h : q ∈ nbr tr p) : p ∈ nbr tr q := by
  obtain ⟨h1, t, h2, h3⟩ := mem_nbr.1 h
  exact mem_nbr.2 ⟨h1.symm, t, h3, h2⟩

/-- The lines at `S` with another point in `Y`. -/
lemma inc_le (Γ : GeoL tr m) (S : P) (Y : Finset P) :
    (univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card ≤ 2 * (Y ∩ nbr tr S).card := by
  have h1 : (univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t) ⊆
      (Y ∩ nbr tr S).biUnion fun R => univ.filter fun t => S ∈ tr t ∧ R ∈ tr t := by
    intro t ht
    obtain ⟨-, h1, R, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_biUnion.2 ⟨R, mem_inter.2 ⟨h2, mem_nbr.2 ⟨h3, t, h1, h4⟩⟩,
      mem_filter.2 ⟨mem_univ _, h1, h4⟩⟩
  refine (card_le_card h1).trans ?_
  rw [mul_comm]
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun R hR =>
    Γ.two (mem_nbr.1 (mem_inter.1 hR).2).1.symm)

/-- Few elements have a large value. -/
lemma few_large {α : Type*} (s : Finset α) (f : α → ℕ) {k C : ℕ} (h : ∑ x ∈ s, f x ≤ C) :
    (s.filter fun x => k ≤ f x).card * k ≤ C := by
  rw [← smul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.1 hx).2).trans
    ((sum_le_sum_of_subset (filter_subset _ _)).trans h)

section
variable (B : BagL tr X bag m n e) (N : Normal fun t => (tr t).image bag) {Np Nq : Finset P}
include B N

/-- the good lines -/
local notation "Gd" => hG N (wt' X bag) m
/-- the points in huge parts -/
local notation "Ap" => hA N X m

/-- the good lines with a point in `Np` and another one in `Nq`, both in huge parts -/
noncomputable def mx (X : Finset P) (bag : P → V) (N : Normal fun t => (tr t).image bag) (m : ℕ)
    (Np Nq : Finset P) : Finset T :=
  (hG N (wt' X bag) m).filter fun t => ∃ S ∈ tr t, ∃ R ∈ tr t, S ∈ hA N X m ∧ R ∈ hA N X m ∧
    S ∈ Np ∧ R ∈ Nq ∧ S ≠ R

/-- The two points of a good line in huge parts. -/
lemma good_pair {t : T} (ht : t ∈ Gd) : ∃ S ∈ tr t, ∃ R ∈ tr t, S ∈ Ap ∧ R ∈ Ap ∧ S ≠ R := by
  have K := host_hF B N
  have h1 := (mem_filter.1 ht).1
  obtain ⟨S, R, hne, h⟩ := card_eq_two.1 (K.two t h1)
  have hS : S ∈ hp N t := by rw [h]; simp
  have hR : R ∈ hp N t := by rw [h]; simp
  exact ⟨S, K.sub t h1 hS, R, K.sub t h1 hR, K.subA t h1 hS, K.subA t h1 hR, hne⟩

variable (sup : ∀ p, p ∉ X → p ∉ Np → p ∉ Nq → wt' X bag (bag p) = 1)
  (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
  (cP : Np.card ≤ m) (cQ : Nq.card ≤ m)

include sup cP cQ in
/-- The number of points in huge parts. -/
lemma A_le : (Ap).card ≤ 2 * m + 3000 * n := by
  obtain ⟨-, -, -, -, n5, -, -⟩ := numbers B N
  have h : Ap ⊆ (Np ∪ Nq) ∪ (Ap).filter fun p => wt' X bag (bag p) = 1 := by
    intro p hp
    by_cases h1 : p ∈ Np
    · exact mem_union_left _ (mem_union_left _ h1)
    by_cases h2 : p ∈ Nq
    · exact mem_union_left _ (mem_union_right _ h2)
    exact mem_union_right _ (mem_filter.2 ⟨hp, sup p (mem_filter.1 hp).2.1 h1 h2⟩)
  have h1 := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

include sup hP hQ cP cQ in
/-- Almost all good lines are mixed. -/
lemma mx_big : (Gd).card ≤ (mx X bag N m Np Nq).card + 3000 * n * m + 4 * L * m := by
  obtain ⟨-, -, -, -, n5, -, -⟩ := numbers B N
  have h : Gd ⊆ ((mx X bag N m Np Nq) ∪ ((Ap).filter fun p => wt' X bag (bag p) = 1).biUnion
      fun p => univ.filter fun t => p ∈ tr t) ∪
      ((Np.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Np, R ≠ S ∧ R ∈ tr t) ∪
        Nq.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Nq, R ≠ S ∧ R ∈ tr t) := by
    intro t ht
    obtain ⟨S, hS, R, hR, aS, aR, hne⟩ := good_pair B N ht
    have key : ∀ S ∈ tr t, S ∈ Ap → S ∉ Np → S ∉ Nq → t ∈ ((mx X bag N m Np Nq) ∪
        ((Ap).filter fun p => wt' X bag (bag p) = 1).biUnion
          fun p => univ.filter fun t => p ∈ tr t) := fun S hS aS h1 h2 =>
      mem_union_right _ (mem_biUnion.2 ⟨S, mem_filter.2 ⟨aS, sup S (mem_filter.1 aS).2.1 h1 h2⟩,
        mem_filter.2 ⟨mem_univ _, hS⟩⟩)
    by_cases h1 : S ∈ Np <;> by_cases h2 : S ∈ Nq <;> by_cases h3 : R ∈ Np <;>
      by_cases h4 : R ∈ Nq
    all_goals first
      | exact mem_union_left _ (key S hS aS h1 h2)
      | exact mem_union_left _ (key R hR aR h3 h4)
      | exact mem_union_left _ (mem_union_left _ (mem_filter.2
          ⟨ht, S, hS, R, hR, aS, aR, h1, h4, hne⟩))
      | exact mem_union_left _ (mem_union_left _ (mem_filter.2
          ⟨ht, R, hR, S, hS, aR, aS, h3, h2, hne.symm⟩))
      | exact mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨S, h1,
          mem_filter.2 ⟨mem_univ _, hS, R, h3, hne.symm, hR⟩⟩))
      | exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨S, h2,
          mem_filter.2 ⟨mem_univ _, hS, R, h4, hne.symm, hR⟩⟩))
  have h1 := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have h2 : (((Ap).filter fun p => wt' X bag (bag p) = 1).biUnion
      fun p => univ.filter fun t => p ∈ tr t).card ≤ 3000 * n * m :=
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun p _ => B.Γ.deg p)).trans
      (Nat.mul_le_mul_right _ n5)
  have h3 : ∀ Y : Finset P, Y.card ≤ m → (∀ S ∈ Y, (Y ∩ nbr tr S).card ≤ L) →
      (Y.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card ≤
        m * (2 * L) := fun Y hY hL =>
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ (2 * L) fun S hS =>
      (inc_le B.Γ S Y).trans (Nat.mul_le_mul_left _ (hL S hS)))).trans (Nat.mul_le_mul_right _ hY)
  have h4 := h3 Np cP hP
  have h5 := h3 Nq cQ hQ
  linarith

/-- **There is no normal partition.** -/
theorem contra (hL : ∀ p q, q ∈ nbr tr p → (nbr tr p ∩ nbr tr q).card ≤ L)
    (sup : ∀ p, p ∉ X → p ∉ Np → p ∉ Nq → wt' X bag (bag p) = 1)
    (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
    (cP : Np.card ≤ m) (cQ : Nq.card ≤ m) (hLn : L ≤ n) : False := by
  obtain ⟨n1, n2, n3, n4, -, -, n7⟩ := numbers B N
  have aA := A_le B N sup cP cQ
  have gM := mx_big B N sup hP hQ cP cQ
  have hGF : (Gd).card ≤ (hF N m).card := card_le_card (filter_subset _ _)
  have hnm := B.hnm
  have hn1 := B.n1
  have m0 : 0 < m := by omega
  have nm0 : 0 < n * m := Nat.mul_pos hn1 m0
  have hLm : L * m ≤ n * m := Nat.mul_le_mul_right _ hLn
  have hnmm : 10 ^ 30 * n * m ≤ m * m := Nat.mul_le_mul_right _ hnm
  obtain ⟨d, -⟩ : ∃ d : P, d ∈ Ap := card_pos.1 (by omega)
  set A := hA N X m with hAdef
  set M := mx X bag N m Np Nq with hM
  set z := zz X bag N d with hz
  have hMG : M ⊆ Gd := filter_subset _ _
  have hzt : ∀ t ∈ M, z t ∈ tr t ∧ z t ∉ A := fun t ht => zz_spec B N d t (hMG ht)
  have hzS : ∀ t ∈ M, z t ∈ zS N X bag := fun t ht => zz_mem B N d t (hMG ht)
  -- the mixed lines at a point
  let dg : P → ℕ := fun S => (M.filter fun t => S ∈ tr t).card
  have dgm : ∀ S, dg S ≤ m := fun S => (card_le_card fun t ht =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩).trans (B.Γ.deg S)
  have sdg : 2 * M.card ≤ ∑ S ∈ A, dg S := by
    simp only [dg, card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun t ht => ?_
    obtain ⟨S, hS, R, hR, aS, aR, -, -, hne⟩ := (mem_filter.1 ht).2
    rw [← card_filter, ← card_pair hne]
    refine card_le_card fun x hx => ?_
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_filter.2 ⟨aS, hS⟩, mem_filter.2 ⟨aR, hR⟩]
  have loss : ∑ S ∈ A, (m - dg S) ≤ 16000 * (n * m) := by
    have h1 : ∑ S ∈ A, (m - dg S) + ∑ S ∈ A, dg S = m * A.card := by
      rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S _ => Nat.sub_add_cancel (dgm S)
    linarith
  -- the outer points
  let Mz : P → ℕ := fun y => (M.filter fun t => z t = y).card
  let gg : P → ℕ := fun y => gz Gd z y
  have hMz : ∀ y, Mz y ≤ gg y := fun y => card_le_card (filter_subset_filter _ hMG)
  have ggm : ∀ y, gg y ≤ m := fun y => (card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h2 ▸ (zz_spec B N d t h1).1⟩).trans (B.Γ.deg y)
  have sM : M.card = ∑ y ∈ zS N X bag, Mz y := card_eq_sum_card_fiberwise hzS
  have sG : (Gd).card = ∑ y ∈ zS N X bag, gg y :=
    card_eq_sum_card_fiberwise fun t ht => zz_mem B N d t ht
  have ggb : ∀ y ∈ zS N X bag, m ≤ gg y + nz' N m y + n := fun y hy => gz_big B N d hy
  set Z1 := (zS N X bag).filter fun y => m ≤ 10000 * nz' N m y with hZ1
  have cZ1 : Z1.card * m ≤ 30000000 * (n * m) := by
    have h1 : ∑ y ∈ zS N X bag, 10000 * nz' N m y ≤ 30000000 * (n * m) := by
      rw [← mul_sum]
      have := (sum_nz' B N).trans n3
      linarith
    exact few_large _ _ h1
  have gg2 : ∀ y ∈ zS N X bag, y ∉ Z1 → 9998 * m ≤ 10000 * gg y := fun y hy h => by
    have h1 := ggb y hy
    have h2 : ¬ m ≤ 10000 * nz' N m y := fun h' => h (mem_filter.2 ⟨hy, h'⟩)
    omega
  have cZ2 : (zS N X bag \ Z1).card ≤ 2 * A.card := by
    have h1 : (zS N X bag \ Z1).card * (9998 * m) ≤ 10000 * (Gd).card := by
      rw [sG, mul_sum, ← smul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ fun y hy => gg2 y (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2).trans
        (sum_le_sum_of_subset sdiff_subset)
    refine Nat.le_of_mul_le_mul_right (c := m) ?_ m0
    have h2 : 0 ≤ (zS N X bag \ Z1).card * m := Nat.zero_le _
    linarith
  have mA : m * m ≤ 61 * (m * A.card) := by
    have := Nat.mul_le_mul_left m n1
    linarith
  -- a point with almost all lines mixed
  obtain ⟨z₀, -, hz0⟩ : ∃ y ∈ zS N X bag, 999 * m ≤ 1000 * Mz y := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ y ∈ zS N X bag, Mz y ≤ (if y ∈ Z1 then m else 0) + 2000 * (gg y - Mz y) := by
      intro y hy
      have h2 := hcon y hy
      split_ifs with h
      · exact ((hMz y).trans (ggm y)).trans (Nat.le_add_right _ _)
      · have h3 := gg2 y hy h
        omega
    have h2 := sum_le_sum h1
    rw [← sM, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul] at h2
    have h3 : ((zS N X bag).filter fun y => y ∈ Z1).card ≤ Z1.card :=
      card_le_card fun y hy => (mem_filter.1 hy).2
    have h4 : ∑ y ∈ zS N X bag, (gg y - Mz y) + M.card = (Gd).card := by
      rw [sM, sG, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => Nat.sub_add_cancel (hMz y)
    have h5 := Nat.mul_le_mul_right m h3
    linarith
  -- its neighbours
  set X0 := (A ∩ Np) ∩ nbr tr z₀ with hX0
  set F0 := Nq \ nbr tr z₀ with hF0
  have zne : ∀ t ∈ M, ∀ R, R ∈ A → R ≠ z t := fun t ht R hR h => (hzt t ht).2 (h ▸ hR)
  have cX0 : Mz z₀ ≤ 2 * X0.card := by
    refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ z₀ (A ∩ Np))
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    obtain ⟨S, hS, R, hR, aS, aR, pS, pR, hne⟩ := (mem_filter.1 h1).2
    exact mem_filter.2 ⟨mem_univ _, h2 ▸ (hzt t h1).1, S, mem_inter.2 ⟨aS, pS⟩,
      h2 ▸ zne t h1 S aS, hS⟩
  have cF0 : 2 * F0.card + Mz z₀ ≤ 2 * m := by
    have h1 : Mz z₀ ≤ 2 * (Nq ∩ nbr tr z₀).card := by
      refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ z₀ Nq)
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨S, hS, R, hR, aS, aR, pS, pR, hne⟩ := (mem_filter.1 h1).2
      exact mem_filter.2 ⟨mem_univ _, h2 ▸ (hzt t h1).1, R, pR, h2 ▸ zne t h1 R aR, hR⟩
    have h2 : F0.card + _ = _ := card_sdiff_add_card_inter Nq (nbr tr z₀)
    omega
  set X1 := X0.filter fun S => 999 * m ≤ 1000 * dg S with hX1
  have cX1 : X0.card * m ≤ X1.card * m + 16000000 * (n * m) := by
    have h1 : X0.card = X1.card + (X0.filter fun S => ¬ 999 * m ≤ 1000 * dg S).card := by
      rw [hX1, ← card_union_of_disjoint (disjoint_filter_filter_not _ _ _),
        filter_union_filter_not_eq]
    have h2 : (A.filter fun S => m ≤ 1000 * (m - dg S)).card * m ≤ 16000000 * (n * m) := by
      refine few_large _ _ ?_
      rw [← mul_sum]
      linarith
    have h3 : (X0.filter fun S => ¬ 999 * m ≤ 1000 * dg S).card ≤
        (A.filter fun S => m ≤ 1000 * (m - dg S)).card := by
      refine card_le_card fun S hS => ?_
      obtain ⟨h3, h4⟩ := mem_filter.1 hS
      exact mem_filter.2 ⟨(mem_inter.1 (mem_inter.1 h3).1).1, by have := dgm S; omega⟩
    have h4 := Nat.mul_le_mul_right m h3
    rw [h1]; linarith
  -- the lines at the points of `X1` with a point in `F0`
  let W : P → Finset T := fun S => M.filter fun t => S ∈ tr t ∧ ∃ R ∈ F0, R ≠ S ∧ R ≠ z t ∧ R ∈ tr t
  have hS1 : ∀ S ∈ X1, dg S ≤ (W S).card + 4 * L ∧ (W S).card ≤ 2 * (F0 ∩ nbr tr S).card := by
    intro S hS
    obtain ⟨h1, -⟩ := mem_filter.1 hS
    obtain ⟨h1, h2⟩ := mem_inter.1 h1
    obtain ⟨aS, pS⟩ := mem_inter.1 h1
    constructor
    · have h3 : (M.filter fun t => S ∈ tr t) ⊆ W S ∪
          ((univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Np, R ≠ S ∧ R ∈ tr t) ∪
            univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ nbr tr z₀, R ≠ S ∧ R ∈ tr t) := by
        intro t ht
        obtain ⟨tM, hSt⟩ := mem_filter.1 ht
        obtain ⟨S', hS', R, hR, aS', aR, pS', pR, hne⟩ := (mem_filter.1 tM).2
        by_cases h : R = S
        · subst h
          exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hSt, S', pS', hne,
            hS'⟩))
        · by_cases h' : R ∈ nbr tr z₀
          · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hSt, R, h', h,
              hR⟩))
          · exact mem_union_left _ (mem_filter.2 ⟨tM, hSt, R, mem_sdiff.2 ⟨pR, h'⟩, h,
              zne t tM R aR, hR⟩)
      have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
      have h5 := (inc_le B.Γ S Np).trans (Nat.mul_le_mul_left 2 (hP S pS))
      have h6 := (inc_le B.Γ S (nbr tr z₀)).trans (Nat.mul_le_mul_left 2 (hL z₀ S h2))
      change (M.filter fun t => S ∈ tr t).card ≤ _
      omega
    · refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ S F0)
      obtain ⟨-, h3, R, h4, h5, -, h6⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, h3, R, h4, h5, h6⟩
  let WW := X1.biUnion W
  have low : X1.card * (998 * m) ≤ 3000 * WW.card := by
    have h1 : ∑ S ∈ X1, (W S).card ≤ 3 * WW.card := by
      have h2 : ∀ S ∈ X1, (W S).card ≤ ∑ t ∈ WW, if S ∈ tr t then 1 else 0 := fun S hS => by
        rw [← card_filter]
        exact card_le_card fun t ht => mem_filter.2 ⟨mem_biUnion.2 ⟨S, hS, ht⟩,
          (mem_filter.1 ht).2.1⟩
      refine (sum_le_sum h2).trans ?_
      rw [sum_comm, mul_comm, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun t _ => ?_
      rw [← card_filter, ← B.Γ.card3 t]
      exact card_le_card fun S hS => (mem_filter.1 hS).2
    have h2 : X1.card * (998 * m) ≤ ∑ S ∈ X1, 1000 * (W S).card := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun S hS => ?_
      have h3 := (hS1 S hS).1
      have h4 := (mem_filter.1 hS).2
      omega
    rw [← mul_sum] at h2
    omega
  have up : ∀ y, y ∉ Z1 → 1000 * (WW.filter fun t => z t = y).card ≤ 4 * m := by
    intro y _
    rcases (WW.filter fun t => z t = y).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
    · rw [h, card_empty]; omega
    obtain ⟨h1, h2⟩ := mem_filter.1 ht₀
    obtain ⟨S, hS, h1⟩ := mem_biUnion.1 h1
    obtain ⟨tM, hSt, -⟩ := mem_filter.1 h1
    have aS : S ∈ A := (mem_inter.1 (mem_inter.1 (mem_filter.1 hS).1).1).1
    have hy : S ∈ nbr tr y := mem_nbr.2 ⟨h2 ▸ zne _ tM S aS, t₀, h2 ▸ (hzt _ tM).1, hSt⟩
    have h3 : (WW.filter fun t => z t = y).card ≤ 2 * (F0 ∩ nbr tr y).card := by
      refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ y F0)
      obtain ⟨k1, k2⟩ := mem_filter.1 ht
      obtain ⟨S', -, k1⟩ := mem_biUnion.1 k1
      obtain ⟨tM', -, R, k3, -, k4, k5⟩ := mem_filter.1 k1
      exact mem_filter.2 ⟨mem_univ _, k2 ▸ (hzt _ tM').1, R, k3, k2 ▸ k4, k5⟩
    have h4 : (F0 ∩ nbr tr y).card ≤ (nbr tr y ∩ nbr tr S).card + (F0 \ nbr tr S).card := by
      refine le_trans (card_le_card fun R hR => ?_) (card_union_le _ _)
      obtain ⟨k1, k2⟩ := mem_inter.1 hR
      by_cases h : R ∈ nbr tr S
      · exact mem_union_left _ (mem_inter.2 ⟨k2, h⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨k1, h⟩)
    have h5 := hL y S hy
    have h6 := card_sdiff_add_card_inter F0 (nbr tr S)
    have h7 := hS1 S hS
    have h8 := (mem_filter.1 hS).2
    omega
  have upW : 1000 * WW.card ≤ Z1.card * (1000 * m) + (zS N X bag \ Z1).card * (4 * m) := by
    have hWM : ∀ t ∈ WW, t ∈ M := fun t ht => by
      obtain ⟨S, -, h⟩ := mem_biUnion.1 ht
      exact (mem_filter.1 h).1
    have h1 : WW.card = ∑ y ∈ zS N X bag, (WW.filter fun t => z t = y).card :=
      card_eq_sum_card_fiberwise fun t ht => hzS t (hWM t ht)
    have hZs : Z1 ⊆ zS N X bag := filter_subset _ _
    rw [h1, mul_sum, ← sum_sdiff hZs, add_comm]
    refine Nat.add_le_add ?_ ?_
    · rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y _ => Nat.mul_le_mul_left _ (le_trans ?_ ((hMz y).trans
        (ggm y)))
      exact card_le_card (filter_subset_filter _ hWM)
    · rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => up y (mem_sdiff.1 hy).2
  have k1 := Nat.mul_le_mul_right m cZ2
  have k2 := Nat.mul_le_mul_right m aA
  have k3 : 999 * m * m ≤ 2000 * X0.card * m := Nat.mul_le_mul_right m (by omega)
  linarith

end

end ReflDense
