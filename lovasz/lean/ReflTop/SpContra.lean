import ReflTop.SpNumbers

/-! No normal partition if the pairs of points in one bag are neighbours of two given points, and
neighbours have few common neighbours. As in `OddSharp`, with smaller constants. -/

namespace ReflTop.Sp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_bp)
open OddSharp (GeoL nbr mem_nbr nbr_symm inc_le few_large)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m n e L : ℕ}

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
lemma A_le : (Ap).card ≤ 2 * m + ((Ap).filter fun p => wt' X bag (bag p) = 1).card := by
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
lemma mx_big : (Gd).card ≤ (mx X bag N m Np Nq).card +
    m * ((Ap).filter fun p => wt' X bag (bag p) = 1).card + 4 * (L * m) := by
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
      fun p => univ.filter fun t => p ∈ tr t).card ≤
      m * ((Ap).filter fun p => wt' X bag (bag p) = 1).card :=
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun p _ => B.Γ.deg p)).trans
      (le_of_eq (by rw [smul_eq_mul, mul_comm]))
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
    (cP : Np.card ≤ m) (cQ : Nq.card ≤ m) (hLn : 3000 * L ≤ m) : False := by
  have aA := A_le B N sup cP cQ
  obtain ⟨n1, n2, n3⟩ := numbers B N aA
  have gM := mx_big B N sup hP hQ cP cQ
  have hGF : (Gd).card ≤ (hF N m).card := card_le_card (filter_subset _ _)
  have hnm := B.hnm
  have hn1 := B.n1
  have m0 : 0 < m := by omega
  have mm0 : 0 < m * m := Nat.mul_pos m0 m0
  have hLm : 3000 * (L * m) ≤ m * m := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hLn
  have hnmm : 800 * (n * m) ≤ m * m := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hnm
  have n1' : m * m ≤ 41 * (m * (hA N X m).card) := by
    have := Nat.mul_le_mul_left m n1; linarith
  have aA' := Nat.mul_le_mul_left m aA
  rw [mul_add, show m * (2 * m) = 2 * (m * m) by ring] at aA'
  obtain ⟨d, -⟩ : ∃ d : P, d ∈ Ap := card_pos.1 (by omega)
  set A := hA N X m with hAdef
  set sA := (A.filter fun p => wt' X bag (bag p) = 1).card with hsA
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
  have loss : ∑ S ∈ A, (m - dg S) ≤ 19 * (n * m) + 8 * (L * m) := by
    have h1 : ∑ S ∈ A, (m - dg S) + ∑ S ∈ A, dg S = m * A.card := by
      rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S _ => Nat.sub_add_cancel (dgm S)
    omega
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
  -- the number of outer points
  have sN := sum_nz' B N
  have cZ : 800 * (m * (zS N X bag).card) ≤ 800 * (Gd).card + 800 * (hN N m).card + m * (zS N X bag).card := by
    have h1 : (zS N X bag).card * m ≤ (Gd).card + (hN N m).card + (zS N X bag).card * n := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ ggb).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sG]
      omega
    have h2 := Nat.mul_le_mul_left (zS N X bag).card hnm
    rw [mul_comm m]
    have h3 : (zS N X bag).card * (800 * n) = 800 * ((zS N X bag).card * n) := by ring
    omega
  have cG : (Gd).card ≤ m * (zS N X bag).card := by
    rw [sG, mul_comm, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun y _ => ggm y
  have pick : ∀ k l : ℕ, l * (hN N m).card < k * (Gd).card → ∃ y ∈ zS N X bag, l * nz' N m y ≤ k * m := by
    intro k l h
    by_contra hcon
    push Not at hcon
    have h1 : (zS N X bag).card * (k * m) ≤ l * (hN N m).card := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun y hy => (hcon y hy).le).trans ?_
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ sN
    have h2 := Nat.mul_le_mul_left k cG
    have h3 : k * (m * (zS N X bag).card) = (zS N X bag).card * (k * m) := by ring
    omega
  have inA : ∀ y, gg y ≤ 2 * A.card := by
    intro y
    have h2 : gg y ≤ 2 * (A ∩ nbr tr y).card := by
      refine le_trans (card_le_card fun t ht => ?_) (inc_le B.Γ y A)
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨S, hS, -, -, aS, -, -⟩ := good_pair B N h1
      exact mem_filter.2 ⟨mem_univ _, h2 ▸ (zz_spec B N d t h1).1, S, aS,
        fun h => (zz_spec B N d t h1).2 (by rw [← hz, h2, ← h]; exact aS), hS⟩
    have h3 : (A ∩ nbr tr y).card ≤ A.card := card_le_card inter_subset_left
    omega
  -- there are many points in huge parts
  have a1 : 27 * m ≤ 100 * A.card := by
    obtain ⟨y, hy, h1⟩ := pick 9 20 (by omega)
    have h2 := ggb y hy
    have h3 := inA y
    omega
  have a2 : 47 * m ≤ 100 * A.card := by
    have h0 : 27 * (m * m) ≤ 100 * (m * A.card) := by
      have := Nat.mul_le_mul_left m a1; linarith
    obtain ⟨y, hy, h1⟩ := pick 1 20 (by omega)
    have h2 := ggb y hy
    have h3 := inA y
    omega
  have a3 : 47 * (m * m) ≤ 100 * (m * A.card) := by
    have := Nat.mul_le_mul_left m a2; linarith
  have cZ' : 100 * (m * (zS N X bag).card) ≤ 102 * (m * m) := by omega
  -- a point with almost all lines mixed
  obtain ⟨z₀, -, hz0⟩ : ∃ y ∈ zS N X bag, 14 * m ≤ 15 * Mz y := by
    by_contra hcon
    push Not at hcon
    have h1 : 15 * M.card ≤ (zS N X bag).card * (14 * m) := by
      rw [sM, mul_sum, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => (hcon y hy).le
    have h2 : (zS N X bag).card * (14 * m) = 14 * (m * (zS N X bag).card) := by ring
    omega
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
  set X1 := X0.filter fun S => 7 * m ≤ 8 * dg S with hX1
  have cX1 : X0.card * m ≤ X1.card * m + 8 * (19 * (n * m) + 8 * (L * m)) := by
    have h1 : X0.card = X1.card + (X0.filter fun S => ¬ 7 * m ≤ 8 * dg S).card := by
      rw [hX1, ← card_union_of_disjoint (disjoint_filter_filter_not _ _ _),
        filter_union_filter_not_eq]
    have h2 : (A.filter fun S => m ≤ 8 * (m - dg S)).card * m ≤ 8 * (19 * (n * m) + 8 * (L * m)) := by
      refine few_large _ _ ?_
      rw [← mul_sum]
      omega
    have h3 : (X0.filter fun S => ¬ 7 * m ≤ 8 * dg S).card ≤
        (A.filter fun S => m ≤ 8 * (m - dg S)).card := by
      refine card_le_card fun S hS => ?_
      obtain ⟨h3, h4⟩ := mem_filter.1 hS
      exact mem_filter.2 ⟨(mem_inter.1 (mem_inter.1 h3).1).1, by have := dgm S; omega⟩
    have h4 := Nat.mul_le_mul_right m h3
    rw [h1, add_mul]; omega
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
  have low : X1.card * (873 * m) ≤ 1000 * WW.card := by
    have h1 : WW.card = ∑ S ∈ X1, (W S).card := by
      refine card_biUnion fun S hS S' hS' hne => disjoint_left.2 fun t h1 h2 => ?_
      have mm : ∀ S ∈ X1, S ∈ A ∧ S ∈ nbr tr z₀ := fun S hS => by
        have h := mem_inter.1 (mem_filter.1 hS).1
        exact ⟨(mem_inter.1 h.1).1, h.2⟩
      obtain ⟨tM, k1, R, k2, k3, k4, k5⟩ := mem_filter.1 h1
      obtain ⟨-, l1, -⟩ := mem_filter.1 h2
      have hR : R ≠ S' := fun h => (mem_sdiff.1 k2).2 (h ▸ (mm S' hS').2)
      have h6 : ({z t, R, S, S'} : Finset P) ⊆ tr t := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [(hzt t tM).1, k5, k1, l1]
      have h7 := card_le_card h6
      rw [B.Γ.card3, card_insert_of_notMem, card_insert_of_notMem, card_pair hne] at h7
      · omega
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨k3, hR⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨k4.symm, (zne t tM S (mm S hS).1).symm, (zne t tM S' (mm S' hS').1).symm⟩
    rw [h1, mul_sum, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun S hS => ?_
    have h3 := (hS1 S hS).1
    have h4 := (mem_filter.1 hS).2
    omega
  have up : ∀ y, 1000 * (WW.filter fun t => z t = y).card ≤ 195 * m := by
    intro y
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
  have upW : 1000 * WW.card ≤ (zS N X bag).card * (195 * m) := by
    have hWM : ∀ t ∈ WW, t ∈ M := fun t ht => by
      obtain ⟨S, -, h⟩ := mem_biUnion.1 ht
      exact (mem_filter.1 h).1
    have h1 : WW.card = ∑ y ∈ zS N X bag, (WW.filter fun t => z t = y).card :=
      card_eq_sum_card_fiberwise fun t ht => hzS t (hWM t ht)
    rw [h1, mul_sum, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y _ => up y
  have k3 : 14 * (m * m) ≤ 30 * (X0.card * m) := by
    have : 14 * m * m ≤ 30 * X0.card * m := Nat.mul_le_mul_right m (by omega)
    linarith
  have k4 : (zS N X bag).card * (195 * m) = 195 * (m * (zS N X bag).card) := by ring
  have k5 : X1.card * (873 * m) = 873 * (X1.card * m) := by ring
  omega

end

end ReflTop.Sp
