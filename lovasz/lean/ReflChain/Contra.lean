import ReflChain.Numbers

/-! No normal partition if the pairs of points in one bag are neighbours of two given points, and
neighbours have few common neighbours. As in `OddSharp`, with the lines lost by all points together. -/

namespace ReflChain

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_bp)
open ReflBlow.Odd (Hg Z0)
open OddSharp (GeoL nbr mem_nbr nbr_symm inc_le few_large)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X J : Finset P} {bag : P → V} {m n d L : ℕ}

section
variable (B : BagJ tr X J bag m n d) (N : Normal fun t => (tr t).image bag) {Np Nq : Finset P}
include B N

/-- the good lines -/
local notation "Gd" => hG N J (wt' (X ∪ J) bag) m
/-- the points in huge parts -/
local notation "Ap" => hA N (X ∪ J) m

/-- the good lines with a point in `Np` and another one in `Nq`, both in huge parts -/
noncomputable def mx (X J : Finset P) (bag : P → V) (N : Normal fun t => (tr t).image bag) (m : ℕ)
    (Np Nq : Finset P) : Finset T :=
  (hG N J (wt' (X ∪ J) bag) m).filter fun t => ∃ S ∈ tr t, ∃ R ∈ tr t, S ∈ hA N (X ∪ J) m ∧ R ∈ hA N (X ∪ J) m ∧
    S ∈ Np ∧ R ∈ Nq ∧ S ≠ R

/-- The two points of a good line in huge parts. -/
lemma good_pair {t : T} (ht : t ∈ Gd) : ∃ S ∈ tr t, ∃ R ∈ tr t, S ∈ Ap ∧ R ∈ Ap ∧ S ≠ R := by
  have K := host_hF B N
  have h1 := (mem_filter.1 ht).1
  obtain ⟨S, R, hne, h⟩ := card_eq_two.1 (K.two t h1)
  have hS : S ∈ hp N t := by rw [h]; simp
  have hR : R ∈ hp N t := by rw [h]; simp
  exact ⟨S, K.sub t h1 hS, R, K.sub t h1 hR, K.subA t h1 hS, K.subA t h1 hR, hne⟩

variable (sup : ∀ p, p ∉ X ∪ J → p ∉ Np → p ∉ Nq → wt' (X ∪ J) bag (bag p) = 1)
  (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
  (cP : Np.card ≤ m) (cQ : Nq.card ≤ m)

include sup cP cQ in
/-- The number of points in huge parts. -/
lemma A_le : (Ap).card ≤ 2 * m + ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card := by
  have h : Ap ⊆ (Np ∪ Nq) ∪ (Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1 := by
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
lemma mx_big : (Gd).card ≤ (mx X J bag N m Np Nq).card +
    m * ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card + 2 * (L * m) := by
  have h : Gd ⊆ ((mx X J bag N m Np Nq) ∪ ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).biUnion
      fun p => univ.filter fun t => p ∈ tr t) ∪
      ((Np.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Np, R ≠ S ∧ R ∈ tr t) ∪
        Nq.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Nq, R ≠ S ∧ R ∈ tr t) := by
    intro t ht
    obtain ⟨S, hS, R, hR, aS, aR, hne⟩ := good_pair B N ht
    have key : ∀ S ∈ tr t, S ∈ Ap → S ∉ Np → S ∉ Nq → t ∈ ((mx X J bag N m Np Nq) ∪
        ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).biUnion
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
  have h2 : (((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).biUnion
      fun p => univ.filter fun t => p ∈ tr t).card ≤
      m * ((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card :=
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ m fun p _ => B.Γ.deg p)).trans
      (le_of_eq (by rw [smul_eq_mul, mul_comm]))
  have h3 : ∀ Y : Finset P, Y.card ≤ m → (∀ S ∈ Y, (Y ∩ nbr tr S).card ≤ L) →
      (Y.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card ≤
        L * m := fun Y hY hL => by
    set F := Y.biUnion fun S => univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t with hF
    have k1 : F.card * 2 ≤ ∑ S ∈ Y, (univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card := by
      have k2 : ∀ S ∈ Y, (F.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card ≤
          (univ.filter fun t => S ∈ tr t ∧ ∃ R ∈ Y, R ≠ S ∧ R ∈ tr t).card := fun S _ =>
        card_le_card (filter_subset_filter _ (subset_univ _))
      refine le_trans ?_ (sum_le_sum k2)
      simp only [card_filter _ F]
      rw [sum_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t ht => ?_
      obtain ⟨S, hS, ht⟩ := mem_biUnion.1 ht
      obtain ⟨-, hSt, R, hR, hne, hRt⟩ := mem_filter.1 ht
      rw [← card_filter, ← card_pair hne]
      refine card_le_card fun x hx => ?_
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_filter.2 ⟨hR, hRt, S, hS, hne.symm, hSt⟩, mem_filter.2 ⟨hS, hSt, R, hR, hne, hRt⟩]
    have k3 := sum_le_card_nsmul Y _ (2 * L) fun S hS => (inc_le B.Γ S Y).trans (Nat.mul_le_mul_left _ (hL S hS))
    rw [smul_eq_mul] at k3
    have k4 : Y.card * (2 * L) ≤ 2 * (L * m) := by
      have := Nat.mul_le_mul_right (2 * L) hY; linarith
    omega
  have h4 := h3 Np cP hP
  have h5 := h3 Nq cQ hQ
  linarith

include sup hP hQ in
/-- The hosted lines through the additional points. -/
lemma hJ_le (hJp : J ⊆ Np) (hJq : J ⊆ Nq) : (hJ N J m).card ≤ 4 * (L * J.card) +
    2 * (((Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card * J.card) := by
  set S₁ := (Ap).filter fun p => wt' (X ∪ J) bag (bag p) = 1 with hS₁
  have h : hJ N J m ⊆ J.biUnion fun y => ((univ.filter fun t => y ∈ tr t ∧ ∃ R ∈ Np, R ≠ y ∧ R ∈ tr t) ∪
      univ.filter fun t => y ∈ tr t ∧ ∃ R ∈ Nq, R ≠ y ∧ R ∈ tr t) ∪
      univ.filter fun t => y ∈ tr t ∧ ∃ R ∈ S₁, R ≠ y ∧ R ∈ tr t := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    push Not at h2
    obtain ⟨y, hyt, hyJ⟩ := h2
    obtain ⟨-, Y, hY, hY2⟩ := mem_filter.1 h1
    rw [ct_eq B N] at hY2
    obtain ⟨R, hR, hne⟩ := exists_mem_ne (by omega : 1 < ((tr t).filter fun p => pa N p = Y).card) y
    obtain ⟨hRt, hRY⟩ := mem_filter.1 hR
    refine mem_biUnion.2 ⟨y, hyJ, ?_⟩
    by_cases k1 : R ∈ Np
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hyt, R, k1, hne, hRt⟩))
    by_cases k2 : R ∈ Nq
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hyt, R, k2, hne, hRt⟩))
    have k3 : R ∉ X ∪ J := fun h => (mem_union.1 h).elim (B.avoid t R hRt) fun h => k1 (hJp h)
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hyt, R, mem_filter.2 ⟨mem_filter.2
      ⟨mem_univ _, k3, hRY ▸ hY⟩, sup R k3 k1 k2⟩, hne, hRt⟩)
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (4 * L + 2 * S₁.card) fun y hy => ?_).trans
    (le_of_eq (by rw [smul_eq_mul]; ring))))
  refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
  have h1 := (inc_le B.Γ y Np).trans (Nat.mul_le_mul_left 2 (hP y (hJp hy)))
  have h2 := (inc_le B.Γ y Nq).trans (Nat.mul_le_mul_left 2 (hQ y (hJq hy)))
  have h3 := (inc_le B.Γ y S₁).trans (Nat.mul_le_mul_left 2 (card_le_card inter_subset_left))
  omega

omit B in
/-- The mixed lines for `Nq`, `Np`. -/
lemma mx_comm : mx X J bag N m Nq Np = mx X J bag N m Np Nq := by
  ext t
  simp only [mx, mem_filter]
  refine and_congr_right fun _ => ⟨?_, ?_⟩ <;>
  · rintro ⟨S, hS, R, hR, aS, aR, h1, h2, hne⟩
    exact ⟨R, hR, S, hS, aR, aS, h2, h1, hne.symm⟩

/-- **There is no normal partition**, if the points in `Np` are on many mixed lines. -/
theorem contra_side (hL : ∀ p q, q ∈ nbr tr p → (nbr tr p ∩ nbr tr q).card ≤ L)
    (sup : ∀ p, p ∉ X ∪ J → p ∉ Np → p ∉ Nq → wt' (X ∪ J) bag (bag p) = 1)
    (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
    (cP : Np.card ≤ m) (cQ : Nq.card ≤ m) (hJp : J ⊆ Np) (hJq : J ⊆ Nq) (hjL : J.card ≤ L)
    (hLn : 150 * (d + 70) ≤ m) (hLn2 : 70 * (d + 70) + 88 * L ≤ m)
    (hls : 2 * ∑ S ∈ hA N (X ∪ J) m ∩ Np, (m - ((mx X J bag N m Np Nq).filter fun t => S ∈ tr t).card) ≤
      m * (hA N (X ∪ J) m).card - 2 * (mx X J bag N m Np Nq).card) : False := by
  have aA := A_le B N sup cP cQ
  have hFJ := hJ_le B N sup hP hQ hJp hJq
  obtain ⟨n1, n2, n3⟩ := numbers B N hLn hjL (by omega) aA hFJ
  have gM := mx_big B N sup hP hQ cP cQ
  have hGF : (Gd).card ≤ (hO N J m).card := card_le_card (filter_subset _ _)
  have hm6 := B.H.hm
  have m0 : 0 < m := by omega
  have mm0 : 0 < m * m := Nat.mul_pos m0 m0
  have hLm : 70 * ((d + 70) * m) + 88 * (L * m) ≤ m * m := by
    have := Nat.mul_le_mul_right m hLn2
    linarith
  have hDm : 150 * ((d + 70) * m) ≤ m * m := by
    have := Nat.mul_le_mul_right m hLn
    linarith
  have n1' : 45 * (m * m) ≤ 100 * (m * (hA N (X ∪ J) m).card) := by
    have := Nat.mul_le_mul_left m n1; linarith
  have aA' := Nat.mul_le_mul_left m aA
  rw [mul_add, show m * (2 * m) = 2 * (m * m) by ring] at aA'
  obtain ⟨d', -⟩ : ∃ d' : P, d' ∈ Ap := card_pos.1 (by omega)
  have hFJ' : 80 * (hJ N J m).card ≤ 4 * (L * m) +
      2 * (m * ((hA N (X ∪ J) m).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card) := by
    have j1 := Nat.mul_le_mul_left L (show 80 * J.card ≤ m by omega)
    have j2 := Nat.mul_le_mul_left ((hA N (X ∪ J) m).filter fun p => wt' (X ∪ J) bag (bag p) = 1).card
      (show 80 * J.card ≤ m by omega)
    rw [mul_left_comm] at j1 j2
    rw [mul_comm _ m] at j2
    omega
  set A := hA N (X ∪ J) m with hAdef
  set sA := (A.filter fun p => wt' (X ∪ J) bag (bag p) = 1).card with hsA
  set M := mx X J bag N m Np Nq with hM
  set z := zz (X ∪ J) bag N d' with hz
  have hMG : M ⊆ Gd := filter_subset _ _
  have hzt : ∀ t ∈ M, z t ∈ tr t ∧ z t ∉ A := fun t ht => zz_spec B N d' t (hMG ht)
  have hzS : ∀ t ∈ M, z t ∈ zS N (X ∪ J) bag := fun t ht => zz_mem B N d' t (hMG ht)
  -- the mixed lines at a point
  let dg : P → ℕ := fun S => (M.filter fun t => S ∈ tr t).card
  have dgm : ∀ S, dg S ≤ m := fun S => (card_le_card fun t ht =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩).trans (B.Γ.deg S)
  -- the outer points
  let Mz : P → ℕ := fun y => (M.filter fun t => z t = y).card
  let gg : P → ℕ := fun y => gz Gd z y
  have hMz : ∀ y, Mz y ≤ gg y := fun y => card_le_card (filter_subset_filter _ hMG)
  have ggm : ∀ y, gg y ≤ m := fun y => (card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h2 ▸ (zz_spec B N d' t h1).1⟩).trans (B.Γ.deg y)
  have sM : M.card = ∑ y ∈ zS N (X ∪ J) bag, Mz y := card_eq_sum_card_fiberwise hzS
  have sG : (Gd).card = ∑ y ∈ zS N (X ∪ J) bag, gg y :=
    card_eq_sum_card_fiberwise fun t ht => zz_mem B N d' t ht
  have ggb : ∀ y ∈ zS N (X ∪ J) bag, m ≤ gg y + nz' N m y + nj N J m y + (m - (univ.filter fun t => y ∈ tr t).card) :=
    fun y hy => gz_big B N d' hy
  -- the number of outer points
  have sN := sum_nz' B N
  have sJ := sum_nj B N
  have cZ : m * (zS N (X ∪ J) bag).card ≤ (Gd).card + (hN N m).card + (hJ N J m).card + (d + 70) * m := by
    have h1 : (zS N (X ∪ J) bag).card * m ≤ (Gd).card + (hN N m).card + (hJ N J m).card +
        ∑ y ∈ zS N (X ∪ J) bag, (m - (univ.filter fun t => y ∈ tr t).card) := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ ggb).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sG]
      omega
    have h2 : ∑ y ∈ zS N (X ∪ J) bag, (m - (univ.filter fun t => y ∈ tr t).card) ≤ d * m :=
      (sum_le_sum_of_subset fun y hy => mem_compl.2 (mem_filter.1 hy).2.1).trans B.los
    have h3 : d * m ≤ (d + 70) * m := Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm m]
    omega
  have pick : ∀ k l : ℕ, k * (m * (zS N (X ∪ J) bag).card) < l * M.card → ∃ y ∈ zS N (X ∪ J) bag, k * m ≤ l * Mz y := by
    intro k l h
    by_contra hcon
    push Not at hcon
    have h1 : l * M.card ≤ (zS N (X ∪ J) bag).card * (k * m) := by
      rw [sM, mul_sum, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => (hcon y hy).le
    have h3 : k * (m * (zS N (X ∪ J) bag).card) = (zS N (X ∪ J) bag).card * (k * m) := by ring
    omega
  -- each mixed line at `y` has two points in huge parts
  have inA : ∀ y, Mz y ≤ A.card := by
    intro y
    have h1 : (M.filter fun t => z t = y).card * 2 ≤
        ∑ S ∈ A ∩ nbr tr y, ((M.filter fun t => z t = y).filter fun t => S ∈ tr t).card := by
      simp only [card_filter _ (M.filter fun t => z t = y)]
      rw [sum_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun t ht => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨S, hS, R, hR, aS, aR, -, -, hne⟩ := (mem_filter.1 h1).2
      rw [← card_filter, ← card_pair hne]
      have key : ∀ x ∈ tr t, x ∈ A → x ∈ A ∩ nbr tr y := fun x hx aX =>
        mem_inter.2 ⟨aX, mem_nbr.2 ⟨fun h => (hzt t h1).2 (by rw [h2, ← h]; exact aX), t,
          h2 ▸ (hzt t h1).1, hx⟩⟩
      refine card_le_card fun x hx => ?_
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_filter.2 ⟨key _ hS aS, hS⟩, mem_filter.2 ⟨key _ hR aR, hR⟩]
    have h2 : ∀ S ∈ A ∩ nbr tr y, ((M.filter fun t => z t = y).filter fun t => S ∈ tr t).card ≤ 2 := by
      intro S hS
      have h3 := (mem_nbr.1 (mem_inter.1 hS).2).1
      refine (card_le_card fun t ht => ?_).trans (B.Γ.two h3)
      obtain ⟨h4, h5⟩ := mem_filter.1 ht
      obtain ⟨h6, h7⟩ := mem_filter.1 h4
      exact mem_filter.2 ⟨mem_univ _, h5, h7 ▸ (hzt t h6).1⟩
    have h3 := h1.trans (sum_le_card_nsmul _ _ 2 h2)
    have h4 : (A ∩ nbr tr y).card ≤ A.card := card_le_card inter_subset_left
    rw [smul_eq_mul] at h3
    change (M.filter fun t => z t = y).card ≤ _
    omega
  -- there are many points in huge parts
  have a1 : ∀ k : ℕ, k * (m * (zS N (X ∪ J) bag).card) < 1000 * M.card → k * (m * m) ≤ 1000 * (m * A.card) := by
    intro k h
    obtain ⟨y, hy, h1⟩ := pick k 1000 h
    have h3 := Nat.mul_le_mul_left m (h1.trans (Nat.mul_le_mul_left 1000 (inA y)))
    linarith
  have a2 := a1 640 (by omega)
  have a3 := a1 760 (by omega)
  have a4 := a1 800 (by omega)
  have a5 := a1 830 (by omega)
  -- a point with the most mixed lines
  have hne : (zS N (X ∪ J) bag).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, card_empty] at cZ
    rw [h, sum_empty] at sM
    omega
  obtain ⟨z₀, hz₀, hmax⟩ := exists_max_image _ Mz hne
  have hMzm : Mz z₀ ≤ m := (hMz z₀).trans (ggm z₀)
  have hzz : M.card ≤ (zS N (X ∪ J) bag).card * Mz z₀ := by
    rw [sM, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmax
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
  set X1 := X0.filter fun S => 8 * m ≤ 10 * dg S with hX1
  have cX1 : X0.card * m ≤ ∑ S ∈ X1, dg S + 5 * ∑ S ∈ A ∩ Np, (m - dg S) := by
    have h1 : ∀ S ∈ X0, m ≤ (if 8 * m ≤ 10 * dg S then dg S else 0) + 5 * (m - dg S) := fun S _ => by
      have := dgm S
      split_ifs <;> omega
    have h2 := card_nsmul_le_sum _ _ _ h1
    rw [sum_add_distrib, ← sum_filter, ← mul_sum, smul_eq_mul] at h2
    have h3 : ∑ S ∈ X0, (m - dg S) ≤ ∑ S ∈ A ∩ Np, (m - dg S) := sum_le_sum_of_subset inter_subset_left
    rw [← hX1] at h2
    omega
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
  have low : ∑ S ∈ X1, dg S ≤ WW.card + X1.card * (4 * L) := by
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
    rw [h1, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun S hS => (hS1 S hS).1
  have up : ∀ y, 10 * (WW.filter fun t => z t = y).card + 10 * Mz z₀ ≤ 12 * m + 60 * L := by
    intro y
    rcases (WW.filter fun t => z t = y).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
    · rw [h, card_empty]; have := hMz z₀; have := ggm z₀; omega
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
  have upW : 10 * WW.card + 10 * ((zS N (X ∪ J) bag).card * Mz z₀) ≤ (zS N (X ∪ J) bag).card * (12 * m + 60 * L) := by
    have hWM : ∀ t ∈ WW, t ∈ M := fun t ht => by
      obtain ⟨S, -, h⟩ := mem_biUnion.1 ht
      exact (mem_filter.1 h).1
    have h1 : WW.card = ∑ y ∈ zS N (X ∪ J) bag, (WW.filter fun t => z t = y).card :=
      card_eq_sum_card_fiberwise fun t ht => hzS t (hWM t ht)
    have h2 := sum_le_card_nsmul (zS N (X ∪ J) bag) _ _ fun y _ => up y
    rw [sum_add_distrib, ← mul_sum, ← h1, sum_const, smul_eq_mul, smul_eq_mul] at h2
    rw [mul_left_comm 10]; exact h2
  have cG : (Gd).card ≤ m * (zS N (X ∪ J) bag).card := by
    rw [sG, mul_comm, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun y _ => ggm y
  have zlow : 39 * (m * m) ≤ 100 * (m * (zS N (X ∪ J) bag).card) := by omega
  have k3 : m * Mz z₀ ≤ 2 * (X0.card * m) := by
    have := Nat.mul_le_mul_left m cX0; linarith
  have k3' : 39 * (m * m) + 100 * M.card ≤ 100 * (m * (zS N (X ∪ J) bag).card) + 39 * (m * Mz z₀) := by
    have z1 : 39 * m ≤ 100 * (zS N (X ∪ J) bag).card :=
      Nat.le_of_mul_le_mul_left (by linarith : m * (39 * m) ≤ m * (100 * (zS N (X ∪ J) bag).card)) m0
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hMzm
    have z2 := Nat.mul_le_mul_right e z1
    have e1 : m * (zS N (X ∪ J) bag).card = (zS N (X ∪ J) bag).card * Mz z₀ + (zS N (X ∪ J) bag).card * e := by
      conv_lhs => rw [he]
      ring
    have e2 : m * m = m * Mz z₀ + m * e := by
      conv_lhs => rw [show m * m = m * (Mz z₀ + e) by rw [← he]]
      ring
    have e3 : 39 * m * e = 39 * (m * e) := by ring
    have e4 : 100 * (zS N (X ∪ J) bag).card * e = 100 * ((zS N (X ∪ J) bag).card * e) := by ring
    omega
  have k4 : (zS N (X ∪ J) bag).card * (12 * m + 60 * L) = 12 * (m * (zS N (X ∪ J) bag).card) +
      60 * ((zS N (X ∪ J) bag).card * L) := by ring
  have k5 : 100 * (zS N (X ∪ J) bag).card ≤ 110 * m := by
    have : m * (100 * (zS N (X ∪ J) bag).card) ≤ m * (110 * m) := by
      have e1 : m * (100 * (zS N (X ∪ J) bag).card) = 100 * (m * (zS N (X ∪ J) bag).card) := by ring
      have e2 : m * (110 * m) = 110 * (m * m) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left this m0
  have k6 : 100 * ((zS N (X ∪ J) bag).card * L) ≤ 110 * (L * m) := by
    have := Nat.mul_le_mul_right L k5
    linarith
  have k7 : X1.card * (4 * L) ≤ 4 * (L * m) := by
    have h1 : X1.card ≤ m := (card_le_card ((filter_subset _ _).trans
      (inter_subset_left.trans inter_subset_right))).trans cP
    have := Nat.mul_le_mul_right (4 * L) h1
    linarith
  change 2 * ∑ S ∈ A ∩ Np, (m - dg S) ≤ _ at hls
  generalize ∑ S ∈ A ∩ Np, (m - dg S) = y₁ at *
  generalize ∑ S ∈ X1, dg S = y₂ at *
  omega

/-- **There is no normal partition.** -/
theorem contra (hL : ∀ p q, q ∈ nbr tr p → (nbr tr p ∩ nbr tr q).card ≤ L)
    (sup : ∀ p, p ∉ X ∪ J → p ∉ Np → p ∉ Nq → wt' (X ∪ J) bag (bag p) = 1)
    (hP : ∀ S ∈ Np, (Np ∩ nbr tr S).card ≤ L) (hQ : ∀ S ∈ Nq, (Nq ∩ nbr tr S).card ≤ L)
    (cP : Np.card ≤ m) (cQ : Nq.card ≤ m) (hPQ : Np ∩ Nq ⊆ X ∪ J)
    (hJp : J ⊆ Np) (hJq : J ⊆ Nq) (hjL : J.card ≤ L)
    (hLn : 150 * (d + 70) ≤ m) (hLn2 : 70 * (d + 70) + 88 * L ≤ m) : False := by
  have aA := A_le B N sup cP cQ
  have hFJ := hJ_le B N sup hP hQ hJp hJq
  obtain ⟨n1, n2, n3⟩ := numbers B N hLn hjL (by omega) aA hFJ
  have gM := mx_big B N sup hP hQ cP cQ
  have hGF : (Gd).card ≤ (hO N J m).card := card_le_card (filter_subset _ _)
  set A := hA N (X ∪ J) m with hAdef
  set M := mx X J bag N m Np Nq with hM
  have hMG : M ⊆ Gd := filter_subset _ _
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
  have loss : ∑ S ∈ A, (m - dg S) + 2 * M.card ≤ m * A.card := by
    have h1 : ∑ S ∈ A, (m - dg S) + ∑ S ∈ A, dg S = m * A.card := by
      rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun S _ => Nat.sub_add_cancel (dgm S)
    omega
  have h1 : ∑ S ∈ A ∩ Np, (m - dg S) + ∑ S ∈ A ∩ Nq, (m - dg S) ≤ ∑ S ∈ A, (m - dg S) := by
    rw [← sum_union (disjoint_left.2 fun x hx hx' => (mem_filter.1 (mem_inter.1 hx).1).2.1
      (hPQ (mem_inter.2 ⟨(mem_inter.1 hx).2, (mem_inter.1 hx').2⟩)))]
    exact sum_le_sum_of_subset (union_subset inter_subset_left inter_subset_left)
  rcases le_total (∑ S ∈ A ∩ Np, (m - dg S)) (∑ S ∈ A ∩ Nq, (m - dg S)) with h | h
  · refine contra_side B N hL sup hP hQ cP cQ hJp hJq hjL hLn hLn2 ?_
    change 2 * ∑ S ∈ A ∩ Np, (m - dg S) ≤ m * A.card - 2 * M.card
    omega
  · refine contra_side (Np := Nq) (Nq := Np) B N hL (fun p h1 h2 h3 => sup p h1 h3 h2) hQ hP cQ cP hJq hJp hjL hLn hLn2 ?_
    rw [mx_comm]
    change 2 * ∑ S ∈ A ∩ Nq, (m - dg S) ≤ m * A.card - 2 * M.card
    omega

end

end ReflChain
