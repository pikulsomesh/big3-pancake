import OverlapOrder3.Points
import OverlapOrder3.Cost

/-! The hexagon graph has no cycles of length 2 and 4, and cuts with a cycle on both sides have at
least six edges. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable {T : Trio G}

/-- The step to a neighbour, leaving it by one of the two other edges. -/
noncomputable def st (T : Trio G) (i : Bool) (g : G) : G :=
  if i then T.zig.τ (T.zig.α g) else T.zig.τ (T.zig.τ (T.zig.α g))

/-- The right multiplier of a step from an even dart. -/
def sc (T : Trio G) (i : Bool) : G := if i then T.c else T.b * T.c * T.b
/-- The right multiplier of a step from an odd dart. -/
def sa (T : Trio G) (i : Bool) : G := if i then T.a else T.b * T.a * T.b

lemma st_e {g : G} (h : T.χ g = 1) (i : Bool) : T.st i g = g * T.sc i := by
  have h1 : T.χ (g * T.b) = -1 := by rw [T.x_b, h]
  cases i
  · change T.tau (T.tau (g * T.b)) = g * (T.b * T.c * T.b)
    rw [T.tau_o (g := T.tau (g * T.b)) (by rw [T.x_tau, h1]), T.tau_o h1]; word T
  · exact T.tau_b_e h

lemma st_o {g : G} (h : T.χ g = -1) (i : Bool) : T.st i g = g * T.sa i := by
  have h1 : T.χ (g * T.b) = 1 := by rw [T.x_b, h, neg_neg]
  cases i
  · change T.tau (T.tau (g * T.b)) = g * (T.b * T.a * T.b)
    rw [T.tau_e (g := T.tau (g * T.b)) (by rw [T.x_tau, h1]), T.tau_e h1]; word T
  · exact T.tau_b_o h

lemma x_st (i : Bool) (g : G) : T.χ (T.st i g) = - T.χ g := by
  cases i
  · change T.χ (T.tau (T.tau (g * T.b))) = _
    rw [T.x_tau, T.x_tau, T.x_b]
  · change T.χ (T.tau (g * T.b)) = _
    rw [T.x_tau, T.x_b]

section
variable {m : ℕ} (B : Big T m) (hm : 3 ≤ m) (ht : 2 < orderOf T.t)
include B hm

lemma nba : T.b * T.a * T.b ∉ T.Dp := fun h => by
  have := B.refl _ T.a_mem h
  rw [T.xa] at this; exact absurd this (by decide)

lemma nbc' : T.b * T.c * T.b ∉ T.Dp := fun h => by
  have := B.refl _ T.c_mem h
  rw [T.xc] at this; exact absurd this (by decide)

lemma nbac : T.b * (T.a * T.c) * T.b ∉ T.Dp := fun h => by
  have := B.far 1 (by rwa [zpow_one])
  have := Int.le_of_dvd one_pos this
  omega

lemma nbca : T.b * (T.c * T.a) * T.b ∉ T.Dp := fun h => by
  apply nbac B hm
  have := Subgroup.inv_mem _ h
  rwa [show (T.b * (T.c * T.a) * T.b)⁻¹ = T.b * (T.a * T.c) * T.b by
    simp only [mul_inv_rev, T.ai, T.bi, T.ci, mul_assoc]] at this

lemma nac2 : T.a * T.c * (T.a * T.c) ≠ 1 := fun h => by
  have := B.far 2 (by
    rw [zpow_two, h, mul_one, T.b2]; exact Subgroup.one_mem _)
  have := Int.le_of_dvd two_pos this
  omega

lemma no2w (i j : Bool) : T.sc i * T.sa j ≠ 1 := by
  intro h
  have ca : T.c * T.a ∈ T.Dp := Subgroup.mul_mem _ T.c_mem T.a_mem
  cases i <;> cases j <;> simp only [sc, sa, ite_true, Bool.false_eq_true, ite_false] at h
  · refine nbca B hm ?_
    rw [show T.b * (T.c * T.a) * T.b = T.b * T.c * T.b * (T.b * T.a * T.b) by word T, h]
    exact Subgroup.one_mem _
  · refine nbc' B hm ?_
    rw [eq_inv_of_mul_eq_one_left h]; exact Subgroup.inv_mem _ T.a_mem
  · refine nba B hm ?_
    rw [eq_inv_of_mul_eq_one_right h]; exact Subgroup.inv_mem _ T.c_mem
  · exact T.nac (by rw [eq_inv_of_mul_eq_one_right h, T.ci])

include ht

lemma t2 : T.c * (T.b * T.a * T.b) * (T.c * (T.b * T.a * T.b)) ≠ 1 := by
  intro h
  have h1 : T.t ^ 2 = 1 := by
    have : (T.t ^ 2)⁻¹ = T.c * (T.b * T.a * T.b) * (T.c * (T.b * T.a * T.b)) := by
      rw [pow_two, t]; simp only [mul_inv_rev, T.ai, T.bi, T.ci, mul_assoc]
    rw [h] at this; exact inv_eq_one.1 this
  have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h1)
  omega

omit ht in
lemma naca : T.b * (T.a * T.c * T.a) * T.b ∉ T.Dp := fun h => by
  have := B.refl _ (mul_mem (mul_mem T.a_mem T.c_mem) T.a_mem) h
  simp only [map_mul, T.xa, T.xc] at this; exact absurd this (by decide)

omit ht in
lemma ncac : T.b * (T.c * T.a * T.c) * T.b ∉ T.Dp := fun h => by
  have := B.refl _ (mul_mem (mul_mem T.c_mem T.a_mem) T.c_mem) h
  simp only [map_mul, T.xa, T.xc] at this; exact absurd this (by decide)

omit [Fintype G] [DecidableEq G] B hm ht in
lemma mem_of_word {w d e u : G} (h : w = 1) (he : e ∈ T.Dp) (h1 : T.b * d * T.b = u * w * u⁻¹ * e) :
    T.b * d * T.b ∈ T.Dp := by
  rw [h1, h, mul_one, mul_inv_cancel, one_mul]; exact he

/-- No word of length four in the steps is trivial: there is no cycle of length 4. -/
lemma no4w (i j k l : Bool) : T.sc i * T.sa j * T.sc k * T.sa l ≠ 1 := by
  intro h
  have A := T.a_mem
  have C := T.c_mem
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp only [sc, sa, ite_true, Bool.false_eq_true, ite_false] at h
  · refine nac2 B hm ?_
    have h1 : T.a * T.c * (T.a * T.c) = T.a*T.b * ((T.b*T.c*T.b)*(T.b*T.a*T.b)*(T.b*T.c*T.b)*(T.b*T.a*T.b)) * (T.b*T.a) := by
      simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
    rw [h1, h]
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine ncac B hm (mem_of_word (u := 1) (e := T.a) h A ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nbc' B hm (mem_of_word (u := T.a*T.c*T.b) (e := T.a*T.c*T.a) h (mul_mem (mul_mem A C) A) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nbca B hm (mem_of_word (u := 1) (e := T.a*T.c) h (mul_mem A C) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nba B hm (mem_of_word (u := T.c*T.b) (e := T.c*T.a*T.c) h (mul_mem (mul_mem C A) C) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine t2 B hm ht ?_
    have h1 : T.c * (T.b * T.a * T.b) * (T.c * (T.b * T.a * T.b)) = T.b * ((T.b*T.c*T.b)*T.a*(T.b*T.c*T.b)*T.a) * T.b := by
      simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
    rw [h1, h, mul_one, T.b2]
  · refine nbac B hm (mem_of_word (u := T.c*T.b) (e := T.c*T.a) h (mul_mem C A) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nbc' B hm (mem_of_word (u := 1) (e := T.a*T.c*T.a) h (mul_mem (mul_mem A C) A) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine naca B hm (mem_of_word (u := T.c) (e := T.c) h C ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nbac B hm (mem_of_word (u := T.c) (e := T.c*T.a) h (mul_mem C A) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · exact t2 B hm ht (by simpa only [mul_assoc] using h)
  · refine nba B hm (mem_of_word (u := T.c) (e := T.c*T.a*T.c) h (mul_mem (mul_mem C A) C) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nbca B hm (mem_of_word (u := T.a*T.c) (e := T.a*T.c) h (mul_mem A C) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nbc' B hm (mem_of_word (u := T.a*T.c) (e := T.a*T.c*T.a) h (mul_mem (mul_mem A C) A) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nba B hm (mem_of_word (u := T.c*T.a*T.c) (e := T.c*T.a*T.c) h (mul_mem (mul_mem C A) C) ?_)
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
  · refine nac2 B hm ?_
    have h1 : T.a * T.c * (T.a * T.c) = T.a * (T.c*T.a*T.c*T.a) * (T.a) := by
      simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]
    rw [h1, h]
    simp only [mul_assoc, mul_inv_rev, inv_one, mul_one, one_mul, T.ai, T.bi, T.ci, T.a2, T.b2, T.c2, T.aL, T.bL, T.cL]

omit ht in
/-- Two steps do not lead back. -/
lemma no2 (i j : Bool) (g : G) : T.st j (T.st i g) ≠ g := by
  intro h
  rcases T.x1 g with hx | hx
  · rw [st_e hx, st_o (by rw [← st_e hx, x_st, hx]), mul_assoc, mul_eq_left] at h
    exact no2w B hm i j h
  · have h1 := h
    have e : T.st i g = T.st i (T.st j (T.st i g)) := by rw [h]
    have hy : T.χ (T.st i g) = 1 := by rw [x_st, hx, neg_neg]
    generalize T.st i g = y at e hy
    rw [st_e hy, st_o (by rw [← st_e hy, x_st, hy]), mul_assoc, left_eq_mul] at e
    exact no2w B hm j i e

/-- Four steps do not lead back. -/
lemma no4 (i j k l : Bool) (g : G) : T.st l (T.st k (T.st j (T.st i g))) ≠ g := by
  have key : ∀ i j k l : Bool, ∀ g, T.χ g = 1 → T.st l (T.st k (T.st j (T.st i g))) ≠ g := by
    intro i j k l g hx h
    have h1 : T.χ (g * T.sc i) = -1 := by rw [← st_e hx, x_st, hx]
    have h2 : T.χ (g * T.sc i * T.sa j) = 1 := by rw [← st_o h1, x_st, h1, neg_neg]
    have h3 : T.χ (g * T.sc i * T.sa j * T.sc k) = -1 := by rw [← st_e h2, x_st, h2]
    rw [st_e hx, st_o h1, st_e h2, st_o h3] at h
    apply no4w B hm ht i j k l
    simpa only [mul_assoc, mul_eq_left] using h
  rcases T.x1 g with hx | hx
  · exact key i j k l g hx
  · intro h
    refine key j k l i (T.st i g) (by rw [x_st, hx, neg_neg]) ?_
    rw [h]

/-- Darts of one hexagon. -/
lemma hx_iff {g h : G} : T.zig.hx g = T.zig.hx h ↔ g = h ∨ g = T.zig.τ h ∨ g = T.zig.τ (T.zig.τ h) :=
  ⟨T.zig.hex_cases, by rintro (rfl | rfl | rfl) <;> simp [T.zig.hex_t]⟩

omit B hm ht in
lemma x_hx {g h : G} (e : T.zig.hx g = T.zig.hx h) : T.χ g = T.χ h := by
  have hxt : ∀ g, T.χ (T.zig.τ g) = T.χ g := T.x_tau
  rcases T.zig.hex_cases e with rfl | rfl | rfl
  exacts [rfl, hxt _, by rw [hxt, hxt]]

omit B hm ht in
lemma hx_st (i : Bool) (g : G) : T.zig.hx (T.st i g) = T.zig.hx (T.zig.α g) := by
  cases i
  · change T.zig.hx (T.zig.τ (T.zig.τ _)) = _
    rw [T.zig.hex_t, T.zig.hex_t]
  · exact T.zig.hex_t _

omit B hm ht in
/-- A step from `g` that ends in the hexagon of `h`. -/
lemma st_of {g h : G} (e : T.zig.hx (T.zig.α g) = T.zig.hx h) :
    h = T.zig.α g ∨ ∃ i, h = T.st i g := by
  rcases T.zig.hex_cases e.symm with h1 | h1 | h1
  exacts [Or.inl h1, Or.inr ⟨true, h1⟩, Or.inr ⟨false, h1⟩]

omit ht in
/-- Two different edges do not join the same hexagons. -/
lemma hx2 (i j : Bool) (g : G) : T.zig.hx (T.st j (T.st i g)) ≠ T.zig.hx g := by
  rw [hx_st]
  intro h
  rcases st_of h with h1 | ⟨k, h1⟩
  · have h2 : T.st i g = T.zig.α g := by
      have := congrArg T.zig.α h1
      rw [T.zig.aa] at this; exact this.symm
    cases i
    · exact (T.zig.gt_ne _).2 h2
    · exact (T.zig.gt_ne _).1 h2
  · exact no2 B hm i k g h1.symm

lemma hx4 (i j k l : Bool) (g : G) :
    T.zig.hx (T.st l (T.st k (T.st j (T.st i g)))) ≠ T.zig.hx g := by
  rw [hx_st]
  intro h
  rcases st_of h with h1 | ⟨l', h1⟩
  · refine hx2 B hm j k (T.st i g) ?_
    have := congrArg T.zig.α h1
    rw [T.zig.aa] at this
    rw [hx_st i g, this]
  · exact no4 B hm ht i j k l' g h1.symm

/-- A set of hexagons with at most as many leaving edges as hexagons has at least six. -/
lemma six_of_cut (hG : 18 ≤ Fintype.card G) {A : Finset G} (hA : TC T.zig A) (hne : A.Nonempty)
    (hc : 3 * (cut T.zig Finset.univ A).card ≤ A.card) : 18 ≤ A.card := by
  classical
  obtain ⟨H, hH⟩ : ∃ H, H = T.zig := ⟨_, rfl⟩
  rw [← hH] at hA hc
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun M : Finset G =>
    TC H M ∧ M.Nonempty ∧ M ⊆ A ∧ 3 * (cut H Finset.univ M).card ≤ M.card) Finset.card
    ⟨A, by simpa using ⟨hA, hne, hc⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM hmin
  obtain ⟨hMt, hMn, hMA, hMc⟩ := hM
  refine le_trans ?_ (Finset.card_le_card hMA)
  by_cases hU : M = Finset.univ
  · rw [hU, Finset.card_univ]; exact hG
  -- at each hexagon two edges stay inside
  have two : ∀ x ∈ M, H.α x ∈ M ∨ H.α (H.τ x) ∈ M := by
    intro x hx
    by_contra hno
    push Not at hno
    let X : Finset G := {x, H.τ x, H.τ (H.τ x)}
    have x1 := hMt _ hx
    have x2 := hMt _ x1
    have hXM : X ⊆ M := by
      intro y hy
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hx, x1, x2]
    have hXc : X.card = 3 := by
      obtain ⟨n1, n2⟩ := H.gt_ne x
      rw [Finset.card_eq_three]
      exact ⟨_, _, _, n1.symm, n2.symm, (H.t1 _).symm, rfl⟩
    have hXt : TC H X := by
      intro y hy
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp [H.ttt]
    have hsub : cut H Finset.univ (M \ X) ⊆
        ((cut H Finset.univ M).erase x).erase (H.τ x) ∪ {H.α (H.τ (H.τ x))} := by
      intro g hg
      rw [mem_cut, Finset.mem_sdiff, Finset.mem_sdiff, not_and_not_right] at hg
      obtain ⟨⟨g1, g2⟩, -, g3⟩ := hg
      by_cases h : H.α g ∈ M
      · have h1 := g3 h
        simp only [X, Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h1 | h1 | h1
        · exact absurd (by rw [← h1, H.aa]; exact g1) hno.1
        · exact absurd (by rw [← h1, H.aa]; exact g1) hno.2
        · refine Finset.mem_union_right _ ?_
          rw [Finset.mem_singleton, ← h1, H.aa]
      · refine Finset.mem_union_left _ ?_
        rw [Finset.mem_erase, Finset.mem_erase, mem_cut]
        exact ⟨fun e => g2 (by simp [X, e]), fun e => g2 (by simp [X, e]), g1, Finset.mem_univ _, h⟩
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le (((cut H Finset.univ M).erase x).erase (H.τ x))
      {H.α (H.τ (H.τ x))}
    have m1 : x ∈ cut H Finset.univ M := mem_cut.2 ⟨hx, Finset.mem_univ _, hno.1⟩
    have m2 : H.τ x ∈ (cut H Finset.univ M).erase x :=
      Finset.mem_erase.2 ⟨H.t1 x, mem_cut.2 ⟨x1, Finset.mem_univ _, hno.2⟩⟩
    rw [Finset.card_erase_of_mem m2, Finset.card_erase_of_mem m1, Finset.card_singleton] at c2
    have c3 := Finset.card_pos.2 ⟨_, m2⟩
    rw [Finset.card_erase_of_mem m1] at c3
    have c4 : (M \ X).card = M.card - 3 := by rw [Finset.card_sdiff_of_subset hXM, hXc]
    have c5 := Finset.card_le_card hXM
    have c6 := H.cut3 hMt hMn hU
    have c7 := hmin (M \ X) ⟨Zig.TC.sdiff H hMt hXt, Finset.card_pos.1 (by omega),
      Finset.sdiff_subset.trans hMA, by omega⟩
    omega
  -- a walk inside
  have next : ∀ x ∈ M, H.α x ∈ M → ∃ i, T.st i x ∈ M ∧ H.α (T.st i x) ∈ M := by
    intro x _ hax
    have h1 := hMt _ hax
    have h2 := hMt _ h1
    rcases two _ h1 with h | h
    · exact ⟨true, by rw [hH] at h1; exact h1, by rw [hH] at h ⊢; exact h⟩
    · exact ⟨false, by rw [hH] at h2; exact h2, by rw [hH] at h ⊢; exact h⟩
  obtain ⟨g₀, h0, a0⟩ : ∃ g, g ∈ M ∧ H.α g ∈ M := by
    obtain ⟨x, hx⟩ := hMn
    rcases two x hx with h | h
    exacts [⟨x, hx, h⟩, ⟨_, hMt x hx, h⟩]
  obtain ⟨i1, h1, a1⟩ := next _ h0 a0
  obtain ⟨i2, h2, a2⟩ := next _ h1 a1
  obtain ⟨i3, h3, a3⟩ := next _ h2 a2
  obtain ⟨i4, h4, a4⟩ := next _ h3 a3
  obtain ⟨i5, h5, a5⟩ := next _ h4 a4
  obtain ⟨g1, e1⟩ : ∃ g1, g1 = T.st i1 g₀ := ⟨_, rfl⟩
  obtain ⟨g2, e2⟩ : ∃ g2, g2 = T.st i2 g1 := ⟨_, rfl⟩
  obtain ⟨g3, e3⟩ : ∃ g3, g3 = T.st i3 g2 := ⟨_, rfl⟩
  obtain ⟨g4, e4⟩ : ∃ g4, g4 = T.st i4 g3 := ⟨_, rfl⟩
  obtain ⟨g5, e5⟩ : ∃ g5, g5 = T.st i5 g4 := ⟨_, rfl⟩
  simp only [← e1, ← e2, ← e3, ← e4, ← e5] at h1 h2 h3 h4 h5
  have odd : ∀ {x y : G}, T.χ x = - T.χ y → T.zig.hx x ≠ T.zig.hx y := by
    intro x y h e
    rw [x_hx e] at h
    rcases T.x1 y with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have x1 : T.χ g1 = - T.χ g₀ := by rw [e1, x_st]
  have x2 : T.χ g2 = T.χ g₀ := by rw [e2, x_st, x1, neg_neg]
  have x3 : T.χ g3 = - T.χ g₀ := by rw [e3, x_st, x2]
  have x4 : T.χ g4 = T.χ g₀ := by rw [e4, x_st, x3, neg_neg]
  have x5 : T.χ g5 = - T.χ g₀ := by rw [e5, x_st, x4]
  have d02 : T.zig.hx g2 ≠ T.zig.hx g₀ := by rw [e2, e1]; exact hx2 B hm _ _ _
  have d13 : T.zig.hx g3 ≠ T.zig.hx g1 := by rw [e3, e2]; exact hx2 B hm _ _ _
  have d24 : T.zig.hx g4 ≠ T.zig.hx g2 := by rw [e4, e3]; exact hx2 B hm _ _ _
  have d35 : T.zig.hx g5 ≠ T.zig.hx g3 := by rw [e5, e4]; exact hx2 B hm _ _ _
  have d04 : T.zig.hx g4 ≠ T.zig.hx g₀ := by rw [e4, e3, e2, e1]; exact hx4 B hm ht _ _ _ _ _
  have d15 : T.zig.hx g5 ≠ T.zig.hx g1 := by rw [e5, e4, e3, e2]; exact hx4 B hm ht _ _ _ _ _
  have d01 : T.zig.hx g1 ≠ T.zig.hx g₀ := odd x1
  have d03 : T.zig.hx g3 ≠ T.zig.hx g₀ := odd x3
  have d05 : T.zig.hx g5 ≠ T.zig.hx g₀ := odd x5
  have d12 : T.zig.hx g2 ≠ T.zig.hx g1 := odd (by rw [x2, x1, neg_neg])
  have d14 : T.zig.hx g4 ≠ T.zig.hx g1 := odd (by rw [x4, x1, neg_neg])
  have d23 : T.zig.hx g3 ≠ T.zig.hx g2 := odd (by rw [x3, x2])
  have d25 : T.zig.hx g5 ≠ T.zig.hx g2 := odd (by rw [x5, x2])
  have d34 : T.zig.hx g4 ≠ T.zig.hx g3 := odd (by rw [x4, x3, neg_neg])
  have d45 : T.zig.hx g5 ≠ T.zig.hx g4 := odd (by rw [x5, x4])
  let F : Fin 6 → G := ![g₀, g1, g2, g3, g4, g5]
  have hF : ∀ i, F i ∈ M := by
    intro i; fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]
  have hFi : ∀ i j, T.zig.hx (F i) = T.zig.hx (F j) → i = j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; first | assumption | (exact Ne.symm (by assumption)))
  let f : Fin 6 × Fin 3 → G := fun p => ![F p.1, H.τ (F p.1), H.τ (H.τ (F p.1))] p.2
  have hh : ∀ p, T.zig.hx (f p) = T.zig.hx (F p.1) := by
    rintro ⟨i, s⟩
    subst hH
    fin_cases s
    · rfl
    · exact T.zig.hex_t _
    · exact (T.zig.hex_t _).trans (T.zig.hex_t _)
  have hinj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, s'⟩ h
    have h1 := hFi i j (by rw [← hh (i, s), h, hh])
    subst h1
    obtain ⟨n1, n2⟩ := H.gt_ne (F i)
    have n3 := H.t1 (H.τ (F i))
    refine Prod.ext rfl ?_
    revert h
    fin_cases s <;> fin_cases s' <;> intro h <;> first | rfl | exact absurd h n1 | exact absurd h n2 | exact absurd h n3 | exact absurd h.symm n1 | exact absurd h.symm n2 | exact absurd h.symm n3
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 6 × Fin 3))) (t := M) f
    (by
      rintro ⟨i, s⟩ -
      fin_cases s
      exacts [hF i, hMt _ (hF i), hMt _ (hMt _ (hF i))]) hinj.injOn
  simpa using this

omit [Group G] [Fintype G] [DecidableEq G] B hm ht in
lemma cut_arith {P q c x y : ℕ} (r1 : q = 3 ∨ q = 6 ∨ q = 9) (r2 : P = 3 ∨ P = 6 ∨ P = 9)
    (hc : c < 6) (_ : 0 < P) (p0 : 2 ∣ q + P + c) (p1 : 2 ∣ q + x) (p2 : 2 ∣ q + y) (q1 : 9 ≤ q → 4 ≤ x)
    (q2 : 9 ≤ q → 4 ≤ y) (h5 : x + y ≤ c + c) (h18 : 3 * c ≤ q + P → 18 ≤ q + P)
    (h12 : 12 ≤ q + P) : False := by
  rcases r1 with rfl | rfl | rfl <;> rcases r2 with rfl | rfl | rfl <;> omega

/-- **Cuts with a cycle on both sides have at least six edges.** -/
theorem cut6 (hG : 18 ≤ Fintype.card G) : T.zig.Cut6 := by
  intro A₀ h₀ h1 h2
  obtain ⟨A, ⟨h, h12, h12'⟩, hle, hmin⟩ := Zig.exists_least (H := T.zig)
    (fun A => TC T.zig A ∧ 12 ≤ A.card ∧ A.card + 12 ≤ Fintype.card G) ⟨h₀, h1, h2⟩
  refine le_trans ?_ hle
  by_contra hlt
  have big : ∀ B : Finset G, B.card < Fintype.card G → B ≠ Finset.univ := fun B hB h => by
    rw [h, Finset.card_univ] at hB; omega
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  have p0 := T.zig.cut_parity A
  have h3 := T.zig.card_three h
  have h18 := six_of_cut B hm ht hG h hne
  have h2 : 2 * A.card ≤ Fintype.card G := by
    have h3 := (hmin Aᶜ ⟨compl_TC h, by rw [Finset.card_compl]; omega, by
      rw [Finset.card_compl]; omega⟩).2 (T.zig.cut_compl A).le
    rw [Finset.card_compl] at h3; omega
  have hb : ∀ d, Aut T.zig d → (A ∩ tr d A).Nonempty → tr d A = A := by
    intro d hau hd
    by_contra hn
    have hlt' := Zig.inter_lt hn
    have hT := tr_TC hau h
    have h4 := cut_inter_union (H := T.zig) Finset.univ A (tr d A)
    have h5 := T.zig.cut_diff A (tr d A)
    rw [cut_tr hau _ A (Zig.tr_univ d), card_tr] at h4 h5
    have h6 := Finset.card_union_add_card_inter A (tr d A)
    have h7 : (A \ tr d A).card + (A ∩ tr d A).card = A.card := Finset.card_sdiff_add_card_inter _ _
    have h8 : (tr d A \ A).card + (tr d A ∩ A).card = (tr d A).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm, card_tr] at h8
    rw [card_tr] at h6
    have t1 := h.inter hT
    have t2 := h.union hT
    have t3 := Zig.TC.sdiff T.zig h hT
    have t4 := Zig.TC.sdiff T.zig hT h
    have c1 := T.zig.card_three t1
    have c3 := T.zig.card_three t3
    have hdp := hd.card_pos
    -- the intersection is small
    have s1 : (A ∩ tr d A).card < 12 := by
      by_contra h9
      have a1 := (hmin _ ⟨t2, by omega, by omega⟩).1
      have a2 := (hmin _ ⟨t1, by omega, by omega⟩).2 (by omega)
      omega
    -- the differences are small
    have s2 : (A \ tr d A).card < 12 := by
      by_contra h9
      have a1 := (hmin _ ⟨t4, by omega, by omega⟩).1
      have a2 := (hmin _ ⟨t3, by omega, by omega⟩).2 (by omega)
      omega
    have p1 := T.zig.cut_parity (A \ tr d A)
    have p2 := T.zig.cut_parity (tr d A \ A)
    have q1 : 9 ≤ (A \ tr d A).card → 4 ≤ (cut T.zig Finset.univ (A \ tr d A)).card := fun h =>
      T.zig.cut4 t3 (by omega) (by omega)
    have q2 : 9 ≤ (tr d A \ A).card → 4 ≤ (cut T.zig Finset.univ (tr d A \ A)).card := fun h =>
      T.zig.cut4 t4 (by omega) (by omega)
    rw [← h7] at p0 h18 h12
    have r3 : (tr d A \ A).card = (A \ tr d A).card := by omega
    rw [r3] at p2 q2
    obtain ⟨x1, y1⟩ := c1
    obtain ⟨x2, y2⟩ := c3
    exact cut_arith (by omega) (by omega) (by omega) (by omega) p0 p1 p2 q1 q2 h5 h18 h12
  have := T.zig.cut_block h (big A (by omega)) hb
  omega

end
end Trio
end Order3
