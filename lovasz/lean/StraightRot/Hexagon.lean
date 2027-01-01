import StraightRot.Fn

/-! The vertices of a hexagon and of its translates by the overlap, and the other points of a hexagon next
to `D` (`STRAIGHT_OVERLAP.md`, sections 3 and 4). -/

namespace Straight

universe u

open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G]

/-- `v` is on a translate of the hexagon of `x` by an element of `N`. -/
def HexN (N : Subgroup G) (a b t x v : G) : Prop :=
  ∃ u ∈ N, ∃ y, (y = 1 ∨ y = a ∨ y = b) ∧ (v = u * x * y ∨ v = u * x * y * t)

lemma dvd_small {m i j : ℕ} (hi : i < m) (hj : j < m) (h : (m : ℤ) ∣ (j : ℤ) - i) : i = j :=
  Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 h) hi hj

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

lemma hexN_a {N : Subgroup G} {x v : G} (h : HexN N a b t x v) : HexN N a b t x (v * a) := by
  obtain ⟨u, hu, y, hy, hv⟩ := h
  rcases hy with rfl | rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨u, hu, a, by simp, Or.inl (by rw [mul_one])⟩
  · exact ⟨u, hu, b, by simp, Or.inr (by rw [mul_one, mul_assoc, mul_assoc _ b t, g.ta', g.bt'])⟩
  · exact ⟨u, hu, 1, by simp, Or.inl (by rw [mul_one, g.aa])⟩
  · exact ⟨u, hu, b, by simp, Or.inl (by rw [mul_assoc _ y t, g.at', ← mul_assoc, g.aa])⟩
  · exact ⟨u, hu, a, by simp, Or.inr (by rw [mul_assoc, mul_assoc _ a t, g.at'])⟩
  · exact ⟨u, hu, 1, by simp, Or.inr (by rw [mul_one, mul_assoc _ y t, g.bt', mul_assoc, g.ta])⟩

lemma hexN_swap {N : Subgroup G} {x v : G} (h : HexN N a b t x v) : HexN N b a t x v := by
  obtain ⟨u, hu, y, hy, hv⟩ := h
  exact ⟨u, hu, y, by tauto, hv⟩

lemma hexN_b {N : Subgroup G} {x v : G} (h : HexN N a b t x v) : HexN N a b t x (v * b) :=
  g.swap.hexN_swap (g.swap.hexN_a (g.hexN_swap h))

lemma hexN_u {N : Subgroup G} {x v u : G} (hu : u ∈ N) (h : HexN N a b t x v) :
    HexN N a b t x (u * v) := by
  obtain ⟨u', hu', y, hy, hv⟩ := h
  exact ⟨u * u', N.mul_mem hu hu', y, hy, by rcases hv with rfl | rfl <;> simp only [mul_assoc, true_or, or_true]⟩

lemma hexN_self {N : Subgroup G} (x : G) : HexN N a b t x x :=
  ⟨1, N.one_mem, 1, Or.inl rfl, Or.inl (by simp)⟩

lemma hexN_fre {N : Subgroup G} (hN : N ≤ D) {x v : G} (hF : Fre D a b x) (h : HexN N a b t x v) :
    Fre D a b v := by
  obtain ⟨u, hu, y, hy, hv⟩ := h
  have h1 : Fre D a b (u * x * y) := by
    rw [mul_assoc, g.fre_left (hN hu)]
    rcases hy with rfl | rfl | rfl
    · rwa [mul_one]
    · exact g.fre_a hF
    · exact g.fre_b hF
  rcases hv with rfl | rfl
  exacts [h1, g.fre_t h1]

lemma χy {y : G} (hy : y = a ∨ y = b) : χ y = 1 := by rcases hy with rfl | rfl; exacts [g.χa, g.χb]

/-- Two vertices on the same side and the same point, with a second common point of their hexagons. -/
lemma same_hex {x x' y y' : G} (hχ : χ x = χ x') (hy : y = a ∨ y = b) (hy' : y' = a ∨ y' = b)
    (h : Co D x x') (h' : Co D (x * y) (x' * y')) : y = y' ∧ x⁻¹ * x' ∈ Subgroup.zpowers z := by
  have z2 : ∀ u : ZMod 2, u + (u + 1) ≠ 0 := by decide
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact ⟨rfl, g.two_a h h'⟩
  · exfalso
    have h1 := g.two_a (h.trans (g.co_t x')) (h'.trans (by rw [mul_assoc, g.ta']; exact (g.at_co x').symm))
    have h2 := g.χN h1
    rw [g.χm, g.χi, g.χm, g.χt, hχ] at h2
    exact z2 _ h2
  · exfalso
    have h1 := g.two_b (h.trans (g.co_t x')) (h'.trans (by rw [mul_assoc, g.tb']; exact (g.bt_co x').symm))
    have h2 := g.χN h1
    rw [g.χm, g.χi, g.χm, g.χt, hχ] at h2
    exact z2 _ h2
  · exact ⟨rfl, g.two_b h h'⟩

/-- Elements of `N` may be written on either side. -/
lemma co_N {u x : G} (hu : u ∈ Subgroup.zpowers z) : Co D x (u * x) := by
  unfold Co
  have := g.zx x⁻¹ hu
  rw [inv_inv, mul_assoc] at this
  exact g.ND this

lemma ne_a (x : G) : ¬ Co D x (x * a) := fun h => g.aD (by unfold Co at h; rwa [inv_mul_cancel_left] at h)

lemma ne_b (x : G) : ¬ Co D x (x * b) := g.swap.ne_a x

lemma ne_ab (x : G) : ¬ Co D (x * a) (x * b) := fun h => g.ne_b (x * a) (h.trans (by
  rw [mul_assoc]; exact (g.at_co x).symm))

/-- The vertex of the hexagon on the same point and the same side. -/
lemma hexN_same {x v y : G} (hy : y = 1 ∨ y = a ∨ y = b)
    (h : HexN (Subgroup.zpowers z) a b t x v) (hv : Co D (x * y) v) (hχ : χ v = χ (x * y)) :
    ∃ u ∈ Subgroup.zpowers z, v = u * (x * y) := by
  have z2 : ∀ w : ZMod 2, w + 1 ≠ w := by decide
  obtain ⟨u, hu, y', hy', h3⟩ := h
  have h4 : Co D (x * y') v := by
    have h5 : Co D (x * y') (u * x * y') := by rw [mul_assoc]; exact g.co_N hu
    rcases h3 with rfl | rfl
    · exact h5
    · exact h5.trans (g.co_t _)
  have h6 : Co D (x * y) (x * y') := hv.trans h4.symm
  have h7 : y = y' := by
    rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
    · rfl
    · rw [mul_one] at h6; exact absurd h6 (g.ne_a x)
    · rw [mul_one] at h6; exact absurd h6 (g.ne_b x)
    · rw [mul_one] at h6; exact absurd h6.symm (g.ne_a x)
    · rfl
    · exact absurd h6 (g.ne_ab x)
    · rw [mul_one] at h6; exact absurd h6.symm (g.ne_b x)
    · exact absurd h6.symm (g.ne_ab x)
    · rfl
  subst h7
  refine ⟨u, hu, ?_⟩
  rcases h3 with rfl | rfl
  · rw [mul_assoc]
  · rw [g.χm, g.χt, mul_assoc, g.χm u, g.χN hu, zero_add] at hχ
    exact absurd hχ (z2 _)

/-- The points of the translates of a hexagon. -/
lemma hexN_co {x v : G} (h : HexN (Subgroup.zpowers z) a b t x v) :
    Co D x v ∨ Co D (x * a) v ∨ Co D (x * b) v := by
  obtain ⟨u, hu, y, hy, h3⟩ := h
  have h4 : Co D (x * y) v := by
    have h5 : Co D (x * y) (u * x * y) := by rw [mul_assoc]; exact g.co_N hu
    rcases h3 with rfl | rfl
    · exact h5
    · exact h5.trans (g.co_t _)
  rcases hy with rfl | rfl | rfl
  · left; rwa [mul_one] at h4
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr h4)

/-- The powers of `s` that fix a neighbour of `D`. -/
lemma sa_co {i j : ℤ} (h : Co D (s ^ i * a) (s ^ j * a)) : (m : ℤ) ∣ j - i := by
  refine g.hm _ (g.sa_mem (u := 1) (Subgroup.one_mem _) ?_)
  have h1 := h.symm.left (s ^ (-i))
  have e1 : s ^ (-i) * (s ^ j * a) = s ^ (j - i) * a := by
    rw [← mul_assoc, ← zpow_add, neg_add_eq_sub]
  have e2 : s ^ (-i) * (s ^ i * a) = 1 * a := by
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero]
  rwa [e1, e2] at h1

/-- `v` and `u v` on the same strand. -/
lemma pos_eq {x u : G} (hu : u ∈ Subgroup.zpowers z) {i j : ℕ} (h : x * s ^ i = u * (x * s ^ j)) :
    (m : ℤ) ∣ (i : ℤ) - j := by
  refine g.hm _ ?_
  have h1 := g.zx x⁻¹ hu
  rw [inv_inv] at h1
  have e : s ^ ((i : ℤ) - j) = x⁻¹ * u * x := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_iff_eq_mul]
    calc s ^ i = x⁻¹ * (x * s ^ i) := by rw [inv_mul_cancel_left]
      _ = _ := by rw [h]; simp only [mul_assoc]
  rw [e]; exact h1

lemma isR_self (j : ℤ) (x : G) (i : ℕ) (hx : x = s ^ j * a * s ^ i) : Co D (s ^ j * a) x := by
  rw [hx]; exact Co.of_mem _ (D.pow_mem g.sD i)

lemma fre_nat (j : ℤ) {i : ℕ} (h0 : 0 < i) (h1 : i < m) : Fre D a b (s ^ j * a * s ^ i) := by
  have := g.fre_pos j (i := i) fun h => by
    have := Int.le_of_dvd (by exact_mod_cast h0) h
    omega
  rwa [zpow_natCast] at this

/-- Every integer is a multiple of `m` plus a small number. -/
lemma split (k : ℤ) : ∃ i : ℕ, i < m ∧ ∃ u ∈ Subgroup.zpowers z, s ^ k = s ^ i * u := by
  have hm : (0 : ℤ) < m := by exact_mod_cast g.m0
  refine ⟨(k % m).toNat, ?_, z ^ (k / m), Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) _, ?_⟩
  · have := Int.emod_lt_of_pos k hm
    have := Int.emod_nonneg k hm.ne'
    omega
  · rw [← g.hz, ← zpow_natCast s m, ← zpow_mul, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne'), Int.emod_add_mul_ediv]

end Geo

end Straight
