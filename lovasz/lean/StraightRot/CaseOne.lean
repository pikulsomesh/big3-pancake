import StraightRot.Hexagon

/-! The case with a ring of three hexagons: a free hexagon contains a point `s^j a D` and a point `s^k b D`.
Then the translates of one hexagon by the powers of `s` are enough (`STRAIGHT_OVERLAP.md`, section 5). -/

namespace Straight

universe u

open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G] {F : Type*} [Field F]

/-- The hexagon of `o = a s^i₁` is free, and `y` leads from it to a neighbour `s^k b D`. -/
structure Rg (a b t s : G) (m : ℕ) (o y y' : G) (i₁ : ℕ) (j : ℤ) : Prop where
  h0 : 0 < i₁
  h1 : i₁ < m
  e0 : o = a * s ^ i₁
  hy : y = a ∧ y' = b ∨ y = b ∧ y' = a
  e1 : o * y = s ^ j * (t * o)

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

/-- Every integer is a multiple of `m` plus a small number. -/
lemma split (k : ℤ) : ∃ i : ℕ, i < m ∧ ∃ u ∈ Subgroup.zpowers z, s ^ k = s ^ i * u := by
  have hm : (0 : ℤ) < m := by exact_mod_cast g.m0
  refine ⟨(k % m).toNat, ?_, z ^ (k / m), Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) _, ?_⟩
  · have := Int.emod_lt_of_pos k hm
    have := Int.emod_nonneg k hm.ne'
    omega
  · rw [← g.hz, ← zpow_natCast s m, ← zpow_mul, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne'), Int.emod_add_mul_ediv]

lemma exists_rg (h : RSe D a b s) : ∃ o y y' i₁ j, Rg a b t s m o y y' i₁ j := by
  -- the hexagon of `a d`
  have h1 : ∃ d ∈ D, Fre D a b (a * d) ∧ (IsR D b s (a * d * a) ∨ IsR D b s (a * d * b)) := by
    obtain ⟨x, hF, ⟨j, hj⟩, h2⟩ := h
    refine ⟨(s ^ j * a)⁻¹ * x, hj, ?_⟩
    have e : a * ((s ^ j * a)⁻¹ * x) = s ^ (-j) * x := by
      rw [mul_inv_rev, g.ia, zpow_neg, mul_assoc, ← mul_assoc, g.a2, one_mul]
    rw [e]
    refine ⟨(g.fre_left (g.sjD _)).2 hF, ?_⟩
    rw [mul_assoc, mul_assoc, g.swap.isR_left, g.swap.isR_left]
    exact h2
  -- `d` may be taken to be a power of `s`
  have h2 : ∃ k : ℤ, Fre D a b (a * s ^ k) ∧ (IsR D b s (a * s ^ k * a) ∨ IsR D b s (a * s ^ k * b)) := by
    obtain ⟨d, hd, hF, h2⟩ := h1
    obtain ⟨k, rfl | rfl⟩ := g.dih d hd
    · exact ⟨k, hF, h2⟩
    · refine ⟨k, ?_, ?_⟩
      · have := g.fre_t hF
        rwa [mul_assoc, mul_assoc, g.t2, mul_one] at this
      · have e : ∀ y, a * s ^ k * y = a * (s ^ k * t) * (t * y) := fun y => by
          calc _ = a * s ^ k * (t * t) * y := by rw [g.t2, mul_one]
            _ = _ := by simp only [mul_assoc]
        rw [e a, e b, g.ta', g.tb']
        rcases h2 with h2 | h2
        · exact Or.inr ((g.swap.isR_co (g.bt_co _)).2 h2)
        · exact Or.inl ((g.swap.isR_co (g.at_co _)).2 h2)
  obtain ⟨k, hF, h3⟩ := h2
  obtain ⟨i, hi, u, hu, hk⟩ := g.split k
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h'
    · exfalso
      rw [pow_zero, one_mul] at hk
      refine hF.2.1 ?_
      rw [hk]
      have h4 := g.zx a hu
      rw [g.ia] at h4
      exact g.ND h4
    · exact h'
  obtain ⟨u', hu', he⟩ := g.zx' (a * s ^ i) hu
  obtain ⟨k', hk'⟩ := g.Ns hu'
  have e2 : a * s ^ k = s ^ k' * (a * s ^ i) := by rw [hk, ← mul_assoc, he, hk']
  rw [e2, mul_assoc, mul_assoc _ _ b, g.swap.isR_left, g.swap.isR_left] at h3
  -- the reflection that exchanges the two points
  have key : ∀ y, (y = a ∨ y = b) → IsR D b s (a * s ^ i * y) →
      ∃ j : ℤ, a * s ^ i * y = s ^ j * (t * (a * s ^ i)) := by
    rintro y hy ⟨l, hl⟩
    have hyy : y * y = 1 := by rcases hy with rfl | rfl; exacts [g.a2, g.b2]
    have c1 : Co D (s ^ l * (t * (a * s ^ i))) (a * s ^ i * y) := by
      refine Co.trans ?_ hl
      have e : s ^ l * (t * (a * s ^ i)) = s ^ l * b * (t * s ^ i) := by
        rw [← mul_assoc t a, g.ta', ← g.bt']; simp only [mul_assoc]
      rw [e]; exact (Co.of_mem _ (D.mul_mem g.tD (D.pow_mem g.sD i))).symm
    have c2 : Co D (s ^ l * (t * (a * s ^ i)) * y) (a * s ^ i * y * y) := by
      rw [mul_assoc _ y y, hyy, mul_one]
      have h5 := (hl.left (s ^ l * t)).symm
      have e1 : s ^ l * t * (a * s ^ i * y) = s ^ l * (t * (a * s ^ i)) * y := by simp only [mul_assoc]
      have e2 : s ^ l * t * (s ^ l * b) = a * t := by
        calc _ = s ^ l * (t * s ^ l) * b := by simp only [mul_assoc]
          _ = t * b := by rw [g.tsj, ← mul_assoc, mul_inv_cancel, one_mul]
          _ = _ := by rw [g.tb', g.at']
      rw [e1, e2] at h5
      exact (h5.trans (Co.of_mem a g.tD).symm).trans (Co.of_mem a (D.pow_mem g.sD i))
    have h5 : (s ^ l * (t * (a * s ^ i)))⁻¹ * (a * s ^ i * y) ∈ Subgroup.zpowers z := by
      rcases hy with rfl | rfl
      exacts [g.two_a c1 c2, g.two_b c1 c2]
    obtain ⟨v, hv, hv'⟩ := g.zx' (s ^ l * (t * (a * s ^ i))) h5
    rw [mul_inv_cancel_left] at hv'
    obtain ⟨n, hn⟩ := g.Ns hv
    exact ⟨n + l, by rw [hv', hn, zpow_add, mul_assoc]⟩
  rcases h3 with h3 | h3
  · obtain ⟨j, hj⟩ := key a (Or.inl rfl) h3
    exact ⟨_, a, b, i, j, hi0, hi, rfl, Or.inl ⟨rfl, rfl⟩, hj⟩
  · obtain ⟨j, hj⟩ := key b (Or.inr rfl) h3
    exact ⟨_, b, a, i, j, hi0, hi, rfl, Or.inr ⟨rfl, rfl⟩, hj⟩

variable {o y y' : G} {i₁ : ℕ} {j : ℤ} (R : Rg a b t s m o y y' i₁ j)
include R

lemma rg_yy : y * y = 1 ∧ y' * y' = 1 ∧ y * y' = y' * t ∧ y' * y = y * t ∧ t * y = y' * t ∧ t * y' = y * t := by
  rcases R.hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨g.a2, g.b2, g.bt'.symm, g.at'.symm, by rw [g.ta', g.bt'], by rw [g.tb', g.at']⟩
  · exact ⟨g.b2, g.a2, g.at'.symm, g.bt'.symm, by rw [g.tb', g.at'], by rw [g.ta', g.bt']⟩

lemma rg_or : (y = a ∨ y = b) ∧ (y' = a ∨ y' = b) := by
  rcases R.hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma rg_fre : Fre D a b o := by
  have := g.fre_nat 0 R.h0 R.h1
  rwa [zpow_zero, one_mul, ← R.e0] at this

lemma rg_χ : χ o = 1 ∧ χ y = 1 ∧ χ y' = 1 := by
  refine ⟨?_, g.χy (g.rg_or R).1, g.χy (g.rg_or R).2⟩
  rw [R.e0, g.χm, g.χa, ← zpow_natCast, g.χsj, add_zero]

/-- The position of the hexagon at the second point. -/
lemma rg_second : o * y * t = s ^ (j + m) * (b * s ^ (m - i₁)) := by
  have h1 := R.h1
  have e1 : s ^ (m - i₁) = z * (s ^ i₁)⁻¹ := by
    rw [← g.hz, eq_mul_inv_iff_mul_eq, ← pow_add, Nat.sub_add_cancel h1.le]
  have e2 : t * s ^ i₁ * t = (s ^ i₁)⁻¹ := by
    have := g.tsj i₁
    rw [zpow_natCast] at this
    rw [this, mul_assoc, g.t2, mul_one]
  have e3 : b * z = z⁻¹ * b := g.zo b g.χb
  calc o * y * t = s ^ j * (t * a * s ^ i₁) * t := by rw [R.e1, R.e0]; simp only [mul_assoc]
    _ = s ^ j * (b * (t * s ^ i₁ * t)) := by rw [g.ta', ← g.bt']; simp only [mul_assoc]
    _ = s ^ j * (z * z⁻¹) * (b * (s ^ i₁)⁻¹) := by rw [e2, mul_inv_cancel, mul_one]
    _ = s ^ j * z * (z⁻¹ * b * (s ^ i₁)⁻¹) := by simp only [mul_assoc]
    _ = s ^ j * z * (b * (z * (s ^ i₁)⁻¹)) := by rw [← e3]; simp only [mul_assoc]
    _ = _ := by rw [← e1, zpow_add, zpow_natCast, g.hz]

lemma rg_isA : IsR D a s o := ⟨0, by rw [zpow_zero, one_mul, R.e0]; exact Co.of_mem _ (D.pow_mem g.sD _)⟩

lemma rg_isB : IsR D b s (o * y) := by
  refine (g.swap.isR_co (Co.of_mem _ g.tD)).2 (?_ : IsR D b s (o * y * t))
  rw [g.rg_second R, g.swap.isR_left]
  exact ⟨0, by rw [zpow_zero, one_mul]; exact Co.of_mem _ (D.pow_mem g.sD _)⟩

/-- The third point of the hexagon is not next to `D`: a reflection in `D` fixes it. -/
lemma rg_third : ¬ IsR D a s (o * y') ∧ ¬ IsR D b s (o * y') := by
  have hfix : Co D (s ^ j * t * (o * y')) (o * y') := by
    have e : s ^ j * t * (o * y') = o * y * y' := by rw [R.e1]; simp only [mul_assoc]
    rw [e, mul_assoc, (g.rg_yy R).2.2.1, ← mul_assoc]
    exact (Co.of_mem _ g.tD).symm
  have e : ∀ k : ℤ, s ^ j * t * s ^ k = s ^ (j - k) * t := fun k => by
    rw [mul_assoc, g.tsj, ← mul_assoc, ← zpow_neg, ← zpow_add, sub_eq_add_neg]
  constructor
  · rintro ⟨k, hk⟩
    refine g.not_RS ⟨k, hk⟩ ⟨j - k, ?_⟩
    have h1 := (hk.left (s ^ j * t)).trans hfix
    have e1 : s ^ j * t * (s ^ k * a) = s ^ (j - k) * b * t := by
      rw [← mul_assoc, e, mul_assoc, g.ta', ← g.bt', mul_assoc]
    rw [e1] at h1
    exact (Co.of_mem _ g.tD).trans h1
  · rintro ⟨k, hk⟩
    refine g.not_RS ⟨j - k, ?_⟩ ⟨k, hk⟩
    have h1 := (hk.left (s ^ j * t)).trans hfix
    have e1 : s ^ j * t * (s ^ k * b) = s ^ (j - k) * a * t := by
      rw [← mul_assoc, e, mul_assoc, g.tb', ← g.at', mul_assoc]
    rw [e1] at h1
    exact (Co.of_mem _ g.tD).trans h1

/-- The vertices of the translates of the hexagon. -/
lemma rg_pts {v : G} (hv : HexN (Subgroup.zpowers s) a b t o v) :
    ∃ k : ℤ, ∃ w, (w = 1 ∨ w = y ∨ w = y') ∧ (v = s ^ k * (o * w) ∨ v = s ^ k * (o * w * t)) := by
  obtain ⟨u, ⟨k, hk⟩, w, hw, h⟩ := hv
  have hk : s ^ k = u := hk
  refine ⟨k, w, ?_, ?_⟩
  · rcases R.hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw
    · tauto
  · rw [hk]; rcases h with rfl | rfl <;> simp only [mul_assoc, true_or, or_true]

lemma rg_co {v w : G} {k : ℤ} (h : v = s ^ k * (o * w) ∨ v = s ^ k * (o * w * t)) :
    Co D (s ^ k * (o * w)) v := by
  rcases h with rfl | rfl
  · exact Co.refl _
  · rw [← mul_assoc (s ^ k) (o * w) t]; exact Co.of_mem _ g.tD

/-- On `a D` only position `i₁` belongs to the translates. -/
lemma rg_one {i : ℕ} (hi : i < m) (h : HexN (Subgroup.zpowers s) a b t o (a * s ^ i)) : i = i₁ := by
  have hp : IsR D a s (a * s ^ i) := ⟨0, by rw [zpow_zero, one_mul]; exact Co.of_mem _ (D.pow_mem g.sD _)⟩
  have hχ : χ (a * s ^ i) = 1 := by rw [g.χm, g.χa, ← zpow_natCast, g.χsj, add_zero]
  obtain ⟨k, w, hw, hv⟩ := g.rg_pts R h
  have hc := g.rg_co R hv
  rcases hw with rfl | rfl | rfl
  · rw [mul_one] at hv hc
    have h1 : Co D (s ^ k * a) (s ^ (0 : ℤ) * a) := by
      rw [zpow_zero, one_mul]
      refine ((Co.of_mem a (D.pow_mem g.sD i₁)).left (s ^ k)).trans ?_
      rw [← R.e0]
      exact hc.trans (Co.of_mem _ (D.pow_mem g.sD i)).symm
    have h2 := g.sa_co h1
    have h3 : s ^ k ∈ Subgroup.zpowers z := by
      obtain ⟨q, hq⟩ := h2
      have : k = m * (-q) := by linarith
      rw [this, zpow_mul, zpow_natCast, g.hz]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) _
    rcases hv with hv | hv
    · rw [R.e0] at hv
      exact (dvd_small R.h1 hi (g.pos_eq h3 hv)).symm
    · rw [hv, g.χm, g.χm, g.χsj, (g.rg_χ R).1, g.χt] at hχ
      exact absurd hχ (by decide)
  · exact absurd hp fun hp => g.not_RS hp ((g.swap.isR_co hc).1 ((g.swap.isR_left k).2 (g.rg_isB R)))
  · exact absurd ((g.isR_left k).1 ((g.isR_co hc).2 hp)) (g.rg_third R).1

/-- On `b D` only position `m - i₁` belongs to the translates. -/
lemma rg_two {i : ℕ} (hi : i < m) (h : HexN (Subgroup.zpowers s) a b t o (b * s ^ i)) : i = m - i₁ := by
  have hp : IsR D b s (b * s ^ i) := ⟨0, by rw [zpow_zero, one_mul]; exact Co.of_mem _ (D.pow_mem g.sD _)⟩
  have hχ : χ (b * s ^ i) = 1 := by rw [g.χm, g.χb, ← zpow_natCast, g.χsj, add_zero]
  obtain ⟨k, w, hw, hv⟩ := g.rg_pts R h
  have hc := g.rg_co R hv
  rcases hw with rfl | rfl | rfl
  · rw [mul_one] at hc
    exact absurd hp fun hp => g.not_RS ((g.isR_co hc).1 ((g.isR_left k).2 (g.rg_isA R))) hp
  · rcases hv with hv | hv
    · rw [hv, g.χm, g.χm, g.χsj, (g.rg_χ R).1, (g.rg_χ R).2.1] at hχ
      exact absurd hχ (by decide)
    · rw [g.rg_second R, ← mul_assoc, ← zpow_add] at hv
      have h1 : Co D (s ^ (k + (j + m)) * b) (s ^ (0 : ℤ) * b) := by
        rw [zpow_zero, one_mul]
        refine ((Co.of_mem b (D.pow_mem g.sD (m - i₁))).left (s ^ (k + (j + m)))).trans ?_
        rw [← hv]
        exact (Co.of_mem _ (D.pow_mem g.sD i)).symm
      have h2 := g.swap.sa_co h1
      have h3 : s ^ (k + (j + m)) ∈ Subgroup.zpowers z := by
        obtain ⟨q, hq⟩ := h2
        have : k + (j + m) = m * (-q) := by linarith
        rw [this, zpow_mul, zpow_natCast, g.hz]
        exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) _
      have h0 := R.h0
      exact (dvd_small (by omega) hi (g.pos_eq h3 hv)).symm
  · exact absurd ((g.swap.isR_left k).1 ((g.swap.isR_co hc).2 hp)) (g.rg_third R).2

/-- On the third point, the positions of the translates are those of a subgroup. -/
lemma rg_three {i : ℕ} (h : HexN (Subgroup.zpowers s) a b t o (o * y' * s ^ i)) :
    ∃ e : ℤ, o * y' * s ^ i = s ^ e * (o * y') := by
  have hq : Co D (o * y') (o * y' * s ^ i) := Co.of_mem _ (D.pow_mem g.sD _)
  obtain ⟨k, w, hw, hv⟩ := g.rg_pts R h
  have hc := (g.rg_co R hv).trans hq.symm
  rcases hw with rfl | rfl | rfl
  · rw [mul_one] at hc
    exact absurd ((g.isR_co hc).1 ((g.isR_left k).2 (g.rg_isA R))) (g.rg_third R).1
  · exact absurd ((g.swap.isR_co hc).1 ((g.swap.isR_left k).2 (g.rg_isB R))) (g.rg_third R).2
  · rcases hv with hv | hv
    · exact ⟨k, hv⟩
    · have h1 := congrArg χ hv
      rw [g.χm _ (s ^ i), ← zpow_natCast, g.χsj, g.χm _ (o * w * t), g.χsj, g.χm _ t, g.χt] at h1
      exact absurd h1 ((by decide : ∀ u : ZMod 2, u + 0 ≠ 0 + (u + 1)) _)

lemma rg_fre_third (i : ℕ) : Fre D a b (o * y' * s ^ i) := by
  have hc : Co D (o * y') (o * y' * s ^ i) := Co.of_mem _ (D.pow_mem g.sD _)
  refine g.fre_of (fun h' => ?_) (fun h' => (g.rg_third R).1 ((g.isR_co hc).2 h'))
    fun h' => (g.rg_third R).2 ((g.swap.isR_co hc).2 h')
  have h2 := hc.mem.2 h'
  have hF := g.rg_fre R
  rcases (g.rg_or R).2 with rfl | rfl
  exacts [hF.2.1 h2, hF.2.2 h2]

end Geo

end Straight
