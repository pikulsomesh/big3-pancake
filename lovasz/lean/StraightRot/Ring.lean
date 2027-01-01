import StraightRot.Geo

/-! Rings of three hexagons. If no free hexagon contains a point `s^j a D` and a point `s^k b D`, then no
three points are joined in pairs by three different hexagons (`STRAIGHT_OVERLAP.md`, section 4). -/

namespace Straight

universe u

open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G]

/-- A free hexagon contains a neighbour `s^j a D` and a neighbour `s^k b D` of `D`. -/
def RSe (D : Subgroup G) (a b s : G) : Prop :=
  ∃ x, Fre D a b x ∧ IsR D a s x ∧ (IsR D b s (x * a) ∨ IsR D b s (x * b))

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

lemma aa (x : G) : x * a * a = x := by rw [mul_assoc, g.a2, mul_one]
lemma bb (x : G) : x * b * b = x := by rw [mul_assoc, g.b2, mul_one]

lemma rse_swap (h : RSe D a b s) : RSe D b a s := by
  obtain ⟨x, hF, h1, h2 | h2⟩ := h
  · exact ⟨x * a, g.fre_swap.1 (g.fre_a hF), h2, Or.inr (by rwa [g.aa])⟩
  · exact ⟨x * b, g.fre_swap.1 (g.fre_b hF), h2, Or.inl (by rwa [g.bb])⟩

lemma Ns {u : G} (h : u ∈ Subgroup.zpowers z) : ∃ k : ℤ, u = s ^ k := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨m * j, by rw [zpow_mul, zpow_natCast, g.hz]⟩

lemma sa_mem {j : ℤ} {u : G} (hu : u ∈ Subgroup.zpowers z) (h : Co D (s ^ j * a) (u * a)) :
    s ^ j ∈ Subgroup.zpowers z := by
  unfold Co at h
  have e : (s ^ j * a)⁻¹ * (u * a) = a * ((s ^ j)⁻¹ * u) * a := by rw [mul_inv_rev, g.ia]; group
  rw [e] at h
  have h1 := g.one _ (D.mul_mem (D.inv_mem (g.sjD j)) (g.ND hu)) h
  have h2 := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ hu)
  rw [mul_inv_cancel_right] at h2
  exact (Subgroup.inv_mem_iff _).1 h2

lemma sja_D (j : ℤ) : s ^ j * a ∉ D := fun h => g.aD ((D.mul_mem_cancel_left (g.sjD j)).1 h)

/-- Three points in a ring: `v D = b D` and `v y D = s^j a D`. -/
lemma tri0 (h : ¬ RSe D a b s) {v y : G} (hv : Co D b v) (hy : y = a ∨ y = b) {j : ℤ}
    (h2 : Co D (s ^ j * a) (v * y)) : s ^ j ∈ Subgroup.zpowers z := by
  have hyy : y * y = 1 := by rcases hy with rfl | rfl; exacts [g.a2, g.b2]
  have hF : ¬ Fre D a b v := fun hF => by
    have h3 : IsR D b s (v * y * y) :=
      ⟨0, by rw [zpow_zero, one_mul, mul_assoc, hyy, mul_one]; exact hv⟩
    rcases hy with rfl | rfl
    · exact h ⟨v * y, g.fre_a hF, ⟨j, h2⟩, Or.inl h3⟩
    · exact h ⟨v * y, g.fre_b hF, ⟨j, h2⟩, Or.inr h3⟩
  have hvD : v ∉ D := fun h' => g.bD (hv.mem.2 h')
  have hd : b⁻¹ * v ∈ D := hv
  rw [g.ib] at hd
  have hv' : v = b * (b * v) := by rw [← mul_assoc, g.b2, one_mul]
  by_cases hb : v * b ∈ D
  · have h3 := g.one_b _ hd (by rwa [← hv'])
    obtain ⟨u, hu, hu'⟩ := g.zx' b h3
    rw [← hv'] at hu'
    rcases hy with rfl | rfl
    · refine g.sa_mem hu (h2.trans ?_)
      rw [hu', mul_assoc]; exact g.bt_co u
    · exact absurd (h2.mem.2 hb) (g.sja_D j)
  · have ha : v * a ∈ D := by
      by_contra ha; exact hF ⟨hvD, ha, hb⟩
    have h3 := g.one_b _ (D.mul_mem hd g.tD) (by
      have e : b * (b * v * t) * b = v * a * t := by
        calc _ = b * (b * v) * (t * b) := by simp only [mul_assoc]
          _ = v * (a * t) := by rw [← hv', g.tb', g.at']
          _ = _ := by rw [mul_assoc]
      rw [e]; exact D.mul_mem ha g.tD)
    obtain ⟨u, hu, hu'⟩ := g.zx' b h3
    have e : v = u * (a * b) := by
      calc v = b * (b * v) * (t * t) := by rw [g.t2, mul_one, ← hv']
        _ = b * (b * v * t) * t := by simp only [mul_assoc]
        _ = _ := by rw [hu', mul_assoc, g.bt']
    rcases hy with rfl | rfl
    · exact absurd (h2.mem.2 ha) (g.sja_D j)
    · refine g.sa_mem hu ?_
      have e2 : v * y = u * a := by rw [e, ← mul_assoc, g.bb]
      rw [← e2]; exact h2

lemma χab (x : G) : χ (x * (a * b)) = χ x := by
  have h : ∀ u : ZMod 2, u + (1 + 1) = u := by decide
  rw [g.χm, g.χm, g.χa, g.χb, h]

lemma χba (x : G) : χ (x * (b * a)) = χ x := g.swap.χab x

lemma co_left_iff {x y w : G} : Co D y (x⁻¹ * w) ↔ Co D (x * y) w :=
  ⟨fun h => by have := h.left x; rwa [mul_inv_cancel_left] at this,
    fun h => by have := h.left x⁻¹; rwa [inv_mul_cancel_left] at this⟩

lemma co_t (x : G) : Co D x (x * t) := Co.of_mem x g.tD

lemma ring_core (h : ¬ RSe D a b s) {v : G} (hF : Fre D a b v) (h0 : χ v = 0) (h1 : IsR D a s v)
    (h2 : IsR D a s (v * a)) : False := by
  obtain ⟨j, hj⟩ := h1
  obtain ⟨k, hk⟩ := h2
  have hx : Co D (s ^ j * (b * a)) v := (g.bt_co _).trans hj
  obtain ⟨i, hi⟩ := g.dih0 hx (by rw [g.χm, g.χi, g.χba, g.χsj, h0, add_zero])
  have e : v = s ^ j * (b * a) * s ^ i := by rw [← hi, mul_inv_cancel_left]
  have e1 : s ^ j * (b * a) * b = s ^ j * t := by rw [mul_assoc, g.tb]
  have h3 := g.tri0 h (v := (s ^ j * (b * a))⁻¹ * s ^ k) (y := a) (j := i)
    (g.co_left_iff.2 (by
      rw [e1]; exact (Co.one_iff.2 (D.mul_mem (g.sjD j) g.tD)).trans (Co.one_iff.2 (g.sjD k)).symm))
    (Or.inl rfl) (by
      rw [mul_assoc]
      refine g.co_left_iff.2 ?_
      rw [← mul_assoc, ← e]; exact hk.symm)
  obtain ⟨u, hu, hu'⟩ := g.zx' (s ^ j * (b * a)) h3
  refine hF.2.2 ?_
  rw [e, hu', mul_assoc, e1]
  exact D.mul_mem (g.ND hu) (D.mul_mem (g.sjD j) g.tD)

/-- The other two points of a free hexagon at `s^j a D` are not of this kind. -/
lemma ring_RR (h : ¬ RSe D a b s) {v y : G} (hF : Fre D a b v) (h1 : IsR D a s v)
    (hy : y = a ∨ y = b) : ¬ IsR D a s (v * y) := by
  intro h2
  have hc : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hc (χ v) with h0 | h0 <;> rcases hy with rfl | rfl
  · exact g.ring_core h hF h0 h1 h2
  · refine g.ring_core h (v := v * a * y) (g.fre_b (g.fre_a hF)) (by rw [mul_assoc, g.χab, h0]) ?_ ?_
    · rw [mul_assoc]; exact (g.isR_co (g.at_co v)).2 h2
    · rw [mul_assoc, mul_assoc, ← mul_assoc a, g.ta]; exact (g.isR_co (g.co_t v)).1 h1
  · exact g.ring_core h (g.fre_a hF) (by rw [g.χm, h0, g.χa]; decide) h2 (by rwa [g.aa])
  · refine g.ring_core h (g.fre_t hF) (by rw [g.χm, h0, g.χt]; decide)
      ((g.isR_co (g.co_t v)).1 h1) ?_
    rw [mul_assoc, g.ta']; exact (g.isR_co (g.at_co v)).2 h2

/-- Every vertex has a vertex of the other side on the same point and the same hexagon. -/
lemma even_rep (v : G) {y : G} (hy : y = a ∨ y = b) : ∃ w y', χ w = 0 ∧ Co D v w ∧ (y' = a ∨ y' = b) ∧
    Co D (v * y) (w * y') ∧ (Fre D a b v → Fre D a b w) := by
  have hc : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hc (χ v) with h0 | h0
  · exact ⟨v, y, h0, Co.refl v, hy, Co.refl _, id⟩
  · rcases hy with rfl | rfl
    · refine ⟨v * t, b, by rw [g.χm, h0, g.χt]; decide, g.co_t v, Or.inr rfl, ?_, g.fre_t⟩
      rw [mul_assoc, g.tb']; exact (g.bt_co v).symm
    · refine ⟨v * t, a, by rw [g.χm, h0, g.χt]; decide, g.co_t v, Or.inl rfl, ?_, g.fre_t⟩
      rw [mul_assoc, g.ta']; exact (g.at_co v).symm

lemma ring_core' (h : ¬ RSe D a b s) {v v' : G} (hF : Fre D a b v) (hF' : Fre D a b v') (h0 : χ v = 0)
    (h0' : χ v' = 0) {j : ℤ} (hv : Co D (s ^ j * a) v) (hv' : Co D (s ^ j * b) v') {y y' : G}
    (hy : y = a ∨ y = b) (hy' : y' = a ∨ y' = b) : ¬ Co D (v * y) (v' * y') := by
  intro hq
  have hyy' : y' * y' = 1 := by rcases hy' with rfl | rfl; exacts [g.a2, g.b2]
  have e1 : s ^ j * (b * a) * b = s ^ j * t := by rw [mul_assoc, g.tb]
  rcases hy with rfl | rfl
  swap
  · -- `q → R → S`
    have hx : Co D (s ^ j * (y * a)) v := (g.bt_co _).trans hv
    obtain ⟨i, hi⟩ := g.dih0 hx (by rw [g.χm, g.χi, g.χba, g.χsj, h0, add_zero])
    have e : v = s ^ j * (y * a) * s ^ i := by rw [← hi, mul_inv_cancel_left]
    have h3 := g.tri0 h (v := v⁻¹ * (v' * y')) (y := y') (j := -i) (g.co_left_iff.2 hq) hy' (by
      rw [mul_assoc, mul_assoc v', hyy', mul_one]
      refine g.co_left_iff.2 ?_
      have e2 : v * (s ^ (-i) * a) = s ^ j * y := by
        calc _ = s ^ j * (y * a) * (s ^ i * s ^ (-i)) * a := by rw [e]; simp only [mul_assoc]
          _ = s ^ j * y * (a * a) := by rw [← zpow_add, add_neg_cancel, zpow_zero, mul_one]; simp only [mul_assoc]
          _ = _ := by rw [g.a2, mul_one]
      rw [e2]; exact hv')
    rw [zpow_neg, Subgroup.inv_mem_iff] at h3
    obtain ⟨u, hu, hu'⟩ := g.zx' (s ^ j * (y * a)) h3
    refine hF.2.2 ?_
    rw [e, hu', mul_assoc, e1]
    exact D.mul_mem (g.ND hu) (D.mul_mem (g.sjD j) g.tD)
  rcases hy' with rfl | rfl
  · -- `R → S → q`
    have hx : Co D (s ^ j * (y' * b)) v' := (g.at_co _).trans hv'
    obtain ⟨i, hi⟩ := g.dih0 hx (by rw [g.χm, g.χi, g.χab, g.χsj, h0', add_zero])
    have e : v' = s ^ j * (y' * b) * s ^ i := by rw [← hi, mul_inv_cancel_left]
    have h3 := g.tri0 h (v := (s ^ j * (y' * b))⁻¹ * v) (y := y') (j := i) (g.co_left_iff.2 (by
        rw [← mul_assoc, g.bb]; exact hv)) (Or.inl rfl) (by
      rw [mul_assoc]
      refine g.co_left_iff.2 ?_
      rw [← mul_assoc, ← e]; exact hq.symm)
    obtain ⟨u, hu, hu'⟩ := g.zx' (s ^ j * (y' * b)) h3
    refine hF'.2.1 ?_
    rw [e, hu', mul_assoc, mul_assoc (s ^ j), g.ta]
    exact D.mul_mem (g.ND hu) (D.mul_mem (g.sjD j) g.tD)
  · -- `R → q → S`
    have hx : Co D (v * (y' * y)) (v' * (y * y')) := ((g.bt_co v).trans hq).trans (g.at_co v').symm
    obtain ⟨i, hi⟩ := g.dih0 hx (by rw [g.χm, g.χi, g.χba, g.χab, h0, h0', add_zero])
    have e : v' * (y * y') = v * (y' * y) * s ^ i := by rw [← hi, mul_inv_cancel_left]
    have h3 := g.tri0 h (v := (v * (y' * y))⁻¹ * (s ^ j * y)) (y := y') (j := i) (g.co_left_iff.2 (by
        rw [mul_assoc v, g.tb]; exact (g.co_t v).symm.trans hv.symm)) (Or.inr rfl) (by
      rw [mul_assoc]
      refine g.co_left_iff.2 ?_
      rw [← mul_assoc, ← e, mul_assoc v', g.ta]
      refine ((g.co_t v').symm.trans hv'.symm).trans ?_
      rw [mul_assoc]; exact (g.at_co _).symm)
    obtain ⟨u, hu, hu'⟩ := g.zx' (v * (y' * y)) h3
    rw [hu'] at e
    have e2 : v' = u * (v * (y * y')) := by
      calc v' = v' * (y * y') * (y' * y) := by
            rw [mul_assoc, show y * y' * (y' * y) = y * (y' * y') * y by simp only [mul_assoc], g.b2,
              mul_one, g.a2, mul_one]
        _ = u * v * (y' * y * y' * y) := by rw [e]; simp only [mul_assoc]
        _ = _ := by rw [g.tb, g.ta', mul_assoc]
    obtain ⟨k, rfl⟩ := g.Ns hu
    refine h ⟨v, hF, ⟨j, hv⟩, Or.inr ?_⟩
    rw [← g.swap.isR_co (g.at_co v), ← g.swap.isR_left k, ← e2]
    exact ⟨j, hv'⟩

/-- A point outside is on a common hexagon with at most one of `s^j a D`, `s^j b D`. -/
lemma ring_RS (h : ¬ RSe D a b s) {v v' : G} (hF : Fre D a b v) (hF' : Fre D a b v')
    {j : ℤ} (hv : Co D (s ^ j * a) v) (hv' : Co D (s ^ j * b) v') {y y' : G}
    (hy : y = a ∨ y = b) (hy' : y' = a ∨ y' = b) : ¬ Co D (v * y) (v' * y') := by
  intro hq
  obtain ⟨w, y1, h1, h2, h3, h4, h5⟩ := g.even_rep v hy
  obtain ⟨w', y1', h1', h2', h3', h4', h5'⟩ := g.even_rep v' hy'
  exact g.ring_core' h (h5 hF) (h5' hF') h1 h1' (hv.trans h2) (hv'.trans h2') h3 h3'
    ((h4.symm.trans hq).trans h4')

end Geo

end Straight
