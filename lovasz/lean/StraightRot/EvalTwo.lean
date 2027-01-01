import StraightRot.CaseTwo

/-! The case without rings of three hexagons: with the chosen hexagons switched, every function that is
multiplied by `κ ≠ 1` under the overlap is zero (`STRAIGHT_OVERLAP.md`, section 4). -/

namespace Straight

universe u

open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G] {F : Type*} [Field F]

/-- The free hexagons that are not switched: those off the translates of the chosen hexagons. -/
def Off (N : Subgroup G) (a b t : G) {m : ℕ} (w : Fin m → G) (x : G) : Prop := ∀ j, ¬ HexN N a b t (w j) x

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

lemma off_swap {w : Fin m → G} {x : G} :
    Off (Subgroup.zpowers z) b a t w x ↔ Off (Subgroup.zpowers z) a b t w x :=
  forall_congr' fun _ => not_congr ⟨g.swap.hexN_swap, g.hexN_swap⟩

variable {w : Fin m → G} (W : Pick D a b s m w) (h : ¬ RSe D a b s)
include W

lemma pick_fre (j : Fin m) : Fre D a b (w j) := by
  obtain ⟨i, h0, h1, h2 | h2⟩ := W.pos j
  · rw [h2]; exact g.fre_nat _ h0 h1
  · rw [h2]; exact g.fre_swap.2 (g.swap.fre_nat _ h0 h1)

lemma pick_χ (j : Fin m) : χ (w j) = 1 := by
  obtain ⟨i, _, _, h2 | h2⟩ := W.pos j <;>
  rw [h2, g.χm, g.χm, g.χsj, ← zpow_natCast, g.χsj]
  · rw [g.χa]; decide
  · rw [g.χb]; decide

lemma pick_isR (j : Fin m) : IsR D a s (w j) ∨ IsR D b s (w j) := by
  obtain ⟨i, h0, h1, h2 | h2⟩ := W.pos j
  · exact Or.inl ⟨_, g.isR_self _ _ i h2⟩
  · exact Or.inr ⟨_, g.swap.isR_self _ _ i h2⟩

include h

/-- On `s^j a D` only the chosen hexagon is switched, and none if the chosen one is at `s^j b D`. -/
lemma off_near {j : Fin m} {i : ℕ} (h1 : i < m)
    (h2 : w j ≠ s ^ ((j : ℕ) : ℤ) * a * s ^ i)
    (h3 : ∀ i₁ : ℕ, i₁ < m → w j = s ^ ((j : ℕ) : ℤ) * a * s ^ i₁ → i ≠ i₁) :
    Off (Subgroup.zpowers z) a b t w (s ^ ((j : ℕ) : ℤ) * a * s ^ i) := by
  intro j' hx
  have hp : IsR D a s (s ^ ((j : ℕ) : ℤ) * a * s ^ i) := ⟨_, g.isR_self _ _ i rfl⟩
  have hout : ∀ y, y = a ∨ y = b → ¬ Co D (w j' * y) (s ^ ((j : ℕ) : ℤ) * a * s ^ i) := fun y hy hc =>
    (g.outer h (g.pick_fre W j') (g.pick_isR W j') hy).1 ((g.isR_co hc).2 hp)
  have hc := ((g.hexN_co hx).resolve_right fun h' =>
    h'.elim (hout a (Or.inl rfl)) (hout b (Or.inr rfl)))
  obtain ⟨i₁, h4, h5, h6 | h6⟩ := W.pos j'
  · have h7 : (j' : ℕ) = j := dvd_small j'.2 j.2
      (g.sa_co (((g.isR_self _ _ i₁ h6).trans hc).trans (g.isR_self _ _ i rfl).symm))
    obtain rfl : j' = j := Fin.ext h7
    obtain ⟨u, hu, hu'⟩ := g.hexN_same (y := 1) (Or.inl rfl) hx (by rw [mul_one]; exact hc)
      (by rw [mul_one, g.pick_χ W, g.χm, g.χm, g.χsj, g.χa, ← zpow_natCast, g.χsj]; decide)
    rw [mul_one, h6] at hu'
    exact h3 i₁ h5 h6 (dvd_small h5 h1 (g.pos_eq hu hu')).symm
  · exact g.not_RS hp ((g.swap.isR_co hc).1 ⟨_, g.swap.isR_self _ _ i₁ h6⟩)

/-- On the other two points of a chosen hexagon, only this hexagon is switched. -/
lemma off_outer (j : Fin m) {y : G} (hy : y = a ∨ y = b) {i : ℕ} (h0 : 0 < i) (h1 : i < m) :
    Fre D a b (w j * y * s ^ i) ∧ Off (Subgroup.zpowers z) a b t w (w j * y * s ^ i) := by
  have hF := g.pick_fre W j
  have ho := g.outer h hF (g.pick_isR W j) hy
  have hc : Co D (w j * y) (w j * y * s ^ i) := Co.of_mem _ (D.pow_mem g.sD i)
  constructor
  · refine g.fre_of (fun h' => ?_) (fun h' => ho.1 ((g.isR_co hc).2 h'))
      fun h' => ho.2 ((g.swap.isR_co hc).2 h')
    have h2 := hc.mem.2 h'
    rcases hy with rfl | rfl
    exacts [hF.2.1 h2, hF.2.2 h2]
  · intro j' hx
    have key : ∀ y', y' = a ∨ y' = b → ¬ Co D (w j' * y') (w j * y * s ^ i) := by
      intro y' hy' hc'
      have hj : j' = j := by
        by_contra hne
        exact W.dis _ _ hne y' y hy' hy (hc'.trans hc.symm)
      subst hj
      have hyy : y' = y := by
        have h2 := hc'.trans hc.symm
        rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
        · rfl
        · exact absurd h2.symm (g.ne_ab _)
        · exact absurd h2 (g.ne_ab _)
        · rfl
      subst hyy
      obtain ⟨u, hu, hu'⟩ := g.hexN_same (Or.inr hy) hx hc (by
        rw [g.χm _ (s ^ i), ← zpow_natCast, g.χsj, add_zero])
      have h3 := g.pos_eq (i := i) (j := 0) hu (by rw [pow_zero, mul_one]; exact hu')
      exact absurd (dvd_small (by omega) h1 h3) (by omega)
    rcases g.hexN_co hx with h2 | h2 | h2
    · rcases g.pick_isR W j' with h3 | h3
      · exact ho.1 ((g.isR_co (h2.trans hc.symm)).1 h3)
      · exact ho.2 ((g.swap.isR_co (h2.trans hc.symm)).1 h3)
    · exact key a (Or.inl rfl) h2
    · exact key b (Or.inr rfl) h2

end Geo

namespace FO
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} {κ : F} {f : G → F} {w : Fin m → G}

/-- Once around the two outer points of a switched hexagon. -/
lemma round (S : FO D a b c t z (Off (Subgroup.zpowers z) a b t w) κ f) (g : Geo a b c t s z m D χ)
    (hκ : κ ≠ 0) (W : Pick D a b s m w) (h : ¬ RSe D a b s) (j : Fin m) :
    (∀ y, y = a ∨ y = b → f (w j * y * t) = κ * f (w j * y)) := by
  intro y hy
  have h1 := S.run0 g hκ (x := w j * y) fun i h0 h1 => g.off_outer W h j hy h0 h1
  rw [← h1, S.z0 g hκ]
  rw [g.χm, g.pick_χ W, g.χy hy]; decide

/-- If the state of a hexagon joins `x` to `x a`, and both outer points are passed once. -/
lemma six (g : Geo a b c t s z m D χ)
    {v : G} (h0 : f (v * a) = f v ∧ f (v * b * a) = f (v * b) ∧ f (v * t * a) = f (v * t))
    (h1 : f (v * a * t) = κ * f (v * a)) (h2 : f (v * b * t) = κ * f (v * b)) :
    f (v * t) = κ * κ * f v ∧ f (v * b) = κ * f v ∧ f (v * b * t) = κ * κ * f v := by
  have e1 : v * a * t = v * b * a := by rw [mul_assoc, g.at', mul_assoc]
  have e2 : v * b * t = v * t * a := by rw [mul_assoc, g.bt', mul_assoc, g.ta']
  rw [e1, h0.2.1, h0.1] at h1
  have h3 : f (v * b * t) = κ * κ * f v := by rw [h2, h1, mul_assoc]
  refine ⟨?_, h1, h3⟩
  rw [e2, h0.2.2] at h3
  exact h3

/-- **No rings of three hexagons.** If the chosen hexagons are in the state that joins `x` to `x e`, where
`e` is `a` or `b`, a function with `κ² ≠ 1` is zero. -/
theorem case_two (S : FO D a b c t z (Off (Subgroup.zpowers z) a b t w) κ f)
    (g : Geo a b c t s z m D χ) (hκ : κ ≠ 0) (hκ1 : κ ≠ 1) (hκ2 : κ * κ ≠ 1) (W : Pick D a b s m w)
    (h : ¬ RSe D a b s) {e : G} (he : e = a ∨ e = b)
    (h0 : ∀ x, Fre D a b x → ¬ Off (Subgroup.zpowers z) a b t w x → f (x * e) = f x) (x : G) :
    f x = 0 := by
  -- the values on the six vertices
  have sixv : ∀ j, f (w j * t) = κ * κ * f (w j) ∧ (f (w j) = 0 → ∀ y, (y = 1 ∨ y = a ∨ y = b) →
      f (w j * y) = 0 ∧ f (w j * y * t) = 0) := by
    intro j
    have hF := g.pick_fre W j
    have hr := S.round g hκ W h j
    have hst : ∀ v, HexN (Subgroup.zpowers z) a b t (w j) v → f (v * e) = f v := fun v hv =>
      h0 v (g.hexN_fre (fun u hu => g.ND hu) hF hv) fun h' => h' j hv
    have v1 : HexN (Subgroup.zpowers z) a b t (w j) (w j) := g.hexN_self _
    have vt : HexN (Subgroup.zpowers z) a b t (w j) (w j * t) :=
      ⟨1, Subgroup.one_mem _, 1, Or.inl rfl, Or.inr (by simp)⟩
    rcases he with rfl | rfl
    · have h1 := hst _ v1
      obtain ⟨k1, k2, k3⟩ := six g ⟨h1, hst _ (g.hexN_b v1), hst _ vt⟩
        (hr _ (Or.inl rfl)) (hr _ (Or.inr rfl))
      refine ⟨k1, fun h2 y hy => ?_⟩
      rcases hy with rfl | rfl | rfl
      · rw [mul_one]; exact ⟨h2, by rw [k1, h2, mul_zero]⟩
      · have h3 := h1.trans h2; exact ⟨h3, by rw [hr _ (Or.inl rfl), h3, mul_zero]⟩
      · have h3 : f (w j * y) = 0 := by rw [k2, h2, mul_zero]
        exact ⟨h3, by rw [hr _ (Or.inr rfl), h3, mul_zero]⟩
    · have h1 := hst _ v1
      obtain ⟨k1, k2, k3⟩ := six g.swap ⟨h1, hst _ (g.hexN_a v1), hst _ vt⟩
        (hr _ (Or.inr rfl)) (hr _ (Or.inl rfl))
      refine ⟨k1, fun h2 y hy => ?_⟩
      rcases hy with rfl | rfl | rfl
      · rw [mul_one]; exact ⟨h2, by rw [k1, h2, mul_zero]⟩
      · have h3 : f (w j * y) = 0 := by rw [k2, h2, mul_zero]
        exact ⟨h3, by rw [hr _ (Or.inl rfl), h3, mul_zero]⟩
      · have h3 := h1.trans h2; exact ⟨h3, by rw [hr _ (Or.inr rfl), h3, mul_zero]⟩
  -- the merged circle
  have hz : ∀ v : F, κ * κ * v = v → v = 0 := fun v hv => by
    by_contra hne
    exact hκ2 (mul_right_cancel₀ hne (hv.trans (one_mul v).symm))
  have near : ∀ j : Fin m, f (w j) = 0 ∧ f (s ^ ((j : ℕ) : ℤ) * a) = 0 ∧
      f (s ^ ((j : ℕ) : ℤ) * (b * a)) = 0 := by
    intro j
    obtain ⟨i₁, hi0, hi1, hw | hw⟩ := W.pos j
    · have hne : ∀ i₂ : ℕ, w j ≠ s ^ ((j : ℕ) : ℤ) * b * s ^ i₂ := fun i₂ h' =>
        g.not_RS ⟨_, g.isR_self _ _ i₁ hw⟩ ⟨_, g.swap.isR_self _ _ i₂ h'⟩
      have heq : ∀ i₂ : ℕ, i₂ < m → w j = s ^ ((j : ℕ) : ℤ) * a * s ^ i₂ → i₂ = i₁ := fun i₂ h5 h6 => by
        rw [hw] at h6
        exact (dvd_small hi1 h5 (g.pos_eq (x := s ^ ((j : ℕ) : ℤ) * a) (u := 1)
          (Subgroup.one_mem _) (by rw [one_mul]; exact h6.symm))).symm
      obtain ⟨k1, k2, k3⟩ := S.merged g hκ (j := ((j : ℕ) : ℤ)) hi0 hi1
        (fun i _ h2 h3 => g.off_near W h h2 (fun h4 => h3 (heq i h2 h4))
          fun i₂ h5 h6 h7 => h3 (h7.trans (heq i₂ h5 h6)))
        (fun i _ h2 => g.off_swap.1 (g.swap.off_near W.swap (fun h' => h (g.swap.rse_swap h')) h2
          (hne i) fun i₂ _ h6 => absurd h6 (hne i₂)))
      have h4 := (sixv j).1
      rw [hw, k2, k1, k3] at h4
      have h5 : κ⁻¹ * f (s ^ ((j : ℕ) : ℤ) * a) = 0 := hz _ h4.symm
      have h6 := k3.trans h5
      refine ⟨by rw [hw, k1]; exact h6, ?_, h6⟩
      exact (mul_eq_zero.1 h5).resolve_left (inv_ne_zero hκ)
    · have S' : FO D b a c t z (Off (Subgroup.zpowers z) b a t w) κ f := by
        have := S.swap
        have e1 : Off (Subgroup.zpowers z) a b t w = Off (Subgroup.zpowers z) b a t w :=
          funext fun x => propext (g.off_swap).symm
        rwa [e1] at this
      have hs : ¬ RSe D b a s := fun h' => h (g.swap.rse_swap h')
      have hne : ∀ i₂ : ℕ, w j ≠ s ^ ((j : ℕ) : ℤ) * a * s ^ i₂ := fun i₂ h' =>
        g.not_RS ⟨_, g.isR_self _ _ i₂ h'⟩ ⟨_, g.swap.isR_self _ _ i₁ hw⟩
      have heq : ∀ i₂ : ℕ, i₂ < m → w j = s ^ ((j : ℕ) : ℤ) * b * s ^ i₂ → i₂ = i₁ := fun i₂ h5 h6 => by
        rw [hw] at h6
        exact (dvd_small hi1 h5 (g.pos_eq (x := s ^ ((j : ℕ) : ℤ) * b) (u := 1)
          (Subgroup.one_mem _) (by rw [one_mul]; exact h6.symm))).symm
      obtain ⟨k1, k2, k3⟩ := S'.merged g.swap hκ (j := ((j : ℕ) : ℤ)) hi0 hi1
        (fun i _ h2 h3 => g.swap.off_near W.swap hs h2 (fun h4 => h3 (heq i h2 h4))
          fun i₂ h5 h6 h7 => h3 (h7.trans (heq i₂ h5 h6)))
        (fun i _ h2 => g.off_swap.2 (g.off_near W h h2 (hne i) fun i₂ _ h6 => absurd h6 (hne i₂)))
      have h4 := (sixv j).1
      rw [hw, k2, k1, k3] at h4
      have h5 : κ⁻¹ * f (s ^ ((j : ℕ) : ℤ) * b) = 0 := hz _ h4.symm
      have h6 := k3.trans h5
      refine ⟨by rw [hw, k1]; exact h6, ?_, ?_⟩
      · rw [S.E _ (g.sjD _)]
        exact (mul_eq_zero.1 h5).resolve_left (inv_ne_zero hκ)
      · rw [← S.Et g hκ]; exact h6
  refine S.vanish g hκ hκ1 (fun x _ hx => ?_) (fun j => ?_) x
  · unfold Off at hx
    obtain ⟨j, hj⟩ := not_forall.1 hx
    obtain ⟨u, hu, y, hy, hv⟩ := not_not.1 hj
    obtain ⟨k, _, hk⟩ := S.zn g hκ hu
    obtain ⟨k1, k2⟩ := (sixv j).2 (near j).1 y hy
    rcases hv with rfl | rfl
    · rw [mul_assoc, hk, k1, mul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (w j), hk, k2, mul_zero]
  · have hm : (0 : ℤ) < m := by exact_mod_cast g.m0
    obtain ⟨r, hr⟩ : ∃ r : ℕ, j % m = r := ⟨(j % m).toNat, by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]⟩
    have hrm : r < m := by
      have := Int.emod_lt_of_pos j hm
      rw [hr] at this; exact_mod_cast this
    have e1 : s ^ j = z ^ (j / m) * s ^ (r : ℤ) := by
      rw [← g.hz, ← zpow_natCast s m, ← zpow_mul, ← zpow_add, ← hr, Int.mul_ediv_add_emod]
    obtain ⟨k, _, hk⟩ := S.zn g hκ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) (j / m))
    obtain ⟨_, n1, n2⟩ := near ⟨r, hrm⟩
    constructor
    · rw [e1, mul_assoc, hk, n1, mul_zero]
    · rw [e1, mul_assoc, hk, n2, mul_zero]

end FO

end Straight
