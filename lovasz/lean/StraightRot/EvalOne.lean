import StraightRot.CaseOne

/-! The case with a ring of three hexagons: with the translates of one hexagon by the powers of `s` switched
in one of two ways, every function that is multiplied by `ν` under `s`, `ν^m ≠ 1`, is zero
(`STRAIGHT_OVERLAP.md`, section 5). -/

namespace Straight

universe u

open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G] {F : Type*} [Field F]

/-- The free hexagons off the translates of the hexagon of `o` by the powers of `s`. -/
def OffS (a b t s o x : G) : Prop := ¬ HexN (Subgroup.zpowers s) a b t o x

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

/-- The powers of `s` that a third point turns into powers of `s` are the multiples of one `d`, and `d`
divides `m`. -/
lemma turn (x : G) : ∃ d : ℕ, 0 < d ∧ ∃ e : ℤ, x * s ^ d = s ^ e * x ∧
    (∀ i : ℕ, 0 < i → i < d → ¬ ∃ e' : ℤ, x * s ^ i = s ^ e' * x) ∧
    ∃ q : ℤ, s ^ (e * q) = z ∨ s ^ (e * q) = z⁻¹ := by
  have hm : ∃ e' : ℤ, x * s ^ m = s ^ e' * x ∧ (s ^ e' = z ∨ s ^ e' = z⁻¹) := by
    have h2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
    rcases h2 (χ x) with h | h
    · refine ⟨m, ?_, Or.inl ?_⟩ <;> rw [zpow_natCast, g.hz]
      exact g.ze x h
    · refine ⟨-m, ?_, Or.inr ?_⟩ <;> rw [zpow_neg, zpow_natCast, g.hz]
      exact g.zo x h
  have H : ∃ d : ℕ, 0 < d ∧ ∃ e : ℤ, x * s ^ d = s ^ e * x := by
    obtain ⟨e', h1, _⟩ := hm
    exact ⟨m, g.m0, e', h1⟩
  obtain ⟨hd, e, he⟩ := Nat.find_spec H
  have hmin : ∀ i : ℕ, 0 < i → i < Nat.find H → ¬ ∃ e' : ℤ, x * s ^ i = s ^ e' * x := fun i h1 h2 h3 =>
    Nat.find_min H h2 ⟨h1, h3⟩
  refine ⟨Nat.find H, hd, e, he, hmin, ?_⟩
  generalize Nat.find H = d at hd he hmin
  have hpow : ∀ q : ℕ, x * s ^ (d * q) = s ^ (e * q) * x := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, mul_assoc, he, ← mul_assoc, ← zpow_add]
      congr 2; push_cast; ring
  obtain ⟨e', h1, h2⟩ := hm
  have h3 : x * s ^ (m % d) = s ^ (e' - e * (m / d : ℕ)) * x := by
    have h4 : x * s ^ m = s ^ (e * (m / d : ℕ)) * (x * s ^ (m % d)) := by
      rw [← mul_assoc, ← hpow, mul_assoc, ← pow_add, Nat.div_add_mod]
    rw [h1] at h4
    rw [sub_eq_neg_add, zpow_add, mul_assoc, h4, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have h5 : m % d = 0 := by
    by_contra h6
    exact hmin _ (Nat.pos_of_ne_zero h6) (Nat.mod_lt _ hd) ⟨_, h3⟩
  refine ⟨(m / d : ℕ), ?_⟩
  rw [h5, pow_zero, mul_one] at h3
  have h6 : s ^ (e' - e * (m / d : ℕ)) = 1 := by
    have := h3.symm
    rwa [mul_eq_right] at this
  rw [zpow_sub, mul_inv_eq_one] at h6
  rwa [← h6]

end Geo

namespace FO
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} {κ : F} {f : G → F}
  {o y y' : G} {i₁ : ℕ} {j : ℤ}

/-- The values on the six vertices of the switched hexagon, from the strands at `a D` and `b D`. -/
lemma rg_val (S : FO D a b c t z (OffS a b t s o) κ f) (g : Geo a b c t s z m D χ) (hκ : κ ≠ 0)
    (R : Rg a b t s m o y y' i₁ j) {ν : F} (hν : ∀ (k : ℤ) x, f (s ^ k * x) = ν ^ k * f x) :
    f o = f (b * a) ∧ f (o * t) = κ⁻¹ * f a ∧ f (o * y * t) = ν ^ (j + m) * f o ∧
      f (o * y) = ν ^ (j + m) * f (o * t) := by
  have hF : ∀ i : ℕ, 0 < i → i < m → Fre D a b (a * s ^ i) := fun i h1 h2 => by
    have := g.fre_nat 0 h1 h2
    rwa [zpow_zero, one_mul] at this
  have hF' : ∀ i : ℕ, 0 < i → i < m → Fre D a b (b * s ^ i) := fun i h1 h2 => by
    have := g.swap.fre_nat 0 h1 h2
    rw [zpow_zero, one_mul] at this
    exact g.fre_swap.2 this
  have h0 := R.h0
  have h1 := R.h1
  obtain ⟨k1, k2⟩ := S.run1 g hκ h0 h1 fun i h2 h3 h4 =>
    ⟨hF i h2 h3, fun h5 => h4 (g.rg_one R h3 h5)⟩
  obtain ⟨k3, k4⟩ := S.run1 g hκ (x := b) (i₁ := m - i₁) (by omega) (by omega) fun i h2 h3 h4 =>
    ⟨hF' i h2 h3, fun h5 => h4 (g.rg_two R h3 h5)⟩
  rw [g.at', ← R.e0] at k1
  rw [S.z1 g hκ g.χa, ← R.e0] at k2
  rw [g.bt'] at k3
  rw [S.z1 g hκ g.χb] at k4
  have E1 : f a = f b := by have := S.E 1 D.one_mem; rwa [one_mul, one_mul] at this
  have E2 : f (a * b) = f (b * a) := by
    have := S.Et g hκ 0; rwa [zpow_zero, one_mul, one_mul] at this
  have k5 : f (o * y * t) = ν ^ (j + m) * f o := by rw [g.rg_second R, hν, k3, E2, k1]
  refine ⟨k1, k2.symm, k5, ?_⟩
  have e : o * y = s ^ (j + m) * (b * s ^ (m - i₁) * t) := by
    rw [← mul_assoc, ← g.rg_second R, mul_assoc _ t t, g.t2, mul_one]
  rw [e, hν, ← k4, ← E1, k2]

/-- **A ring of three hexagons.** One of the two states that join neighbours on the hexagon of `o` and on its
translates by the powers of `s` leaves only zero among the functions that are multiplied by `ν` under `s`. -/
theorem case_one [CharP F 2] (g : Geo a b c t s z m D χ) (R : Rg a b t s m o y y' i₁ j) {ν : F}
    (hκ : κ ≠ 0) (hκ1 : κ ≠ 1) (hνκ : ν ^ m = κ) :
    ∃ y₀, (y₀ = a ∨ y₀ = b) ∧ ∀ f : G → F, FO D a b c t z (OffS a b t s o) κ f →
      (∀ x, f (s * x) = ν * f x) →
      (∀ x, Fre D a b x → ¬ OffS a b t s o x → f (x * y₀) = f x) → ∀ x, f x = 0 := by
  have hν0 : ν ≠ 0 := fun h => hκ (by rw [← hνκ, h, zero_pow g.m0.ne'])
  obtain ⟨d, hd, e, he, hmin, q, hq⟩ := g.turn (o * y')
  -- the three numbers
  have hnu : ∀ f : G → F, (∀ x, f (s * x) = ν * f x) → ∀ (k : ℤ) x, f (s ^ k * x) = ν ^ k * f x := by
    intro f hf k
    have hi : ∀ x, f (s⁻¹ * x) = ν⁻¹ * f x := fun x => by
      have := hf (s⁻¹ * x)
      rw [mul_inv_cancel_left] at this
      rw [this, inv_mul_cancel_left₀ hν0]
    induction k with
    | zero => intro x; simp
    | succ n ih => intro x; rw [zpow_add_one, mul_assoc, ih, hf, zpow_add_one₀ hν0, mul_assoc]
    | pred n ih => intro x; rw [zpow_sub_one, mul_assoc, ih, hi, zpow_sub_one₀ hν0, mul_assoc]
  have hω : ∀ f : G → F, FO D a b c t z (OffS a b t s o) κ f → (∀ x, f (s * x) = ν * f x) →
      ∀ x, f x ≠ 0 → ν ^ e ≠ 1 := by
    intro f S hf x hx h1
    have h2 := hnu f hf (e * q) x
    rw [zpow_mul ν, h1, one_zpow, one_mul] at h2
    rcases hq with hq | hq
    · rw [hq, S.zz] at h2
      exact hκ1 (mul_right_cancel₀ hx (h2.trans (one_mul _).symm))
    · rw [hq, S.zi g hκ] at h2
      exact hκ1 (inv_eq_one.1 (mul_right_cancel₀ hx (h2.trans (one_mul _).symm)))
  have hωf : ∀ f : G → F, FO D a b c t z (OffS a b t s o) κ f → (∀ x, f (s * x) = ν * f x) →
      f (o * y' * t) = ν ^ e * f (o * y') := by
    intro f S hf
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    have h1 := S.strand g (x := o * y') (n := n) fun i h2 h3 =>
      ⟨g.rg_fre_third R i, fun h4 => hmin i h2 (by omega) (g.rg_three R h4)⟩
    rw [← h1, he, hnu f hf]
  -- zero on the hexagon is zero everywhere
  have fin : ∀ f : G → F, FO D a b c t z (OffS a b t s o) κ f → (∀ x, f (s * x) = ν * f x) →
      (∀ w, (w = 1 ∨ w = y ∨ w = y') → f (o * w) = 0 ∧ f (o * w * t) = 0) → ∀ x, f x = 0 := by
    intro f S hf h1
    have hk := hnu f hf
    obtain ⟨k1, k2, _, _⟩ := S.rg_val g hκ R hk
    obtain ⟨h2, h3⟩ := h1 1 (Or.inl rfl)
    rw [mul_one] at h2 h3
    have h4 : f a = 0 := (mul_eq_zero.1 (k2.symm.trans h3)).resolve_left (inv_ne_zero hκ)
    refine S.vanish g hκ hκ1 (fun x _ hx => ?_) fun k => ⟨?_, ?_⟩
    · obtain ⟨k, w, hw, hv⟩ := g.rg_pts R (not_not.1 hx)
      obtain ⟨h5, h6⟩ := h1 w hw
      rcases hv with rfl | rfl
      · rw [hk, h5, mul_zero]
      · rw [hk, h6, mul_zero]
    · rw [hk, h4, mul_zero]
    · rw [hk, ← k1, h2, mul_zero]
  -- the vertices
  obtain ⟨_, _, y3, y4, y5, y6⟩ := g.rg_yy R
  have hFo := g.rg_fre R
  have hmem : ∀ w, HexN (Subgroup.zpowers s) a b t o w → Fre D a b w ∧ ¬ OffS a b t s o w := fun w hw =>
    ⟨g.hexN_fre (by rintro u ⟨k, rfl⟩; exact g.sjD k) hFo hw, not_not.2 hw⟩
  have vo : HexN (Subgroup.zpowers s) a b t o o := g.hexN_self o
  have vt : HexN (Subgroup.zpowers s) a b t o (o * t) :=
    ⟨1, Subgroup.one_mem _, 1, Or.inl rfl, Or.inr (by simp)⟩
  have vy : ∀ w, w = a ∨ w = b → HexN (Subgroup.zpowers s) a b t o (o * w) := by
    rintro w (rfl | rfl)
    exacts [g.hexN_a vo, g.hexN_b vo]
  have cancel : ∀ k v : F, k * v = v → k ≠ 1 → v = 0 := fun k v h1 h2 => by
    by_contra h3
    exact h2 (mul_right_cancel₀ h3 (h1.trans (one_mul v).symm))
  by_cases hcase : ν ^ e * (ν ^ (j + m) * ν ^ (j + m)) = 1
  · -- the state `y'`
    refine ⟨y', (g.rg_or R).2, fun f S hf hst => ?_⟩
    obtain ⟨_, _, k3, k4⟩ := S.rg_val g hκ R (hnu f hf)
    have k5 := hωf f S hf
    have s1 : f (o * y') = f o := hst _ (hmem _ vo).1 (hmem _ vo).2
    have s2 : f (o * y' * t) = f (o * y) := by
      rw [mul_assoc, ← y3, ← mul_assoc]
      exact hst _ (hmem _ (vy y (g.rg_or R).1)).1 (hmem _ (vy y (g.rg_or R).1)).2
    have s3 : f (o * y * t) = f (o * t) := by
      rw [mul_assoc, ← y6, ← mul_assoc]
      exact hst _ (hmem _ vt).1 (hmem _ vt).2
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := not_forall.1 hne
    have hω1 := hω f S hf x₀ hx₀
    refine hne (fin f S hf ?_)
    -- `f (o t) = L f o` and `w f o = L f (o t)`
    have r1 : f (o * t) = ν ^ (j + m) * f o := by rw [← s3, k3]
    have r2 : ν ^ e * f o = ν ^ (j + m) * f (o * t) := by rw [← k4, ← s2, k5, s1]
    have r3 : f o = 0 := by
      refine cancel (ν ^ e * ν ^ e) _ ?_ fun h2 => hω1 ?_
      · calc ν ^ e * ν ^ e * f o = ν ^ e * (ν ^ e * f o) := by rw [mul_assoc]
          _ = ν ^ e * (ν ^ (j + m) * ν ^ (j + m)) * f o := by rw [r2, r1]; ring
          _ = f o := by rw [hcase, one_mul]
      · have h3 : (ν ^ e - 1) ^ 2 = 0 := by
          have h4 : (2 : F) = 0 := CharTwo.two_eq_zero
          linear_combination h2 + (1 - ν ^ e) * h4
        exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h3)
    have r4 : f (o * t) = 0 := by rw [r1, r3, mul_zero]
    have r5 : f (o * y) = 0 := by rw [k4, r4, mul_zero]
    have r6 : f (o * y') = 0 := s1.trans r3
    rintro w (rfl | rfl | rfl)
    · rw [mul_one]; exact ⟨r3, r4⟩
    · exact ⟨r5, by rw [k3, r3, mul_zero]⟩
    · exact ⟨r6, by rw [k5, r6, mul_zero]⟩
  · -- the state `y`
    refine ⟨y, (g.rg_or R).1, fun f S hf hst => ?_⟩
    obtain ⟨_, _, k3, k4⟩ := S.rg_val g hκ R (hnu f hf)
    have k5 := hωf f S hf
    have s1 : f (o * y) = f o := hst _ (hmem _ vo).1 (hmem _ vo).2
    have s2 : f (o * y * t) = f (o * y') := by
      rw [mul_assoc, ← y4, ← mul_assoc]
      exact hst _ (hmem _ (vy y' (g.rg_or R).2)).1 (hmem _ (vy y' (g.rg_or R).2)).2
    have s3 : f (o * y' * t) = f (o * t) := by
      rw [mul_assoc, ← y5, ← mul_assoc]
      exact hst _ (hmem _ vt).1 (hmem _ vt).2
    refine fin f S hf ?_
    have r1 : f o = ν ^ (j + m) * f (o * t) := by rw [← s1, k4]
    have r2 : f (o * y') = ν ^ (j + m) * f o := by rw [← s2, k3]
    have r3 : f (o * t) = 0 := by
      refine cancel (ν ^ e * (ν ^ (j + m) * ν ^ (j + m))) _ ?_ hcase
      calc _ = ν ^ e * (ν ^ (j + m) * (ν ^ (j + m) * f (o * t))) := by ring
        _ = f (o * t) := by rw [← r1, ← r2, ← k5, s3]
    have r4 : f o = 0 := by rw [r1, r3, mul_zero]
    have r6 : f (o * y') = 0 := by rw [r2, r4, mul_zero]
    rintro w (rfl | rfl | rfl)
    · rw [mul_one]; exact ⟨r4, r3⟩
    · exact ⟨s1.trans r4, by rw [k3, r4, mul_zero]⟩
    · exact ⟨r6, by rw [k5, r6, mul_zero]⟩

end FO

end Straight
