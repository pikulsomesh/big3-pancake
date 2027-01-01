import StraightRot.Ring

/-! Functions on the group that are constant on links and on the diagonals of the hexagons of a set `O`, and
are multiplied by `κ` under the overlap (`STRAIGHT_OVERLAP.md`, section 3). -/

namespace Straight

universe u

open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G] {F : Type*} [Field F]

/-- `f` is constant on links, on the diagonals of the free hexagons of `O`, and on the pairs of the forced
pattern at `D`. It is zero on `D`, and `f (z x) = κ f x`. -/
structure FO (D : Subgroup G) (a b c t z : G) (O : G → Prop) (κ : F) (f : G → F) : Prop where
  lk : ∀ x, f (x * c) = f x
  dg : ∀ x, Fre D a b x → O x → f (x * t) = f x
  E : ∀ d ∈ D, f (d * a) = f (d * b)
  P0 : ∀ d ∈ D, f d = 0
  zz : ∀ x, f (z * x) = κ * f x

namespace FO
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} {O : G → Prop} {κ : F} {f : G → F}

lemma swap (S : FO D a b c t z O κ f) : FO D b a c t z O κ f where
  lk := S.lk
  dg x h := S.dg x ⟨h.1, h.2.2, h.2.1⟩
  E d hd := (S.E d hd).symm
  P0 := S.P0
  zz := S.zz

variable (S : FO D a b c t z O κ f) (g : Geo a b c t s z m D χ) (hκ : κ ≠ 0)
include S g

lemma step (x : G) : f (x * s) = f (x * t) := by
  rw [← g.hs, ← mul_assoc, S.lk]

lemma step_pow (x : G) (i : ℕ) : f (x * s ^ (i + 1)) = f (x * s ^ i * t) := by
  rw [pow_succ, ← mul_assoc, S.step g]

/-- From one hexagon to the next along a point. -/
lemma strand {x : G} {n : ℕ} (h : ∀ i : ℕ, 0 < i → i ≤ n → Fre D a b (x * s ^ i) ∧ O (x * s ^ i)) :
    f (x * s ^ (n + 1)) = f (x * t) := by
  induction n with
  | zero => rw [S.step_pow g, pow_zero, mul_one]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h (n + 1) (Nat.succ_pos n) le_rfl
    rw [S.step_pow g, S.dg _ h1 h2]
    exact ih fun i hi hi' => h i hi (by omega)

include hκ

lemma zi (x : G) : f (z⁻¹ * x) = κ⁻¹ * f x := by
  have := S.zz (z⁻¹ * x)
  rw [mul_inv_cancel_left] at this
  rw [this, inv_mul_cancel_left₀ hκ]

lemma zn {u : G} (hu : u ∈ Subgroup.zpowers z) : ∃ k : F, k ≠ 0 ∧ ∀ x, f (u * x) = k * f x := by
  obtain ⟨j, rfl⟩ := hu
  refine ⟨κ ^ j, zpow_ne_zero j hκ, ?_⟩
  change ∀ x, f (z ^ j * x) = κ ^ j * f x
  induction j with
  | zero => intro x; simp
  | succ n ih => intro x; rw [zpow_add_one, mul_assoc, ih, S.zz, zpow_add_one₀ hκ, mul_assoc]
  | pred n ih => intro x; rw [zpow_sub_one, mul_assoc, ih, S.zi g hκ, zpow_sub_one₀ hκ, mul_assoc]

lemma z0 {x : G} (h : χ x = 0) : f (x * z) = κ * f x := by rw [g.ze x h, S.zz]

lemma z1 {x : G} (h : χ x = 1) : f (x * z) = κ⁻¹ * f x := by rw [g.zo x h, S.zi g hκ]

/-- All positions from `x` to `x z` are in `O`, except `x`. -/
lemma run0 {x : G} (h : ∀ i : ℕ, 0 < i → i < m → Fre D a b (x * s ^ i) ∧ O (x * s ^ i)) :
    f (x * z) = f (x * t) := by
  have hm := g.m0
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← g.hz, hn]
  exact S.strand g fun i h1 h2 => h i h1 (by omega)

/-- All positions from `x` to `x z` are in `O`, except `x` and position `i₁`. -/
lemma run1 {x : G} {i₁ : ℕ} (h0 : 0 < i₁) (h1 : i₁ < m)
    (h : ∀ i : ℕ, 0 < i → i < m → i ≠ i₁ → Fre D a b (x * s ^ i) ∧ O (x * s ^ i)) :
    f (x * s ^ i₁) = f (x * t) ∧ f (x * z) = f (x * s ^ i₁ * t) := by
  constructor
  · obtain ⟨n, rfl⟩ : ∃ n, i₁ = n + 1 := ⟨i₁ - 1, by omega⟩
    exact S.strand g fun i h2 h3 => h i h2 (by omega) (by omega)
  · obtain ⟨n, hn⟩ : ∃ n, m = i₁ + (n + 1) := ⟨m - i₁ - 1, by omega⟩
    rw [← g.hz, hn, pow_add, ← mul_assoc]
    refine S.strand g fun i h2 h3 => ?_
    rw [mul_assoc, ← pow_add]
    exact h _ (by omega) (by omega) (by omega)

lemma Et (j : ℤ) : f (s ^ j * (a * b)) = f (s ^ j * (b * a)) := by
  have := S.E (s ^ j * t) (D.mul_mem (g.sjD j) g.tD)
  rwa [mul_assoc, mul_assoc, g.ta', g.tb'] at this

/-- The two strands of the merged circle of `s^j a D` and `s^j b D` have the same value at its only hexagon
outside `O`. -/
lemma merged {j : ℤ} {i₁ : ℕ} (h0 : 0 < i₁) (h1 : i₁ < m)
    (h : ∀ i : ℕ, 0 < i → i < m → i ≠ i₁ → O (s ^ j * a * s ^ i))
    (h' : ∀ i : ℕ, 0 < i → i < m → O (s ^ j * b * s ^ i)) :
    f (s ^ j * a * s ^ i₁) = f (s ^ j * (b * a)) ∧ f (s ^ j * a * s ^ i₁ * t) = κ⁻¹ * f (s ^ j * a) ∧
      f (s ^ j * (b * a)) = κ⁻¹ * f (s ^ j * a) := by
  have hd : ∀ i : ℕ, 0 < i → i < m → ¬ (m : ℤ) ∣ i := fun i h1 h2 h3 => by
    have := Int.le_of_dvd (by exact_mod_cast h1) h3
    omega
  have hF : ∀ i : ℕ, 0 < i → i < m → Fre D a b (s ^ j * a * s ^ i) := fun i h1 h2 => by
    have := g.fre_pos j (hd i h1 h2)
    rwa [zpow_natCast] at this
  have hF' : ∀ i : ℕ, 0 < i → i < m → Fre D a b (s ^ j * b * s ^ i) := fun i h1 h2 => by
    have := g.fre_swap.2 (g.swap.fre_pos j (hd i h1 h2))
    rwa [zpow_natCast] at this
  obtain ⟨k1, k2⟩ := S.run1 g hκ h0 h1 fun i h2 h3 h4 => ⟨hF i h2 h3, h i h2 h3 h4⟩
  have k3 := S.run0 g hκ fun i h2 h3 => ⟨hF' i h2 h3, h' i h2 h3⟩
  have e1 : χ (s ^ j * a) = 1 := by rw [g.χm, g.χsj, g.χa, zero_add]
  have e2 : χ (s ^ j * b) = 1 := by rw [g.χm, g.χsj, g.χb, zero_add]
  rw [mul_assoc (s ^ j) a t, g.at'] at k1
  rw [S.z1 g hκ e1] at k2
  rw [S.z1 g hκ e2, mul_assoc, g.bt', S.Et g hκ, ← S.E _ (g.sjD j)] at k3
  exact ⟨k1, k2.symm, k3.symm⟩

/-- A function of this kind is zero if it is zero on the hexagons outside `O` and next to `D`. -/
lemma vanish (h1 : κ ≠ 1) (hO : ∀ x, Fre D a b x → ¬ O x → f x = 0)
    (hE : ∀ j : ℤ, f (s ^ j * a) = 0 ∧ f (s ^ j * (b * a)) = 0) (x : G) : f x = 0 := by
  have hda : ∀ d ∈ D, f (d * a) = 0 := by
    intro d hd
    obtain ⟨j, rfl | rfl⟩ := g.dih d hd
    · exact (hE j).1
    · rw [mul_assoc, g.ta', S.Et g hκ]; exact (hE j).2
  have key : ∀ x, f x = 0 ∨ Fre D a b x ∧ O x := by
    intro x
    by_cases hF : Fre D a b x
    · by_cases hx : O x
      · exact Or.inr ⟨hF, hx⟩
      · exact Or.inl (hO x hF hx)
    · left
      by_cases h2 : x ∈ D
      · exact S.P0 x h2
      by_cases h3 : x * a ∈ D
      · rw [← g.aa x]; exact hda _ h3
      by_cases h4 : x * b ∈ D
      · rw [← g.bb x, ← S.E _ h4]; exact hda _ h4
      · exact absurd ⟨h2, h3, h4⟩ hF
  by_contra hx
  have hall : ∀ i : ℕ, f (x * s ^ i) = f x := fun i => by
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ i ih =>
      obtain ⟨k1, k2⟩ := (key (x * s ^ i)).resolve_left (by rw [ih]; exact hx)
      rw [S.step_pow g, S.dg _ k1 k2, ih]
  have h2 := hall m
  rw [g.hz] at h2
  have hc : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hc (χ x) with h0 | h0
  · rw [S.z0 g hκ h0] at h2
    exact h1 (mul_right_cancel₀ hx (h2.trans (one_mul _).symm))
  · rw [S.z1 g hκ h0] at h2
    exact h1 (inv_eq_one.1 (mul_right_cancel₀ hx (h2.trans (one_mul _).symm)))

end FO

end Straight
