import ShortChains.Bags

/-! Closed chains of three hexagons: pure values, mixed values, collinear common neighbours. -/

namespace Dense

open ShortChains

variable {G : Type*} [Group G]

/-- `x` is a pure value: `((cb)^x ba)^3 = 1`. -/
def Pure (a b c : G) (x : ℤ) : Prop := ((c * b) ^ x * (b * a)) ^ 3 = 1

/-- `x` is a mixed value, with third turn `y`. -/
def MixedWith (a b c : G) (x y : ℤ) : Prop :=
  (c * b) ^ x * (b * a)⁻¹ * ((c * b) ^ x * (b * a)) * ((c * b) ^ y * (b * a)) = 1

/-- `x` is a pair value of a mixed chain. -/
def Mixed (a b c : G) (x : ℤ) : Prop := ∃ y, MixedWith a b c x y

/-- Two points on a common hexagon have at most `L` common neighbours. -/
def ColCommon (a : G) (D : Subgroup G) (L : ℕ) : Prop :=
  ∀ p q : G ⧸ D, Nb a D p q → {r | Nb a D p r ∧ Nb a D q r}.ncard ≤ L

end Dense
