import HardCase.TwoPoints
import HardCase.Triples
import Mathlib.Data.List.Cycle

/-! Closed chains of hexagons in the incidence graph of points (cosets of `D = ⟨b, c⟩`) and
hexagons (cosets of `⟨a, b⟩`), written as lists of group elements. An element `y` of the list
stands for the step that leaves the point `yD` through the hexagon of `y` and enters the point
`yaD`. -/

namespace OddOrders

open HardCase PathTheorem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- **Condition (G).** No relation `a x₁ a x₂ ⋯ a x_r = 1` with `1 ≤ r ≤ 4` and all
`xᵢ ∈ D \ {1, b}`. (A letter `1` or `b` stays in the same hexagon, since `a b a = b a b`.) So there
is no closed chain of at most 4 hexagons; the cases `r = 1, 2` say `a ∉ D` and `D ∩ aDa = 1`. -/
def NoShort (a b : G) (D : Subgroup G) : Prop :=
  ∀ l : List G, l ≠ [] → l.length ≤ 4 → (∀ x ∈ l, x ∈ D ∧ x ≠ 1 ∧ x ≠ b) →
    (l.map fun x => a * x).prod ≠ 1

/-- The hexagon of an element. -/
def hx (a b : G) (x : G) : G ⧸ Subgroup.closure {a, b} := (x : G ⧸ Subgroup.closure {a, b})

/-- The point of an element. -/
def pt (D : Subgroup G) (x : G) : G ⧸ D := (x : G ⧸ D)

/-- `x⁻¹y` for `x, y` in one point: the `b`-edges of `x` and `y` are less than `T` steps apart in
the cyclic order of the `b`-edges of the point. -/
def Near (b c : G) (T : ℕ) (x : G) : Prop :=
  ∃ j : ℤ, j.natAbs < T ∧ (x = (c * b) ^ j ∨ x = (c * b) ^ j * b)

/-- Step from `x` to `y`: the point of `y` is the one entered by the `a`-edge of `x`. -/
def Adj (a : G) (D : Subgroup G) (x y : G) : Prop := ((x * a : G) : G ⧸ D) = y

/-- The turn between two steps is less than `T`. -/
def Nar (a b c : G) (T : ℕ) (x y : G) : Prop := Near b c T ((x * a)⁻¹ * y)

/-- A cycle of the incidence graph of points and hexagons: a closed chain with different points
and different hexagons. -/
structure Cyc (a b : G) (D : Subgroup G) (l : List G) : Prop where
  ne : l ≠ []
  pts : (l.map (pt D)).Nodup
  hex : (l.map (hx a b)).Nodup
  chain : Cycle.Chain (Adj a D) (l : Cycle G)

section
variable (H : Pts a b c D)
include H

lemma hx_a (x : G) : hx a b (x * a) = hx a b x :=
  QuotientGroup.mk_mul_of_mem x (Subgroup.subset_closure (by simp))

lemma hx_b (x : G) : hx a b (x * b) = hx a b x :=
  QuotientGroup.mk_mul_of_mem x (Subgroup.subset_closure (by simp))

lemma pc (x : G) : ((x * c : G) : G ⧸ D) = x := QuotientGroup.mk_mul_of_mem x H.c_mem
lemma cc (x : G) : x * c * c = x := by rw [mul_assoc, H.c2, mul_one]

/-- The elements of `⟨a, b⟩`. -/
lemma mem_ab {x : G} (hx : x ∈ Subgroup.closure {a, b}) : (1 : G) * x ∈ hexagon a b 1 := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have hb : ∀ y ∈ hexagon a b 1, y * b ∈ hexagon a b 1 := by
    intro y hy
    rw [mem_hexagon] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  induction hx using Subgroup.closure_induction_right with
  | one => rw [mul_one]; exact mem_hexagon_self 1
  | mul_right x _ y hy ih =>
    rw [← mul_assoc]
    rcases hy with rfl | rfl
    exacts [hexagon_a H.toHex ih, hb _ ih]
  | mul_inv_cancel x _ y hy ih =>
    rw [← mul_assoc]
    rcases hy with rfl | rfl
    · rw [ia]; exact hexagon_a H.toHex ih
    · rw [ib]; exact hb _ ih

lemma hx_eq {x y : G} : hx a b x = hx a b y ↔
    y = x ∨ y = x * b ∨ y = x * a ∨ y = x * a * b ∨ y = x * b * a ∨ y = x * b * a * b := by
  constructor
  · intro h
    have h1 := mem_ab H (QuotientGroup.eq.1 h)
    rw [mem_hexagon] at h1
    simp only [one_mul] at h1
    have h2 : y = x * (x⁻¹ * y) := by group
    generalize x⁻¹ * y = z at h1 h2
    subst h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mul_assoc]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [hx_a H, hx_b H]

lemma ne_ab (x : G) : (x : G ⧸ D) ≠ (x * a : G) := H.ne1 x

/-- Two elements of one point in one hexagon. -/
lemma same {x y : G} (h : hx a b x = hx a b y) (hp : (x : G ⧸ D) = y) : y = x ∨ y = x * b := by
  rcases (hx_eq H).1 h with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · exact absurd hp (H.ne1 _)
  · rw [H.pb] at hp; exact absurd hp (H.ne1 _)
  · exact absurd hp (H.ne2 _)
  · rw [H.pb] at hp; exact absurd hp (H.ne2 _)

/-! ### `Near` -/

omit H in
lemma Near.mono {T T' : ℕ} {x : G} (h : Near b c T x) (hT : T ≤ T') : Near b c T' x := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, by omega, h⟩

lemma b_zpow (j : ℤ) : b * (c * b) ^ j = (c * b) ^ (-j) * b := zpow_mul_right H.c2 H.b2 j

lemma zpow_b_zpow (i j : ℤ) : (c * b) ^ i * b * (c * b) ^ j = (c * b) ^ (i - j) * b := by
  rw [mul_assoc, b_zpow H, ← mul_assoc, ← zpow_add, sub_eq_add_neg]

lemma Near.mul_b {T : ℕ} {x : G} : Near b c T (x * b) ↔ Near b c T x := by
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact ⟨j, hj, Or.inr (by rw [← h, H.bb])⟩
    · exact ⟨j, hj, Or.inl (mul_right_cancel h)⟩
  · rintro ⟨j, hj, rfl | rfl⟩
    · exact ⟨j, hj, Or.inr rfl⟩
    · exact ⟨j, hj, Or.inl (by rw [H.bb])⟩

lemma Near.inv {T : ℕ} {x : G} (h : Near b c T x) : Near b c T x⁻¹ := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  obtain ⟨j, hj, rfl | rfl⟩ := h
  · exact ⟨-j, by omega, Or.inl (by rw [zpow_neg])⟩
  · exact ⟨j, hj, Or.inr (by rw [mul_inv_rev, ib, ← zpow_neg, b_zpow H, neg_neg])⟩

lemma Near.b_mul {T : ℕ} {x : G} : Near b c T (b * x) ↔ Near b c T x := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have key : ∀ x, Near b c T x → Near b c T (b * x) := fun x h => by
    have := Near.inv H ((Near.mul_b H).2 (Near.inv H h))
    rwa [mul_inv_rev, inv_inv, ib] at this
  refine ⟨fun h => ?_, key x⟩
  have := key _ h
  rwa [← mul_assoc, H.b2, one_mul] at this

lemma Near.mul {T T' : ℕ} {x y : G} (h : Near b c T x) (h' : Near b c T' y) :
    Near b c (T + T') (x * y) := by
  obtain ⟨j, hj, rfl | rfl⟩ := h <;> obtain ⟨l, hl, rfl | rfl⟩ := h'
  · exact ⟨j + l, by omega, Or.inl (by rw [zpow_add])⟩
  · exact ⟨j + l, by omega, Or.inr (by rw [zpow_add, mul_assoc])⟩
  · exact ⟨j - l, by omega, Or.inr (zpow_b_zpow H j l)⟩
  · refine ⟨j - l, by omega, Or.inl ?_⟩
    rw [← mul_assoc, zpow_b_zpow H, H.bb]

/-! ### Changing the elements of a step inside their hexagons -/

/-- `x * b * a * b` leaves the third point of the hexagon and enters the same point as `x`. -/
lemma adj_third {x y : G} : Adj a D (x * b * a * b) y ↔ Adj a D x y := by
  unfold Adj
  have : x * b * a * b * a = x * a * b := by rw [← H.aba, H.aa]
  rw [this, H.pb]

lemma adj_b {x y : G} : Adj a D x (y * b) ↔ Adj a D x y := by unfold Adj; rw [H.pb]

lemma nar_third {T : ℕ} {x y : G} : Nar a b c T (x * b * a * b) y ↔ Nar a b c T x y := by
  unfold Nar
  have : x * b * a * b * a = x * a * b := by rw [← H.aba, H.aa]
  rw [this, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, mul_assoc, Near.b_mul H]

lemma nar_b {T : ℕ} {x y : G} : Nar a b c T x (y * b) ↔ Nar a b c T x y := by
  unfold Nar; rw [← mul_assoc, Near.mul_b H]

lemma Nar.trans {T T' : ℕ} {x y q : G} (h : Nar a b c T x q) (h' : Near b c T' (q⁻¹ * y)) :
    Nar a b c (T + T') x y := by
  have := Near.mul H h h'
  unfold Nar
  rwa [show (x * a)⁻¹ * q * (q⁻¹ * y) = (x * a)⁻¹ * y by group] at this

lemma aba_b (x : G) : x * a * b * a * b = x * b * a := by rw [H.aba, H.bb]

end

end OddOrders
