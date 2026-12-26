import HexMap.Classes
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Theorem U: the group facts. Three involutions `a, b, c` with `(ab)^3 = (bc)^3 = 1`, in the
case where the Cayley graph is bipartite and `4` divides `|G|`. The closed walk belongs
to the powers of `t = babc`. -/

set_option linter.unusedSectionVars false

namespace Order3

universe u

/-- The setting. `χ` is the parity of a word. -/
structure Pre (G : Type u) [Group G] where
  a : G
  b : G
  c : G
  χ : G →* ℤˣ
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  hab : (a * b) ^ 3 = 1
  hbc : (b * c) ^ 3 = 1
  gen : Subgroup.closure ({a, b, c} : Set G) = ⊤
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  nab : a ≠ b
  nbc : b ≠ c
  nac : a ≠ c
  card4 : 4 ∣ Nat.card G

variable {G : Type u} [Group G]

namespace Pre
variable (T : Pre G)

lemma ai : T.a⁻¹ = T.a := inv_eq_of_mul_eq_one_left T.a2
lemma bi : T.b⁻¹ = T.b := inv_eq_of_mul_eq_one_left T.b2
lemma ci : T.c⁻¹ = T.c := inv_eq_of_mul_eq_one_left T.c2
lemma aL (g : G) : T.a * (T.a * g) = g := by rw [← mul_assoc, T.a2, one_mul]
lemma bL (g : G) : T.b * (T.b * g) = g := by rw [← mul_assoc, T.b2, one_mul]
lemma cL (g : G) : T.c * (T.c * g) = g := by rw [← mul_assoc, T.c2, one_mul]

lemma aba : T.a * (T.b * T.a) = T.b * (T.a * T.b) := by
  have h := T.hab
  have : (T.a * (T.b * T.a)) * (T.b * (T.a * T.b)) = 1 := by
    rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [mul_eq_one_iff_eq_inv] at this
  rw [this]; simp only [mul_inv_rev, T.ai, T.bi, mul_assoc]

lemma cbc : T.c * (T.b * T.c) = T.b * (T.c * T.b) := by
  have h := T.hbc
  have : (T.b * (T.c * T.b)) * (T.c * (T.b * T.c)) = 1 := by
    rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [mul_eq_one_iff_eq_inv] at this
  rw [this]; simp only [mul_inv_rev, T.ci, T.bi, mul_assoc]

lemma abaL (g : G) : T.a * (T.b * (T.a * g)) = T.b * (T.a * (T.b * g)) := by
  have := congrArg (· * g) T.aba
  simpa only [mul_assoc] using this

lemma cbcL (g : G) : T.c * (T.b * (T.c * g)) = T.b * (T.c * (T.b * g)) := by
  have := congrArg (· * g) T.cbc
  simpa only [mul_assoc] using this

/-- Normal form for words in `a, b, c`. -/
macro "word" T:ident : tactic => `(tactic| simp only [mul_assoc, mul_inv_rev, inv_inv, mul_one,
  one_mul, inv_one, ($T).ai, ($T).bi, ($T).ci, ($T).a2, ($T).b2, ($T).c2, ($T).aL, ($T).bL,
  ($T).cL, ($T).aba, ($T).abaL, ($T).cbc, ($T).cbcL, inv_mul_cancel_left, inv_mul_cancel])

lemma x1 (g : G) : T.χ g = 1 ∨ T.χ g = -1 := Int.units_eq_one_or _

lemma mul_closed {A : Set G} (ha : ∀ g ∈ A, g * T.a ∈ A) (hb : ∀ g ∈ A, g * T.b ∈ A)
    (hc : ∀ g ∈ A, g * T.c ∈ A) (hne : A.Nonempty) (g : G) : g ∈ A := by
  have key : ∀ g ∈ Subgroup.closure ({T.a, T.b, T.c} : Set G), ∀ y, y * g ∈ A ↔ y ∈ A := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      intro y
      rcases hx with rfl | rfl | rfl
      · exact ⟨fun h => by have := ha _ h; rwa [mul_assoc, T.a2, mul_one] at this, ha y⟩
      · exact ⟨fun h => by have := hb _ h; rwa [mul_assoc, T.b2, mul_one] at this, hb y⟩
      · exact ⟨fun h => by have := hc _ h; rwa [mul_assoc, T.c2, mul_one] at this, hc y⟩
    | one => simp
    | mul x y _ _ hx hy => intro z; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro z; rw [← hx (z * x⁻¹)]; simp
  obtain ⟨y, hy⟩ := hne
  have := (key (y⁻¹ * g) (T.gen ▸ Subgroup.mem_top _) y).2 hy
  simpa using this

/-- The even elements do not commute: otherwise there would be an odd number of them. -/
lemma not_comm [Finite G] (hodd : Odd (orderOf (T.a * T.c))) : ¬ Commute (T.a * T.b) (T.a * T.c) := by
  intro hc
  set X := T.a * T.b with hX
  set Y := T.a * T.c with hY
  have h1 : ∀ g : G, ∃ i j : ℤ, g = X ^ i * Y ^ j ∨ g = X ^ i * Y ^ j * T.a := by
    have eb : T.b = T.a * X := by rw [hX, T.aL]
    have ec : T.c = T.a * Y := by rw [hY, T.aL]
    have aX : T.a * X = X⁻¹ * T.a := by rw [hX]; word T
    have aY : T.a * Y = Y⁻¹ * T.a := by rw [hY]; word T
    have cm : ∀ i j : ℤ, Y ^ j * X ^ i = X ^ i * Y ^ j := fun i j =>
      ((hc.zpow_zpow i j).eq).symm
    have s1 : ∀ i j : ℤ, X ^ i * Y ^ j * X = X ^ (i + 1) * Y ^ j := fun i j => by
      have := cm 1 j; rw [zpow_one] at this
      rw [mul_assoc, this, ← mul_assoc, zpow_add_one]
    have s1' : ∀ i j : ℤ, X ^ i * Y ^ j * X⁻¹ = X ^ (i - 1) * Y ^ j := fun i j => by
      have := cm (-1) j; rw [zpow_neg_one] at this
      rw [mul_assoc, this, ← mul_assoc, zpow_sub_one]
    have s2 : ∀ i j : ℤ, X ^ i * Y ^ j * Y = X ^ i * Y ^ (j + 1) := fun i j => by
      rw [mul_assoc, zpow_add_one]
    have s2' : ∀ i j : ℤ, X ^ i * Y ^ j * Y⁻¹ = X ^ i * Y ^ (j - 1) := fun i j => by
      rw [mul_assoc, zpow_sub_one]
    refine T.mul_closed (A := {g | ∃ i j : ℤ, g = X ^ i * Y ^ j ∨ g = X ^ i * Y ^ j * T.a})
      ?_ ?_ ?_ ⟨1, 0, 0, Or.inl (by simp)⟩
    · rintro _ ⟨i, j, rfl | rfl⟩
      · exact ⟨i, j, Or.inr rfl⟩
      · exact ⟨i, j, Or.inl (by rw [mul_assoc, T.a2, mul_one])⟩
    · rintro _ ⟨i, j, rfl | rfl⟩
      · exact ⟨i - 1, j, Or.inr (by rw [eb, aX, ← mul_assoc, s1'])⟩
      · exact ⟨i + 1, j, Or.inl (by rw [mul_assoc, ← hX, s1])⟩
    · rintro _ ⟨i, j, rfl | rfl⟩
      · exact ⟨i, j - 1, Or.inr (by rw [ec, aY, ← mul_assoc, s2'])⟩
      · exact ⟨i, j + 1, Or.inl (by rw [mul_assoc, ← hY, s2])⟩
  have xX : T.χ X = 1 := by rw [hX, map_mul, T.xa, T.xb]; rfl
  have xY : T.χ Y = 1 := by rw [hY, map_mul, T.xa, T.xc]; rfl
  have h2 : ∀ g ∈ T.χ.ker, g ^ (3 * orderOf Y) = 1 := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    obtain ⟨i, j, rfl | rfl⟩ := h1 g
    · rw [(hc.zpow_zpow i j).mul_pow]
      have e1 : (X ^ i) ^ (3 * orderOf Y) = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_mul, T.hab, one_pow,
          one_zpow]
      have e2 : (Y ^ j) ^ (3 * orderOf Y) = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, mul_comm 3, pow_mul,
          pow_orderOf_eq_one, one_pow, one_zpow]
      rw [e1, e2, mul_one]
    · rw [map_mul, map_mul, map_zpow, map_zpow, xX, xY, T.xa] at hg
      simp at hg
  have h3 : 2 ∣ Nat.card T.χ.ker := by
    have e1 := T.χ.ker.card_mul_index
    rw [Subgroup.index_ker] at e1
    have e2 : Nat.card T.χ.range ∣ 2 := by
      have := Subgroup.card_subgroup_dvd_card T.χ.range
      simpa using this
    have e3 := T.card4
    rcases (Nat.dvd_prime Nat.prime_two).1 e2 with h | h <;> rw [h] at e1 <;> omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 h3
  have h4 : g ^ (3 * orderOf Y) = 1 := Subtype.ext (h2 g.1 g.2)
  have h5 := orderOf_dvd_of_pow_eq_one h4
  rw [hg] at h5
  have := hodd
  rw [Nat.odd_iff] at this
  omega

end Pre

/-- The setting, without the case where all even elements commute. -/
structure Trio (G : Type u) [Group G] extends Pre G where
  not_comm : ¬ Commute (a * b) (a * c)

namespace Trio
variable (T : Trio G)

/-- The rotation of the closed walk. -/
def t : G := T.b * T.a * T.b * T.c

lemma xt : T.χ T.t = 1 := by simp only [t, map_mul, T.xa, T.xb, T.xc]; rfl
lemma xti (i : ℤ) : T.χ (T.t ^ i) = 1 := by rw [map_zpow, T.xt, one_zpow]

lemma ti : T.t⁻¹ = T.c * (T.b * (T.a * T.b)) := by rw [t]; word T

lemma c_t (i : ℤ) : T.c * T.t ^ i = T.t ^ (-i) * T.c := by
  have h : T.c * T.t * T.c⁻¹ = T.t⁻¹ := by rw [T.ti, t]; word T
  have := congrArg (· ^ i) h
  simp only [conj_zpow, inv_zpow'] at this
  rw [← this, inv_mul_cancel_right]

lemma bab_t (i : ℤ) : (T.b * T.a * T.b) * T.t ^ i = T.t ^ (-i) * (T.b * T.a * T.b) := by
  have h : (T.b * T.a * T.b) * T.t * (T.b * T.a * T.b)⁻¹ = T.t⁻¹ := by rw [T.ti, t]; word T
  have := congrArg (· ^ i) h
  simp only [conj_zpow, inv_zpow'] at this
  rw [← this, inv_mul_cancel_right]

lemma tc : T.b * T.a * T.b = T.t * T.c := by rw [t]; word T

variable [Finite G]

/-- `b` is not in the dihedral group of `t` and `c`. -/
lemma ne_cb (i : ℤ) : T.t ^ i ≠ T.c * T.b := by
  intro h
  apply T.not_comm
  have e1 : T.b = T.c * T.t ^ i := by rw [h]; word T
  have e2 : T.a * T.b = T.t ^ (-i - 1) := by
    calc T.a * T.b = T.b * (T.b * T.a * T.b) := by word T
      _ = T.c * T.t ^ i * (T.t * T.c) := by rw [T.tc, ← e1]
      _ = T.c * T.t ^ (i + 1) * T.c := by rw [zpow_add_one]; group
      _ = _ := by rw [T.c_t, mul_assoc, T.c2, mul_one]; congr 1; ring
  have e3 : T.a * T.c = T.t ^ (-i - 1) * T.t ^ (-i) := by
    calc T.a * T.c = (T.a * T.b) * (T.c * T.b)⁻¹ := by word T
      _ = _ := by rw [e2, ← h, zpow_neg _ i]
  rw [e2, e3, ← zpow_add]
  exact (Commute.refl T.t).zpow_zpow _ _

lemma ne_bc (i : ℤ) : T.t ^ i ≠ T.b * T.c := fun h => T.ne_cb (-i) (by
  rw [zpow_neg, h]; word T)

lemma ne_ba (i : ℤ) : T.t ^ i ≠ T.b * T.a := fun h => T.ne_cb (-1 + i) (by
  rw [zpow_add, h, zpow_neg_one, T.ti]; word T)

lemma ne_ab (i : ℤ) : T.t ^ i ≠ T.a * T.b := fun h => T.ne_ba (-i) (by
  rw [zpow_neg, h]; word T)

lemma ne_ca (i : ℤ) : T.t ^ i ≠ T.c * T.a := fun h => by
  have e1 : T.a = T.c * T.t ^ i := by rw [h]; word T
  refine T.ne_cb (i + 1 + i) ?_
  calc T.t ^ (i + 1 + i) = T.t ^ i * T.t * T.t ^ i := by rw [zpow_add, zpow_add_one]
    _ = T.t ^ i * (T.b * T.a * T.b) * (T.c * T.t ^ i) := by rw [T.tc]; word T
    _ = T.c * T.a * (T.b * T.a * T.b) * T.a := by rw [← e1, h]
    _ = _ := by word T

lemma ne_ac (i : ℤ) : T.t ^ i ≠ T.a * T.c := fun h => T.ne_ca (-i) (by
  rw [zpow_neg, h]; word T)

lemma ne_bacb (i : ℤ) : T.t ^ i ≠ T.b * T.a * T.c * T.b := fun h => T.ne_bc (-1 + i) (by
  rw [zpow_add, h, zpow_neg_one, T.ti]; word T)

/-- If `b` inverts `ac` then `ab` commutes with `ac`. -/
lemma not_inv : T.b * (T.a * T.c) * T.b ≠ T.c * T.a := by
  intro h
  apply T.not_comm
  have h' : T.b * T.a * T.c = T.c * T.a * T.b := by rw [← h]; word T
  change T.a * T.b * (T.a * T.c) = T.a * T.c * (T.a * T.b)
  calc T.a * T.b * (T.a * T.c) = T.a * (T.b * T.a * T.c) := by group
    _ = _ := by rw [h']; group

lemma ne_acab (i : ℤ) : T.t ^ i ≠ T.a * T.c * T.a * T.b := by
  intro h
  have h1 : T.c * (T.a * T.c * T.a * T.b) * T.c = T.b * T.a * T.c * T.a := by
    rw [← h, T.c_t, mul_assoc, T.c2, mul_one, zpow_neg, h]; word T
  have h2 : T.b * T.a * T.b * (T.a * T.c * T.a * T.b) * (T.b * T.a * T.b)
      = T.b * T.a * T.c * T.a := by
    rw [← h, T.bab_t, zpow_neg, h]; word T
  have h3 : T.a * T.c * T.b * T.c = T.b * T.a * T.c * T.a := by rw [← h2]; word T
  -- `x = ac` satisfies `x^3 = 1`, and `(bxb)^2 = x`
  have h4 : T.c * T.a * T.c * T.a = T.a * T.c := by
    have := h1.trans h3.symm
    calc T.c * T.a * T.c * T.a = T.c * (T.a * T.c * T.a * T.b) * T.c * (T.c * T.b) := by word T
      _ = _ := by rw [this]; word T
  have h5 : T.b * (T.a * T.c) * T.b = T.a * T.c * (T.b * (T.c * T.a) * T.b) := by
    calc T.b * (T.a * T.c) * T.b = T.b * T.a * T.c * T.a * (T.a * T.b) := by word T
      _ = T.a * T.c * T.b * T.c * (T.a * T.b) := by rw [← h3]
      _ = _ := by group
  apply T.not_inv
  have h6 : T.b * (T.c * T.a * T.c * T.a) * T.b = T.b * (T.a * T.c) * T.b := by rw [h4]
  have h7 : T.b * (T.c * T.a) * T.b * (T.b * (T.c * T.a) * T.b) = T.b * (T.a * T.c) * T.b := by
    rw [← h6]; word T
  -- `y = bxb`: `y = x y⁻¹` and `y⁻¹ y⁻¹ = y`
  have h8 : T.a * T.c = T.b * (T.c * T.a) * T.b := by
    have e : T.b * (T.c * T.a) * T.b * (T.b * (T.a * T.c) * T.b) = 1 := by word T
    have h9 : T.b * (T.a * T.c) * T.b * (T.b * (T.a * T.c) * T.b) = T.a * T.c := by
      nth_rw 1 [h5]; rw [mul_assoc, e, mul_one]
    rw [← h9]
    nth_rw 2 [← h7]
    rw [← mul_assoc]
    have e' : T.b * (T.a * T.c) * T.b * (T.b * (T.c * T.a) * T.b) = 1 := by word T
    rw [e', one_mul]
  have h10 := congrArg (·⁻¹) h8
  calc T.b * (T.a * T.c) * T.b = (T.b * (T.c * T.a) * T.b)⁻¹ := by word T
    _ = (T.a * T.c)⁻¹ := by rw [← h8]
    _ = _ := by word T

lemma ne_bcac (i : ℤ) : T.t ^ i ≠ T.b * T.c * T.a * T.c := by
  intro h
  have h1 : T.c * (T.b * T.c * T.a * T.c) * T.c = T.c * T.a * T.c * T.b := by
    rw [← h, T.c_t, mul_assoc, T.c2, mul_one, zpow_neg, h]; word T
  apply T.not_inv
  have h2 : T.b * T.c * T.a = T.a * T.c * T.b := by
    calc T.b * T.c * T.a = T.c * (T.c * (T.b * T.c * T.a * T.c) * T.c) := by word T
      _ = _ := by rw [h1]; word T
  calc T.b * (T.a * T.c) * T.b = T.b * (T.a * T.c * T.b) := by group
    _ = _ := by rw [← h2]; word T

end Trio
end Order3
