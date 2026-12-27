import ShortChains.Three
import Reflection.Parity

/-! A reflection `r ∈ D` that commutes with `a`: two adjacent points lie on two common hexagons.
The closed chain of these two hexagons and its curve (`ODD_OVERLAP.md`, 5.1 to 5.3). -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- `D ∩ aDa = {1, r}`, where `r = (cb)ⁿ b` is a reflection of `D` that commutes with `a`, and
`2n ≠ |bc|`. -/
structure Fl (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (r : G) (n : ℕ) : Prop where
  mem : r ∈ D
  sg : χ r = -1
  com : a * r = r * a
  sq : r * r = 1
  only : ∀ x ∈ D, a * x * a ∈ D → x = 1 ∨ x = r
  eq : r = (c * b) ^ n * b
  n0 : 0 < n
  nm : n < orderOf (c * b)
  n2 : 2 * n ≠ orderOf (c * b)

/-- The closed curve through `P_0`, `P_1` along two hexagons that both contain these points, in the
sense with the smaller turn. -/
structure Ring (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) : Prop extends Bas a b c D χ 2 g i neg where
  wide : ∀ k, 2 * i k + 3 ≤ orderOf (c * b)
  far : ∀ k j j', j ≤ i k + 1 → j' ≤ i k + 1 →
    ((nb a b (g k * (c * b) ^ j) false : G) : G ⧸ D) = (nb a b (g k * (c * b) ^ j') true : G) →
      (neg k ∧ j = i k + 1 ∧ j' = 0) ∨ (¬ neg k ∧ j = 0 ∧ j' = i k + 1)
  sym : ∃ s, ∀ k, s * g k = g (k + 1)
  si : ∀ k, i (k + 1) = i k
  sn : ∀ k, neg (k + 1) ↔ neg k

lemma t2 (k l : ZMod 2) : l = k ∨ l = k + 1 := by revert k l; decide

lemma u1 (k : ZMod 2) : k + 1 ≠ k ∧ k + 1 + 1 = k := by revert k; decide

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H E

/-- Two elements with the same point and the same `a`-neighbour. -/
lemma Fl.flag {x y : G} (h : (x : G ⧸ D) = y) (h' : ((x * a : G) : G ⧸ D) = (y * a : G)) :
    y = x ∨ y = x * r := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have k1 := QuotientGroup.eq.1 h
  have k2 := QuotientGroup.eq.1 h'
  rw [show (x * a)⁻¹ * (y * a) = a * (x⁻¹ * y) * a by rw [mul_inv_rev, ia]; group] at k2
  rcases E.only _ k1 k2 with h1 | h1
  · exact Or.inl (inv_mul_eq_one.1 h1).symm
  · exact Or.inr (by rw [← h1, mul_inv_cancel_left])

include xb xc

/-- The points `S_j` are different. -/
lemma Fl.num {u : G} {j l : ℕ} (hj : j < orderOf (c * b)) (hl : l < orderOf (c * b)) (s : Bool)
    (h : ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) = (nb a b (u * (c * b) ^ l) s : G)) : j = l := by
  cases s
  · rcases E.flag H (x := u * (c * b) ^ j) (y := u * (c * b) ^ l) (by rw [p_pow H, p_pow H]) h with
      h1 | h1
    · exact (pow_inj hl hj h1).symm
    · have := congrArg χ h1
      rw [map_mul _ _ r, chi_pow xb xc, chi_pow xb xc, E.sg] at this
      rcases Int.units_eq_one_or (χ u) with h2 | h2 <;> rw [h2] at this <;>
        exact absurd this (by decide)
  · rcases E.flag H (x := u * (c * b) ^ j * b) (y := u * (c * b) ^ l * b)
      (by rw [H.pb, H.pb, p_pow H, p_pow H]) h with h1 | h1
    · exact (pow_inj hl hj (mul_right_cancel h1)).symm
    · have := congrArg χ h1
      rw [map_mul _ _ r, chi_b xb, chi_b xb, chi_pow xb xc, chi_pow xb xc, E.sg] at this
      rcases Int.units_eq_one_or (χ u) with h2 | h2 <;> rw [h2] at this <;>
        exact absurd this (by decide)

/-- Hexagon `j` contains `S_j` and `S_{j-n}`. -/
lemma Fl.flip {u : G} {j l : ℕ} (hj : j < orderOf (c * b)) (hl : l < orderOf (c * b))
    (h : ((nb a b (u * (c * b) ^ j) false : G) : G ⧸ D) = (nb a b (u * (c * b) ^ l) true : G)) :
    l = j + n ∨ l + orderOf (c * b) = j + n := by
  have hn := E.nm
  have h1 : u * (c * b) ^ l = u * (c * b) ^ (j + n) := by
    rcases E.flag H (x := u * (c * b) ^ j) (y := u * (c * b) ^ l * b)
      (by rw [H.pb, p_pow H, p_pow H]) h with h1 | h1
    · have := congrArg χ h1
      rw [chi_b xb, chi_pow xb xc, chi_pow xb xc] at this
      rcases Int.units_eq_one_or (χ u) with h2 | h2 <;> rw [h2] at this <;>
        exact absurd this (by decide)
    · rw [E.eq] at h1
      refine mul_right_cancel (b := b) ?_
      rw [h1, pow_add]; simp only [mul_assoc]
  rcases Nat.lt_or_ge (j + n) (orderOf (c * b)) with h2 | h2
  · exact Or.inl (pow_inj hl h2 h1)
  · right
    rw [show j + n = (j + n - orderOf (c * b)) + orderOf (c * b) by omega, pow_add,
      pow_orderOf_eq_one, mul_one] at h1
    have := pow_inj hl (by omega) h1
    omega

include xa

/-- **The curve.** -/
theorem exists_ring [Finite G] : ∃ (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop),
    Ring a b c D χ g i neg := by
  have hn := E.nm
  have h0 := E.n0
  have h2 := E.n2
  have e1 : a * r * (a * r) = 1 := by
    rw [mul_assoc, ← mul_assoc r, ← E.com, mul_assoc a r r, E.sq, mul_one, H.a2]
  let g : ZMod 2 → G := fun k => if k = 0 then 1 else a * r
  have g0 : g 0 = 1 := rfl
  have g1 : g 1 = a * r := rfl
  have hs : ∀ k, a * r * g k = g (k + 1) := by
    intro k
    rcases t2 0 k with rfl | rfl
    · rw [g0, mul_one]; rfl
    · exact e1
  have two : 2 ≤ orderOf (c * b) := by omega
  have hB : Bas a b c D χ 2 g (fun _ => n - 1) (fun _ => False) := by
    refine ⟨by norm_num, fun k => ?_, fun _ => by omega, fun k _ => ?_, fun _ h => h.elim,
      fun k l h => ?_⟩
    · rcases t2 0 k with rfl | rfl
      · exact map_one χ
      · change χ (a * r) = 1
        rw [map_mul, xa, E.sg]; decide
    · rw [← hs, nxt, show n - 1 + 1 = n by omega, mul_assoc (g k), ← E.eq]
      rcases t2 0 k with rfl | rfl
      · rw [g0, one_mul, mul_one, E.com]
      · change a * r * (a * r) = a * r * r * a
        rw [e1, mul_assoc a, E.sq, mul_one, H.a2]
    · have key : (g 0 : G ⧸ D) ≠ g 1 := by
        rw [g0, g1, QuotientGroup.mk_mul_of_mem _ E.mem]
        have := H.ne1 1
        rwa [one_mul] at this
      rcases t2 k l with rfl | rfl
      · rfl
      · rcases t2 0 k with rfl | rfl
        · exact absurd h key
        · exact absurd h.symm key
  rcases Nat.lt_or_ge (2 * n) (orderOf (c * b)) with h3 | h3
  · refine ⟨g, _, _, hB, fun _ => by omega, fun k j j' hj hj' h => ?_, ⟨_, hs⟩, fun _ => rfl,
      fun _ => Iff.rfl⟩
    have := E.flip H xb xc (by omega) (by omega) h
    exact Or.inr ⟨id, by omega, by omega⟩
  · refine ⟨_, _, _, hB.rev H xb xc, fun _ => by omega, fun k j j' hj hj' h => ?_,
      ⟨a * r, fun k => ?_⟩, fun _ => rfl, fun _ => Iff.rfl⟩
    · have := E.flip H xb xc (by omega) (by omega) h
      exact Or.inl ⟨id, by omega, by omega⟩
    · rw [← mul_assoc, hs]
      congr 2
      revert k; decide

end

end Reflection
