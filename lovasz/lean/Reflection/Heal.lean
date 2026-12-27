import Reflection.Cycles

/-! No closed chains of bands: at most one end of a band at `P_0` is also in a band at `P_1`. So each
cycle of the 2-factor other than the long one contains whole circles up to cut edges, and no condition
on turns (`τ` in `ODD_OVERLAP.md`, 5.4) is needed. -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section algebra
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)

include H E in
/-- `r` inverts the rotations. -/
lemma Fl.conj (z : ℤ) : r * (c * b) ^ z * r = (c * b) ^ (-z) := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have h1 : ∀ z : ℤ, b * (c * b) ^ z * b = (c * b) ^ (-z) := fun z => by
    have h2 := conj_zpow (i := z) (a := b) (b := c * b)
    rw [ib, show b * (c * b) * b = (c * b)⁻¹ by
      rw [mul_inv_rev, ib, ic, mul_assoc, mul_assoc, H.b2, mul_one]] at h2
    rw [← h2, inv_zpow, zpow_neg]
  have h2 : r * (c * b) ^ z * r = (c * b) ^ (n : ℤ) * (b * (c * b) ^ (z + n) * b) := by
    rw [zpow_add, zpow_natCast]
    nth_rw 1 2 [E.eq]
    simp only [mul_assoc]
  rw [h2, h1, ← zpow_add]; congr 1; ring

include H E in
/-- `x = ar` is an involution that commutes with `r`. -/
lemma Fl.xx : a * r * (a * r) = 1 := by
  rw [mul_assoc, ← mul_assoc r, ← E.com, mul_assoc a r r, E.sq, mul_one, H.a2]

include H E in
lemma Fl.conj_a (z : ℤ) : a * r * (c * b) ^ z * (a * r) = a * (c * b) ^ (-z) * a := by
  rw [← E.conj H z]
  nth_rw 2 [E.com]
  simp only [mul_assoc]

include H xa xb xc E

/-- A rotation that `a` takes to `D` is trivial. -/
lemma Fl.rot (z : ℤ) (h : a * (c * b) ^ z * a ∈ D) : (c * b) ^ z = 1 := by
  refine (E.only _ (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) z) h).resolve_right fun h1 => ?_
  have := congrArg χ h1
  rw [E.sg, map_zpow, map_mul, xb, xc] at this
  simp at this

/-- In a relation of three steps the first and the last turn agree. -/
lemma Fl.eq3 {A B C : ℤ} (h : (c * b) ^ A * (a * r) * (c * b) ^ B * (a * r) * (c * b) ^ C * (a * r) = 1) :
    (c * b) ^ A = (c * b) ^ C := by
  set s := c * b with hs
  set x := a * r with hx'
  have xx : x * x = 1 := E.xx H
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
  have rx : r * x = x * r := by
    rw [hx', ← mul_assoc, ← E.com, mul_assoc]
  have cr := fun z => E.conj H z
  have h1 : s ^ A * x * s ^ B * x * s ^ C = x := by
    exact (eq_inv_of_mul_eq_one_left h).trans ix
  have h2 : s ^ (-C) * x * s ^ (-B) * x * s ^ (-A) = x := by
    have := congrArg (·⁻¹) h1
    simp only [mul_inv_rev, ix, ← zpow_neg] at this
    simpa only [mul_assoc] using this
  have rr : ∀ y w : G, r * (y * w) * r = r * y * r * (r * w * r) := fun y w => by
    calc r * (y * w) * r = r * y * (1 * w * r) := by simp only [mul_assoc, one_mul]
      _ = _ := by rw [← E.sq]; simp only [mul_assoc]
  have rxr : r * x * r = x := by rw [rx, mul_assoc, E.sq, mul_one]
  have h3 : s ^ C * x * s ^ B * x * s ^ A = x := by
    have := congrArg (fun t => r * t * r) h2
    simp only [rr, rxr, hs, cr, neg_neg] at this
    exact this
  have k1 : s ^ (A - C) * (s ^ C * x * s ^ B * x * s ^ C) = x := by
    simp only [← mul_assoc, ← zpow_add, sub_add_cancel]; exact h1
  have k2 : s ^ C * x * s ^ B * x * s ^ C * s ^ (A - C) = x := by
    rw [mul_assoc _ (s ^ C), ← zpow_add, add_sub_cancel]; exact h3
  have k3 : s ^ (A - C) * x = x * s ^ (A - C) := by
    nth_rw 1 [← k2]
    rw [← mul_assoc, k1]
  have k4 : x * s ^ (A - C) * x = s ^ (A - C) := by rw [← k3, mul_assoc, xx, mul_one]
  have k5 := E.conj_a H (A - C)
  have k6 := E.rot H xa xb xc (-(A - C)) (by
    rw [← k5]
    change x * s ^ (A - C) * x ∈ D
    rw [k4]; exact D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _)
  rw [zpow_neg, inv_eq_one, zpow_sub, mul_inv_eq_one] at k6
  exact k6

variable [Finite G]

omit xa xb xc in
/-- The elements of `D`. -/
lemma Fl.form {d : G} (hd : d ∈ D) : ∃ z : ℤ, d = (c * b) ^ z ∨ d = (c * b) ^ z * r := by
  obtain ⟨j, -, h | h⟩ := mem_coset (u := 1) (x := d) H
    (by rw [QuotientGroup.eq]; simpa using D.inv_mem hd)
  · exact ⟨j, Or.inl (by rw [h, one_mul, zpow_natCast])⟩
  · refine ⟨j + 1 - n, Or.inr ?_⟩
    rw [E.eq, ← zpow_natCast (c * b) n, ← mul_assoc, ← zpow_add, sub_add_cancel, zpow_add_one,
      zpow_natCast, h, one_mul]
    simp only [mul_assoc, H.b2, mul_one]

omit xa xb xc in
lemma Fl.pt {u : G} {d : G} (hd : d ∈ D) : ∃ z : ℤ,
    ((u * d * a : G) : G ⧸ D) = (u * (c * b) ^ z * a : G) := by
  obtain ⟨z, rfl | rfl⟩ := E.form H hd
  · exact ⟨z, rfl⟩
  · refine ⟨z, ?_⟩
    rw [show u * ((c * b) ^ z * r) * a = u * (c * b) ^ z * a * r by
      simp only [mul_assoc]; rw [E.com]]
    exact QuotientGroup.mk_mul_of_mem _ E.mem

/-- **Three neighbours of each other.** If `uaD` and `u(cb)^e aD` are neighbours, then
`((cb)^e ar)³ = 1`. -/
lemma Fl.tri {u : G} {e : ℤ} (h : Nb a D ((u * a : G) : G ⧸ D) ((u * (c * b) ^ e * a : G) : G ⧸ D)) :
    a * r * (c * b) ^ e * (a * r) = (c * b) ^ (-e) * (a * r) * (c * b) ^ (-e) := by
  obtain ⟨z, h1, h2⟩ := h
  have hd := QuotientGroup.eq.1 h1.symm
  set d := (u * a)⁻¹ * z with hd'
  have hz : z = u * a * d := by rw [hd', mul_inv_cancel_left]
  have hd2 := QuotientGroup.eq.1 h2
  set d₂ := (z * a)⁻¹ * (u * (c * b) ^ e * a) with hd2'
  have k1 : a * d * a * d₂ = (c * b) ^ e * a := by
    have : z * a * d₂ = u * (c * b) ^ e * a := by rw [hd2', mul_inv_cancel_left]
    rw [hz] at this
    simp only [mul_assoc] at this ⊢
    exact mul_left_cancel this
  obtain ⟨α, d', hd3, k2⟩ : ∃ (α : ℤ) (d' : G), d' ∈ D ∧ a * (c * b) ^ α * a * d' = (c * b) ^ e * a := by
    obtain ⟨α, h | h⟩ := E.form H hd
    · exact ⟨α, d₂, hd2, by rw [← h]; exact k1⟩
    · refine ⟨α, r * d₂, D.mul_mem E.mem hd2, ?_⟩
      rw [← k1, h]
      simp only [mul_assoc]
      rw [← mul_assoc a r, E.com]; simp only [mul_assoc]
  have sg : ∀ z : ℤ, χ ((c * b) ^ z) = 1 := fun z => by rw [map_zpow, map_mul, xb, xc]; simp
  obtain ⟨β, h | h⟩ := E.form H hd3
  · have := congrArg χ k2
    rw [h, map_mul, map_mul, map_mul, map_mul, sg, sg, sg, xa] at this
    exact absurd this (by decide)
  have xx := E.xx H
  have k3 : a * r * (c * b) ^ (-α) * (a * r) * (c * b) ^ β = (c * b) ^ e * (a * r) := by
    rw [E.conj_a H, neg_neg]
    have h3 : a * (c * b) ^ α * a * (c * b) ^ β * r * r = (c * b) ^ e * a * r := by
      rw [← k2, h]; simp only [mul_assoc]
    rwa [mul_assoc _ r r, E.sq, mul_one, mul_assoc _ a r] at h3
  have k4 : (c * b) ^ (-e) * (a * r) * (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) = 1 := by
    rw [show (c * b) ^ (-e) * (a * r) * (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) =
      (c * b) ^ (-e) * (a * r * (c * b) ^ (-α) * (a * r) * (c * b) ^ β) * (a * r) by
        simp only [mul_assoc], k3, show (c * b) ^ (-e) * ((c * b) ^ e * (a * r)) * (a * r) =
        (c * b) ^ (-e) * (c * b) ^ e * (a * r * (a * r)) by simp only [mul_assoc], ← zpow_add,
      neg_add_cancel, zpow_zero, one_mul, xx]
  have k5 : (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) * (c * b) ^ (-e) * (a * r) = 1 := by
    have h3 : (c * b) ^ (-α) * (a * r) * (c * b) ^ β * (a * r) * (c * b) ^ (-e) * (a * r) =
        ((c * b) ^ (-e) * (a * r))⁻¹ * ((c * b) ^ (-e) * (a * r) * (c * b) ^ (-α) * (a * r) *
          (c * b) ^ β * (a * r)) * ((c * b) ^ (-e) * (a * r)) := by group
    rw [h3, k4]; group
  have k6 := E.eq3 H xa xb xc k4
  have k7 := E.eq3 H xa xb xc k5
  rw [k7, ← k6] at k4
  -- `(s⁻ᵉ x)³ = 1`
  have k8 : (c * b) ^ (-e) * (a * r) * (c * b) ^ (-e) * ((a * r) * (c * b) ^ (-e) * (a * r)) = 1 := by
    simpa only [mul_assoc] using k4
  have k9 : a * r * (c * b) ^ (-e) * (a * r) * (a * r * (c * b) ^ e * (a * r)) = 1 := by
    rw [show a * r * (c * b) ^ (-e) * (a * r) * (a * r * (c * b) ^ e * (a * r)) =
      a * r * ((c * b) ^ (-e) * (a * r * (a * r)) * (c * b) ^ e) * (a * r) by simp only [mul_assoc],
      xx, mul_one, ← zpow_add, neg_add_cancel, zpow_zero, mul_one, xx]
  exact (eq_inv_of_mul_eq_one_right k9).trans (eq_inv_of_mul_eq_one_left k8).symm

omit [Finite G] xa xb xc in
/-- The hexagon relation in this form. -/
lemma Fl.tri_n : a * r * (c * b) ^ (n : ℤ) * (a * r) =
    (c * b) ^ (-(n : ℤ)) * (a * r) * (c * b) ^ (-(n : ℤ)) := by
  have hb : b = (c * b) ^ (-(n : ℤ)) * r := by
    rw [E.eq, ← zpow_natCast, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have h1 := H.braid
  have h2 : a * ((c * b) ^ (-(n : ℤ)) * r) * a =
      (c * b) ^ (-(n : ℤ)) * r * a * ((c * b) ^ (-(n : ℤ)) * r) := by rw [← hb]; exact h1
  rw [E.conj_a H]
  have h3 := congrArg (· * r) h2
  calc a * (c * b) ^ (-(n : ℤ)) * a = a * ((c * b) ^ (-(n : ℤ)) * r) * a * r := by
        simp only [mul_assoc]; rw [E.com, ← mul_assoc r r, E.sq, one_mul]
    _ = _ := h3
    _ = _ := by
        rw [mul_assoc _ r a, ← E.com]; simp only [mul_assoc, E.sq, mul_one]

omit [Finite G] in
/-- **The algebra behind "no rings".** -/
lemma Fl.no_ring {e : ℤ}
    (h1 : a * r * (c * b) ^ e * (a * r) = (c * b) ^ (-e) * (a * r) * (c * b) ^ (-e))
    (h2 : a * r * (c * b) ^ (e + n) * (a * r) = (c * b) ^ (-(e + n)) * (a * r) * (c * b) ^ (-(e + n))) :
    (c * b) ^ (2 * e + n) = 1 ∧ (c * b) ^ (e + 2 * n) = 1 := by
  have h3 := E.tri_n H
  have xx := E.xx H
  have conj := E.conj_a H
  have rot := E.rot H xa xb xc
  have hD : ∀ z : ℤ, (c * b) ^ z ∈ D := D.zpow_mem (D.mul_mem H.c_mem H.b_mem)
  set s := c * b
  set x := a * r
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left xx
  have k1 : s ^ (-e) * x * s ^ (-(e + n)) * x * s ^ (-(n : ℤ)) =
      s ^ (-(e + n)) * x * s ^ (-(e + n)) := by
    rw [← h2, zpow_add]
    calc s ^ (-e) * x * s ^ (-(e + n)) * x * s ^ (-(n : ℤ))
        = (s ^ (-e) * x * s ^ (-e)) * (s ^ (-(n : ℤ)) * x * s ^ (-(n : ℤ))) := by
          rw [neg_add, zpow_add]; simp only [mul_assoc]
      _ = x * s ^ e * (x * x) * s ^ (n : ℤ) * x := by rw [← h1, ← h3]; simp only [mul_assoc]
      _ = _ := by rw [xx, mul_one]; simp only [mul_assoc]
  have k2 : x * s ^ (-(e + n)) * x = s ^ (-(n : ℤ)) * x * s ^ (-e) := by
    have h4 := congrArg (fun t => s ^ e * t * s ^ (n : ℤ)) k1
    simp only [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at h4
    simp only [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at h4
    rw [h4]; congr 2 <;> congr 1 <;> ring
  have k3 : s ^ (e + n) * x * s ^ (e + n) = s ^ (-(n : ℤ)) * x * s ^ (-e) := by
    rw [← k2]
    have h4 := congrArg (·⁻¹) h2
    simp only [mul_inv_rev, ix, ← zpow_neg, neg_neg] at h4
    simpa only [mul_assoc] using h4.symm
  have k4 : x * s ^ (2 * e + n) * x = s ^ (-(e + 2 * n)) := by
    have h4 := congrArg (fun t => x * (s ^ (-(e + n)) * t * s ^ e)) k3
    have h5 : x * (s ^ (-(e + n)) * (s ^ (e + n) * x * s ^ (e + n)) * s ^ e) = s ^ (2 * e + n) := by
      simp only [mul_assoc, ← zpow_add]
      simp only [← mul_assoc, ← zpow_add]
      rw [mul_assoc x, neg_add_cancel, zpow_zero, one_mul, xx, one_mul]; congr 1; ring
    have h6 : x * (s ^ (-(e + n)) * (s ^ (-(n : ℤ)) * x * s ^ (-e)) * s ^ e) =
        x * s ^ (-(e + 2 * n)) * x := by
      simp only [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      simp only [← mul_assoc, ← zpow_add]
      congr 3; ring
    have h7 : s ^ (2 * e + n) = x * s ^ (-(e + 2 * n)) * x := by rw [← h5, ← h6]; exact h4
    rw [h7]
    calc x * (x * s ^ (-(e + 2 * n)) * x) * x = (x * x) * s ^ (-(e + 2 * n)) * (x * x) := by
          simp only [mul_assoc]
      _ = _ := by rw [xx, one_mul, mul_one]
  have k5 : s ^ (2 * e + n) = 1 := by
    have h4 := rot (-(2 * e + n)) (by rw [← conj]; rw [k4]; exact hD _)
    rwa [zpow_neg, inv_eq_one] at h4
  refine ⟨k5, ?_⟩
  rw [k5, mul_one, xx, zpow_neg, eq_comm, inv_eq_one] at k4
  exact k4

end algebra

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xa xb xc E R

variable [Finite G]

/-- **No rings.** The two ends of a band are not both in two bands. -/
theorem no_rings {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hp : Cm a b c D g i (nb a b (g k * (c * b) ^ j) false : G))
    (hq : Cm a b c D g i (nb a b (g k * (c * b) ^ j) true : G)) : False := by
  set u := g k * (c * b) ^ j with hu
  have hn := E.nm
  have hn0 := E.n0
  have hw := R.wide k
  have nsym : ∀ {p q : G ⧸ D}, Nb a D p q → Nb a D q p := by
    rintro p q ⟨z, h1, h2⟩
    exact ⟨z * a, h2, by rw [H.aa]; exact h1⟩
  -- `P_{k+1} = u (cb)^e a D`
  obtain ⟨z, z1, z2⟩ := adj_P H R k
  have hd : u⁻¹ * z ∈ D := QuotientGroup.eq.1 (by rw [hu, p_pow H, z1])
  obtain ⟨e, he⟩ := E.pt H (u := u) hd
  rw [mul_inv_cancel_left, z2] at he
  have hq' : ((nb a b u true : G) : G ⧸ D) = (u * (c * b) ^ (-(n : ℤ)) * a : G) := by
    have hb : b = (c * b) ^ (-(n : ℤ)) * r := by
      rw [E.eq, ← zpow_natCast, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
    change ((u * b * a : G) : G ⧸ D) = _
    have h3 : u * b * a = u * (c * b) ^ (-(n : ℤ)) * a * r := by
      calc u * b * a = u * ((c * b) ^ (-(n : ℤ)) * r) * a := by rw [← hb]
        _ = _ := by simp only [mul_assoc]; rw [E.com]
    rw [h3]
    exact QuotientGroup.mk_mul_of_mem _ E.mem
  obtain ⟨p', hp⟩ := hp (k + 1)
  obtain ⟨q', hq⟩ := hq (k + 1)
  have n1 := nsym (hp.nbr H xb xc E R)
  have n2 := nsym (hq.nbr H xb xc E R)
  rw [he] at n1 n2
  rw [hq', show u * (c * b) ^ e = u * (c * b) ^ (-(n : ℤ)) * (c * b) ^ (e + n) by
    rw [mul_assoc u, ← zpow_add]; congr 2; ring] at n2
  have t1 := E.tri H xa xb xc (u := u) n1
  have t2 := E.tri H xa xb xc n2
  obtain ⟨r1, r2⟩ := E.no_ring H xa xb xc t1 t2
  have r3 : (c * b) ^ (3 * n) = 1 := by
    have h3 : (c * b) ^ ((3 * n : ℕ) : ℤ) = ((c * b) ^ (e + 2 * n)) ^ (2 : ℤ) * ((c * b) ^ (2 * e + n))⁻¹ := by
      rw [← zpow_mul, ← zpow_neg, ← zpow_add]; congr 1; push_cast; ring
    rw [← zpow_natCast, h3, r1, r2]; simp
  have r4 : (c * b) ^ e = (c * b) ^ (n : ℤ) := by
    have h3 : (c * b) ^ e = (c * b) ^ (n : ℤ) * ((c * b) ^ (2 * e + n)) * ((c * b) ^ (e + 2 * n))⁻¹ := by
      rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
    rw [h3, r1, r2]; simp
  rw [r4, zpow_natCast] at he
  -- so `P_{k+1}` is on the hexagons `j + n` and `j + 2n`
  have red : ∀ N, N < 3 * orderOf (c * b) → ∃ l < orderOf (c * b), (c * b) ^ N = (c * b) ^ l ∧
      (N = l ∨ N = l + orderOf (c * b) ∨ N = l + 2 * orderOf (c * b)) := by
    intro N hN
    refine ⟨N % orderOf (c * b), Nat.mod_lt _ (by omega), (pow_mod_orderOf _ _).symm, ?_⟩
    have h3 := Nat.div_add_mod N (orderOf (c * b))
    have h4 : N / orderOf (c * b) < 3 := Nat.div_lt_of_lt_mul (by omega)
    generalize N / orderOf (c * b) = q at h3 h4
    interval_cases q <;> omega
  obtain ⟨l₁, l1, e1, c1⟩ := red (j + n) (by omega)
  obtain ⟨l₂, l2, e2, c2⟩ := red (j + n + n) (by omega)
  have o1 : On a b D (g (k + 1) : G ⧸ D) (hx a b (g k * (c * b) ^ l₁)) := by
    refine ⟨g k * (c * b) ^ l₁ * a, hx_a H _, ?_⟩
    rw [he, hu, ← e1, pow_add]; simp only [mul_assoc]
  have o2 : On a b D (g (k + 1) : G ⧸ D) (hx a b (g k * (c * b) ^ l₂)) := by
    refine ⟨g k * (c * b) ^ l₂ * b * a, by rw [hx_a H, hx_b H], ?_⟩
    rw [he, hu, ← e2, pow_add _ _ n]
    have h3 : g k * ((c * b) ^ (j + n) * (c * b) ^ n) * b * a =
        g k * (c * b) ^ j * (c * b) ^ n * a * r := by
      have h4 : g k * ((c * b) ^ (j + n) * (c * b) ^ n) * b * a =
          g k * (c * b) ^ (j + n) * ((c * b) ^ n * b) * a := by simp only [mul_assoc]
      rw [h4, ← E.eq, pow_add]; simp only [mul_assoc]; rw [E.com]
    rw [h3]; exact QuotientGroup.mk_mul_of_mem _ E.mem
  have b1 := both H xb xc E R l1 o1
  have b2 := both H xb xc E R l2 o2
  obtain ⟨q, hq3⟩ := orderOf_dvd_of_pow_eq_one r3
  have q3 : q < 3 := by
    by_contra h3
    have := Nat.mul_le_mul_left (orderOf (c * b)) (not_lt.1 h3)
    omega
  interval_cases q <;> omega

include I

/-- **The two ends of each cut edge are on one cycle.** -/
theorem heal2 {v : G} (hv : Cut a b c g i neg v) : Re a b c g i neg v (v * b) := by
  have C := cv H xb xc E R
  have solo : ∀ {u}, Cut a b c g i neg u → ¬ Cm a b c D g i (u : G ⧸ D) →
      Re a b c g i neg u (u * b) := fun {u} hu h => by
    refine full_cut H I xa xb xc C hu (fun w hw hwu => ?_) (H.pb _)
    by_contra hne
    obtain ⟨k, j, s, j', s', h0, hj, h0', hj', e1, e2, -⟩ := cut_two H xa xb xc E R hw hu hwu hne
    refine h fun l => ?_
    rw [← hwu]
    rcases t2 k l with rfl | rfl
    exacts [⟨_, j, s, h0, hj, e1, rfl⟩, ⟨_, j', s', h0', hj', e2, rfl⟩]
  have band : ∀ k j, 0 < j → j ≤ i k →
      Re a b c g i neg (g k * (c * b) ^ j * b * a) (g k * (c * b) ^ j * b * a * b) ∧
      Re a b c g i neg (g k * (c * b) ^ j * a) (g k * (c * b) ^ j * a * b) := by
    intro k j h0 hj
    obtain ⟨-, b1, b2⟩ := band_ends H I xa xb xc C h0 hj
    by_cases hp : Cm a b c D g i (nb a b (g k * (c * b) ^ j) false : G)
    · have hq := fun h => no_rings H xa xb xc E R h0 hj hp h
      have h1 := solo (u := g k * (c * b) ^ j * b * a) (Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩) hq
      exact ⟨h1, (b1.trans h1).trans b2.symm⟩
    · have h1 := solo (u := g k * (c * b) ^ j * a * b) (Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩)
        (by rw [H.pb]; exact hp)
      rw [H.bb] at h1
      exact ⟨(b1.symm.trans h1.symm).trans b2, h1.symm⟩
  rcases hv with ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · exact (band k j h0 hj).1
  · rw [H.bb]; exact (band k j h0 hj).2.symm
  · refine solo (Or.inr ⟨k, hk, rfl⟩) fun h => ?_
    obtain ⟨q, hq⟩ := h 0
    exact hq.off H xb xc E R (Or.inr ⟨k, hk, rfl⟩)

/-- **All elements of a point other than `P_0`, `P_1` are on one cycle.** -/
theorem full_off2 {x y : G} (hP : ∀ k, (x : G ⧸ D) ≠ g k) (h : (y : G ⧸ D) = x) :
    Re a b c g i neg x y :=
  full_heal H I xa xb xc (cv H xb xc E R) hP
    (fun _ hv _ => heal2 H I xa xb xc E R hv) h

end

end Reflection
