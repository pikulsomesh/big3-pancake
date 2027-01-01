import ThreeLift.Circle

/-! The hexagon in reserve if `|bc| = 5` and `r = (cb)² b` (`THIRD_ODD.md`). The points form an icosahedron.
The point that is next to `P₀` and `P₁` is on no hexagon that can be used, but the third point of the first hexagon is. -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (xb : χ b = -1) (E : Fl a b c D χ r n)
include H E

lemma pr (z : G) : ((z * r : G) : G ⧸ D) = z := QuotientGroup.mk_mul_of_mem z E.mem

lemma ra (z : G) : z * r * a = z * a * r := by rw [mul_assoc, ← E.com, ← mul_assoc]

lemma rr (z : G) : z * r * r = z := by rw [mul_assoc, E.sq, mul_one]

/-- Around a point the flags with the same sign lead to different points. -/
lemma flag_ne (y : G) {d d' : G} (hd : d ∈ D) (hd' : d' ∈ D) (hs : χ d = χ d') (hne : d ≠ d') :
    ((y * d * a : G) : G ⧸ D) ≠ (y * d' * a : G) := by
  intro h
  rcases E.flag H (x := y * d) (y := y * d') (by
    rw [QuotientGroup.mk_mul_of_mem _ hd, QuotientGroup.mk_mul_of_mem _ hd']) h with h1 | h1
  · exact hne (mul_left_cancel h1).symm
  · rw [mul_assoc] at h1
    have h2 := congrArg χ (mul_left_cancel h1)
    rw [map_mul, E.sg, hs] at h2
    rcases Int.units_eq_one_or (χ d') with h3 | h3 <;> rw [h3] at h2 <;> exact absurd h2 (by decide)

include xb in
lemma sg_br : χ (b * r) = 1 := by rw [map_mul, xb, E.sg]; decide

lemma br_mem (j : ℕ) : (b * r) ^ j ∈ D := D.pow_mem (D.mul_mem H.b_mem E.mem) j

lemma ord_br (h5 : orderOf (c * b) = 5) : orderOf (b * r) = 5 := by
  have e : r * b = (c * b) ^ n := by rw [E.eq, H.bb]
  have e' : b * r = ((c * b) ^ n)⁻¹ := by
    rw [← e, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left E.sq]
  have hp : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ fun h => ?_
  · rw [e', inv_pow, ← pow_mul, mul_comm, pow_mul, ← h5, pow_orderOf_eq_one, one_pow, inv_one]
  · rw [e', inv_eq_one] at h
    have h1 := Nat.le_of_dvd E.n0 (orderOf_dvd_of_pow_eq_one h)
    have := E.nm
    omega

include xb in
/-- Two neighbours of a point that are two steps apart around it are not next to each other. -/
lemma far_two [Finite G] (h5 : orderOf (c * b) = 5) (hL : ColCommon a D 2) (y : G) :
    ¬ Nb a D ((y * a : G) : G ⧸ D) ((y * (b * r) ^ 2 * a : G) : G ⧸ D) := by
  intro h
  have ho := ord_br H E h5
  have hN : ∀ j, Nb a D (y : G ⧸ D) ((y * (b * r) ^ j * a : G) : G ⧸ D) := fun j =>
    ⟨_, QuotientGroup.mk_mul_of_mem _ (br_mem H E j), rfl⟩
  have e4 : (b * r) ^ 4 = r * b := by
    have h0 : (b * r) ^ (4 + 1) = 1 := by rw [show 4 + 1 = orderOf (b * r) from ho.symm, pow_orderOf_eq_one]
    have h1 : (b * r) ^ 4 * (b * r) = r * b * (b * r) := by
      rw [← pow_succ, h0, mul_assoc, ← mul_assoc b b, H.b2, one_mul, E.sq]
    exact mul_right_cancel h1
  have n1 : Nb a D ((y * a : G) : G ⧸ D) ((y * (b * r) ^ 1 * a : G) : G ⧸ D) :=
    ⟨y * a * b, H.pb _, by rw [H.paba, pow_one, ← mul_assoc, ra H E, pr H E]⟩
  have n4 : Nb a D ((y * a : G) : G ⧸ D) ((y * (b * r) ^ 4 * a : G) : G ⧸ D) :=
    ⟨y * r * a * b, by rw [H.pb, ra H E, pr H E], by rw [H.paba, e4, ← mul_assoc]⟩
  have hne : ∀ j k, j < 5 → k < 5 → j ≠ k → ((y * (b * r) ^ j * a : G) : G ⧸ D) ≠ (y * (b * r) ^ k * a : G) :=
    fun j k hj hk hjk => flag_ne H E y (br_mem H E j) (br_mem H E k)
      (by rw [map_pow, map_pow, sg_br H xb E, one_pow, one_pow]) fun h1 => hjk (by
        rw [pow_inj_mod, ho] at h1; omega)
  have h1 := hL _ _ ⟨y, rfl, rfl⟩
  have h2 : ({((y * (b * r) ^ 1 * a : G) : G ⧸ D), ((y * (b * r) ^ 2 * a : G) : G ⧸ D),
      ((y * (b * r) ^ 4 * a : G) : G ⧸ D)} : Set (G ⧸ D)).ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨_, _, _, hne 1 2 (by omega) (by omega) (by omega), hne 1 4 (by omega) (by omega) (by omega),
      hne 2 4 (by omega) (by omega) (by omega), rfl⟩
  have h3 : ({((y * (b * r) ^ 1 * a : G) : G ⧸ D), ((y * (b * r) ^ 2 * a : G) : G ⧸ D),
      ((y * (b * r) ^ 4 * a : G) : G ⧸ D)} : Set (G ⧸ D)) ⊆
      {q | Nb a D (y : G ⧸ D) q ∧ Nb a D ((y * a : G) : G ⧸ D) q} := by
    rintro q (rfl | rfl | rfl)
    exacts [⟨hN 1, n1⟩, ⟨hN 2, h⟩, ⟨hN 4, n4⟩]
  have := Set.ncard_le_ncard h3 (Set.toFinite _)
  omega

/-- Only `1` and `r` commute with `r`. -/
lemma comm_r (h5 : orderOf (c * b) = 5) (hn : n = 2) {d : G} (hd : d ∈ D) (h : r * d = d * r) : d = 1 ∨ d = r := by
  have er : r = c * b * c := by
    rw [E.eq, hn, pow_two, show c * b * (c * b) * b = c * b * c * (b * b) by simp only [mul_assoc], H.b2, mul_one]
  have ob : orderOf (b * c) = 5 := by rw [← h5, ← orderOf_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
    inv_eq_of_mul_eq_one_left H.c2]
  have hrot : ∀ j : ℤ, r * (b * c) ^ j = (b * c) ^ j * r → (b * c) ^ j = 1 := by
    intro j hj
    have e1 : r * (b * c) * r⁻¹ = (b * c)⁻¹ := by
      rw [inv_eq_of_mul_eq_one_left E.sq, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2, er]
      calc c * b * c * (b * c) * (c * b * c) = c * b * c * b * (c * c) * b * c := by simp only [mul_assoc]
        _ = c * b * c * (b * b) * c := by rw [H.c2]; simp only [mul_assoc, one_mul]
        _ = c * b := by rw [H.b2, mul_one, mul_assoc, H.c2, mul_one]
    have e2 : (b * c) ^ j = ((b * c) ^ j)⁻¹ := by
      rw [← inv_zpow, ← e1, conj_zpow, hj, mul_inv_cancel_right]
    have e3 : (b * c) ^ (2 * j) = 1 := by
      rw [two_mul, zpow_add]; nth_rewrite 1 [e2]; exact inv_mul_cancel _
    rw [← orderOf_dvd_iff_zpow_eq_one, ob] at e3 ⊢
    push_cast at e3 ⊢
    omega
  rw [H.D_eq] at hd
  obtain ⟨j, rfl | rfl⟩ := (HardCase.mem_dihedral H.b2 H.c2).1 hd
  · exact Or.inl (hrot j h)
  · right
    have e1 : (b * c) ^ (j + 1) = (b * c) ^ j * c * r := by
      rw [zpow_add_one, er]
      simp only [← mul_assoc]; rw [mul_assoc ((b * c) ^ j) c c, H.c2, mul_one]
    have e2 : (b * c) ^ (j + 1) = 1 := hrot _ (by rw [e1, ← mul_assoc, h])
    rw [e1] at e2
    exact (eq_inv_of_mul_eq_one_left e2).trans (inv_eq_of_mul_eq_one_left E.sq)

end

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k)
  (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include H xb xc E R hn

/-- **The hexagon in reserve for `|bc| = 5`.** The third point of the first hexagon is on a hexagon whose two other points
are in no band and next to neither `P₀` nor `P₁`. -/
theorem reserve_five (h5 : orderOf (c * b) = 5) (hn2 : n = 2) (hL : ColCommon a D 2) :
    ∃ t : G, (pat H xb xc E R hn I' h').sys.Fr t ∧ (t : G ⧸ D) = (g 0 * b * r * b * a : G) ∧
      ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → ¬ OnC a b c D g i neg q ∧
        (∀ q', ¬ Bd a b c D g i q q') ∧ ∀ k, ¬ Nb a D (g k : G ⧸ D) q := by
  have ho := ord_br H E h5
  have hP1 : ((g 0 * a : G) : G ⧸ D) = g 1 := by
    rw [g_a H xb xc E R hn 0, ou_p H xb xc E R]; rfl
  obtain ⟨t₀, ht₀, -, hp₀, -, -, hX, -⟩ := first_hex_eq H xb xc E R hn I' h'
  rw [ht₀] at hp₀ hX
  have e5 : (b * r) ^ 5 = 1 := by rw [← ho, pow_orderOf_eq_one]
  obtain ⟨u, hu⟩ : ∃ u, u = g 0 * b * r * b * a := ⟨_, rfl⟩
  rw [← hu] at hX ⊢
  have hX' : ∀ k, (u : G ⧸ D) ≠ g k := fun k hk => hX (Or.inl ⟨k, hk⟩)
  -- the points around `u`
  have hP0 : ((u * a : G) : G ⧸ D) = g 0 := by rw [hu, H.aa, H.pb, hp₀]
  have hw : ((u * (b * r) ^ 2 * b * a : G) : G ⧸ D) = (u * (b * r) ^ 3 * a : G) := by
    rw [pow_succ (b * r) 2, ← mul_assoc, ← mul_assoc, ra H E, pr H E]
  have n1 : ¬ Nb a D (g 0 : G ⧸ D) ((u * (b * r) ^ 2 * a : G) : G ⧸ D) := by
    rw [← hP0]; exact far_two H xb E h5 hL u
  have n2 : ¬ Nb a D (g 0 : G ⧸ D) ((u * (b * r) ^ 3 * a : G) : G ⧸ D) := fun h => by
    have h1 := far_two H xb E h5 hL (u * (b * r) ^ 3)
    rw [mul_assoc u ((b * r) ^ 3) ((b * r) ^ 2), ← pow_add, e5, mul_one, hP0] at h1
    exact h1 (ReflMap.nb_symm H h)
  have s4 : (b * r) ^ 4 = r * b := by
    have h1 : (b * r) ^ 4 * (b * r) = r * b * (b * r) := by
      rw [← pow_succ, e5, mul_assoc, ← mul_assoc b b, H.b2, one_mul, E.sq]
    exact mul_right_cancel h1
  have bab : ∀ z : G, z * b * a * b = z * a * b * a := fun z => (H.aba z).symm
  have n3 : ¬ Nb a D (g 1 : G ⧸ D) ((u * (b * r) ^ 2 * a : G) : G ⧸ D) := fun h => by
    obtain ⟨v, hv⟩ : ∃ v, v = g 0 * b * r * a := ⟨_, rfl⟩
    have h1 := far_two H xb E h5 hL (v * (b * r) ^ 2)
    rw [mul_assoc v ((b * r) ^ 2) ((b * r) ^ 2), ← pow_add, s4] at h1
    have e1 : ((v * (b * r) ^ 2 * a : G) : G ⧸ D) = (u * (b * r) ^ 2 * a : G) := by
      have e2 : ∀ z : G, ((z * (b * r) ^ 2 * a : G) : G ⧸ D) = (z * b * r * b * a : G) := fun z => by
        rw [pow_two, ← mul_assoc, ← mul_assoc, ← mul_assoc, ra H E, pr H E]
      have e3 : u * b * r = v * b * r * a := by rw [hu, hv, bab, ← ra H E]
      rw [e2, e2, e3, H.paba]
    have e4 : ((v * (r * b) * a : G) : G ⧸ D) = g 1 := by
      rw [← mul_assoc, hv, ← ra H E, rr H E, H.aba, H.bb, H.pb, hP1]
    rw [e1, e4] at h1
    exact h1 (ReflMap.nb_symm H h)
  have n4 : ¬ Nb a D (g 1 : G ⧸ D) ((u * (b * r) ^ 3 * a : G) : G ⧸ D) := fun h => by
    obtain ⟨e, he, hew⟩ := h
    have left : ∀ s x y : G, (x : G ⧸ D) = y → ((s * x : G) : G ⧸ D) = (s * y : G) := fun s x y h => by
      rw [QuotientGroup.eq] at h ⊢; rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    -- the reflection that keeps `P₀`, `P₁` and the point `u (br)³ a`
    have hs : ∀ x, g 0 * r * (g 0)⁻¹ * (g 0 * x) = g 0 * r * x := fun x => by group
    have hW : u * (b * r) ^ 3 * a = g 0 * (b * r * b * r * a * b * r * b * a) := by
      have e1 : (b * r) ^ 3 = r * b * r * b := by
        have h1 : (b * r) ^ 3 * (b * r) = r * b * r * b * (b * r) := by
          rw [← pow_succ, s4, ← mul_assoc, mul_assoc (r * b * r) b b, H.b2, mul_one, mul_assoc (r * b) r r, E.sq, mul_one]
        exact mul_right_cancel h1
      rw [e1, hu]
      simp only [← mul_assoc]
      rw [← ra H E]
    have e6 : ∀ z : G, z * r * b * r * b * r = z * b * r * b * r * b := fun z => by
      have h1 : r * b * r * b * r = b * r * b * r * b := by
        have h2 : b * r * b * r * b * (r * b * r * b * r) = 1 := by
          rw [← e5]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        have h3 : b * r * b * r * b * (b * r * b * r * b) = 1 := by
          simp only [← mul_assoc]; rw [H.bb, rr H E, H.bb, rr H E, H.b2]
        exact mul_left_cancel (h2.trans h3.symm)
      simpa only [mul_assoc] using congrArg (z * ·) h1
    have h2 : ((g 0 * r * (g 0)⁻¹ * (e * a) : G) : G ⧸ D) = (e * a : G) := by
      rw [left _ _ _ hew, hW, hs, hew, hW]
      simp only [← mul_assoc]
      rw [e6, bab, ← ra H E, H.aba, H.pb]
    obtain ⟨d, hd⟩ : ∃ d, d = (g 0 * a)⁻¹ * e := ⟨_, rfl⟩
    have hdD : d ∈ D := by rw [hd]; exact QuotientGroup.eq.1 (hP1.trans he.symm)
    have hed : e = g 0 * (a * d) := by rw [hd]; group
    have h3 : ((g 0 * r * (g 0)⁻¹ * e : G) : G ⧸ D) = e := by
      rw [hed, hs, ← mul_assoc, ra H E, mul_assoc, ← mul_assoc (g 0), QuotientGroup.mk_mul_of_mem _ (D.mul_mem E.mem hdD),
        QuotientGroup.mk_mul_of_mem _ hdD]
    rcases E.flag H (x := e) (y := g 0 * r * (g 0)⁻¹ * e) h3.symm (by rw [← h2]; simp only [mul_assoc]) with h4 | h4
    · have h5 : r = 1 := by
        have h6 : g 0 * r * (g 0)⁻¹ = 1 := mul_right_cancel (h4.trans (one_mul e).symm)
        rwa [conj_eq_one_iff] at h6
      have h7 := E.sg
      rw [h5, map_one] at h7
      exact absurd h7 (by decide)
    · have h5' : r * d = d * r := by
        rw [hed, hs, ← mul_assoc, ra H E, mul_assoc (g 0 * a), mul_assoc (g 0), mul_assoc (g 0), mul_assoc a] at h4
        exact mul_left_cancel (mul_left_cancel h4)
      have h6 : ((e * a : G) : G ⧸ D) = g 0 := by
        rcases comm_r H E h5 hn2 hdD h5' with h7 | h7
        · rw [hed, h7, mul_one, H.aa]
        · rw [hed, h7, ← mul_assoc, ra H E, H.aa, pr H E]
      have h8 := flag_ne H E u (br_mem H E 3) D.one_mem (by rw [map_pow, sg_br H xb E, one_pow, map_one]) fun h9 => by
        have := orderOf_dvd_of_pow_eq_one h9
        rw [ho] at this; omega
      rw [mul_one, hP0, ← hew] at h8
      exact h8 h6
  have hq : ∀ q : G ⧸ D, q = (u * (b * r) ^ 2 * a : G) ∨ q = (u * (b * r) ^ 2 * b * a : G) →
      ∀ k, ¬ Nb a D (g k : G ⧸ D) q := by
    intro q hq k
    rcases t2 0 k with rfl | rfl <;> rcases hq with rfl | rfl
    · exact n1
    · rw [hw]; exact n2
    · exact n3
    · rw [hw]; exact n4
  have hoff : ∀ q : G ⧸ D, q = (u * (b * r) ^ 2 * a : G) ∨ q = (u * (b * r) ^ 2 * b * a : G) → ∀ k, q ≠ g k := by
    intro q hq' k hk
    have h3 := adj_P H R (k + 1)
    rw [(u1 k).2, ← hk] at h3
    exact hq q hq' (k + 1) h3
  have ht : ((u * (b * r) ^ 2 : G) : G ⧸ D) = u := QuotientGroup.mk_mul_of_mem _ (br_mem H E 2)
  refine ⟨u * (b * r) ^ 2, ⟨not_inC H xb xc E R hn fun k => by rw [ht]; exact hX' k, ?_, ?_, ?_⟩, ht, fun q hq' =>
    ⟨offC H R hn (hoff q hq'), fun q' hb => ?_, hq q hq'⟩⟩
  · exact not_inC H xb xc E R hn (hoff _ (Or.inl rfl))
  · rw [be I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb]; exact hoff _ (Or.inr rfl) k
  · rw [oo I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb, ht]; exact hX' k
  · obtain ⟨k, hb⟩ := hb
    exact hq q hq' k (hb.nbr H xb xc E R)

end

end ThreeRefl
