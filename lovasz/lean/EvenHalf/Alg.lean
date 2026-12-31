import ReflEvenCore.Quot
import EvenHalf.Sum

/-! The group `K₀` of rotations in `D ∩ aDa` is inverted by the odd elements of `G`. For a reflection `r` in
`D ∩ aDa` with `(rb)² ∈ K₀` the commutator of `r` and `ab` lies in `K₀` and has order 1 or 3. In the second
case the number of points is divisible by 3. -/

namespace EvenHalf

open HardCase PathTheorem CoreLoop
open ReflEvenCore (mem_rot normal_K)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {K₀ : Subgroup G}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H I xa xb xc

/-- Even elements commute with the elements of `K₀`, and odd elements invert them. -/
lemma conj_K [Finite G] (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ D) {κ : G}
    (hκ : κ ∈ K₀) (x : G) : x * κ * x⁻¹ = κ ^ ((χ x : ℤˣ) : ℤ) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have hrot : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have hnorm := normal_K H I xa xb xc hK
  have bi : ∀ x ∈ Subgroup.zpowers (b * c), b * x * b⁻¹ = x⁻¹ := by
    intro x hx
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 hx
    rw [ib]; exact CoreWalk.conj_b (n := j) I
  have ci : ∀ x ∈ Subgroup.zpowers (b * c), c * x * c⁻¹ = x⁻¹ := by
    intro x hx
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 hx
    rw [ic]; exact CoreWalk.conj_c (n := j) I
  have ai : ∀ x ∈ K₀, a * x * a⁻¹ = x⁻¹ := by
    intro x hx
    have h1 := bi _ (hrot (hnorm.conj_mem x hx (b * a)⁻¹))
    have h4 : a = b * a * b * (b * a)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, H.braid]
    calc a * x * a⁻¹ = b * a * (b * ((b * a)⁻¹ * x * (b * a)⁻¹⁻¹) * b⁻¹) * (b * a)⁻¹ := by
          conv_lhs => rw [h4]
          group
      _ = x⁻¹ := by rw [h1]; group
  have hs : ∀ s ∈ ({a, b, c} : Set G), s * κ * s⁻¹ = κ⁻¹ ∧ χ s = -1 := by
    rintro s (rfl | rfl | rfl)
    exacts [⟨ai κ hκ, xa⟩, ⟨bi κ (hrot hκ), xb⟩, ⟨ci κ (hrot hκ), xc⟩]
  have hx : x ∈ Subgroup.closure {a, b, c} := by rw [H.gen]; trivial
  have step : ∀ y s, s ∈ ({a, b, c} : Set G) → y * κ * y⁻¹ = κ ^ ((χ y : ℤˣ) : ℤ) →
      y * s * κ * (y * s)⁻¹ = κ ^ ((χ (y * s) : ℤˣ) : ℤ) := by
    intro y s h ih
    obtain ⟨h1, h2⟩ := hs s h
    calc y * s * κ * (y * s)⁻¹ = y * (s * κ * s⁻¹) * y⁻¹ := by group
      _ = (y * κ * y⁻¹)⁻¹ := by rw [h1]; group
      _ = _ := by rw [ih, map_mul, h2]; simp
  induction hx using Subgroup.closure_induction_right with
  | one => simp
  | mul_right y _ s h ih => exact step y s h ih
  | mul_inv_cancel y _ s h ih =>
    have : s⁻¹ = s := by
      rcases h with rfl | rfl | rfl
      exacts [ia, ib, ic]
    rw [this]; exact step y s h ih

/-- The commutator. -/
lemma commutator_mem [Finite G]
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ D) {r : G} (hr : r ∈ D)
    (har : a * r * a ∈ D) (h2 : (r * b) ^ 2 ∈ K₀) :
    (a * b)⁻¹ * r * (a * b) * r⁻¹ ∈ K₀ ∧ ((a * b)⁻¹ * r * (a * b) * r⁻¹) ^ 3 = 1 := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have hb := H.b_mem
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (a * b)⁻¹ * r * (a * b) * r⁻¹ := ⟨_, rfl⟩
  rw [← hκ]
  have e1 : κ = b * (a * r * a) * b * r⁻¹ := by
    rw [hκ, mul_inv_rev, ia, ib]; simp only [mul_assoc]
  have e2 : a * κ * a = b * ((a * r * a)⁻¹ * (a * (r * b) ^ 2 * a)) * b * (a * r * a)⁻¹ := by
    have h3 : (a * r * a)⁻¹ * (a * (r * b) ^ 2 * a) = a * b * r * b * a := by
      rw [mul_inv_rev, mul_inv_rev, ia, sq]
      calc a * (r⁻¹ * a) * (a * (r * b * (r * b)) * a) = a * r⁻¹ * (a * a) * r * b * r * b * a := by group
        _ = _ := by rw [I.a2]; group
    have br := H.braid
    calc a * κ * a = (a * b * a) * r * (a * b * a) * a * r⁻¹ * a := by
          rw [e1]
          calc a * (b * (a * r * a) * b * r⁻¹) * a = a * b * a * r * (a * b * 1) * r⁻¹ * a := by group
            _ = _ := by rw [← I.a2]; group
      _ = b * (a * b * r * b * a) * b * (a * r * a)⁻¹ := by
          rw [br, mul_inv_rev, mul_inv_rev, ia]; group
      _ = _ := by rw [h3]
  have hκD : κ ∈ D := by
    rw [e1]; exact mul_mem (mul_mem (mul_mem hb har) hb) (inv_mem hr)
  have χκ : χ κ = 1 := by
    rw [hκ]; simp only [map_mul, map_inv, xa, xb]
    rcases Int.units_eq_one_or (χ r) with h | h <;> rw [h] <;> decide
  have hmem : κ ∈ K₀ := by
    refine (hK κ).2 ⟨mem_rot H I xa xb xc hκD χκ, ?_⟩
    rw [e2]
    exact mul_mem (mul_mem (mul_mem hb (mul_mem (inv_mem har) ((hK _).1 h2).2)) hb) (inv_mem har)
  refine ⟨hmem, ?_⟩
  have h3 := conj_K H I xa xb xc hK hmem (a * b)
  rw [map_mul, xa, xb] at h3
  have h4 : Commute (a * b) κ := by
    have : a * b * κ * (a * b)⁻¹ = κ := by rw [h3]; simp
    exact mul_inv_eq_iff_eq_mul.1 this
  have h5 : a * b * κ = r * (a * b) * r⁻¹ := by rw [hκ]; group
  have t3 : (a * b) ^ 3 = 1 := by
    have h1 : (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h1, ← H.braid]
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by group
      _ = a * (b * b) * a := by rw [I.a2]; group
      _ = 1 := by rw [I.b2, mul_one, I.a2]
  have h6 : (a * b * κ) ^ 3 = 1 := by rw [h5, conj_pow, t3, mul_one, mul_inv_cancel]
  rwa [h4.mul_pow, t3, one_mul] at h6

/-- `ab` moves every point, if the rotation group contains a normal subgroup of order 3. -/
lemma three_dvd [Finite G] {ζ : G} {k : ℕ} (hζ : (c * b) ^ k = ζ) (ho : orderOf (c * b) = 3 * k)
    (hn : (Subgroup.zpowers ζ).Normal) : 3 ∣ Nat.card (G ⧸ D) := by
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  have t3 : (a * b) ^ 3 = 1 := by
    have h1 : (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h1, ← H.braid]
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by group
      _ = a * (b * b) * a := by rw [I.a2]; group
      _ = 1 := by rw [I.b2, mul_one, I.a2]
  have hZD : Subgroup.zpowers ζ ≤ D := by
    rw [Subgroup.zpowers_le, ← hζ]; exact pow_mem (mul_mem H.c_mem H.b_mem) k
  let g : Function.End (G ⧸ D) := fun p => (a * b) • p
  have hg : ∀ j p, (g ^ j) p = (a * b) ^ j • p := by
    intro j
    induction j with
    | zero => intro p; rw [pow_zero, pow_zero, one_smul]; rfl
    | succ j ih =>
      intro p
      rw [pow_succ, pow_succ, mul_smul, ← ih]; rfl
  have h1 := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) (f := g) (by
    funext p; rw [pow_one, hg, t3, one_smul]; rfl)
  have h2 : Fintype.card (Function.fixedPoints g) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    have h3 : ((a * b * x : G) : G ⧸ D) = (x : G ⧸ D) := hp
    have h4 : x⁻¹ * (a * b) * x ∈ D := by
      have := QuotientGroup.eq.1 h3.symm
      rwa [← mul_assoc] at this
    have h5 := mem_rot H I xa xb xc h4 (by
      simp only [map_mul, map_inv, xa, xb]
      rcases Int.units_eq_one_or (χ x) with h | h <;> rw [h] <;> decide)
    rw [show b * c = (c * b)⁻¹ by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2],
      Subgroup.zpowers_inv] at h5
    obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 h5
    beta_reduce at hi
    have h6 : (c * b) ^ (i * 3) = 1 := by
      rw [pow_mul, hi]
      have := conj_pow (i := 3) (a := x⁻¹) (b := a * b)
      rw [inv_inv, t3, mul_one, inv_mul_cancel] at this
      exact this
    have h7 := orderOf_dvd_of_pow_eq_one h6
    rw [ho, mul_comm i] at h7
    obtain ⟨j, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h7
    rw [pow_mul, hζ] at hi
    have h8 := hn.conj_mem _ (Subgroup.npow_mem_zpowers ζ j) x
    rw [hi, show x * (x⁻¹ * (a * b) * x) * x⁻¹ = a * b by group] at h8
    refine H.a_notMem ?_
    have h9 := mul_mem (hZD h8) H.b_mem
    rwa [mul_assoc, I.b2, mul_one] at h9
  rw [h2] at h1
  rw [Nat.card_eq_fintype_card]
  exact (Nat.modEq_zero_iff_dvd).1 h1

end

end EvenHalf
