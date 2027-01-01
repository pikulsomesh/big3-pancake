import ThreeEven.Const
import ThreeLift.NoFlip

/-! No function grows by 1 under one turn around the points, if it vanishes on one whole point: a count modulo 2
(`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes Sys)
open ThreeRefl (Down nu π_nu al be oo tele_two conj_sign)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {φ : G →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {F : Type*} [Field F] [CharP F 2] {f : G → F}

section
variable (S : Down a b c D χ φ D' χ') (J : Invs a (a * b * a) c)
  (h : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include S

/-- The elements that `φ` maps to `D'` are those of `D`. -/
lemma mem_D {x : G} : φ x ∈ D' ↔ x ∈ D := by
  have e : D' = D.map φ := by
    rw [S.H'.D_eq, S.H.D_eq, MonoidHom.map_closure, Set.image_pair]
  have hK : φ.ker ≤ D := S.ker.trans (by
    rw [Subgroup.zpowers_le]; exact D.mul_mem S.H.b_mem S.H.c_mem)
  rw [e]
  exact ⟨fun h => Reflection.mem_of_map hK h, fun h => Subgroup.mem_map_of_mem φ h⟩

section
variable (fb : ∀ x, ¬ (hexes3 J h).Free (fun x => x ∈ D) x →
    f ((hexes3 J h).base (fun x => x ∈ D) (fun _ => True) x) = f x)
  (fs : ∀ x, (hexes3 J h).Free (fun x => x ∈ D) x →
    f x + (f (x * a) + (f (x * b * a * b) + (f (x * a * b) + (f (x * b * a) + f (x * b))))) = 0)
  (fP : ∀ x ∈ D, f x = 0)
include fb fP

/-- The three diagonals of a hexagon at `D`. -/
lemma hex_at {w : G} (hw : w ∈ D) :
    f w + f (w * b) + (f (w * a * b) + f (w * a * b * b)) + (f (w * b * a) + f (w * b * a * b)) = 0 := by
  have H := S.H
  have W := pat H J h
  have key : ∀ w ∈ D, f (w * a) = f (w * b * a * b) := fun w hw => by
    have h1 : w * a * a ∈ D := by rwa [H.aa]
    have h2 := fb (w * a) fun h3 => h3.2.1 h1
    have h3 : (hexes3 J h).base (fun x => x ∈ D) (fun _ => True) (w * a) = w * b * a * b := by
      rw [W.base_α (x := w * a) h1 trivial, ← be J h H]
      change w * a * a * (a * b * a) = _
      rw [H.aa]; rfl
    rw [← h2, h3]
  have h1 := key w hw
  have h2 := key (w * b) (D.mul_mem hw H.b_mem)
  rw [H.bb] at h2
  rw [H.bb, fP w hw, fP _ (D.mul_mem hw H.b_mem), h1, h2]
  linear_combination CharTwo.add_self_eq_zero (f (w * a * b)) + CharTwo.add_self_eq_zero (f (w * b * a * b))

include fs

/-- **The three diagonals of each hexagon have sum zero.** -/
lemma hex_zero (x : G) :
    f x + f (x * b) + (f (x * a * b) + f (x * a * b * b)) + (f (x * b * a) + f (x * b * a * b)) = 0 := by
  have H := S.H
  by_cases hF : (hexes3 J h).Free (fun x => x ∈ D) x
  · have h1 := fs x hF
    rw [H.bb]
    linear_combination h1
  · have h3 : x ∈ D ∨ x * a ∈ D ∨ x * b * a ∈ D := by
      by_contra h4
      push Not at h4
      refine hF ⟨h4.1, h4.2.1, fun h5 => h4.2.2 ?_⟩
      have h6 : x * b * a * b ∈ D := by rw [← be J h H]; exact h5
      exact (D.mul_mem_cancel_right H.b_mem).1 h6
    rcases h3 with h3 | h3 | h3
    · exact hex_at S J h fb fP h3
    · have h4 := hex_at S J h fb fP h3
      rw [H.aa, H.aba, H.bb, H.bb] at h4
      rw [H.bb]; linear_combination h4
    · have h4 := hex_at S J h fb fP h3
      have e : x * b * a * b * a = x * a * b := by rw [H.aba, H.bb]
      rw [H.aa, H.bb, e, H.bb] at h4
      rw [H.bb]; linear_combination h4

end

variable [Fintype G] [Fintype Q]

set_option maxHeartbeats 1000000 in
/-- **No flip.** The points are even in number. No function that is zero on the point `D`, constant on the links and on
the pairs of the pattern at `D`, and has sum zero on the other hexagons grows by 1 along `ν` off `D`. -/
theorem no_flip (hv : Even (Nat.card (Q ⧸ D'))) (fc : ∀ x, f (x * c) = f x)
    (fb : ∀ x, ¬ (hexes3 J h).Free (fun x => x ∈ D) x →
      f ((hexes3 J h).base (fun x => x ∈ D) (fun _ => True) x) = f x)
    (fs : ∀ x, (hexes3 J h).Free (fun x => x ∈ D) x →
      f x + (f (x * a) + (f (x * b * a * b) + (f (x * a * b) + (f (x * b * a) + f (x * b))))) = 0)
    (fP : ∀ x ∈ D, f x = 0) (f1 : ∀ x, x ∉ D → f (nu b c φ * x) = f x + 1) : False := by
  have h2 : ∀ z : F, z + z = 0 := CharTwo.add_self_eq_zero
  have H := S.H
  have hnu : nu b c φ ∈ D := by
    rw [nu]; exact D.pow_mem (D.mul_mem H.c_mem H.b_mem) _
  -- the sum over a diagonal is a function on the quotient
  have e0 : ∀ x y : G, φ x = φ y → f x + f (x * b) = f y + f (y * b) := by
    have h3 : ∀ x, f (nu b c φ * x) + f (nu b c φ * x * b) = f x + f (x * b) := fun x => by
      by_cases hx : x ∈ D
      · rw [fP _ (D.mul_mem hnu hx), fP _ hx, fP _ (D.mul_mem (D.mul_mem hnu hx) H.b_mem),
          fP _ (D.mul_mem hx H.b_mem)]
      · rw [f1 x hx, mul_assoc, f1 (x * b) fun h3 => hx ((D.mul_mem_cancel_right H.b_mem).1 h3)]
        linear_combination h2 1
    intro x y hxy
    obtain ⟨j, rfl⟩ := S.fib x y hxy
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', h3]
      exact ih (by rw [hxy, Function.iterate_succ_apply', map_mul, π_nu, one_mul])
  let σ : Q → G := Function.surjInv S.surj
  have hσ : ∀ y, φ (σ y) = y := Function.surjInv_eq S.surj
  let E : Q → F := fun y => f (σ y) + f (σ y * b)
  have hE : ∀ x, E (φ x) = f x + f (x * b) := fun x => e0 _ _ (hσ _)
  let A : Finset Q := Finset.univ.filter fun y => χ' y = 1
  have hA : ∀ y, y ∈ A ↔ χ' y = 1 := fun y => by simp [A]
  -- the sum by hexagons
  have e1 : ∑ y ∈ A, E y = 0 := by
    have h3 : ∀ w : Q, χ' w = 1 → ∑ y ∈ A, E (y * w) = ∑ y ∈ A, E y := fun w hw =>
      Finset.sum_equiv (Equiv.mulRight w) (fun y => by simp [hA, hw]) fun y _ => rfl
    have h4 : ∑ y ∈ A, (E y + E (y * (φ a * φ b)) + E (y * (φ b * φ a))) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      obtain ⟨x, rfl⟩ := S.surj y
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hE, hE, hE]
      exact hex_zero S J h fb fs fP x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3 _ (by rw [map_mul, S.xa', S.xb']; decide),
      h3 _ (by rw [map_mul, S.xa', S.xb']; decide), h2, zero_add] at h4
    exact h4
  -- the sum over one point
  have e2 : ∀ x : G, χ x = 1 → ∑ y ∈ A.filter (fun y : Q => (y : Q ⧸ D') = φ x), E y =
      ∑ j ∈ Finset.range (orderOf (φ c * φ b)), (f (x * (c * b) ^ (j + 1)) + f (x * (c * b) ^ (j + 1) * b)) := by
    intro x hx
    have M0 : 0 < orderOf (φ c * φ b) := orderOf_pos _
    have hset : (A.filter fun y : Q => (y : Q ⧸ D') = φ x) =
        (Finset.range (orderOf (φ c * φ b))).image fun j => φ (x * (c * b) ^ (j + 1)) := by
      ext y
      have ep : ∀ j, φ (x * (c * b) ^ j) = φ x * (φ c * φ b) ^ j := fun j => by rw [map_mul, map_pow, map_mul]
      simp only [Finset.mem_filter, hA, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨j, hj, rfl | rfl⟩ := mem_coset S.H' h4
        · cases j with
          | zero => exact ⟨orderOf (φ c * φ b) - 1, by omega, by
              rw [ep, Nat.sub_add_cancel M0, pow_orderOf_eq_one, pow_zero]⟩
          | succ j => exact ⟨j, by omega, ep _⟩
        · rw [map_mul _ _ (φ c), chi_pow S.xb' S.xc', S.χπ, hx, S.xc'] at h3
          exact absurd h3 (by decide)
      · rintro ⟨j, hj, rfl⟩
        rw [ep, chi_pow S.xb' S.xc', S.χπ, p_pow S.H']
        exact ⟨hx, rfl⟩
    rw [hset, Finset.sum_image fun j hj j' hj' h3 => ?_]
    · exact Finset.sum_congr rfl fun j _ => hE _
    · simp only [map_mul φ x, map_pow, map_mul φ c] at h3
      have h4 : φ x * (φ c * φ b) * (φ c * φ b) ^ j = φ x * (φ c * φ b) * (φ c * φ b) ^ j' := by
        rw [mul_assoc (φ x) (φ c * φ b), mul_assoc (φ x) (φ c * φ b), ← pow_succ', ← pow_succ']; exact h3
      exact pow_inj (b := φ b) (c := φ c) (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') h4
  -- a point other than `D` has sum 1
  have hpD : ∀ x : G, (φ x : Q ⧸ D') = ((1 : Q) : Q ⧸ D') ↔ x ∈ D := fun x => by
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, mem_D S]
  have hrep : ∀ p : Q ⧸ D', ∃ x : G, χ x = 1 ∧ (φ x : Q ⧸ D') = p := fun p => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨x, rfl⟩ := S.surj y
    rcases Int.units_eq_one_or (χ x) with h3 | h3
    · exact ⟨x, h3, rfl⟩
    · exact ⟨x * c, by rw [map_mul, h3, S.xc]; decide, by rw [map_mul, pc S.H']⟩
  have e3 : ∀ p : Q ⧸ D', p ≠ ((1 : Q) : Q ⧸ D') → ∑ y ∈ A.filter (fun y : Q => (y : Q ⧸ D') = p), E y + 1 = 0 := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hrep p
    have hxD : x ∉ D := fun h3 => hp ((hpD x).2 h3)
    have h3 : ∀ j ∈ Finset.range (orderOf (φ c * φ b)),
        f (x * (c * b) ^ (j + 1)) + f (x * (c * b) ^ (j + 1) * b) =
          f (x * (c * b) ^ (j + 1)) + f (x * (c * b) ^ j) := fun j _ => by
      rw [pow_b S.H, fc]
    have h4 : x * (c * b) ^ orderOf (φ c * φ b) = nu b c φ * x := by
      have hN : φ.ker.Normal := inferInstance
      exact (conj_sign (K₀ := φ.ker) S.H S.I S.xa S.xb S.xc S.ker x).1 hx _ (φ.mem_ker.2 π_nu)
    rw [e2 x hx, Finset.sum_congr rfl h3, tele_two fun j => f (x * (c * b) ^ j), pow_zero, mul_one, h4, f1 x hxD]
    linear_combination h2 (f x) + h2 1
  -- the point `D` has sum 0
  have e4 : ∑ y ∈ A.filter (fun y : Q => (y : Q ⧸ D') = ((1 : Q) : Q ⧸ D')), E y = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    obtain ⟨x, rfl⟩ := S.surj y
    have h3 := (hpD x).1 (Finset.mem_filter.1 hy).2
    rw [hE, fP _ h3, fP _ (D.mul_mem h3 H.b_mem), add_zero]
  have e6 : ∑ p : Q ⧸ D', ∑ y ∈ A.filter (fun y : Q => (y : Q ⧸ D') = p), E y = ∑ y ∈ A, E y := by
    convert Finset.sum_fiberwise A (fun y : Q => (y : Q ⧸ D')) E
  have e7 : ∑ p : Q ⧸ D', (∑ y ∈ A.filter (fun y : Q => (y : Q ⧸ D') = p), E y + 1) =
      ∑ y ∈ A.filter (fun y : Q => (y : Q ⧸ D') = ((1 : Q) : Q ⧸ D')), E y + 1 :=
    Finset.sum_eq_single _ (fun p _ hp => e3 p hp) fun h3 => absurd (Finset.mem_univ _) h3
  rw [Finset.sum_add_distrib, e6, e1, zero_add, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, e4, zero_add] at e7
  have e5 : ((Nat.card (Q ⧸ D') : ℕ) : F) = 0 := by
    obtain ⟨k, hk⟩ := hv
    rw [hk]; push_cast; exact h2 _
  exact one_ne_zero (e7.symm.trans e5)

end

end ThreeEven
