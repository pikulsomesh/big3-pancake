import ReflFine.Tree
import ReflOddAll.Lift

/-! The tree of hexagons of `ReflFine`, as a statement about the 2-factor of the curve, and the lift for a curve
with `b`-turns if 3 does not divide the order of the kernel. -/

namespace ReflLift

set_option linter.unusedSectionVars false

section Tree

open ReflMap
open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- **The tree.** Untouched hexagons, one element for each, that join all cycles of the 2-factor of the
curve; twice their number is less than the number of cycles. -/
theorem tree {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (h85 : 85 ≤ orderOf (c * b)) (h18 : 18 * L + 21 ≤ orderOf (c * b))
    (hQ : L * L + 8 * L + 32 ≤ orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨S, hS, hc⟩ := ReflFine.exists_tree H I xa xb xc E R hL hD h85 h18 hQ hv
  have hrep : ∀ t : TU (trh a b D) (bagC a b c D g i neg), hx a b t.1.out = t.1 :=
    fun t => QuotientGroup.out_eq' t.1
  have hus : ∀ t : TU (trh a b D) (bagC a b c D g i neg), ∀ x, hx a b x = t.1 →
      cyl a b c g i neg x = bagC a b c D g i neg (x : G ⧸ D) := fun t x hx' =>
    cyl_bag H I xa xb xc E R fun k j h0 hj h =>
      us_ne H I xa xb xc E R t.2 k (by omega) (hx'.symm.trans h)
  refine ⟨S.image fun t => t.1.out, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact us_free H I xa xb xc E R (by rw [hrep]; exact t.2)
  · -- the tree joins all cycles
    intro Q hQ
    have h1 : classes (joinS (ta (trh a b D) (bagC a b c D g i neg)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (ta (trh a b D) (bagC a b c D g i neg)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ t.1.out (mem_image_of_mem _ he)
      have key : ∀ x ∈ ta (trh a b D) (bagC a b c D g i neg) t, Q (cyl a b c g i neg t.1.out) x := by
        intro x hx'
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx'
        rw [← hrep t, trh_hx H] at hp
        simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · rw [hus t _ (hrep t)]
        · rw [← hus t _ ((hx_a H _).trans (hrep t))]; exact q1
        · rw [← hus t _ ((hx_a H _).trans ((hx_b H _).trans (hrep t)))]; exact q2
      exact Q.trans (Q.symm (key x hxe)) (key y hye)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · have := card_image_le (s := S) (f := fun t => t.1.out)
    have h5 : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by convert hc
    rw [Nat.card_eq_fintype_card]; omega
  · intro e he e' he' h
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    obtain ⟨t', -, rfl⟩ := mem_image.1 he'
    rw [hrep, hrep] at h
    rw [h]

end


end Tree

section Lift

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset ReflOddAll
open Reflection (Cyl cyl cyl_eq t2 u1)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q} {χ : G →* ℤˣ}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {ζ g₀ : G} {t : ℤ}
  {S T : Finset Q}

/-- **The lift without the prime 3**, for a curve with `b`-turns: no condition on the number of points. -/
theorem one_cycle_no3 [Finite G] [Fintype Q] (X : Cxt a b c D π χ χq g i neg ζ g₀ t S) (hneg : neg 0)
    (h3 : ¬ 3 ∣ orderOf ζ) (hu : ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → ¬ (p : ℤ) ∣ t)
    (hv : 2 ∣ Nat.card (Q ⧸ D.map π))
    (hw : ∀ z, z ≠ cyq π a b c g i neg (g 0) → 1 ≤ wtq π a b c D g i neg z ∧ wtq π a b c D g i neg z ≤ 3) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : Fintype (Cyl (π a) (π b) (π c) g i neg) := Fintype.ofFinite _
  have q0 : orderOf ζ ≠ 0 := (orderOf_pos ζ).ne'
  obtain ⟨m, n, hq, h1, h2⟩ := split_primes (fun p => 5 ≤ p) q0
  have m0 : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq ▸ q0))
  have l1 : ∃ col, Lv π a b c g i neg ζ ∅ m col := by
    refine X.next (empty_subset _) one_pos (one_dvd m) (Dvd.intro _ hq.symm) (fun p pp hp x₀ h h' => ?_)
      (fun p pp hp => Or.inr (Or.inl ⟨hneg, rfl, hu p pp ?_⟩)) X.start
    · rw [Nat.div_one] at hp
      have h4 := h1 p pp hp
      rw [npt_off X cn_empty h] at h'
      have h5 := hw (cyq π a b c g i neg x₀) fun h5 => h (rl_v h5)
      have := Nat.le_of_dvd (by omega) h'
      omega
    · rw [Nat.div_one] at hp; exact hq ▸ hp.mul_right _
  refine X.finish (X.next subset_rfl m0 (Dvd.intro _ hq.symm) dvd_rfl
    (fun _ _ _ x₀ h => (h (rl_all X.s2 _ _)).elim) (fun p pp hp => ?_) (X.more (empty_subset _) subset_rfl l1))
  rw [hq, Nat.mul_div_cancel_left _ m0] at hp
  have h4 := h2 p pp hp
  have hpq : p ∣ orderOf ζ := hq ▸ hp.mul_left _
  have h5 : p ≠ 4 := fun h => by rw [h] at pp; exact absurd pp (by norm_num)
  have h6 : p ≠ 3 := fun h => h3 (h ▸ hpq)
  have := pp.two_le
  obtain rfl : p = 2 := by omega
  exact Or.inr (Or.inr ⟨rfl, hu 2 pp hpq, by rw [npt_all X]; exact hv⟩)

end Lift

end ReflLift
