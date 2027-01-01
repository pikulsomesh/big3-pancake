import ReflTiny.Tree
import ReflLift.Final

/-! The tree of hexagons of `ReflFine.exists_tree`, as a statement about the 2-factor of the curve. -/

namespace ReflTiny

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- The numbers `m` for which the count works, if two points on a line have at most `L` common neighbours. -/
def Nice (m L : ℕ) : Prop :=
  (L ≤ 2 ∧ 41 ≤ m) ∨ (L ≤ 4 ∧ 51 ≤ m) ∨ (L ≤ 8 ∧ 105 ≤ m) ∨
    (85 ≤ m ∧ 18 * L + 21 ≤ m ∧ L * L + 8 * L + 32 ≤ m)

lemma Nice.cases {m L : ℕ} (h : Nice m L) :
    (∃ L' W, L ≤ L' ∧ 10 * L' + 4 < m + 2 ∧ Ok m L' W) ∨ (85 ≤ m ∧ 18 * L + 21 ≤ m ∧ L * L + 8 * L + 32 ≤ m) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · by_cases h3 : m ≤ 100
    · exact Or.inl ⟨2, 8, h1, by omega, Or.inl ⟨rfl, rfl, h2, h3⟩⟩
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      interval_cases L <;> omega
  · by_cases h4 : m ≤ 58
    · exact Or.inl ⟨4, 9, h1, by omega, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h2, h4⟩))⟩
    by_cases h3 : m ≤ 100
    · exact Or.inl ⟨4, 8, h1, by omega, Or.inr (Or.inl ⟨rfl, rfl, by omega, h3⟩)⟩
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      interval_cases L <;> omega
  · by_cases h3 : m ≤ 170
    · exact Or.inl ⟨8, 12, h1, by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h2, h3⟩))⟩
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      interval_cases L <;> omega
  · exact Or.inr h

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- **The tree**, for all numbers `m` that are covered. -/
theorem exists_tree' [Fintype (Cyl a b c g i neg)] {L : ℕ} (hL : ColCommon a D L)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nice (orderOf (c * b)) L) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TU (trh a b D) (bagC a b c D g i neg)),
      IsForest (ta (trh a b D) (bagC a b c D g i neg)) S ∧ 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by
  obtain ⟨L', W, hl, -, h⟩ | ⟨h1, h2, h3⟩ := hn.cases
  · exact exists_tree H I xa xb xc E R (ReflLift.col_mono hL hl) hD h hv
  · exact ReflFine.exists_tree H I xa xb xc E R hL hD h1 h2 h3 hv

/-- **The tree.** Untouched hexagons, one element for each, that join all cycles of the 2-factor of the
curve; twice their number is less than the number of cycles. -/
theorem exists_set {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (hn : Nice (orderOf (c * b)) L) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨S, hS, hc⟩ := exists_tree' H I xa xb xc E R hL hD hn hv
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

end ReflTiny
