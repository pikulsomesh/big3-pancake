import ReflChain.Trees
import ReflLift.Numbers

/-! The numbers of points of the cycles of the curve, with no condition on common neighbours. -/

namespace ReflChain

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore Finset
open ReflOddAll (ne ne_spec ne_cyl wt cyl_ne)
open ReflMap (At lnk mem_At bagC bagC_mk Cf Mf mem_Cf card_Mf)
open EvenLast (onC_long same_cycles th_inner th_pt)
open Reflection (Cyl cyl cyl_eq t2 u1 Fl Ring)
open ManyNeighbours (trh)
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ : P} {m L : ℕ}

/-- the points of a bag with a band -/
lemma fib_sub (H : SyC tr bag C M₀ M₁ P₀ m L) {p q : P} (hp : p ∈ M₀ ∪ M₁) (h : bag q = bag p) : q ∈ M₀ ∪ M₁ := by
  by_contra hq
  have h1 : q ∉ C := fun h2 => H.dis p hp ((H.fbC q h2 p).1 h.symm)
  exact hq (H.sg q p h1 hq h.symm ▸ hp)

lemma fib_J (H : SyC tr bag C M₀ M₁ P₀ m L) {p : P} (hp : p ∈ M₀ ∪ M₁) :
    (univ.filter fun q => bag q = bag p).card = 2 + ((univ.filter fun q => bag q = bag p) ∩ (M₀ ∩ M₁)).card ∧
      ((univ.filter fun q => bag q = bag p) ∩ (M₀ ∩ M₁)).card ≤ 1 := by
  refine ⟨?_, card_le_one.2 fun x hx y hy => ?_⟩
  · have h1 := H.bagW p hp
    have h2 := card_sdiff_add_card_inter (univ.filter fun q => bag q = bag p) (M₀ ∩ M₁)
    omega
  · obtain ⟨x1, x2⟩ := mem_inter.1 hx
    obtain ⟨y1, y2⟩ := mem_inter.1 hy
    exact H.bagJ x x2 y y2 ((mem_filter.1 x1).2.trans (mem_filter.1 y1).2.symm)

lemma fib_one (H : SyC tr bag C M₀ M₁ P₀ m L) {p : P} (hC : p ∉ C) (hp : p ∉ M₀ ∪ M₁) :
    (univ.filter fun q => bag q = bag p).card = 1 := by
  rw [card_eq_one]
  refine ⟨p, ?_⟩
  ext q
  rw [mem_filter, mem_singleton]
  exact ⟨fun h => H.sg p q hC hp h.2, fun h => ⟨mem_univ _, by rw [h]⟩⟩

lemma sy_fib (H : SyC tr bag C M₀ M₁ P₀ m L) {p : P} (hp : p ∉ C) :
    1 ≤ (univ.filter fun q => bag q = bag p).card ∧ (univ.filter fun q => bag q = bag p).card ≤ 3 ∧
      ((univ.filter fun q => bag q = bag p).card = 3 → ∃ q ∈ M₀ ∩ M₁, bag q = bag p) := by
  by_cases hM : p ∈ M₀ ∪ M₁
  · obtain ⟨h1, h2⟩ := fib_J H hM
    refine ⟨by omega, by omega, fun h => ?_⟩
    obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < ((univ.filter fun q => bag q = bag p) ∩ (M₀ ∩ M₁)).card)
    obtain ⟨q1, q2⟩ := mem_inter.1 hq
    exact ⟨q, q2, (mem_filter.1 q1).2⟩
  · have := fib_one H hp hM
    exact ⟨by omega, by omega, by omega⟩

/-- The number of bags. -/
lemma sy_bags (H : SyC tr bag C M₀ M₁ P₀ m L) : 2 * Fintype.card P ≤ 2 * Fintype.card V + (M₀.card + M₁.card) + 6 := by
  have h1 : ∀ X : Finset P, ∑ v, ((univ.filter fun q => bag q = v) ∩ X).card = X.card := fun X => by
    rw [card_eq_sum_card_fiberwise (f := bag) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    congr 1; ext p; simp [and_comm]
  have h2 : ∑ v, (univ.filter fun q => bag q = v).card = Fintype.card P := by
    have := h1 univ
    simpa only [inter_univ, card_univ] using this
  have h3 : ∀ v, 2 * (univ.filter fun q => bag q = v).card ≤ 2 + ((univ.filter fun q => bag q = v) ∩ (M₀ ∪ M₁)).card +
      ((univ.filter fun q => bag q = v) ∩ (M₀ ∩ M₁)).card + if v = bag P₀ then 6 else 0 := by
    intro v
    by_cases hv : v = bag P₀
    · have h4 : (univ.filter fun q => bag q = v).card ≤ 4 :=
        (card_le_card fun q hq => (H.fbC P₀ H.h0 q).1 ((mem_filter.1 hq).2.trans hv)).trans H.C4
      rw [ite_eq_left hv]; omega
    obtain ⟨p, rfl⟩ := H.surj v
    have hC : p ∉ C := fun h => hv ((H.fbC P₀ H.h0 p).2 h)
    by_cases hM : p ∈ M₀ ∪ M₁
    · obtain ⟨h1, h2⟩ := fib_J H hM
      have h4 : (univ.filter fun q => bag q = bag p) ∩ (M₀ ∪ M₁) = univ.filter fun q => bag q = bag p :=
        inter_eq_left.2 fun q hq => fib_sub H hM (mem_filter.1 hq).2
      rw [h4]; omega
    · have := fib_one H hC hM; omega
  have h4 := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => h3 v
  simp only [← mul_sum, sum_add_distrib, h1, h2, sum_const, card_univ, smul_eq_mul, sum_ite_eq', mem_univ,
    ite_true] at h4
  have := card_union_add_card_inter M₀ M₁
  omega

end

section
variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {θ : G →* Q}
  {χq : Q →* ℤˣ} {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

variable [Fintype G] [Fintype Q] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (W : Wk a b c D χ g i neg) (hθ : Function.Surjective θ) (hK : θ.ker ≤ D)
  (Hq : Pts (θ a) (θ b) (θ c) (D.map θ)) (Iq : Invs (θ a) (θ b) (θ c)) (ya : χq (θ a) = -1)
  (yb : χq (θ b) = -1) (yc : χq (θ c) = -1)
  (Wq : Wk (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg)
include H I xa xb xc W

include H I xa xb xc W hθ hK Hq Iq ya yb yc Wq

/-- **The numbers of points.** -/
theorem wt_facts {r : Q} {n L : ℕ} (E : Fl (θ a) (θ b) (θ c) (D.map θ) χq r n)
    (R : Ring (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg) (hL : ColCommon (θ a) (D.map θ) L)
    (hD : Nat.card (D.map θ) = 2 * orderOf (θ c * θ b)) :
    (∀ z, z ≠ cyl a b c g i neg (g 0) → 1 ≤ wt a b c D g i neg z ∧ wt a b c D g i neg z ≤ 3) ∧
    Nat.card {z // z ≠ cyl a b c g i neg (g 0) ∧ wt a b c D g i neg z = 3} ≤ min L (i 0) ∧
    orderOf (θ c * θ b) ≤ Nat.card (G ⧸ D) ∧
    Nat.card (G ⧸ D) ≤ Nat.card (Cyl a b c g i neg) + 2 * i 0 + 3 := by
  have HS := toSyC Hq Iq ya yb yc E R hL hD
  have cM : ∀ k, (Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i k).card = 2 * i k := card_Mf Hq ya yb yc E R
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have hJ : (Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0 ∩
      Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1).card ≤ i 0 := by
    have h1 := ReflBlow.card_J' Hq Iq ya yb yc E R
    have h2 := card_union_add_card_inter (Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0)
      (Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1)
    have h3 := card_sdiff_add_card_eq_card (inter_subset_union : Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0 ∩
      Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1 ⊆ Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0 ∪
      Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1)
    rw [cM, cM] at h2
    omega
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points (D := D) hθ hK
  set B := bagC (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg with hB
  -- the bag of a point of the quotient
  have bag : ∀ p : G ⧸ D, ∃ x : G, (x : G ⧸ D) = p ∧ cyl a b c g i neg x = cyl a b c g i neg (ne b c D g i p) ∧
      ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x) ∧
      B (φ p) = cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg (θ x) := by
    intro p
    have h1 := ne_spec Hq Iq ya yb yc Wq (φ p)
    obtain ⟨x, hx⟩ := hθ (ne (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i (φ p))
    rw [← hx] at h1
    have h2 : (x : G ⧸ D) = p := φ.injective (by rw [hφ]; exact h1.2)
    refine ⟨x, h2, ?_, h1.1, ?_⟩
    · have := ne_cyl H I xa xb xc W (x := x) fun h => h1.1 (th_inner h)
      rw [h2] at this; exact this.symm
    · rw [← h1.2, hB]
      by_cases h3 : OnC (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg (θ x : Q ⧸ D.map θ)
      · rw [bagC, ite_eq_left h3]
        exact cyl_eq.2 (onC_long Hq Iq ya yb yc Wq h1.1 h3)
      · exact bagC_mk Hq Iq ya yb yc E R h3
  have same : ∀ p q : G ⧸ D, cyl a b c g i neg (ne b c D g i p) = cyl a b c g i neg (ne b c D g i q) ↔
      B (φ p) = B (φ q) := by
    intro p q
    obtain ⟨x, -, x1, x2, x3⟩ := bag p
    obtain ⟨y, -, y1, y2, y3⟩ := bag q
    rw [← x1, ← y1, x3, y3, cyl_eq, cyl_eq]
    exact (same_cycles H I xa xb xc W hθ hK Hq Iq ya yb yc Wq x2 y2).symm
  have hw : ∀ p, wt a b c D g i neg (cyl a b c g i neg (ne b c D g i p)) =
      (univ.filter fun q => B q = B (φ p)).card := fun p => by
    rw [ReflOddAll.wt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (φ.subtypeEquiv fun q => same q p)
  have hoff : ∀ p, cyl a b c g i neg (ne b c D g i p) ≠ cyl a b c g i neg (g 0) →
      φ p ∉ Cf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg := fun p h1 h2 => h1 (by
    rw [← ne_cyl H I xa xb xc W (g_not_inner H xb xc W 0), same]
    have h3 := (HS.fbC _ HS.h0 _).2 h2
    rw [hφ]; exact h3)
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw]
    have := sy_fib HS (hoff p hz)
    exact ⟨this.1, this.2.1⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (le_trans (card_le_card (t := ((Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0 ∩
      Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1).image fun q =>
        cyl a b c g i neg (ne b c D g i (φ.symm q)))) ?_) card_image_le) (le_min HS.cJ hJ)
    intro z hz
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw] at h2
    obtain ⟨q, h3, h4⟩ := (sy_fib HS (hoff p h1)).2.2 h2
    refine mem_image.2 ⟨q, h3, ?_⟩
    rw [same, Equiv.apply_symm_apply]; exact h4
  · have := HS.hP
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_congr φ] at this
  · have : Fintype (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) := Fintype.ofFinite _
    have h1 := sy_bags HS
    rw [cM, cM] at h1
    have h2 : Fintype.card (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) ≤ Fintype.card (Cyl a b c g i neg) := by
      choose s hs using HS.surj
      refine Fintype.card_le_of_injective (fun z => cyl a b c g i neg (ne b c D g i (φ.symm (s z)))) fun z z' h => ?_
      have h3 := (same _ _).1 h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      rw [← hs z, ← hs z']; exact h3
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega

end

end ReflChain
