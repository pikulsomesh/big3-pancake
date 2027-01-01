import ReflFine.Tree
import ReflOddAll.Numbers

/-! The numbers of points of the cycles of the curve, under the weaker conditions of `ReflFine`. -/

namespace ReflLift

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore Finset
open ReflOddAll (ne ne_spec ne_cyl wt cyl_ne)
open ReflFine (Sy fb mem_fb TJ TW TS)
open ReflMap (At lnk mem_At bagC bagC_mk Cf Mf mem_Cf)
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
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

lemma tJ_card {v : V} (h : TJ bag M₀ M₁ v) : (fb bag v).card = 3 ∧ 2 ≤ (fb bag v ∩ M₀).card ∧
    2 ≤ (fb bag v ∩ M₁).card ∧ ∃ q ∈ M₀ ∩ M₁, bag q = v := by
  obtain ⟨y, x, x', y0, y1, x0, x1, x2, x3, e⟩ := h
  have n1 : y ≠ x := fun h => x1 (h ▸ y1)
  have n2 : y ≠ x' := fun h => x3 (h ▸ y0)
  have n3 : x ≠ x' := fun h => x1 (h ▸ x2)
  refine ⟨?_, ?_, ?_, y, mem_inter.2 ⟨y0, y1⟩, mem_fb.1 (by rw [e]; simp)⟩
  · rw [e, card_insert_of_notMem (by simp [n1, n2]), card_pair n3]
  · rw [← card_pair n1]; refine card_le_card fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    rw [e]; rcases hz with rfl | rfl <;> simp [y0, x0]
  · rw [← card_pair n2]; refine card_le_card fun z hz => ?_
    simp only [mem_insert, mem_singleton] at hz
    rw [e]; rcases hz with rfl | rfl <;> simp [y1, x2]

lemma tW_card {v : V} (h : TW tr bag L M₀ M₁ v) : (fb bag v).card = 2 ∧ 2 ≤ (fb bag v ∩ M₀).card := by
  obtain ⟨x, x', n, x0, -, x1, -, e, -⟩ := h
  rw [e]
  refine ⟨card_pair n, ?_⟩
  rw [← card_pair n]; refine card_le_card fun z hz => ?_
  refine mem_inter.2 ⟨hz, ?_⟩
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

lemma tS_card {v : V} (h : TS bag M₀ M₁ v) : (fb bag v).card = 1 := by
  obtain ⟨x, -, -, e⟩ := h
  rw [e, card_singleton]

lemma sy_fib (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) {p : P} (hp : p ∉ C) :
    1 ≤ (univ.filter fun q => bag q = bag p).card ∧ (univ.filter fun q => bag q = bag p).card ≤ 3 ∧
      ((univ.filter fun q => bag q = bag p).card = 3 → ∃ q ∈ M₀ ∩ M₁, bag q = bag p) := by
  change 1 ≤ (fb bag (bag p)).card ∧ (fb bag (bag p)).card ≤ 3 ∧ ((fb bag (bag p)).card = 3 → _)
  rcases H.ty (bag p) with h | h | h | h | h
  · exact absurd (by rw [← H.fC]; exact mem_fb.2 h) hp
  · have := tJ_card h; exact ⟨by omega, by omega, fun _ => this.2.2.2⟩
  · have := tW_card h; exact ⟨by omega, by omega, by omega⟩
  · have := tW_card h; exact ⟨by omega, by omega, by omega⟩
  · have := tS_card h; exact ⟨by omega, by omega, by omega⟩

/-- The number of bags. -/
lemma sy_bags (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) : Fintype.card P ≤ Fintype.card V + m := by
  have h1 : ∀ X : Finset P, ∑ v, (fb bag v ∩ X).card = X.card := fun X => by
    rw [card_eq_sum_card_fiberwise (f := bag) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun v _ => ?_
    congr 1; ext p; simp [fb, and_comm]
  have h2 : ∑ v, (fb bag v).card = Fintype.card P := by
    have := h1 univ
    simpa only [inter_univ, card_univ] using this
  have h3 : ∀ v, 2 * (fb bag v).card ≤ 2 + (fb bag v ∩ M₀).card + (fb bag v ∩ M₁).card +
      if v = bag P₀ then 6 else 0 := by
    intro v
    rcases H.ty v with h | h | h | h | h
    · have := H.C4
      rw [← H.fC, ← h] at this
      rw [ite_eq_left h]; omega
    · have := tJ_card h; omega
    · have := tW_card h; omega
    · have := tW_card h; omega
    · have := tS_card h; omega
  have h4 := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => h3 v
  simp only [← mul_sum, sum_add_distrib, h1, h2, sum_const, card_univ, smul_eq_mul, sum_ite_eq', mem_univ,
    ite_true] at h4
  have := H.cM
  omega

lemma sy_big (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) : m + 2 ≤ 2 * Fintype.card P := by
  have h1 := H.lnk_le univ P₀
  have h2 : lnk tr univ P₀ = m := by
    rw [← H.deg P₀, lnk, filter_eq_self.2 fun t ht => ?_]
    obtain ⟨q, hq, hne⟩ := exists_mem_ne (show 1 < (tr t).card by rw [H.card3]; omega) P₀
    exact ⟨q, hq, hne, mem_univ _⟩
  rw [h2, card_erase_of_mem (mem_univ _), card_univ] at h1
  have := Fintype.card_pos_iff.2 ⟨P₀⟩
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
    (hD : Nat.card (D.map θ) = 2 * orderOf (θ c * θ b)) (h85 : 85 ≤ orderOf (θ c * θ b))
    (h18 : 18 * L + 21 ≤ orderOf (θ c * θ b)) (hQ : L * L + 8 * L + 32 ≤ orderOf (θ c * θ b)) :
    (∀ z, z ≠ cyl a b c g i neg (g 0) → 1 ≤ wt a b c D g i neg z ∧ wt a b c D g i neg z ≤ 3) ∧
    Nat.card {z // z ≠ cyl a b c g i neg (g 0) ∧ wt a b c D g i neg z = 3} ≤ L ∧
    orderOf (θ c * θ b) + 2 ≤ 2 * Nat.card (G ⧸ D) ∧
    Nat.card (G ⧸ D) ≤ Nat.card (Cyl a b c g i neg) + orderOf (θ c * θ b) := by
  have HS := ReflFine.toSy Hq Iq ya yb yc E R hL hD h85 h18 hQ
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
    have h3 := ReflFine.mem_fb.1 (by rw [HS.fC]; exact h2)
    rw [hφ]; exact h3)
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw]
    have := sy_fib HS (hoff p hz)
    exact ⟨this.1, this.2.1⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (le_trans (card_le_card (t := ((Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0 ∩
      Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1).image fun q =>
        cyl a b c g i neg (ne b c D g i (φ.symm q)))) ?_) card_image_le) (by have := HS.cJ; omega)
    intro z hz
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw] at h2
    obtain ⟨q, h3, h4⟩ := (sy_fib HS (hoff p h1)).2.2 h2
    refine mem_image.2 ⟨q, h3, ?_⟩
    rw [same, Equiv.apply_symm_apply]; exact h4
  · have := sy_big HS
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_congr φ] at this
  · have : Fintype (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) := Fintype.ofFinite _
    have h1 := sy_bags HS
    have h2 : Fintype.card (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) ≤ Fintype.card (Cyl a b c g i neg) := by
      choose s hs using HS.surj
      refine Fintype.card_le_of_injective (fun z => cyl a b c g i neg (ne b c D g i (φ.symm (s z)))) fun z z' h => ?_
      have h3 := (same _ _).1 h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      rw [← hs z, ← hs z']; exact h3
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega

end

end ReflLift
