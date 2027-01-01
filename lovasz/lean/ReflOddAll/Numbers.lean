import ReflOddAll.Grow
import ReflOddAll.Region
import EvenLast.Trees
import ReflMap.Main

/-! The numbers of points of the cycles of the curve. They are found in the quotient `θ : G → Q` in which the
counting of `ReflMap` is done. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore Finset
open ReflMap (Sys At lnk mem_At bagC bagC_mk toSys Cf Mf mem_Cf)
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

lemma sys_fib (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) {p : P} (hp : p ∉ C) :
    1 ≤ (univ.filter fun q => bag q = bag p).card ∧ (univ.filter fun q => bag q = bag p).card ≤ 3 ∧
      ((univ.filter fun q => bag q = bag p).card = 3 → ∃ q ∈ M₀ ∩ M₁, bag q = bag p) := by
  have h1 : 1 ≤ (univ.filter fun q => bag q = bag p).card := card_pos.2 ⟨p, by simp⟩
  by_cases h : p ∈ M₀ ∪ M₁
  · have h2 := H.bagW p h
    have h3 : ((univ.filter fun q => bag q = bag p) ∩ (M₀ ∩ M₁)).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      obtain ⟨x1, x2⟩ := mem_inter.1 hx
      obtain ⟨y1, y2⟩ := mem_inter.1 hy
      exact H.bagJ x x2 y y2 ((mem_filter.1 x1).2.trans (mem_filter.1 y1).2.symm)
    have h4 := card_sdiff_add_card_inter (univ.filter fun q => bag q = bag p) (M₀ ∩ M₁)
    refine ⟨h1, by omega, fun h5 => ?_⟩
    obtain ⟨q, hq⟩ := card_pos.1 (show 0 < ((univ.filter fun q => bag q = bag p) ∩ (M₀ ∩ M₁)).card by omega)
    exact ⟨q, (mem_inter.1 hq).2, (mem_filter.1 (mem_inter.1 hq).1).2⟩
  · rw [mem_union, not_or] at h
    have h2 : (univ.filter fun q => bag q = bag p) = {p} := by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨H.sg p q hp h.1 h.2, fun h => by rw [h]⟩
    rw [h2, card_singleton]; exact ⟨le_rfl, by omega, fun h => by omega⟩

/-- The number of bags. -/
lemma sys_bags (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) : Fintype.card P ≤ Fintype.card V + m + 2 := by
  have h1 : ∑ p, ReflMap.om C M₀ M₁ P₀ p = Fintype.card V * 2 := by
    rw [← sum_fiberwise (s := univ) (g := bag), sum_congr rfl fun v _ => ReflMap.om_bag H v, sum_const, card_univ,
      smul_eq_mul]
  have h2 : ∀ p, 2 + (if p = P₀ then 2 else 0) ≤ ReflMap.om C M₀ M₁ P₀ p + (if p ∈ M₀ then 1 else 0) +
      (if p ∈ M₁ then 1 else 0) + (if p ∈ C then 2 else 0) := by
    intro p
    have h3 : p = P₀ → p ∈ C := fun h => h ▸ H.h0
    unfold ReflMap.om
    simp only [mem_inter, mem_union]
    split_ifs <;> first | omega | tauto
  have h3 := sum_le_sum fun p (_ : p ∈ (univ : Finset P)) => h2 p
  simp only [sum_add_distrib, h1] at h3
  have e : ∀ (Y : Finset P) (k : ℕ), (∑ p, if p ∈ Y then k else 0) = Y.card * k := by
    intro Y k
    rw [← sum_filter, sum_const, smul_eq_mul]; congr 2; ext; simp
  rw [e, e, e, sum_ite_eq' univ P₀, ite_eq_left (mem_univ _), sum_const, card_univ, smul_eq_mul] at h3
  have := H.C4; have := H.cM
  omega

lemma sys_big (H : Sys tr bag C M₀ M₁ P₀ P₁ m L) : m + 2 ≤ 2 * Fintype.card P := by
  have h1 := H.lnk_le univ P₀
  have h2 : lnk tr univ P₀ = m := by
    rw [← H.deg P₀, lnk, filter_eq_self.2 fun t ht => ?_]
    obtain ⟨q, hq, hne⟩ := exists_mem_ne (show 1 < (tr t).card by rw [H.card3]; omega) P₀
    exact ⟨q, hq, hne, mem_univ _⟩
  rw [h2, card_erase_of_mem (mem_univ _), card_univ] at h1
  have := Fintype.card_pos_iff.2 ⟨P₀⟩
  omega
end

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {θ : G →* Q} {χ : G →* ℤˣ}
  {χq : Q →* ℤˣ} {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- the number of points of a cycle -/
noncomputable def wt (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (z : Cyl a b c g i neg) : ℕ := Nat.card {p : G ⧸ D // cyl a b c g i neg (ne b c D g i p) = z}

section
variable [Fintype G] [Fintype Q] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (W : Wk a b c D χ g i neg) (hθ : Function.Surjective θ) (hK : θ.ker ≤ D)
  (Hq : Pts (θ a) (θ b) (θ c) (D.map θ)) (Iq : Invs (θ a) (θ b) (θ c)) (ya : χq (θ a) = -1)
  (yb : χq (θ b) = -1) (yc : χq (θ c) = -1)
  (Wq : Wk (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg)
include H I xa xb xc W

lemma cyl_ne (z : Cyl a b c g i neg) : ∃ p : G ⧸ D, cyl a b c g i neg (ne b c D g i p) = z := by
  induction z using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
  obtain ⟨u, h1, -, h2⟩ := rep_reach H I xa xb xc W y
  exact ⟨(u : G ⧸ D), (ne_cyl H I xa xb xc W h1).trans (cyl_eq.2 h2.symm)⟩

lemma wt_sum : ∑ᶠ z, wt a b c D g i neg z = Nat.card (G ⧸ D) := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← card_univ,
    card_eq_sum_card_fiberwise (f := fun p : G ⧸ D => cyl a b c g i neg (ne b c D g i p)) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [wt, Nat.card_eq_fintype_card, Fintype.card_subtype]

include hθ hK Hq Iq ya yb yc Wq

/-- **The numbers of points.** -/
theorem wt_facts {r : Q} {n L : ℕ} (E : Fl (θ a) (θ b) (θ c) (D.map θ) χq r n)
    (R : Ring (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg) (hL : ColCommon (θ a) (D.map θ) L)
    (hD : Nat.card (D.map θ) = 2 * orderOf (θ c * θ b)) (h8 : 800 ≤ orderOf (θ c * θ b))
    (hm : 8 * (L * L) + 192 * L + 352 ≤ orderOf (θ c * θ b)) :
    (∀ z, z ≠ cyl a b c g i neg (g 0) → 1 ≤ wt a b c D g i neg z ∧ wt a b c D g i neg z ≤ 3) ∧
    Nat.card {z // z ≠ cyl a b c g i neg (g 0) ∧ wt a b c D g i neg z = 3} ≤ L ∧
    orderOf (θ c * θ b) + 2 ≤ 2 * Nat.card (G ⧸ D) ∧
    Nat.card (G ⧸ D) ≤ Nat.card (Cyl a b c g i neg) + orderOf (θ c * θ b) + 2 := by
  have HS := toSys Hq Iq ya yb yc E R hL hD h8 hm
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
    rw [wt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (φ.subtypeEquiv fun q => same q p)
  have hoff : ∀ p, cyl a b c g i neg (ne b c D g i p) ≠ cyl a b c g i neg (g 0) →
      φ p ∉ Cf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg := fun p h1 h2 => h1 (by
    rw [← ne_cyl H I xa xb xc W (g_not_inner H xb xc W 0), same]
    refine (HS.bagC _ ?_ _).2 h2
    rw [hφ]; exact mem_Cf.2 (Or.inl ⟨0, rfl⟩))
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw]
    have := sys_fib HS (hoff p hz)
    exact ⟨this.1, this.2.1⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (le_trans (card_le_card (t := ((Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0 ∩
      Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1).image fun q =>
        cyl a b c g i neg (ne b c D g i (φ.symm q)))) ?_) card_image_le) HS.cJ
    intro z hz
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw] at h2
    obtain ⟨q, h3, h4⟩ := (sys_fib HS (hoff p h1)).2.2 h2
    refine mem_image.2 ⟨q, h3, ?_⟩
    rw [same, Equiv.apply_symm_apply]; exact h4
  · have := sys_big HS
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_congr φ] at this
  · have : Fintype (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) := Fintype.ofFinite _
    have h1 := sys_bags HS
    have h2 : Fintype.card (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) ≤ Fintype.card (Cyl a b c g i neg) := by
      choose s hs using HS.surj
      refine Fintype.card_le_of_injective (fun z => cyl a b c g i neg (ne b c D g i (φ.symm (s z)))) fun z z' h => ?_
      have h3 := (same _ _).1 h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      rw [← hs z, ← hs z']; exact h3
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega

end

end ReflOddAll
