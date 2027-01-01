import ReflReduce.Hol
import ReflTiny.Nice
import ReflMini.Nice

/-! A tree of untouched hexagons with a hexagon whose corners are off the curve and off the bands, if there are many points. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- a point off the curve and off the bands -/
def Gd (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (p : G ⧸ D) : Prop :=
  (∀ k, p ≠ g k) ∧ ∀ v, Cut a b c g i neg v → (v : G ⧸ D) ≠ p

/-- A tree with a hexagon at three good points. -/
def Rainy (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) : Prop :=
  ∃ T : Finset G, (∀ e ∈ T, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
    JoinsV a b (cyl a b c g i neg) T ∧ Nat.card (Cyl a b c g i neg) = 2 * T.card + 1 ∧
    ∃ f ∈ T, ∀ y, y = f ∨ y = f * a ∨ y = f * b * a → Gd a b c D g i neg (y : G ⧸ D)

/-- a joining set has enough hexagons -/
lemma joins_card {V : Type*} [Finite V] {v : G → V} {T : Finset G} (h : JoinsV a b v T) : Nat.card V ≤ 2 * T.card + 1 := by
  by_cases hV : Nonempty V
  · obtain ⟨x⟩ := hV
    have := card_le (c₀ := fun e => v e) (c₁ := fun e => v (e * a)) (c₂ := fun e => v (e * b * a)) T.card T {x} rfl
      ⟨x, rfl⟩ (fun R _ hR => h R hR)
    rw [Set.ncard_singleton] at this; omega
  · rw [not_nonempty_iff] at hV
    rw [Nat.card_of_isEmpty]; omega

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- the points of the curve and of the bands -/
noncomputable def Wd (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) : Finset (G ⧸ D) :=
  Cf a b c D g i neg ∪ (Mf a b c D g i 0 ∪ Mf a b c D g i 1)

lemma gd_of {p : G ⧸ D} (h : p ∉ Wd a b c D g i neg) : Gd a b c D g i neg p := by
  have h1 : ¬ OnC a b c D g i neg p := fun h' => h (mem_union_left _ (mem_Cf.2 h'))
  have h2 : ¬ ∃ q, Bd a b c D g i p q := fun h' => h (mem_union_right _ (mem_M.2 h'))
  refine ⟨fun k hk => h1 (Or.inl ⟨k, hk⟩), fun v hv hvp => ?_⟩
  rcases cut_form H hv with ⟨k, hk, rfl⟩ | ⟨k, j, s, h0, hj, e, -⟩
  · exact h1 (Or.inr ⟨k, hk, hvp.symm⟩)
  · exact h2 ⟨_, k, j, s, h0, hj, hvp.symm.trans e, rfl⟩

lemma card_Wd {N : ℕ} (hN : ∀ k, i k + 1 = N) : (Wd a b c D g i neg).card ≤ 4 * N := by
  have h1 := card_union_le (Cf a b c D g i neg) (Mf a b c D g i 0 ∪ Mf a b c D g i 1)
  have h2 := card_union_le (Mf a b c D g i 0) (Mf a b c D g i 1)
  have h3 := ReflMap.card_C H I xa xb xc E R
  have h4 := card_Mf H xa xb xc E R 0
  have h5 := card_Mf H xa xb xc E R 1
  have := hN 0
  have := hN 1
  rw [Wd]; omega

lemma card_cyl : Nat.card (G ⧸ D) ≤ Nat.card (Cyl a b c g i neg) + (Wd a b c D g i neg).card := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have h1 : (univ \ Wd a b c D g i neg).card ≤ Fintype.card (Cyl a b c g i neg) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (bagC a b c D g i neg) (fun _ _ => mem_univ _) fun p hp q hq h => ?_
    have hp : p ∉ Wd a b c D g i neg := by simpa using hp
    have h1 : ¬ OnC a b c D g i neg p := fun h' => hp (mem_union_left _ (mem_Cf.2 h'))
    have h2 : ¬ ∃ q, Bd a b c D g i p q := fun h' => hp (mem_union_right _ (mem_M.2 h'))
    rcases (ch_iff H I xa xb xc E R h1).1 h.symm with h | h | ⟨s, -, h, -⟩
    exacts [h.symm, absurd ⟨_, h⟩ h2, absurd ⟨_, h⟩ h2]
  have h2 := card_sdiff_add_card_eq_card (subset_univ (Wd a b c D g i neg))
  rw [card_univ] at h2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; omega

/-- **Many points.** -/
theorem rainy_many {L N : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (hn : ReflTiny.Nice (orderOf (c * b)) L ∨ ReflMini.Nice (orderOf (c * b)) L) (hv : Even (Nat.card (G ⧸ D))) (hN : ∀ k, i k + 1 = N)
    (hm : 8 * (orderOf (c * b) * N) + 4 * N + 1 < Nat.card (G ⧸ D)) : Rainy a b c D g i neg := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨T, t1, t2, t3, t4⟩ := hn.elim (fun hn => ReflTiny.exists_set H I xa xb xc E R hL hD hn hv)
    fun hn => ReflMini.exists_set H I xa xb xc E R hL hD hn hv
  have t5 := joins_card t2
  refine ⟨T, t1, t2, by omega, ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : T.image (fun e => hx a b e) ⊆ (Wd a b c D g i neg).biUnion fun p => univ.filter fun h : Hx a b => p ∈ trh a b D h := by
    intro h hh
    obtain ⟨e, he, rfl⟩ := mem_image.1 hh
    obtain ⟨y, hy, hyg⟩ := hcon e he
    have h2 : (y : G ⧸ D) ∈ Wd a b c D g i neg := by
      by_contra h; exact hyg (gd_of H I xa xb xc E R h)
    refine mem_biUnion.2 ⟨_, h2, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rw [trh_hx H]
    simp only [tri, mem_insert, mem_singleton]
    rcases hy with rfl | rfl | rfl <;> simp
  have h2 := (card_le_card h1).trans card_biUnion_le
  rw [card_image_of_injOn fun e he e' he' h => t4 e he e' he' h, sum_congr rfl fun p _ => deg_hx H xb xc p, sum_const,
    smul_eq_mul] at h2
  have h3 := card_Wd H I xa xb xc E R hN
  have h4 := card_cyl H I xa xb xc E R
  have h5 := Nat.mul_le_mul_right (orderOf (c * b)) h3
  have h6 : 8 * (orderOf (c * b) * N) = 2 * (4 * N * orderOf (c * b)) := by ring
  omega
end

end ReflReduce
