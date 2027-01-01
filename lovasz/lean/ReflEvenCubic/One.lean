import ReflCubic.Main
import ReflEvenCubic.Geo

/-! The turn 1: `r = c` or `r = bcb` modulo `K₀`, so `ac` has order 2 modulo `K₀`. Then there are no bands, and no condition on common
neighbours is needed. -/

namespace ReflEvenCubic

set_option linter.unusedSectionVars false

open ReflCubic
open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open ReflFine hiding Sy toSy exists_forest
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ReflCubic
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
variable (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- **The bags.** -/
theorem toBagOne (h1 : i 0 = 0) (hD : Nat.card D = 2 * orderOf (c * b))
    (hn : Nat.Coprime n (orderOf (c * b))) :
    Bag (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (orderOf (c * b)) := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have w0 := R.wide 0
  have P0 : OnC a b c D g i neg (g 0 : G ⧸ D) := Or.inl ⟨0, rfl⟩
  have noC : ∀ p, ¬ Cm a b c D g i p := by
    intro p hp
    obtain ⟨q, j, t, j0, jl, -⟩ := hp 0
    omega
  have bag_ne : ∀ {p q}, p ∉ Cf a b c D g i neg → bagC a b c D g i neg q = bagC a b c D g i neg p →
      q = p ∨ Bd a b c D g i p q := by
    intro p q hp h
    rcases (ch_iff H I xa xb xc E R fun h' => hp (mem_Cf.2 h')).1 h with h | h | ⟨s, hs, -⟩
    exacts [Or.inl h, Or.inr h, absurd hs (noC s)]
  refine ⟨toMap H I xa xb xc E hD hn, bagC_surj H I xa xb xc E R, fun p hp => ?_, card_C H I xa xb xc E R,
    fun h4 => ?_, fun v => ?_, fun p q hpq h hp => ?_, ?_⟩
  · ext q
    rw [mem_fb, bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
  · -- a hexagon of the curve
    have hneg : ∃ k, neg k := by
      by_contra h
      push Not at h
      have h1 : Cf a b c D g i neg ⊆ {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
        intro p hp
        rcases mem_Cf.1 hp with ⟨k, rfl⟩ | ⟨k, hk, -⟩
        · rcases t2 0 k with rfl | rfl <;> simp
        · exact absurd hk (h k)
      have := (card_le_card h1).trans card_le_two
      omega
    obtain ⟨k, hk⟩ := hneg
    refine ⟨hx a b (g k * (c * b) ^ (i k + 1)), ?_⟩
    rw [trh_hx H]
    intro p hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rw [mem_Cf]
    rcases hp with rfl | rfl | rfl
    · exact Or.inl ⟨k, p_pow H _ _⟩
    · exact Or.inl ⟨k + 1, next_n H R hk⟩
    · exact Or.inr ⟨k, hk, rfl⟩
  · obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R v
    by_cases hp : p ∈ Cf a b c D g i neg
    · left; ext q; rw [mem_fb, bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
    right
    by_contra h
    push Not at h
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 h
    -- two bands at one point
    have key : ∀ q q', Bd a b c D g i p q → Bd a b c D g i p q' → q' = q := fun q q' h h' => by
      by_contra hne
      exact noC p (cm_of H xb xc E R h h' hne)
    have f := fun q (hq : q ∈ fb (bagC a b c D g i neg) (bagC a b c D g i neg p)) => bag_ne hp (mem_fb.1 hq)
    rcases f x hx with h1 | h1 <;> rcases f y hy with h2 | h2 <;> rcases f z hz with h3 | h3
    · exact hxy (h1.trans h2.symm)
    · exact hxy (h1.trans h2.symm)
    · exact hxz (h1.trans h3.symm)
    · exact hyz (key _ _ h3 h2)
    · exact hyz (h2.trans h3.symm)
    · exact hxz (key _ _ h3 h1)
    · exact hxy (key _ _ h2 h1)
    · exact hxy (key _ _ h2 h1)
  · rcases bag_ne hp h.symm with h1 | ⟨k, h1⟩
    · exact absurd h1.symm hpq
    · exact on_line H (BK.nb H I xa xb xc E R h1)
  · have h1 : (univ.filter fun p => p ∉ Cf a b c D g i neg ∧ ∃ q, q ≠ p ∧ bagC a b c D g i neg q =
        bagC a b c D g i neg p) ⊆ Mf a b c D g i 0 ∪ Mf a b c D g i 1 := by
      intro p hp
      obtain ⟨-, hp, q, hq, h⟩ := mem_filter.1 hp
      exact mem_M.2 ⟨q, (bag_ne hp h).resolve_left hq⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    omega

/-- **The tree.** -/
theorem tree_one (h1 : i 0 = 0) (hD : Nat.card D = 2 * orderOf (c * b))
    (hn : Nat.Coprime n (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := exists_forest (toBagOne H I xa xb xc E R h1 hD hn) hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflEvenCubic
