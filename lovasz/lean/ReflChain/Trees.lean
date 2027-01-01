import ReflChain.Tree
import ReflCore.Tree
import ReflBlow.TwoPole

/-! Three trees for the 2-factor of the curve through `P₀` and `P₁`: for a short turn, for a turn not close to half the
order, and for any turn. -/

namespace ReflChain

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- From a forest with one class. -/
lemma all_of_forest {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {S : Finset T} (hS : IsForest τ S)
    (hc : 2 * S.card + 1 = Fintype.card V) (x y : V) : joinS τ (S : Set T) x y := by
  have h1 : classes (joinS τ (S : Set T)) = 1 := by
    rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
  have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
  exact Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- From lines and bags to elements and cycles. -/
theorem tree_of [Fintype (Cyl a b c g i neg)] {S : Finset (TU (trh a b D) (bagC a b c D g i neg))}
    (hS : ∀ x y, joinS (ta (trh a b D) (bagC a b c D g i neg)) (S : Set (TU (trh a b D) (bagC a b c D g i neg))) x y)
    (hc : 2 * S.card + 1 ≤ Fintype.card (Cyl a b c g i neg)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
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
    exact fun x y => h3 (hS x y)
  · have := card_image_le (s := S) (f := fun t => t.1.out)
    rw [Nat.card_eq_fintype_card]; omega
  · intro e he e' he' h
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    obtain ⟨t', -, rfl⟩ := mem_image.1 he'
    rw [hrep, hrep] at h
    rw [h]

/-- **Any turn.** -/
theorem tree_common {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 60000 ≤ orderOf (c * b)) (hLm : 14280 + 88 * L ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := exists_tree (toSyC H I xa xb xc E R hL hD) hm hLm hodd
  exact tree_of H I xa xb xc E R hS hc

/-- **A turn not close to half the order.** -/
theorem tree_wide {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (h85 : 1000 ≤ orderOf (c * b)) (hL28 : 28 ≤ L) (h18 : 20 * L + 21 ≤ orderOf (c * b))
    (hw : 2 * i 0 + 3 * L + 35 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨S, hS, hc⟩ := ReflCore.exists_tree H I xa xb xc E R hL hD h85 hL28 h18 hw hv
  have hc' : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by convert hc
  exact tree_of H I xa xb xc E R (all_of_forest hS hc') hc'.le

local notation "bg" => bagC a b c D g i neg
local notation "M0" => Mf a b c D g i 0
local notation "M1" => Mf a b c D g i 1
local notation "CC" => Cf a b c D g i neg

open ReflBlow in
/-- **A short turn.** -/
theorem tree_near (hD : Nat.card D = 2 * orderOf (c * b)) (hm : 160 ≤ orderOf (c * b))
    (h : 16 * i 0 + 48 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have hi : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have hP : (g 0 : G ⧸ D) ∈ CC := mem_Cf.2 (Or.inl ⟨0, rfl⟩)
  have hMC : ∀ p ∈ M0 ∪ M1, p ∉ CC := fun p hp h' => by
    rcases mem_union.1 hp with hp | hp <;> exact Mf_off H xa xb xc E R hp (mem_Cf.1 h')
  set X₀ := (CC).erase (g 0 : G ⧸ D) ∪ (M0 ∩ M1) with hX₀
  have hXn : ∀ {p}, p ∉ X₀ ↔ (p ∈ CC → p = (g 0 : G ⧸ D)) ∧ p ∉ M0 ∩ M1 := fun {p} => by
    rw [hX₀, mem_union, mem_erase, not_or]; tauto
  have c1 := card_J' H I xa xb xc E R
  have c2 : ((M0 ∪ M1) \ (M0 ∩ M1)).card + 2 * (M0 ∩ M1).card = 4 * i 0 := by
    have h1 := card_union_add_card_inter (M0) (M1)
    have h2 := card_sdiff_add_card_eq_card (inter_subset_union : M0 ∩ M1 ⊆ M0 ∪ M1)
    rw [cM, cM, hi] at h1
    omega
  have cX : X₀.card ≤ 3 + (M0 ∩ M1).card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    rw [card_erase_of_mem hP]
    have := card_C H I xa xb xc E R
    omega
  -- the bags of the curve and of the bands
  have b1 : ∀ p ∈ CC, ∀ q ∈ bp X₀ (bg) (bg p), q = (g 0 : G ⧸ D) := fun p hp q hq => by
    obtain ⟨h1, h2⟩ := mem_bp.1 hq
    exact (hXn.1 h1).1 (mem_Cf.2 ((bagC_on H I xa xb xc E R (mem_Cf.1 hp)).1 h2))
  have b2 : ∀ p ∈ M0 ∪ M1, bp X₀ (bg) (bg p) =
      (univ.filter fun q => bg q = bg p) \ (M0 ∩ M1) := fun p hp => by
    ext q
    rw [mem_bp, hXn, mem_sdiff, mem_filter]
    have : bg q = bg p → q ∉ CC := fun h1 h2 => hMC p hp
      (mem_Cf.2 ((bagC_on H I xa xb xc E R (mem_Cf.1 h2)).1 h1.symm))
    have := mem_univ q
    tauto
  have b3 : ∀ p, p ∉ CC → p ∉ M0 ∪ M1 → bp X₀ (bg) (bg p) ⊆ {p} := fun p h1 h2 q hq =>
    mem_singleton.2 (alone H I xa xb xc E R h1 h2 (mem_bp.1 hq).2)
  have two : ∀ x, (bp X₀ (bg) x).card ≤ 2 := by
    intro x
    obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R x
    by_cases h1 : p ∈ CC
    · exact (card_le_one.2 fun q hq q' hq' => (b1 p h1 q hq).trans (b1 p h1 q' hq').symm).trans (by omega)
    by_cases h2 : p ∈ M0 ∪ M1
    · rw [b2 p h2, fib_M H I xa xb xc E R h2]
    · exact (card_le_card (b3 p h1 h2)).trans (by simp)
  have surj : ∀ x, ∃ p, p ∉ X₀ ∧ bg p = x := by
    intro x
    obtain ⟨p, rfl⟩ := bagC_surj H I xa xb xc E R x
    by_cases h1 : p ∈ CC
    · refine ⟨(g 0 : G ⧸ D), hXn.2 ⟨fun _ => rfl, fun h => ?_⟩, ?_⟩
      · exact hMC _ (mem_union_left _ (mem_inter.1 h).1) hP
      · exact (bagC_on H I xa xb xc E R (mem_Cf.1 h1)).2 (mem_Cf.1 hP)
    by_cases h2 : p ∈ M0 ∪ M1
    · have h3 := b2 p h2
      have h4 : (bp X₀ (bg) (bg p)).card = 2 := by rw [h3, fib_M H I xa xb xc E R h2]
      obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < (bp X₀ (bg) (bg p)).card)
      exact ⟨q, mem_bp.1 hq⟩
    · exact ⟨p, hXn.2 ⟨fun h => absurd h h1, fun h => h2 (mem_union_left _ (mem_inter.1 h).1)⟩, rfl⟩
  -- the number of bags with two points
  have he : 2 * (univ.filter fun x => (bp X₀ (bg) x).card = 2).card ≤ ((M0 ∪ M1) \ (M0 ∩ M1)).card := by
    have h1 : ((univ.filter fun x => (bp X₀ (bg) x).card = 2).biUnion fun x => bp X₀ (bg) x) ⊆
        (M0 ∪ M1) \ (M0 ∩ M1) := by
      intro p hp
      obtain ⟨x, hx, hp⟩ := mem_biUnion.1 hp
      obtain ⟨p1, rfl⟩ := mem_bp.1 hp
      have hx := (mem_filter.1 hx).2
      refine mem_sdiff.2 ⟨?_, (hXn.1 p1).2⟩
      by_contra h2
      by_cases h1 : p ∈ CC
      · have := card_le_one.2 fun q hq q' hq' => (b1 p h1 q hq).trans (b1 p h1 q' hq').symm
        omega
      · have := card_le_card (b3 p h1 h2)
        rw [card_singleton] at this; omega
    refine le_trans (le_of_eq ?_) (card_le_card h1)
    rw [card_biUnion, sum_congr rfl fun x hx => (mem_filter.1 hx).2, sum_const, smul_eq_mul, mul_comm]
    intro x _ y _ hne
    exact disjoint_left.2 fun p h1 h2 => hne ((mem_bp.1 h1).2.symm.trans (mem_bp.1 h2).2)
  obtain ⟨S, hS, hc⟩ := tree_bags (bag := bg) H xb xc E hD surj two (e := 2 * i 0 - (M0 ∩ M1).card) (by omega) hm
    (by omega) (by omega) (by omega) hodd
  have hc' : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by convert hc
  let φ : {t : Hx a b // Usable (trh a b D) X₀ (bg) t} → TU (trh a b D) (bg) := fun t => ⟨t.1, t.2.2⟩
  refine tree_of H I xa xb xc E R (S := S.image φ) (fun x y => ?_) ?_
  · have h3 : joinS (fun t : {t : Hx a b // Usable (trh a b D) X₀ (bg) t} => (trh a b D t.1).image (bg)) (S : Set _) ≤
        joinS (ta (trh a b D) (bg)) ((S.image φ : Finset (TU (trh a b D) (bg))) : Set (TU (trh a b D) (bg))) := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, ht, hx, hy⟩
      exact joinS_of (mem_coe.2 (mem_image_of_mem φ (mem_coe.1 ht))) hx hy
    exact h3 (all_of_forest hS hc' x y)
  · have := card_image_le (s := S) (f := φ)
    omega

end

end ReflChain
