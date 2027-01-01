import ReflChain.Near
import ReflCore.Inst
import ReflMap.Tree
import ReflBlow.TwoPole
import OverlapDense.Strong

/-! The 2-factor of the curve through `P₀` and `P₁`: the tree of hexagons and the Hamilton cycle, if neighbours have few
common neighbours. No condition on the turn. -/

namespace ReflChain

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open OddSharp (geoL nbr mem_nbr)
open ReflFine hiding Sy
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

/-- **The conditions.** -/
theorem toSyC {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b)) :
    SyC (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mf a b c D g i 0) (Mf a b c D g i 1)
      (g 0 : G ⧸ D) (orderOf (c * b)) L := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have w0 := R.wide 0
  have P0 : OnC a b c D g i neg (g 0 : G ⧸ D) := Or.inl ⟨0, rfl⟩
  have adj : ∀ {p q}, q ∈ nbr (trh a b D) p → Nb a D p q := by
    intro p q h
    obtain ⟨h1, t, h2, h3⟩ := mem_nbr.1 h
    exact nb_of_on H h1.symm (mem_trh.1 h2) (mem_trh.1 h3)
  have cL : ∀ (p q : G ⧸ D) (S : Finset (G ⧸ D)), Nb a D p q →
      (∀ s ∈ S, Nb a D p s ∧ Nb a D q s) → S.card ≤ L := by
    intro p q S h h'
    refine le_trans ?_ (hL p q h)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun s hs => h' s hs) (Set.toFinite _)
  have hNN : ∀ k, ∀ S ∈ Mf a b c D g i k, (Mf a b c D g i k ∩ nbr (trh a b D) S).card ≤ L := fun k S hS =>
    cL (g k) S _ (Mf_nbr H xa xb xc E R hS) fun s hs => ⟨Mf_nbr H xa xb xc E R (mem_inter.1 hs).1,
      adj (mem_inter.1 hs).2⟩
  refine ⟨geoL H xb xc E, fun p => ?_, bagC_surj H I xa xb xc E R, mem_Cf.2 P0, card_C H I xa xb xc E R,
    fun p hp q => ?_, fun p hp h => ?_, fun p q hp hM h => ReflBlow.alone H I xa xb xc E R hp hM h,
    fun p hp => fib_M H I xa xb xc E R hp, fun p hp q hq h => ReflBlow.J_inj H I xa xb xc E R hp hq h, ?_, ?_, ?_,
    hNN 0, hNN 1, fun p q h => cL p q _ (adj h) fun s hs => ⟨adj (mem_inter.1 hs).1, adj (mem_inter.1 hs).2⟩,
    fun p => ?_, ?_, ?_, ReflSharp.Tw.cut_sixteen H E hD, ?_⟩
  · rw [At, ← deg_hx H xb xc p]
  · rw [bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
  · rcases mem_union.1 hp with hp | hp <;> exact Mf_off H xa xb xc E R hp (mem_Cf.1 h)
  · have := card_J2 H I xa xb xc E R hL; omega
  · omega
  · omega
  · have := ov_le H I xa xb xc E R hL p; omega
  · have := tot_le H I xa xb xc E R hL; omega
  · have := un_le' H I xa xb xc E R hL 0; omega
  · rw [← Reflection.nbrs_card2 H E hD, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _

/-- **One cycle.** -/
theorem one_cycle {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 60000 ≤ orderOf (c * b)) (hLm : 14280 + 88 * L ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := exists_tree (toSyC H I xa xb xc E R hL hD) hm hLm hodd
  have hrep : ∀ t : TU (trh a b D) (bagC a b c D g i neg), hx a b t.1.out = t.1 :=
    fun t => QuotientGroup.out_eq' t.1
  have hus : ∀ t : TU (trh a b D) (bagC a b c D g i neg), ∀ x, hx a b x = t.1 →
      cyl a b c g i neg x = bagC a b c D g i neg (x : G ⧸ D) := fun t x hx' =>
    cyl_bag H I xa xb xc E R fun k j h0 hj h =>
      us_ne H I xa xb xc E R t.2 k (by omega) (hx'.symm.trans h)
  suffices hs : (∀ e ∈ S.image fun t => t.1.out, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) (S.image fun t => t.1.out) ∧
      2 * (S.image fun t => t.1.out).card + 1 ≤ Fintype.card (Cyl a b c g i neg) by
    obtain ⟨col, hdone⟩ := OverlapDense.done_of_tree (v := cyl a b c g i neg) (S := S.image fun t => t.1.out)
      H.toHex I (ShortChains.col0_valid H (cv H xb xc E R)) (fun z => z.exists_rep)
      (fun x y => cyl_eq) hs.1 hs.2.1 hs.2.2
    exact ⟨col, hdone.valid, hdone.one⟩
  refine ⟨?_, ?_, ?_⟩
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
    omega

end

end ReflChain
