import MixedLarge.PureEnd
import ChainsMod.Core

/-! A pure closed chain of three hexagons with least turn, below all mixed pair values, when
`D ∩ aDa = 1`: twin ears. As `MixedLarge.PureTree` and `MixedLarge.PureEnd`, but the two bags of the leaf
hexagon are deleted before the tree is made. -/

namespace OddLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open OverlapDense
open OddSharp hiding ears_or_normal
open OverlapDense (X₁ bag₁ U₁ bag_of_bag₁)
open MixedLarge (BestP)
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open Chains (err err_eq)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {sg : ZMod 3 → Bool}
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  (hE : ∀ k, neg k ↔ sg k = false) (hB : BestP a b c (fun k => i k + 1) sg) (I : Invs a b c)
  [Fintype G]
include H hF xa xb xc T B hE hB I

/-- **Twin ears, or a normal partition of the remaining bags.** -/
theorem ears_or_normal (hl : neg l₀) (hD : Nat.card D = 2 * orderOf (c * b)) {d M : ℕ} (hd : dn a b c D g i neg ≤ d)
    (hM : (Dbl a b c D g i).ncard ≤ M) (h6 : 1000000 ≤ orderOf (c * b))
    (hm : 1000 * (d + 8) + 800 * (M + 5) ≤ orderOf (c * b))
    (hrS : 300 * (4 * (d + 9) + 2 * (M + 4) + 2000) ≤ orderOf (c * b)) :
    (∃ col f, Ears a b c D col f) ∨
    ∃ (σ : Prop) (e : Sp a b c D g i neg l₀ σ → G) (K : Chx a b c D g i neg l₀ σ e)
      (z₀ : Sp a b c D g i neg l₀ σ) (f : G)
      (A : Fit a b D (Xd a b c D g i neg) (bag3 K H z₀) f),
      BagS (fun t : U₁ H K z₀ A => trh a b D t.1) (X₁ H K z₀ f) (bag₁ H K z₀ A)
        (lo (trh a b D) (X₁ H K z₀ f) (bag₁ H K z₀ A))
        (orderOf (c * b)) (d + 8 * (M + 4) + 8) (∑ k, i k) (d + 9) (M + 4) ∧
      (Finset.univ.filter fun t =>
        ¬ Usable (trh a b D) (X₁ H K z₀ f) (bag₁ H K z₀ A) t).card ≤ (d + 9) * orderOf (c * b) ∧
      Nonempty (Normal (bagsOf (fun t : U₁ H K z₀ A => trh a b D t.1) (bag₁ H K z₀ A))) ∧
      Fintype.card (Sp a b c D g i neg l₀ σ) ≤ M + 4 := by
  have main : ∀ σ : Prop, Odd (Nat.card (Vt a b c D g i neg l₀ σ)) →
      (∃ col f, Ears a b c D col f) ∨
      ∃ (e : Sp a b c D g i neg l₀ σ → G) (K : Chx a b c D g i neg l₀ σ e)
        (z₀ : Sp a b c D g i neg l₀ σ) (f : G)
        (A : Fit a b D (Xd a b c D g i neg) (bag3 K H z₀) f),
        BagS (fun t : U₁ H K z₀ A => trh a b D t.1) (X₁ H K z₀ f) (bag₁ H K z₀ A)
          (lo (trh a b D) (X₁ H K z₀ f) (bag₁ H K z₀ A))
        (orderOf (c * b)) (d + 8 * (M + 4) + 8) (∑ k, i k) (d + 9) (M + 4) ∧
      (Finset.univ.filter fun t =>
        ¬ Usable (trh a b D) (X₁ H K z₀ f) (bag₁ H K z₀ A) t).card ≤ (d + 9) * orderOf (c * b) ∧
        Nonempty (Normal (bagsOf (fun t : U₁ H K z₀ A => trh a b D t.1) (bag₁ H K z₀ A))) ∧
        Fintype.card (Sp a b c D g i neg l₀ σ) ≤ M + 4 := by
    intro σ hodd
    have cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ M + 4 :=
      (MixedLarge.card_sp_dbl H hF xa xb xc T B hE hB I ⟨l₀, hl⟩).trans (Nat.add_le_add_right hM _)
    rw [Nat.card_eq_fintype_card] at cS
    obtain ⟨e, K⟩ := MixedLarge.exists_chx_clean (l₀ := l₀) (σ := σ) H hF xa xb xc T B hE hB I hl (by omega)
    have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
      rw [rep_not (not_inner H xb xc T B fun k => third3 H xb xc T B hl)]
      exact dirtyU H xb xc T B hl
    let z₀ : Sp a b c D g i neg l₀ σ := ⟨_, _, dU, rfl⟩
    obtain ⟨BB, -⟩ := bagS_curve H xb xc T B K z₀ hF hD hd cS h6 (by linarith) (by linarith)
    have cY := card_Yc H xb xc T B (e := e)
    have cX : (Xd a b c D g i neg).card = dn a b c D g i neg := card_Xd
    -- the leaf hexagon
    obtain ⟨f, L, A⟩ := exists_leaf3 H xb xc T B K hF z₀ (Xd a b c D g i neg ∪ Yc e)
      (by have := Finset.card_union_le (Xd a b c D g i neg) (Yc e); omega)
      (fun p h => Finset.mem_union_left _ (mem_Xd.2 h))
      (fun p z s h => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, z, s, h⟩))
      (X₀ := Xd a b c D g i neg) Finset.subset_union_left
    have four : ∀ x, {p | p ∉ Xd a b c D g i neg ∧ bag3 K H z₀ p = x}.ncard ≤ 4 := fun x => by
      have := bag_four H xb xc T B K z₀ x
      rwa [bp, ← BagTree.ncard_setOf] at this
    obtain ⟨BB', bU⟩ : BagS (fun t : U₁ H K z₀ A => trh a b D t.1) (X₁ H K z₀ f) (bag₁ H K z₀ A)
        (lo (trh a b D) (X₁ H K z₀ f) (bag₁ H K z₀ A))
        (orderOf (c * b)) (d + 8 * (M + 4) + 8) (∑ k, i k) (d + 9) (M + 4) ∧
      (Finset.univ.filter fun t =>
        ¬ Usable (trh a b D) (X₁ H K z₀ f) (bag₁ H K z₀ A) t).card ≤ (d + 9) * orderOf (c * b) := by
      refine bagS_del (geoL H xb xc T) (deg_hx H xb xc) ?_ (ManyNeighbours.cut_hx H hF hD) BB
        (by omega) (bad_clean H xb xc T B K z₀ cS) (by linarith)
        (φ := Subtype.val) Subtype.val_injective (fun p hp => rbag_val _ hp)
        Finset.subset_union_left (grow_card four) ?_ (by linarith) (by linarith) hrS
      · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
          rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
        rwa [BagTree.nbrs_card' H hF hD] at h1
      · rintro ⟨w, h1, h2⟩
        obtain ⟨p, hp⟩ := Finset.card_pos.1 (BB.H.w14 w).1
        obtain ⟨h3, rfl⟩ := mem_bp.1 hp
        have h4 : p ∉ X₁ H K z₀ f := grow_not.2 ⟨h3, h1, h2⟩
        exact ⟨p, h4, Subtype.ext (rbag_val _ h4)⟩
    have hodd' : Odd (Fintype.card (Rest a b (bag3 K H z₀) f)) := by
      rw [← Nat.card_eq_fintype_card]
      have h1 := card_bags3 K H
      have h2 := A.card_rest H
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - Nat.card (Sp a b c D g i neg l₀ σ) - 1, by omega⟩
    rcases forest_or_normal Graphic.graphicParity
      (bagsOf (fun t : U₁ H K z₀ A => trh a b D t.1) (bag₁ H K z₀ A)) BB'.H.card3 hodd' with
      ⟨S, s1, s2⟩ | h
    · left
      obtain ⟨S', t1, t2, t3⟩ := ManyNeighbours.joins_of_forest H s1 s2
      obtain ⟨col, h⟩ := ears3 H I xa xb xc T B K hl z₀ L A (fun p h => mem_Xd.2 h) t1 t2 t3
      exact ⟨col, f, h⟩
    · exact Or.inr ⟨e, K, z₀, f, A, BB', bU, h, cS⟩
  have h1 := SmallTurns.card_split H I xa xb xc T B hl
  rcases Nat.even_or_odd (Nat.card (Vt a b c D g i neg l₀ False)) with h | h
  · exact (main True (by rw [h1]; exact h.add_one)).imp id fun h => ⟨True, h⟩
  · exact (main False h).imp id fun h => ⟨False, h⟩

/-- **Twin ears or an almost exact set**, for a chosen chain with at most `d` dirty points and at most
`M` points in two bands. No band contains a point of `Z`. -/
theorem ears_or_almost (hl : neg l₀) (hD : Nat.card D = 2 * orderOf (c * b)) {d M Q K : ℕ} (hd : dn a b c D g i neg ≤ d)
    (hM : (Dbl a b c D g i).ncard ≤ M) (hm : 1000 * (d + 8) + 800 * (M + 5) ≤ orderOf (c * b))
    (hQ : Q = 4 * (d + 9) + 2 * (M + 4) + 2000)
    (hK : K = 246 * (d + 9) + 100 * (M + 4) + 100000) (hKm : 10 * K ≤ orderOf (c * b))
    (hS : 8640 * (M + 4) ≤ orderOf (c * b)) :
    (∃ col f, Ears a b c D col f) ∨
    ∃ Z A : Finset (G ⧸ D), (∀ p q, Bd a b c D g i p q → p ∉ Z) ∧ Disjoint A Z ∧
      45 * err a b D Z ≤ (K + 1) * orderOf (c * b) ∧
      A.card ≤ 2 * ∑ k, i k + 6 * (M + 4) + Q ∧
      100 * (2 * orderOf (c * b)) ≤ 100 * A.card + 220 * Q ∧
      2 * Z.card ≤ A.card + 2 * Q ∧ A.card ≤ 2 * Z.card + 3 * Q ∧
      A.card + Z.card ≤ Fintype.card (G ⧸ D) ∧
      22 * Fintype.card (G ⧸ D) ≤ 22 * (A.card + Z.card) + K := by
  have h6 : 1000000 ≤ orderOf (c * b) := by linarith
  have h7 : 300 * (4 * (d + 9) + 2 * (M + 4) + 2000) ≤ orderOf (c * b) := by linarith
  rcases ears_or_normal H hF xa xb xc T B hE hB I hl hD hd hM h6 hm h7 with
    h | ⟨σ, e, K₀, z₀, f, Af, BB, bU, ⟨N⟩, cS⟩
  · exact Or.inl h
  right
  obtain ⟨Z, A, z1, h⟩ := Chains.almost (geoL H xb xc T) (deg_hx H xb xc)
    (ManyNeighbours.cut_hx H hF hD) BB N bU hS
    (bad_del (φ := Subtype.val) (fun p hp => rbag_val _ hp) Finset.subset_union_left
      (bad_clean H xb xc T B K₀ z₀ cS)) hQ hK hKm
  refine ⟨Z, A, fun p q h hp => ?_, ?_⟩
  · obtain ⟨h1', h2⟩ := z1 p hp
    obtain ⟨h1, k1, k2⟩ := grow_not.1 h1'
    rw [mem_Xd] at h1
    have h3 := clean_band h h1
    have h4 := bag3_of_cl K₀ H z₀ h1 h3 (cl_band h h1)
    have hq : q ∉ X₁ H K₀ z₀ f := grow_not.2 ⟨fun h => h3 (mem_Xd.1 h), h4 ▸ k1, h4 ▸ k2⟩
    have h5 : q = p := Finset.card_le_one.1 h2.le q
      (mem_bp.2 ⟨hq, (bag_of_bag₁ H K₀ z₀ Af hq h1').2 h4.symm⟩) p (mem_bp.2 ⟨h1', rfl⟩)
    obtain ⟨k, j, s, -, -, e1, e2⟩ := h
    exact nb_ne' H _ s (by rw [← e1, ← e2, h5])
  · unfold err
    exact_mod_cast h

end

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} [Fintype G]

/-- **A least pure chain below all mixed pair values** (`MixedLarge.hamilton_cycle_of_least_pure`): twin
ears if `|bc| ≥ 4292470`. -/
theorem ears_of_least_pure (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hD : Nat.card D = 2 * orderOf (c * b))
    {x : ℕ} (hx2 : 2 * x ≤ orderOf (c * b)) (hx : TC a b c x x x false false false)
    (hmin : ∀ p, TC a b c p p p false false false → x ≤ p)
    (hM : ∀ p y δ, TC a b c p p y (!δ) δ δ → x ≤ p) (hm : 4292470 ≤ orderOf (c * b)) :
    ∃ col f, Ears a b c D col f := by
  have x0 := hx.p0
  obtain ⟨g, B⟩ := bas_of_tc (α := fun _ => x) (e := fun _ => false) H xa xb xc hx
  have hB : BestP a b c (fun k => (fun _ : ZMod 3 => x - 1) k + 1) (fun _ => false) :=
    ⟨x, hx2, fun _ => Nat.sub_add_cancel x0, fun _ => rfl, hmin, hM⟩
  have hd := MixedLarge.dn_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB I
  have hM := MixedLarge.dbl_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB I
  rcases ears_or_almost (l₀ := 0) H hF xa xb xc T B (fun _ => Iff.rfl) hB I rfl hD hd hM (by omega)
    (Q := 2068) (K := 104090) (by norm_num) (by norm_num) (by omega) (by omega) with
    h | ⟨Z, A, z1, -, z2, z3, z4, z5, z6, z7, z8⟩
  · exact h
  exfalso
  have hsum : ∑ k : ZMod 3, (x - 1) = 3 * (x - 1) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [hsum] at z3
  obtain ⟨n, h1, h2⟩ := join3 H xb xc B (by decide : (0 : ZMod 3) ≠ 1)
  have k0 := Chains.exploded H xb xc T B z1 0
  have k1 := Chains.exploded H xb xc T B z1 1
  refine ChainsInt.pure_end H xb xc T (by omega) Z ?_ (pne3 H xb xc B (by decide : (0 : ZMod 3) ≠ 1))
    (mem_trh.2 h1) (mem_trh.2 h2)
    (S := Finset.univ.filter fun h => (g 0 : G ⧸ _) ∈ trh a b _ h ∧
      ∀ p ∈ trh a b _ h, p ≠ g 0 → p ∉ Z)
    (S' := Finset.univ.filter fun h => (g 1 : G ⧸ _) ∈ trh a b _ h ∧
      ∀ p ∈ trh a b _ h, p ≠ g 1 → p ∉ Z)
    (fun h hh => (Finset.mem_filter.1 hh).2) (fun h hh => (Finset.mem_filter.1 hh).2)
    (by omega) (by omega)
  rw [err_eq]
  have : (4292470 : ℤ) ≤ orderOf (c * b) := by exact_mod_cast hm
  push_cast at z2
  nlinarith

end

end OddLow
