import StraightThree.Normal
import StraightOdd.System

/-! Three hexagons at every point: the system of the free hexagons of a symmetric system of points
(`STRAIGHT_THREE.md`, section 1). -/

namespace StraightThree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Straight
open StraightOdd (cf Wt)
open ExplodeSharp (pw)
open Classical

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {P₀ : Q}

/-- What is asked of the point `P₀`: no point is on a free hexagon with each of the two points of a
pair, and no free hexagon has points of two pairs. -/
structure Apart (Z : Hexes E) (pt : E → Q) (P₀ : Q) : Prop where
  one : ∀ p q q', Pr Z pt P₀ q q' → ∀ g g', P₀ ∉ tri Z pt g → P₀ ∉ tri Z pt g' →
    p ∈ tri Z pt g → q ∈ tri Z pt g → p ∈ tri Z pt g' → q' ∈ tri Z pt g' → False
  two : ∀ p p' q q', Pr Z pt P₀ p p' → Pr Z pt P₀ q q' → q ≠ p → q ≠ p' → ∀ g, P₀ ∉ tri Z pt g →
    p ∈ tri Z pt g → q ∈ tri Z pt g → False

lemma mem_tv {A : VV Z pt P₀} {t : TT Z pt P₀} : A ∈ tv t ↔ ∃ p ∈ tri Z pt t.1, p ∈ A.1 := by
  simp [tv]

section
variable (H : PS Z pt 3)
include H

lemma pr_of_ne {A : VV Z pt P₀} {p q : Q} (hp : p ∈ A.1) (hq : q ∈ A.1) (h : q ≠ p) :
    Pr Z pt P₀ p q := by
  rw [(mem_V H hp).2, mem_cls] at hq
  exact hq.resolve_left h

/-- Two vertices are on at most one free hexagon. -/
lemma cod_six (ha : Apart Z pt P₀) {A B : VV Z pt P₀} (hAB : A ≠ B) :
    (univ.filter fun t => A ∈ tv t ∧ B ∈ tv t).card ≤ 6 := by
  simp only [mem_tv]
  rw [cardT (P := fun g => (∃ p ∈ tri Z pt g, p ∈ A.1) ∧ ∃ p ∈ tri Z pt g, p ∈ B.1) _ inferInstance]
  have hne : ∀ {p q : Q}, p ∈ A.1 → q ∈ B.1 → q ≠ p := fun hp hq h => hAB (V_eq H hp (h ▸ hq))
  rcases eq_empty_or_nonempty (univ.filter fun g : E =>
    P₀ ∉ tri Z pt g ∧ (∃ p ∈ tri Z pt g, p ∈ A.1) ∧ ∃ p ∈ tri Z pt g, p ∈ B.1) with h0 | ⟨g₀, h0⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  obtain ⟨-, hg₀, ⟨p₀, hp₀, hA₀⟩, q₀, hq₀, hB₀⟩ := mem_filter.1 h0
  refine le_trans (card_le_card (t := univ.filter fun g => p₀ ∈ tri Z pt g ∧ q₀ ∈ tri Z pt g)
    fun g hg => ?_) (H.cod_le (hne hA₀ hB₀).symm)
  obtain ⟨-, hg, ⟨p, hp, hA⟩, q, hq, hB⟩ := mem_filter.1 hg
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_cases h1 : p = p₀
  · subst h1
    by_cases h2 : q = q₀
    · subst h2; exact ⟨hp, hq⟩
    · exact (ha.one p q₀ q (pr_of_ne H hB₀ hB h2) g₀ g hg₀ hg hp₀ hq₀ hp hq).elim
  · have h3 := pr_of_ne H hA₀ hA h1
    by_cases h2 : q = q₀
    · subst h2
      exact (ha.one q p₀ p h3 g₀ g hg₀ hg hq₀ hp₀ hq hp).elim
    · exact (ha.two p₀ p q₀ q h3 (pr_of_ne H hB₀ hB h2) (hne hA₀ hB₀) (hne hA hB₀) g₀ hg₀ hp₀
        hq₀).elim

/-- Every free hexagon is there six times. -/
lemma fibre (ha : Apart Z pt P₀) (t : TT Z pt P₀) :
    (univ.filter fun s => tv s = tv t).card = 6 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 (by rw [tv_card H t]; decide : 1 < (tv t).card)
    refine le_trans (card_le_card fun s hs => ?_) (cod_six H ha hAB)
    have h1 : tv s = tv t := (mem_filter.1 hs).2
    exact mem_filter.2 ⟨mem_univ _, h1 ▸ hA, h1 ▸ hB⟩
  · rw [← Hexes.card_hex Z t.1]
    have h1 : ∀ x ∈ Z.hex t.1, P₀ ∉ tri Z pt x := fun x hx => by rw [H.tri_hex hx]; exact t.2
    refine card_le_card_of_injOn (fun x => if h : P₀ ∉ tri Z pt x then ⟨x, h⟩ else t) (fun x hx => ?_)
      fun x hx y hy h => ?_
    · have hx := mem_coe.1 hx
      dsimp only
      rw [dite_eq_left (h1 x hx)]
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      ext A
      rw [mem_tv, mem_tv]
      dsimp only
      rw [H.tri_hex hx]
    · dsimp only at h
      rw [dite_eq_left (h1 x hx), dite_eq_left (h1 y hy)] at h
      exact congrArg TT.fl h

end

/-- **The system of the free hexagons**, if every point is on three hexagons. -/
theorem toSys3 (H : PS Z pt 3) {cr : E → Prop} {Γ : Type*} [Group Γ] [MulAction Γ Q]
    (S : Symm Z pt cr 3 Γ) (ha : Apart Z pt P₀) :
    Sys3 (trv (tv (Z := Z) (pt := pt) (P₀ := P₀))) ww := by
  have hf := fibre H ha
  obtain ⟨d1, -⟩ := StraightOdd.degcod H (P₀ := P₀) (by omega)
  have hw : ∀ A : VV Z pt P₀, ww A = 1 ∨ ww A = 2 := fun A => (V_cases H A).imp (·.1) (·.1)
  have hdeg : ∀ A : VV Z pt P₀, (univ.filter fun S : Tr (tv (Z := Z) (pt := pt) (P₀ := P₀)) =>
      A ∈ trv _ S).card = ww A + 2 := by
    intro A
    have h1 := d1 A
    have h2 : (univ.filter fun t => A ∈ tv t).card = 6 * (univ.filter fun S : Tr (tv (Z := Z)
      (pt := pt) (P₀ := P₀)) => A ∈ trv _ S).card := card_tr hf (fun S => A ∈ S) _ _
    rcases hw A with h | h <;> rw [h] at h1 ⊢ <;> omega
  have hcod : ∀ A B : VV Z pt P₀, A ≠ B → (univ.filter fun S : Tr (tv (Z := Z) (pt := pt) (P₀ := P₀)) =>
      A ∈ trv _ S ∧ B ∈ trv _ S).card ≤ 1 := by
    intro A B hAB
    have h1 := cod_six H ha hAB
    have h2 : (univ.filter fun t => A ∈ tv t ∧ B ∈ tv t).card = 6 * (univ.filter fun S : Tr (tv
      (Z := Z) (pt := pt) (P₀ := P₀)) => A ∈ trv _ S ∧ B ∈ trv _ S).card :=
        card_tr hf (fun S => A ∈ S ∧ B ∈ S) _ _
    omega
  have h3 : ∀ S : Tr (tv (Z := Z) (pt := pt) (P₀ := P₀)), (trv _ S).card = 3 := by
    rintro ⟨_, t, rfl⟩; exact tv_card H t
  have h2 : pw (ww (Z := Z) (pt := pt) (P₀ := P₀)) univ = 3 := sum_two H
  refine ⟨h3, hw, hdeg, hcod, h2, ?_, fun A h4 h5 => ?_⟩
  · -- four triples at a vertex of weight two share nothing else
    obtain ⟨A, hA⟩ := card_pos.1 (by rw [sum_two H (P₀ := P₀)]; decide :
      0 < (univ.filter fun A : VV Z pt P₀ => ww A = 2).card)
    have hA : ww A = 2 := (mem_filter.1 hA).2
    have h4 := hdeg A
    rw [hA] at h4
    have h5 : ((univ.filter fun S : Tr (tv (Z := Z) (pt := pt) (P₀ := P₀)) =>
        A ∈ trv _ S).biUnion fun S => (trv _ S).erase A).card = 8 := by
      rw [card_biUnion fun S hS S' hS' hne => ?_, sum_const_nat (m := 2) fun S hS => ?_, h4]
      · rw [card_erase_of_mem (mem_filter.1 hS).2, h3]
      · refine disjoint_left.2 fun B hB hB' => hne ?_
        obtain ⟨hBA, hB⟩ := mem_erase.1 hB
        exact card_le_one.1 (hcod A B hBA.symm) S
          (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2, hB⟩) S'
          (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS').2, (mem_erase.1 hB').2⟩)
    have h6 := card_le_univ ((univ.filter fun S : Tr (tv (Z := Z) (pt := pt) (P₀ := P₀)) =>
        A ∈ trv _ S).biUnion fun S => (trv _ S).erase A)
    omega
  · -- cuts
    have h6 : 6 * 6 ≤ cut Z pt (A.biUnion VV.pts) := by
      refine H.cut_general S (k := 3) (by omega) (by omega) (by omega) (fun B hB _ hB2 => ?_) _
        ((card_union_V H A).symm ▸ h4) ((Nat.add_le_add_right h5 1).trans (compl_V H A))
      have h7 := H.cut_ge B
      rcases (by omega : B.card = 3 ∨ B.card = 4) with h | h <;> rw [h] at h7 <;> omega
    have h7 := cut_V H A
    have h8 : (univ.filter fun t => (∃ x ∈ tv (Z := Z) (pt := pt) (P₀ := P₀) t, x ∈ A) ∧
        ∃ x ∈ tv t, x ∉ A).card = 6 * cf (trv (tv (Z := Z) (pt := pt) (P₀ := P₀))) A :=
      card_tr hf (fun S => (∃ x ∈ S, x ∈ A) ∧ ∃ x ∈ S, x ∉ A) _ _
    omega

end StraightThree
