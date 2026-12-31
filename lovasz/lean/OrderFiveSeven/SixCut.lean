import OrderFiveSeven.Cut
import HardCase.LoopTwo

/-! |ac| = |bc| = 7: the cut condition of `HardCase.forest_of_cuts` for six points, if exactly two triples have two points
among the six points and one outside. -/

namespace OrderFiveSeven

universe u

open Tits Tiling HardCase Finset OrderSix
open Classical

variable {hl : 4 ≤ 7} {hm : 5 ≤ 7} {W : Type} [Group W] {cs : CoxeterSystem (triM 7 7 hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {T : Tab} {V E : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- the elements of a triple with two points in `Z`, and with the point `w` -/
noncomputable def pairAt (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (w : G ⧸ D) : Finset G :=
  univ.filter fun g => g ∈ twoZ (tri a b D) Z ∧ w ∈ tri a b D g

/-- six points; at most two triples have exactly two points in `Z`, they contain `w₁` and `w₂` -/
structure SixZ (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (w₁ w₂ : G ⧸ D) : Prop where
  card : Z.card = 6
  n1 : w₁ ∉ Z
  n2 : w₂ ∉ Z
  ne : w₁ ≠ w₂
  c1 : (pairAt a b D Z w₁).card = 6
  c2 : (pairAt a b D Z w₂).card = 6
  two : ∀ g ∈ twoZ (tri a b D) Z, ∀ p ∈ tri a b D g, p ∉ Z → p = w₁ ∨ p = w₂

/-- the elements that are counted in the cut condition -/
noncomputable def cutF (a b : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ B) ∧ ((∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z) ∨ g ∈ twoZ (tri a b D) Z)

lemma mem_twoZ' {D : Subgroup G} {Z : Finset (G ⧸ D)} {g : G} :
    g ∈ twoZ (tri a b D) Z ↔ 2 ≤ ((tri a b D g).filter fun p => p ∈ Z).card := by
  rw [twoZ, mem_filter]; constructor
  · intro h; have := h.2; convert this
  · intro h; refine ⟨mem_univ _, ?_⟩; convert h

lemma mem_cutF {D : Subgroup G} {Z B : Finset (G ⧸ D)} {g : G} : g ∈ cutF a b D Z B ↔
    (∃ p ∈ tri a b D g, p ∈ B) ∧ ((∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z) ∨ g ∈ twoZ (tri a b D) Z) := by
  rw [cutF, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma mem_pairAt {D : Subgroup G} {Z : Finset (G ⧸ D)} {w : G ⧸ D} {g : G} : g ∈ pairAt a b D Z w ↔
    g ∈ twoZ (tri a b D) Z ∧ w ∈ tri a b D g := by
  rw [pairAt, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma closed_six (O : OkS a b c 7 7) {F : Finset G} (H : Pts a b c 𝔻) {Q : Finset (G ⧸ 𝔻) → Prop} (hF : ∀ g, g ∈ F ↔ Q (tri a b 𝔻 g)) :
    6 ∣ F.card := by
  have h1 := six_dvd (Subgroup.closure {a, b}) (Ω := F) fun g hg y hy => by
    induction hy using Subgroup.closure_induction_right with
    | one => rwa [mul_one]
    | mul_right x _ y hy h =>
      rw [← mul_assoc]
      rcases hy with rfl | rfl
      · rw [hF, H.tri_a, ← hF]; exact h
      · rw [hF, H.tri_b, ← hF]; exact h
    | mul_inv_cancel x _ y hy h =>
      rw [← mul_assoc]
      rcases hy with rfl | rfl
      · rw [inv_eq_of_mul_eq_one_left O.I.a2, hF, H.tri_a, ← hF]; exact h
      · rw [inv_eq_of_mul_eq_one_left O.I.b2, hF, H.tri_b, ← hF]; exact h
  have h2 : Nat.card (Subgroup.closure {a, b} : Subgroup G) = 6 := by
    have := PathTheorem.card_dihedral (a := c) (b := a) (c := b) ⟨O.I.c2, O.I.a2, O.I.b2, O.I.c1, O.I.a1, O.I.b1, O.I.ac.symm, O.I.bc.symm, O.I.ab⟩
    rw [this, orderOf_eq_prime O.h3 fun h => O.I.ab (mul_eq_one_iff_eq_inv.1 h |>.trans (inv_eq_of_mul_eq_one_left O.I.b2))]
  rwa [h2] at h1

theorem six_cut (S : Qu cs a b c π) (O : OkS a b c 7 7) (hT : TabH a b c 7 T V E) (hV : Bd 7 V E) (X : Odd3 χ a b c)
    (H : Pts a b c 𝔻) {Z : Finset (G ⧸ 𝔻)} {w₁ w₂ : G ⧸ 𝔻} (hZ : SixZ a b 𝔻 Z w₁ w₂) (B : Finset (G ⧸ 𝔻)) (hB : ∀ z ∈ Z, z ∉ B)
    (hne : B.Nonempty) (hne' : ∃ p, p ∉ B ∧ p ∉ Z) : 3 * Nat.card 𝔻 ≤ (cutF a b 𝔻 Z B).card := by
  have hN : Nat.card 𝔻 = 14 := (PathTheorem.card_dihedral O.I).trans (by rw [O.hm])
  rw [hN]
  by_contra hlt
  have h6 := closed_six (F := cutF a b 𝔻 Z B) O H (Q := fun t => (∃ p ∈ t, p ∈ B) ∧ ((∃ p ∈ t, p ∉ B ∧ p ∉ Z) ∨ 2 ≤ (t.filter fun p => p ∈ Z).card))
    fun g => by rw [mem_cutF, mem_twoZ']
  have h36 : (cutF a b 𝔻 Z B).card ≤ 36 := by omega
  -- the smaller side
  obtain ⟨C, hCZ, hC0, hC2, hcr, htw, hBC⟩ : ∃ C : Finset (G ⧸ 𝔻), (∀ p ∈ C, p ∉ Z) ∧ C.Nonempty ∧ 2 * C.card ≤ Fintype.card (G ⧸ 𝔻) ∧
      (∀ g, (∃ p ∈ tri a b 𝔻 g, p ∈ C) → (∃ p ∈ tri a b 𝔻 g, p ∉ C ∧ p ∉ Z) → g ∈ cutF a b 𝔻 Z B) ∧
      (∀ g, (∃ p ∈ tri a b 𝔻 g, p ∈ C) → g ∈ twoZ (tri a b 𝔻) Z → g ∈ cutF a b 𝔻 Z B ∨ g ∈ pairAt a b 𝔻 Z w₁ ∨ g ∈ pairAt a b 𝔻 Z w₂) ∧
      (C = B ∨ ∀ p, p ∉ Z → p ∉ C → p ∈ B) := by
    by_cases h : 2 * B.card ≤ Fintype.card (G ⧸ 𝔻)
    · exact ⟨B, fun p hp hz => hB p hz hp, hne, h, fun g h1 h2 => mem_cutF.2 ⟨h1, Or.inl h2⟩,
        fun g h1 h2 => Or.inl (mem_cutF.2 ⟨h1, Or.inr h2⟩), Or.inl rfl⟩
    · have hm : ∀ p, p ∈ (B ∪ Z)ᶜ ↔ p ∉ B ∧ p ∉ Z := fun p => by rw [mem_compl, mem_union, not_or]
      have hin : ∀ p, p ∉ Z → p ∉ (B ∪ Z)ᶜ → p ∈ B := fun p h1 h2 => by
        by_contra h3; exact h2 ((hm p).2 ⟨h3, h1⟩)
      refine ⟨(B ∪ Z)ᶜ, fun p hp => ((hm p).1 hp).2, ?_, ?_, ?_, ?_, Or.inr hin⟩
      · obtain ⟨p, hp⟩ := hne'; exact ⟨p, (hm p).2 hp⟩
      · have h1 : (B ∪ Z)ᶜ.card ≤ Bᶜ.card := card_le_card (compl_subset_compl.2 subset_union_left)
        have h2 := card_add_card_compl B
        omega
      · rintro g ⟨p, hp, hpC⟩ ⟨q, hq, hqC, hqZ⟩
        exact mem_cutF.2 ⟨⟨q, hq, hin q hqZ hqC⟩, Or.inl ⟨p, hp, (hm p).1 hpC⟩⟩
      · rintro g ⟨p, hp, hpC⟩ h2
        rcases hZ.two g h2 p hp ((hm p).1 hpC).2 with h3 | h3
        · exact Or.inr (Or.inl (mem_pairAt.2 ⟨h2, h3 ▸ hp⟩))
        · exact Or.inr (Or.inr (mem_pairAt.2 ⟨h2, h3 ▸ hp⟩))
  have t1 : ∀ g : G, (g : G ⧸ 𝔻) ∈ tri a b 𝔻 g := fun g => by simp [tri]
  have t2 : ∀ g : G, ((g * a : G) : G ⧸ 𝔻) ∈ tri a b 𝔻 g := fun g => by simp [tri]
  have t3 : ∀ g : G, ((g * b * a : G) : G ⧸ 𝔻) ∈ tri a b 𝔻 g := fun g => by simp [tri]
  -- two points in `Z`
  have tz : ∀ g, ∀ p ∈ tri a b 𝔻 g, ∀ q ∈ tri a b 𝔻 g, p ≠ q → p ∈ Z → q ∈ Z → g ∈ twoZ (tri a b 𝔻) Z := by
    intro g p hp q hq hpq h1 h2
    rw [mem_twoZ', ← card_pair hpq]
    refine card_le_card fun x hx => ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨hp, h1⟩
    · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨hq, h2⟩
  have hc0 : 0 < C.card := card_pos.2 hC0
  rcases Nat.lt_or_ge C.card 2 with h1 | h2
  · -- one point
    obtain ⟨x, hx⟩ := card_eq_one.1 (show C.card = 1 by omega)
    subst hx
    have hdeg := H.deg_eq x
    rw [hN] at hdeg
    have hxZ := hCZ x (mem_singleton_self x)
    -- the other two points of a triple
    have oth : ∀ g, x ∈ tri a b 𝔻 g → g ∉ cutF a b 𝔻 Z B → g ∈ twoZ (tri a b 𝔻) Z := by
      intro g hg hF
      have h3 : ∀ p ∈ tri a b 𝔻 g, p ≠ x → p ∈ Z := fun p hp hpx => by
        by_contra h4
        exact hF (hcr g ⟨x, hg, mem_singleton_self x⟩ ⟨p, hp, fun h => hpx (mem_singleton.1 h), h4⟩)
      have h4 : ((tri a b 𝔻 g).erase x).card = 2 := by rw [card_erase_of_mem hg, H.tri_card]
      rw [mem_twoZ', ← h4]
      exact card_le_card fun p hp => mem_filter.2 ⟨mem_of_mem_erase hp, h3 p (mem_of_mem_erase hp) (ne_of_mem_erase hp)⟩
    rcases hBC with hBC | hBC
    · -- `B` itself
      have : (univ.filter fun g => x ∈ tri a b 𝔻 g) ⊆ cutF a b 𝔻 Z B := fun g hg => by
        have hg := (mem_filter.1 hg).2
        by_contra h3
        exact h3 (mem_cutF.2 ⟨⟨x, hg, by rw [← hBC]; exact mem_singleton_self x⟩, Or.inr (oth g hg h3)⟩)
      have := card_le_card this
      omega
    · -- the complement of one point
      have key : ∀ w w' : G ⧸ 𝔻, w' ∉ Z → w' ≠ x → (∀ g ∈ twoZ (tri a b 𝔻) Z, ∀ p ∈ tri a b 𝔻 g, p ∉ Z → p = w ∨ p = w') →
          (pairAt a b 𝔻 Z w).card = 6 → (pairAt a b 𝔻 Z w').card = 6 → False := by
        intro w w' hw' hne2 h2 c1 c2
        have h3 : (univ.filter fun g => x ∈ tri a b 𝔻 g) ∪ pairAt a b 𝔻 Z w' ⊆ cutF a b 𝔻 Z B ∪ pairAt a b 𝔻 Z w := by
          intro g hg
          rcases mem_union.1 hg with hg | hg
          · have hg := (mem_filter.1 hg).2
            by_cases h4 : g ∈ cutF a b 𝔻 Z B
            · exact mem_union_left _ h4
            · have h5 := oth g hg h4
              have h6 := (h2 g h5 x hg hxZ).resolve_right fun h => hne2 h.symm
              exact mem_union_right _ (mem_pairAt.2 ⟨h5, h6 ▸ hg⟩)
          · obtain ⟨h4, h5⟩ := mem_pairAt.1 hg
            exact mem_union_left _ (mem_cutF.2 ⟨⟨w', h5, hBC w' hw' fun h => hne2 (mem_singleton.1 h)⟩, Or.inr h4⟩)
        have hd : Disjoint (univ.filter fun g => x ∈ tri a b 𝔻 g) (pairAt a b 𝔻 Z w') := by
          rw [disjoint_left]
          intro g hg hg'
          have hg := (mem_filter.1 hg).2
          obtain ⟨h4, h5⟩ := mem_pairAt.1 hg'
          rw [mem_twoZ'] at h4
          have h6 : ((tri a b 𝔻 g).filter fun p => p ∈ Z) ⊆ ((tri a b 𝔻 g).erase x).erase w' := fun p hp => by
            obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
            exact mem_erase.2 ⟨fun h => hw' (h ▸ hpZ), mem_erase.2 ⟨fun h => hxZ (h ▸ hpZ), hp⟩⟩
          have h7 := card_le_card h6
          rw [card_erase_of_mem (mem_erase.2 ⟨hne2, h5⟩), card_erase_of_mem hg, H.tri_card] at h7
          omega
        have h4 := (card_le_card h3).trans (card_union_le _ _)
        rw [card_union_of_disjoint hd] at h4
        omega
      by_cases h3 : w₂ = x
      · exact key w₂ w₁ hZ.n1 (fun h => hZ.ne (h.trans h3.symm)) (fun g hg p hp h => (hZ.two g hg p hp h).symm) hZ.c2 hZ.c1
      · exact key w₁ w₂ hZ.n2 h3 hZ.two hZ.c1 hZ.c2
  · -- at least two points: the count
    have hesc : esc 𝔻 C a ≤ 4 * (7 - 1) ^ 2 := by
      have h3 : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C) ⊆
          cutF a b 𝔻 Z B ∪ (univ.filter fun g : G => ((g * a : G) : G ⧸ 𝔻) ∈ Z) := fun g hg => by
        obtain ⟨-, h4, h5⟩ := mem_filter.1 hg
        by_cases h6 : ((g * a : G) : G ⧸ 𝔻) ∈ Z
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h6⟩)
        · exact mem_union_left _ (hcr g ⟨_, t1 g, h4⟩ ⟨_, t2 g, h5, h6⟩)
      have h4 : (univ.filter fun g : G => ((g * a : G) : G ⧸ 𝔻) ∈ Z).card ≤ (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z).card :=
        card_le_card_of_injOn (fun g => g * a) (fun g hg => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hg)).2⟩))
          fun _ _ _ _ h => mul_right_cancel h
      have h5 := card_pts (D := 𝔻) Z
      rw [hN, hZ.card] at h5
      have h6 := (card_le_card h3).trans (card_union_le _ _)
      have h7 : esc 𝔻 C a = (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C).card := by
        unfold esc; convert rfl
      rw [h7]
      refine h6.trans ?_
      have h8 : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z).card = 84 := by convert h5 using 1
      omega
    have h22 := small57 S O hT hV X H C hC2 hesc
    refine count O hT hV X H C h2 h22 (by simpa [esc] using hesc) ?_
    rw [if_pos rfl]
    set L := univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C with hL
    set F := cutF a b 𝔻 Z B ∪ (pairAt a b 𝔻 Z w₁ ∪ pairAt a b 𝔻 Z w₂) with hF
    have hFc : F.card ≤ 48 := by
      have h3 := card_union_le (cutF a b 𝔻 Z B) (pairAt a b 𝔻 Z w₁ ∪ pairAt a b 𝔻 Z w₂)
      have h4 := card_union_le (pairAt a b 𝔻 Z w₁) (pairAt a b 𝔻 Z w₂)
      rw [hZ.c1, hZ.c2] at h4
      rw [← hF] at h3
      omega
    have hLF : ∀ g ∈ L, g ∈ F := by
      intro g hg
      obtain ⟨-, h3, h4, h5⟩ := mem_filter.1 hg
      by_cases h6 : ((g * a : G) : G ⧸ 𝔻) ∈ Z
      · by_cases h7 : ((g * b * a : G) : G ⧸ 𝔻) ∈ Z
        · rcases htw g ⟨_, t1 g, h3⟩ (tz g _ (t2 g) _ (t3 g) (H.ne3 g) h6 h7) with h | h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_union_left _ h)
          · exact mem_union_right _ (mem_union_right _ h)
        · exact mem_union_left _ (hcr g ⟨_, t1 g, h3⟩ ⟨_, t3 g, h5, h7⟩)
      · exact mem_union_left _ (hcr g ⟨_, t1 g, h3⟩ ⟨_, t2 g, h4, h6⟩)
    have hFt : ∀ g h : G, tri a b 𝔻 g = tri a b 𝔻 h → g ∈ F → h ∈ F := by
      intro g h e hg
      simp only [hF, mem_union, mem_cutF, mem_pairAt, mem_twoZ', e] at hg ⊢; exact hg
    have ba : ∀ g : G, ((g * a * b * a : G) : G ⧸ 𝔻) = (g * b * a : G) := fun g => by
      rw [show g * a * b * a = g * b * a * b by rw [mul_assoc g, mul_assoc g, mul_assoc g, mul_assoc g, H.braid]]
      exact QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))
    have pb : ∀ g : G, ((g * a * b : G) : G ⧸ 𝔻) = (g * a : G) := fun g =>
      QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))
    set L1 := L.image (· * a)
    set L2 := L.image (· * a * b)
    have d1 : Disjoint L L1 := by
      rw [disjoint_left]; intro g h3 h4
      obtain ⟨h, hh, rfl⟩ := mem_image.1 h4
      exact (mem_filter.1 hh).2.2.1 (mem_filter.1 h3).2.1
    have d2 : Disjoint (L ∪ L1) L2 := by
      rw [disjoint_left]; intro g h3 h4
      obtain ⟨h, hh, rfl⟩ := mem_image.1 h4
      rcases mem_union.1 h3 with h3 | h3
      · have := (mem_filter.1 h3).2.1
        rw [pb] at this; exact (mem_filter.1 hh).2.2.1 this
      · obtain ⟨k, hk, e⟩ := mem_image.1 h3
        have h5 := (mem_filter.1 hk).2.1
        have h6 : k = h * a * b * a := by rw [← e, H.aa]
        rw [h6, ba] at h5
        exact (mem_filter.1 hh).2.2.2 h5
    have h7 : L ∪ L1 ∪ L2 ⊆ F := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · rcases mem_union.1 hg with hg | hg
        · exact hLF g hg
        · obtain ⟨h, hh, rfl⟩ := mem_image.1 hg
          exact hFt h _ (H.tri_a h).symm (hLF h hh)
      · obtain ⟨h, hh, rfl⟩ := mem_image.1 hg
        exact hFt h _ (by rw [H.tri_b, H.tri_a]) (hLF h hh)
    have h8 := card_le_card h7
    have e2 : L2.card = L.card := card_image_of_injective _ fun x y h => mul_right_cancel (mul_right_cancel h)
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, card_image_of_injective _ (mul_left_injective a), e2] at h8
    have h9 : L.card ≤ 16 := by omega
    exact h9

end OrderFiveSeven
