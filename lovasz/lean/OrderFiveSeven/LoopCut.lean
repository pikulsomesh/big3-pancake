import OrderFiveSeven.SixCut

/-! |ac| = |bc| = 7: the cut condition of `HardCase.forest_of_cuts` for a loop with at most 16 points. The points outside the
loop need not be connected by hand: a set that few triples leave is small, and small sets are excluded by counting. -/

namespace OrderFiveSeven

universe u

open Tits Tiling HardCase Finset OrderSix
open Classical

variable {hl : 4 ≤ 7} {hm : 5 ≤ 7} {W : Type} [Group W] {cs : CoxeterSystem (triM 7 7 hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {T : Tab} {V E : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- the elements of a triple with two points in `Z` and one point outside -/
noncomputable def outT (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => g ∈ twoZ (tri a b D) Z ∧ ∃ p ∈ tri a b D g, p ∉ Z
/-- those with a point in `C` -/
noncomputable def outC (a b : G) (D : Subgroup G) (Z C : Finset (G ⧸ D)) : Finset G :=
  (outT a b D Z).filter fun g => ∃ p ∈ tri a b D g, p ∈ C

lemma mem_outT {D : Subgroup G} {Z : Finset (G ⧸ D)} {g : G} : g ∈ outT a b D Z ↔
    g ∈ twoZ (tri a b D) Z ∧ ∃ p ∈ tri a b D g, p ∉ Z := by
  rw [outT, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
lemma mem_outC {D : Subgroup G} {Z C : Finset (G ⧸ D)} {g : G} : g ∈ outC a b D Z C ↔
    g ∈ outT a b D Z ∧ ∃ p ∈ tri a b D g, p ∈ C := by rw [outC, mem_filter]

/-- what is used about the loop `Z` -/
structure LoopZ (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop where
  card : Z.card ≤ 16
  edges : Z.card ≤ (univ.filter fun g : G => (g : G ⧸ D) ∈ Z ∧ ((g * a : G) : G ⧸ D) ∈ Z).card
  outs : (outT a b D Z).card ≤ 48
  one : ∀ x, x ∉ Z → (outC a b D Z {x}).card ≤ 12 ∧ 2 * (outC a b D Z {x}).card < (outT a b D Z).card + 6

section
variable (O : OkS a b c 7 7) {Z : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))}

include O in
lemma triple_card {C : Finset (G ⧸ 𝔻)} (H : Pts a b c 𝔻) {F : Finset G}
    (hF : ∀ g h : G, tri a b 𝔻 g = tri a b 𝔻 h → g ∈ F → h ∈ F)
    (hL : ∀ g : G, (g : G ⧸ 𝔻) ∈ C → ((g * a : G) : G ⧸ 𝔻) ∉ C → ((g * b * a : G) : G ⧸ 𝔻) ∉ C → g ∈ F) :
    3 * (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C).card ≤ F.card := by
  set L := univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C with hLd
  have hLF : ∀ g ∈ L, g ∈ F := fun g hg => by
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hg; exact hL g h1 h2 h3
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
        exact hF h _ (H.tri_a h).symm (hLF h hh)
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hg
      exact hF h _ (by rw [H.tri_b, H.tri_a]) (hLF h hh)
  have h8 := card_le_card h7
  have e2 : L2.card = L.card := card_image_of_injective _ fun x y h => mul_right_cancel (mul_right_cancel h)
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, card_image_of_injective _ (mul_left_injective a), e2] at h8
  omega

lemma tm1 (g : G) : (g : G ⧸ 𝔻) ∈ tri a b 𝔻 g := by simp [tri]
lemma tm2 (g : G) : ((g * a : G) : G ⧸ 𝔻) ∈ tri a b 𝔻 g := by simp [tri]
lemma tm3 (g : G) : ((g * b * a : G) : G ⧸ 𝔻) ∈ tri a b 𝔻 g := by simp [tri]

/-- a triple with two points in `Z` has at most one other point -/
lemma out_unique (H : Pts a b c 𝔻) {g : G} (h : g ∈ twoZ (tri a b 𝔻) Z) {p q : G ⧸ 𝔻} (hp : p ∈ tri a b 𝔻 g) (hq : q ∈ tri a b 𝔻 g)
    (hpZ : p ∉ Z) (hqZ : q ∉ Z) : p = q := by
  by_contra hne
  rw [mem_twoZ'] at h
  have h6 : ((tri a b 𝔻 g).filter fun p => p ∈ Z) ⊆ ((tri a b 𝔻 g).erase p).erase q := fun x hx => by
    obtain ⟨hx, hxZ⟩ := mem_filter.1 hx
    exact mem_erase.2 ⟨fun h => hqZ (h ▸ hxZ), mem_erase.2 ⟨fun h => hpZ (h ▸ hxZ), hx⟩⟩
  have h7 := card_le_card h6
  rw [card_erase_of_mem (mem_erase.2 ⟨fun h => hne h.symm, hq⟩), card_erase_of_mem hp, H.tri_card] at h7
  omega

/-- One of the two sides of a cut: `F` is the set of the elements that are counted. -/
structure SideC (a b : G) (D : Subgroup G) (Z C : Finset (G ⧸ D)) (F : Finset G) : Prop where
  out : ∀ p ∈ C, p ∉ Z
  ne : C.Nonempty
  card : F.card ≤ 36
  closed : ∀ g h : G, tri a b D g = tri a b D h → g ∈ F → h ∈ F
  cross : ∀ g, (∃ p ∈ tri a b D g, p ∈ C) → (∃ p ∈ tri a b D g, p ∉ C ∧ p ∉ Z) → g ∈ F
  sel : (∀ g ∈ twoZ (tri a b D) Z, (∃ p ∈ tri a b D g, p ∈ C) → g ∈ F) ∨
    ∀ g ∈ outT a b D Z, (¬ ∃ p ∈ tri a b D g, p ∈ C) → g ∈ F

variable {C : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))} {F : Finset G}

/-- a triple with a point in `C` and no two in `C` is counted or has two points in `Z` -/
lemma SideC.lone (S : SideC a b 𝔻 Z C F) (H : Pts a b c 𝔻) {g : G} {x : G ⧸ 𝔻} (hx : x ∈ tri a b 𝔻 g) (hxC : x ∈ C)
    (h : ∀ p ∈ tri a b 𝔻 g, p ≠ x → p ∉ C) : g ∈ F ∨ g ∈ outC a b 𝔻 Z C := by
  by_cases h1 : ∃ p ∈ tri a b 𝔻 g, p ∉ C ∧ p ∉ Z
  · exact Or.inl (S.cross g ⟨x, hx, hxC⟩ h1)
  · push Not at h1
    have h4 : ((tri a b 𝔻 g).erase x).card = 2 := by rw [card_erase_of_mem hx, H.tri_card]
    have h5 : g ∈ twoZ (tri a b 𝔻) Z := by
      rw [mem_twoZ', ← h4]
      exact card_le_card fun p hp => mem_filter.2 ⟨mem_of_mem_erase hp, h1 p (mem_of_mem_erase hp) (h p (mem_of_mem_erase hp) (ne_of_mem_erase hp))⟩
    exact Or.inr (mem_outC.2 ⟨mem_outT.2 ⟨h5, x, hx, S.out x hxC⟩, x, hx, hxC⟩)

/-- the number of triples with one point in `C` -/
lemma SideC.count (S : SideC a b 𝔻 Z C F) (H : Pts a b c 𝔻) {U : Finset G} (hU : ∀ g ∈ U, (∃ p ∈ tri a b 𝔻 g, p ∈ C) ∧ (g ∈ F ∨ g ∈ outC a b 𝔻 Z C)) :
    U.card ≤ 36 ∨ U.card + (outT a b 𝔻 Z).card ≤ 36 + 2 * (outC a b 𝔻 Z C).card := by
  rcases S.sel with h | h
  · left
    refine (card_le_card fun g hg => ?_).trans S.card
    obtain ⟨h1, h2 | h2⟩ := hU g hg
    · exact h2
    · exact h g (mem_outT.1 (mem_outC.1 h2).1).1 h1
  · right
    have h1 : U ∪ outT a b 𝔻 Z ⊆ F ∪ outC a b 𝔻 Z C := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · exact mem_union.2 (hU g hg).2
      · by_cases h2 : ∃ p ∈ tri a b 𝔻 g, p ∈ C
        · exact mem_union_right _ (mem_outC.2 ⟨hg, h2⟩)
        · exact mem_union_left _ (h g hg h2)
    have h2 : U ∩ outT a b 𝔻 Z ⊆ outC a b 𝔻 Z C := fun g hg => by
      obtain ⟨h3, h4⟩ := mem_inter.1 hg
      exact mem_outC.2 ⟨h4, (hU g h3).1⟩
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := card_le_card h2
    have h5 := card_union_add_card_inter U (outT a b 𝔻 Z)
    have := S.card
    omega

include O in
/-- the elements from `C` to other points outside `Z` -/
lemma SideC.esc_le (S : SideC a b 𝔻 Z C F) (H : Pts a b c 𝔻) : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ Z).card ≤ 18 := by
  set M := univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ Z
  have h1 : ∀ g ∈ M, g ∈ F := fun g hg => by
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hg
    exact S.cross g ⟨_, tm1 g, h1⟩ ⟨_, tm2 g, h2, h3⟩
  have hd : Disjoint M (M.image (· * a)) := by
    rw [disjoint_left]; intro g h3 h4
    obtain ⟨h, hh, rfl⟩ := mem_image.1 h4
    exact (mem_filter.1 hh).2.2.1 (mem_filter.1 h3).2.1
  have h2 : M ∪ M.image (· * a) ⊆ F := fun g hg => by
    rcases mem_union.1 hg with hg | hg
    · exact h1 g hg
    · obtain ⟨h, hh, rfl⟩ := mem_image.1 hg
      exact S.closed h _ (H.tri_a h).symm (h1 h hh)
  have h3 := (card_le_card h2).trans S.card
  rw [card_union_of_disjoint hd, card_image_of_injective _ (mul_left_injective a)] at h3
  omega

/-- the elements from `C` to `Z` -/
noncomputable def toZ {G : Type u} [Group G] [Fintype G] (a : G) {D : Subgroup G} (Z C : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g : G => (g : G ⧸ D) ∈ C ∧ ((g * a : G) : G ⧸ D) ∈ Z

include O in
lemma SideC.esc_le' (S : SideC a b 𝔻 Z C F) (H : Pts a b c 𝔻) : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C).card ≤ (toZ a Z C).card + 18 := by
  have h1 : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C) ⊆ toZ a Z C ∪
      univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ Z := fun g hg => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
    by_cases h3 : ((g * a : G) : G ⧸ 𝔻) ∈ Z
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h3⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (S.esc_le O H) _))

variable (S' : Qu cs a b c π) (hT : TabH a b c 7 T V E) (hV : Bd 7 V E) (X : Odd3 χ a b c)
include O S' hT hV X

/-- a small side with few elements that leave it is impossible -/
lemma SideC.false (S : SideC a b 𝔻 Z C F) (H : Pts a b c 𝔻) (hZ : LoopZ a b 𝔻 Z) (h2 : 2 * C.card ≤ Fintype.card (G ⧸ 𝔻))
    (he : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C).card ≤ 136) : False := by
  have hN : Nat.card 𝔻 = 14 := (PathTheorem.card_dihedral O.I).trans (by rw [O.hm])
  have h0 := card_pos.2 S.ne
  have hsub : ∀ {C₁ : Finset (G ⧸ 𝔻)}, (outC a b 𝔻 Z C₁).card ≤ (outT a b 𝔻 Z).card := fun {_} => card_le_card (filter_subset _ _)
  rcases Nat.lt_or_ge C.card 2 with h1 | h1
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (show C.card = 1 by omega)
    have hdeg := H.deg_eq x
    rw [hN] at hdeg
    have h3 := S.count H (U := univ.filter fun g => x ∈ tri a b 𝔻 g) fun g hg => by
      have hg := (mem_filter.1 hg).2
      exact ⟨⟨x, hg, mem_singleton_self x⟩, S.lone H hg (mem_singleton_self x) fun p _ h h' => h (mem_singleton.1 h')⟩
    have h4 := hZ.one x (S.out x (mem_singleton_self x))
    omega
  · have h22 := small57 S' O hT hV X H C h2 (by unfold esc; refine le_trans (Eq.le ?_) (he.trans (by norm_num)); convert rfl)
    rw [if_pos rfl] at h22
    set L := univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C with hL
    have hU : 3 * L.card ≤ (univ.filter fun g => (∃ p ∈ tri a b 𝔻 g, p ∈ C) ∧ (g ∈ F ∨ g ∈ outC a b 𝔻 Z C)).card := by
      refine triple_card O H (fun g h e hg => ?_) fun g h3 h4 h5 => mem_filter.2 ⟨mem_univ _, ⟨_, tm1 g, h3⟩, S.lone H (tm1 g) h3 fun p hp hne => ?_⟩
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
        refine mem_filter.2 ⟨mem_univ _, e ▸ h1, h2.imp (S.closed g h e) fun h2 => ?_⟩
        rw [mem_outC, mem_outT, mem_twoZ'] at h2 ⊢
        rw [← e]; exact h2
      · simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [(hne rfl).elim, h4, h5]
    have h3 := S.count H (U := univ.filter fun g => (∃ p ∈ tri a b 𝔻 g, p ∈ C) ∧ (g ∈ F ∨ g ∈ outC a b 𝔻 Z C)) fun g hg => (mem_filter.1 hg).2
    have h4 := hsub (C₁ := C)
    have h5 := hZ.outs
    -- two points
    have h6 : C.card = 2 → (outC a b 𝔻 Z C).card ≤ 24 := by
      intro h
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h
      have h7 : outC a b 𝔻 Z {x, y} ⊆ outC a b 𝔻 Z {x} ∪ outC a b 𝔻 Z {y} := fun g hg => by
        obtain ⟨h7, p, hp, h8⟩ := mem_outC.1 hg
        rcases mem_insert.1 h8 with rfl | h8
        · exact mem_union_left _ (mem_outC.2 ⟨h7, p, hp, mem_singleton_self _⟩)
        · exact mem_union_right _ (mem_outC.2 ⟨h7, p, hp, h8⟩)
      have h8 := (card_le_card h7).trans (card_union_le _ _)
      have h9 := (hZ.one x (S.out x (by simp))).1
      have h10 := (hZ.one y (S.out y (by simp))).1
      omega
    have h7 : L.card ≤ if C.card = 2 then 20 else 28 := by split_ifs with h <;> omega
    obtain ⟨Ds, Ls, k1, k2, k3, k4, ⟨-, k5, k6⟩ | ⟨h, -⟩⟩ := count_sums O hT hV X H C he h7
    swap
    · norm_num at h
    clear * - k1 k2 k3 k4 k5 k6 h1 h22
    generalize C.card = n at *
    push_cast at *
    interval_cases n <;> norm_num at * <;> linarith

/-- **The cut condition.** -/
theorem loop_cut (H : Pts a b c 𝔻) (hZ : LoopZ a b 𝔻 Z) (B : Finset (G ⧸ 𝔻)) (hB : ∀ z ∈ Z, z ∉ B)
    (hne : B.Nonempty) (hne' : ∃ p, p ∉ B ∧ p ∉ Z) : 3 * Nat.card 𝔻 ≤ (cutF a b 𝔻 Z B).card := by
  have hN : Nat.card 𝔻 = 14 := (PathTheorem.card_dihedral O.I).trans (by rw [O.hm])
  rw [hN]
  by_contra hlt
  have h6 := closed_six (F := cutF a b 𝔻 Z B) O H (Q := fun t => (∃ p ∈ t, p ∈ B) ∧ ((∃ p ∈ t, p ∉ B ∧ p ∉ Z) ∨ 2 ≤ (t.filter fun p => p ∈ Z).card))
    fun g => by rw [mem_cutF, mem_twoZ']
  have h36 : (cutF a b 𝔻 Z B).card ≤ 36 := by omega
  have hcl : ∀ g h : G, tri a b 𝔻 g = tri a b 𝔻 h → g ∈ cutF a b 𝔻 Z B → h ∈ cutF a b 𝔻 Z B := fun g h e hg => by
    rw [mem_cutF, mem_twoZ'] at hg ⊢; rw [← e]; exact hg
  set B' := (B ∪ Z)ᶜ with hB'
  have hm : ∀ p, p ∈ B' ↔ p ∉ B ∧ p ∉ Z := fun p => by rw [hB', mem_compl, mem_union, not_or]
  have S1 : SideC a b 𝔻 Z B (cutF a b 𝔻 Z B) := ⟨fun p hp hz => hB p hz hp, hne, h36, hcl, fun g h1 h2 => mem_cutF.2 ⟨h1, Or.inl h2⟩,
    Or.inl fun g h1 h2 => mem_cutF.2 ⟨h2, Or.inr h1⟩⟩
  have S2 : SideC a b 𝔻 Z B' (cutF a b 𝔻 Z B) := by
    refine ⟨fun p hp => ((hm p).1 hp).2, hne'.imp fun p hp => (hm p).2 hp, h36, hcl, ?_, Or.inr fun g h1 h2 => ?_⟩
    · rintro g ⟨p, hp, hp'⟩ ⟨q, hq, hq1, hq2⟩
      refine mem_cutF.2 ⟨⟨q, hq, ?_⟩, Or.inl ⟨p, hp, (hm p).1 hp'⟩⟩
      by_contra h; exact hq1 ((hm q).2 ⟨h, hq2⟩)
    · obtain ⟨h3, p, hp, hpZ⟩ := mem_outT.1 h1
      refine mem_cutF.2 ⟨⟨p, hp, ?_⟩, Or.inr h3⟩
      by_contra h; exact h2 ⟨p, hp, (hm p).2 ⟨h, hpZ⟩⟩
  -- all elements to `Z`
  have hz : (toZ a Z B).card + (toZ a Z B').card + Z.card ≤ 14 * Z.card := by
    have h1 : (univ.filter fun g : G => ((g * a : G) : G ⧸ 𝔻) ∈ Z).card ≤ (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z).card :=
      card_le_card_of_injOn (fun g => g * a) (fun g hg => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hg)).2⟩))
        fun _ _ _ _ h => mul_right_cancel h
    have h2 := card_pts (D := 𝔻) Z
    rw [hN] at h2
    have h3 : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z).card = 14 * Z.card := by convert h2 using 1
    have d1 : Disjoint (toZ a Z B) (toZ a Z B') := by
      rw [disjoint_left]; intro g h4 h5
      exact ((hm _).1 (mem_filter.1 h5).2.1).1 (mem_filter.1 h4).2.1
    have d2 : Disjoint (toZ a Z B ∪ toZ a Z B') (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z) := by
      rw [disjoint_left]; intro g h4 h5
      have h5 := (mem_filter.1 h5).2.1
      rcases mem_union.1 h4 with h4 | h4
      · exact S1.out _ (mem_filter.1 h4).2.1 h5
      · exact S2.out _ (mem_filter.1 h4).2.1 h5
    have h4 := card_le_card (show toZ a Z B ∪ toZ a Z B' ∪ (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z) ⊆
        univ.filter fun g : G => ((g * a : G) : G ⧸ 𝔻) ∈ Z from fun g hg => by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hg with hg | hg
      · rcases mem_union.1 hg with hg | hg <;> exact (mem_filter.1 hg).2.2
      · exact (mem_filter.1 hg).2.2)
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at h4
    have := hZ.edges
    omega
  have hv : B.card + B'.card + Z.card = Fintype.card (G ⧸ 𝔻) := by
    have h1 : (B ∪ Z).card + B'.card = Fintype.card (G ⧸ 𝔻) := card_add_card_compl (B ∪ Z)
    rw [card_union_of_disjoint (disjoint_left.2 fun p hp hz => hB p hz hp)] at h1
    omega
  -- the larger side with few elements to `Z`
  have key : ∀ {C C' : Finset (G ⧸ 𝔻)}, SideC a b 𝔻 Z C (cutF a b 𝔻 Z B) → SideC a b 𝔻 Z C' (cutF a b 𝔻 Z B) →
      (∀ p, p ∉ Z → p ∉ C → p ∈ C') → (∀ p ∈ C', p ∉ C) →
      (toZ a Z C).card + (toZ a Z C').card + Z.card ≤ 14 * Z.card → C.card + C'.card + Z.card = Fintype.card (G ⧸ 𝔻) →
      2 * C.card ≤ Fintype.card (G ⧸ 𝔻) → False := by
    intro C C' T1 T2 hc hcc h1 h2 h3
    have e1 := T1.esc_le' O H
    have hZc := hZ.card
    by_cases h4 : (toZ a Z C).card ≤ 118
    · exact T1.false O S' hT hV X H hZ h3 (by omega)
    have e2 := T2.esc_le' O H
    by_cases h5 : 2 * C'.card ≤ Fintype.card (G ⧸ 𝔻)
    · exact T2.false O S' hT hV X H hZ h5 (by omega)
    -- `C ∪ Z`
    have hd : Disjoint C Z := disjoint_left.2 T1.out
    have h6 : (C ∪ Z).card = C.card + Z.card := card_union_of_disjoint hd
    have hE : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∪ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∪ Z).card ≤ (toZ a Z C').card + 18 := by
      refine le_trans ?_ e2
      refine card_le_card_of_injOn (fun g => g * a) (fun g hg => ?_) fun _ _ _ _ h => mul_right_cancel h
      obtain ⟨-, h7, h8⟩ := mem_filter.1 (mem_coe.1 hg)
      rw [mem_union, not_or] at h8
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, hc _ h8.2 h8.1, fun h9 => ?_⟩)
      rw [H.aa] at h9
      rcases mem_union.1 h7 with h7 | h7
      exacts [hcc _ h9 h7, T2.out _ h9 h7]
    have h22 := small57 S' O hT hV X H (C ∪ Z) (by omega) (by
      unfold esc; refine le_trans (Eq.le ?_) (hE.trans (by omega)); convert rfl)
    rw [if_pos rfl] at h22
    obtain ⟨Ds, Ls, k1, k2, k3, k4, ⟨-, k5, k6⟩ | ⟨h, -⟩⟩ := count_sums O hT hV X H (C ∪ Z) hE
      ((card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.1, (mem_filter.1 hg).2.2.1⟩).trans hE)
    swap
    · norm_num at h
    have k7 : ((toZ a Z C').card : ℤ) ≤ 13 * Z.card - 119 := by omega
    have k8 : (Z.card : ℤ) ≤ (C ∪ Z).card := by omega
    have k9 : (Z.card : ℤ) ≤ 16 := by omega
    clear * - k1 k2 k3 k4 k5 k6 k7 k8 k9 h22
    push_cast at k1 k2
    generalize (C ∪ Z).card = n at *
    generalize ((toZ a Z C').card : ℤ) = e at *
    generalize (Z.card : ℤ) = r at *
    interval_cases n <;> norm_num at * <;> linarith
  by_cases h : 2 * B.card ≤ Fintype.card (G ⧸ 𝔻)
  · exact key S1 S2 (fun p h1 h2 => (hm p).2 ⟨h2, h1⟩) (fun p hp => ((hm p).1 hp).1) hz hv h
  · refine key S2 S1 (fun p h1 h2 => ?_) (fun p hp hp' => ((hm p).1 hp').1 hp) (by omega) (by omega) (by omega)
    by_contra h3; exact h2 ((hm p).2 ⟨h3, h1⟩)
end

end OrderFiveSeven
