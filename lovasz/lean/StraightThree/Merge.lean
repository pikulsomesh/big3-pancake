import StraightThree.Parts

/-! Three hexagons at every point: joining two parts, and the count for every partition
(`STRAIGHT_THREE.md`, section 3). -/

namespace StraightThree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

lemma wt_mono {m n : ℕ} (h : m ≤ n) : wt m ≤ wt n := by unfold wt; omega

section
variable {V T P I : Type u} [Fintype V] [Fintype T] [Fintype P] [Fintype I] {τ : T → Finset V}
  {π : V → P} {b : T → I} {w : V → ℕ} {Y₀ Y₁ : P}

/-- All parts but `Y₁`. -/
structure Glued (_ : Y₀ ≠ Y₁) : Type u where
  /-- the part -/
  val : P
  ne : val ≠ Y₁

/-- The same as a subtype. -/
def Glued.equiv (h : Y₀ ≠ Y₁) : Glued h ≃ {Y // Y ≠ Y₁} where
  toFun Y := ⟨Y.1, Y.2⟩
  invFun Y := ⟨Y.1, Y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (h : Y₀ ≠ Y₁) : Fintype (Glued h) := Fintype.ofEquiv _ (Glued.equiv h).symm

/-- The parts `Y₀` and `Y₁` become one. -/
noncomputable def glue (h : Y₀ ≠ Y₁) (Y : P) : Glued h :=
  if h1 : Y = Y₁ then ⟨Y₀, h⟩ else ⟨Y, h1⟩

lemma glue_surj (h : Y₀ ≠ Y₁) : Function.Surjective (glue h) := fun ⟨Y, hY⟩ => ⟨Y, by
  rw [glue, dite_eq_right hY]⟩

lemma glue_eq (h : Y₀ ≠ Y₁) : glue h Y₀ = glue h Y₁ := by
  rw [glue, glue, dite_eq_right h, dite_eq_left rfl]

lemma card_glue (h : Y₀ ≠ Y₁) : Fintype.card (Glued h) + 1 = Fintype.card P := by
  have h1 := Fintype.card_subtype_compl fun Y : P => Y = Y₁
  rw [Fintype.card_subtype_eq] at h1
  have h2 : 0 < Fintype.card P := Fintype.card_pos_iff.2 ⟨Y₁⟩
  have h3 := Fintype.card_congr (Glued.equiv h)
  have h4 : Fintype.card {Y // Y ≠ Y₁} = Fintype.card P - 1 := by convert h1
  omega

lemma image_glue (h : Y₀ ≠ Y₁) (S : Finset V) :
    S.image (glue h ∘ π) = (S.image π).image (glue h) := by rw [image_image]

/-- A set of parts with `Y₀` and `Y₁` gets smaller. -/
lemma card_image_glue (h : Y₀ ≠ Y₁) {Q : Finset P} (h0 : Y₀ ∈ Q) (h1 : Y₁ ∈ Q) :
    (Q.image (glue h)).card + 1 ≤ Q.card := by
  have h2 : Q.image (glue h) ⊆ (Q.erase Y₁).image (glue h) := by
    intro Z hZ
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZ
    by_cases h3 : Y = Y₁
    · rw [h3, ← glue_eq h]; exact mem_image_of_mem _ (mem_erase.2 ⟨h, h0⟩)
    · exact mem_image_of_mem _ (mem_erase.2 ⟨h3, hY⟩)
  have h3 := (card_le_card h2).trans card_image_le
  rw [card_erase_of_mem h1] at h3
  have := card_pos.2 ⟨Y₁, h1⟩
  omega

lemma TB_glue (h3 : ∀ t, (τ t).card = 3) (h : Y₀ ≠ Y₁) (i : I) :
    TB τ (glue h ∘ π) b i ⊆ TB τ π b i := by
  intro t ht
  rw [mem_TB] at ht ⊢
  refine ⟨?_, ht.2⟩
  have h1 : ((τ t).image (glue h ∘ π)).card = 3 := ht.1
  rw [image_glue] at h1
  have h2 : ((τ t).image π).card ≤ 3 := h3 t ▸ card_image_le
  have h4 : (((τ t).image π).image (glue h)).card ≤ ((τ t).image π).card := card_image_le
  show ((τ t).image π).card = 3
  omega

lemma PB_glue (h3 : ∀ t, (τ t).card = 3) (h : Y₀ ≠ Y₁) (i : I) :
    PB τ (glue h ∘ π) b i ⊆ (PB τ π b i).image (glue h) := by
  intro Z hZ
  obtain ⟨t, ht, hZt⟩ := mem_PB.1 hZ
  rw [image_glue] at hZt
  obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZt
  exact mem_image_of_mem _ (mem_PB.2 ⟨t, TB_glue h3 h i ht, hY⟩)

/-- One block loses two, no other gains. -/
lemma glue_ineq (h3 : ∀ t, (τ t).card = 3) (h : Y₀ ≠ Y₁) (hin : Ineq τ π b) (i : I)
    (hi : wt (PB τ (glue h ∘ π) b i).card + 2 ≤ wt (PB τ π b i).card) :
    Ineq τ (glue h ∘ π) b := by
  have h1 := card_glue h
  have h2 : ∑ j, wt (PB τ (glue h ∘ π) b j).card + 2 ≤ ∑ j, wt (PB τ π b j).card := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => wt (PB τ π b j).card) (mem_univ i)]
    have h4 : ∑ j ∈ univ.erase i, wt (PB τ (glue h ∘ π) b j).card ≤
        ∑ j ∈ univ.erase i, wt (PB τ π b j).card :=
      sum_le_sum fun j _ => wt_mono ((card_le_card (PB_glue h3 h j)).trans card_image_le)
    omega
  unfold Ineq at hin ⊢
  omega

end

/-- **The count.** A partition and blocks with this deficit: all parts are single points, and one
block has all of them. -/
theorem count {V T I : Type u} [Fintype V] [Fintype T] [Fintype I] {τ : T → Finset V} {w : V → ℕ}
    (H : Sys3 τ w) (b : T → I) (n : ℕ) : ∀ (P : Type u) [Fintype P] (π : V → P),
    Fintype.card P = n → Function.Surjective π → Ineq τ π b →
    Function.Injective π ∧ ∃ i, PB τ π b i = univ := by
  induction n with
  | zero =>
    intro P _ π hn _ h
    unfold Ineq at h; omega
  | succ n ih =>
    intro P _ π hn hs h
    have key : ∀ {Y₀ Y₁ : P} (hY : Y₀ ≠ Y₁) (i : I),
        ¬ wt (PB τ (glue hY ∘ π) b i).card + 2 ≤ wt (PB τ π b i).card := by
      intro Y₀ Y₁ hY i hi
      have h1 := (ih (Glued hY) (glue hY ∘ π) (by have := card_glue hY; omega)
        ((glue_surj hY).comp hs) (glue_ineq H.card3 hY h i hi)).1
      obtain ⟨x₀, rfl⟩ := hs Y₀
      obtain ⟨x₁, rfl⟩ := hs Y₁
      exact hY (congrArg π (h1 (glue_eq hY)))
    have hev : ∀ i, (TB τ π b i).Nonempty → Even (PB τ π b i).card := by
      intro i hi
      by_contra hodd
      have h1 := PB_three hi
      have h2 := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hodd)
      obtain ⟨Y₀, hY₀, Y₁, hY₁, hY⟩ := one_lt_card.1 (by omega : 1 < (PB τ π b i).card)
      refine key hY i ?_
      have h3 := (card_le_card (PB_glue (b := b) (π := π) H.card3 hY i)).trans
        (Nat.le_sub_one_of_lt (card_image_glue hY hY₀ hY₁))
      have h4 := wt_mono h3
      unfold wt at h4 ⊢; omega
    have him : ∀ i, ∀ t ∈ TB τ π b i, ((τ t).image π).card = 3 := fun i t ht => (mem_TB.1 ht).1
    refine discharge H hs h fun i hi => ⟨hev i hi, ?_, ?_⟩
    · by_contra hcon
      obtain ⟨t, ht⟩ := card_eq_one.1 (by have := card_pos.2 hi; omega : (TB τ π b i).card = 1)
      have h1 := hev i hi
      rw [PB, ht, singleton_biUnion, him i t (by rw [ht]; exact mem_singleton_self t)] at h1
      exact absurd h1 (by decide)
    · intro Y hY
      by_contra hcon
      have h1 := card_pos.2 hi
      have h2 := Nat.even_iff.1 (hev i hi)
      have h3 := PB_three hi
      rcases (by omega : (TB τ π b i).card = 1 ∨ (TB τ π b i).card = 2) with h4 | h4
      · obtain ⟨t, ht⟩ := card_eq_one.1 h4
        rw [PB, ht, singleton_biUnion, him i t (by rw [ht]; exact mem_singleton_self t)] at h2
        omega
      · obtain ⟨t₁, t₂, _, ht⟩ := card_eq_two.1 h4
        have hm₁ : t₁ ∈ TB τ π b i := by rw [ht]; simp
        have hm₂ : t₂ ∈ TB τ π b i := by rw [ht]; simp
        have h5 : PB τ π b i = (τ t₁).image π ∪ (τ t₂).image π := by
          rw [PB, ht, biUnion_insert, singleton_biUnion]
        have h6 := card_union_add_card_inter ((τ t₁).image π) ((τ t₂).image π)
        rw [← h5, him i _ hm₁, him i _ hm₂] at h6
        have h7 := card_pos.2 ⟨Y, mem_inter.2 ⟨hY _ hm₁, hY _ hm₂⟩⟩
        obtain ⟨Y₀, hY₀, Y₁, hY₁, hne⟩ := one_lt_card.1
          (by omega : 1 < ((τ t₁).image π ∩ (τ t₂).image π).card)
        rw [mem_inter] at hY₀ hY₁
        refine key hne i ?_
        have h8 : TB τ (glue hne ∘ π) b i = ∅ := by
          refine eq_empty_of_forall_notMem fun t htt => ?_
          have h9 : ((τ t).image (glue hne ∘ π)).card = 3 := (mem_TB.1 htt).1
          have h10 := TB_glue H.card3 hne i htt
          have h11 := him i t h10
          rw [ht, mem_insert, mem_singleton] at h10
          have h12 : Y₀ ∈ (τ t).image π ∧ Y₁ ∈ (τ t).image π := by
            rcases h10 with rfl | rfl
            exacts [⟨hY₀.1, hY₁.1⟩, ⟨hY₀.2, hY₁.2⟩]
          have h13 := card_image_glue hne h12.1 h12.2
          rw [image_glue] at h9
          omega
        rw [PB_empty h8, card_empty]
        unfold wt; omega

end StraightThree
