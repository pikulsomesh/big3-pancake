import ReflCellsSmall.TMan

/-! Chains of lines around points next to a big part without `C`. -/

namespace ReflCellsSmall.T

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g μ m κ₀ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒)
include H

/-- If a neighbour is in the block, both lines are. -/
lemma Ce.nb_full {B : Finset Q} (hB : B ∈ 𝓒) {p q : P} (hp : p ∈ Wp bag C π B) (hq : q ∈ nb3 (KB 𝓚 bag π B) p)
    {κ : Finset P} (hκ : κ ∈ 𝓚) (h1 : p ∈ κ) (h2 : q ∈ κ) : κ ∈ KB 𝓚 bag π B := by
  obtain ⟨S, R, hR, s1, s2, s3, -, s5, -, s7, -⟩ := H.kk hB hp
  have hqp := (mem_nb3.1 hq).1
  rw [s7] at hq
  obtain ⟨⟨r, j⟩, hx, rfl⟩ := mem_image.1 hq
  obtain ⟨hr, hj⟩ := mem_product.1 hx
  have r3 := mem_range.1 (hR hr)
  obtain ⟨a1, a2, a3⟩ := ch_two (p := p) H.m3 (s1 r) (fun j hj j' hj' e => (s2 r r3 r r3 j hj j' hj' e).2) (s3 r) j
  have b1 := s5 r hr j
  have b2 := s5 r hr (j + (μ - 1))
  have h3 := H.tet.two κ hκ p h1 _ h2 hqp.symm
  have h4 : ({ch p (S r) j, ch p (S r) (j + (μ - 1))} : Finset (Finset P)) = 𝓚.filter fun κ => p ∈ κ ∧ S r j ∈ κ := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [mem_filter.2 ⟨KB_sub B b1, by simp [ch], a1⟩, mem_filter.2 ⟨KB_sub B b2, by simp [ch], a2⟩]
    · rw [card_pair a3]; exact h3.le
  have h5 : κ ∈ 𝓚.filter fun κ => p ∈ κ ∧ S r j ∈ κ := mem_filter.2 ⟨hκ, h1, h2⟩
  rw [← h4] at h5
  simp only [mem_insert, mem_singleton] at h5
  rcases h5 with rfl | rfl <;> assumption

section
variable {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Ce.noC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) : ∀ c ∈ C, π (bag c) ∉ B := fun c hc h => by
  have : π (bag c) ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨h, Or.inr ⟨c, hc, rfl⟩⟩
  rw [(mem_DD.1 hB).2, mem_singleton] at this
  exact hY ⟨c, hc, this⟩

/-- One small part: every line of the block has one point in it. -/
lemma Ce.one_line {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h1 : (Sm bag C π B).card = 1) :
    ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = 1 := by
  intro κ hκ
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := H.one_part hB h1
  refine le_antisymm ?_ (H.cross_one hB x4 hκ)
  rw [card_le_one]
  intro p hp q hq
  by_contra hne
  obtain ⟨p1, p2⟩ := mem_inter.1 hp
  obtain ⟨q1, q2⟩ := mem_inter.1 hq
  have e : bag p = bag q := by
    obtain ⟨a, b⟩ := H.small x3
    rw [x4, mem_pts] at p2 q2
    obtain ⟨v, hv⟩ := card_eq_one.1 a
    have a1 : bag p ∈ univ.filter fun v => π v = X := mem_filter.2 ⟨mem_univ _, p2⟩
    have a2 : bag q ∈ univ.filter fun v => π v = X := mem_filter.2 ⟨mem_univ _, q2⟩
    rw [hv, mem_singleton] at a1 a2
    rw [a1, a2]
  obtain ⟨-, κ', k1, k2, k3, c, hc, hc'⟩ := H.bg.pr p q hne e fun h => (mem_Wp.1 p2).2 (Or.inr ⟨p, h, rfl⟩)
  have h2 : q ∈ nb3 (KB 𝓚 bag π B) p := mem_nb3.2 ⟨Ne.symm hne, κ, hκ, p1, q1⟩
  exact H.noKB (H.noC hY hB) ⟨c, hc, hc'⟩ (H.nb_full (H.DDB hB).1 p2 h2 k1 k2 k3)

end

end

end ReflCellsSmall.T
