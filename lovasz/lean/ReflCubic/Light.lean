import ReflCubic.Sys

/-! Parts of bags and blocks of parts, if any two parts are in a block. A part that is one bag with one point, or with
two points on a common line, is in one block with all its neighbours. -/

namespace ReflCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open ReflFine (fb)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C : Finset P} {m : ℕ}

/-- The conditions on the bags: one bag `C` with at most four points, and bags with one point or with two points on a
common line. -/
structure Bag (tr : T → Finset P) (bag : P → V) (C : Finset P) (m : ℕ) : Prop extends Map tr m where
  surj : Function.Surjective bag
  Cb : ∀ p ∈ C, fb bag (bag p) = C
  C4 : C.card ≤ 4
  Ct : C.card = 4 → ∃ t, tr t ⊆ C
  sm : ∀ v, fb bag v = C ∨ (fb bag v).card ≤ 2
  pr : ∀ p q, p ≠ q → bag p = bag q → p ∉ C → ∃ t, p ∈ tr t ∧ q ∈ tr t
  few : (univ.filter fun p => p ∉ C ∧ ∃ q, q ≠ p ∧ bag q = bag p).card < 2 * m

/-- Blocks: any two parts are in exactly one. -/
structure Lin (tr : T → Finset P) {Q : Type u} (pt : P → Q) (𝓒 : Finset (Finset Q)) : Prop where
  two_le : ∀ B ∈ 𝓒, 2 ≤ B.card
  pair : ∀ X Y, X ≠ Y → ∃ B ∈ 𝓒, X ∈ B ∧ Y ∈ B
  inter : ∀ B ∈ 𝓒, ∀ B' ∈ 𝓒, ∀ X Y, X ≠ Y → X ∈ B → Y ∈ B → X ∈ B' → Y ∈ B' → B = B'
  line : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, ∀ r ∈ tr t, pt p ≠ pt q → pt p ≠ pt r → ∀ B ∈ 𝓒, pt p ∈ B → pt q ∈ B → pt r ∈ B

variable {Q : Type u} [Fintype Q] {pt : P → Q} {𝓒 : Finset (Finset Q)}

/-- All neighbours of `Y` are in the block `B`. -/
def Att (tr : T → Finset P) (pt : P → Q) (Y : Q) (B : Finset Q) : Prop :=
  Y ∈ B ∧ ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, pt p = Y → pt q ∈ B

section
variable (H : Map tr m) (K : Lin tr pt 𝓒)
include H K

/-- The lines at a point, if another point of the part is given (or the same point). -/
lemma around {x x' : P} (hY : ∀ q, pt q = pt x → q = x ∨ q = x') {B : Finset Q} (hB : B ∈ 𝓒) (hx : pt x ∈ B)
    (hx' : pt x' = pt x) {t : T} (ht : x ∈ tr t) {q : P} (hq : q ∈ tr t) (hq1 : pt q ≠ pt x) (hqB : pt q ∈ B) :
    ∀ t', x ∈ tr t' → ∀ q ∈ tr t', pt q ∈ B := by
  have key : ∀ t, x ∈ tr t → (∃ q ∈ tr t, pt q ≠ pt x ∧ pt q ∈ B) → ∀ q ∈ tr t, pt q ∈ B := by
    rintro t ht ⟨q, h1, h2, h3⟩ q' hq'
    by_cases h : pt q' = pt x
    · rw [h]; exact hx
    · exact K.line t x ht q h1 q' hq' h2.symm (fun h' => h h'.symm) B hB hx h3
  set S := (At tr x).filter fun t => ∃ q ∈ tr t, pt q ≠ pt x ∧ pt q ∈ B with hS
  suffices hs : S = At tr x by
    intro t' ht'
    exact key t' ht' (mem_filter.1 (hs ▸ mem_At.2 ht' : t' ∈ S)).2
  refine H.lk x S (filter_subset _ _) ⟨t, mem_filter.2 ⟨mem_At.2 ht, q, hq, hq1, hqB⟩⟩ ?_
  have other : ∀ t ∈ S, ∀ q ∈ tr t, pt q ≠ pt x → ∀ t', x ∈ tr t' → q ∈ tr t' → t' ∈ S := by
    intro t ht q hq hqx t' ht' hq'
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_At.2 ht', q, hq', hqx, key t (mem_At.1 h1) h2 q hq⟩
  intro t ht t' ht' q hqx hq hq'
  by_cases hqY : pt q = pt x
  swap
  · exact other t ht q hq hqY t' (mem_At.1 ht') hq'
  by_contra hn
  obtain rfl : q = x' := (hY q hqY).resolve_left hqx
  have hxt := mem_At.1 (mem_filter.1 ht).1
  -- the other points of the lines of `S`
  have h6 := H.even_count x S (filter_subset _ _) (univ.filter fun p => pt p ≠ pt x) (by simp)
    fun t ht p hp hpW t' h h' => other t ht p hp (mem_filter.1 hpW).2 t' h h'
  have h7 : ∀ s ∈ S.erase t, (tr s ∩ univ.filter fun p => pt p ≠ pt x).card = 2 := by
    intro s hs
    obtain ⟨hne, hs⟩ := mem_erase.1 hs
    have hxs := mem_At.1 (mem_filter.1 hs).1
    have hqs : q ∉ tr s := by
      intro h
      have h8 : ({t, s, t'} : Finset T) ⊆ univ.filter fun t => x ∈ tr t ∧ q ∈ tr t := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [mem_filter.2 ⟨mem_univ _, hxt, hq⟩, mem_filter.2 ⟨mem_univ _, hxs, h⟩,
          mem_filter.2 ⟨mem_univ _, mem_At.1 ht', hq'⟩]
      have h9 := card_le_card h8
      rw [H.two x q t hqx.symm hxt hq, card_insert_of_notMem, card_pair] at h9
      · omega
      · rintro rfl; exact hn hs
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne.symm, by rintro rfl; exact hn ht⟩
    have : (tr s ∩ univ.filter fun p => pt p ≠ pt x) = (tr s).erase x := by
      ext y
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_erase]
      refine ⟨fun h => ⟨fun h' => h.2 (by rw [h']), h.1⟩, fun h => ⟨h.2, fun h' => ?_⟩⟩
      rcases hY y h' with h'' | h''
      exacts [h.1 h'', hqs (h'' ▸ h.2)]
    rw [this, card_erase_of_mem hxs, H.card3]
  have h8 : (tr t ∩ univ.filter fun p => pt p ≠ pt x).card = 1 := by
    obtain ⟨w, hw1, hw2, e⟩ := H.third t hxt hq hqx.symm
    rw [card_eq_one]
    refine ⟨w, ?_⟩
    ext y
    rw [e]
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [absurd rfl h, absurd hqY h, rfl]
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), fun h => ?_⟩
      rcases hY y h with h | h
      exacts [hw1 h, hw2 h]
  rw [← add_sum_erase _ _ ht, h8, sum_congr rfl h7, sum_const, smul_eq_mul] at h6
  rw [Nat.even_add, Nat.even_mul] at h6
  simp at h6

/-- **A small part** is attached to one block. -/
lemma small_att {x x' : P} (hY : ∀ q, pt q = pt x ↔ q = x ∨ q = x') (hl : ∃ t, x ∈ tr t ∧ x' ∈ tr t)
    (hne : ∃ q, pt q ≠ pt x) : ∃ B ∈ 𝓒, Att tr pt (pt x) B := by
  have hx' : pt x' = pt x := (hY x').2 (Or.inr rfl)
  -- a line from the part to another part
  have h1 : ¬ ∀ t, (∃ p ∈ tr t, p ∈ univ.filter fun p => pt p = pt x) → tr t ⊆ univ.filter fun p => pt p = pt x := by
    intro h
    obtain ⟨q, hq⟩ := hne
    have := H.conn ⟨x, by simp⟩ h
    exact hq (mem_filter.1 (by rw [this]; exact mem_univ _ : q ∈ univ.filter fun p => pt p = pt x)).2
  push Not at h1
  obtain ⟨t, ⟨p, hp, hpx⟩, hn⟩ := h1
  obtain ⟨q, hq, hqx⟩ := not_subset.1 hn
  have hpx := (mem_filter.1 hpx).2
  have hqx : pt q ≠ pt x := fun h => hqx (mem_filter.2 ⟨mem_univ _, h⟩)
  obtain ⟨B, hB, h2, h3⟩ := K.pair (pt x) (pt q) hqx.symm
  refine ⟨B, hB, h2, ?_⟩
  have go : ∀ y y', (∀ q, pt q = pt x ↔ q = y ∨ q = y') → (∃ t, y ∈ tr t ∧ y' ∈ tr t) → p = y →
      (∀ t, y ∈ tr t → ∀ q ∈ tr t, pt q ∈ B) ∧ ∀ t, y' ∈ tr t → ∀ q ∈ tr t, pt q ∈ B := by
    rintro y y' hy ⟨s, hs, hs'⟩ rfl
    have e1 : pt p = pt x := hpx
    have e2 : pt y' = pt x := (hy y').2 (Or.inr rfl)
    have a1 := around H K (x := p) (x' := y') (fun q h => (hy q).1 (h.trans e1)) hB (e1 ▸ h2) (e2.trans e1.symm)
      hp hq (fun h => hqx (h.trans e1)) h3
    refine ⟨a1, ?_⟩
    by_cases hyy : y' = p
    · rw [hyy]; exact a1
    obtain ⟨w, w1, w2, e⟩ := H.third s hs hs' (fun h => hyy h.symm)
    have hw : w ∈ tr s := by rw [e]; simp
    have hwx : pt w ≠ pt x := fun h => by rcases (hy w).1 h with h | h; exacts [w1 h, w2 h]
    exact around H K (x := y') (x' := p) (fun q h => ((hy q).1 (h.trans e2)).symm) hB (e2 ▸ h2) (e1.trans e2.symm)
      hs' hw (fun h => hwx (h.trans e2)) (a1 s hs w hw)
  have hall : (∀ t, x ∈ tr t → ∀ q ∈ tr t, pt q ∈ B) ∧ ∀ t, x' ∈ tr t → ∀ q ∈ tr t, pt q ∈ B := by
    rcases (hY p).1 hpx with h | h
    · exact go x x' hY hl h
    · exact (go x' x (fun q => (hY q).trans or_comm) (hl.imp fun _ h => h.symm) h).symm
  intro s u hu v hv e
  rcases (hY u).1 e with rfl | rfl
  exacts [hall.1 s hu v hv, hall.2 s hu v hv]

end

end ReflCubic
