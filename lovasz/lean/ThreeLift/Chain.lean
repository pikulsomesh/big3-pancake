import ThreeLift.Absorb

/-! All bags of a family on one circle (`THREE_ORDERS.md`, section 7). -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E V : Type*} [Fintype E] [DecidableEq E] {Y : Sys E} {P : E → Prop} {bag : E → V}

/-- A hexagon that can be used for the next step: one point in `S`, the two others in bags off `S`, one of which is
`v`. If both are in `v`, a sign that alternates along `v` is different at the two points. -/
def Next (Y : Sys E) (bag : E → V) (S : Set V) (v : V) (t : E) : Prop :=
  Y.Fr t ∧ bag t ∈ S ∧ bag (Y.α t) ∉ S ∧ bag (Y.β t) ∉ S ∧ (bag (Y.α t) = v ∨ bag (Y.β t) = v) ∧
    (bag (Y.β t) = bag (Y.α t) → ∃ σ : E → ℚ,
      (∀ x, bag x = bag (Y.α t) → σ (Y.τ x) = - σ x ∧ σ (Y.b x) = - σ x) ∧ σ (Y.α t) = 1 ∧ σ (Y.β t) = -1)

variable (B : Y.Bags P bag)
include B

/-- **One circle through all bags of `𝔓`.** Assume that a hexagon for the next step exists as long as a bag of `𝔓` is
missing. Then some state has one circle through the bags of a set `S` that contains `c₀` and `𝔓` and at most
`|𝔓| + 1` other bags. -/
theorem Bags.exists_circle (c₀ : V) (𝔓 : Finset V)
    (hN : ∀ v ∈ 𝔓, ∀ S : Set V, c₀ ∈ S → v ∉ S → ∃ t, Y.Next bag S v t) :
    ∃ (st : E → Fin 3) (S : Finset V), Y.Inv st ∧ Y.One P bag st S ∧ Y.Sup bag st S ∧ c₀ ∈ S ∧ 𝔓 ⊆ S ∧
      (S \ 𝔓).card ≤ 𝔓.card + 1 := by
  have key : ∀ (n : ℕ) (st : E → Fin 3) (S : Finset V), Y.Inv st → Y.One P bag st S → Y.Sup bag st S → c₀ ∈ S →
      (𝔓 \ S).card = n → ∃ (st' : E → Fin 3) (S' : Finset V), Y.Inv st' ∧ Y.One P bag st' S' ∧
        Y.Sup bag st' S' ∧ c₀ ∈ S' ∧ 𝔓 ⊆ S' ∧ (S' \ 𝔓).card ≤ (S \ 𝔓).card + n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro st S hs h1 h2 h0 hn
      rcases (𝔓 \ S).eq_empty_or_nonempty with he | ⟨v, hv⟩
      · exact ⟨st, S, hs, h1, h2, h0, sdiff_eq_empty_iff_subset.1 he, by omega⟩
      obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
      obtain ⟨t, ht, k0, ka, kb, kv, kσ⟩ := hN v hv1 S h0 hv2
      obtain ⟨s1, s2, s3⟩ := B.step hs h1 h2 ht k0 ka kb kσ
      let S₁ : Finset V := S ∪ {bag (Y.α t), bag (Y.β t)}
      have hS₁ : (S₁ : Set V) = (S : Set V) ∪ {bag (Y.α t), bag (Y.β t)} := by simp [S₁]
      have hvS : v ∈ S₁ := by
        rcases kv with h | h <;> simp [S₁, ← h]
      have hlt : (𝔓 \ S₁).card < n := by
        rw [← hn]
        refine card_lt_card ⟨sdiff_subset_sdiff le_rfl subset_union_left, fun h => ?_⟩
        exact (mem_sdiff.1 (h hv)).2 hvS
      have hle : (S₁ \ 𝔓).card ≤ (S \ 𝔓).card + 1 := by
        obtain ⟨w, hw⟩ : ∃ w, S₁ \ 𝔓 ⊆ insert w (S \ 𝔓) := by
          rcases kv with h | h
          · refine ⟨bag (Y.β t), fun z hz => ?_⟩
            simp only [S₁, mem_sdiff, mem_union, mem_insert, mem_singleton] at hz ⊢
            rcases hz with ⟨h3 | h3 | h3, h4⟩
            · exact Or.inr ⟨h3, h4⟩
            · exact absurd (h3.trans h ▸ hv1) h4
            · exact Or.inl h3
          · refine ⟨bag (Y.α t), fun z hz => ?_⟩
            simp only [S₁, mem_sdiff, mem_union, mem_insert, mem_singleton] at hz ⊢
            rcases hz with ⟨h3 | h3 | h3, h4⟩
            · exact Or.inr ⟨h3, h4⟩
            · exact Or.inl h3
            · exact absurd (h3.trans h ▸ hv1) h4
        exact (card_le_card hw).trans (card_insert_le _ _)
      obtain ⟨st', S', r1, r2, r3, r4, r5, r6⟩ := ih _ hlt _ S₁ s1 (by rw [hS₁]; exact s2) (by rw [hS₁]; exact s3)
        (mem_union_left _ h0) rfl
      exact ⟨st', S', r1, r2, r3, r4, r5, by omega⟩
  obtain ⟨st', S', r1, r2, r3, r4, r5, r6⟩ := key _ (fun _ => 2) {c₀} (fun _ _ => ⟨rfl, rfl⟩)
    (fun f fτ fp x y hx hy h1 h2 => B.const f fτ (fun x => by
      have h3 : Y.pair (fun _ => 2) x = Y.b x := pair_two rfl
      rw [← h3]; exact fp x) x y hx hy
      (by rw [show bag x = c₀ by simpa using h1, show bag y = c₀ by simpa using h2]))
    (fun _ _ h => absurd rfl h) (by simp) rfl
  refine ⟨st', S', r1, r2, r3, r4, r5, ?_⟩
  have h1 : (({c₀} : Finset V) \ 𝔓).card ≤ 1 := (card_le_card sdiff_subset).trans (by simp)
  have h2 : (𝔓 \ {c₀}).card ≤ 𝔓.card := card_le_card sdiff_subset
  omega

end Sys

end Straight
