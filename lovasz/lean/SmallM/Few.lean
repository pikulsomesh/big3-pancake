import SmallM.Many
import SmallM.PlaneTiling

/-! **Few hexagons inside a small set.** If the group looks like the tiling for relations with at most `R` letters
`a`, then `3 x(B) ≤ 5 |B| - 10` for `4 ≤ |B| ≤ 3 ⌊R / 2⌋ - 2` (`dens3`), where `x(B)` is the sum of (points in `B`) `- 1` over
the hexagons. In a smallest counterexample every part loses much when it is taken out, so by the planar bound `meet3` the
points in reach of a point grow by at least 3 with each step. -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs
open Tiling (triM Few)
open Tiling (nxt nb)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- the bound for `n` points -/
def e3 (n : ℕ) : ℕ := if n < 4 then n - 1 else (5 * n - 10) / 3

lemma inc_tri_iff {D : Subgroup G} (H : Pts a b c D) {e : G} {p : G ⧸ D} : Inc p (hx a b e) ↔ p ∈ tri a b D e :=
  ⟨fun ⟨x, h1, h2⟩ => (mem_tri_hx H).2 ⟨x, h2, h1⟩, fun h => (mem_tri_hx H).1 h |>.imp fun _ h => ⟨h.2, h.1⟩⟩

/-- Every hexagon has six elements. -/
lemma X_hex {D : Subgroup G} (H : Pts a b c D) (A : Finset (G ⧸ D)) : Tiling.X a b D A =
    6 * ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1) := by
  unfold Tiling.X
  rw [← sum_fiberwise_of_maps_to (g := fun e : G => hx a b e) (t := univ) fun _ _ => mem_univ _, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
  rw [← six_of H e, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx' => ?_
  have h2 := (mem_filter.1 hx').2
  rw [show ((e : G) : G ⧸ Subgroup.closure {a, b}) = hx a b x from h2.symm]
  congr 2; ext p; simp only [mem_filter, inc_tri_iff H]; tauto

lemma X_two {D : Subgroup G} {A : Finset (G ⧸ D)} (H : Pts a b c D) (hG : NoShort a b D) (h : A.card ≤ 2) :
    Tiling.X a b D A ≤ 6 * (A.card - 1) := by
  have h1 := dens H hG A
  rw [X_hex H]
  refine Nat.mul_le_mul_left _ ?_
  generalize (∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1)) = x at *
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2) with h | h | h <;> rw [h] at h1 ⊢ <;> nlinarith

/-- **Few hexagons inside a small set.** -/
theorem dens3 (S : Tiling.Qi cs a b c π R) (H : Pts a b c 𝔻) (hG : NoShort a b 𝔻) (oa : 5 ≤ orderOf (a * c))
    (ob : orderOf (b * c) = m) : ∀ (n : ℕ) (A : Finset (G ⧸ 𝔻)), A.card = n →
    n + 2 ≤ 3 * (R / 2) → Tiling.X a b 𝔻 A ≤ 6 * e3 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hn
  by_cases h3 : n < 3
  · rw [e3, ite_eq_left (by omega), ← hA]; exact X_two H hG (by omega)
  by_contra hX
  obtain ⟨p₀, hp₀⟩ := card_pos.1 (show 0 < A.card by omega)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p₀
  set B := A.image fun p => g⁻¹ • p with hBd
  have hB : B.card = n := by rw [hBd, card_image_of_injective _ (MulAction.injective _), hA]
  have hXB : Tiling.X a b 𝔻 B = Tiling.X a b 𝔻 A := by
    have := Tiling.X_smul (a := a) (b := b) g⁻¹ A
    convert this
  have h6 : ∃ x, Tiling.X a b 𝔻 A = 6 * x := ⟨_, X_hex H A⟩
  obtain ⟨x, hx⟩ := h6
  obtain ⟨k, k0, k1, k2⟩ := S.reach H (B := B) (mem_image.2 ⟨_, hp₀, by rw [Pts.smul_mk, inv_mul_cancel]⟩)
    (Φ := fun x _ z => 6 * e3 n + 12 ≤ 6 * e3 (n - x) + 6 * z ∨ 6 * e3 n + 26 ≤ 6 * e3 (n - x) + 10 * z)
    (fun x y y' z h h' => h') fun r C hr h1 h2 h4 => by
      have q1 := meet3 S H oa ob hr h1 h2 h4
      have q2 := Tiling.X_sdiff (a := a) (b := b) B C
      have q3 := card_sdiff_add_card_eq_card h2
      have q4 := card_pos.2 ⟨_, h4⟩
      have q5 : Tiling.X a b 𝔻 (B \ C) ≤ 6 * e3 (n - C.card) := by
        refine ih (n - C.card) (by omega) (B \ C) ?_ (by omega)
        have : (B \ C).card + C.card = B.card := by convert q3
        omega
      have q6 := q2.trans (Nat.add_le_add_right (m := 6 * e3 (n - C.card)) (by convert q5) _)
      rw [hXB, hx] at q6
      rcases q1 with q1 | q1
      · left
        have q8 : 6 * x + 6 ≤ 6 * e3 (n - C.card) + 6 * (Tiling.nxt a b 𝔻 B C).card := (Nat.add_le_add_right q6 6).trans (by
          rw [add_assoc]; exact Nat.add_le_add_left (by convert q1) _)
        omega
      · right
        have q8 : 6 * x + 20 ≤ 6 * e3 (n - C.card) + 10 * (Tiling.nxt a b 𝔻 B C).card := (Nat.add_le_add_right q6 20).trans (by
          rw [add_assoc]; exact Nat.add_le_add_left (by convert q1) _)
        omega
  clear hXB hX hx ih
  have grow : ∀ j, 1 ≤ j → j ≤ R / 2 → 3 * j ≤ k j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro hj
      have i1 := k2 0 (by omega)
      have i2 := k1 1
      rw [k0, zero_add] at i1
      simp only [e3] at i1
      split_ifs at i1 <;> omega
    | succ j hj ih' =>
      intro hj'
      have i1 := ih' (by omega)
      have i2 := k2 j (by omega)
      have i3 := k1 (j + 1); have i4 := k1 j
      by_contra hc
      by_cases h5 : 2 * (j + 1 + 1) ≤ R
      · have i5 := k2 (j + 1) h5
        have i6 := k1 (j + 1 + 1)
        simp only [e3] at i2 i5
        split_ifs at i2 i5 <;> omega
      · simp only [e3] at i2
        split_ifs at i2 <;> omega
  have := grow (R / 2) (by omega) le_rfl
  have := k1 (R / 2)
  omega

/-- The same for the sum over the hexagons. -/
theorem dens3' (S : Tiling.Qi cs a b c π R) (H : Pts a b c 𝔻) (hG : NoShort a b 𝔻) (oa : 5 ≤ orderOf (a * c))
    (ob : orderOf (b * c) = m) (A : Finset (G ⧸ 𝔻)) (hA : A.card + 2 ≤ 3 * (R / 2)) :
    ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1) ≤ e3 A.card := by
  have h1 := dens3 S H hG oa ob _ A rfl hA
  rw [X_hex H] at h1
  omega

end SmallM
