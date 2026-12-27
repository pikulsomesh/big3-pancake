import SmallM.Many

/-! **Few hexagons inside a small set.** If the group looks like the tiling for relations with at most `R` letters
`a`, then `x(B) ≤ 2 |B| - 4` for `3 ≤ |B| ≤ 3 ⌊R / 2⌋` (`dens2`), where `x(B)` is the sum of (points in `B`) `- 1` over
the hexagons. In a smallest counterexample every part loses much when it is taken out, so the points in reach of a
point grow by at least 3 with each step. -/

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
def e2 (n : ℕ) : ℕ := if n < 3 then n - 1 else 2 * n - 4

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
theorem dens2 (S : Tiling.Qi cs a b c π R) (H : Pts a b c 𝔻) (hG : NoShort a b 𝔻) (hR : 4 ≤ R) : ∀ (n : ℕ) (A : Finset (G ⧸ 𝔻)), A.card = n →
    n ≤ 3 * (R / 2) → Tiling.X a b 𝔻 A ≤ 6 * e2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hn
  by_cases h3 : n < 3
  · rw [e2, ite_eq_left h3, ← hA]; exact X_two H hG (by omega)
  by_contra hX
  rw [e2, ite_eq_right h3] at hX
  obtain ⟨p₀, hp₀⟩ := card_pos.1 (show 0 < A.card by omega)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p₀
  set B := A.image fun p => g⁻¹ • p with hBd
  have hB : B.card = n := by rw [hBd, card_image_of_injective _ (MulAction.injective _), hA]
  have hXB : Tiling.X a b 𝔻 B = Tiling.X a b 𝔻 A := by
    have := Tiling.X_smul (a := a) (b := b) g⁻¹ A
    convert this
  obtain ⟨k, k0, k1, k2⟩ := S.reach H (B := B) (mem_image.2 ⟨_, hp₀, by rw [Pts.smul_mk, inv_mul_cancel]⟩)
    (Φ := fun x y z => 2 * n - 1 + y ≤ 2 * z + e2 (n - x)) (fun x y y' z h h' => by omega) fun r C hr h1 h2 h4 => by
      have q1 := S.meet H hr h1 h2 h4
      have q2 := Tiling.X_sdiff (a := a) (b := b) B C
      have q3 := card_sdiff_add_card_eq_card h2
      have q4 := card_pos.2 ⟨_, h4⟩
      have q5 : Tiling.X a b 𝔻 (B \ C) ≤ 6 * e2 (n - C.card) := by
        refine ih (n - C.card) (by omega) (B \ C) ?_ (by omega)
        have : (B \ C).card + C.card = B.card := by convert q3
        omega
      have q6 : Tiling.X a b 𝔻 B + (12 + 6 * nb a 𝔻 (nxt a b 𝔻 B C)) ≤ 6 * e2 (n - C.card) + 12 * (nxt a b 𝔻 B C).card := by
        have q7 := q2.trans (Nat.add_le_add_right (m := 6 * e2 (n - C.card)) (by convert q5) _)
        omega
      omega
  have j0 := k2 0 (by omega)
  rw [k0, zero_add] at j0
  by_cases h4 : n = 3
  · subst h4
    have := k1 1; have := k1 2
    have j1 := k2 1 (by omega)
    rw [show 1 + 1 = 2 from rfl] at j1
    simp only [e2] at j0 j1
    split_ifs at j0 j1 <;> omega
  have grow : ∀ j, j ≤ R / 2 → 3 * j + 1 ≤ k j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih' =>
      intro hj
      have i1 := ih' (by omega)
      have i2 := k2 j (by omega)
      clear hX hXB
      have i3 := k1 (j + 1); have i4 := k1 j; have i5 := k1 1
      simp only [e2] at j0 i2
      split_ifs at j0 i2 <;> omega
  have := grow _ le_rfl
  have := k1 (R / 2)
  omega

/-- The same for the sum over the hexagons. -/
theorem dens2' (S : Tiling.Qi cs a b c π R) (H : Pts a b c 𝔻) (hG : NoShort a b 𝔻) (hR : 4 ≤ R) (A : Finset (G ⧸ 𝔻))
    (h3 : 3 ≤ A.card) (hA : A.card ≤ 3 * (R / 2)) :
    ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1) ≤ 2 * A.card - 4 := by
  have h1 := dens2 S H hG hR _ A rfl hA
  rw [X_hex H, e2, ite_eq_right (by omega)] at h1
  omega

end SmallM
