import ChainsQ.Comb
import Chains.Dirty

/-! The bands of a chosen 3-chain as three partial matchings. In a mixed chain the bands of `P_0` and
`P_1` have a low end, which is in no other band. -/

namespace ChainsQ.Mix

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open SmallTurns hiding Hx
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

/-- The chosen ends of the bands of `P_0` and `P_1`. -/
def Low (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (s : ZMod 3 → Bool)
    (p : G ⧸ D) : Prop :=
  ∃ k j, k ≠ 2 ∧ 0 < j ∧ j ≤ i k ∧ p = (nb a b (g k * (c * b) ^ j) (s k) : G)

/-- The first ends of the bands of `P_2`. -/
def Fst (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (p : G ⧸ D) : Prop :=
  ∃ j, 0 < j ∧ j ≤ i 2 ∧ p = (nb a b (g 2 * (c * b) ^ j) false : G)

/-- The chosen ends are in no other band. -/
def Sol (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (s : ZMod 3 → Bool) : Prop :=
  ∀ k, k ≠ 2 → ∀ j, 0 < j → j ≤ i k → Solo a b c D g i neg (g k * (c * b) ^ j * W a b (s k))

section
variable (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg)
include H xb xc T B

lemma oth_ne {k : ZMod 3} {p : G ⧸ D} (h : oth a b c D g i k p ≠ p) :
    BK3 a b c D g i k p (oth a b c D g i k p) := by
  by_cases h1 : ∃ q, BK3 a b c D g i k p q
  · obtain ⟨q, h1⟩ := h1
    rwa [oth_eq H xb xc T B h1]
  · exact absurd (by unfold oth; rw [dite_eq_right h1]) h

lemma BK3_ne {k : ZMod 3} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) : q ≠ p :=
  (Bd.ne H xb xc T B ⟨k, h⟩).symm

variable (S : Sol a b c D g i neg s)
include S

/-- A band at a low point. -/
lemma low_eq {k k' : ZMod 3} {j j' : ℕ} {s' : Bool} (hk : k ≠ 2) (h0 : 0 < j) (hj : j ≤ i k)
    (h0' : 0 < j') (hj' : j' ≤ i k')
    (h : ((nb a b (g k' * (c * b) ^ j') s' : G) : G ⧸ D) = (nb a b (g k * (c * b) ^ j) (s k) : G)) :
    k' = k ∧ s' = s k := by
  have h1 := S k hk j h0 hj (g k' * (c * b) ^ j' * W a b s') (cut_W.2 (Or.inl ⟨k', j', s', h0', hj', rfl⟩))
    (by rw [pt_W H, pt_W H, h])
  have h2 := congrArg (hx a b) h1
  rw [hx_W H, hx_W H] at h2
  obtain ⟨rfl, rfl⟩ := ex_inj H xb xc T B h0' hj' hj h2
  refine ⟨rfl, ?_⟩
  by_contra hs
  have : s k' = !s' := bool_not hs
  rw [this] at h
  exact nb_ne' H _ _ h

/-- The bands are matchings as in `Inv3`. -/
theorem inv3 : Inv3 (oth a b c D g i) (Low a b c D g i s) := by
  have one : ∀ {p q k}, Low a b c D g i s p → BK3 a b c D g i k p q →
      ∃ j, 0 < j ∧ j ≤ i k ∧ k ≠ 2 ∧ q = (nb a b (g k * (c * b) ^ j) (!s k) : G) := by
    rintro p q k ⟨k₀, j₀, h1, h2, h3, h4⟩ ⟨j, s', h0, hj, e1, e2⟩
    obtain ⟨rfl, rfl⟩ := low_eq H xb xc T B S h1 h2 h3 h0 hj (e1.symm.trans h4)
    exact ⟨j, h0, hj, h1, e2⟩
  refine ⟨fun k p => ?_, fun k p hk h => ?_, fun p k k' h h1 h2 => ?_, fun p h => ?_⟩
  · by_cases h : oth a b c D g i k p = p
    · rw [h, h]
    · exact oth_eq H xb xc T B (oth_ne H xb xc T B h).symm
  · have h1 := oth_ne H xb xc T B h
    have nn : ∀ {p q}, BK3 a b c D g i k p q → Low a b c D g i s p → ¬ Low a b c D g i s q := by
      intro p q h1 h2 h3
      obtain ⟨j, h0, hj, -, e⟩ := one h2 h1
      obtain ⟨k₀, j₀, h4, h5, h6, h7⟩ := h3
      obtain ⟨rfl, h8⟩ := low_eq H xb xc T B S h4 h5 h6 h0 hj (e.symm.trans h7)
      cases hs : s k <;> rw [hs] at h8 <;> cases h8
    refine ⟨nn h1, fun h2 => ?_⟩
    obtain ⟨j, s', h0, hj, e1, e2⟩ := h1
    by_cases hs : s' = s k
    · exact ⟨k, j, hk, h0, hj, hs ▸ e1⟩
    · exact absurd ⟨k, j, hk, h0, hj, by rw [bool_not hs]; exact e2⟩ h2
  · obtain ⟨k₀, j₀, h3, h4, h5, h6⟩ := h
    obtain ⟨j, s', h0, hj, e1, -⟩ := oth_ne H xb xc T B h1
    obtain ⟨j', s'', h0', hj', e1', -⟩ := oth_ne H xb xc T B h2
    exact (low_eq H xb xc T B S h3 h4 h5 h0 hj (e1.symm.trans h6)).1.trans
      (low_eq H xb xc T B S h3 h4 h5 h0' hj' (e1'.symm.trans h6)).1.symm
  · obtain ⟨k, j, h1, h2, h3, rfl⟩ := h
    have h4 : BK3 a b c D g i k _ _ := ⟨j, s k, h2, h3, rfl, rfl⟩
    exact ⟨k, h1, by rw [oth_eq H xb xc T B h4]; exact BK3_ne H xb xc T B h4⟩

omit S in
lemma fst_or (p : G ⧸ D) (h : oth a b c D g i 2 p ≠ p) :
    Fst a b c D g i p ∨ Fst a b c D g i (oth a b c D g i 2 p) := by
  obtain ⟨j, s', h0, hj, e1, e2⟩ := oth_ne H xb xc T B h
  cases s'
  · exact Or.inl ⟨j, h0, hj, e1⟩
  · exact Or.inr ⟨j, h0, hj, e2⟩

omit S in
lemma bs_oth {p q : G ⧸ D} (h : Bd a b c D g i p q) : ∃ k, q = oth a b c D g i k p := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, (oth_eq H xb xc T B h).symm⟩

/-- Points of one component, in the form used for `Inv3`. -/
lemma bs_root {p q : G ⧸ D} (h : (Bs a b c D g i) p q) :
    root (oth a b c D g i) (Low a b c D g i s) q = root (oth a b c D g i) (Low a b c D g i s) p ∨
      root (oth a b c D g i) (Low a b c D g i s) q =
        oth a b c D g i 2 (root (oth a b c D g i) (Low a b c D g i s) p) :=
  root_eqv (inv3 H xb xc T B S) (fun _ _ h => bs_oth H xb xc T B h) h

/-- Two points of a component that are not low are the ends of a band of `P_2`. -/
lemma bs_two {p q : G ⧸ D} (h : (Bs a b c D g i) p q) (hne : p ≠ q) (h1 : ¬ Low a b c D g i s p)
    (h2 : ¬ Low a b c D g i s q) : BK3 a b c D g i 2 p q := by
  have h3 : q = oth a b c D g i 2 p := by
    refine comp_two (C := {p, q}) (inv3 H xb xc T B S) (fun x hx y hy => ?_) (by simp) (by simp)
      h1 h2 hne
    refine bs_root H xb xc T B S ?_
    rcases Finset.mem_insert.1 hx with x1 | x1 <;> rcases Finset.mem_insert.1 hy with y1 | y1
    · rw [x1, y1]
    · rw [x1, Finset.mem_singleton.1 y1]; exact h
    · rw [Finset.mem_singleton.1 x1, y1]; exact (Bs a b c D g i).symm h
    · rw [Finset.mem_singleton.1 x1, Finset.mem_singleton.1 y1]
  rw [h3]
  exact oth_ne H xb xc T B (by rw [← h3]; exact hne.symm)

variable [Fintype G]

lemma card_comp (p : G ⧸ D) : {q | (Bs a b c D g i) p q}.ncard ≤ 6 := by
  have h := comp_six (C := Finset.univ.filter fun q => (Bs a b c D g i) p q) (inv3 H xb xc T B S)
    fun x hx y hy => bs_root H xb xc T B S ((Bs a b c D g i).trans ((Bs a b c D g i).symm
      (Finset.mem_filter.1 hx).2) (Finset.mem_filter.1 hy).2)
  rwa [← BagTree.ncard_setOf] at h

omit H xb xc T B S in
lemma card_low : (Finset.univ.filter (Low a b c D g i s)).card ≤ i 0 + i 1 := by
  let F : Fin (i 0) ⊕ Fin (i 1) → G ⧸ D := Sum.elim
    (fun j => ((nb a b (g 0 * (c * b) ^ (j.1 + 1)) (s 0) : G) : G ⧸ D))
    (fun j => ((nb a b (g 1 * (c * b) ^ (j.1 + 1)) (s 1) : G) : G ⧸ D))
  have h : Finset.univ.filter (Low a b c D g i s) ⊆ Finset.univ.image F := by
    intro p hp
    obtain ⟨k, j, h1, h2, h3, rfl⟩ := (Finset.mem_filter.1 hp).2
    rcases z3 k with rfl | rfl | rfl
    · exact Finset.mem_image.2 ⟨Sum.inl ⟨j - 1, by omega⟩, Finset.mem_univ _, by
        simp only [F, Sum.elim_inl, Nat.sub_add_cancel h2]⟩
    · exact Finset.mem_image.2 ⟨Sum.inr ⟨j - 1, by omega⟩, Finset.mem_univ _, by
        simp only [F, Sum.elim_inr, Nat.sub_add_cancel h2]⟩
    · exact absurd rfl h1
  have := (Finset.card_le_card h).trans Finset.card_image_le
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this

omit H xb xc T B S in
lemma card_fst : (Finset.univ.filter (Fst a b c D g i)).card ≤ i 2 := by
  have h : Finset.univ.filter (Fst a b c D g i) ⊆ Finset.univ.image fun j : Fin (i 2) =>
      ((nb a b (g 2 * (c * b) ^ (j.1 + 1)) false : G) : G ⧸ D) := by
    intro p hp
    obtain ⟨j, h2, h3, rfl⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_image.2 ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by
        simp only [Nat.sub_add_cancel h2]⟩
  have := (Finset.card_le_card h).trans Finset.card_image_le
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- Few points are in three bands. -/
lemma card_tri : {p | Tri (oth a b c D g i) p}.ncard ≤ i 0 := by
  have F := inv3 H xb xc T B S
  have h : {p | Tri (oth a b c D g i) p} ⊆ Set.range fun j : Fin (i 0) =>
      ((nb a b (g 0 * (c * b) ^ (j.1 + 1)) (!s 0) : G) : G ⧸ D) := by
    intro p hp
    obtain ⟨j, s', h0, hj, e1, -⟩ := oth_ne H xb xc T B (hp 0)
    have hl : ¬ Low a b c D g i s p := fun h => by
      have := F.one p 0 1 h (hp 0) (hp 1)
      exact absurd this (by decide)
    have hs : s 0 ≠ s' := fun h => hl ⟨0, j, by decide, h0, hj, h ▸ e1⟩
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    simp only [Nat.sub_add_cancel h0]
    rw [e1, bool_not hs]
  have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (ncard_range_le _)
  rwa [Fintype.card_fin] at h1

end

/-- The low ends exist for a chosen chain. -/
theorem exists_sol [Finite G] {e : ZMod 3 → Bool} (H : Pts a b c D)
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
    (hB : Best a b c (fun k => i k + 1) e) : ∃ s, Sol a b c D g i neg s := by
  have h : ∀ k, ∃ s, k ≠ 2 → ∀ j, 0 < j → j ≤ i k → Solo a b c D g i neg (g k * (c * b) ^ j * W a b s) := by
    intro k
    by_cases hk : k = 2
    · exact ⟨true, fun h => absurd hk h⟩
    · obtain ⟨s, hs⟩ := solo_end H hF xa xb xc T B hE hB hk
      exact ⟨s, fun _ => hs⟩
  choose s hs using h
  exact ⟨s, hs⟩

end ChainsQ.Mix
