import Reflection.Pick
import ReflDense.Few

/-! Each special cycle gets an untouched hexagon whose two other points are clean: as in
`Reflection`, but only for the common neighbours of points on a common hexagon. -/

namespace ReflDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H R

/-- `P_0` and `P_1` are neighbours. -/
lemma nb_P (k : ZMod 2) : Nb a D (g (k + 1) : G ⧸ D) (g k : G ⧸ D) := by
  obtain ⟨z, h1, h2⟩ := adj_P H R k
  exact ⟨z * a, h2, by rw [H.aa]; exact h1⟩

include xb xc E
variable [Finite G]

lemma card_cm {J : ℕ} (hJ : ColCommon a D J) : {p | Cm a b c D g i p}.ncard ≤ J := by
  refine (Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _)).trans (hJ (g (0 + 1)) (g 0) (nb_P H R 0))
  obtain ⟨q, h1⟩ := hp (0 + 1)
  obtain ⟨q', h2⟩ := hp 0
  exact ⟨h1.nbr H xb xc E R, h2.nbr H xb xc E R⟩

lemma card_dirty2 {J : ℕ} (hJ : ColCommon a D J) :
    {p | Dirty a b c D g i neg p}.ncard ≤ 4 + 3 * J := by
  let o : ZMod 2 → G ⧸ D → G ⧸ D := fun k p =>
    if h : ∃ q, BK a b c D g i k p q then h.choose else p
  have ho : ∀ {k p q}, BK a b c D g i k p q → o k p = q := fun {k p q} h => by
    have h1 : ∃ q, BK a b c D g i k p q := ⟨q, h⟩
    simp only [o]
    rw [dite_eq_left h1]
    exact BK.uniq H xb xc E R h1.choose_spec h
  have h : {p | Dirty a b c D g i neg p} ⊆ ({p | OnC a b c D g i neg p} ∪ {p | Cm a b c D g i p}) ∪
      ⋃ k, o k '' {p | Cm a b c D g i p} := by
    rintro p (h | h | ⟨q, ⟨k, hq⟩, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Set.mem_iUnion.2 ⟨k, q, h, ho hq.symm⟩)
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ {p | Cm a b c D g i p})
    (⋃ k, o k '' {p | Cm a b c D g i p})
  have h3 := Set.ncard_union_le {p | OnC a b c D g i neg p} {p | Cm a b c D g i p}
  have h4 := ncard_iUnion_le' (s := fun k => o k '' {p | Cm a b c D g i p})
    fun k => (Set.ncard_image_le (Set.toFinite _) : _ ≤ {p | Cm a b c D g i p}.ncard)
  have h5 := card_cm H xb xc E R hJ
  have h6 := card_onC2 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  rw [ZMod.card] at h4
  omega

include xa I in
theorem card_spc {J : ℕ} (hJ : ColCommon a D J) :
    Nat.card {z // Spc a b c D g i neg z} ≤ 17 + 12 * J := by
  let F : Option ({v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D) ∧
      ¬ OnC a b c D g i neg (v : G ⧸ D)} × Bool) → Cyl a b c g i neg := fun t => match t with
    | none => cyl a b c g i neg (g 0)
    | some (v, s) => cyl a b c g i neg (if s then v.1 * b else v.1)
  have hF : ∀ z : {z // Spc a b c D g i neg z}, ∃ t, F t = z.1 := by
    rintro ⟨_, x, rfl, h1⟩
    rcases dirty_cut H I xa xb xc E R h1 with h | ⟨v, hv, hvd, hvo, h | h⟩
    · exact ⟨none, cyl_eq.2 h⟩
    · exact ⟨some (⟨v, hv, hvd, hvo⟩, false), cyl_eq.2 h.symm⟩
    · exact ⟨some (⟨v, hv, hvd, hvo⟩, true), cyl_eq.2 h.symm⟩
  choose t ht using hF
  have hinj : Function.Injective t := fun z z' h => Subtype.ext (by rw [← ht, ← ht, h])
  have h1 := Nat.card_le_card_of_injective t hinj
  rw [Finite.card_option, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at h1
  have h2 := card_cuts2 H xa xb xc E R
  have h3 := card_dirty2 H xb xc E R hJ
  omega

/-- A hexagon at a point other than `P_0`, `P_1`, that has few common neighbours with these points. -/
lemma exists_at {J : ℕ} {v : G} (nP : ∀ k, (g k : G ⧸ D) ≠ v)
    (hJ : ∀ k, {q | Nb a D (g k : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}.ncard ≤ J)
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + 2 * J + Y.ncard) < orderOf (c * b)) :
    ∃ e : G, (e : G ⧸ D) = v ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y := by
  let X : Set (G ⧸ D) := ({p | OnC a b c D g i neg p} ∪
    ⋃ k, {q | Nb a D (g k : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}) ∪ Y
  have hX : X.ncard ≤ 4 + 2 * J + Y.ncard := by
    have h1 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪
      ⋃ k, {q | Nb a D (g k : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}) Y
    have h2 := Set.ncard_union_le {p | OnC a b c D g i neg p}
      (⋃ k, {q | Nb a D (g k : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q})
    have h3 := card_onC2 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h4 := ncard_iUnion_le' (n := J)
      (s := fun k => {q | Nb a D (g k : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}) hJ
    rw [ZMod.card] at h4
    exact h1.trans (by omega)
  obtain ⟨j, hj, f⟩ := pick2 H xb xc E (u := v) (N := Finset.range (orderOf (c * b)))
    (fun j hj => Finset.mem_range.1 hj) X (by rw [Finset.card_range]; omega)
  refine ⟨v * (c * b) ^ j, p_pow H _ _, untouched_of H R fun k hk => ?_, fun s =>
    ⟨⟨fun h => f s (Or.inl (Or.inl h)), ?_⟩, fun h => f s (Or.inr h)⟩⟩
  · obtain ⟨s, hs⟩ := on_nb H hk (by rw [p_pow H]; exact nP k)
    exact f s (Or.inl (Or.inl (Or.inl ⟨k, hs.symm⟩)))
  · rintro q ⟨k, hq⟩
    refine f s (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨k, hq.nbr H xb xc E R, ?_⟩)))
    refine nb_of_on H (fun h => ?_) ⟨_, rfl, p_pow H _ _⟩ (On.nb H _ _)
    exact nb_ne H (v * (c * b) ^ j) s (by rw [← h, p_pow H])


end

end ReflDense
