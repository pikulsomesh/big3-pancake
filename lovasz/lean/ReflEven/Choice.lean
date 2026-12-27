import ReflDense.Pick

/-! A curve with small turns has few bands, so few points are in a band. This replaces the bound on
common neighbours in `ReflDense`. Here `J` bounds the number of bands at each of the two points. -/

namespace ReflEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The points in a band at `P_k`. -/
def Bp (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (k : ZMod 2) : Set (G ⧸ D) :=
  {p | ∃ q, BK a b c D g i k p q}

/-- There are two points for each band. -/
lemma card_Bp [Finite G] {J : ℕ} (hJ : ∀ k, i k ≤ J) (k : ZMod 2) :
    (Bp a b c D g i k).ncard ≤ 2 * J := by
  have h : Bp a b c D g i k ⊆ ((Finset.Icc 1 (i k) ×ˢ (Finset.univ : Finset Bool)).image
      fun t => ((nb a b (g k * (c * b) ^ t.1) t.2 : G) : G ⧸ D) : Finset (G ⧸ D)) := by
    rintro p ⟨q, j, s, h0, hj, h1, -⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(j, s), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨h0, hj⟩, Finset.mem_univ _⟩, h1.symm⟩)
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_bool]
  have := hJ k
  omega

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H R xb xc E
variable [Finite G]

lemma card_cm {J : ℕ} (hJ : ∀ k, i k ≤ J) : {p | Cm a b c D g i p}.ncard ≤ 2 * J :=
  (Set.ncard_le_ncard (t := Bp a b c D g i 0) (fun p (hp : Cm a b c D g i p) => hp 0)
    (Set.toFinite _)).trans (card_Bp (a := a) (b := b) (c := c) (D := D) (g := g) hJ 0)

lemma card_dirty2 {J : ℕ} (hJ : ∀ k, i k ≤ J) :
    {p | Dirty a b c D g i neg p}.ncard ≤ 4 + 6 * J := by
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
theorem card_spc {J : ℕ} (hJ : ∀ k, i k ≤ J) :
    Nat.card {z // Spc a b c D g i neg z} ≤ 17 + 24 * J := by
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

omit H xb xc E R in
/-- The points that are not free, and those of a given set. -/
lemma card_bad {J : ℕ} (hJ : ∀ k, i k ≤ J) (Y : Set (G ⧸ D)) :
    (({p | OnC a b c D g i neg p} ∪ ⋃ k, Bp a b c D g i k) ∪ Y).ncard ≤ 4 + 4 * J + Y.ncard := by
  have h1 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ ⋃ k, Bp a b c D g i k) Y
  have h2 := Set.ncard_union_le {p | OnC a b c D g i neg p} (⋃ k, Bp a b c D g i k)
  have h3 := card_onC2 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
  have h4 := ncard_iUnion_le' (n := 2 * J) (s := fun k => Bp a b c D g i k) fun k =>
    card_Bp hJ k
  rw [ZMod.card] at h4
  omega

/-- A hexagon at a point other than `P_0`, `P_1`, with two free points. -/
lemma exists_at {J : ℕ} (hJ : ∀ k, i k ≤ J) {v : G} (nP : ∀ k, (g k : G ⧸ D) ≠ v)
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + 4 * J + Y.ncard) < orderOf (c * b)) :
    ∃ e : G, (e : G ⧸ D) = v ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y := by
  have hX := card_bad (a := a) (b := b) (c := c) (D := D) (g := g) (neg := neg) hJ Y
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := v)
    (N := Finset.range (orderOf (c * b))) (fun j hj => Finset.mem_range.1 hj) _
    (by rw [Finset.card_range]; exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hX) hm)
  refine ⟨v * (c * b) ^ j, p_pow H _ _, untouched_of H R fun k hk => ?_, fun s =>
    ⟨⟨fun h => f s (Or.inl (Or.inl h)), ?_⟩, fun h => f s (Or.inr h)⟩⟩
  · obtain ⟨s, hs⟩ := on_nb H hk (by rw [p_pow H]; exact nP k)
    exact f s (Or.inl (Or.inl (Or.inl ⟨k, hs.symm⟩)))
  · rintro q ⟨k, hq⟩
    exact f s (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨k, q, hq⟩)))

include I xa

/-- A hexagon for a special cycle that is not the long one. -/
lemma exists_he {J : ℕ} (hJ : ∀ k, i k ≤ J)
    {z : Cyl a b c g i neg} (hz : Spc a b c D g i neg z) (hz0 : z ≠ cyl a b c g i neg (g 0))
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + 4 * J + Y.ncard) < orderOf (c * b)) :
    ∃ e, cyl a b c g i neg e = z ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y := by
  obtain ⟨x, rfl, hx1⟩ := hz
  rcases dirty_cut H I xa xb xc E R hx1 with h | ⟨v, hv, -, hvo, hvx⟩
  · exact absurd (cyl_eq.2 h.symm) hz0
  have nP : ∀ k, (g k : G ⧸ D) ≠ v := fun k h => hvo (Or.inl ⟨k, h.symm⟩)
  obtain ⟨e, h1, h2, h3⟩ := exists_at H xb xc E R hJ nP Y hm
  have hf : ∀ y : G, (y : G ⧸ D) = v → Re a b c g i neg v y := fun y hy =>
    full_off2 H I xa xb xc E R (fun k => (nP k).symm) hy
  refine ⟨e, cyl_eq.2 ((hf e h1).symm.trans ?_), h2, h3⟩
  rcases hvx with h | h
  · exact h.symm
  · exact (hf _ (H.pb v)).trans h.symm

/-- A hexagon for the long cycle. -/
lemma exists_h0 {J : ℕ} (hJ : ∀ k, i k ≤ J) (hm : 100 * (J + 1) ≤ orderOf (c * b)) :
    ∃ e : G, cyl a b c g i neg e = cyl a b c g i neg (g 0) ∧
      (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) := by
  have w := R.wide 0
  have n2 := E.n2
  have nm := E.nm
  have h00 := E.n0
  have hX := card_bad (a := a) (b := b) (c := c) (D := D) (g := g) (neg := neg) hJ ∅
  rw [Set.ncard_empty] at hX
  have i0 := hJ 0
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := g 0)
    (N := Finset.Ico (i 0 + 2) (orderOf (c * b))) (fun j hj => (Finset.mem_Ico.1 hj).2) _
    (by rw [Nat.card_Ico]; exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hX) (by omega))
  have hj := Finset.mem_Ico.1 hj
  -- the hexagon is none of the changed ones
  have key : ∀ k l, l ≤ i k + 1 → hx a b (g k * (c * b) ^ l) ≠ hx a b (g 0 * (c * b) ^ j) := by
    intro k l hl h
    have t := R.turn k
    rcases t2 0 k with rfl | rfl
    · have := hx_num H xb xc (by omega) hj.2 h
      omega
    · have h1 := onP2 (a := a) (b := b) (c := c) (g := g) H (0 + 1) l
      rw [h] at h1
      rcases both H xb xc E R hj.2 h1 with h2 | h2 <;> omega
  have hI : ¬ Inner b c g i (g 0 * (c * b) ^ j) := by
    rintro ⟨k, l, h0, hl, h⟩
    refine key k l (by omega) ?_
    rcases h with h | h <;> rw [h]
    rw [hx_b H]
  refine ⟨g 0 * (c * b) ^ j, cyl_eq.2 ?_, ?_, fun s => ⟨fun h => f s (Or.inl (Or.inl h)), ?_⟩⟩
  · refine (long_reach H I xa xb xc E R ?_ 0).symm
    rw [rep_not hI, p_pow H]; exact Or.inl ⟨0, rfl⟩
  · intro x hx0
    rw [hx_iff H] at hx0
    refine ShortChains.col_a ?_ ?_
    · rintro ⟨k, l, hl, rfl | rfl⟩
      · exact key k l (by omega) hx0
      · rw [← pow_b H, hx_b H] at hx0
        exact key k (l + 1) (by omega) hx0
    · rintro ⟨u, hu, h⟩
      have h3 : hx a b u = hx a b (g 0 * (c * b) ^ j) := by
        rcases h with rfl | rfl
        · exact hx0
        · rwa [hx_b H] at hx0
      rcases cut_form H hu with ⟨k, -, rfl⟩ | ⟨k, l, -, h0, hl, -, h4, -⟩
      · rw [nxt, hx_a H, hx_b H] at h3
        exact key k _ le_rfl h3
      · exact key k l (by omega) (h4.symm.trans h3)
  · rintro q ⟨k, hq⟩
    exact f s (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨k, q, hq⟩)))

end

end ReflEven
