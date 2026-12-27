import Reflection.Reduce
import Reflection.Heal

/-! Each special cycle gets an untouched hexagon whose two other points are clean
(`ODD_OVERLAP.md`, 5.5). -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- A **free** point: off the curve and in no band. -/
def Fre (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (p : G ⧸ D) : Prop := ¬ OnC a b c D g i neg p ∧ ∀ q, ¬ Bd a b c D g i p q

lemma Fre.clean {p : G ⧸ D} (h : Fre a b c D g i neg p) : ¬ Dirty a b c D g i neg p := by
  rintro (h1 | h1 | ⟨q, h1, -⟩)
  · exact h.1 h1
  · obtain ⟨q, hq⟩ := h1 0
    exact h.2 q ⟨0, hq⟩
  · exact h.2 q h1

lemma Fre.sm {p q : G ⧸ D} (h : Fre a b c D g i neg p) (h' : Sm a b c D g i p q) : q = p :=
  h'.resolve_right (h.2 q)

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E

variable [Finite G]

/-- One of many hexagons at a point has its two other points outside `X`. -/
lemma pick2 {u : G} {N : Finset ℕ} (hlt : ∀ j ∈ N, j < orderOf (c * b)) (X : Set (G ⧸ D))
    (hN : 2 * X.ncard < N.card) :
    ∃ j ∈ N, ∀ s, ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∉ X := by
  by_contra hcon
  have hbad : ∀ t : N, ∃ s, ((nb a b (u * (c * b) ^ t.1) s : G) : G ⧸ D) ∈ X := by
    rintro ⟨j, hj⟩
    by_contra ht
    push Not at ht
    exact hcon ⟨j, hj, ht⟩
  choose s hs using hbad
  have hinj : Function.Injective fun t : N => ((⟨_, hs t⟩ : X), s t) := by
    intro t t' h
    have h2 : s t = s t' := congrArg Prod.snd h
    have h1 : ((nb a b (u * (c * b) ^ t.1) (s t) : G) : G ⧸ D) =
      (nb a b (u * (c * b) ^ t'.1) (s t') : G) := Subtype.ext_iff.1 (congrArg Prod.fst h)
    rw [← h2] at h1
    exact Subtype.ext (E.num H xb xc (hlt _ t.2) (hlt _ t'.2) _ h1)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h1
  omega

include R

/-! ### Counting -/

omit H xb xc E R in
lemma card_onC2 : {p | OnC a b c D g i neg p}.ncard ≤ 4 := by
  have h : {p | OnC a b c D g i neg p} ⊆ (Set.range fun k => (g k : G ⧸ D)) ∪
      Set.range fun k => ((nxt a b c g i k : G) : G ⧸ D) := by
    rintro p (⟨k, h⟩ | ⟨k, -, h⟩)
    · exact Or.inl ⟨k, h.symm⟩
    · exact Or.inr ⟨k, h.symm⟩
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le (Set.range fun k => (g k : G ⧸ D))
    (Set.range fun k => ((nxt a b c g i k : G) : G ⧸ D))
  have h3 := ncard_range_le fun k => (g k : G ⧸ D)
  have h4 := ncard_range_le fun k => ((nxt a b c g i k : G) : G ⧸ D)
  rw [ZMod.card] at h3 h4
  omega

lemma card_cm {J : ℕ} (hJ : Common a D J) : {p | Cm a b c D g i p}.ncard ≤ J := by
  refine (Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _)).trans (hJ _ _ (pne H R 0))
  obtain ⟨q, h1⟩ := hp (0 + 1)
  obtain ⟨q', h2⟩ := hp 0
  exact ⟨h1.nbr H xb xc E R, h2.nbr H xb xc E R⟩

lemma card_dirty2 {J : ℕ} (hJ : Common a D J) :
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

/-- A hexagon at a point other than `P_0`, `P_1`. -/
lemma exists_at {J : ℕ} (hJ : Common a D J) {v : G} (nP : ∀ k, (g k : G ⧸ D) ≠ v)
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
      (s := fun k => {q | Nb a D (g k : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}) fun k => hJ _ _ (nP k)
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

include xa

/-- There are at most two cut edges at each point off the curve. -/
lemma card_cuts2 : {v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D) ∧
    ¬ OnC a b c D g i neg (v : G ⧸ D)}.ncard ≤ {p | Dirty a b c D g i neg p}.ncard * 2 := by
  have h1 : ∀ v : {v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D) ∧
      ¬ OnC a b c D g i neg (v : G ⧸ D)}, ∃ k, ∃ j s, 0 < j ∧ j ≤ i k ∧
        (v.1 : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) ∧
        hx a b v.1 = hx a b (g k * (c * b) ^ j) := by
    rintro ⟨v, hv, -, h⟩
    rcases cut_form H hv with ⟨k, hk, rfl⟩ | ⟨k, j, s, h0, hj, e, e', -⟩
    · exact absurd (Or.inr ⟨k, hk, rfl⟩) h
    · exact ⟨k, j, s, h0, hj, e, e'⟩
  choose t ht using h1
  let F : {v | Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D) ∧
      ¬ OnC a b c D g i neg (v : G ⧸ D)} → {p | Dirty a b c D g i neg p} × ZMod 2 :=
    fun v => (⟨_, v.2.2.1⟩, t v)
  have hF : Function.Injective F := by
    intro v w h
    have h1 : (v.1 : G ⧸ D) = w.1 := Subtype.ext_iff.1 (congrArg Prod.fst h)
    have h2 : t v = t w := congrArg Prod.snd h
    obtain ⟨j, s, h0, hj, e, e'⟩ := ht v
    obtain ⟨j', s', h0', hj', e1, e1'⟩ := ht w
    rw [← h2] at hj' e1 e1'
    obtain ⟨rfl, -⟩ := mid' H xb xc E R h0 hj h0' hj' (by rw [← e, ← e1, h1])
    exact Subtype.ext (cut_same H xa xb xc E R v.2.1 w.2.1 h1 (by rw [e', e1']))
  have h2 := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h2
  exact h2

include I

theorem card_spc {J : ℕ} (hJ : Common a D J) :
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

/-! ### Choosing -/

/-- A hexagon for a special cycle that is not the long one. -/
lemma exists_he {J : ℕ} (hJ : Common a D J)
    {z : Cyl a b c g i neg} (hz : Spc a b c D g i neg z) (hz0 : z ≠ cyl a b c g i neg (g 0))
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + 2 * J + Y.ncard) < orderOf (c * b)) :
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
lemma exists_h0 {J : ℕ} (hJ : Common a D J) (hm : 100 * (J + 1) ≤ orderOf (c * b)) :
    ∃ e : G, (e : G ⧸ D) = g 0 ∧ ¬ Inner b c g i e ∧ cyl a b c g i neg e = cyl a b c g i neg (g 0) ∧
      (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      (∀ s, ¬ Dirty a b c D g i neg (nb a b e s : G)) ∧
      ∀ s s', Sm a b c D g i (nb a b e s : G) (nb a b e s' : G) → s = s' := by
  have w := R.wide 0
  have n2 := E.n2
  have nm := E.nm
  have h00 := E.n0
  let X : Set (G ⧸ D) := {p | Dirty a b c D g i neg p} ∪
    {q | Nb a D (g (0 + 1) : G ⧸ D) q ∧ Nb a D (g 0 : G ⧸ D) q}
  have hX : X.ncard ≤ 4 + 4 * J := by
    have h1 := Set.ncard_union_le {p | Dirty a b c D g i neg p}
      {q | Nb a D (g (0 + 1) : G ⧸ D) q ∧ Nb a D (g 0 : G ⧸ D) q}
    have h2 := card_dirty2 H xb xc E R hJ
    have h3 := hJ _ _ (pne H R 0)
    exact h1.trans (by omega)
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := g 0)
    (N := Finset.Ico (i 0 + 2) (orderOf (c * b))) (fun j hj => (Finset.mem_Ico.1 hj).2) X
    (by rw [Nat.card_Ico]; omega)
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
  refine ⟨g 0 * (c * b) ^ j, p_pow H _ _, hI, cyl_eq.2 ?_, ?_, fun s h => f s (Or.inl h), ?_⟩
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
  · intro s s' h
    by_contra hs
    obtain rfl := bnot_of_ne hs
    rcases h with h | ⟨k, hB⟩
    · exact nb_ne' H _ s h.symm
    · rcases t2 0 k with rfl | rfl
      · obtain ⟨l, t, h0, hl, e1, e2⟩ := hB
        by_cases hst : s = t
        · subst hst
          have := E.num H xb xc hj.2 (by omega) _ e1
          omega
        · obtain rfl := bnot_of_ne hst
          have hl' : l < orderOf (c * b) := by omega
          cases s
          · have h1 := E.flip H xb xc hj.2 hl' e1
            have h2 := E.flip H xb xc hl' hj.2 e2.symm
            omega
          · have h1 := E.flip H xb xc hl' hj.2 e1.symm
            have h2 := E.flip H xb xc hj.2 hl' e2
            omega
      · refine f s (Or.inr ⟨hB.nbr H xb xc E R, ?_⟩)
        refine nb_of_on H (fun h => ?_) (onP2 H 0 j) (On.nb H _ _)
        exact nb_neP H 0 j s h.symm

/-- **All special cycles get hexagons**, whose other points are clean and on different cycles. For
the special cycles but the long one these points are free. -/
theorem exists_choice2 {J : ℕ} (hJ : Common a D J) (hm : 200 * (J + 1) ≤ orderOf (c * b)) :
    ∃ e : {z // Spc a b c D g i neg z} → G, (∀ z, cyl a b c g i neg (e z) = z.1) ∧
      (∀ z, ∀ x ∈ hexagon a b (e z), col0 a b c g i neg x = a) ∧
      (∀ z s, ¬ Dirty a b c D g i neg (nb a b (e z) s : G)) ∧
      (∀ z, z.1 ≠ cyl a b c g i neg (g 0) → ∀ s, Fre a b c D g i neg (nb a b (e z) s : G)) ∧
      ∀ z z' s s', Sm a b c D g i (nb a b (e z) s : G) (nb a b (e z') s' : G) → z = z' ∧ s = s' := by
  obtain ⟨e₀, -, -, h1, h2, h3, h4⟩ := exists_h0 H I xa xb xc E R hJ (by omega)
  let Y₀ : Set (G ⧸ D) := ⋃ s, {q | Sm a b c D g i (nb a b e₀ s : G) q}
  have hY₀ : Y₀.ncard ≤ 4 := by
    have := ncard_iUnion_le' (n := 2)
      (s := fun s => {q | Sm a b c D g i (nb a b e₀ s : G) q}) fun s => by
      have hs : ∃ q₀, {q | Sm a b c D g i (nb a b e₀ s : G) q} ⊆ {((nb a b e₀ s : G) : G ⧸ D), q₀} := by
        by_cases h1 : ∃ q₀, Bd a b c D g i (nb a b e₀ s : G) q₀
        · obtain ⟨q₀, h1⟩ := h1
          exact ⟨q₀, fun q hq => hq.imp id fun h => clean_uniq H xb xc E R (h3 s) h1 h⟩
        · push Not at h1
          exact ⟨((nb a b e₀ s : G) : G ⧸ D), fun q hq => Or.inl (hq.resolve_right (h1 q))⟩
      obtain ⟨q₀, hs⟩ := hs
      have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
      have h2 := Set.ncard_insert_le ((nb a b e₀ s : G) : G ⧸ D) {q₀}
      rw [Set.ncard_singleton] at h2
      omega
    rwa [Fintype.card_bool] at this
  let Z := {z // Spc a b c D g i neg z ∧ z ≠ cyl a b c g i neg (g 0)}
  have := Fintype.ofFinite Z
  have hZ : Fintype.card Z ≤ 17 + 12 * J := by
    rw [← Nat.card_eq_fintype_card]
    refine le_trans ?_ (card_spc H I xa xb xc E R hJ)
    exact Nat.card_le_card_of_injective (fun z : Z => (⟨z.1, z.2.1⟩ : {z // Spc a b c D g i neg z}))
      fun z z' h => Subtype.ext (congrArg (fun w => w.1) h)
  obtain ⟨e, k1, k2⟩ := ShortChains.greedy (Z := Z) (fun e s => ((nb a b e s : G) : G ⧸ D))
    (fun z e => cyl a b c g i neg e = z.1 ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y₀)
    fun z Y hY => by
      have := Set.ncard_union_le Y₀ Y
      obtain ⟨e, f1, f2, f3⟩ := exists_he H I xa xb xc E R hJ z.2.1 z.2.2 (Y₀ ∪ Y) (by omega)
      exact ⟨e, ⟨f1, f2, fun s => ⟨(f3 s).1, fun h => (f3 s).2 (Or.inl h)⟩⟩,
        fun s h => (f3 s).2 (Or.inr h)⟩
  let F : {z // Spc a b c D g i neg z} → G := fun z =>
    if h : z.1 = cyl a b c g i neg (g 0) then e₀ else e ⟨z.1, z.2, h⟩
  have F0 : ∀ z, z.1 = cyl a b c g i neg (g 0) → F z = e₀ := fun z h => by
    simp only [F]; rw [dite_eq_left h]
  have F1 : ∀ z (h : z.1 ≠ cyl a b c g i neg (g 0)), F z = e ⟨z.1, z.2, h⟩ := fun z h => by
    simp only [F]; rw [dite_eq_right h]
  refine ⟨F, fun z => ?_, fun z => ?_, fun z s => ?_, fun z hz s => ?_, fun z z' s s' h => ?_⟩
  · by_cases hz : z.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz, h1, hz]
    · rw [F1 z hz]; exact (k1 _).1
  · by_cases hz : z.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz]; exact h2
    · rw [F1 z hz]; exact (k1 _).2.1
  · by_cases hz : z.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz]; exact h3 s
    · rw [F1 z hz]; exact ((k1 _).2.2 s).1.clean
  · rw [F1 z hz]; exact ((k1 _).2.2 s).1
  · by_cases hz : z.1 = cyl a b c g i neg (g 0) <;> by_cases hz' : z'.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz, F0 z' hz'] at h
      exact ⟨Subtype.ext (hz.trans hz'.symm), h4 s s' h⟩
    · rw [F0 z hz, F1 z' hz'] at h
      exact absurd (Set.mem_iUnion.2 ⟨s, h⟩) ((k1 _).2.2 s').2
    · rw [F1 z hz, F0 z' hz'] at h
      exact absurd (Set.mem_iUnion.2 ⟨s', h.symm⟩) ((k1 _).2.2 s).2
    · rw [F1 z hz, F1 z' hz'] at h
      have h5 := ((k1 ⟨z.1, z.2, hz⟩).2.2 s).1.sm h
      by_cases hzz : z = z'
      · subst hzz
        refine ⟨rfl, ?_⟩
        by_contra hs
        obtain rfl := bnot_of_ne hs
        exact nb_ne' H _ s h5.symm
      · exact absurd h5.symm (k2 _ _ s s' fun h => hzz (Subtype.ext (congrArg (fun w => w.1) h)))

/-- **The chosen hexagons.** -/
theorem exists_red {J : ℕ} (hJ : Common a D J) (hm : 200 * (J + 1) ≤ orderOf (c * b)) :
    ∃ E₀ Rm, Red a b c D g i neg E₀ Rm ∧ {p | Av a b c D g i neg Rm p}.ncard ≤ 38 + 27 * J := by
  obtain ⟨e, e1, e2, e3, -, e5⟩ := exists_choice2 H I xa xb xc E R hJ hm
  have := Fintype.ofFinite {z // Spc a b c D g i neg z}
  have cS := card_spc H I xa xb xc E R hJ
  rw [Nat.card_eq_fintype_card] at cS
  have einj : Function.Injective e := fun z z' h => Subtype.ext (by rw [← e1, ← e1, h])
  let A : Set (Cyl a b c g i neg) := {z | Spc a b c D g i neg z}
  let B : Set (Cyl a b c g i neg) := Set.range fun z => cyl a b c g i neg (nb a b (e z) false)
  have cy' : ∀ z s z' s', cyl a b c g i neg (nb a b (e z) s) = cyl a b c g i neg (nb a b (e z') s') →
      z = z' ∧ s = s' := fun z s z' s' h =>
    e5 z z' s s' ((reach_iff H I xa xb xc E R (e3 z s) (e3 z' s')).1 (cyl_eq.1 h))
  have hT' : ∀ z, cyl a b c g i neg (nb a b (e z) true) ∉ A ∪ B := by
    rintro z (h | ⟨z', h⟩)
    · exact not_spc H I xa xb xc E R (e3 z true) h
    · exact absurd (cy' _ _ _ _ h).2 (by decide)
  refine ⟨Finset.univ.image e, A ∪ B, ⟨?_, fun z hz => Or.inl hz, fun x hx' => ?_, fun Q hQ z hz => ?_⟩, ?_⟩
  · rw [Set.ncard_union_eq, Finset.card_image_of_injective _ einj, Finset.card_univ, two_mul]
    · congr 1
      · rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq A).symm
      · rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
        exact (Nat.card_congr (Equiv.ofInjective _ fun z z' h => (cy' _ _ _ _ h).1)).symm
    · rw [Set.disjoint_left]
      rintro _ h ⟨z, rfl⟩
      exact not_spc H I xa xb xc E R (e3 z false) h
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx'
    exact e2 z
  · rcases hz with hz | ⟨z, rfl⟩
    · have h := (hQ (e ⟨z, hz⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))).2
      rw [e1] at h
      exact ⟨_, hT' ⟨z, hz⟩, h⟩
    · have h := hQ (e z) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact ⟨_, hT' z, Q.trans (Q.symm h.1) h.2⟩
  · have h : {p | Av a b c D g i neg (A ∪ B) p} ⊆ {p | Dirty a b c D g i neg p} ∪
        ⋃ z, {p | Sm a b c D g i (nb a b (e z) false : G) p} := by
      rintro p hp
      by_cases hd : Dirty a b c D g i neg p
      · exact Or.inl hd
      have hp := hp.resolve_left hd
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      rw [cy_eq H I xa xb xc E R hd] at hp
      rcases hp with h | ⟨z, h⟩
      · exact absurd h (not_spc H I xa xb xc E R hd)
      · exact Or.inr (Set.mem_iUnion.2 ⟨z,
          (reach_iff H I xa xb xc E R (e3 z false) hd).1 (cyl_eq.1 h)⟩)
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := ncard_iUnion_le' (n := 2)
      (s := fun z => {p | Sm a b c D g i (nb a b (e z) false : G) p}) fun z => by
      have hs : ∃ q₀, {q | Sm a b c D g i (nb a b (e z) false : G) q} ⊆
          {((nb a b (e z) false : G) : G ⧸ D), q₀} := by
        by_cases h1 : ∃ q₀, Bd a b c D g i (nb a b (e z) false : G) q₀
        · obtain ⟨q₀, h1⟩ := h1
          exact ⟨q₀, fun q hq => hq.imp id fun h => clean_uniq H xb xc E R (e3 z false) h1 h⟩
        · push Not at h1
          exact ⟨((nb a b (e z) false : G) : G ⧸ D), fun q hq => Or.inl (hq.resolve_right (h1 q))⟩
      obtain ⟨q₀, hs⟩ := hs
      have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
      have h2 := Set.ncard_insert_le ((nb a b (e z) false : G) : G ⧸ D) {q₀}
      rw [Set.ncard_singleton] at h2
      omega
    have h3 := card_dirty2 H xb xc E R hJ
    omega

end

end Reflection
