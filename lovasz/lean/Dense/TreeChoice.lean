import SmallTurns.Main
import Dense.Defs

/-! Each special vertex of a 3-chain gets a hexagon, if there are few dirty points.
There is no condition on common neighbours. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}
  {e : ZMod 3 → Bool}

/-- the number of dirty points -/
noncomputable def dn (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) : ℕ := {p | Dirty a b c D g i neg p}.ncard

section
variable (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) [Finite G]
include H xb xc T B

/-- Few points in two bands, few dirty points. -/
theorem card_dirty_le {M : ℕ}
    (hM : {p | ∃ q r, Bd a b c D g i p q ∧ Bd a b c D g i p r ∧ r ≠ q}.ncard ≤ M) :
    dn a b c D g i neg ≤ 4 * (6 + M) := by
  let X : Set (G ⧸ D) := {p | OnC a b c D g i neg p} ∪
    {p | ∃ q r, Bd a b c D g i p q ∧ Bd a b c D g i p r ∧ r ≠ q}
  have hX : X.ncard ≤ 6 + M := (Set.ncard_union_le _ _).trans (Nat.add_le_add
    (card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)) hM)
  have h : {p | Dirty a b c D g i neg p} ⊆ X ∪ ⋃ k, oth a b c D g i k '' X := by
    have other : ∀ {p q}, Bd a b c D g i p q → q ∈ X → p ∈ ⋃ k, oth a b c D g i k '' X := by
      rintro p q ⟨k, h1⟩ h2
      exact Set.mem_iUnion.2 ⟨k, q, h2, oth_eq H xb xc T B h1.symm⟩
    rintro p (h | ⟨q, hq, h | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (other hq (Or.inl h))
    · exact Or.inl (Or.inr ⟨q, r, hq, h1, h2⟩)
    · exact Or.inr (other hq (Or.inr ⟨p, r, hq.symm, h1, h2⟩))
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le X (⋃ k, oth a b c D g i k '' X)
  have h3 := ncard_iUnion_le' (s := fun k => oth a b c D g i k '' X)
    fun k => (Set.ncard_image_le (Set.toFinite _) : (oth a b c D g i k '' X).ncard ≤ X.ncard)
  rw [ZMod.card] at h3
  unfold dn
  omega

lemma dn_pos : 1 ≤ dn a b c D g i neg :=
  (Set.ncard_pos (Set.toFinite _)).2 ⟨_, dirtyP H xb xc T B 0⟩

/-- A hexagon that is not exploded has its other points in different classes. -/
lemma cl_ne_of {x : G} (hx : ∀ k j, 0 < j → j ≤ i k → hx a b x ≠ hx a b (g k * (c * b) ^ j)) :
    cl a b c D g i (nb a b x false : G) ≠ cl a b c D g i (nb a b x true : G) := by
  intro h
  rcases cl_eq h with h | ⟨k, j', s, h0', hj', h2, h3⟩
  · exact nb_ne' H x false h.symm
  · refine hx k j' h0' hj' (T (nb_ne' H x false) (On.nb H _ _) (On.nb H _ _) ?_ ?_)
    · rw [h2]; exact On.nb H _ _
    · rw [Bool.not_false, h3]; exact On.nb H _ _

/-- the clean points of some classes -/
lemma card_class (𝒴 : Set (Set (G ⧸ D))) : {p | cl a b c D g i p ∈ 𝒴}.ncard ≤ 𝒴.ncard * 4 := by
  have := Fintype.ofFinite 𝒴
  let q : 𝒴 → Set (G ⧸ D) := fun A => if h : ∃ p, cl a b c D g i p = A.1 then
    cl a b c D g i h.choose else ∅
  have h1 : {p | cl a b c D g i p ∈ 𝒴} ⊆ ⋃ A, q A := by
    intro p hp
    refine Set.mem_iUnion.2 ⟨⟨_, hp⟩, ?_⟩
    have h : ∃ p', cl a b c D g i p' = cl a b c D g i p := ⟨p, rfl⟩
    simp only [q]
    rw [dite_eq_left h, h.choose_spec]
    exact Or.inl rfl
  have h2 := ncard_iUnion_le' (s := q) (n := 4) fun A => by
    simp only [q]
    split_ifs with h
    · exact card_cl H xb xc T B _
    · rw [Set.ncard_empty]; exact Nat.zero_le _
  have h3 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans h2
  rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h3

/-- One of the hexagons with numbers in `N` at the point of `u` has two clean points in different
classes that are not in `𝒴`. -/
lemma pick_clean {u : G} {N : Finset ℕ} (hlt : ∀ j ∈ N, j < orderOf (c * b))
    (hex : ∀ j ∈ N, ∀ k j', 0 < j' → j' ≤ i k →
      hx a b (u * (c * b) ^ j) ≠ hx a b (g k * (c * b) ^ j'))
    (𝒴 : Set (Set (G ⧸ D))) (hN : dn a b c D g i neg + 𝒴.ncard * 4 < N.card) :
    ∃ j ∈ N, (∀ x ∈ hexagon a b (u * (c * b) ^ j), col0 a b c g i neg x = a) ∧
      (∀ s, ¬ Dirty a b c D g i neg (nb a b (u * (c * b) ^ j) s : G) ∧
        cl a b c D g i (nb a b (u * (c * b) ^ j) s : G) ∉ 𝒴) ∧
      cl a b c D g i (nb a b (u * (c * b) ^ j) false : G) ≠
        cl a b c D g i (nb a b (u * (c * b) ^ j) true : G) := by
  let X : Set (G ⧸ D) := {p | Dirty a b c D g i neg p} ∪ {p | cl a b c D g i p ∈ 𝒴}
  have hX : X.ncard ≤ dn a b c D g i neg + 𝒴.ncard * 4 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (card_class H xb xc T B 𝒴) _)
  have hon : ∀ j s, On a b D (nb a b (u * (c * b) ^ j) s : G) (hx a b (u * (c * b) ^ j)) :=
    fun j s => On.nb H _ _
  have hne : ∀ j s, (u : G ⧸ D) ≠ (nb a b (u * (c * b) ^ j) s : G) := fun j s h => by
    refine nb_ne H (u * (c * b) ^ j) s ?_
    rw [← h, p_pow H]
  have hou : ∀ j, On a b D (u : G ⧸ D) (hx a b (u * (c * b) ^ j)) := fun j => ⟨_, rfl, p_pow H _ _⟩
  by_contra hcon
  have hbad : ∀ t : N, ∃ s, ((nb a b (u * (c * b) ^ t.1) s : G) : G ⧸ D) ∈ X := by
    rintro ⟨j, hj⟩
    by_contra ht
    push Not at ht
    refine hcon ⟨j, hj, untouched3 H B (fun k h => ?_) (hex j hj), fun s =>
      ⟨fun h => ht s (Or.inl h), fun h => ht s (Or.inr h)⟩, cl_ne_of H xb xc T B (hex j hj)⟩
    have key : ∀ k', On a b D (g k' : G ⧸ D) (hx a b (u * (c * b) ^ j)) →
        (g k' : G ⧸ D) = u := by
      intro k' h1
      by_contra h2
      obtain ⟨s, hs⟩ := on_nb H h1 (by rw [p_pow H]; exact h2)
      exact ht s (Or.inl (by rw [← hs]; exact dirtyP H xb xc T B k'))
    have h1 := key k (by rw [h]; exact on3 H xb xc B k)
    have h2 := key (k + 1) (by rw [h]; exact on3' H xb xc B k)
    exact pne3 H xb xc B (t1 k).1 (h2.trans h1.symm)
  choose s hs using hbad
  have hinj : Function.Injective fun t : N => (⟨_, hs t⟩ : X) := by
    intro t t' h
    have h1 : ((nb a b (u * (c * b) ^ t.1) (s t) : G) : G ⧸ D) =
      (nb a b (u * (c * b) ^ t'.1) (s t') : G) := Subtype.ext_iff.1 h
    have h2 := T (hne t.1 (s t)) (hou _) (hon _ _) (hou t'.1) (by rw [h1]; exact hon _ _)
    exact Subtype.ext (hx_num H xb xc (hlt _ t.2) (hlt _ t'.2) h2)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at h1
  omega

end

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : Best a b c (fun k => i k + 1) e) (I : Invs a b c) [Finite G]

include H xb xc T B hF xa hE hB I

/-- **The hexagon of the split vertex.** -/
lemma split_clean (hm : 4 * dn a b c D g i neg + 20 ≤ orderOf (c * b))
    (hx : (∀ k, e k = false) → ∀ k, i k + 3 ≤ orderOf (c * b))
    (z : Sp a b c D g i neg l₀ σ) (hz : z.1.2 = true) :
    ∃ x, Hx a b c D g i neg l₀ σ z x ∧
      cl a b c D g i (nb a b x false : G) ≠ cl a b c D g i (nb a b x true : G) := by
  obtain ⟨⟨C₀, β⟩, y, hx1, hx2⟩ := z
  have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst hx2
  have hβ : β = spl a b c D g i neg l₀ σ y := congrArg Prod.snd hx2
  simp only at hz
  subst hz
  subst hC₀
  have h1 : σ ∧ Re a b c g i neg y (nxt a b c g i l₀) := ⟨(spl_true.1 hβ.symm).1,
    (spl_true.1 hβ.symm).2.1⟩
  -- every hexagon behind the exit of `P_0` belongs to this vertex
  have val : ∀ j, i 0 + 1 < j → j < orderOf (c * b) → vt a b c D g i neg l₀ σ (g 0 * (c * b) ^ j) =
      Sum.inr ⟨(cyl a b c g i neg y, true), y, hx1, hx2⟩ := by
    intro j hj hjm
    have hI := behind_inner H xb xc T B hj hjm
    have hr : Re a b c g i neg (g 0 * (c * b) ^ j) (nxt a b c g i l₀) :=
      (full_P H I xa xb xc (B.cv3 H xb xc T) (p_pow H _ _) hI).symm.trans
        (curve3 H hF xa xb xc T B hE I hB 0 l₀)
    refine inr_vt ?_ ?_
    · rw [rep_not hI, p_pow H]; exact dirtyP H xb xc T B 0
    · refine Prod.ext (SimpleGraph.ConnectedComponent.sound (h1.2.trans hr.symm)) ?_
      exact (spl_true.2 ⟨h1.1, hr, 0, p_pow H _ _⟩).symm
  by_cases hM : ∃ x, 2 * x ≤ orderOf (c * b) ∧ i 0 + 1 = x
  · -- at least `m/2 - 1` hexagons
    obtain ⟨x, hx2', hx0⟩ := hM
    obtain ⟨j, hj, f1, f2, f3⟩ := pick_clean H xb xc T B (neg := neg) (u := g 0)
      (N := Finset.Ico (i 0 + 2) (orderOf (c * b)))
      (fun j hj => (Finset.mem_Ico.1 hj).2) (fun j hj k j' h0' hj' => by
        have h3 := Finset.mem_Ico.1 hj
        exact behind H xb xc T B (by omega) h3.2 h0' hj') ∅ (by
        rw [Set.ncard_empty, Nat.card_Ico]; omega)
    have h3 := Finset.mem_Ico.1 hj
    refine ⟨_, ⟨val j (by omega) h3.2, f1, fun _ _ => rfl, fun s => (f2 s).1⟩, f3⟩
  · -- all chains are pure: the last hexagon
    have he : ∀ k, e k = false := by
      rcases hB with ⟨δ, x, hx2', a0, -⟩ | ⟨x, -, he, -⟩
      · exact absurd ⟨x, hx2', a0⟩ hM
      · exact he
    have t := hx he 0
    set j := orderOf (c * b) - 1 with hj
    have hj1 : i 0 + 1 < j := by omega
    have hj2 : j < orderOf (c * b) := by omega
    have hoff : ∀ s, ¬ OnC a b c D g i neg (nb a b (g 0 * (c * b) ^ j) s : G) := by
      rintro s (⟨l, hl⟩ | ⟨l, hl, h2⟩)
      · have h3 := On.nb H (g 0 * (c * b) ^ j) s
        rw [hl] at h3
        obtain rfl := exP H xb xc T B (by omega) hj2 (by omega) h3
        exact nb_ne H (g 0 * (c * b) ^ j) s (by rw [hl, p_pow H])
      · refine no_U H hF xa xb xc T B hE hB (k := 0) (j := j) (s := s) (by omega) hj2 (by omega)
          (Or.inr he) hl ?_
        rw [pt_W H, h2]
    refine ⟨g 0 * (c * b) ^ j, ⟨val j hj1 hj2, untouched3 H B
      (fun k => num3 H xb xc T B (by omega) hj2 (by omega) k)
      (fun k j' h0' hj' => behind H xb xc T B hj1 hj2 h0' hj'), fun _ _ => rfl,
      fun s => clean_pure H hF xa xb xc T B hE hB he (hoff s)⟩, fun h => ?_⟩
    rcases cl_eq h with h | ⟨k, j', s, h0', hj', h2, h3⟩
    · exact nb_ne' H _ false h.symm
    · refine behind H xb xc T B hj1 hj2 h0' hj' (T (nb_ne' H (g 0 * (c * b) ^ j) false)
        (On.nb H _ _) (On.nb H _ _) ?_ ?_)
      · rw [h2]; exact On.nb H _ _
      · rw [Bool.not_false, h3]; exact On.nb H _ _

/-- **The hexagons of the other special vertices.** -/
lemma far_clean (hn : neg l₀)
    (z : Sp a b c D g i neg l₀ σ) (hz : z.1.2 = false) (𝒴 : Set (Set (G ⧸ D)))
    (hm : dn a b c D g i neg + 𝒴.ncard * 4 + 3 < orderOf (c * b)) :
    ∃ x, (Hx a b c D g i neg l₀ σ z x ∧ cl a b c D g i (nb a b x false : G) ≠
      cl a b c D g i (nb a b x true : G)) ∧ ∀ s, cl a b c D g i (nb a b x s : G) ∉ 𝒴 := by
  have C := B.cv3 H xb xc T
  obtain ⟨⟨C₀, β⟩, y, hx1, hx2⟩ := z
  have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst hx2
  simp only at hz
  subst hz
  subst hC₀
  obtain ⟨v, hv, hvd, hvx⟩ := dirty_cut H I xa xb xc T B ⟨l₀, hn⟩ hx1
  have hyv : Re a b c g i neg y v :=
    hvx.elim id fun h => h.trans (heal3 H hF xa xb xc T B hE I hB hv).symm
  have nP := fun k => Cut.not_P H C hv k
  -- the numbers of the exploded hexagons at the point of `v`
  let E : Finset ℕ := (Finset.range (orderOf (c * b))).filter fun j =>
    ∃ k j', 0 < j' ∧ j' ≤ i k ∧ hx a b (v * (c * b) ^ j) = hx a b (g k * (c * b) ^ j')
  have hEc : E.card ≤ 3 := by
    have h1 : ∀ j : E, ∃ k j', 0 < j' ∧ j' ≤ i k ∧
        hx a b (v * (c * b) ^ j.1) = hx a b (g k * (c * b) ^ j') :=
      fun j => (Finset.mem_filter.1 j.2).2
    choose k hk using h1
    have hinj : Function.Injective k := by
      intro j j₂ h
      obtain ⟨j', -, -, h2⟩ := hk j
      obtain ⟨j₂', -, -, h3⟩ := hk j₂
      rw [← h] at h3
      have o1 : On a b D (v : G ⧸ D) (hx a b (v * (c * b) ^ j.1)) := ⟨_, rfl, p_pow H _ _⟩
      have o2 : On a b D (v : G ⧸ D) (hx a b (v * (c * b) ^ j₂.1)) := ⟨_, rfl, p_pow H _ _⟩
      have h4 := T (nP (k j)) o1 (by rw [h2]; exact onP3 H xb xc B _ _) o2
        (by rw [h3]; exact onP3 H xb xc B _ _)
      exact Subtype.ext (hx_num H xb xc (Finset.mem_range.1 (Finset.mem_filter.1 j.2).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 j₂.2).1) h4)
    have := Fintype.card_le_of_injective k hinj
    rwa [Fintype.card_coe, ZMod.card] at this
  have hNc : orderOf (c * b) ≤ (Finset.range (orderOf (c * b)) \ E).card + 3 := by
    have := Finset.le_card_sdiff E (Finset.range (orderOf (c * b)))
    rw [Finset.card_range] at this
    omega
  obtain ⟨j, hj, f1, f2, f3⟩ := pick_clean H xb xc T B (neg := neg) (u := v)
    (N := Finset.range (orderOf (c * b)) \ E)
    (fun j hj => Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1) (fun j hj k j' h0' hj' h =>
      (Finset.mem_sdiff.1 hj).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hj).1, k, j', h0', hj', h⟩))
    𝒴 (by omega)
  have hI : ¬ Inner b c g i (v * (c * b) ^ j) :=
    not_inner H xb xc T B fun k => by rw [p_pow H]; exact nP k
  refine ⟨_, ⟨⟨inr_vt ?_ ?_, f1, fun k hk => absurd (by rw [← hk, p_pow H]) (nP k),
    fun s => (f2 s).1⟩, f3⟩, fun s => (f2 s).2⟩
  · rw [rep_not hI, p_pow H]; exact hvd
  · refine Prod.ext (SimpleGraph.ConnectedComponent.sound
      (hyv.trans (full3 H hF xa xb xc T B hE I hB nP (p_pow H _ _)))) ?_
    refine (spl_false.2 ?_).symm
    rintro ⟨-, -, k, hk⟩
    exact nP k (by rw [← hk, p_pow H])

/-- **All special vertices get disjoint hexagons.** -/
theorem exists_chx_clean (hn : neg l₀)
    (hx : (∀ k, e k = false) → ∀ k, i k + 3 ≤ orderOf (c * b))
    (hm : 20 * dn a b c D g i neg + 30 ≤ orderOf (c * b)) :
    ∃ f, Chx a b c D g i neg l₀ σ f := by
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
  have cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ dn a b c D g i neg + 1 :=
    card_sp' H hF xa xb xc T B hE hB I ⟨l₀, hn⟩
  -- the split vertex first
  have uniq : ∀ z z' : Sp a b c D g i neg l₀ σ, z.1.2 = true → z'.1.2 = true → z = z' := by
    have key : ∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = true →
        z.1 = (cyl a b c g i neg (nxt a b c g i l₀), true) := by
      rintro ⟨z, y, h1, h2⟩ h3
      simp only at h3 ⊢
      rw [h2] at h3 ⊢
      exact Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 h3).2.1) h3
    exact fun z z' h h' => Subtype.ext ((key z h).trans (key z' h').symm)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = true →
      Hx a b c D g i neg l₀ σ z x₀ ∧
      cl a b c D g i (nb a b x₀ false : G) ≠ cl a b c D g i (nb a b x₀ true : G) := by
    by_cases h : ∃ z : Sp a b c D g i neg l₀ σ, z.1.2 = true
    · obtain ⟨z, hz⟩ := h
      obtain ⟨x, h1⟩ := split_clean H hF xa xb xc T B hE hB I (by omega) hx z hz
      exact ⟨x, fun z' hz' => uniq z z' hz hz' ▸ h1⟩
    · push Not at h
      exact ⟨1, fun z hz => absurd hz (h z)⟩
  let Y₀ : Set (Set (G ⧸ D)) := {cl a b c D g i (nb a b x₀ false : G),
    cl a b c D g i (nb a b x₀ true : G)}
  have hY₀ : Y₀.ncard ≤ 2 := by
    have h2 := Set.ncard_insert_le (cl a b c D g i (nb a b x₀ false : G))
      {cl a b c D g i (nb a b x₀ true : G)}
    rwa [Set.ncard_singleton] at h2
  have inY : ∀ s, cl a b c D g i (nb a b x₀ s : G) ∈ Y₀ := fun s => by
    cases s
    exacts [Or.inl rfl, Or.inr rfl]
  have hZ : Fintype.card {z : Sp a b c D g i neg l₀ σ // z.1.2 = false} ≤
      Nat.card (Sp a b c D g i neg l₀ σ) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
  obtain ⟨f, h1, h2⟩ := greedy (fun x s => cl a b c D g i (nb a b x s : G))
    (fun (z : {z : Sp a b c D g i neg l₀ σ // z.1.2 = false}) x =>
      (Hx a b c D g i neg l₀ σ z.1 x ∧ cl a b c D g i (nb a b x false : G) ≠
        cl a b c D g i (nb a b x true : G)) ∧ ∀ s, cl a b c D g i (nb a b x s : G) ∉ Y₀)
    fun z Y hY => by
      have h3 := Set.ncard_union_le Y Y₀
      obtain ⟨x, h4, h5⟩ := far_clean H hF xa xb xc T B hE hB I hn z.1 z.2 (Y ∪ Y₀) (by omega)
      exact ⟨x, ⟨h4, fun s h => h5 s (Or.inr h)⟩, fun s h => h5 s (Or.inl h)⟩
  have nf : ∀ z : Sp a b c D g i neg l₀ σ, ¬ z.1.2 = false → z.1.2 = true := fun z =>
    Bool.eq_true_of_not_eq_false
  let F : Sp a b c D g i neg l₀ σ → G := fun z => if h : z.1.2 = false then f ⟨z, h⟩ else x₀
  have F1 : ∀ z (h : z.1.2 = false), F z = f ⟨z, h⟩ := fun z h => dite_eq_left h
  have F2 : ∀ z, ¬ z.1.2 = false → F z = x₀ := fun z h => dite_eq_right h
  have mix : ∀ z s s', cl a b c D g i (nb a b x₀ s : G) ≠ cl a b c D g i (nb a b (f z) s' : G) :=
    fun z s s' h => (h1 z).2 s' (h ▸ inY s)
  have two : ∀ {x : G} {s s' : Bool}, cl a b c D g i (nb a b x false : G) ≠
      cl a b c D g i (nb a b x true : G) →
      cl a b c D g i (nb a b x s : G) = cl a b c D g i (nb a b x s' : G) → s = s' := by
    intro x s s' h3 h
    cases s <;> cases s'
    exacts [rfl, absurd h h3, absurd h.symm h3, rfl]
  refine ⟨F, fun z => ?_, fun {z z' s s'} h => ?_⟩
  · by_cases h : z.1.2 = false
    · rw [F1 z h]; exact (h1 ⟨z, h⟩).1.1
    · rw [F2 z h]; exact (hx₀ z (nf z h)).1
  · by_cases hz : z.1.2 = false <;> by_cases hz' : z'.1.2 = false
    · rw [F1 z hz, F1 z' hz'] at h
      by_cases hzz : z = z'
      · subst hzz
        exact ⟨rfl, two (h1 _).1.2 h⟩
      · exact absurd h (h2 _ _ s s' fun h => hzz (Subtype.ext_iff.1 h))
    · rw [F1 z hz, F2 z' hz'] at h
      exact absurd h.symm (mix _ _ _)
    · rw [F2 z hz, F1 z' hz'] at h
      exact absurd h (mix _ _ _)
    · refine ⟨uniq z z' (nf z hz) (nf z' hz'), ?_⟩
      rw [F2 z hz, F2 z' hz'] at h
      exact two (hx₀ z (nf z hz)).2 h

end

end Dense
