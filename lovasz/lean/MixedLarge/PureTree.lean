import MixedLarge.PureCurve

/-! The hexagons of the special vertices, and a Hamilton cycle or a normal partition, for the pure chain of
`BestP`. -/

namespace MixedLarge

set_option linter.unusedSectionVars false

open Dense
open DenseSharp
open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}
  {e : ZMod 3 → Bool}

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : BestP a b c (fun k => i k + 1) e) (I : Invs a b c) [Finite G]

include H xb xc T B hF xa hE hB I

/-- **The hexagon of the split vertex.** -/
lemma split_clean (hm : 4 * dn a b c D g i neg + 20 ≤ orderOf (c * b))
    (z : Sp a b c D g i neg l₀ σ) (hz : z.1.2 = true) :
    ∃ x, SmallTurns.Hx a b c D g i neg l₀ σ z x ∧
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
        (curve3 H hF xa xb xc T B hE hB I 0 l₀)
    refine inr_vt ?_ ?_
    · rw [rep_not hI, p_pow H]; exact dirtyP H xb xc T B 0
    · refine Prod.ext (SimpleGraph.ConnectedComponent.sound (h1.2.trans hr.symm)) ?_
      exact (spl_true.2 ⟨h1.1, hr, 0, p_pow H _ _⟩).symm
  obtain ⟨x, hx2', ha, -⟩ := hB
  have hx0 := ha 0
  simp only at hx0
  obtain ⟨j, hj, f1, f2, f3⟩ := pick_clean H xb xc T B (neg := neg) (u := g 0)
    (N := Finset.Ico (i 0 + 2) (orderOf (c * b)))
    (fun j hj => (Finset.mem_Ico.1 hj).2) (fun j hj k j' h0' hj' => by
      have h3 := Finset.mem_Ico.1 hj
      exact behind H xb xc T B (by omega) h3.2 h0' hj') ∅ (by
      rw [Set.ncard_empty, Nat.card_Ico]; omega)
  have h3 := Finset.mem_Ico.1 hj
  refine ⟨_, ⟨val j (by omega) h3.2, f1, fun _ _ => rfl, fun s => (f2 s).1⟩, f3⟩

/-- **The hexagons of the other special vertices.** -/
lemma far_clean (hn : neg l₀)
    (z : Sp a b c D g i neg l₀ σ) (hz : z.1.2 = false) (𝒴 : Set (Set (G ⧸ D)))
    (hm : dn a b c D g i neg + 𝒴.ncard * 4 + 3 < orderOf (c * b)) :
    ∃ x, (SmallTurns.Hx a b c D g i neg l₀ σ z x ∧ cl a b c D g i (nb a b x false : G) ≠
      cl a b c D g i (nb a b x true : G)) ∧ ∀ s, cl a b c D g i (nb a b x s : G) ∉ 𝒴 := by
  have C := B.cv3 H xb xc T
  obtain ⟨⟨C₀, β⟩, y, hx1, hx2⟩ := z
  have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst hx2
  simp only at hz
  subst hz
  subst hC₀
  obtain ⟨v, hv, hvd, hvx⟩ := dirty_cut H I xa xb xc T B ⟨l₀, hn⟩ hx1
  have hyv : Re a b c g i neg y v :=
    hvx.elim id fun h => h.trans (heal3 H hF xa xb xc T B hE hB I hv).symm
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
      (hyv.trans (full3 H hF xa xb xc T B hE hB I nP (p_pow H _ _)))) ?_
    refine (spl_false.2 ?_).symm
    rintro ⟨-, -, k, hk⟩
    exact nP k (by rw [← hk, p_pow H])

/-- **All special vertices get disjoint hexagons.** -/
theorem exists_chx_clean (hn : neg l₀)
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
      SmallTurns.Hx a b c D g i neg l₀ σ z x₀ ∧
      cl a b c D g i (nb a b x₀ false : G) ≠ cl a b c D g i (nb a b x₀ true : G) := by
    by_cases h : ∃ z : Sp a b c D g i neg l₀ σ, z.1.2 = true
    · obtain ⟨z, hz⟩ := h
      obtain ⟨x, h1⟩ := split_clean H hF xa xb xc T B hE hB I (by omega) z hz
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
      (SmallTurns.Hx a b c D g i neg l₀ σ z.1 x ∧ cl a b c D g i (nb a b x false : G) ≠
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

/-- The two ends of a band are on one cycle. -/
lemma reach_ends {x y : G} (h : Bd a b c D g i (x : G ⧸ D) (y : G ⧸ D)) :
    Re a b c g i neg x y := by
  have n1 : ∀ k, (x : G ⧸ D) ≠ g k := by obtain ⟨k, h⟩ := h; exact BK3.notP H xb xc T B h
  have n2 : ∀ k, (y : G ⧸ D) ≠ g k := by obtain ⟨k, h⟩ := h; exact BK3.notP H xb xc T B h.symm
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
  obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (B.cv3 H xb xc T) h0 hj
  have e1 := full3 H hF xa xb xc T B hE hB I n1 h1.symm
  have e2 := full3 H hF xa xb xc T B hE hB I n2 h2.symm
  cases s
  · exact (e1.trans b1).trans e2.symm
  · exact (e1.trans b1.symm).trans e2.symm

/-- **Few special vertices.** Each special vertex, except the split one, contains a point in two bands
or one of the three third points of the curve. -/
theorem card_sp_dbl (hn : ∃ l, neg l) :
    Nat.card (Sp a b c D g i neg l₀ σ) ≤ (Dbl a b c D g i).ncard + 4 := by
  have C := B.cv3 H xb xc T
  let W : Set (G ⧸ D) := Dbl a b c D g i ∪ Set.range fun k => ((nxt a b c g i k : G) : G ⧸ D)
  have hW : W.ncard ≤ (Dbl a b c D g i).ncard + 3 := by
    have h2 := ncard_range_le fun k => ((nxt a b c g i k : G) : G ⧸ D)
    rw [ZMod.card] at h2
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left h2 _)
  -- from a dirty point with a cut edge to a point of `W`
  have mv : ∀ v : G, (∀ k, (v : G ⧸ D) ≠ g k) → Dirty a b c D g i neg (v : G ⧸ D) →
      ∃ u : G, (u : G ⧸ D) ∈ W ∧ (∀ k, (u : G ⧸ D) ≠ g k) ∧ Re a b c g i neg v u := by
    intro v hv hd
    have onW : ∀ {q : G ⧸ D}, (∀ k, q ≠ g k) → OnC a b c D g i neg q → q ∈ W := by
      rintro q hq (⟨k, h⟩ | ⟨k, -, h⟩)
      · exact absurd h (hq k)
      · exact Or.inr ⟨k, h.symm⟩
    have other : ∀ {q : G ⧸ D}, Bd a b c D g i (v : G ⧸ D) q → ((∀ k, q ≠ g k) → q ∈ W) →
        ∃ u : G, (u : G ⧸ D) ∈ W ∧ (∀ k, (u : G ⧸ D) ≠ g k) ∧ Re a b c g i neg v u := by
      intro q hq h
      have n2 : ∀ k, q ≠ g k := by obtain ⟨k, h⟩ := hq; exact BK3.notP H xb xc T B h.symm
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨u, h n2, n2, reach_ends H hF xa xb xc T B hE hB I hq⟩
    rcases hd with h | ⟨q, hq, h | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · exact ⟨v, onW hv h, hv, .refl _⟩
    · exact other hq fun hq' => onW hq' h
    · exact ⟨v, Or.inl ⟨q, r, hq, h1, h2⟩, hv, .refl _⟩
    · exact other hq fun _ => Or.inl ⟨_, r, hq.symm, h1, h2⟩
  have h1 : ∀ z : Sp a b c D g i neg l₀ σ, ∃ t : Option W,
      match t with
      | none => z.1 = (cyl a b c g i neg (nxt a b c g i l₀), true)
      | some p => ∃ v : G, (v : G ⧸ D) = p.1 ∧ (∀ k, (v : G ⧸ D) ≠ g k) ∧
          z.1 = (cyl a b c g i neg v, false) := by
    rintro ⟨⟨C₀, β⟩, y, h1, h2⟩
    have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst h2
    have hβ : β = spl a b c D g i neg l₀ σ y := congrArg Prod.snd h2
    subst hC₀
    cases β with
    | true =>
      exact ⟨none, Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 hβ.symm).2.1) rfl⟩
    | false =>
      obtain ⟨v, hv, hvd, hvx⟩ := dirty_cut H I xa xb xc T B hn h1
      obtain ⟨u, hu, huP, hvu⟩ := mv v (Cut.not_P H C hv) hvd
      refine ⟨some ⟨_, hu⟩, u, rfl, huP, Prod.ext
        (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Reachable.trans ?_ hvu)) rfl⟩
      exact hvx.elim id fun h => h.trans (heal3 H hF xa xb xc T B hE hB I hv).symm
  choose t ht using h1
  have hinj : Function.Injective t := by
    intro z z' h
    have h2 := ht z
    have h3 := ht z'
    rw [← h] at h3
    refine Subtype.ext ?_
    rcases hp : t z with _ | p <;> rw [hp] at h2 h3
    · exact h2.trans h3.symm
    · obtain ⟨v, h4, h5, h6⟩ := h2
      obtain ⟨v', h4', -, h6'⟩ := h3
      rw [h6, h6']
      exact Prod.ext (SimpleGraph.ConnectedComponent.sound
        (full3 H hF xa xb xc T B hE hB I h5 (h4'.trans h4.symm))) rfl
  have h2 := Nat.card_le_card_of_injective t hinj
  rw [Finite.card_option, Nat.card_coe_set_eq] at h2
  omega

end

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) {sg : ZMod 3 → Bool}
  (hE : ∀ k, neg k ↔ sg k = false) (hB : BestP a b c (fun k => i k + 1) sg) (I : Invs a b c)
  [Fintype G]
include H hF xa xb xc T B hE hB I

/-- **A Hamilton cycle, or a normal partition of the bags.** -/
theorem ham_or_normal (hl : neg l₀)    (hD : Nat.card D = 2 * orderOf (c * b)) {d M : ℕ} (hd : dn a b c D g i neg ≤ d)
    (hM : (Dbl a b c D g i).ncard ≤ M) (h6 : 1000000 ≤ orderOf (c * b))
    (hm : 1000 * d + 800 * (M + 4) ≤ orderOf (c * b))
    (hrS : 300 * (4 * (d + 1) + 2 * (M + 4) + 2000) ≤ orderOf (c * b)) :
    (∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) ∨
    ∃ (σ : Prop) (e : Sp a b c D g i neg l₀ σ → G) (K : Chx a b c D g i neg l₀ σ e)
      (z₀ : Sp a b c D g i neg l₀ σ),
      BagS (fun t : UH H K z₀ => trh a b D t.1) (Xd a b c D g i neg) (bag3 K H z₀)
        (lo (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀))
        (orderOf (c * b)) (d + 8 * (M + 4)) (∑ k, i k) (d + 1) (M + 4) ∧
      (Finset.univ.filter fun t =>
        ¬ Usable (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀) t).card ≤
          (d + 1) * orderOf (c * b) ∧
      Nonempty (Normal (bagsOf (fun t : UH H K z₀ => trh a b D t.1) (bag3 K H z₀))) ∧
      Fintype.card (Sp a b c D g i neg l₀ σ) ≤ M + 4 := by
  have main : ∀ σ : Prop, Odd (Nat.card (Vt a b c D g i neg l₀ σ)) →
      (∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) ∨
      ∃ (e : Sp a b c D g i neg l₀ σ → G) (K : Chx a b c D g i neg l₀ σ e)
        (z₀ : Sp a b c D g i neg l₀ σ),
        BagS (fun t : UH H K z₀ => trh a b D t.1) (Xd a b c D g i neg) (bag3 K H z₀)
          (lo (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀))
          (orderOf (c * b)) (d + 8 * (M + 4)) (∑ k, i k) (d + 1) (M + 4) ∧
        (Finset.univ.filter fun t =>
          ¬ Usable (trh a b D) (Xd a b c D g i neg) (bag3 K H z₀) t).card ≤
            (d + 1) * orderOf (c * b) ∧
        Nonempty (Normal (bagsOf (fun t : UH H K z₀ => trh a b D t.1) (bag3 K H z₀))) ∧
        Fintype.card (Sp a b c D g i neg l₀ σ) ≤ M + 4 := by
    intro σ hodd
    have cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ M + 4 :=
      (card_sp_dbl H hF xa xb xc T B hE hB I ⟨l₀, hl⟩).trans (Nat.add_le_add_right hM _)
    rw [Nat.card_eq_fintype_card] at cS
    obtain ⟨e, K⟩ := exists_chx_clean (l₀ := l₀) (σ := σ) H hF xa xb xc T B hE hB I hl (by omega)
    have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
      rw [rep_not (not_inner H xb xc T B fun k => third3 H xb xc T B hl)]
      exact dirtyU H xb xc T B hl
    let z₀ : Sp a b c D g i neg l₀ σ := ⟨_, _, dU, rfl⟩
    obtain ⟨BB, bU⟩ := bagS_curve H xb xc T B K z₀ hF hD hd cS h6 hm hrS
    have hodd' : Odd (Fintype.card (Wt a b c D g i neg l₀ σ e)) := by
      rw [← Nat.card_eq_fintype_card]
      have h1 := card_bags3 K H
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - Nat.card (Sp a b c D g i neg l₀ σ), by omega⟩
    rcases forest_or_normal Graphic.graphicParity
      (bagsOf (fun t : UH H K z₀ => trh a b D t.1) (bag3 K H z₀)) BB.H.card3 hodd' with
      ⟨S, s1, s2⟩ | h
    · left
      obtain ⟨S', t1, t2, t3⟩ := ManyNeighbours.joins_of_forest H s1 s2
      exact hamilton3 H I xa xb xc T B K hl z₀ (fun s hs p hp h => t1 s hs p hp (mem_Xd.2 h)) t2 t3
    · exact Or.inr ⟨e, K, z₀, BB, bU, h, cS⟩
  have h1 := SmallTurns.card_split H I xa xb xc T B hl
  rcases Nat.even_or_odd (Nat.card (Vt a b c D g i neg l₀ False)) with h | h
  · exact (main True (by rw [h1]; exact h.add_one)).imp id fun h => ⟨True, h⟩
  · exact (main False h).imp id fun h => ⟨False, h⟩

end

end MixedLarge
