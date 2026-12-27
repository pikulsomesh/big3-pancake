import SmallTurns.Heal

/-! Each special vertex gets a hexagon (`SMALL_TURNS.md`, section 4), without a condition on the
turns. -/

namespace SmallTurns

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}
  {e : ZMod 3 → Bool}

lemma bool_not {s s' : Bool} (h : ¬ s = s') : s' = !s := by revert s s'; decide

/-- What the hexagon `x` has to satisfy for the special vertex `z`: the two other points are
clean. -/
structure Hx (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (l₀ : ZMod 3) (σ : Prop) (z : Sp a b c D g i neg l₀ σ) (x : G) : Prop where
  val : vt a b c D g i neg l₀ σ x = Sum.inr z
  free : ∀ y ∈ hexagon a b x, col0 a b c g i neg y = a
  atP : ∀ k, (x : G ⧸ D) = g k → z.1.2 = true
  cln : ∀ s, ¬ Dirty a b c D g i neg (nb a b x s : G)

/-- The hexagons of the special vertices: their other points belong to different vertices. -/
structure Chx (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (l₀ : ZMod 3) (σ : Prop) (f : Sp a b c D g i neg l₀ σ → G) : Prop where
  ho : ∀ z, Hx a b c D g i neg l₀ σ z (f z)
  inj : ∀ {z z' s s'}, cl a b c D g i (nb a b (f z) s : G) = cl a b c D g i (nb a b (f z') s' : G) →
    z = z' ∧ s = s'

lemma hx_of_ho {z : Sp a b c D g i neg l₀ σ} {x : G} (h : Ho a b c D g i neg l₀ σ z x) :
    Hx a b c D g i neg l₀ σ z x := ⟨h.val, h.free, h.atP, fun s => (h.fr s).clean⟩

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : Best a b c (fun k => i k + 1) e) (I : Invs a b c)

include H xb xc T B

lemma card_cl [Finite G] (p : G ⧸ D) : (cl a b c D g i p).ncard ≤ 4 := by
  have h : cl a b c D g i p ⊆ insert p (Set.range fun k => oth a b c D g i k p) := by
    rintro q (rfl | ⟨k, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, oth_eq H xb xc T B h⟩
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_insert_le p (Set.range fun k => oth a b c D g i k p)
  have h3 := ncard_range_le fun k => oth a b c D g i k p
  rw [ZMod.card] at h3
  omega

/-- A hexagon at `P_l` behind the exit is not exploded. -/
lemma behind {l k : ZMod 3} {j j' : ℕ} (hj : i l + 1 < j) (hjm : j < orderOf (c * b)) (h0 : 0 < j')
    (hj' : j' ≤ i k) : hx a b (g l * (c * b) ^ j) ≠ hx a b (g k * (c * b) ^ j') := by
  intro h
  have t := B.turn k
  have h4 := onP3 H xb xc B l j
  rw [h] at h4
  obtain rfl := exP H xb xc T B h0 (by omega) (by omega) h4
  have := hx_num H xb xc hjm (by omega) h
  omega

lemma behind_inner {l : ZMod 3} {j : ℕ} (hj : i l + 1 < j) (hjm : j < orderOf (c * b)) :
    ¬ Inner b c g i (g l * (c * b) ^ j) := by
  rintro ⟨k', j', h0', hj', h⟩
  refine behind H xb xc T B hj hjm h0' hj' ?_
  rcases h with h | h <;> rw [h]
  rw [hx_b H]

variable [Finite G]
include hF xa hE hB

/-- If all signs are `-`, only the points of the curve are dirty. -/
lemma clean_pure (he : ∀ k, e k = false) {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) :
    ¬ Dirty a b c D g i neg p := by
  have off : ∀ {q r}, Bd a b c D g i q r → ¬ OnC a b c D g i neg q := by
    rintro q r ⟨k, h⟩ (⟨l, hl⟩ | ⟨l, hl, h2⟩)
    · exact BK3.notP H xb xc T B h l hl
    · obtain ⟨j, s, h0, hj, h1, -⟩ := h
      have t := B.turn k
      refine no_U H hF xa xb xc T B hE hB h0 (by omega) (by omega) (Or.inl hj) hl (s := s) ?_
      rw [pt_W H, ← h1, h2]
  have uni : ∀ {q r r'}, Bd a b c D g i q r → Bd a b c D g i q r' → r' = r := by
    rintro q r r' ⟨k, h⟩ ⟨k', h'⟩
    have h1 := h
    have h1' := h'
    obtain ⟨j, s, h0, hj, e1, -⟩ := h
    obtain ⟨j', s', h0', hj', e1', -⟩ := h'
    have h2 := solo_pure H hF xa xb xc T B hE hB he s h0 hj _
      (cut_W.2 (Or.inl ⟨k', j', s', h0', hj', rfl⟩)) (by rw [pt_W H, pt_W H, ← e1, ← e1'])
    have h3 := congrArg (hx a b) h2
    rw [hx_W H, hx_W H] at h3
    obtain ⟨rfl, -⟩ := ex_inj H xb xc T B h0' hj' hj h3
    exact BK3.uniq H xb xc T B h1' h1
  exact clean_iff.2 ⟨hp, fun q hq => ⟨off hq.symm, fun r hr => uni hq hr, fun r hr => uni hq.symm hr⟩⟩

include I

/-- **The hexagon of the split vertex.** -/
lemma exists_split {J : ℕ} (hJ : Common a D J) (hm : 6 * J + 20 ≤ orderOf (c * b))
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
    obtain ⟨j, hj, f1, f2⟩ := pick H xb xc T B (neg := neg) hJ (u := g 0)
      (N := Finset.Ico (i 0 + 2) (orderOf (c * b)))
      (fun j hj => (Finset.mem_Ico.1 hj).2) (fun j hj k j' h0' hj' => by
        have h3 := Finset.mem_Ico.1 hj
        exact behind H xb xc T B (by omega) h3.2 h0' hj') ∅ (by
        rw [Set.ncard_empty, Nat.card_Ico]; omega)
    have h3 := Finset.mem_Ico.1 hj
    refine ⟨_, ⟨val j (by omega) h3.2, f1, fun _ _ => rfl, fun s => (f2 s).1.clean⟩, fun h => ?_⟩
    exact nb_ne' H _ false (cl_fr (f2 true).1 h)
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
lemma exists_far {J : ℕ} (hJ : Common a D J) (hn : neg l₀)
    (z : Sp a b c D g i neg l₀ σ) (hz : z.1.2 = false) (Y : Set (G ⧸ D))
    (hm : 6 + Y.ncard + 3 * J + 3 < orderOf (c * b)) :
    ∃ x, Ho a b c D g i neg l₀ σ z x ∧ ∀ s, ((nb a b x s : G) : G ⧸ D) ∉ Y := by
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
  obtain ⟨j, hj, f1, f2⟩ := pick H xb xc T B (neg := neg) hJ (u := v)
    (N := Finset.range (orderOf (c * b)) \ E)
    (fun j hj => Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1) (fun j hj k j' h0' hj' h =>
      (Finset.mem_sdiff.1 hj).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hj).1, k, j', h0', hj', h⟩))
    Y (by omega)
  have hI : ¬ Inner b c g i (v * (c * b) ^ j) :=
    not_inner H xb xc T B fun k => by rw [p_pow H]; exact nP k
  refine ⟨_, ⟨inr_vt ?_ ?_, f1, fun k hk => absurd (by rw [← hk, p_pow H]) (nP k),
    fun s => (f2 s).1⟩, fun s => (f2 s).2⟩
  · rw [rep_not hI, p_pow H]; exact hvd
  · refine Prod.ext (SimpleGraph.ConnectedComponent.sound
      (hyv.trans (full3 H hF xa xb xc T B hE I hB nP (p_pow H _ _)))) ?_
    refine (spl_false.2 ?_).symm
    rintro ⟨-, -, k, hk⟩
    exact nP k (by rw [← hk, p_pow H])

/-- Each special vertex, except the split one, contains a dirty point, and the elements of a point
off the `P_k` are on one cycle. So there are few of them. -/
theorem card_sp' (hn : ∃ l, neg l) :
    Nat.card (Sp a b c D g i neg l₀ σ) ≤ {p | Dirty a b c D g i neg p}.ncard + 1 := by
  have C := B.cv3 H xb xc T
  have h1 : ∀ z : Sp a b c D g i neg l₀ σ, ∃ t : Option {p | Dirty a b c D g i neg p},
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
      refine ⟨some ⟨_, hvd⟩, v, rfl, Cut.not_P H C hv, Prod.ext
        (SimpleGraph.ConnectedComponent.sound ?_) rfl⟩
      exact hvx.elim id fun h => h.trans (heal3 H hF xa xb xc T B hE I hB hv).symm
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
        (full3 H hF xa xb xc T B hE I hB h5 (h4'.trans h4.symm))) rfl
  have h2 := Nat.card_le_card_of_injective t hinj
  rwa [Finite.card_option, Nat.card_coe_set_eq] at h2

/-- **All special vertices get disjoint hexagons.** -/
theorem exists_chx {J : ℕ} (hJ : Common a D J) (hn : neg l₀)
    (hx : (∀ k, e k = false) → ∀ k, i k + 3 ≤ orderOf (c * b))
    (hm : 2 * Nat.card (Sp a b c D g i neg l₀ σ) + 6 * J + 20 ≤ orderOf (c * b)) :
    ∃ f, Chx a b c D g i neg l₀ σ f := by
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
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
      obtain ⟨x, h1⟩ := exists_split H hF xa xb xc T B hE hB I hJ (by omega) hx z hz
      exact ⟨x, fun z' hz' => uniq z z' hz hz' ▸ h1⟩
    · push Not at h
      exact ⟨1, fun z hz => absurd hz (h z)⟩
  let Y₀ : Set (G ⧸ D) := cl a b c D g i (nb a b x₀ false : G) ∪ cl a b c D g i (nb a b x₀ true : G)
  have hY₀ : Y₀.ncard ≤ 8 := by
    have h1 := Set.ncard_union_le (cl a b c D g i (nb a b x₀ false : G))
      (cl a b c D g i (nb a b x₀ true : G))
    have h2 := card_cl H xb xc T B ((nb a b x₀ false : G) : G ⧸ D)
    have h3 := card_cl H xb xc T B ((nb a b x₀ true : G) : G ⧸ D)
    exact h1.trans (by omega)
  have inY : ∀ s q, q ∈ cl a b c D g i (nb a b x₀ s : G) → q ∈ Y₀ := fun s q h => by
    cases s
    exacts [Or.inl h, Or.inr h]
  have hZ : Fintype.card {z : Sp a b c D g i neg l₀ σ // z.1.2 = false} ≤
      Nat.card (Sp a b c D g i neg l₀ σ) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
  obtain ⟨f, h1, h2⟩ := greedy (fun x s => ((nb a b x s : G) : G ⧸ D))
    (fun (z : {z : Sp a b c D g i neg l₀ σ // z.1.2 = false}) x => Ho a b c D g i neg l₀ σ z.1 x ∧
      ∀ s, ((nb a b x s : G) : G ⧸ D) ∉ Y₀)
    fun z Y hY => by
      have h3 := Set.ncard_union_le Y Y₀
      obtain ⟨x, h4, h5⟩ := exists_far H hF xa xb xc T B hE hB I hJ hn z.1 z.2 (Y ∪ Y₀) (by omega)
      exact ⟨x, ⟨h4, fun s h => h5 s (Or.inr h)⟩, fun s h => h5 s (Or.inl h)⟩
  have nf : ∀ z : Sp a b c D g i neg l₀ σ, ¬ z.1.2 = false → z.1.2 = true := fun z =>
    Bool.eq_true_of_not_eq_false
  let F : Sp a b c D g i neg l₀ σ → G := fun z => if h : z.1.2 = false then f ⟨z, h⟩ else x₀
  have F1 : ∀ z (h : z.1.2 = false), F z = f ⟨z, h⟩ := fun z h => dite_eq_left h
  have F2 : ∀ z, ¬ z.1.2 = false → F z = x₀ := fun z h => dite_eq_right h
  -- a hexagon of another vertex and the one of the split vertex
  have mix : ∀ z s s', cl a b c D g i (nb a b x₀ s : G) ≠ cl a b c D g i (nb a b (f z) s' : G) := by
    intro z s s' h
    have h3 := cl_fr ((h1 z).1.fr s') h
    exact (h1 z).2 s' (by rw [← h3]; exact inY s _ (Or.inl rfl))
  refine ⟨F, fun z => ?_, fun {z z' s s'} h => ?_⟩
  · by_cases h : z.1.2 = false
    · rw [F1 z h]; exact hx_of_ho (h1 ⟨z, h⟩).1
    · rw [F2 z h]; exact (hx₀ z (nf z h)).1
  · by_cases hz : z.1.2 = false <;> by_cases hz' : z'.1.2 = false
    · rw [F1 z hz, F1 z' hz'] at h
      have h3 := cl_fr ((h1 _).1.fr s') h
      by_cases hzz : z = z'
      · subst hzz
        refine ⟨rfl, ?_⟩
        by_contra hs
        obtain rfl := bool_not hs
        exact nb_ne' H _ s h3
      · exact absurd h3 (h2 _ _ s s' fun h => hzz (Subtype.ext_iff.1 h))
    · rw [F1 z hz, F2 z' hz'] at h
      exact absurd h.symm (mix _ _ _)
    · rw [F2 z hz, F1 z' hz'] at h
      exact absurd h (mix _ _ _)
    · refine ⟨uniq z z' (nf z hz) (nf z' hz'), ?_⟩
      rw [F2 z hz, F2 z' hz'] at h
      have h3 := (hx₀ z (nf z hz)).2
      cases s <;> cases s'
      exacts [rfl, absurd h h3, absurd h.symm h3, rfl]

end

end SmallTurns
