import ShortChains.Bands

/-! The vertices for a 3-chain (`SHORT_CHAINS.md`, section 3): one for each clean point or clean
pair, one for each other cycle of the 2-factor (a *special* vertex); one of the special cycles may be
split into two vertices, one for its edges at the points `P_k`. -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

/-- The cycle of an element in the 2-factor. -/
abbrev Cyl (a b c : G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop) : Type u :=
  (fac a b c (col0 a b c g i neg)).ConnectedComponent

noncomputable abbrev cyl (a b c : G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop) (x : G) :
    Cyl a b c g i neg := (fac a b c (col0 a b c g i neg)).connectedComponentMk x

/-- `x` is at a point `P_k`, on the cycle that is split (the one of `U_{l₀}`); `σ` says whether a
cycle is split at all. -/
noncomputable def spl (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) (l₀ : ZMod 3) (σ : Prop) (x : G) : Bool :=
  decide (σ ∧ Re a b c g i neg x (nxt a b c g i l₀) ∧ ∃ k, (x : G ⧸ D) = g k)

lemma spl_true {x : G} : spl a b c D g i neg l₀ σ x = true ↔
    σ ∧ Re a b c g i neg x (nxt a b c g i l₀) ∧ ∃ k, (x : G ⧸ D) = g k := by
  unfold spl; exact decide_eq_true_iff

lemma spl_false {x : G} : spl a b c D g i neg l₀ σ x = false ↔
    ¬ (σ ∧ Re a b c g i neg x (nxt a b c g i l₀) ∧ ∃ k, (x : G ⧸ D) = g k) := by
  unfold spl; exact decide_eq_false_iff_not

/-- The special vertices. -/
abbrev Sp (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (l₀ : ZMod 3) (σ : Prop) : Type u :=
  {z : Cyl a b c g i neg × Bool // ∃ x, Dirty a b c D g i neg (rep a b c D g i x) ∧
    z = (cyl a b c g i neg x, spl a b c D g i neg l₀ σ x)}

/-- The other vertices: clean points and clean pairs, as sets of points. -/
abbrev Cl (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop) :
    Type u := {A : Set (G ⧸ D) // ∃ p, ¬ Dirty a b c D g i neg p ∧ A = cl a b c D g i p}

/-- The vertices. -/
abbrev Vt (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (l₀ : ZMod 3) (σ : Prop) : Type u := Cl a b c D g i neg ⊕ Sp a b c D g i neg l₀ σ

/-- The vertex of an element. -/
noncomputable def vt (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) (l₀ : ZMod 3) (σ : Prop) (x : G) : Vt a b c D g i neg l₀ σ :=
  if h : Dirty a b c D g i neg (rep a b c D g i x) then Sum.inr ⟨_, x, h, rfl⟩
  else Sum.inl ⟨_, _, h, rfl⟩

lemma vt_dirty {x : G} (h : Dirty a b c D g i neg (rep a b c D g i x)) :
    vt a b c D g i neg l₀ σ x = Sum.inr ⟨_, x, h, rfl⟩ := dite_eq_left h

lemma vt_clean {x : G} (h : ¬ Dirty a b c D g i neg (rep a b c D g i x)) :
    vt a b c D g i neg l₀ σ x = Sum.inl ⟨_, _, h, rfl⟩ := dite_eq_right h

lemma vt_inr {x : G} {z : Sp a b c D g i neg l₀ σ} (h : vt a b c D g i neg l₀ σ x = Sum.inr z) :
    Dirty a b c D g i neg (rep a b c D g i x) ∧
      z.1 = (cyl a b c g i neg x, spl a b c D g i neg l₀ σ x) := by
  by_cases h1 : Dirty a b c D g i neg (rep a b c D g i x)
  · rw [vt_dirty h1] at h
    exact ⟨h1, by rw [← Sum.inr.inj h]⟩
  · rw [vt_clean h1] at h; cases h

lemma inr_vt {x : G} {z : Sp a b c D g i neg l₀ σ}
    (h1 : Dirty a b c D g i neg (rep a b c D g i x))
    (h2 : z.1 = (cyl a b c g i neg x, spl a b c D g i neg l₀ σ x)) :
    vt a b c D g i neg l₀ σ x = Sum.inr z := by
  rw [vt_dirty h1]; exact congrArg Sum.inr (Subtype.ext h2.symm)

lemma rep_not {x : G} (h : ¬ Inner b c g i x) : rep a b c D g i x = (x : G ⧸ D) := by
  unfold rep; rw [ite_eq_right h]

lemma rep_inner {x : G} (h : Inner b c g i x) : rep a b c D g i x = ((x * a : G) : G ⧸ D) := by
  unfold rep; rw [ite_eq_left h]

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
include H xb xc T B

lemma not_inner {x : G} (h : ∀ k, (x : G ⧸ D) ≠ g k) : ¬ Inner b c g i x := fun h' => by
  obtain ⟨l, hl⟩ := InC.on H (B.cv3 H xb xc T) (Inner.inC H h')
  exact h l hl

lemma dirtyP (k : ZMod 3) : Dirty a b c D g i neg (g k : G ⧸ D) := Or.inl (Or.inl ⟨k, rfl⟩)

lemma dirtyU {k : ZMod 3} (h : neg k) : Dirty a b c D g i neg ((nxt a b c g i k : G) : G ⧸ D) :=
  Or.inl (Or.inr ⟨k, h, rfl⟩)

/-- An element of an exploded hexagon belongs to an end of its band. -/
lemma rep_hex {x : G} {k : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hx' : hx a b x = hx a b (g k * (c * b) ^ j)) :
    ∃ s, rep a b c D g i x = (nb a b (g k * (c * b) ^ j) s : G) := by
  rcases hx_pts H hx' with h | ⟨s, h⟩
  · rw [rep_inner ⟨k, j, h0, hj, h⟩]
    rcases h with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · refine ⟨s, ?_⟩
    rw [rep_not (not_inner H xb xc T B fun l => ?_), h]
    rw [h]; exact (B.cv3 H xb xc T).nbP k j h0 hj s l

/-- The other changed elements are on the curve. -/
lemma long3 {x : G} (h : InC b c g i x ∨ InB a b c g i neg x)
    (hx' : ∀ k j, 0 < j → j ≤ i k → hx a b x ≠ hx a b (g k * (c * b) ^ j)) :
    Dirty a b c D g i neg (rep a b c D g i x) := by
  have h1 : ¬ Inner b c g i x := by
    rintro ⟨k, j, h0, hj, h1⟩
    refine hx' k j h0 hj ?_
    rcases h1 with rfl | rfl <;> simp only [hx_b H]
  rw [rep_not h1]
  rcases h with h | h
  · exact Or.inl (Or.inl (InC.on H (B.cv3 H xb xc T) h))
  · obtain ⟨u, hu, h2, h3⟩ := InB.pt H (B.cv3 H xb xc T) h
    have h4 : hx a b x = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
    rcases cut_hx H hu with ⟨k, j, h0, hj, h5⟩ | ⟨k, h5, rfl⟩
    · exact absurd (h4.trans h5) (hx' k j h0 hj)
    · exact Or.inl (Or.inr ⟨k, h5, h2⟩)

/-- Two elements belong to the same clean point or pair, or both to dirty points. -/
def SameV (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (x y : G) : Prop :=
  (Dirty a b c D g i neg (rep a b c D g i x) ∧ Dirty a b c D g i neg (rep a b c D g i y)) ∨
  (¬ Dirty a b c D g i neg (rep a b c D g i x) ∧ ¬ Dirty a b c D g i neg (rep a b c D g i y) ∧
    cl a b c D g i (rep a b c D g i x) = cl a b c D g i (rep a b c D g i y))

omit H xb xc T B in
lemma SameV.of_eq {x y : G} (h : rep a b c D g i x = rep a b c D g i y) :
    SameV a b c D g i neg x y := by
  unfold SameV
  rw [h]
  by_cases h1 : Dirty a b c D g i neg (rep a b c D g i y)
  exacts [Or.inl ⟨h1, h1⟩, Or.inr ⟨h1, h1, rfl⟩]

lemma sameV_hex {x y : G} {k : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (h1 : hx a b x = hx a b (g k * (c * b) ^ j)) (h2 : hx a b y = hx a b (g k * (c * b) ^ j)) :
    SameV a b c D g i neg x y := by
  obtain ⟨s, h1⟩ := rep_hex H xb xc T B h0 hj h1
  obtain ⟨s', h2⟩ := rep_hex H xb xc T B h0 hj h2
  by_cases hs : s = s'
  · subst hs; exact SameV.of_eq (h1.trans h2.symm)
  · have : s' = !s := by cases s <;> cases s' <;> simp_all
    subst this
    have hb : Bd a b c D g i (rep a b c D g i x) (rep a b c D g i y) := ⟨k, j, s, h0, hj, h1, h2⟩
    by_cases h3 : Dirty a b c D g i neg (rep a b c D g i x)
    · exact Or.inl ⟨h3, (dirty_band hb).1 h3⟩
    · exact Or.inr ⟨h3, clean_band hb h3, cl_band hb h3⟩

lemma sameV_adj {x y : G} (h : (fac a b c (col0 a b c g i neg)).Adj x y) :
    SameV a b c D g i neg x y := by
  have C := B.cv3 H xb xc T
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with hs | hs | hs
  · rw [hs] at h1 h2 ⊢
    have h3 : InC b c g i x ∨ InB a b c g i neg x := by
      by_contra h3
      push Not at h3
      exact h1 (col_a h3.1 h3.2).symm
    by_cases h4 : ∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b x = hx a b (g k * (c * b) ^ j)
    · obtain ⟨k, j, h0, hj, h4⟩ := h4
      exact sameV_hex H xb xc T B h0 hj h4 (by rw [hx_a H, h4])
    · push Not at h4
      exact Or.inl ⟨long3 H xb xc T B h3 h4,
        long3 H xb xc T B (act_a H C h3) (by simpa only [hx_a H] using h4)⟩
  · rw [hs] at h1 h2 ⊢
    by_cases hI : Inner b c g i x
    · obtain ⟨k, j, h0, hj, hx1⟩ := hI
      have h3 : hx a b x = hx a b (g k * (c * b) ^ j) := by
        rcases hx1 with rfl | rfl <;> simp only [hx_b H]
      exact sameV_hex H xb xc T B h0 hj h3 (by rw [hx_b H, h3])
    · exact SameV.of_eq (by rw [rep_not hI, rep_not fun h => hI ((Inner.mul_b H).1 h), H.pb])
  · rw [hs] at h1 h2 ⊢
    exact SameV.of_eq (by
      rw [rep_not fun h => h1 (col_c H C (Inner.inC H h)).symm,
        rep_not fun h => h2 (col_c H C (Inner.inC H h)).symm, pc H])

lemma sameV_reach {x y : G} (h : Re a b c g i neg x y) : SameV a b c D g i neg x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SameV.of_eq rfl
  | cons h _ ih =>
    rcases sameV_adj H xb xc T B h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases ih with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · exact Or.inl ⟨h1, h5⟩
    · exact absurd h2 h4
    · exact absurd h4 h2
    · exact Or.inr ⟨h1, h5, h3.trans h6⟩

/-- A cycle is one vertex, or it is the split one. -/
theorem vt_reach {x y : G} (h : Re a b c g i neg x y) :
    vt a b c D g i neg l₀ σ x = vt a b c D g i neg l₀ σ y ∨
      Dirty a b c D g i neg (rep a b c D g i x) ∧ Dirty a b c D g i neg (rep a b c D g i y) ∧
        σ ∧ Re a b c g i neg x (nxt a b c g i l₀) := by
  rcases sameV_reach H xb xc T B h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have h4 : cyl a b c g i neg x = cyl a b c g i neg y :=
      SimpleGraph.ConnectedComponent.sound h
    by_cases h5 : σ ∧ Re a b c g i neg x (nxt a b c g i l₀)
    · exact Or.inr ⟨h1, h2, h5⟩
    · left
      rw [vt_dirty h1, vt_dirty h2]
      have s1 : spl a b c D g i neg l₀ σ x = false := by
        unfold spl; exact decide_eq_false fun h => h5 ⟨h.1, h.2.1⟩
      have s2 : spl a b c D g i neg l₀ σ y = false := by
        unfold spl; exact decide_eq_false fun h' => h5 ⟨h'.1, h.trans h'.2.1⟩
      exact congrArg Sum.inr (Subtype.ext (by simp only [h4, s1, s2]))
  · left
    rw [vt_clean h1, vt_clean h2]
    exact congrArg Sum.inl (Subtype.ext h3)

variable [Finite G]
include I xa

/-- Each element is on the cycle of an element of its point that is not inner. -/
lemma rep_reach (x : G) : ∃ y : G, ¬ Inner b c g i y ∧ (y : G ⧸ D) = rep a b c D g i x ∧
    Re a b c g i neg x y := by
  by_cases h : Inner b c g i x
  · refine ⟨x * a, ?_, (rep_inner h).symm, step_a H I (B.cv3 H xb xc T) (Or.inl (Inner.inC H h))⟩
    obtain ⟨k, j, h0, hj, h1⟩ := h
    refine not_inner H xb xc T B fun l => ?_
    rcases h1 with rfl | rfl
    exacts [(B.cv3 H xb xc T).nbP k j h0 hj false l, (B.cv3 H xb xc T).nbP k j h0 hj true l]
  · exact ⟨x, h, (rep_not h).symm, .refl _⟩

/-- **Elements with the same vertex are on one cycle.** -/
theorem reach_of_vt {x y : G} (h : vt a b c D g i neg l₀ σ x = vt a b c D g i neg l₀ σ y) :
    Re a b c g i neg x y := by
  by_cases h1 : Dirty a b c D g i neg (rep a b c D g i x) <;>
    by_cases h2 : Dirty a b c D g i neg (rep a b c D g i y)
  · rw [vt_dirty h1, vt_dirty h2] at h
    have := congrArg Prod.fst (Subtype.ext_iff.1 (Sum.inr.inj h))
    exact SimpleGraph.ConnectedComponent.exact this
  · rw [vt_dirty h1, vt_clean h2] at h; cases h
  · rw [vt_clean h1, vt_dirty h2] at h; cases h
  · rw [vt_clean h1, vt_clean h2] at h
    have h3 : cl a b c D g i (rep a b c D g i x) = cl a b c D g i (rep a b c D g i y) :=
      Subtype.ext_iff.1 (Sum.inl.inj h)
    obtain ⟨x', -, x1, x2⟩ := rep_reach H I xa xb xc T B x
    obtain ⟨y', -, y1, y2⟩ := rep_reach H I xa xb xc T B y
    rw [← x1] at h1
    rw [← x1, ← y1] at h3
    exact (x2.trans (reach_cl H I xa xb xc T B h1 h3)).trans y2.symm

/-- **Each special cycle contains an end of a cut edge at a dirty point.** -/
theorem dirty_cut (hn : ∃ l, neg l) {x : G} (h : Dirty a b c D g i neg (rep a b c D g i x)) :
    ∃ v, Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D) ∧
      (Re a b c g i neg x v ∨ Re a b c g i neg x (v * b)) := by
  obtain ⟨y, y1, y2, y3⟩ := rep_reach H I xa xb xc T B x
  rw [← y2] at h
  by_cases hP : ∃ k, (y : G ⧸ D) = g k
  · obtain ⟨k, hk⟩ := hP
    obtain ⟨l, hl, h1⟩ := to_U H I xa xb xc T B hn k
    exact ⟨_, Or.inr ⟨l, hl, rfl⟩, dirtyU H xb xc T B hl, Or.inl
      ((y3.trans (full_P H I xa xb xc (B.cv3 H xb xc T) hk y1).symm).trans h1)⟩
  · have h1 : ∃ u, Cut a b c g i neg u ∧ (y : G ⧸ D) = u := by
      rcases h with (h | ⟨k, hk, h⟩) | ⟨q, ⟨k, j, s, h0, hj, h1, -⟩, -⟩
      · exact absurd h hP
      · exact ⟨_, Or.inr ⟨k, hk, rfl⟩, h⟩
      · cases s
        · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, h1.trans (H.pb _).symm⟩
        · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩, h1⟩
    obtain ⟨u, hu, hyu⟩ := h1
    obtain ⟨v, hv, h2, h3⟩ := to_cut H I xa xb xc T B hu hyu
    exact ⟨v, hv, by rw [h2, ← hyu]; exact h, h3.imp (fun h => y3.trans h) fun h => y3.trans h⟩

end

end ShortChains
