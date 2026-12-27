import Reflection.Bands

/-! The cycles of the 2-factor of the curve of two hexagons (`ODD_OVERLAP.md`, 5.3 to 5.5). -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The cycles of the 2-factor. -/
abbrev Cyl (a b c : G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) : Type u :=
  (fac a b c (col0 a b c g i neg)).ConnectedComponent

noncomputable abbrev cyl (a b c : G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (x : G) :
    Cyl a b c g i neg := (fac a b c (col0 a b c g i neg)).connectedComponentMk x

lemma cyl_eq {x y : G} : cyl a b c g i neg x = cyl a b c g i neg y ↔ Re a b c g i neg x y :=
  SimpleGraph.ConnectedComponent.eq

lemma rep_not {x : G} (h : ¬ Inner b c g i x) : rep a b c D g i x = (x : G ⧸ D) := by
  unfold rep; rw [ite_eq_right h]

lemma rep_inner {x : G} (h : Inner b c g i x) : rep a b c D g i x = ((x * a : G) : G ⧸ D) := by
  unfold rep; rw [ite_eq_left h]

/-- Clean points: one point, or the two ends of a band. -/
def Sm (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (p q : G ⧸ D) : Prop :=
  q = p ∨ Bd a b c D g i p q

/-- Two elements belong to the same clean point or pair, or both to dirty points. -/
def SameV (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (x y : G) : Prop :=
  (Dirty a b c D g i neg (rep a b c D g i x) ∧ Dirty a b c D g i neg (rep a b c D g i y)) ∨
  (¬ Dirty a b c D g i neg (rep a b c D g i x) ∧ ¬ Dirty a b c D g i neg (rep a b c D g i y) ∧
    Sm a b c D g i (rep a b c D g i x) (rep a b c D g i y))

lemma SameV.of_eq {x y : G} (h : rep a b c D g i x = rep a b c D g i y) :
    SameV a b c D g i neg x y := by
  unfold SameV
  rw [h]
  by_cases h1 : Dirty a b c D g i neg (rep a b c D g i y)
  exacts [Or.inl ⟨h1, h1⟩, Or.inr ⟨h1, h1, Or.inl rfl⟩]

lemma Sm.symm {p q : G ⧸ D} (h : Sm a b c D g i p q) : Sm a b c D g i q p :=
  h.imp Eq.symm Bd.symm

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R

lemma sm_trans {p q w : G ⧸ D} (hq : ¬ Dirty a b c D g i neg q) (h : Sm a b c D g i p q)
    (h' : Sm a b c D g i q w) : Sm a b c D g i p w := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact Or.inr h
    · exact Or.inl (clean_uniq H xb xc E R hq h.symm h')

lemma not_inner {x : G} (h : ∀ k, (x : G ⧸ D) ≠ g k) : ¬ Inner b c g i x := fun h' => by
  obtain ⟨l, hl⟩ := InC.on H (cv H xb xc E R) (Inner.inC H h')
  exact h l hl

omit H xb xc E R in
lemma dirtyP (k : ZMod 2) : Dirty a b c D g i neg (g k : G ⧸ D) := Or.inl (Or.inl ⟨k, rfl⟩)

lemma rep_clean {x : G} (h : ¬ Dirty a b c D g i neg (x : G ⧸ D)) :
    rep a b c D g i x = (x : G ⧸ D) :=
  rep_not (not_inner H xb xc E R fun k h' => h (by rw [h']; exact dirtyP k))

/-- An element of an exploded hexagon belongs to an end of its band. -/
lemma rep_hex {x : G} {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hx' : hx a b x = hx a b (g k * (c * b) ^ j)) :
    ∃ s, rep a b c D g i x = (nb a b (g k * (c * b) ^ j) s : G) := by
  rcases hx_pts H hx' with h | ⟨s, h⟩
  · rw [rep_inner ⟨k, j, h0, hj, h⟩]
    rcases h with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · refine ⟨s, ?_⟩
    rw [rep_not (not_inner H xb xc E R fun l => ?_), h]
    rw [h]; exact (cv H xb xc E R).nbP k j h0 hj s l

/-- The other changed elements are on the curve. -/
lemma long2 {x : G} (h : InC b c g i x ∨ InB a b c g i neg x)
    (hx' : ∀ k j, 0 < j → j ≤ i k → hx a b x ≠ hx a b (g k * (c * b) ^ j)) :
    OnC a b c D g i neg (rep a b c D g i x) := by
  have h1 : ¬ Inner b c g i x := by
    rintro ⟨k, j, h0, hj, h1⟩
    refine hx' k j h0 hj ?_
    rcases h1 with rfl | rfl <;> simp only [hx_b H]
  rw [rep_not h1]
  rcases h with h | h
  · exact Or.inl (InC.on H (cv H xb xc E R) h)
  · obtain ⟨u, hu, h2, h3⟩ := InB.pt H (cv H xb xc E R) h
    have h4 : hx a b x = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
    rcases cut_form H hu with ⟨k, h5, rfl⟩ | ⟨k, j, s, h0, hj, -, h5, -⟩
    · exact Or.inr ⟨k, h5, h2⟩
    · exact absurd (h4.trans h5) (hx' k j h0 hj)

lemma sameV_hex {x y : G} {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (h1 : hx a b x = hx a b (g k * (c * b) ^ j)) (h2 : hx a b y = hx a b (g k * (c * b) ^ j)) :
    SameV a b c D g i neg x y := by
  obtain ⟨s, h1⟩ := rep_hex H xb xc E R h0 hj h1
  obtain ⟨s', h2⟩ := rep_hex H xb xc E R h0 hj h2
  by_cases hs : s = s'
  · subst hs; exact SameV.of_eq (h1.trans h2.symm)
  · obtain rfl := bnot_of_ne hs
    have hb : Bd a b c D g i (rep a b c D g i x) (rep a b c D g i y) := ⟨k, j, s, h0, hj, h1, h2⟩
    by_cases h3 : Dirty a b c D g i neg (rep a b c D g i x)
    · exact Or.inl ⟨h3, dirty_band H xb xc E R hb h3⟩
    · exact Or.inr ⟨h3, clean_band H xb xc E R hb h3, Or.inr hb⟩

lemma sameV_adj {x y : G} (h : (fac a b c (col0 a b c g i neg)).Adj x y) :
    SameV a b c D g i neg x y := by
  have C := cv H xb xc E R
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with hs | hs | hs
  · rw [hs] at h1 h2 ⊢
    have h3 : InC b c g i x ∨ InB a b c g i neg x := by
      by_contra h3
      push Not at h3
      exact h1 (ShortChains.col_a h3.1 h3.2).symm
    by_cases h4 : ∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b x = hx a b (g k * (c * b) ^ j)
    · obtain ⟨k, j, h0, hj, h4⟩ := h4
      exact sameV_hex H xb xc E R h0 hj h4 (by rw [hx_a H, h4])
    · push Not at h4
      exact Or.inl ⟨Or.inl (long2 H xb xc E R h3 h4), Or.inl (long2 H xb xc E R (act_a H C h3)
        (by simpa only [hx_a H] using h4))⟩
  · rw [hs] at h1 h2 ⊢
    by_cases hI : Inner b c g i x
    · obtain ⟨k, j, h0, hj, hx1⟩ := hI
      have h3 : hx a b x = hx a b (g k * (c * b) ^ j) := by
        rcases hx1 with rfl | rfl <;> simp only [hx_b H]
      exact sameV_hex H xb xc E R h0 hj h3 (by rw [hx_b H, h3])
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
    rcases sameV_adj H xb xc E R h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;>
      rcases ih with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · exact Or.inl ⟨h1, h5⟩
    · exact absurd h2 h4
    · exact absurd h4 h2
    · exact Or.inr ⟨h1, h5, sm_trans H xb xc E R h2 h3 h6⟩

/-- Dirty and clean elements are not on one cycle. -/
lemma dirty_reach {x y : G} (h : Re a b c g i neg x y)
    (hd : Dirty a b c D g i neg (rep a b c D g i x)) : Dirty a b c D g i neg (rep a b c D g i y) := by
  rcases sameV_reach H xb xc E R h with h1 | h1
  exacts [h1.2, absurd hd h1.1]

variable [Finite G]
include I xa

/-! ### Clean points -/

lemma full_clean {x y : G} (hc : ¬ Dirty a b c D g i neg (x : G ⧸ D)) (h : (y : G ⧸ D) = x) :
    Re a b c g i neg x y := by
  have C := cv H xb xc E R
  by_cases h1 : ∃ u, Cut a b c g i neg u ∧ (u : G ⧸ D) = x
  · obtain ⟨u, hu, hux⟩ := h1
    have h2 : ∀ v, Cut a b c g i neg v → (v : G ⧸ D) = u → v = u := fun v hv hvu => by
      by_contra hne
      obtain ⟨k, j, s, j', s', h0, hj, h0', hj', e1, e2, -⟩ := cut_two H xa xb xc E R hv hu hvu hne
      refine hc (Or.inr (Or.inl fun l => ?_))
      rw [← hux, ← hvu]
      rcases t2 k l with rfl | rfl
      exacts [⟨_, j, s, h0, hj, e1, rfl⟩, ⟨_, j', s', h0', hj', e2, rfl⟩]
    exact (full_cut H I xa xb xc C hu h2 hux.symm).symm.trans
      (full_cut H I xa xb xc C hu h2 (h.trans hux.symm))
  · push Not at h1
    exact full_heal H I xa xb xc C (fun k hk => hc (Or.inl (Or.inl ⟨k, hk⟩)))
      (fun v hv hvx => absurd hvx (h1 v hv)) h

lemma reach_sm {x y : G} (hc : ¬ Dirty a b c D g i neg (x : G ⧸ D))
    (h : Sm a b c D g i (x : G ⧸ D) (y : G ⧸ D)) : Re a b c g i neg x y := by
  rcases h with h | h
  · exact full_clean H I xa xb xc E R hc h
  have hc' := clean_band H xb xc E R h hc
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
  obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (cv H xb xc E R) h0 hj
  have e1 := full_clean H I xa xb xc E R hc h1.symm
  have e2 := full_clean H I xa xb xc E R hc' h2.symm
  cases s
  · exact (e1.trans b1).trans e2.symm
  · exact (e1.trans b1.symm).trans e2.symm

/-- Clean points are on one cycle if and only if they are equal or a pair. -/
lemma reach_iff {x y : G} (hx' : ¬ Dirty a b c D g i neg (x : G ⧸ D))
    (hy : ¬ Dirty a b c D g i neg (y : G ⧸ D)) :
    Re a b c g i neg x y ↔ Sm a b c D g i (x : G ⧸ D) (y : G ⧸ D) := by
  refine ⟨fun h => ?_, reach_sm H I xa xb xc E R hx'⟩
  rcases sameV_reach H xb xc E R h with h1 | ⟨-, -, h1⟩
  · rw [rep_clean H xb xc E R hx'] at h1; exact absurd h1.1 hx'
  · rwa [rep_clean H xb xc E R hx', rep_clean H xb xc E R hy] at h1

/-- Each element is on the cycle of an element of its point that is not inner. -/
lemma rep_reach (x : G) : ∃ y : G, ¬ Inner b c g i y ∧ (y : G ⧸ D) = rep a b c D g i x ∧
    Re a b c g i neg x y := by
  have C := cv H xb xc E R
  by_cases h : Inner b c g i x
  · refine ⟨x * a, ?_, (rep_inner h).symm, step_a H I C (Or.inl (Inner.inC H h))⟩
    obtain ⟨k, j, h0, hj, h1⟩ := h
    refine not_inner H xb xc E R fun l => ?_
    rcases h1 with rfl | rfl
    exacts [C.nbP k j h0 hj false l, C.nbP k j h0 hj true l]
  · exact ⟨x, h, (rep_not h).symm, .refl _⟩

/-! ### The long cycle -/

lemma full_U {x : G} {k : ZMod 2} (hn : neg k) (h : (x : G ⧸ D) = (nxt a b c g i k : G)) :
    Re a b c g i neg (nxt a b c g i k) x := by
  refine full_cut H I xa xb xc (cv H xb xc E R) (Or.inr ⟨k, hn, rfl⟩) (fun v hv hv' => ?_) h
  rcases cut_form H hv with ⟨k', hn', rfl⟩ | ⟨k', j, s, h0, hj, e, -⟩
  · rw [third2 H xb xc E R hn' hv']
  · exact absurd (Or.inr ⟨k, hn, e.symm.trans hv'⟩) (exOff H xb xc E R h0 hj s)

lemma to_succ (k : ZMod 2) : Re a b c g i neg (g k) (g (k + 1)) := by
  have C := cv H xb xc E R
  have h1 := to_nxt H I xa xb xc C k
  by_cases h : neg k
  · rw [R.next' k h]
    exact (h1.trans (full_U H I xa xb xc E R h (H.pb _))).trans
      (step_a H I C (Or.inr ⟨_, Or.inr ⟨k, h, rfl⟩, Or.inr rfl⟩))
  · rwa [R.next k h]

/-- **The long cycle passes all points of the curve.** -/
lemma long_reach {x : G} (h : OnC a b c D g i neg (rep a b c D g i x)) (k : ZMod 2) :
    Re a b c g i neg (g k) x := by
  have C := cv H xb xc E R
  have hP : ∀ l, Re a b c g i neg (g k) (g l) := fun l => by
    rcases t2 k l with rfl | rfl
    exacts [.refl _, to_succ H I xa xb xc E R _]
  obtain ⟨y, y1, y2, y3⟩ := rep_reach H I xa xb xc E R x
  rw [← y2] at h
  refine SimpleGraph.Reachable.trans ?_ y3.symm
  rcases h with ⟨l, hl⟩ | ⟨l, hl, h1⟩
  · exact (hP l).trans (full_P H I xa xb xc C hl y1)
  · exact ((hP l).trans (to_nxt H I xa xb xc C l)).trans (full_U H I xa xb xc E R hl h1)

/-! ### Cycles through dirty points -/

/-- From an element of a point with a cut edge one comes to an end of a cut edge. -/
lemma to_cut {u x : G} (hu : Cut a b c g i neg u) (hx' : (x : G ⧸ D) = u) :
    ∃ v, Cut a b c g i neg v ∧ (v : G ⧸ D) = u ∧ (Re a b c g i neg x v ∨ Re a b c g i neg x (v * b)) := by
  have C := cv H xb xc E R
  have hC : ∀ y : G, (y : G ⧸ D) = u → ¬ InC b c g i y := by
    intro y hy h'
    obtain ⟨k, hk⟩ := InC.on H C h'
    exact Cut.not_P H C hu k (hy.symm.trans hk)
  have key : ∀ j : ℕ, ∃ v, Cut a b c g i neg v ∧ (v : G ⧸ D) = u ∧
      (Re a b c g i neg (u * (c * b) ^ j) v ∨ Re a b c g i neg (u * (c * b) ^ j) (v * b)) := by
    intro j
    induction j with
    | zero => exact ⟨u, hu, rfl, Or.inl (by rw [pow_zero, mul_one])⟩
    | succ j ih =>
      by_cases h : InB a b c g i neg (u * (c * b) ^ (j + 1))
      · obtain ⟨v, hv, h1, h2⟩ := InB.pt H C h
        refine ⟨v, hv, by rw [← h1, p_pow H], ?_⟩
        rcases h2 with h2 | h2 <;> rw [h2]
        exacts [Or.inl (.refl _), Or.inr (.refl _)]
      · obtain ⟨v, hv, h1, h2⟩ := ih
        have e1 := step_b H I C h
        rw [pow_b H] at e1
        have e2 := (step_c H I C (hC _ (p_pow H u j))).symm
        exact ⟨v, hv, h1, h2.imp (fun h => (e1.trans e2).trans h) fun h => (e1.trans e2).trans h⟩
  obtain ⟨j, hj, rfl | rfl⟩ := mem_coset H hx'
  · exact key j
  · obtain ⟨v, hv, h1, h2⟩ := key j
    have e2 := (step_c H I C (hC _ (p_pow H u j))).symm
    exact ⟨v, hv, h1, h2.imp (fun h => e2.trans h) fun h => e2.trans h⟩

/-- **A special cycle is the long one, or it contains an end of a cut edge at a dirty point off the
curve.** -/
theorem dirty_cut {x : G} (h : Dirty a b c D g i neg (rep a b c D g i x)) :
    Re a b c g i neg (g 0) x ∨ ∃ v, Cut a b c g i neg v ∧ Dirty a b c D g i neg (v : G ⧸ D) ∧
      ¬ OnC a b c D g i neg (v : G ⧸ D) ∧
      (Re a b c g i neg x v ∨ Re a b c g i neg x (v * b)) := by
  by_cases ho : OnC a b c D g i neg (rep a b c D g i x)
  · exact Or.inl (long_reach H I xa xb xc E R ho 0)
  right
  obtain ⟨y, y1, y2, y3⟩ := rep_reach H I xa xb xc E R x
  rw [← y2] at h ho
  have h1 : ∃ u, Cut a b c g i neg u ∧ (y : G ⧸ D) = u := by
    have key : ∀ {k q}, BK a b c D g i k (y : G ⧸ D) q → ∃ u, Cut a b c g i neg u ∧
        (y : G ⧸ D) = u := by
      rintro k q ⟨j, s, h0, hj, h1, -⟩
      cases s
      · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, h1.trans (H.pb _).symm⟩
      · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩, h1⟩
    rcases h with h | h | ⟨q, ⟨k, h⟩, -⟩
    · exact absurd h ho
    · exact key (h 0).choose_spec
    · exact key h
  obtain ⟨u, hu, hyu⟩ := h1
  obtain ⟨v, hv, h2, h3⟩ := to_cut H I xa xb xc E R hu hyu
  exact ⟨v, hv, by rw [h2, ← hyu]; exact h, by rw [h2, ← hyu]; exact ho,
    h3.imp (fun h => y3.trans h) fun h => y3.trans h⟩

end

end Reflection
