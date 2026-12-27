import Reflection.Heal

/-! The curve through two points that lie on two common hexagons, when `D ∩ aDa` may contain
rotations. The conditions on the points are listed in `Wk`; they do not mention `D ∩ aDa`. -/

namespace ReflEvenCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection (rep_not rep_inner BK Bd Cm Cyl cyl cyl_eq t2 u1 nxt_nb bnot_of_ne)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The points on the first hexagons at `P_0` and `P_1` are different, with the exceptions that are
forced; a band has not both ends in bands at `P_0` and at `P_1`. -/
structure Pl (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) : Prop where
  far : ∀ k j j', j ≤ i k + 1 → j' ≤ i k + 1 →
    ((nb a b (g k * (c * b) ^ j) false : G) : G ⧸ D) = (nb a b (g k * (c * b) ^ j') true : G) →
      (neg k ∧ j = i k + 1 ∧ j' = 0) ∨ (¬ neg k ∧ j = 0 ∧ j' = i k + 1)
  num : ∀ k j j' s, j ≤ i k + 1 → j' ≤ i k + 1 →
    ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) = (nb a b (g k * (c * b) ^ j') s : G) → j = j'
  nor : ∀ k j, 0 < j → j ≤ i k → Cm a b c D g i (nb a b (g k * (c * b) ^ j) false : G) →
    ¬ Cm a b c D g i (nb a b (g k * (c * b) ^ j) true : G)

/-- The closed curve through `P_0`, `P_1` along two hexagons that both contain these points. -/
structure Wk (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) : Prop extends Bas a b c D χ 2 g i neg, Pl a b c D g i neg where
  sym : ∃ s, ∀ k, s * g k = g (k + 1)
  si : ∀ k, i (k + 1) = i k
  sn : ∀ k, neg (k + 1) ↔ neg k

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Wk a b c D χ g i neg)
include H R

/-! ### The hexagons `0` and `i k + 1` at `P_k` -/

lemma next_p {k : ZMod 2} (h : ¬ neg k) :
    ((nb a b (g k * (c * b) ^ (i k + 1)) true : G) : G ⧸ D) = g (k + 1) := by
  rw [R.next k h, nxt_nb]

lemma next_n {k : ZMod 2} (h : neg k) :
    ((nb a b (g k * (c * b) ^ (i k + 1)) false : G) : G ⧸ D) = g (k + 1) := by
  rw [R.next' k h, nxt]
  have : g k * (c * b) ^ (i k + 1) * b * a * b * a = g k * (c * b) ^ (i k + 1) * a * b := by
    rw [← H.aba, H.aa]
  rw [this, H.pb]; rfl

lemma prev_p {k : ZMod 2} (h : ¬ neg k) :
    ((nb a b (g k * (c * b) ^ 0) false : G) : G ⧸ D) = g (k + 1) := by
  have h1 := R.next (k + 1) (by rwa [R.sn])
  rw [(u1 k).2] at h1
  rw [pow_zero, mul_one]
  change ((g k * a : G) : G ⧸ D) = _
  rw [h1, nxt, H.aa, H.pb, p_pow H]

lemma prev_n {k : ZMod 2} (h : neg k) :
    ((nb a b (g k * (c * b) ^ 0) true : G) : G ⧸ D) = g (k + 1) ∧
    ((nb a b (g k * (c * b) ^ 0) false : G) : G ⧸ D) = (nxt a b c g i (k + 1) : G) := by
  have h1 := R.next' (k + 1) (by rwa [R.sn])
  rw [(u1 k).2] at h1
  rw [pow_zero, mul_one]
  constructor
  · change ((g k * b * a : G) : G ⧸ D) = _
    rw [h1, nxt]
    have : ∀ y : G, y * a * b * a * b * a = y * b := fun y => by rw [H.aba, H.bb, H.aa]
    rw [this, H.pb, H.pb, p_pow H]
  · change ((g k * a : G) : G ⧸ D) = _
    rw [h1, H.aa, H.pb]

/-- The points of the curve on the hexagons at `P_k`. -/
lemma onC_cases {p : G ⧸ D} (h : OnC a b c D g i neg p) (k : ZMod 2) : p = g k ∨
    ∃ l s, (l = 0 ∨ l = i k + 1) ∧ p = (nb a b (g k * (c * b) ^ l) s : G) := by
  rcases h with ⟨l, rfl⟩ | ⟨l, hl, rfl⟩
  · rcases t2 k l with rfl | rfl
    · exact Or.inl rfl
    · by_cases h : neg k
      · exact Or.inr ⟨_, false, Or.inr rfl, (next_n H R h).symm⟩
      · exact Or.inr ⟨_, true, Or.inr rfl, (next_p H R h).symm⟩
  · rcases t2 k l with rfl | rfl
    · exact Or.inr ⟨_, true, Or.inr rfl, rfl⟩
    · exact Or.inr ⟨_, false, Or.inl rfl, (prev_n H R ((R.sn k).1 hl)).2.symm⟩

lemma pne (k : ZMod 2) : (g (k + 1) : G ⧸ D) ≠ g k := fun h => (u1 k).1 (R.inj _ _ h)

/-- `P_k` and `P_{k+1}` are neighbours. -/
lemma adj_P (k : ZMod 2) : ∃ z : G, (z : G ⧸ D) = g k ∧ ((z * a : G) : G ⧸ D) = g (k + 1) := by
  by_cases h : neg k
  · refine ⟨g k * b, H.pb _, ?_⟩
    have := (prev_n H R h).1
    rwa [pow_zero, mul_one] at this
  · refine ⟨g k, rfl, ?_⟩
    have := prev_p H R h
    rwa [pow_zero, mul_one] at this

include xb xc

/-- An exploded hexagon has no point in common with the hexagons `0` and `i k + 1` but `P_k`. -/
lemma mid {k : ZMod 2} {j l : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (hl : l = 0 ∨ l = i k + 1) (s t : Bool) :
    ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) ≠ (nb a b (g k * (c * b) ^ l) t : G) := by
  have h2 := R.turn k
  intro h
  cases s <;> cases t
  · have := R.num _ _ _ _ (by omega) (by omega) h; omega
  · rcases R.far k _ _ (by omega) (by omega) h with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · rcases R.far k _ _ (by omega) (by omega) h.symm with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · have := R.num _ _ _ _ (by omega) (by omega) h; omega

lemma mid' {k : ZMod 2} {j l : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (h0' : 0 < l) (hl : l ≤ i k) {s t : Bool}
    (h : ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) = (nb a b (g k * (c * b) ^ l) t : G)) :
    j = l ∧ s = t := by
  have h2 := R.turn k
  cases s <;> cases t
  · exact ⟨R.num _ _ _ _ (by omega) (by omega) h, rfl⟩
  · rcases R.far k _ _ (by omega) (by omega) h with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · rcases R.far k _ _ (by omega) (by omega) h.symm with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · exact ⟨R.num _ _ _ _ (by omega) (by omega) h, rfl⟩

omit xb xc R in
lemma nb_neP (k : ZMod 2) (j : ℕ) (s : Bool) :
    ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) ≠ g k := by
  rw [← p_pow H (g k) j]; exact nb_ne H _ s

/-- The bands miss the curve. -/
lemma exOff {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (s : Bool) :
    ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) := by
  intro h
  rcases onC_cases H R h k with h | ⟨l, t, hl, h⟩
  · exact nb_neP H k j s h
  · exact mid H xb xc R h0 hj hl s t h

lemma cv : Cv a b c D χ 2 g i neg := by
  refine ⟨R.toBas, fun k l hk h => ?_, fun k j h0 hj s l h =>
    exOff H xb xc R h0 hj s (Or.inl ⟨l, h⟩)⟩
  rcases t2 k l with rfl | rfl
  · exact nb_neP H l _ true h
  · rw [← next_n H R hk] at h
    exact H.ne3 _ h.symm

/-- The two third points are different. -/
lemma third2 {k l : ZMod 2} (hk : neg k)
    (h : ((nxt a b c g i k : G) : G ⧸ D) = (nxt a b c g i l : G)) : k = l := by
  rcases t2 k l with rfl | rfl
  · rfl
  · rw [← (prev_n H R hk).2, nxt_nb] at h
    have := R.turn k
    rcases R.far k _ _ (by omega) (by omega) h.symm with ⟨-, h3, h4⟩ | ⟨h3, -⟩
    · omega
    · exact absurd hk h3

omit xb xc R in
lemma onP2 (k : ZMod 2) (j : ℕ) : On a b D (g k : G ⧸ D) (hx a b (g k * (c * b) ^ j)) :=
  ⟨_, rfl, p_pow H _ _⟩

/-- An exploded hexagon at `P_k` is not another of the first hexagons at `P_l`. -/
lemma ex_inj2 {k k' : ZMod 2} {j j' : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (hj' : j' ≤ i k' + 1)
    (h : hx a b (g k * (c * b) ^ j) = hx a b (g k' * (c * b) ^ j')) : k = k' ∧ j = j' := by
  have t := R.turn k
  have h1 := onP2 (a := a) (b := b) (c := c) (g := g) H k' j'
  rw [← h] at h1
  rcases t2 k k' with rfl | rfl
  · exact ⟨rfl, hx_num H xb xc (by omega) (by omega) h⟩
  · obtain ⟨s, h2⟩ := on_nb H h1 (by rw [p_pow H]; exact pne H R k)
    exact absurd (Or.inl ⟨_, h2.symm⟩) (exOff H xb xc R h0 hj s)

/-! ### Bands -/

lemma bk_off {k : ZMod 2} {p q : G ⧸ D} (h : BK a b c D g i k p q) : ¬ OnC a b c D g i neg p := by
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact exOff H xb xc R h0 hj s

lemma bk_nbr {k : ZMod 2} {p q : G ⧸ D} (h : BK a b c D g i k p q) : Nb a D (g k : G ⧸ D) p := by
  have h1 : p ≠ g k := fun h2 => bk_off H xb xc R h (Or.inl ⟨k, h2⟩)
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact nb_of_on H h1.symm (onP2 H k j) (On.nb H _ _)

lemma bk_uniq {k : ZMod 2} {p q q' : G ⧸ D} (h : BK a b c D g i k p q)
    (h' : BK a b c D g i k p q') : q = q' := by
  obtain ⟨j, s, h0, hj, e1, e2⟩ := h
  obtain ⟨j', s', h0', hj', e1', e2'⟩ := h'
  obtain ⟨rfl, rfl⟩ := mid' H xb xc R h0 hj h0' hj' (e1.symm.trans e1')
  rw [e2, e2']

omit xb xc R in
lemma bd_ne {p q : G ⧸ D} (h : Bd a b c D g i p q) : p ≠ q := by
  obtain ⟨k, j, s, h0, hj, rfl, rfl⟩ := h
  exact nb_ne' H _ s

/-- Two different bands at one point. -/
lemma cm_of {p q q' : G ⧸ D} (h : Bd a b c D g i p q) (h' : Bd a b c D g i p q') (hne : q' ≠ q) :
    Cm a b c D g i p := by
  obtain ⟨k, h⟩ := h
  obtain ⟨k', h'⟩ := h'
  have : k' ≠ k := by
    rintro rfl
    exact hne (bk_uniq H xb xc R h' h)
  intro l
  rcases t2 k l with rfl | rfl
  · exact ⟨_, h⟩
  · rcases t2 k k' with rfl | rfl
    · exact absurd rfl this
    · exact ⟨_, h'⟩

/-! ### Cut edges -/

omit xb xc R in
/-- A cut edge: at a third point, or at an end of a band; then its `a`-edge or that of its other end
leads to `P_k`. -/
lemma cut_form {u : G} (h : Cut a b c g i neg u) : (∃ k, neg k ∧ u = nxt a b c g i k) ∨
    ∃ k j s, 0 < j ∧ j ≤ i k ∧ (u : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) ∧
      hx a b u = hx a b (g k * (c * b) ^ j) ∧
      ∃ x, (x = u ∨ x = u * b) ∧ ((x * a : G) : G ⧸ D) = g k := by
  rcases h with ⟨k, j, h0, hj, rfl | rfl⟩ | h
  · exact Or.inr ⟨k, j, true, h0, hj, rfl, by rw [hx_a H, hx_b H], _, Or.inl rfl, by
      rw [H.aa, H.pb, p_pow H]⟩
  · exact Or.inr ⟨k, j, false, h0, hj, H.pb _, by rw [hx_b H, hx_a H], _, Or.inr rfl, by
      rw [H.bb, H.aa, p_pow H]⟩
  · exact Or.inl h

omit xb xc in
include xa xb xc in
lemma cut_sg {u : G} (h : Cut a b c g i neg u) : χ u = 1 := by
  rcases h with ⟨k, j, -, -, rfl | rfl⟩ | ⟨k, -, rfl⟩ <;> simp [nxt, xa, xb, xc, R.sign]

include xa

lemma cut_same {u v : G} (hu : Cut a b c g i neg u) (hv : Cut a b c g i neg v)
    (hp : (u : G ⧸ D) = v) (h : hx a b u = hx a b v) : u = v := by
  rcases same H h hp with h1 | h1
  · exact h1.symm
  · have := cut_sg H xa xb xc R hv
    rw [h1, chi_b xb, cut_sg H xa xb xc R hu] at this
    exact absurd this (by decide)

/-- Two different cut edges at one point come from bands at `P_0` and `P_1`. -/
lemma cut_two {u v : G} (hu : Cut a b c g i neg u) (hv : Cut a b c g i neg v)
    (hp : (u : G ⧸ D) = v) (hne : u ≠ v) : ∃ k j s j' s', 0 < j ∧ j ≤ i k ∧ 0 < j' ∧ j' ≤ i (k + 1) ∧
      (u : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) ∧
      (u : G ⧸ D) = (nb a b (g (k + 1) * (c * b) ^ j') s' : G) ∧
      (∃ x, (x = u ∨ x = u * b) ∧ ((x * a : G) : G ⧸ D) = g k) ∧
      ∃ y, (y = v ∨ y = v * b) ∧ ((y * a : G) : G ⧸ D) = g (k + 1) := by
  rcases cut_form H hu with ⟨k, hk, e⟩ | ⟨k, j, s, h0, hj, e1, e2, hx1⟩ <;>
    rcases cut_form H hv with ⟨k', hk', e'⟩ | ⟨k', j', s', h0', hj', e1', e2', hy⟩
  · rw [e, e'] at hp
    exact absurd (by rw [e, e', third2 H xb xc R hk hp]) hne
  · exact absurd (Or.inr ⟨k, hk, by rw [← e1', ← hp, e]⟩) (exOff H xb xc R h0' hj' s')
  · exact absurd (Or.inr ⟨k', hk', by rw [← e1, hp, e']⟩) (exOff H xb xc R h0 hj s)
  · rcases t2 k k' with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := mid' H xb xc R h0 hj h0' hj' (by rw [← e1, ← e1', hp])
      exact absurd (cut_same H xa xb xc R hu hv hp (by rw [e2, e2'])) hne
    · exact ⟨k, j, s, j', s', h0, hj, h0', hj', e1, hp.trans e1', hx1, hy⟩


/-! ### Cycles -/

variable [Finite G]
include I

lemma not_inner {x : G} (h : ∀ k, (x : G ⧸ D) ≠ g k) : ¬ Inner b c g i x := fun h' => by
  obtain ⟨l, hl⟩ := InC.on H (cv H xb xc R) (Inner.inC H h')
  exact h l hl

/-- Each element is on the cycle of an element of its point that is not inner. -/
lemma rep_reach (x : G) : ∃ y : G, ¬ Inner b c g i y ∧ (y : G ⧸ D) = rep a b c D g i x ∧
    Re a b c g i neg x y := by
  have C := cv H xb xc R
  by_cases h : Inner b c g i x
  · refine ⟨x * a, ?_, (rep_inner h).symm, step_a H I C (Or.inl (Inner.inC H h))⟩
    obtain ⟨k, j, h0, hj, h1⟩ := h
    refine not_inner H I xa xb xc R fun l => ?_
    rcases h1 with rfl | rfl
    exacts [C.nbP k j h0 hj false l, C.nbP k j h0 hj true l]
  · exact ⟨x, h, (rep_not h).symm, .refl _⟩

lemma full_U {x : G} {k : ZMod 2} (hn : neg k) (h : (x : G ⧸ D) = (nxt a b c g i k : G)) :
    Re a b c g i neg (nxt a b c g i k) x := by
  refine full_cut H I xa xb xc (cv H xb xc R) (Or.inr ⟨k, hn, rfl⟩) (fun v hv hv' => ?_) h
  rcases cut_form H hv with ⟨k', hn', rfl⟩ | ⟨k', j, s, h0, hj, e, -⟩
  · rw [third2 H xb xc R hn' hv']
  · exact absurd (Or.inr ⟨k, hn, e.symm.trans hv'⟩) (exOff H xb xc R h0 hj s)

lemma to_succ (k : ZMod 2) : Re a b c g i neg (g k) (g (k + 1)) := by
  have C := cv H xb xc R
  have h1 := to_nxt H I xa xb xc C k
  by_cases h : neg k
  · rw [R.next' k h]
    exact (h1.trans (full_U H I xa xb xc R h (H.pb _))).trans
      (step_a H I C (Or.inr ⟨_, Or.inr ⟨k, h, rfl⟩, Or.inr rfl⟩))
  · rwa [R.next k h]

/-- **The two ends of each cut edge are on one cycle.** -/
theorem heal2 {v : G} (hv : Cut a b c g i neg v) : Re a b c g i neg v (v * b) := by
  have C := cv H xb xc R
  have solo : ∀ {u}, Cut a b c g i neg u → ¬ Cm a b c D g i (u : G ⧸ D) →
      Re a b c g i neg u (u * b) := fun {u} hu h => by
    refine full_cut H I xa xb xc C hu (fun w hw hwu => ?_) (H.pb _)
    by_contra hne
    obtain ⟨k, j, s, j', s', h0, hj, h0', hj', e1, e2, -⟩ := cut_two H xa xb xc R hw hu hwu hne
    refine h fun l => ?_
    rw [← hwu]
    rcases t2 k l with rfl | rfl
    exacts [⟨_, j, s, h0, hj, e1, rfl⟩, ⟨_, j', s', h0', hj', e2, rfl⟩]
  have band : ∀ k j, 0 < j → j ≤ i k →
      Re a b c g i neg (g k * (c * b) ^ j * b * a) (g k * (c * b) ^ j * b * a * b) ∧
      Re a b c g i neg (g k * (c * b) ^ j * a) (g k * (c * b) ^ j * a * b) := by
    intro k j h0 hj
    obtain ⟨-, b1, b2⟩ := band_ends H I xa xb xc C h0 hj
    by_cases hp : Cm a b c D g i (nb a b (g k * (c * b) ^ j) false : G)
    · have hq := fun h => R.nor k j h0 hj hp h
      have h1 := solo (u := g k * (c * b) ^ j * b * a) (Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩) hq
      exact ⟨h1, (b1.trans h1).trans b2.symm⟩
    · have h1 := solo (u := g k * (c * b) ^ j * a * b) (Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩)
        (by rw [H.pb]; exact hp)
      rw [H.bb] at h1
      exact ⟨(b1.symm.trans h1.symm).trans b2, h1.symm⟩
  rcases hv with ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · exact (band k j h0 hj).1
  · rw [H.bb]; exact (band k j h0 hj).2.symm
  · refine solo (Or.inr ⟨k, hk, rfl⟩) fun h => ?_
    obtain ⟨q, hq⟩ := h 0
    exact bk_off H xb xc R hq (Or.inr ⟨k, hk, rfl⟩)

/-- **All elements of a point other than `P_0`, `P_1` are on one cycle.** -/
theorem full_off2 {x y : G} (hP : ∀ k, (x : G ⧸ D) ≠ g k) (h : (y : G ⧸ D) = x) :
    Re a b c g i neg x y :=
  full_heal H I xa xb xc (cv H xb xc R) hP
    (fun _ hv _ => heal2 H I xa xb xc R hv) h

end

end ReflEvenCore
