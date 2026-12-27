import Reflection.Curve

/-! The points on the hexagons at `P_0`, `P_1` and the bands (`ODD_OVERLAP.md`,
Lemma 5). -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- A band at `P_k`: `p` and `q` are the two other points of an exploded hexagon. -/
def BK (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (k : ZMod 2)
    (p q : G ⧸ D) : Prop :=
  ∃ j s, 0 < j ∧ j ≤ i k ∧ p = (nb a b (g k * (c * b) ^ j) s : G) ∧
    q = (nb a b (g k * (c * b) ^ j) (!s) : G)

def Bd (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (p q : G ⧸ D) : Prop :=
  ∃ k, BK a b c D g i k p q

/-- `p` is in a band at `P_0` and in one at `P_1`. -/
def Cm (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (p : G ⧸ D) : Prop :=
  ∀ k, ∃ q, BK a b c D g i k p q

/-- **Dirty points**: the points of the curve, and those in components with two or more bands. -/
def Dirty (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (p : G ⧸ D) : Prop :=
  OnC a b c D g i neg p ∨ Cm a b c D g i p ∨ ∃ q, Bd a b c D g i p q ∧ Cm a b c D g i q

lemma BK.symm {k : ZMod 2} {p q : G ⧸ D} (h : BK a b c D g i k p q) : BK a b c D g i k q p := by
  obtain ⟨j, s, h0, hj, h1, h2⟩ := h
  exact ⟨j, !s, h0, hj, h2, by rw [Bool.not_not]; exact h1⟩

lemma Bd.symm {p q : G ⧸ D} (h : Bd a b c D g i p q) : Bd a b c D g i q p :=
  h.imp fun _ h => h.symm

lemma nxt_nb (k : ZMod 2) : nxt a b c g i k = nb a b (g k * (c * b) ^ (i k + 1)) true := rfl

lemma bnot_of_ne {s s' : Bool} (h : s ≠ s') : s' = !s := by cases s <;> cases s' <;> simp_all

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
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

include xb xc E

/-- An exploded hexagon has no point in common with the hexagons `0` and `i k + 1` but `P_k`. -/
lemma mid {k : ZMod 2} {j l : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (hl : l = 0 ∨ l = i k + 1) (s t : Bool) :
    ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) ≠ (nb a b (g k * (c * b) ^ l) t : G) := by
  have h2 := R.turn k
  intro h
  cases s <;> cases t
  · have := E.num H xb xc (by omega) (by omega) _ h; omega
  · rcases R.far k _ _ (by omega) (by omega) h with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · rcases R.far k _ _ (by omega) (by omega) h.symm with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · have := E.num H xb xc (by omega) (by omega) _ h; omega

lemma mid' {k : ZMod 2} {j l : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (h0' : 0 < l) (hl : l ≤ i k) {s t : Bool}
    (h : ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) = (nb a b (g k * (c * b) ^ l) t : G)) :
    j = l ∧ s = t := by
  have h2 := R.turn k
  cases s <;> cases t
  · exact ⟨E.num H xb xc (by omega) (by omega) _ h, rfl⟩
  · rcases R.far k _ _ (by omega) (by omega) h with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · rcases R.far k _ _ (by omega) (by omega) h.symm with ⟨-, h3, h4⟩ | ⟨-, h3, h4⟩ <;> omega
  · exact ⟨E.num H xb xc (by omega) (by omega) _ h, rfl⟩

omit xb xc E R in
lemma nb_neP (k : ZMod 2) (j : ℕ) (s : Bool) :
    ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) ≠ g k := by
  rw [← p_pow H (g k) j]; exact nb_ne H _ s

/-- The bands miss the curve. -/
lemma exOff {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (s : Bool) :
    ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) := by
  intro h
  rcases onC_cases H R h k with h | ⟨l, t, hl, h⟩
  · exact nb_neP H k j s h
  · exact mid H xb xc E R h0 hj hl s t h

lemma cv : Cv a b c D χ 2 g i neg := by
  refine ⟨R.toBas, fun k l hk h => ?_, fun k j h0 hj s l h =>
    exOff H xb xc E R h0 hj s (Or.inl ⟨l, h⟩)⟩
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

omit xb xc E R in
lemma onP2 (k : ZMod 2) (j : ℕ) : On a b D (g k : G ⧸ D) (hx a b (g k * (c * b) ^ j)) :=
  ⟨_, rfl, p_pow H _ _⟩

/-- Only the hexagons `0` and `i k + 1` at `P_k` contain `P_{k+1}`. -/
lemma both {k : ZMod 2} {l : ℕ} (hl : l < orderOf (c * b))
    (h : On a b D (g (k + 1) : G ⧸ D) (hx a b (g k * (c * b) ^ l))) : l = 0 ∨ l = i k + 1 := by
  have h2 := R.turn k
  obtain ⟨s, h⟩ := on_nb H h (by rw [p_pow H]; exact pne H R k)
  by_cases hk : neg k
  · cases s
    · rw [← next_n H R hk] at h
      exact Or.inr (E.num H xb xc (by omega) (by omega) _ h).symm
    · rw [← (prev_n H R hk).1] at h
      exact Or.inl (E.num H xb xc (by omega) (by omega) _ h).symm
  · cases s
    · rw [← prev_p H R hk] at h
      exact Or.inl (E.num H xb xc (by omega) (by omega) _ h).symm
    · rw [← next_p H R hk] at h
      exact Or.inr (E.num H xb xc (by omega) (by omega) _ h).symm

/-- An exploded hexagon at `P_k` is not another hexagon at `P_l`. -/
lemma ex_inj2 {k k' : ZMod 2} {j j' : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (hj' : j' < orderOf (c * b))
    (h : hx a b (g k * (c * b) ^ j) = hx a b (g k' * (c * b) ^ j')) : k = k' ∧ j = j' := by
  have t := R.turn k
  have h1 := onP2 (a := a) (b := b) (c := c) (g := g) H k' j'
  rw [← h] at h1
  rcases t2 k k' with rfl | rfl
  · exact ⟨rfl, hx_num H xb xc (by omega) hj' h⟩
  · rcases both H xb xc E R (by omega) h1 with h2 | h2 <;> omega

/-! ### Bands -/

lemma BK.off {k : ZMod 2} {p q : G ⧸ D} (h : BK a b c D g i k p q) : ¬ OnC a b c D g i neg p := by
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact exOff H xb xc E R h0 hj s

lemma BK.nbr {k : ZMod 2} {p q : G ⧸ D} (h : BK a b c D g i k p q) : Nb a D (g k : G ⧸ D) p := by
  have h1 : p ≠ g k := fun h2 => h.off H xb xc E R (Or.inl ⟨k, h2⟩)
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact nb_of_on H h1.symm (onP2 H k j) (On.nb H _ _)

lemma BK.uniq {k : ZMod 2} {p q q' : G ⧸ D} (h : BK a b c D g i k p q)
    (h' : BK a b c D g i k p q') : q = q' := by
  obtain ⟨j, s, h0, hj, e1, e2⟩ := h
  obtain ⟨j', s', h0', hj', e1', e2'⟩ := h'
  obtain ⟨rfl, rfl⟩ := mid' H xb xc E R h0 hj h0' hj' (e1.symm.trans e1')
  rw [e2, e2']

omit xb xc E R in
lemma Bd.ne {p q : G ⧸ D} (h : Bd a b c D g i p q) : p ≠ q := by
  obtain ⟨k, j, s, h0, hj, rfl, rfl⟩ := h
  exact nb_ne' H _ s

/-- Two different bands at one point. -/
lemma cm_of {p q q' : G ⧸ D} (h : Bd a b c D g i p q) (h' : Bd a b c D g i p q') (hne : q' ≠ q) :
    Cm a b c D g i p := by
  obtain ⟨k, h⟩ := h
  obtain ⟨k', h'⟩ := h'
  have : k' ≠ k := by
    rintro rfl
    exact hne (h'.uniq H xb xc E R h)
  intro l
  rcases t2 k l with rfl | rfl
  · exact ⟨_, h⟩
  · rcases t2 k k' with rfl | rfl
    · exact absurd rfl this
    · exact ⟨_, h'⟩

lemma dirty_band {p q : G ⧸ D} (h : Bd a b c D g i p q) (hp : Dirty a b c D g i neg p) :
    Dirty a b c D g i neg q := by
  rcases hp with hp | hp | ⟨q', h1, h2⟩
  · exact absurd hp (h.choose_spec.off H xb xc E R)
  · exact Or.inr (Or.inr ⟨p, h.symm, hp⟩)
  · by_cases hq : q' = q
    · subst hq; exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨p, h.symm, cm_of H xb xc E R h h1 hq⟩)

lemma clean_band {p q : G ⧸ D} (h : Bd a b c D g i p q) (hp : ¬ Dirty a b c D g i neg p) :
    ¬ Dirty a b c D g i neg q := fun h1 => hp (dirty_band H xb xc E R h.symm h1)

lemma clean_uniq {p q q' : G ⧸ D} (hp : ¬ Dirty a b c D g i neg p) (h : Bd a b c D g i p q)
    (h' : Bd a b c D g i p q') : q' = q := by
  by_contra hne
  exact hp (Or.inr (Or.inl (cm_of H xb xc E R h h' hne)))

/-! ### Cut edges -/

omit xb xc E R in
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

omit xb xc E in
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
    exact absurd (by rw [e, e', third2 H xb xc E R hk hp]) hne
  · exact absurd (Or.inr ⟨k, hk, by rw [← e1', ← hp, e]⟩) (exOff H xb xc E R h0' hj' s')
  · exact absurd (Or.inr ⟨k', hk', by rw [← e1, hp, e']⟩) (exOff H xb xc E R h0 hj s)
  · rcases t2 k k' with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := mid' H xb xc E R h0 hj h0' hj' (by rw [← e1, ← e1', hp])
      exact absurd (cut_same H xa xb xc E R hu hv hp (by rw [e2, e2'])) hne
    · exact ⟨k, j, s, j', s', h0, hj, h0', hj', e1, hp.trans e1', hx1, hy⟩

end

end Reflection
