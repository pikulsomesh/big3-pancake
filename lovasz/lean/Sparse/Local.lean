import Sparse.Bend
import OddOrders.Tree

/-! The neighbours of the curve (`SPARSE.md`, Lemma 1): free hexagons, and the two-point bags. -/

namespace Sparse

open HardCase PathTheorem OddOrders NoChainLarge
open TheoremD (Invs)

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- The curve, with all that is known about it. -/
structure Cu (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (L : ℕ) (y g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) : Prop where
  H : Pts a b c D
  hG : NoShort a b D
  I : Invs a b c
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  hD : Nat.card D = 2 * orderOf (c * b)
  hm : 21 ≤ orderOf (c * b)
  hL : 5 ≤ L
  geo : Geo a b D y
  C : Curve a b c D χ L g i neg
  hg : ∀ k, (g k : G ⧸ D) = y k

/-- The hexagon of `e` is free: no edge of the 2-factor in it has changed. -/
def Fr (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) (e : G) : Prop :=
  ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a

/-- The hexagon of `e` is one of the curve. -/
def Cvx (a b : G) (y : ZMod L → G) (e : G) : Prop := ∃ k, hx a b e = hx a b (y k)

/-- The switched hexagon number `j` at `P_k`. -/
def swe (b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (q : Σ k, Fin (i k)) : G :=
  g q.1 * (c * b) ^ (q.2.1 + 1)

/-- The hexagon of `e` is switched. -/
def Swt (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (e : G) : Prop :=
  ∃ q, hx a b e = hx a b (swe b c g i q)

/-- The points of the curve and all third points. -/
def Ch (a b : G) (D : Subgroup G) (y : ZMod L → G) (p : G ⧸ D) : Prop :=
  (∃ k, p = y k) ∨ ∃ k, p = (y k * b * a : G)

namespace Cu

variable (K : Cu a b c D χ L y g i neg)
include K

lemma inc_tri {e : G} {p : G ⧸ D} : Inc p (hx a b e) ↔ p ∈ tri a b D e :=
  ⟨fun ⟨x, h1, h2⟩ => (mem_tri_hx K.H).2 ⟨x, h2, h1⟩, fun h => (mem_tri_hx K.H).1 h |>.imp fun _ h => ⟨h.2, h.1⟩⟩

lemma ring : Ring a b c D 0 y :=
  K.geo.ring K.H K.hG K.hL ⟨0, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩

lemma inc_y (k : ZMod L) : Inc (a := a) (b := b) (y k : G ⧸ D) (hx a b (y k)) := ⟨_, rfl, rfl⟩

lemma inc_y' (k : ZMod L) : Inc (a := a) (b := b) (y (k + 1) : G ⧸ D) (hx a b (y k)) := by
  rw [← K.geo.adj]; exact inc_a K.H _

/-- The points of a hexagon of the curve. -/
lemma pts_cvx {k : ZMod L} {p : G ⧸ D} (h : Inc p (hx a b (y k))) :
    p = y k ∨ p = y (k + 1) ∨ p = (y k * b * a : G) := by
  rw [K.inc_tri] at h
  simpa only [tri, Finset.mem_insert, Finset.mem_singleton, K.geo.adj] using h

lemma U_eq {k : ZMod L} (hk : neg k) : ((nxt a b c g i k : G) : G ⧸ D) = (y k * b * a : G) := by
  have h1 := (hx_curve K.H K.hG K.hL K.geo K.C K.hg k).1
  have h2 : Inc (a := a) (b := b) ((nxt a b c g i k : G) : G ⧸ D) (hx a b (y k)) := by
    rw [← h1]; exact inc_u K.H _
  rcases K.pts_cvx h2 with h | h | h
  · exact absurd (h.trans (K.hg _).symm) (K.C.third k k hk)
  · exact absurd (h.trans (K.hg _).symm) (K.C.third k _ hk)
  · exact h

lemma on_y (k : ZMod L) : OnC a b c D g i neg (y k : G ⧸ D) := Or.inl ⟨k, (K.hg k).symm⟩

lemma on_cases {p : G ⧸ D} (h : OnC a b c D g i neg p) :
    (∃ k, p = y k) ∨ ∃ k, neg k ∧ p = (y k * b * a : G) := by
  rcases h with ⟨k, h⟩ | ⟨k, hk, h⟩
  · exact Or.inl ⟨k, h.trans (K.hg k)⟩
  · exact Or.inr ⟨k, hk, h.trans (K.U_eq hk)⟩

lemma on_ch {p : G ⧸ D} (h : OnC a b c D g i neg p) : Ch a b D y p :=
  (K.on_cases h).imp id fun ⟨k, _, h⟩ => ⟨k, h⟩

/-- **Lemma 1 (ii).** A hexagon that is not on the curve has at most one point of the chain. -/
lemma ch_uniq {e : G} (he : ¬ Cvx a b y e) {p q : G ⧸ D} (hp : Inc p (hx a b e)) (hq : Inc q (hx a b e))
    (h1 : Ch a b D y p) (h2 : Ch a b D y q) : p = q := by
  by_contra hne
  have R := K.ring
  obtain ⟨x, rfl, h3, rfl⟩ := stp K.H hp hq hne
  have hx' : ∀ n, hx a b x ≠ hx a b (y n) := fun n h => he ⟨n, h3.symm.trans h⟩
  have hxa : ∀ n, hx a b (x * a) ≠ hx a b (y n) := fun n => by rw [hx_a K.H]; exact hx' n
  rcases h1 with ⟨k, h1⟩ | ⟨k, h1⟩ <;> rcases h2 with ⟨l, h2⟩ | ⟨l, h2⟩
  · by_cases h : k = l
    · subst h; exact hne (h1.trans h2.symm)
    · exact R.pp1 k l h x hx' h1 h2
  · exact R.pu1 k l x hx' h1 h2
  · exact R.pu1 l k (x * a) hxa h2 (by rw [K.H.aa]; exact h1)
  · by_cases h : k = l
    · subst h; exact hne (h1.trans h2.symm)
    · exact R.uu1 k l h x hx' h1 h2

variable [Finite G]

lemma pow_hx {u : G} {j j' : ℕ} (hj : j < orderOf (c * b)) (hj' : j' < orderOf (c * b))
    (h : hx a b (u * (c * b) ^ j) = hx a b (u * (c * b) ^ j')) : j = j' :=
  pow_inj hj hj' (same_sign K.H K.xb (by rw [p_pow K.H, p_pow K.H]) h
    (by rw [chi_pow K.xb K.xc, chi_pow K.xb K.xc]))

/-- The number of the hexagon of an element at a point. -/
lemma at_pt {u x : G} (h : (x : G ⧸ D) = u) : ∃ j < orderOf (c * b), hx a b x = hx a b (u * (c * b) ^ j) := by
  have m0 := K.hm
  obtain ⟨j, hj, rfl | rfl⟩ := mem_coset K.H h
  · exact ⟨j, hj, rfl⟩
  · rw [← pow_b K.H, hx_b K.H]
    rcases Nat.lt_or_ge (j + 1) (orderOf (c * b)) with h | h
    · exact ⟨j + 1, h, rfl⟩
    · refine ⟨0, by omega, ?_⟩
      rw [show j + 1 = orderOf (c * b) by omega, pow_orderOf_eq_one, pow_zero]

lemma hx_g (k : ZMod L) : hx a b (g k) = hx a b (y (k - 1)) := by
  have := (hx_curve K.H K.hG K.hL K.geo K.C K.hg (k - 1)).2
  rwa [sub_add_cancel] at this

omit [Finite G] in
lemma fr_hx {e e' : G} (h : hx a b e = hx a b e') (h' : Fr a b c g i neg e') : Fr a b c g i neg e :=
  fun x hx' => h' x (by rw [hx_iff K.H] at hx' ⊢; rw [hx', h])

/-- All hexagons that are neither on the curve nor switched are free. -/
lemma fr_of {e : G} (h1 : ¬ Cvx a b y e) (h2 : ¬ Swt a b c g i e) : Fr a b c g i neg e := by
  by_cases h : ∀ x ∈ hexagon a b e, ¬ OnC a b c D g i neg (x : G ⧸ D)
  · exact free_off K.H K.C h
  push Not at h
  obtain ⟨x, hx', h⟩ := h
  rw [hx_iff K.H] at hx'
  rcases h with ⟨k, h⟩ | ⟨k, hk, h⟩
  · obtain ⟨j, hj, h3⟩ := K.at_pt h
    rw [hx'] at h3
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pow_zero, mul_one, K.hx_g] at h3
      exact absurd ⟨_, h3⟩ h1
    rcases lt_trichotomy j (i k + 1) with h4 | rfl | h4
    · refine absurd ⟨⟨k, ⟨j - 1, by omega⟩⟩, ?_⟩ h2
      rw [h3, swe]; simp only; rw [Nat.sub_add_cancel h0]
    · rw [(hx_curve K.H K.hG K.hL K.geo K.C K.hg k).1] at h3
      exact absurd ⟨_, h3⟩ h1
    · exact K.fr_hx h3 (free_P K.H K.C K.xa K.xb K.xc h4 hj)
  · obtain ⟨j, hj, h3⟩ := K.at_pt h
    rw [hx'] at h3
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine absurd ⟨k, h3.trans ?_⟩ h1
      rw [pow_zero, mul_one, nxt, hx_a K.H, hx_b K.H, (hx_curve K.H K.hG K.hL K.geo K.C K.hg k).1]
    · exact K.fr_hx h3 (free_U K.H K.C K.xa K.xb K.xc hk h0 hj)

omit [Finite G] in
lemma fr_not_sw {e : G} (h : Fr a b c g i neg e) : ¬ Swt a b c g i e := by
  rintro ⟨q, hq⟩
  have h1 := h _ ((hx_iff K.H).2 hq.symm)
  rw [swe] at h1
  rw [col_c K.H K.C (Inner.inC K.H ⟨q.1, q.2.1 + 1, by omega, q.2.2, Or.inl rfl⟩)] at h1
  exact K.I.ac h1.symm

omit [Finite G] in
lemma fr_not_cvx {e : G} (h : Fr a b c g i neg e) : ¬ Cvx a b y e := by
  rintro ⟨k, hk⟩
  have h1 := h (g k * (c * b) ^ (i k + 1) * b) ((hx_iff K.H).2 (by
    rw [hx_b K.H, hk, (hx_curve K.H K.hG K.hL K.geo K.C K.hg k).1]))
  rw [pow_b K.H, col_c K.H K.C ⟨k, i k, le_rfl, Or.inr rfl⟩] at h1
  exact K.I.ac h1.symm

omit [Finite G] in
lemma inc_sw (q : Σ k, Fin (i k)) : Inc (a := a) (b := b) (y q.1 : G ⧸ D) (hx a b (swe b c g i q)) :=
  ⟨swe b c g i q, by rw [swe, p_pow K.H, K.hg], rfl⟩

lemma j_lt (q : Σ k, Fin (i k)) : q.2.1 + 1 < orderOf (c * b) := by
  have := K.C.turn q.1; have := q.2.2; omega

lemma sw_not_cvx (q : Σ k, Fin (i k)) : ¬ Cvx a b y (swe b c g i q) := by
  rintro ⟨n, hn⟩
  have h1 := K.inc_sw q
  have hj := K.j_lt q
  have := K.C.turn q.1
  have := q.2.2
  rw [hn] at h1
  rcases K.pts_cvx h1 with h | h | h
  · obtain rfl := K.geo.pinj _ _ h
    rw [← (hx_curve K.H K.hG K.hL K.geo K.C K.hg q.1).1] at hn
    have := K.pow_hx hj (by omega) hn
    omega
  · have h2 := K.geo.pinj _ _ h
    have h3 : hx a b (g q.1 * (c * b) ^ 0) = hx a b (y n) := by
      rw [pow_zero, mul_one, K.hx_g, h2, add_sub_cancel_right]
    have := K.pow_hx hj (by omega) (hn.trans h3.symm)
    omega
  · exact K.ring.pu0 _ _ h.symm

lemma sw_inj {q q' : Σ k, Fin (i k)} (h : hx a b (swe b c g i q) = hx a b (swe b c g i q')) : q = q' := by
  have h1 := K.inc_sw q
  rw [h] at h1
  have h2 := K.geo.pinj _ _ (K.ch_uniq (K.sw_not_cvx q') h1 (K.inc_sw q') (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩))
  obtain ⟨k, j, hj⟩ := q
  obtain ⟨k', j', hj'⟩ := q'
  obtain rfl : k = k' := h2
  have := K.pow_hx (K.j_lt _) (K.j_lt _) h
  simp only at this
  obtain rfl : j = j' := by omega
  rfl

/-- **A point off the curve is in at most one hexagon that is not free.** -/
lemma one_bad {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) {e e' : G} (h1 : Inc p (hx a b e))
    (h2 : Inc p (hx a b e')) (he : ¬ Fr a b c g i neg e) (he' : ¬ Fr a b c g i neg e') : hx a b e = hx a b e' := by
  have key : ∀ e, ¬ Fr a b c g i neg e → Cvx a b y e ∨ Swt a b c g i e := fun e h => by
    by_contra h'
    push Not at h'
    exact h (K.fr_of h'.1 h'.2)
  have hU : ∀ k, Inc p (hx a b (y k)) → p = (y k * b * a : G) := fun k h => by
    rcases K.pts_cvx h with rfl | rfl | h
    · exact absurd (K.on_y _) hp
    · exact absurd (K.on_y _) hp
    · exact h
  have mix : ∀ k q, Inc p (hx a b (y k)) → Inc p (hx a b (swe b c g i q)) → False := fun k q h h' => by
    have h3 := hU k h
    have h4 := K.ch_uniq (K.sw_not_cvx q) h' (K.inc_sw q) (Or.inr ⟨k, h3⟩) (Or.inl ⟨_, rfl⟩)
    exact hp (h4 ▸ K.on_y _)
  rcases key e he with ⟨k, h⟩ | ⟨q, h⟩ <;> rcases key e' he' with ⟨k', h'⟩ | ⟨q', h'⟩ <;>
    rw [h] at h1 ⊢ <;> rw [h'] at h2 ⊢
  · rw [K.ring.uu0 k k' ((hU _ h1).symm.trans (hU _ h2))]
  · exact (mix _ _ h1 h2).elim
  · exact (mix _ _ h2 h1).elim
  · by_cases hk : q.1 = q'.1
    · refine inc2 K.H K.hG (p := p) (q := y q.1) ?_ h1 (K.inc_sw q) h2 (hk ▸ K.inc_sw q')
      rintro rfl; exact hp (K.on_y _)
    · exfalso
      obtain ⟨x, e1, e2, e3⟩ := stp K.H (K.inc_sw q) h1 (by rintro rfl; exact hp (K.on_y _))
      obtain ⟨z, e4, e5, e6⟩ := stp K.H h2 (K.inc_sw q') (by rintro rfl; exact hp (K.on_y _))
      refine K.ring.pp2 q.1 q'.1 hk x z (fun n hn => K.sw_not_cvx q ⟨n, e2.symm.trans hn⟩)
        (fun n hn => K.sw_not_cvx q' ⟨n, e5.symm.trans hn⟩) ?_ e1 (e3.trans e4.symm) e6
      rw [e2, e5]
      intro h
      exact hk (by rw [K.sw_inj h])

/-! ### Neighbours on the curve -/

omit [Finite G] in
/-- **Lemma 1 (iv).** Two hexagons at `p`, not on the curve, that contain points `P_k`, `P_l`. -/
lemma two_P {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) {e e' : G} (he : ¬ Cvx a b y e) (he' : ¬ Cvx a b y e')
    (h1 : Inc p (hx a b e)) (h2 : Inc p (hx a b e')) {k l : ZMod L} (h3 : Inc (y k : G ⧸ D) (hx a b e))
    (h4 : Inc (y l : G ⧸ D) (hx a b e')) : k = l := by
  by_contra hk
  have n : ∀ k, (y k : G ⧸ D) ≠ p := by rintro k rfl; exact hp (K.on_y _)
  obtain ⟨x, e1, e2, e3⟩ := stp K.H h3 h1 (n _)
  obtain ⟨z, e4, e5, e6⟩ := stp K.H h2 h4 (n _).symm
  by_cases h : hx a b e = hx a b e'
  · rw [← h] at h4
    exact hk (K.geo.pinj _ _ (K.ch_uniq he h3 h4 (Or.inl ⟨_, rfl⟩) (Or.inl ⟨_, rfl⟩)))
  · exact K.ring.pp2 k l hk x z (fun n hn => he ⟨n, e2.symm.trans hn⟩)
        (fun n hn => he' ⟨n, e5.symm.trans hn⟩) (by rwa [e2, e5]) e1 (e3.trans e4.symm) e6

omit [Finite G] in
/-- **Lemma 1 (iv).** The same for `U_k`, `U_l`. -/
lemma two_U {p : G ⧸ D} (hp : ¬ Ch a b D y p) {e e' : G} (he : ¬ Cvx a b y e) (he' : ¬ Cvx a b y e')
    (h1 : Inc p (hx a b e)) (h2 : Inc p (hx a b e')) {k l : ZMod L} (hkl : k ≠ l)
    (h3 : Inc ((y k * b * a : G) : G ⧸ D) (hx a b e)) (h4 : Inc ((y l * b * a : G) : G ⧸ D) (hx a b e')) :
    ∃ t : ℤ, l = k + t ∧ (t = 2 ∨ t = -2 ∨ t = 3 ∨ t = -3) := by
  have n : ∀ k, ((y k * b * a : G) : G ⧸ D) ≠ p := by rintro k rfl; exact hp (Or.inr ⟨_, rfl⟩)
  have hee : hx a b e ≠ hx a b e' := fun h => by
    rw [← h] at h4
    exact hkl (K.ring.uu0 _ _ (K.ch_uniq he h3 h4 (Or.inr ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)))
  obtain ⟨t, h5, h6⟩ := K.geo.iso k l true true [Sum.inl ((y k * b * a : G) : G ⧸ D), Sum.inr (hx a b e),
    Sum.inl p, Sum.inr (hx a b e'), Sum.inl ((y l * b * a : G) : G ⧸ D)] (by simp) (by
      simp only [seg_cons, seg_nil]
      exact ⟨inc_u K.H _, h3, h1, h2, h4, inc_u K.H _⟩)
  simp only [ite_true, List.length_cons, List.length_nil] at h6
  -- neighbours
  have adj : ∀ k l e e', ¬ Cvx a b y e → ¬ Cvx a b y e' → hx a b e ≠ hx a b e' → Inc p (hx a b e) → Inc p (hx a b e') →
      Inc ((y k * b * a : G) : G ⧸ D) (hx a b e) → Inc ((y l * b * a : G) : G ⧸ D) (hx a b e') → l ≠ k + 1 := by
    rintro k l e e' he he' hee h1 h2 h3 h4 rfl
    refine inc4 K.H K.hG (n k) (n (k + 1)).symm (fun h => K.ring.pu0 _ _ h) (fun h => K.ring.pu0 _ _ h.symm)
      h3 h1 h2 h4 (inc_u K.H _) (K.inc_y _) (K.inc_y' k) (inc_u K.H _) hee ?_ ?_ ?_
    · exact fun h => he' ⟨_, h⟩
    · intro h
      have h1 := K.geo.hinj _ _ h
      have : Fact (1 < L) := ⟨by have := K.hL; omega⟩
      simp at h1
    · exact fun h => he ⟨_, h.symm⟩
  refine ⟨t, h5, ?_⟩
  have t0 : t ≠ 0 := by rintro rfl; exact hkl (by simpa using h5.symm)
  have t1 : t ≠ 1 := by rintro rfl; exact adj _ _ _ _ he he' hee h1 h2 h3 h4 (by simpa using h5)
  have t2 : t ≠ -1 := by
    rintro rfl
    exact adj _ _ _ _ he' he hee.symm h2 h1 h4 h3 (by rw [h5]; simp)
  omega

omit K [Finite G] in
/-- At most three indices with differences `±2`, `±3`. -/
lemma card_three (hL : 5 ≤ L) {S : Finset (ZMod L)}
    (h : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → ∃ t : ℤ, l = k + t ∧ (t = 2 ∨ t = -2 ∨ t = 3 ∨ t = -3)) : S.card ≤ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simp
  have no : ∀ k' : ZMod L, k + 2 ∈ S → k + 3 ∈ S → False := by
    intro _ h1 h2
    obtain ⟨t, h3, h4⟩ := h _ h1 _ h2 fun h => by
      have := int_zmod (L := L) (t := 1) (by push_cast; linear_combination -h) (by simp; omega)
      omega
    have := int_zmod (L := L) (t := t - 1) (by push_cast; linear_combination -h3) (by omega)
    omega
  have no' : k - 2 ∈ S → k - 3 ∈ S → False := by
    intro h1 h2
    obtain ⟨t, h3, h4⟩ := h _ h2 _ h1 fun h => by
      have := int_zmod (L := L) (t := 1) (by push_cast; linear_combination -h) (by simp; omega)
      omega
    have := int_zmod (L := L) (t := t - 1) (by push_cast; linear_combination -h3) (by omega)
    omega
  have sub : S ⊆ {k, (if k + 2 ∈ S then k + 2 else k + 3), (if k - 2 ∈ S then k - 2 else k - 3)} := by
    intro l hl
    by_cases hkl : k = l
    · simp [hkl]
    obtain ⟨t, h1, h2⟩ := h k hk l hl hkl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h2 with rfl | rfl | rfl | rfl
    · obtain rfl : l = k + 2 := by rw [h1]; push_cast; ring
      simp [hl]
    · obtain rfl : l = k - 2 := by rw [h1]; push_cast; ring
      simp [hl]
    · obtain rfl : l = k + 3 := by rw [h1]; push_cast; ring
      have : k + 2 ∉ S := fun h => no k h hl
      simp [this]
    · obtain rfl : l = k - 3 := by rw [h1]; push_cast; ring
      have : k - 2 ∉ S := fun h => no' h hl
      simp [this]
  exact (Finset.card_le_card sub).trans Finset.card_le_three

end Cu

end Sparse
