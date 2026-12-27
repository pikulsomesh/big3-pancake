import Reflection.Setup
import Reflection.MultiSplit

/-! Theorem B of `ODD_OVERLAP.md` for 4-chains when there is no 3-chain, first part: dirty points,
vertices and hexagons. This is `ShortChains.Bands`, `Special`, `Choice` for four points `P_k`. A
point is dirty if it is on the curve or in a component of at least two bands. -/

namespace OddShort.Four

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop} {l₀ : ZMod 4} {σ : Prop}

/-! ### The curve -/

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc B

lemma on3 (k : ZMod 4) : On a b D (g k : G ⧸ D) (hk a b c g i k) := (B.ch4 H xb xc).on k

lemma on3' (k : ZMod 4) : On a b D (g (k + 1) : G ⧸ D) (hk a b c g i k) := (B.ch4 H xb xc).on' k

lemma onP3 (k : ZMod 4) (j : ℕ) : On a b D (g k : G ⧸ D) (hx a b (g k * (c * b) ^ j)) :=
  ⟨_, rfl, p_pow H _ _⟩

lemma pne3 {k l : ZMod 4} (hkl : k ≠ l) : (g k : G ⧸ D) ≠ g l := fun h => hkl (B.inj _ _ h)

include T

lemma exP {k l : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1)
    (h : On a b D (g l : G ⧸ D) (hx a b (g k * (c * b) ^ j))) : l = k :=
  (B.ch4 H xb xc).off T (onP3 H xb xc B k j) (num_ne H xb xc B h0 hj hji).1
    (num_ne H xb xc B h0 hj hji).2 h

lemma third3 {k l : ZMod 4} (hn : neg k) : ((nxt a b c g i k : G) : G ⧸ D) ≠ g l :=
  third H xb xc T B hn

/-- Exploded hexagons are different. -/
lemma ex_inj {k k' : ZMod 4} {j j' : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (hj' : j' ≤ i k')
    (h : hx a b (g k * (c * b) ^ j) = hx a b (g k' * (c * b) ^ j')) : k = k' ∧ j = j' := by
  have t := B.turn k
  have h1 := onP3 H xb xc B k' j'
  rw [← h] at h1
  obtain rfl := exP H xb xc T B h0 (by omega) (by omega) h1
  exact ⟨rfl, hx_num H xb xc (by omega) (by omega) h⟩

omit T xb xc B in
/-- The hexagon of a cut edge: exploded, or on the chain at a third point. -/
lemma cut_hx {u : G} (h : Cut a b c g i neg u) :
    (∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b u = hx a b (g k * (c * b) ^ j)) ∨
      ∃ l, neg l ∧ u = nxt a b c g i l := by
  rcases h with ⟨k, j, h0, hj, rfl | rfl⟩ | h
  · exact Or.inl ⟨k, j, h0, hj, by rw [hx_a H, hx_b H]⟩
  · exact Or.inl ⟨k, j, h0, hj, by rw [hx_b H, hx_a H]⟩
  · exact Or.inr h

include xa

/-- A cut edge is given by its point and its hexagon. -/
lemma cut_same {u v : G} (hu : Cut a b c g i neg u) (hv : Cut a b c g i neg v)
    (hp : (u : G ⧸ D) = v) (h : hx a b u = hx a b v) : u = v := by
  have C := B.cv H xb xc T
  have s : ∀ {u}, Cut a b c g i neg u → χ u = 1 := by
    rintro u (⟨k, j, -, -, rfl | rfl⟩ | ⟨k, -, rfl⟩) <;> simp [nxt, xa, xb, xc, B.sign]
  rcases same H h hp with h1 | h1
  · exact h1.symm
  · have := s hv
    rw [h1, chi_b xb, s hu] at this
    exact absurd this (by decide)

end

/-! ### Bands -/

section
/-- A band at `P_k`: `p` and `q` are the two other points of an exploded hexagon. -/
def BK3 (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (k : ZMod 4)
    (p q : G ⧸ D) : Prop :=
  ∃ j s, 0 < j ∧ j ≤ i k ∧ p = (nb a b (g k * (c * b) ^ j) s : G) ∧
    q = (nb a b (g k * (c * b) ^ j) (!s) : G)

def Bd (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (p q : G ⧸ D) : Prop :=
  ∃ k, BK3 a b c D g i k p q

/-- **Dirty points**: the points of the curve, and the ends of the bands that touch a point of the
curve or another band. -/
def Dirty (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    (p : G ⧸ D) : Prop :=
  OnC a b c D g i neg p ∨ ∃ q, Bd a b c D g i p q ∧ (OnC a b c D g i neg q ∨
    ∃ r, (Bd a b c D g i p r ∧ r ≠ q) ∨ (Bd a b c D g i q r ∧ r ≠ p))

/-- A point together with the other ends of its bands. -/
def cl (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (p : G ⧸ D) : Set (G ⧸ D) :=
  {q | q = p ∨ Bd a b c D g i p q}

lemma BK3.symm {k : ZMod 4} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) : BK3 a b c D g i k q p := by
  obtain ⟨j, s, h0, hj, h1, h2⟩ := h
  exact ⟨j, !s, h0, hj, h2, by rw [Bool.not_not]; exact h1⟩

lemma Bd.symm {p q : G ⧸ D} (h : Bd a b c D g i p q) : Bd a b c D g i q p :=
  h.imp fun _ h => h.symm

lemma clean_iff {p : G ⧸ D} : ¬ Dirty a b c D g i neg p ↔ ¬ OnC a b c D g i neg p ∧
    ∀ q, Bd a b c D g i p q → ¬ OnC a b c D g i neg q ∧ (∀ r, Bd a b c D g i p r → r = q) ∧
      ∀ r, Bd a b c D g i q r → r = p := by
  unfold Dirty
  constructor
  · intro h
    push Not at h
    exact ⟨h.1, fun q hq => ⟨(h.2 q hq).1, fun r => ((h.2 q hq).2 r).1, fun r => ((h.2 q hq).2 r).2⟩⟩
  · rintro ⟨h1, h2⟩ (h | ⟨q, hq, h | ⟨r, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩⟩)
    · exact h1 h
    · exact (h2 q hq).1 h
    · exact h4 ((h2 q hq).2.1 r h3)
    · exact h4 ((h2 q hq).2.2 r h3)

lemma clean_band {p q : G ⧸ D} (h : Bd a b c D g i p q) (hp : ¬ Dirty a b c D g i neg p) :
    ¬ Dirty a b c D g i neg q := by
  rw [clean_iff] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4, h5⟩ := h2 q h
  refine ⟨h3, fun r hr => ?_⟩
  obtain rfl := h5 r hr
  exact ⟨h1, h5, h4⟩

lemma dirty_band {p q : G ⧸ D} (h : Bd a b c D g i p q) :
    Dirty a b c D g i neg p ↔ Dirty a b c D g i neg q :=
  not_iff_not.1 ⟨clean_band h, clean_band h.symm⟩

lemma cl_band {p q : G ⧸ D} (h : Bd a b c D g i p q) (hp : ¬ Dirty a b c D g i neg p) :
    cl a b c D g i p = cl a b c D g i q := by
  obtain ⟨h1, h2⟩ := clean_iff.1 hp
  obtain ⟨h3, h4, h5⟩ := h2 q h
  ext x
  constructor
  · rintro (rfl | h6)
    · exact Or.inr h.symm
    · exact Or.inl (h4 x h6)
  · rintro (rfl | h6)
    · exact Or.inr h
    · exact Or.inl (h5 x h6)

lemma cl_eq {p q : G ⧸ D} (h : cl a b c D g i p = cl a b c D g i q) :
    q = p ∨ Bd a b c D g i p q := by
  have : q ∈ cl a b c D g i q := Or.inl rfl
  rwa [← h] at this

variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc T B

lemma BK3.notP {k : ZMod 4} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) (l : ZMod 4) : p ≠ g l := by
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact (B.cv H xb xc T).nbP k j h0 hj s l

lemma BK3.nbr {k : ZMod 4} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) : Nb a D (g k : G ⧸ D) p := by
  have h1 := BK3.notP H xb xc T B h k
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact nb_of_on H h1.symm (onP3 H xb xc B k j) (On.nb H _ _)

lemma BK3.uniq {k : ZMod 4} {p q q' : G ⧸ D} (h : BK3 a b c D g i k p q)
    (h' : BK3 a b c D g i k p q') : q = q' := by
  have h1 := BK3.notP H xb xc T B h k
  obtain ⟨j, s, h0, hj, e1, e2⟩ := h
  obtain ⟨j', s', h0', hj', e1', e2'⟩ := h'
  have h3 := T.two h1 (by rw [e1]; exact On.nb H _ _) (onP3 H xb xc B k j)
    (by rw [e1']; exact On.nb H _ _) (onP3 H xb xc B k j')
  obtain ⟨-, rfl⟩ := ex_inj H xb xc T B h0 hj hj' h3
  rw [e1] at e1'
  have : s = s' := by
    by_contra hs
    have : s' = !s := by cases s <;> cases s' <;> simp_all
    rw [this] at e1'
    exact nb_ne' H _ _ e1'
  subst this
  rw [e2, e2']

lemma Bd.ne {p q : G ⧸ D} (h : Bd a b c D g i p q) : p ≠ q := by
  obtain ⟨k, j, s, h0, hj, rfl, rfl⟩ := h
  exact nb_ne' H _ s

omit xb xc T B in
/-- A cut edge off the curve is a cut edge of a band. -/
lemma cut_bd {v : G} (hv : Cut a b c g i neg v) (ho : ¬ OnC a b c D g i neg (v : G ⧸ D)) :
    ∃ k j s, 0 < j ∧ j ≤ i k ∧ (v : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) ∧
      hx a b v = hx a b (g k * (c * b) ^ j) := by
  rcases hv with ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · exact ⟨k, j, true, h0, hj, rfl, by rw [hx_a H, hx_b H]⟩
  · exact ⟨k, j, false, h0, hj, H.pb _, by rw [hx_b H, hx_a H]⟩
  · exact absurd (Or.inr ⟨k, hk, rfl⟩) ho

include xa

/-- A clean point has at most one cut edge. -/
lemma clean_cut {u v : G} (hu : Cut a b c g i neg u) (hv : Cut a b c g i neg v)
    (hp : (u : G ⧸ D) = v) (hc : ¬ Dirty a b c D g i neg (u : G ⧸ D)) : u = v := by
  obtain ⟨h1, h2⟩ := clean_iff.1 hc
  obtain ⟨k, j, s, h0, hj, e1, e2⟩ := cut_bd H hu h1
  obtain ⟨k', j', s', h0', hj', e1', e2'⟩ := cut_bd H hv (by rw [← hp]; exact h1)
  refine cut_same H xa xb xc T B hu hv hp ?_
  have b1 : Bd a b c D g i (u : G ⧸ D) (nb a b (g k * (c * b) ^ j) (!s) : G) :=
    ⟨k, j, s, h0, hj, e1, rfl⟩
  have b2 : Bd a b c D g i (u : G ⧸ D) (nb a b (g k' * (c * b) ^ j') (!s') : G) :=
    ⟨k', j', s', h0', hj', hp.trans e1', rfl⟩
  have h3 := (h2 _ b1).2.1 _ b2
  rw [e2, e2']
  refine T.two (Bd.ne H xb xc T B b1) (by rw [e1]; exact On.nb H _ _) (On.nb H _ _)
    (by rw [hp, e1']; exact On.nb H _ _) (by rw [← h3]; exact On.nb H _ _)

variable [Finite G]
include I

/-! ### Cycles through clean points -/

lemma full_clean {x y : G} (hc : ¬ Dirty a b c D g i neg (x : G ⧸ D)) (h : (y : G ⧸ D) = x) :
    Re a b c g i neg x y := by
  have C := B.cv H xb xc T
  by_cases h1 : ∃ u, Cut a b c g i neg u ∧ (u : G ⧸ D) = x
  · obtain ⟨u, hu, hux⟩ := h1
    have h2 : ∀ v, Cut a b c g i neg v → (v : G ⧸ D) = u → v = u := fun v hv hvu =>
      clean_cut H xa xb xc T B hv hu hvu (by rw [hvu, hux]; exact hc)
    exact (full_cut H I xa xb xc C hu h2 hux.symm).symm.trans
      (full_cut H I xa xb xc C hu h2 (h.trans hux.symm))
  · push Not at h1
    exact full_heal H I xa xb xc C (fun k hk => hc (Or.inl (Or.inl ⟨k, hk⟩)))
      (fun v hv hvx => absurd hvx (h1 v hv)) h

lemma reach_band {x y : G} (hc : ¬ Dirty a b c D g i neg (x : G ⧸ D))
    (h : Bd a b c D g i (x : G ⧸ D) (y : G ⧸ D)) : Re a b c g i neg x y := by
  have hc' := clean_band h hc
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
  obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (B.cv H xb xc T) h0 hj
  have e1 := full_clean H I xa xb xc T B hc h1.symm
  have e2 := full_clean H I xa xb xc T B hc' h2.symm
  cases s
  · exact (e1.trans b1).trans e2.symm
  · exact (e1.trans b1.symm).trans e2.symm

lemma reach_cl {x y : G} (hc : ¬ Dirty a b c D g i neg (x : G ⧸ D))
    (h : cl a b c D g i (x : G ⧸ D) = cl a b c D g i (y : G ⧸ D)) : Re a b c g i neg x y := by
  rcases cl_eq h with h | h
  · exact full_clean H I xa xb xc T B hc h
  · exact reach_band H I xa xb xc T B hc h

/-! ### Cycles through dirty points -/

/-- From an element of a point with a cut edge one comes to an end of a cut edge. -/
lemma to_cut {u x : G} (hu : Cut a b c g i neg u) (hx' : (x : G ⧸ D) = u) :
    ∃ v, Cut a b c g i neg v ∧ (v : G ⧸ D) = u ∧ (Re a b c g i neg x v ∨ Re a b c g i neg x (v * b)) := by
  have C := B.cv H xb xc T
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

/-- Along the curve one comes to a third point. -/
lemma to_U (hn : ∃ l, neg l) (k : ZMod 4) :
    ∃ l, neg l ∧ Re a b c g i neg (g k) (nxt a b c g i l) := by
  obtain ⟨l, hl⟩ := hn
  exact ⟨l, hl, (P_reach H I xa xb xc T B k l).trans (to_nxt H I xa xb xc (B.cv H xb xc T) l)⟩

/-- **The two ends of each cut edge are on one cycle.** -/
lemma heal4 {v : G} (hv : Cut a b c g i neg v) : Re a b c g i neg v (v * b) := by
  by_cases h : OnC a b c D g i neg (v : G ⧸ D)
  · rcases h with ⟨k, h⟩ | ⟨k, hn, h⟩
    · exact absurd h (Cut.not_P H (B.cv H xb xc T) hv k)
    · exact (full_U H I xa xb xc T B hn h).symm.trans
        (full_U H I xa xb xc T B hn ((H.pb v).trans h))
  · exact heal H I xa xb xc T B hv h

lemma full4 {x y : G} (hP : ∀ k, (x : G ⧸ D) ≠ g k) (h : (y : G ⧸ D) = x) :
    Re a b c g i neg x y :=
  full_heal H I xa xb xc (B.cv H xb xc T) hP (fun _ hv _ => heal4 H I xa xb xc T B hv) h

end

/-! ### Vertices -/

/-- The cycle of an element in the 2-factor. -/
abbrev Cyl (a b c : G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop) : Type u :=
  (fac a b c (col0 a b c g i neg)).ConnectedComponent

noncomputable abbrev cyl (a b c : G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop) (x : G) :
    Cyl a b c g i neg := (fac a b c (col0 a b c g i neg)).connectedComponentMk x

/-- `x` is at a point `P_k`, on the cycle that is split (the one of `U_{l₀}`); `σ` says whether a
cycle is split at all. -/
noncomputable def spl (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (l₀ : ZMod 4) (σ : Prop) (x : G) : Bool :=
  decide (σ ∧ Re a b c g i neg x (nxt a b c g i l₀) ∧ ∃ k, (x : G ⧸ D) = g k)

lemma spl_true {x : G} : spl a b c D g i neg l₀ σ x = true ↔
    σ ∧ Re a b c g i neg x (nxt a b c g i l₀) ∧ ∃ k, (x : G ⧸ D) = g k := by
  unfold spl; exact decide_eq_true_iff

lemma spl_false {x : G} : spl a b c D g i neg l₀ σ x = false ↔
    ¬ (σ ∧ Re a b c g i neg x (nxt a b c g i l₀) ∧ ∃ k, (x : G ⧸ D) = g k) := by
  unfold spl; exact decide_eq_false_iff_not

/-- The special vertices. -/
abbrev Sp (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    (l₀ : ZMod 4) (σ : Prop) : Type u :=
  {z : Cyl a b c g i neg × Bool // ∃ x, Dirty a b c D g i neg (rep a b c D g i x) ∧
    z = (cyl a b c g i neg x, spl a b c D g i neg l₀ σ x)}

/-- The other vertices: clean points and clean pairs, as sets of points. -/
abbrev Cl (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop) :
    Type u := {A : Set (G ⧸ D) // ∃ p, ¬ Dirty a b c D g i neg p ∧ A = cl a b c D g i p}

/-- The vertices. -/
abbrev Vt (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    (l₀ : ZMod 4) (σ : Prop) : Type u := Cl a b c D g i neg ⊕ Sp a b c D g i neg l₀ σ

/-- The vertex of an element. -/
noncomputable def vt (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (l₀ : ZMod 4) (σ : Prop) (x : G) : Vt a b c D g i neg l₀ σ :=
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
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc T B

lemma not_inner {x : G} (h : ∀ k, (x : G ⧸ D) ≠ g k) : ¬ Inner b c g i x := fun h' => by
  obtain ⟨l, hl⟩ := InC.on H (B.cv H xb xc T) (Inner.inC H h')
  exact h l hl

lemma dirtyP (k : ZMod 4) : Dirty a b c D g i neg (g k : G ⧸ D) := Or.inl (Or.inl ⟨k, rfl⟩)

lemma dirtyU {k : ZMod 4} (h : neg k) : Dirty a b c D g i neg ((nxt a b c g i k : G) : G ⧸ D) :=
  Or.inl (Or.inr ⟨k, h, rfl⟩)

/-- An element of an exploded hexagon belongs to an end of its band. -/
lemma rep_hex {x : G} {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hx' : hx a b x = hx a b (g k * (c * b) ^ j)) :
    ∃ s, rep a b c D g i x = (nb a b (g k * (c * b) ^ j) s : G) := by
  rcases hx_pts H hx' with h | ⟨s, h⟩
  · rw [rep_inner ⟨k, j, h0, hj, h⟩]
    rcases h with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · refine ⟨s, ?_⟩
    rw [rep_not (not_inner H xb xc T B fun l => ?_), h]
    rw [h]; exact (B.cv H xb xc T).nbP k j h0 hj s l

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
  · exact Or.inl (Or.inl (InC.on H (B.cv H xb xc T) h))
  · obtain ⟨u, hu, h2, h3⟩ := InB.pt H (B.cv H xb xc T) h
    have h4 : hx a b x = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
    rcases cut_hx H hu with ⟨k, j, h0, hj, h5⟩ | ⟨k, h5, rfl⟩
    · exact absurd (h4.trans h5) (hx' k j h0 hj)
    · exact Or.inl (Or.inr ⟨k, h5, h2⟩)

/-- Two elements belong to the same clean point or pair, or both to dirty points. -/
def SameV (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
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

lemma sameV_hex {x y : G} {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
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
  have C := B.cv H xb xc T
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with hs | hs | hs
  · rw [hs] at h1 h2 ⊢
    have h3 : InC b c g i x ∨ InB a b c g i neg x := by
      by_contra h3
      push Not at h3
      exact h1 (ShortChains.col_a h3.1 h3.2).symm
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
  · refine ⟨x * a, ?_, (rep_inner h).symm, step_a H I (B.cv H xb xc T) (Or.inl (Inner.inC H h))⟩
    obtain ⟨k, j, h0, hj, h1⟩ := h
    refine not_inner H xb xc T B fun l => ?_
    rcases h1 with rfl | rfl
    exacts [(B.cv H xb xc T).nbP k j h0 hj false l, (B.cv H xb xc T).nbP k j h0 hj true l]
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
      ((y3.trans (full_P H I xa xb xc (B.cv H xb xc T) hk y1).symm).trans h1)⟩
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

/-! ### Few dirty points -/

/-- The other end of the band at `P_k`. -/
noncomputable def oth (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (k : ZMod 4)
    (p : G ⧸ D) : G ⧸ D := if h : ∃ q, BK3 a b c D g i k p q then h.choose else p

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc B T

lemma oth_eq {k : ZMod 4} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) : oth a b c D g i k p = q := by
  have h1 : ∃ q, BK3 a b c D g i k p q := ⟨q, h⟩
  unfold oth
  rw [dite_eq_left h1]
  exact BK3.uniq H xb xc T B h1.choose_spec h

variable [Finite G]

theorem card_dirty {J : ℕ} (hJ : Common a D J) :
    {p | Dirty a b c D g i neg p}.ncard ≤ 80 * J + 40 := by
  let X : Set (G ⧸ D) := {p | OnC a b c D g i neg p} ∪
    ⋃ t : ZMod 4 × ZMod 4, {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r}
  have hX : X.ncard ≤ 8 + 16 * J := by
    have h1 := Set.ncard_union_le {p | OnC a b c D g i neg p}
      (⋃ t : ZMod 4 × ZMod 4, {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r})
    have h2 := card_onC (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h3 := ncard_iUnion_le' (n := J) (s := fun t : ZMod 4 × ZMod 4 =>
        {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r}) fun t => by
      by_cases ht : t.1 = t.2
      · have : {r | t.1 ≠ t.2 ∧ Nb a D (g t.1 : G ⧸ D) r ∧ Nb a D (g t.2 : G ⧸ D) r} = ∅ :=
          Set.eq_empty_of_forall_notMem fun r hr => hr.1 ht
        rw [this, Set.ncard_empty]; exact Nat.zero_le _
      · exact (Set.ncard_le_ncard (fun r hr => hr.2) (Set.toFinite _)).trans
          (hJ _ _ (pne3 H xb xc B ht))
    rw [Fintype.card_prod, ZMod.card] at h3
    exact h1.trans (by omega)
  have two : ∀ {p q r}, Bd a b c D g i p q → Bd a b c D g i p r → r ≠ q → p ∈ X := by
    rintro p q r ⟨k, h1⟩ ⟨k', h2⟩ hne
    refine Or.inr (Set.mem_iUnion.2 ⟨(k, k'), fun hk => ?_, BK3.nbr H xb xc T B h1,
      BK3.nbr H xb xc T B h2⟩)
    simp only at hk
    subst hk
    exact hne (BK3.uniq H xb xc T B h2 h1)
  have h : {p | Dirty a b c D g i neg p} ⊆ X ∪ ⋃ k, oth a b c D g i k '' X := by
    have other : ∀ {p q}, Bd a b c D g i p q → q ∈ X → p ∈ ⋃ k, oth a b c D g i k '' X := by
      rintro p q ⟨k, h1⟩ h2
      exact Set.mem_iUnion.2 ⟨k, q, h2, oth_eq H xb xc T B h1.symm⟩
    rintro p (h | ⟨q, hq, h | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (other hq (Or.inl h))
    · exact Or.inl (two hq h1 h2)
    · exact Or.inr (other hq (two hq.symm h1 h2))
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le X (⋃ k, oth a b c D g i k '' X)
  have h3 := ncard_iUnion_le' (s := fun k => oth a b c D g i k '' X)
    fun k => (Set.ncard_image_le (Set.toFinite _) : (oth a b c D g i k '' X).ncard ≤ X.ncard)
  rw [ZMod.card] at h3
  omega

end

/-- A **free** point: off the curve and in no band. -/
def Fr (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    (p : G ⧸ D) : Prop := ¬ OnC a b c D g i neg p ∧ ∀ q, ¬ Bd a b c D g i p q

lemma Fr.clean {p : G ⧸ D} (h : Fr a b c D g i neg p) : ¬ Dirty a b c D g i neg p :=
  clean_iff.2 ⟨h.1, fun q hq => absurd hq (h.2 q)⟩

lemma Fr.cl {p q : G ⧸ D} (h : Fr a b c D g i neg p) :
    q ∈ cl a b c D g i p ↔ q = p :=
  ⟨fun h1 => h1.resolve_right (h.2 q), Or.inl⟩

lemma cl_fr {p q : G ⧸ D} (h : Fr a b c D g i neg q)
    (h' : cl a b c D g i p = cl a b c D g i q) : p = q := by
  have : p ∈ Four.cl a b c D g i p := Or.inl rfl
  rw [h'] at this
  exact h.cl.1 this

lemma bool_ne {s s' : Bool} (h : ¬ s = s') : s' = !s := by revert s s'; decide

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H

lemma on_nb {e : G} {p : G ⧸ D} (hp : On a b D p (hx a b e)) (hne : p ≠ e) :
    ∃ s, p = (nb a b e s : G) := by
  obtain ⟨y, h1, rfl⟩ := hp
  rcases hx_pts H h1 with (h | h) | h
  · exact absurd (by rw [h]) hne
  · exact absurd (by rw [h, H.pb]) hne
  · exact h

variable [Finite G]
include xb xc B T

/-- One of the hexagons with numbers in `N` at the point of `u` has two free points outside `Y`. -/
lemma pick {J : ℕ} (hJ : Common a D J) {u : G} {N : Finset ℕ} (hlt : ∀ j ∈ N, j < orderOf (c * b))
    (hex : ∀ j ∈ N, ∀ k j', 0 < j' → j' ≤ i k →
      hx a b (u * (c * b) ^ j) ≠ hx a b (g k * (c * b) ^ j'))
    (Y : Set (G ⧸ D)) (hN : 8 + Y.ncard + 4 * J < N.card) :
    ∃ j ∈ N, (∀ x ∈ hexagon a b (u * (c * b) ^ j), col0 a b c g i neg x = a) ∧
      ∀ s, Fr a b c D g i neg (nb a b (u * (c * b) ^ j) s : G) ∧
        ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∉ Y := by
  let X : Set (G ⧸ D) := ({p | OnC a b c D g i neg p} ∪ Y) ∪
    ⋃ l, {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q}
  have hX : X.ncard ≤ 8 + Y.ncard + 4 * J := by
    have h1 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪ Y)
      (⋃ l, {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q})
    have h2 := Set.ncard_union_le {p | OnC a b c D g i neg p} Y
    have h3 := card_onC (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h4 := ncard_iUnion_le' (n := J)
      (s := fun l => {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q})
      fun l => by
        by_cases h : (g l : G ⧸ D) = u
        · have : {q | (g l : G ⧸ D) ≠ u ∧ Nb a D (g l : G ⧸ D) q ∧ Nb a D (u : G ⧸ D) q} = ∅ :=
            Set.eq_empty_of_forall_notMem fun q hq => hq.1 h
          rw [this, Set.ncard_empty]; exact Nat.zero_le _
        · exact (Set.ncard_le_ncard (fun q hq => hq.2) (Set.toFinite _)).trans (hJ _ _ h)
    rw [ZMod.card] at h4
    exact h1.trans (by omega)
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
    refine hcon ⟨j, hj, untouched H B (fun k h => ?_) (hex j hj), fun s =>
      ⟨⟨fun h => ht s (Or.inl (Or.inl h)), ?_⟩, fun h => ht s (Or.inl (Or.inr h))⟩⟩
    · -- a hexagon of the chain has another point of the curve
      have key : ∀ k', On a b D (g k' : G ⧸ D) (hx a b (u * (c * b) ^ j)) →
          (g k' : G ⧸ D) = u := by
        intro k' h1
        by_contra h2
        obtain ⟨s, hs⟩ := on_nb H h1 (by rw [p_pow H]; exact h2)
        exact ht s (Or.inl (Or.inl (Or.inl ⟨k', hs.symm⟩)))
      have h1 := key k (by rw [h]; exact on3 H xb xc B k)
      have h2 := key (k + 1) (by rw [h]; exact on3' H xb xc B k)
      exact pne3 H xb xc B (s1 k).1 (h2.trans h1.symm)
    · rintro q ⟨k, hq⟩
      by_cases hk : (g k : G ⧸ D) = u
      · obtain ⟨j', s', h0', hj', h1, -⟩ := hq
        refine hex j hj k j' h0' hj' (T.two (hne j s) (hou j) (hon j s) ?_ ?_)
        · rw [← hk]; exact onP3 H xb xc B k j'
        · rw [h1]; exact On.nb H _ _
      · exact ht s (Or.inr (Set.mem_iUnion.2 ⟨k, hk, BK3.nbr H xb xc T B hq,
          nb_of_on H (hne _ s) (hou _) (hon _ s)⟩))
  choose s hs using hbad
  have hinj : Function.Injective fun t : N => (⟨_, hs t⟩ : X) := by
    intro t t' h
    have h1 : ((nb a b (u * (c * b) ^ t.1) (s t) : G) : G ⧸ D) =
      (nb a b (u * (c * b) ^ t'.1) (s t') : G) := Subtype.ext_iff.1 h
    have h2 := T.two (hne t.1 (s t)) (hou _) (hon _ _) (hou t'.1) (by rw [h1]; exact hon _ _)
    exact Subtype.ext (hx_num H xb xc (hlt _ t.2) (hlt _ t'.2) h2)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at h1
  omega

end

/-! ### Hexagons -/

/-- What the hexagon `x` has to satisfy for the special vertex `z`: the two other points are
clean. -/
structure Hx (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    (l₀ : ZMod 4) (σ : Prop) (z : Sp a b c D g i neg l₀ σ) (x : G) : Prop where
  val : vt a b c D g i neg l₀ σ x = Sum.inr z
  free : ∀ y ∈ hexagon a b x, col0 a b c g i neg y = a
  atP : ∀ k, (x : G ⧸ D) = g k → z.1.2 = true ∨ ¬ σ
  cln : ∀ s, ¬ Dirty a b c D g i neg (nb a b x s : G)

/-- The hexagons of the special vertices: their other points belong to different vertices. The
points are free, except possibly for the vertex that is split off. -/
structure Chx (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop)
    (l₀ : ZMod 4) (σ : Prop) (f : Sp a b c D g i neg l₀ σ → G) : Prop where
  ho : ∀ z, Hx a b c D g i neg l₀ σ z (f z)
  inj : ∀ {z z' s s'}, cl a b c D g i (nb a b (f z) s : G) = cl a b c D g i (nb a b (f z') s' : G) →
    z = z' ∧ s = s'
  fr : ∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = false → ∀ s, Fr a b c D g i neg (nb a b (f z) s : G)

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc T B

/-- The other points of an untouched hexagon at `P_k` are clean, because there is no closed chain of
3 hexagons. -/
lemma clean_P {k : ZMod 4} {j : ℕ} (h0 : i k + 1 < j) (hj : j < orderOf (c * b)) (s : Bool) :
    ¬ Dirty a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) := by
  have C4 := B.ch4 H xb xc
  obtain ⟨n1, n2⟩ := num_ne H xb xc B (k := k) (j := j) (by omega) hj (by omega)
  have n3 := (free_P H xb xc T B h0 hj).2
  set p : G ⧸ D := ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) with hp
  have hpe : On a b D p (hx a b (g k * (c * b) ^ j)) := On.nb H _ _
  have ho : ¬ OnC a b c D g i neg p := nb_off H xb xc T B (by omega) hj (by omega) s
  have hpP : ∀ l, p ≠ g l := fun l h => ho (Or.inl ⟨l, h⟩)
  have op : ∀ {l q}, BK3 a b c D g i l p q → l = k + 2 := by
    rintro l q ⟨j', s', h0', hj', e1, -⟩
    rcases C4.bands T hpP (onP3 H xb xc B k j) n1 n2 hpe (onP3 H xb xc B l j')
      (by rw [e1]; exact On.nb H _ _) with ⟨rfl, h⟩ | h
    · exact absurd h (n3 l j' h0' hj')
    · exact h
  refine clean_iff.2 ⟨ho, fun q hq => ?_⟩
  have hqo : ¬ OnC a b c D g i neg q := Bnd.off H xb xc T B (Bd.symm hq)
  have hqP : ∀ l, q ≠ g l := fun l h => hqo (Or.inl ⟨l, h⟩)
  have hpq := Bd.ne H xb xc T B hq
  refine ⟨hqo, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨l, hq⟩ := hq
    obtain ⟨l', hr⟩ := hr
    obtain rfl := op hq
    obtain rfl := op hr
    exact BK3.uniq H xb xc T B hr hq
  · obtain ⟨l, hq⟩ := hq
    obtain ⟨l', hr⟩ := hr
    obtain rfl := op hq
    by_cases hl : l' = k + 2
    · subst hl
      exact BK3.uniq H xb xc T B hr hq.symm
    exfalso
    obtain ⟨j₁, s₁, h1, hj₁, e1, e2⟩ := hq
    obtain ⟨j₂, s₂, h2, hj₂, e1', -⟩ := hr
    obtain ⟨m1, m2⟩ := band_num H xb xc T B h1 hj₁
    have q1 : On a b D q (hx a b (g (k + 2) * (c * b) ^ j₁)) := by rw [e2]; exact On.nb H _ _
    have q2 : On a b D q (hx a b (g l' * (c * b) ^ j₂)) := by rw [e1']; exact On.nb H _ _
    rcases C4.bands T hqP (onP3 H xb xc B (k + 2) j₁) m1 m2 q1 (onP3 H xb xc B l' j₂) q2 with
      ⟨h, -⟩ | h
    · exact hl h
    · obtain rfl : l' = k := by rw [h, add_assoc]; exact add_eq_left.2 (by decide)
      have h3 := T.tri hpq (hqP l') (hpP l').symm (by rw [e1]; exact On.nb H _ _) q1 q2
        (onP3 H xb xc B l' j₂) (onP3 H xb xc B l' j) hpe
      exact hl (ex_inj H xb xc T B h1 hj₁ hj₂ h3).1.symm

lemma card_cl [Finite G] (p : G ⧸ D) : (cl a b c D g i p).ncard ≤ 5 := by
  have h : cl a b c D g i p ⊆ insert p (Set.range fun k => oth a b c D g i k p) := by
    rintro q (rfl | ⟨k, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k, oth_eq H xb xc T B h⟩
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_insert_le p (Set.range fun k => oth a b c D g i k p)
  have h3 := ncard_range_le fun k => oth a b c D g i k p
  rw [ZMod.card] at h3
  omega

variable [Finite G]
include I xa

/-- **The hexagon of the split vertex.** -/
lemma exists_split {k : ZMod 4} (hk : i k + 3 ≤ orderOf (c * b))
    (z : Sp a b c D g i neg l₀ σ) (hz : z.1.2 = true) :
    ∃ x, Hx a b c D g i neg l₀ σ z x ∧
      cl a b c D g i (nb a b x false : G) ≠ cl a b c D g i (nb a b x true : G) := by
  obtain ⟨⟨C₀, β⟩, y, hx1, hx2⟩ := z
  have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst hx2
  have hβ : β = spl a b c D g i neg l₀ σ y := congrArg Prod.snd hx2
  simp only at hz
  subst hz
  subst hC₀
  have C := B.cv H xb xc T
  have h1 := spl_true.1 hβ.symm
  have hj : i k + 2 < orderOf (c * b) := by omega
  have cP := fun s => clean_P H xb xc T B (k := k) (j := i k + 2) (by omega) hj s
  obtain ⟨f1, f2⟩ := free_P H xb xc T B (k := k) (j := i k + 2) (by omega) hj
  have hI : ¬ Inner b c g i (g k * (c * b) ^ (i k + 2)) := by
    rintro ⟨k', j', h0', hj', h⟩
    refine f2 k' j' h0' hj' ?_
    rcases h with h | h <;> rw [h]
    rw [hx_b H]
  have hr : Re a b c g i neg (g k * (c * b) ^ (i k + 2)) (nxt a b c g i l₀) :=
    ((full_P H I xa xb xc C (p_pow H _ _) hI).symm.trans (P_reach H I xa xb xc T B k l₀)).trans
      (to_nxt H I xa xb xc C l₀)
  refine ⟨_, ⟨inr_vt ?_ ?_, untouched H B f1 f2, fun _ _ => Or.inl rfl, cP⟩, fun h => ?_⟩
  · rw [rep_not hI, p_pow H]; exact dirtyP H xb xc T B k
  · refine Prod.ext (SimpleGraph.ConnectedComponent.sound (h1.2.1.trans hr.symm)) ?_
    exact (spl_true.2 ⟨h1.1, hr, k, p_pow H _ _⟩).symm
  · rcases cl_eq h with h | h
    · exact nb_ne' H _ false h.symm
    · exact sep H xb xc T B f2 (nb_ne' H _ false) (On.nb H _ _) (On.nb H _ _) (.rel _ _ h)

/-- **The hexagons of the other special vertices.** -/
lemma exists_far {J : ℕ} (hJ : Common a D J) (hn : neg l₀)
    (z : Sp a b c D g i neg l₀ σ) (hz : z.1.2 = false) (Y : Set (G ⧸ D))
    (hm : 8 + Y.ncard + 4 * J + 4 < orderOf (c * b)) :
    ∃ x, (Hx a b c D g i neg l₀ σ z x ∧ ∀ s, Fr a b c D g i neg (nb a b x s : G)) ∧
      ∀ s, ((nb a b x s : G) : G ⧸ D) ∉ Y := by
  have C := B.cv H xb xc T
  obtain ⟨⟨C₀, β⟩, y, hx1, hx2⟩ := z
  have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst hx2
  simp only at hz
  subst hz
  subst hC₀
  obtain ⟨v, hv, hvd, hvx⟩ := dirty_cut H I xa xb xc T B ⟨l₀, hn⟩ hx1
  have hyv : Re a b c g i neg y v :=
    hvx.elim id fun h => h.trans (heal4 H I xa xb xc T B hv).symm
  have nP := fun k => Cut.not_P H C hv k
  -- the numbers of the exploded hexagons at the point of `v`
  let E : Finset ℕ := (Finset.range (orderOf (c * b))).filter fun j =>
    ∃ k j', 0 < j' ∧ j' ≤ i k ∧ hx a b (v * (c * b) ^ j) = hx a b (g k * (c * b) ^ j')
  have hEc : E.card ≤ 4 := by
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
      have h4 := T.two (nP (k j)) o1 (by rw [h2]; exact onP3 H xb xc B _ _) o2
        (by rw [h3]; exact onP3 H xb xc B _ _)
      exact Subtype.ext (hx_num H xb xc (Finset.mem_range.1 (Finset.mem_filter.1 j.2).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 j₂.2).1) h4)
    have := Fintype.card_le_of_injective k hinj
    rwa [Fintype.card_coe, ZMod.card] at this
  have hNc : orderOf (c * b) ≤ (Finset.range (orderOf (c * b)) \ E).card + 4 := by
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
  refine ⟨_, ⟨⟨inr_vt ?_ ?_, f1, fun k hk => absurd (by rw [← hk, p_pow H]) (nP k),
    fun s => (f2 s).1.clean⟩, fun s => (f2 s).1⟩, fun s => (f2 s).2⟩
  · rw [rep_not hI, p_pow H]; exact hvd
  · refine Prod.ext (SimpleGraph.ConnectedComponent.sound
      (hyv.trans (full4 H I xa xb xc T B nP (p_pow H _ _)))) ?_
    refine (spl_false.2 ?_).symm
    rintro ⟨-, -, k, hk⟩
    exact nP k (by rw [← hk, p_pow H])

/-- Each special vertex, except the split one, contains a dirty point, and the elements of a point
off the `P_k` are on one cycle. So there are few of them. -/
theorem card_sp' (hn : ∃ l, neg l) :
    Nat.card (Sp a b c D g i neg l₀ σ) ≤ {p | Dirty a b c D g i neg p}.ncard + 1 := by
  have C := B.cv H xb xc T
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
      exact hvx.elim id fun h => h.trans (heal4 H I xa xb xc T B hv).symm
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
        (full4 H I xa xb xc T B h5 (h4'.trans h4.symm))) rfl
  have h2 := Nat.card_le_card_of_injective t hinj
  rwa [Finite.card_option, Nat.card_coe_set_eq] at h2

/-- Each special vertex, except the split one, contains a dirty point, and the elements of a point
off the `P_k` are on one cycle. So there are few of them. -/
theorem card_sp (hn : ∃ l, neg l) :
    Nat.card (Sp a b c D g i neg l₀ σ) ≤ {p | Dirty a b c D g i neg p}.ncard + 1 := by
  have C := B.cv H xb xc T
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
      exact hvx.elim id fun h => h.trans (heal4 H I xa xb xc T B hv).symm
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
        (full4 H I xa xb xc T B h5 (h4'.trans h4.symm))) rfl
  have h2 := Nat.card_le_card_of_injective t hinj
  rwa [Finite.card_option, Nat.card_coe_set_eq] at h2

/-- **All special vertices get disjoint hexagons.** -/
theorem exists_chx {J : ℕ} (hJ : Common a D J) (hn : neg l₀)
    {k : ZMod 4} (hk : i k + 3 ≤ orderOf (c * b))
    (hm : 2 * Nat.card (Sp a b c D g i neg l₀ σ) + 8 * J + 40 ≤ orderOf (c * b)) :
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
      obtain ⟨x, h1⟩ := exists_split H I xa xb xc T B hk z hz
      exact ⟨x, fun z' hz' => uniq z z' hz hz' ▸ h1⟩
    · push Not at h
      exact ⟨1, fun z hz => absurd hz (h z)⟩
  let Y₀ : Set (G ⧸ D) := cl a b c D g i (nb a b x₀ false : G) ∪ cl a b c D g i (nb a b x₀ true : G)
  have hY₀ : Y₀.ncard ≤ 10 := by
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
    (fun (z : {z : Sp a b c D g i neg l₀ σ // z.1.2 = false}) x => (Hx a b c D g i neg l₀ σ z.1 x ∧
      ∀ s, Fr a b c D g i neg (nb a b x s : G)) ∧
      ∀ s, ((nb a b x s : G) : G ⧸ D) ∉ Y₀)
    fun z Y hY => by
      have h3 := Set.ncard_union_le Y Y₀
      obtain ⟨x, h4, h5⟩ := exists_far H I xa xb xc T B hJ hn z.1 z.2 (Y ∪ Y₀) (by omega)
      exact ⟨x, ⟨h4, fun s h => h5 s (Or.inr h)⟩, fun s h => h5 s (Or.inl h)⟩
  have nf : ∀ z : Sp a b c D g i neg l₀ σ, ¬ z.1.2 = false → z.1.2 = true := fun z =>
    Bool.eq_true_of_not_eq_false
  let F : Sp a b c D g i neg l₀ σ → G := fun z => if h : z.1.2 = false then f ⟨z, h⟩ else x₀
  have F1 : ∀ z (h : z.1.2 = false), F z = f ⟨z, h⟩ := fun z h => dite_eq_left h
  have F2 : ∀ z, ¬ z.1.2 = false → F z = x₀ := fun z h => dite_eq_right h
  -- a hexagon of another vertex and the one of the split vertex
  have mix : ∀ z s s', cl a b c D g i (nb a b x₀ s : G) ≠ cl a b c D g i (nb a b (f z) s' : G) := by
    intro z s s' h
    have h3 := cl_fr ((h1 z).1.2 s') h
    exact (h1 z).2 s' (by rw [← h3]; exact inY s _ (Or.inl rfl))
  refine ⟨F, fun z => ?_, fun {z z' s s'} h => ?_, fun z hz s => by
    rw [F1 z hz]; exact (h1 ⟨z, hz⟩).1.2 s⟩
  · by_cases h : z.1.2 = false
    · rw [F1 z h]; exact (h1 ⟨z, h⟩).1.1
    · rw [F2 z h]; exact (hx₀ z (nf z h)).1
  · by_cases hz : z.1.2 = false <;> by_cases hz' : z'.1.2 = false
    · rw [F1 z hz, F1 z' hz'] at h
      have h3 := cl_fr ((h1 _).1.2 s') h
      by_cases hzz : z = z'
      · subst hzz
        refine ⟨rfl, ?_⟩
        by_contra hs
        obtain rfl := bool_ne hs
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

/-- If all steps are positive and nothing is exploded, there is only one special vertex. -/
theorem sp_pos (hσ : ¬ σ) (hneg : ∀ k, ¬ neg k) (hi : ∀ k, i k = 0) :
    ∃ z, ∀ z' : Sp a b c D g i neg l₀ σ, z' = z := by
  have C := B.cv H xb xc T
  have nb0 : ∀ p q, ¬ Bd a b c D g i p q := by
    rintro p q ⟨k, j, s, h0, hj, -⟩; rw [hi] at hj; omega
  have hI : ∀ x, ¬ Inner b c g i x := by
    rintro x ⟨k', j', h0', hj', h⟩; rw [hi] at hj'; omega
  have key : ∀ z : Sp a b c D g i neg l₀ σ, z.1 = (cyl a b c g i neg (g 0), false) := by
    rintro ⟨z, y, h1, h2⟩
    simp only
    rw [h2]
    have h3 : ∃ k, (y : G ⧸ D) = g k := by
      rw [rep_not (hI y)] at h1
      rcases h1 with (h | ⟨k, h, -⟩) | ⟨q, h, -⟩
      exacts [h, absurd h (hneg k), absurd h (nb0 _ _)]
    obtain ⟨k, hk⟩ := h3
    refine Prod.ext (SimpleGraph.ConnectedComponent.sound ?_) (spl_false.2 fun h => hσ h.1)
    exact (full_P H I xa xb xc C hk (hI y)).symm.trans (P_reach H I xa xb xc T B k 0)
  exact ⟨⟨_, g 0, by rw [rep_not (hI _)]; exact dirtyP H xb xc T B 0, rfl⟩,
    fun z => Subtype.ext ((key z).trans (key _).symm)⟩

/-- The hexagon of the only special vertex if all steps are positive and nothing is exploded. -/
theorem exists_chx_pos (hσ : ¬ σ) (hneg : ∀ k, ¬ neg k) (hi : ∀ k, i k = 0)
    (hm : 3 ≤ orderOf (c * b)) : ∃ f, Chx a b c D g i neg l₀ σ f := by
  have C := B.cv H xb xc T
  have hj : 2 < orderOf (c * b) := by omega
  have nb0 : ∀ p q, ¬ Bd a b c D g i p q := by
    rintro p q ⟨k, j, s, h0, hj, -⟩; rw [hi] at hj; omega
  have fr : ∀ s, Fr a b c D g i neg (nb a b (g 0 * (c * b) ^ 2) s : G) := fun s =>
    ⟨nb_off H xb xc T B (by omega) hj (by rw [hi]; omega) s, nb0 _⟩
  obtain ⟨f1, f2⟩ := free_P H xb xc T B (k := 0) (j := 2) (by rw [hi]; omega) hj
  have hI : ∀ x, ¬ Inner b c g i x := by
    rintro x ⟨k', j', h0', hj', h⟩; rw [hi] at hj'; omega
  have hd : ∀ x : G, (x : G ⧸ D) = g 0 → Dirty a b c D g i neg (rep a b c D g i x) := fun x hx' => by
    rw [rep_not (hI _), hx']; exact dirtyP H xb xc T B 0
  obtain ⟨z₀, key⟩ := sp_pos (l₀ := l₀) H I xa xb xc T B hσ hneg hi
  refine ⟨fun _ => g 0 * (c * b) ^ 2, fun z => ⟨inr_vt ?_ ?_, untouched H B f1 f2,
    fun _ _ => Or.inr hσ, fun s => (fr s).clean⟩, fun {z z' s s'} h => ⟨?_, ?_⟩, fun z _ => fr⟩
  · exact hd _ (p_pow H _ _)
  · exact Subtype.ext_iff.1 ((key z).trans (key ⟨_, _, hd _ (p_pow H _ _), rfl⟩).symm)
  · exact (key z).trans (key z').symm
  · by_contra hs
    obtain rfl := bool_ne hs
    exact nb_ne' H _ s (cl_fr (fr _) h)

end

end OddShort.Four
