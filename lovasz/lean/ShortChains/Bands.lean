import ShortChains.Triangle

/-! The curve of a 3-chain, and the bands and the walks along points (`SHORT_CHAINS.md`,
Lemmas 3 and 4 for 3-chains). -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H

/-- A relation of length 3 gives a closed chain. -/
lemma exists_steps3 {x₁ x₂ x₃ : G} (h1 : x₁ ∈ D ∧ x₁ ≠ 1 ∧ x₁ ≠ b)
    (h2 : x₂ ∈ D ∧ x₂ ≠ 1 ∧ x₂ ≠ b) (h3 : x₃ ∈ D ∧ x₃ ≠ 1 ∧ x₃ ≠ b)
    (h : a * x₁ * (a * x₂) * (a * x₃) = 1) :
    ∃ y : ZMod 3 → G, (∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1)) ∧
      ∀ k, hx a b (y k) ≠ hx a b (y (k + 1)) := by
  let y : ZMod 3 → G := ![x₃, x₃ * a * x₁, x₃ * a * x₁ * a * x₂]
  let x : ZMod 3 → G := ![x₁, x₂, x₃]
  have hx' : ∀ k, x k ∈ D ∧ x k ≠ 1 ∧ x k ≠ b := by
    intro k
    fin_cases k
    exacts [h1, h2, h3]
  have key : ∀ k, y (k + 1) = y k * a * x k := by
    intro k
    fin_cases k
    · rfl
    · rfl
    · change x₃ = x₃ * a * x₁ * a * x₂ * a * x₃
      have : x₃ * a * x₁ * a * x₂ * a * x₃ =
        x₃ * (a * x₁ * (a * x₂) * (a * x₃)) := by simp only [mul_assoc]
      rw [this, h, mul_one]
  refine ⟨y, fun k => ?_, fun k h => ?_⟩
  · rw [key]; exact (QuotientGroup.mk_mul_of_mem _ (hx' k).1).symm
  · rw [key, ← hx_a H] at h
    rcases same H h (QuotientGroup.mk_mul_of_mem _ (hx' k).1).symm with h5 | h5
    · exact (hx' k).2.1 (mul_eq_left.1 h5)
    · exact (hx' k).2.2 (mul_left_cancel h5)

include xa xb xc

open Classical in
/-- The curve of the chain. -/
theorem exists_bas3 [Finite G] {y : ZMod 3 → G}
    (adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1))
    (hne : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1))) :
    ∃ (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop), Bas a b c D χ 3 g i neg := by
  have u1 : ∀ x : G, χ x ≠ 1 → χ x = -1 := fun x h => (Int.units_eq_one_or _).resolve_left h
  have m0 := orderOf_pos (c * b)
  have pinj : ∀ k l, (y k : G ⧸ D) = y l → k = l := by
    have hst : ∀ k, (y k : G ⧸ D) ≠ y (k + 1) := fun k h => H.ne1 (y k) (by rw [adj, h])
    intro k l h
    rcases t3 k l with rfl | rfl | rfl
    · rfl
    · exact absurd h (hst k)
    · have := hst (k + 2)
      rw [(t1 k).2.2.2.2] at this
      exact absurd h.symm this
  let e : ZMod 3 → G := fun k => y (k - 1) * a
  let g : ZMod 3 → G := fun k => if χ (e k) = 1 then e k else e k * b
  let o : ZMod 3 → G := fun k => if χ (y k) = 1 then y k * b else y k
  have ge : ∀ k, g k = e k ∨ g k = e k * b := fun k => by simp only [g]; split_ifs <;> simp
  have oe : ∀ k, o k = y k ∨ o k = y k * b := fun k => by simp only [o]; split_ifs <;> simp
  have pe : ∀ k, (e k : G ⧸ D) = y k := fun k => by simp only [e]; rw [adj, sub_add_cancel]
  have pg : ∀ k, (g k : G ⧸ D) = y k := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [H.pb, pe]
  have po : ∀ k, (o k : G ⧸ D) = y k := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [H.pb]
  have hg : ∀ k, hx a b (g k) = hx a b (y (k - 1)) := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [e, hx_a H, hx_b H]
  have ho : ∀ k, hx a b (o k) = hx a b (y k) := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [hx_b H]
  have sg : ∀ k, χ (g k) = 1 := fun k => by
    simp only [g]; split_ifs with h
    · exact h
    · rw [chi_b xb, u1 _ h, neg_neg]
  have so : ∀ k, χ (o k) = -1 := fun k => by
    simp only [o]; split_ifs with h
    · rw [chi_b xb, h]
    · exact u1 _ h
  -- the turn
  have hi : ∀ k, ∃ i, i + 2 ≤ orderOf (c * b) ∧ o k = g k * (c * b) ^ (i + 1) * b := by
    intro k
    obtain ⟨j, hj, h | h⟩ := mem_coset H ((po k).trans (pg k).symm)
    · have := so k
      rw [h, chi_pow xb xc, sg] at this
      exact absurd this (by decide)
    · refine ⟨j, ?_, by rw [h, pow_b H]⟩
      by_contra hj'
      have h1 : o k = g k * b := by
        rw [h, mul_b_last H (g k), show orderOf (c * b) - 1 = j by omega]
      have h2 := ho k
      rw [h1, hx_b H, hg] at h2
      have h3 := hne (k - 1)
      rw [sub_add_cancel] at h3
      exact h3 h2
  choose i hi1 hi2 using hi
  have hn : ∀ k, nxt a b c g i k = o k * a := fun k => by rw [nxt, ← hi2]
  have hnU : ∀ k, χ (y k) = 1 → nxt a b c g i k = y k * b * a := fun k h => by
    rw [hn]; simp only [o, h, ite_true]
  have es : ∀ k, e (k + 1) = y k * a := fun k => by simp only [e, add_sub_cancel_right]
  refine ⟨g, i, fun k => χ (y k) = 1, ⟨by norm_num, sg, hi1, fun k hk => ?_, fun k hk => ?_,
    fun k l h => ?_⟩⟩
  · have h1 : χ (y k * a) = 1 := by rw [chi_a xa, u1 _ hk, neg_neg]
    rw [hn]; simp only [g, o, es, h1, hk, ite_true, ite_false]
  · have h1 : χ (y k * a) ≠ 1 := by rw [chi_a xa, hk]; decide
    rw [hnU k hk]; simp only [g, es, h1, ite_false]
    rw [← H.aba, H.aa]
  · rw [pg, pg] at h; exact pinj _ _ h

/-- **Step 1: the sense**, for 3-chains. -/
theorem exists_sense3 [Finite G] {y : ZMod 3 → G} (adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1))
    (hne : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1))) :
    ∃ (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop), Bas a b c D χ 3 g i neg ∧
      ∃ k, neg k := by
  obtain ⟨g, i, neg, C⟩ := exists_bas3 H xa xb xc adj hne
  by_cases h : ∃ k, neg k
  · exact ⟨g, i, neg, C, h⟩
  · push Not at h
    exact ⟨_, _, _, C.rev H xb xc, 0, h _⟩

end

/-! ### Bands -/

section
variable {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop}

/-- A band at `P_k`: `p` and `q` are the two other points of an exploded hexagon. -/
def BK3 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (k : ZMod 3)
    (p q : G ⧸ D) : Prop :=
  ∃ j s, 0 < j ∧ j ≤ i k ∧ p = (nb a b (g k * (c * b) ^ j) s : G) ∧
    q = (nb a b (g k * (c * b) ^ j) (!s) : G)

def Bd (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (p q : G ⧸ D) : Prop :=
  ∃ k, BK3 a b c D g i k p q

/-- **Dirty points**: the points of the curve, and the ends of the bands that touch a point of the
curve or another band. -/
def Dirty (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (p : G ⧸ D) : Prop :=
  OnC a b c D g i neg p ∨ ∃ q, Bd a b c D g i p q ∧ (OnC a b c D g i neg q ∨
    ∃ r, (Bd a b c D g i p r ∧ r ≠ q) ∨ (Bd a b c D g i q r ∧ r ≠ p))

/-- A point together with the other ends of its bands. -/
def cl (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (p : G ⧸ D) : Set (G ⧸ D) :=
  {q | q = p ∨ Bd a b c D g i p q}

lemma BK3.symm {k : ZMod 3} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) : BK3 a b c D g i k q p := by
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
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
include H xb xc T B

lemma BK3.notP {k : ZMod 3} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) (l : ZMod 3) : p ≠ g l := by
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact (B.cv3 H xb xc T).nbP k j h0 hj s l

lemma BK3.nbr {k : ZMod 3} {p q : G ⧸ D} (h : BK3 a b c D g i k p q) : Nb a D (g k : G ⧸ D) p := by
  have h1 := BK3.notP H xb xc T B h k
  obtain ⟨j, s, h0, hj, rfl, -⟩ := h
  exact nb_of_on H h1.symm (onP3 H xb xc B k j) (On.nb H _ _)

lemma BK3.uniq {k : ZMod 3} {p q q' : G ⧸ D} (h : BK3 a b c D g i k p q)
    (h' : BK3 a b c D g i k p q') : q = q' := by
  have h1 := BK3.notP H xb xc T B h k
  obtain ⟨j, s, h0, hj, e1, e2⟩ := h
  obtain ⟨j', s', h0', hj', e1', e2'⟩ := h'
  have h3 := T h1 (by rw [e1]; exact On.nb H _ _) (onP3 H xb xc B k j)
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
  refine T (Bd.ne H xb xc T B b1) (by rw [e1]; exact On.nb H _ _) (On.nb H _ _)
    (by rw [hp, e1']; exact On.nb H _ _) (by rw [← h3]; exact On.nb H _ _)

variable [Finite G]
include I

/-! ### Cycles through clean points -/

lemma full_clean {x y : G} (hc : ¬ Dirty a b c D g i neg (x : G ⧸ D)) (h : (y : G ⧸ D) = x) :
    Re a b c g i neg x y := by
  have C := B.cv3 H xb xc T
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
  obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (B.cv3 H xb xc T) h0 hj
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
  have C := B.cv3 H xb xc T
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
lemma to_U (hn : ∃ l, neg l) (k : ZMod 3) : ∃ l, neg l ∧ Re a b c g i neg (g k) (nxt a b c g i l) := by
  have C := B.cv3 H xb xc T
  have h1 : ∀ k, Re a b c g i neg (g k) (nxt a b c g i k) := to_nxt H I xa xb xc C
  have h2 : ∀ k, neg k ∨ Re a b c g i neg (g k) (g (k + 1)) := fun k => by
    by_cases h : neg k
    · exact Or.inl h
    · right; rw [B.next k h]; exact h1 k
  obtain ⟨l, hl⟩ := hn
  rcases h2 k with h | h
  · exact ⟨k, h, h1 k⟩
  rcases h2 (k + 1) with h' | h'
  · exact ⟨k + 1, h', h.trans (h1 _)⟩
  rw [(t1 k).2.2.2.1] at h'
  rcases t3 k l with rfl | rfl | rfl
  · exact ⟨_, hl, h1 _⟩
  · exact ⟨_, hl, h.trans (h1 _)⟩
  · exact ⟨_, hl, (h.trans h').trans (h1 _)⟩

/-- **Many uncut edges at each end of a cut edge.** From `u` and from `ub` one passes at least
`τ - 1` uncut `b`-edges of the point. -/
lemma many {τ : ℕ} (hT : Turn a b c D τ) (hτ : τ ≤ orderOf (c * b)) {u : G}
    (hu : Cut a b c g i neg u) :
    (∀ j, 0 < j → j < τ → Re a b c g i neg u (u * (c * b) ^ j)) ∧
    (∀ j, orderOf (c * b) - τ < j → j < orderOf (c * b) →
      Re a b c g i neg (u * b) (u * (c * b) ^ j)) ∧
    ∀ j, (0 < j ∧ j < τ ∨ orderOf (c * b) - τ < j ∧ j < orderOf (c * b)) →
      ¬ InB a b c g i neg (u * (c * b) ^ j) := by
  have C := B.cv3 H xb xc T
  have m0 := orderOf_pos (c * b)
  have hC : ∀ y : G, (y : G ⧸ D) = u → ¬ InC b c g i y := by
    intro y hy h'
    obtain ⟨k, hk⟩ := InC.on H C h'
    exact Cut.not_P H C hu k (hy.symm.trans hk)
  have s : ∀ {u}, Cut a b c g i neg u → χ u = 1 := by
    rintro u (⟨k, j, -, -, rfl | rfl⟩ | ⟨k, -, rfl⟩) <;> simp [nxt, xa, xb, xc, B.sign]
  have h3 : ∀ j, (0 < j ∧ j < τ ∨ orderOf (c * b) - τ < j ∧ j < orderOf (c * b)) →
      ¬ InB a b c g i neg (u * (c * b) ^ j) := by
    intro j hj h
    obtain ⟨v, hv, h1, h2⟩ := InB.pt H C h
    have h4 : u * (c * b) ^ j = v := by
      refine h2.resolve_right fun h2 => ?_
      have := congrArg χ h2
      rw [chi_pow xb xc, chi_b xb, s hu, s hv] at this
      exact absurd this (by decide)
    have hne : u ≠ v := by
      intro h5
      have := pow_inj (b := b) (c := c) (u := u) (j := j) (l := 0) (by omega) m0
        (by rw [h4, pow_zero, mul_one, h5])
      omega
    refine cut_near H xa xb xc T B hT hu hv (by rw [← h1, p_pow H]) hne ?_
    rw [← h4, inv_mul_cancel_left]
    rcases hj with hj | hj
    · exact ⟨j, by omega, Or.inl (zpow_natCast _ _).symm⟩
    · refine ⟨(j : ℤ) - orderOf (c * b), by omega, Or.inl ?_⟩
      rw [zpow_sub, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, inv_one, mul_one]
  have hb : ∀ j, (0 < j + 1 ∧ j + 1 < τ ∨ orderOf (c * b) - τ < j + 1 ∧ j + 1 < orderOf (c * b)) →
      Re a b c g i neg (u * (c * b) ^ j * c) (u * (c * b) ^ j * c * b) := by
    intro j hj
    have := (step_b H I C (h3 _ hj)).symm
    rw [pow_c_b]
    rwa [pow_b H] at this
  refine ⟨fun j h0 hj => ?_, fun j hj hj' => ?_, h3⟩
  · exact (arc H I C (u := u) (n := τ) (fun j _ => hC _ (p_pow H _ _))
      (fun j hj => hb j (Or.inl ⟨by omega, hj⟩)) hj).1
  · have key := arc H I C (u := u * (c * b) ^ j) (n := orderOf (c * b) - j)
      (fun l _ => hC _ (by rw [p_pow H, p_pow H]))
      (fun l hl => by
        rw [mul_assoc u, ← pow_add]
        exact hb (j + l) (Or.inr ⟨by omega, by omega⟩))
      (j := orderOf (c * b) - 1 - j) (by omega)
    have h5 := key.2
    rw [mul_assoc u, ← pow_add, show j + (orderOf (c * b) - 1 - j) = orderOf (c * b) - 1 by omega,
      ← mul_b_last H] at h5
    exact h5.symm

end

end ShortChains
