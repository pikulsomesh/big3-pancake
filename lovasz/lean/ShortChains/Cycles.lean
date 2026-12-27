import ShortChains.Switch

/-! The cycles of the 2-factor of a closed chain of 4 hexagons (`SHORT_CHAINS.md`, Lemmas 3 and 4,
`L = 4`): one long cycle through all points of the curve, and one cycle for each component of the
band graph on the other points. -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

/-- `p` and `q` are the two other points of an exploded hexagon (a **band**). -/
def Bnd (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (p q : G ⧸ D) : Prop :=
  ∃ k j s, 0 < j ∧ j ≤ i k ∧ p = (nb a b (g k * (c * b) ^ j) s : G) ∧
    q = (nb a b (g k * (c * b) ^ j) (!s) : G)

/-- The components of the band graph. -/
def Bs (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ) : Setoid (G ⧸ D) :=
  Relation.EqvGen.setoid (Bnd a b c D g i)

/-- The vertex of a point: a component of the band graph, or a value of `f` on the curve. -/
noncomputable def lab {Z : Type} (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (f : G ⧸ D → Z) (p : G ⧸ D) : Z ⊕ Quotient (Bs a b c D g i) :=
  if OnC a b c D g i neg p then Sum.inl (f p) else Sum.inr (Quotient.mk _ p)

/-- The vertex of an element. -/
noncomputable def ver {Z : Type} (a b c : G) (D : Subgroup G) (g : ZMod 4 → G) (i : ZMod 4 → ℕ)
    (neg : ZMod 4 → Prop) (f : G ⧸ D → Z) (x : G) : Z ⊕ Quotient (Bs a b c D g i) :=
  lab a b c D g i neg f (rep a b c D g i x)

lemma Bnd.symm {p q : G ⧸ D} (h : Bnd a b c D g i p q) : Bnd a b c D g i q p := by
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
  exact ⟨k, j, !s, h0, hj, h2, by rw [Bool.not_not]; exact h1⟩

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc T B

lemma band_off {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (s : Bool) :
    ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) :=
  nb_off H xb xc T B h0 (by have := B.turn k; omega) (by omega) s

lemma Bnd.off {p q : G ⧸ D} (h : Bnd a b c D g i p q) : ¬ OnC a b c D g i neg p := by
  obtain ⟨k, j, s, h0, hj, rfl, -⟩ := h
  exact band_off H xb xc T B h0 hj s

lemma Bas.cv : Cv a b c D χ 4 g i neg :=
  ⟨B, fun _ _ hk => third H xb xc T B hk,
    fun _ _ h0 hj s l h => band_off H xb xc T B h0 hj s (Or.inl ⟨l, h⟩)⟩

omit xb xc T B in
lemma nb_ne' (x : G) (s : Bool) : ((nb a b x s : G) : G ⧸ D) ≠ (nb a b x (!s) : G) := by
  cases s
  · exact H.ne3 x
  · exact (H.ne3 x).symm

lemma Bnd.ne {p q : G ⧸ D} (h : Bnd a b c D g i p q) : p ≠ q := by
  obtain ⟨k, j, s, h0, hj, rfl, rfl⟩ := h
  exact nb_ne' H _ s

/-- The hexagon of a band as a hexagon at `P_k` off the chain. -/
lemma band_num {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) :
    hx a b (g k * (c * b) ^ j) ≠ hk a b c g i k ∧
      hx a b (g k * (c * b) ^ j) ≠ hk a b c g i (k + 3) :=
  num_ne H xb xc B h0 (by have := B.turn k; omega) (by omega)

/-- **Lemma 4 (i).** Paths of three bands do not exist. -/
lemma no_three {p q r s : G ⧸ D} (h1 : Bnd a b c D g i p q) (h2 : Bnd a b c D g i q r)
    (h3 : Bnd a b c D g i r s) : p = r ∨ q = s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2⟩ := hcon
  have oq : ∀ l, q ≠ g l := fun l h => Bnd.off H xb xc T B h2 (Or.inl ⟨l, h⟩)
  have or : ∀ l, r ≠ g l := fun l h => Bnd.off H xb xc T B h3 (Or.inl ⟨l, h⟩)
  have hqr := Bnd.ne H xb xc T B h2
  have hpq := Bnd.ne H xb xc T B h1
  have hrs := Bnd.ne H xb xc T B h3
  obtain ⟨k, j, s₁, h0, hj, e1, e2⟩ := h1
  obtain ⟨k', j', s', h0', hj', e1', e2'⟩ := h2
  obtain ⟨k'', j'', s'', h0'', hj'', e1'', e2''⟩ := h3
  obtain ⟨m1, m2⟩ := band_num H xb xc T B h0' hj'
  -- a hexagon has only three points
  have three : ∀ (z z' : G) (t t' : Bool) (u v w : G ⧸ D), hx a b z = hx a b z' →
      u = (nb a b z t : G) → v = (nb a b z (!t) : G) → v = (nb a b z' t' : G) →
      w = (nb a b z' (!t') : G) → (z : G ⧸ D) ≠ v → (z : G ⧸ D) ≠ w → u ≠ v → v ≠ w → u = w := by
    intro z z' t t' u v w hz hu hv hv' hw n1 n2 n3 n4
    have h5 : On a b D w (hx a b z) := by rw [hz, hw]; exact On.nb H _ _
    obtain ⟨y, hy, hyw⟩ := h5
    rcases hx_pts H hy with (h | h) | ⟨s, h⟩
    · exact absurd (by rw [← hyw, h]) n2
    · exact absurd (by rw [← hyw, h, H.pb]) n2
    · rw [hyw] at h
      cases s <;> cases t
      · rw [hu, h]
      · exact absurd (hv.trans h.symm) n4
      · exact absurd (hv.trans h.symm) n4
      · rw [hu, h]
  have hzk : ∀ (k : ZMod 4) (j : ℕ), ((g k * (c * b) ^ j : G) : G ⧸ D) = g k := fun k j => p_pow H _ _
  refine (B.ch4 H xb xc).no_path T (k := k') (j := k) (l := k'') (r := q) (s := r)
    (e := hx a b (g k' * (c * b) ^ j')) (e' := hx a b (g k * (c * b) ^ j))
    (e'' := hx a b (g k'' * (c * b) ^ j'')) oq or hqr (onP H xb xc B k' j') m1 m2
    (by rw [e1']; exact On.nb H _ _) (by rw [e2']; exact On.nb H _ _) (onP H xb xc B k j)
    (by rw [e2]; exact On.nb H _ _) (fun h => n1 ?_) (onP H xb xc B k'' j'')
    (by rw [e1'']; exact On.nb H _ _) (fun h => n2 ?_)
  · exact three _ _ _ _ p q r h e1 e2 e1' e2' (by rw [hzk]; exact (oq _).symm)
      (by rw [hzk]; exact (or _).symm) hpq hqr
  · exact three _ _ _ _ q r s h.symm e1' e2' e1'' e2'' (by rw [hzk]; exact (or _).symm)
      (by
        rw [hzk]; intro h5
        refine Bnd.off H xb xc T B (p := s) (q := r) ⟨k'', j'', !s'', h0'', hj'', e2'', by
          rw [Bool.not_not]; exact e1''⟩ (Or.inl ⟨k', h5.symm⟩)) hqr hrs

/-- The components are paths of at most two bands. -/
lemma bs_iff {p q : G ⧸ D} : (Bs a b c D g i) p q ↔
    p = q ∨ Bnd a b c D g i p q ∨ ∃ r, Bnd a b c D g i p r ∧ Bnd a b c D g i r q := by
  constructor
  · intro h
    have key : ∀ p q r, (p = q ∨ Bnd a b c D g i p q ∨ ∃ r, Bnd a b c D g i p r ∧
        Bnd a b c D g i r q) → Bnd a b c D g i q r → (p = r ∨ Bnd a b c D g i p r ∨
        ∃ s, Bnd a b c D g i p s ∧ Bnd a b c D g i s r) := by
      rintro p q r (rfl | h1 | ⟨s, h1, h2⟩) h3
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr ⟨q, h1, h3⟩)
      · rcases no_three H xb xc T B h1 h2 h3 with rfl | rfl
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inl h1)
    have key2 : ∀ {p q}, Relation.EqvGen (Bnd a b c D g i) p q → ∀ r, (r = p ∨ Bnd a b c D g i r p ∨
        ∃ s, Bnd a b c D g i r s ∧ Bnd a b c D g i s p) ↔ (r = q ∨ Bnd a b c D g i r q ∨
        ∃ s, Bnd a b c D g i r s ∧ Bnd a b c D g i s q) := by
      intro p q h
      induction h with
      | rel p q h => exact fun r => ⟨fun h1 => key _ _ _ h1 h, fun h1 => key _ _ _ h1 h.symm⟩
      | refl p => exact fun r => Iff.rfl
      | symm p q _ ih => exact fun r => (ih r).symm
      | trans p q s _ _ ih ih' => exact fun r => (ih r).trans (ih' r)
    exact (key2 h p).1 (Or.inl rfl)
  · rintro (rfl | h | ⟨r, h1, h2⟩)
    · exact .refl _
    · exact .rel _ _ h
    · exact .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)

variable [Finite G]
include I xa

/-! ### Reachability -/

/-- the cut edge of a band at one of its ends -/
lemma cut_cases {v : G} (hv : Cut a b c g i neg v) (ho : ¬ OnC a b c D g i neg (v : G ⧸ D)) :
    ∃ k j s, 0 < j ∧ j ≤ i k ∧ (v : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) ∧
      v = if s then nb a b (g k * (c * b) ^ j) s else nb a b (g k * (c * b) ^ j) s * b := by
  rcases hv with ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · exact ⟨k, j, true, h0, hj, rfl, rfl⟩
  · exact ⟨k, j, false, h0, hj, H.pb _, rfl⟩
  · exact absurd (Or.inr ⟨k, hk, rfl⟩) ho

/-- a second cut edge at the end of a band belongs to a second band -/
lemma cut_other {k : ZMod 4} {j : ℕ} {s : Bool} {v : G}
    (hv : Cut a b c g i neg v) (hp : (v : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G))
    (h0 : 0 < j) (hj : j ≤ i k)
    (hne : v ≠ if s then nb a b (g k * (c * b) ^ j) s else nb a b (g k * (c * b) ^ j) s * b) :
    ∃ r, Bnd a b c D g i (v : G ⧸ D) r ∧ r ≠ (nb a b (g k * (c * b) ^ j) (!s) : G) := by
  have ho : ¬ OnC a b c D g i neg (v : G ⧸ D) := by rw [hp]; exact band_off H xb xc T B h0 hj s
  obtain ⟨k', j', s', h0', hj', h1, h2⟩ := cut_cases H I xa xb xc T B hv ho
  refine ⟨_, ⟨k', j', s', h0', hj', h1, rfl⟩, fun h3 => hne ?_⟩
  -- the same hexagon
  have e1 : hx a b (g k * (c * b) ^ j) = hx a b (g k' * (c * b) ^ j') := by
    refine T.two (nb_ne' H (g k * (c * b) ^ j) s) (On.nb H _ _) (On.nb H _ _) ?_ ?_
    · rw [← hp, h1]; exact On.nb H _ _
    · rw [← h3]; exact On.nb H _ _
  have on1 := onP H xb xc B k' j'
  rw [← e1] at on1
  obtain ⟨m1, m2⟩ := band_num H xb xc T B h0 hj
  obtain rfl : k' = k := (B.ch4 H xb xc).off T (onP H xb xc B k j) m1 m2 on1
  obtain rfl : j = j' := hx_num H xb xc (by have := B.turn k'; omega) (by have := B.turn k'; omega) e1
  have : s = s' := by
    rw [hp] at h1
    by_contra hs
    have : s' = !s := by cases s <;> cases s' <;> simp_all
    rw [this] at h1
    exact nb_ne' H _ _ h1
  subst this
  exact h2

/-- **The two ends of each cut edge off the curve are on one cycle.** -/
lemma heal {v : G} (hv : Cut a b c g i neg v) (ho : ¬ OnC a b c D g i neg (v : G ⧸ D)) :
    Re a b c g i neg v (v * b) := by
  have C := B.cv H xb xc T
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := cut_cases H I xa xb xc T B hv ho
  set z := g k * (c * b) ^ j with hz
  obtain ⟨-, b1, b2⟩ := band_ends H I xa xb xc C h0 hj
  rw [← hz] at b1 b2
  have cS : Cut a b c g i neg (z * b * a) := Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩
  have cR : Cut a b c g i neg (z * a * b) := Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩
  have huni : (∀ w, Cut a b c g i neg w → (w : G ⧸ D) = (z * a * b : G) → w = z * a * b) ∨
      (∀ w, Cut a b c g i neg w → (w : G ⧸ D) = (z * b * a : G) → w = z * b * a) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨w, w1, w2, w3⟩, w', w1', w2', w3'⟩ := hcon
    have w2b : (w : G ⧸ D) = (nb a b z false : G) := by rw [w2, H.pb]; rfl
    obtain ⟨r, r1, r2⟩ := cut_other H I xa xb xc T B (k := k) (j := j) (s := false) w1 w2b h0 hj w3
    obtain ⟨r', r1', r2'⟩ := cut_other H I xa xb xc T B (k := k) (j := j) (s := true) w1' w2' h0 hj w3'
    have hb : Bnd a b c D g i (w : G ⧸ D) (w' : G ⧸ D) := ⟨k, j, false, h0, hj, w2b, w2'⟩
    rcases no_three H xb xc T B r1.symm hb r1' with h | h
    · exact r2 (h.trans w2')
    · exact r2' (h.symm.trans w2b)
  have key : Re a b c g i neg (z * a) (z * a * b) ∧ Re a b c g i neg (z * b * a) (z * b * a * b) := by
    rcases huni with h | h
    · have h3 := full_cut H I xa xb xc C cR h (x := z * a) (H.pb _).symm
      exact ⟨h3.symm, (b1.symm.trans h3.symm).trans b2⟩
    · have h3 := full_cut H I xa xb xc C cS h (x := z * b * a * b) (H.pb _)
      exact ⟨(b1.trans h3).trans b2.symm, h3⟩
  cases s
  · rw [h2]; simp only [nb, Bool.false_eq_true, ite_false, H.bb]; exact key.1.symm
  · rw [h2]; simp only [nb, ite_true]; exact key.2

/-- All elements of a point off the curve are on one cycle. -/
lemma full_off {x y : G} (ho : ¬ OnC a b c D g i neg (x : G ⧸ D)) (h : (y : G ⧸ D) = x) :
    Re a b c g i neg x y :=
  full_heal H I xa xb xc (B.cv H xb xc T) (fun k hk => ho (Or.inl ⟨k, hk⟩))
    (fun _ hv hvx => heal H I xa xb xc T B hv (by rw [hvx]; exact ho)) h

/-- The elements of a component are on one cycle. -/
lemma bs_reach {x y : G} (ho : ¬ OnC a b c D g i neg (x : G ⧸ D))
    (h : (Bs a b c D g i) (x : G ⧸ D) (y : G ⧸ D)) : Re a b c g i neg x y := by
  have key : ∀ x y : G, Bnd a b c D g i (x : G ⧸ D) (y : G ⧸ D) → Re a b c g i neg x y := by
    intro x y h
    have hx' := Bnd.off H xb xc T B h
    have hy' := Bnd.off H xb xc T B h.symm
    obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
    obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (B.cv H xb xc T) h0 hj
    have e1 := full_off H I xa xb xc T B hx' h1.symm
    have e2 := full_off H I xa xb xc T B hy' h2.symm
    cases s
    · exact (e1.trans b1).trans e2.symm
    · exact (e1.trans b1.symm).trans e2.symm
  rcases (bs_iff H xb xc T B).1 h with h | h | ⟨r, h1, h2⟩
  · exact full_off H I xa xb xc T B ho h.symm
  · exact key _ _ h
  · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective r
    exact (key _ _ h1).trans (key _ _ h2)

lemma full_U {x : G} {k : ZMod 4} (hn : neg k) (h : (x : G ⧸ D) = (nxt a b c g i k : G)) :
    Re a b c g i neg (nxt a b c g i k) x := by
  refine full_cut H I xa xb xc (B.cv H xb xc T) (Or.inr ⟨k, hn, rfl⟩) (fun v hv hv' => ?_) h
  rcases hv with ⟨k', j, h0, hj, rfl | rfl⟩ | ⟨k', hn', rfl⟩
  · exact absurd (Or.inr ⟨k, hn, hv'⟩) (band_off H xb xc T B h0 hj true)
  · rw [H.pb] at hv'
    exact absurd (Or.inr ⟨k, hn, hv'⟩) (band_off H xb xc T B h0 hj false)
  · rw [third' H xb xc T B hn' hn hv']

lemma to_succ (k : ZMod 4) : Re a b c g i neg (g k) (g (k + 1)) := by
  have h1 := to_nxt H I xa xb xc (B.cv H xb xc T) k
  by_cases h : neg k
  · rw [B.next' k h]
    exact (h1.trans (full_U H I xa xb xc T B h (H.pb _))).trans
      (step_a H I (B.cv H xb xc T) (Or.inr ⟨_, Or.inr ⟨k, h, rfl⟩, Or.inr rfl⟩))
  · rwa [B.next k h]

lemma P_reach (k l : ZMod 4) : Re a b c g i neg (g k) (g l) := by
  have h1 := to_succ H I xa xb xc T B k
  have h2 := to_succ H I xa xb xc T B (k + 1)
  have h3 := to_succ H I xa xb xc T B (k + 2)
  obtain ⟨-, -, -, -, -, -, e1, e2, e3⟩ := s1 k
  rw [e1] at h2
  rw [e2] at h3
  rcases four k l with rfl | rfl | rfl | rfl
  exacts [.refl _, h1, h1.trans h2, (h1.trans h2).trans h3]

/-- An element of the long cycle. -/
lemma long_reach {x : G} (h : ¬ Inner b c g i x) (h' : OnC a b c D g i neg (x : G ⧸ D))
    (k : ZMod 4) : Re a b c g i neg (g k) x := by
  rcases h' with ⟨l, hl⟩ | ⟨l, hl, h1⟩
  · exact (P_reach H I xa xb xc T B k l).trans (full_P H I xa xb xc (B.cv H xb xc T) hl h)
  · exact ((P_reach H I xa xb xc T B k l).trans (to_nxt H I xa xb xc (B.cv H xb xc T) l)).trans
      (full_U H I xa xb xc T B hl h1)

/-! ### The vertices -/

variable {Z : Type} (f : G ⧸ D → Z)

omit H I xa xb xc T B in
lemma lab_on {p : G ⧸ D} (h : OnC a b c D g i neg p) :
    lab a b c D g i neg f p = Sum.inl (f p) := ite_eq_left h

omit H I xa xb xc T B in
lemma lab_off {p : G ⧸ D} (h : ¬ OnC a b c D g i neg p) :
    lab a b c D g i neg f p = Sum.inr (Quotient.mk _ p) := ite_eq_right h

omit H I xa xb xc T B in
lemma ver_not {x : G} (h : ¬ Inner b c g i x) :
    ver a b c D g i neg f x = lab a b c D g i neg f (x : G ⧸ D) := by
  unfold ver rep; rw [ite_eq_right h]

omit I xa in
/-- The vertex of an element of an exploded hexagon. -/
lemma ver_hex {x : G} {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hx' : hx a b x = hx a b (g k * (c * b) ^ j)) :
    ver a b c D g i neg f x =
      Sum.inr (Quotient.mk _ ((nb a b (g k * (c * b) ^ j) false : G) : G ⧸ D)) := by
  have h1 : ∀ s, (Quotient.mk (Bs a b c D g i) ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D)) =
      Quotient.mk _ ((nb a b (g k * (c * b) ^ j) false : G) : G ⧸ D) := by
    intro s
    cases s
    · rfl
    · exact Quotient.sound (.rel _ _ ⟨k, j, true, h0, hj, rfl, rfl⟩)
  rcases hx_pts H hx' with h | ⟨s, h⟩
  · have hI : Inner b c g i x := ⟨k, j, h0, hj, h⟩
    have h2 : ∃ s, x * a = nb a b (g k * (c * b) ^ j) s := by
      rcases h with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    obtain ⟨s, h2⟩ := h2
    unfold ver rep
    rw [ite_eq_left hI, h2, lab_off f (band_off H xb xc T B h0 hj s), h1]
  · have ho := band_off H xb xc T B h0 hj s
    rw [ver_not f, h, lab_off f ho, h1]
    intro h2
    obtain ⟨l, hl⟩ := InC.on H (B.cv H xb xc T) (Inner.inC H h2)
    exact ho (Or.inl ⟨l, h ▸ hl⟩)

omit I xa in
/-- The vertex of the other changed elements. -/
lemma ver_long {x : G} (h : InC b c g i x ∨ InB a b c g i neg x)
    (hx' : ∀ k j, 0 < j → j ≤ i k → hx a b x ≠ hx a b (g k * (c * b) ^ j)) :
    ¬ Inner b c g i x ∧ OnC a b c D g i neg (x : G ⧸ D) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, j, h0, hj, h1⟩
    refine hx' k j h0 hj ?_
    rcases h1 with rfl | rfl <;> simp only [hx_b H]
  rcases h with h | h
  · exact Or.inl (InC.on H (B.cv H xb xc T) h)
  · obtain ⟨u, hu, h2, h3⟩ := InB.pt H (B.cv H xb xc T) h
    rcases hu with ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, h4, rfl⟩
    · refine absurd ?_ (hx' k j h0 hj)
      rcases h3 with rfl | rfl <;> simp only [hx_b H, hx_a H]
    · refine absurd ?_ (hx' k j h0 hj)
      rcases h3 with rfl | rfl <;> simp only [hx_b H, hx_a H]
    · exact Or.inr ⟨k, h4, h2⟩

omit I xa in
/-- An edge joins elements of one vertex, or two elements of the long cycle. -/
lemma ver_adj {x y : G} (h : (fac a b c (col0 a b c g i neg)).Adj x y) :
    ver a b c D g i neg f x = ver a b c D g i neg f y ∨
      ∃ z z', ver a b c D g i neg f x = Sum.inl z ∧ ver a b c D g i neg f y = Sum.inl z' := by
  have C := B.cv H xb xc T
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with hs | hs | hs
  · rw [hs] at h1 h2 ⊢
    have h3 : InC b c g i x ∨ InB a b c g i neg x := by
      by_contra h3
      push Not at h3
      exact h1 (col_a h3.1 h3.2).symm
    by_cases h4 : ∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b x = hx a b (g k * (c * b) ^ j)
    · obtain ⟨k, j, h0, hj, h4⟩ := h4
      left
      rw [ver_hex H xb xc T B f h0 hj h4, ver_hex H xb xc T B f h0 hj (by rw [hx_a H, h4])]
    · push Not at h4
      have h5 := ver_long H xb xc T B h3 h4
      have h6 := ver_long H xb xc T B (act_a H C h3) (by simpa only [hx_a H] using h4)
      exact Or.inr ⟨_, _, by rw [ver_not f h5.1, lab_on f h5.2],
        by rw [ver_not f h6.1, lab_on f h6.2]⟩
  · rw [hs] at h1 h2 ⊢
    left
    by_cases hI : Inner b c g i x
    · obtain ⟨k, j, h0, hj, hx1⟩ := hI
      have h3 : hx a b x = hx a b (g k * (c * b) ^ j) := by
        rcases hx1 with rfl | rfl <;> simp only [hx_b H]
      rw [ver_hex H xb xc T B f h0 hj h3, ver_hex H xb xc T B f h0 hj (by rw [hx_b H, h3])]
    · rw [ver_not f hI, ver_not f fun h => hI ((Inner.mul_b H).1 h), H.pb]
  · rw [hs] at h1 h2 ⊢
    left
    rw [ver_not f fun h => h1 (col_c H C (Inner.inC H h)).symm,
      ver_not f fun h => h2 (col_c H C (Inner.inC H h)).symm, pc H]

omit I xa in
lemma ver_reach {x y : G} (h : Re a b c g i neg x y) :
    ver a b c D g i neg f x = ver a b c D g i neg f y ∨
      ∃ z z', ver a b c D g i neg f x = Sum.inl z ∧ ver a b c D g i neg f y = Sum.inl z' := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Or.inl rfl
  | cons h _ ih =>
    rcases ver_adj H xb xc T B f h with h1 | ⟨z, z', h1, h2⟩
    · rwa [h1]
    · right
      rcases ih with h3 | ⟨z₂, z₂', h3, h4⟩
      · exact ⟨z, z', h1, by rw [← h3, h2]⟩
      · exact ⟨z, z₂', h1, h4⟩

omit I xa in
/-- The vertex of any element is that of a point: `x` itself or, if inner, the point behind `a`. -/
lemma ver_cases (x : G) :
    (¬ Inner b c g i x ∧ ver a b c D g i neg f x = lab a b c D g i neg f (x : G ⧸ D)) ∨
    (Inner b c g i x ∧ ¬ OnC a b c D g i neg ((x * a : G) : G ⧸ D) ∧
      ver a b c D g i neg f x = lab a b c D g i neg f ((x * a : G) : G ⧸ D)) := by
  by_cases h : Inner b c g i x
  · refine Or.inr ⟨h, ?_, by unfold ver rep; rw [ite_eq_left h]⟩
    obtain ⟨k, j, h0, hj, rfl | rfl⟩ := h
    exacts [band_off H xb xc T B h0 hj false, band_off H xb xc T B h0 hj true]
  · exact Or.inl ⟨h, ver_not f h⟩

omit I xa in
lemma ver_inl {x : G} {z : Z} (h : ver a b c D g i neg f x = Sum.inl z) :
    ¬ Inner b c g i x ∧ OnC a b c D g i neg (x : G ⧸ D) ∧ f (x : G ⧸ D) = z := by
  rcases ver_cases H xb xc T B f x with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
  · by_cases h3 : OnC a b c D g i neg (x : G ⧸ D)
    · rw [h2, lab_on f h3] at h; exact ⟨h1, h3, Sum.inl.inj h⟩
    · rw [h2, lab_off f h3] at h; cases h
  · rw [h2, lab_off f h1] at h; cases h

/-- **Elements with the same vertex are on one cycle, and so are all elements of the long cycle.** -/
theorem reach_of_ver {x y : G} (h : ver a b c D g i neg f x = ver a b c D g i neg f y ∨
      ∃ z z', ver a b c D g i neg f x = Sum.inl z ∧ ver a b c D g i neg f y = Sum.inl z') :
    Re a b c g i neg x y := by
  have key : ∀ z z', ver a b c D g i neg f x = Sum.inl z →
      ver a b c D g i neg f y = Sum.inl z' → Re a b c g i neg x y := by
    intro z z' h1 h2
    have h3 := ver_inl H xb xc T B f h1
    have h4 := ver_inl H xb xc T B f h2
    exact (long_reach H I xa xb xc T B h3.1 h3.2.1 0).symm.trans
      (long_reach H I xa xb xc T B h4.1 h4.2.1 0)
  -- an element off the curve in the same vertex
  have hoff : ∀ x (q : Quotient (Bs a b c D g i)), ver a b c D g i neg f x = Sum.inr q →
      ∃ x' : G, ¬ OnC a b c D g i neg (x' : G ⧸ D) ∧ Quotient.mk _ (x' : G ⧸ D) = q ∧
        Re a b c g i neg x x' := by
    intro x q h
    rcases ver_cases H xb xc T B f x with ⟨h1, h2⟩ | ⟨h1, h3, h2⟩
    · by_cases h3 : OnC a b c D g i neg (x : G ⧸ D)
      · rw [h2, lab_on f h3] at h; cases h
      · rw [h2, lab_off f h3] at h
        exact ⟨x, h3, Sum.inr.inj h, .refl _⟩
    · rw [h2, lab_off f h3] at h
      exact ⟨x * a, h3, Sum.inr.inj h, step_a H I (B.cv H xb xc T) (Or.inl (Inner.inC H h1))⟩
  rcases h with h | ⟨z, z', h1, h2⟩
  · rcases h1 : ver a b c D g i neg f x with z | q
    · exact key z z h1 (by rw [← h, h1])
    · obtain ⟨x', o1, q1, r1⟩ := hoff x q h1
      obtain ⟨y', o2, q2, r2⟩ := hoff y q (by rw [← h, h1])
      exact (r1.trans (bs_reach H I xa xb xc T B o1 (Quotient.exact (q1.trans q2.symm)))).trans r2.symm
  · exact key z z' h1 h2

end

end ShortChains
