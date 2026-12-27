import SmallTurns.Heal

/-! The cycles of the 2-factor of a closed chain of 3 hexagons: one cycle through all points of the
curve, and one cycle for each component of the band graph on the other points. This is
`ShortChains.Cycles` for 3-chains; the components may have up to 6 points. -/

namespace ChainsQ.Mix

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop}

/-- The components of the band graph. -/
def Bs (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) : Setoid (G ⧸ D) :=
  Relation.EqvGen.setoid (Bd a b c D g i)

/-- The vertex of a point: a component of the band graph, or a value of `f` on the curve. -/
noncomputable def lab {Z : Type} (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) (f : G ⧸ D → Z) (p : G ⧸ D) : Z ⊕ Quotient (Bs a b c D g i) :=
  if OnC a b c D g i neg p then Sum.inl (f p) else Sum.inr (Quotient.mk _ p)

/-- The vertex of an element. -/
noncomputable def ver {Z : Type} (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) (f : G ⧸ D → Z) (x : G) : Z ⊕ Quotient (Bs a b c D g i) :=
  lab a b c D g i neg f (rep a b c D g i x)

/-- What the choice of the chain gives: bands do not meet the curve, all elements of a point off the
points `P_k` are on one cycle, and so are the points of the curve. -/
structure Nice (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop) :
    Prop where
  off : ∀ k j s, 0 < j → j ≤ i k → ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G)
  full : ∀ x y : G, (∀ k, (x : G ⧸ D) ≠ g k) → (y : G ⧸ D) = x → Re a b c g i neg x y
  curve : ∀ k l, Re a b c g i neg (g k) (nxt a b c g i l)

theorem nice_of_best [Finite G] {e : ZMod 3 → Bool} (H : Pts a b c D)
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
    (I : Invs a b c) (hB : SmallTurns.Best a b c (fun k => i k + 1) e) : Nice a b c D g i neg := by
  refine ⟨fun k j s h0 hj => ?_,
    fun x y hP h => SmallTurns.full3 H hF xa xb xc T B hE I hB hP h,
    fun k l => SmallTurns.curve3 H hF xa xb xc T B hE I hB k l⟩
  rintro (⟨l, hl⟩ | ⟨l, hl, h2⟩)
  · exact (B.cv3 H xb xc T).nbP k j h0 hj s l hl
  · have t := B.turn k
    refine SmallTurns.no_U H hF xa xb xc T B hE hB h0 (by omega) (by omega) (Or.inl hj) hl (s := s) ?_
    rw [SmallTurns.pt_W H, h2]

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (R : Nice a b c D g i neg)

include R in
lemma Bd_off {p q : G ⧸ D} (h : Bd a b c D g i p q) : ¬ OnC a b c D g i neg p := by
  obtain ⟨k, j, s, h0, hj, rfl, -⟩ := h
  exact R.off k j s h0 hj

include R in
/-- A component contains no point of the curve, or is one point. -/
lemma bs_off {p q : G ⧸ D} (h : (Bs a b c D g i) p q) (hp : ¬ OnC a b c D g i neg p) :
    ¬ OnC a b c D g i neg q := by
  have key : ∀ {p q}, Relation.EqvGen (Bd a b c D g i) p q →
      (OnC a b c D g i neg p ↔ OnC a b c D g i neg q) := by
    intro p q h
    induction h with
    | rel p q h => exact ⟨fun h1 => absurd h1 (Bd_off R h), fun h1 => absurd h1 (Bd_off R h.symm)⟩
    | refl p => exact Iff.rfl
    | symm p q _ ih => exact ih.symm
    | trans p q s _ _ ih ih' => exact ih.trans ih'
  exact fun h1 => hp ((key h).2 h1)

variable [Finite G]
include H I xa xb xc T B R

lemma notP {p : G ⧸ D} (h : ¬ OnC a b c D g i neg p) (k : ZMod 3) : p ≠ g k :=
  fun h1 => h (Or.inl ⟨k, h1⟩)

/-- The elements of a component are on one cycle. -/
lemma bs_reach {x y : G} (ho : ¬ OnC a b c D g i neg (x : G ⧸ D))
    (h : (Bs a b c D g i) (x : G ⧸ D) (y : G ⧸ D)) : Re a b c g i neg x y := by
  have key : ∀ p q : G ⧸ D, Relation.EqvGen (Bd a b c D g i) p q → ¬ OnC a b c D g i neg p →
      ∀ x y : G, (x : G ⧸ D) = p → (y : G ⧸ D) = q → Re a b c g i neg x y := by
    intro p q h
    induction h with
    | rel p q h =>
      rintro hp x y rfl rfl
      have hq := Bd_off R h.symm
      obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
      obtain ⟨-, b1, -⟩ := band_ends H I xa xb xc (B.cv3 H xb xc T) h0 hj
      have e1 := R.full x _ (fun k h => hp (Or.inl ⟨k, h⟩)) h1.symm
      have e2 := R.full y _ (fun k h => hq (Or.inl ⟨k, h⟩)) h2.symm
      cases s
      · exact (e1.trans b1).trans e2.symm
      · exact (e1.trans b1.symm).trans e2.symm
    | refl p =>
      rintro hp x y rfl h
      exact R.full x y (fun k h => hp (Or.inl ⟨k, h⟩)) h
    | symm p q h ih =>
      exact fun hp x y hx hy => (ih (bs_off R ((Bs a b c D g i).symm h) hp) y x hy hx).symm
    | trans p q r h h' ih ih' =>
      intro hp x y hx hy
      obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective q
      exact (ih hp x z hx hz).trans (ih' (bs_off R h hp) z y hz hy)
  exact key _ _ h ho x y rfl rfl

/-- An element of the long cycle. -/
lemma long_reach {x : G} (h : ¬ Inner b c g i x) (h' : OnC a b c D g i neg (x : G ⧸ D))
    (k : ZMod 3) : Re a b c g i neg (g k) x := by
  have C := B.cv3 H xb xc T
  rcases h' with ⟨l, hl⟩ | ⟨l, hl, h1⟩
  · exact ((R.curve k l).trans (to_nxt H I xa xb xc C l).symm).trans (full_P H I xa xb xc C hl h)
  · exact (R.curve k l).trans (R.full _ _ (fun k => third3 H xb xc T B hl) h1)

/-! ### The vertices -/

variable {Z : Type} (f : G ⧸ D → Z)

omit H I xa xb xc T B R in
lemma lab_on {p : G ⧸ D} (h : OnC a b c D g i neg p) :
    lab a b c D g i neg f p = Sum.inl (f p) := ite_eq_left h

omit H I xa xb xc T B R in
lemma lab_off {p : G ⧸ D} (h : ¬ OnC a b c D g i neg p) :
    lab a b c D g i neg f p = Sum.inr (Quotient.mk _ p) := ite_eq_right h

omit H I xa xb xc T B R in
lemma ver_not {x : G} (h : ¬ Inner b c g i x) :
    ver a b c D g i neg f x = lab a b c D g i neg f (x : G ⧸ D) := by
  unfold ver rep; rw [ite_eq_right h]

omit I xa in
/-- The vertex of an element of an exploded hexagon. -/
lemma ver_hex {x : G} {k : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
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
    rw [ite_eq_left hI, h2, lab_off f (R.off _ _ s h0 hj), h1]
  · have ho := R.off _ _ s h0 hj
    rw [ver_not f, h, lab_off f ho, h1]
    intro h2
    obtain ⟨l, hl⟩ := InC.on H (B.cv3 H xb xc T) (Inner.inC H h2)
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
  · exact Or.inl (InC.on H (B.cv3 H xb xc T) h)
  · obtain ⟨u, hu, h2, h3⟩ := InB.pt H (B.cv3 H xb xc T) h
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
  have C := B.cv3 H xb xc T
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with hs | hs | hs
  · rw [hs] at h1 h2 ⊢
    have h3 : InC b c g i x ∨ InB a b c g i neg x := by
      by_contra h3
      push Not at h3
      exact h1 (ShortChains.col_a h3.1 h3.2).symm
    by_cases h4 : ∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b x = hx a b (g k * (c * b) ^ j)
    · obtain ⟨k, j, h0, hj, h4⟩ := h4
      left
      rw [ver_hex H xb xc T B R f h0 hj h4, ver_hex H xb xc T B R f h0 hj (by rw [hx_a H, h4])]
    · push Not at h4
      have h5 := ver_long H xb xc T B R h3 h4
      have h6 := ver_long H xb xc T B R (act_a H C h3) (by simpa only [hx_a H] using h4)
      exact Or.inr ⟨_, _, by rw [ver_not f h5.1, lab_on f h5.2],
        by rw [ver_not f h6.1, lab_on f h6.2]⟩
  · rw [hs] at h1 h2 ⊢
    left
    by_cases hI : Inner b c g i x
    · obtain ⟨k, j, h0, hj, hx1⟩ := hI
      have h3 : hx a b x = hx a b (g k * (c * b) ^ j) := by
        rcases hx1 with rfl | rfl <;> simp only [hx_b H]
      rw [ver_hex H xb xc T B R f h0 hj h3, ver_hex H xb xc T B R f h0 hj (by rw [hx_b H, h3])]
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
    rcases ver_adj H xb xc T B R f h with h1 | ⟨z, z', h1, h2⟩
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
    exacts [R.off _ _ false h0 hj, R.off _ _ true h0 hj]
  · exact Or.inl ⟨h, ver_not f h⟩

omit I xa in
lemma ver_inl {x : G} {z : Z} (h : ver a b c D g i neg f x = Sum.inl z) :
    ¬ Inner b c g i x ∧ OnC a b c D g i neg (x : G ⧸ D) ∧ f (x : G ⧸ D) = z := by
  rcases ver_cases H xb xc T B R f x with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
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
    have h3 := ver_inl H xb xc T B R f h1
    have h4 := ver_inl H xb xc T B R f h2
    exact (long_reach H I xa xb xc T B R h3.1 h3.2.1 0).symm.trans
      (long_reach H I xa xb xc T B R h4.1 h4.2.1 0)
  -- an element off the curve in the same vertex
  have hoff : ∀ x (q : Quotient (Bs a b c D g i)), ver a b c D g i neg f x = Sum.inr q →
      ∃ x' : G, ¬ OnC a b c D g i neg (x' : G ⧸ D) ∧ Quotient.mk _ (x' : G ⧸ D) = q ∧
        Re a b c g i neg x x' := by
    intro x q h
    rcases ver_cases H xb xc T B R f x with ⟨h1, h2⟩ | ⟨h1, h3, h2⟩
    · by_cases h3 : OnC a b c D g i neg (x : G ⧸ D)
      · rw [h2, lab_on f h3] at h; cases h
      · rw [h2, lab_off f h3] at h
        exact ⟨x, h3, Sum.inr.inj h, .refl _⟩
    · rw [h2, lab_off f h3] at h
      exact ⟨x * a, h3, Sum.inr.inj h, step_a H I (B.cv3 H xb xc T) (Or.inl (Inner.inC H h1))⟩
  rcases h with h | ⟨z, z', h1, h2⟩
  · rcases h1 : ver a b c D g i neg f x with z | q
    · exact key z z h1 (by rw [← h, h1])
    · obtain ⟨x', o1, q1, r1⟩ := hoff x q h1
      obtain ⟨y', o2, q2, r2⟩ := hoff y q (by rw [← h, h1])
      exact (r1.trans (bs_reach H I xa xb xc T B R o1 (Quotient.exact (q1.trans q2.symm)))).trans r2.symm
  · exact key z z' h1 h2

end

end ChainsQ.Mix
