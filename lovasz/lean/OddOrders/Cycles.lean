import OddOrders.Switch

/-! The cycles of the 2-factor of a curve (`ODD_ORDERS.md`): one long cycle through all points of
the curve, one cycle for each exploded hexagon, one for each other point. -/

namespace OddOrders

open HardCase PathTheorem CoreLoop
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- `x` and `y` are on one cycle of the 2-factor. -/
abbrev Re (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) (x y : G) : Prop :=
  (fac a b c (col0 a b c g i neg)).Reachable x y

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (C : Curve a b c D χ L g i neg)
include H I C


lemma step {x s : G} (hs : s = a ∨ s = b ∨ s = c) (h : s ≠ col0 a b c g i neg x) : Re a b c g i neg x (x * s) :=
  (I.adj (col0_valid H C) hs x h).reachable

lemma step_a {x : G} (h : InC b c g i x ∨ InB a b c g i neg x) : Re a b c g i neg x (x * a) := by
  refine step H I C (by simp) ?_
  by_cases h1 : InC b c g i x
  · rw [col_c H C h1]; exact I.ac
  · rw [col_b H C (h.resolve_left h1)]; exact I.ab

lemma step_b {x : G} (h : ¬ InB a b c g i neg x) : Re a b c g i neg x (x * b) := by
  refine step H I C (by simp) ?_
  by_cases h1 : InC b c g i x
  · rw [col_c H C h1]; exact I.bc
  · rw [col_a h1 h]; exact I.ab.symm

lemma step_c {x : G} (h : ¬ InC b c g i x) : Re a b c g i neg x (x * c) := by
  refine step H I C (by simp) ?_
  by_cases h1 : InB a b c g i neg x
  · rw [col_b H C h1]; exact I.bc.symm
  · rw [col_a h h1]; exact I.ac.symm

/-- Along a part of a point. -/
lemma arc {u : G} {n : ℕ} (h1 : ∀ j < n, ¬ InC b c g i (u * (c * b) ^ j))
    (h2 : ∀ j, j + 1 < n → ¬ InB a b c g i neg (u * (c * b) ^ j * c)) {j : ℕ} (hj : j < n) :
    Re a b c g i neg u (u * (c * b) ^ j) ∧ Re a b c g i neg u (u * (c * b) ^ j * c) := by
  induction j with
  | zero =>
    have := step_c H I C (h1 0 hj)
    rw [pow_zero, mul_one] at this ⊢
    exact ⟨.refl _, this⟩
  | succ j ih =>
    have h3 := (ih (by omega)).2.trans (step_b H I C (h2 j hj))
    rw [pow_c_b] at h3
    exact ⟨h3, h3.trans (step_c H I C (h1 _ hj))⟩

variable [Finite G]

lemma om_pos : 0 < orderOf (c * b) := orderOf_pos _

omit I C in
/-- `b` before the vertex 0 is the last vertex. -/
lemma mul_b_last (u : G) : u * b = u * (c * b) ^ (orderOf (c * b) - 1) * c := by
  obtain ⟨n, hn⟩ : ∃ n, orderOf (c * b) = n + 1 := ⟨orderOf (c * b) - 1, by
    have := orderOf_pos (c * b); omega⟩
  rw [hn, Nat.add_sub_cancel, ← pow_b H, ← hn, pow_orderOf_eq_one, mul_one]

include xa xb xc

lemma cut_sign {u : G} (h : Cut a b c g i neg u) : χ u = 1 := by
  rcases h with ⟨k, j, -, -, rfl | rfl⟩ | ⟨k, -, rfl⟩ <;>
    simp [nxt, xa, xb, xc, C.sign]

/-- All elements of a point with a cut edge are on one cycle. -/
lemma full_cut {u x : G} (h : Cut a b c g i neg u) (hx : (x : G ⧸ D) = u) : Re a b c g i neg u x := by
  have h1 : ∀ y : G, (y : G ⧸ D) = u → ¬ InC b c g i y := by
    intro y hy h'
    obtain ⟨k, hk⟩ := InC.on H C h'
    exact Cut.not_P H C h k (hy.symm.trans hk)
  obtain ⟨j, hj, hx'⟩ := mem_coset H hx
  have := arc H I C (u := u) (n := orderOf (c * b)) (fun j _ => h1 _ (p_pow H _ _)) (fun j hj h2 => by
    obtain ⟨u', hu', h3, h4⟩ := InB.pt H C h2
    obtain rfl := Cut.unique H C hu' h (by rw [← h3, pc H, p_pow H])
    rcases h4 with h4 | h4
    · exact pow_ne_c xb xc (u := u') (v := u') rfl (j := 0) (l := j) (by rw [h4]; simp)
    · rw [mul_b_last H u'] at h4
      have := pow_inj (by omega) (by have := orderOf_pos (c * b); omega) (mul_right_cancel h4)
      omega) hj
  rcases hx' with rfl | rfl
  exacts [this.1, this.2]

/-- A point without a changed element is one cycle. -/
lemma full_out {u x : G} (h : Outer a b c D g i neg (u : G ⧸ D)) (hx : (x : G ⧸ D) = u) : Re a b c g i neg u x := by
  obtain ⟨j, hj, hx'⟩ := mem_coset H hx
  have := arc H I C (u := u) (n := orderOf (c * b)) (fun j _ h2 => by
      obtain ⟨k, hk⟩ := InC.on H C h2
      rw [p_pow H] at hk
      exact h.1 (Or.inl ⟨k, hk⟩)) (fun j hj h2 => by
    obtain ⟨u', hu', h3, h4⟩ := InB.pt H C h2
    rw [pc H, p_pow H] at h3
    rcases Cut.cases H C hu' with ⟨k, j', s, h0, hj', h5, -, -⟩ | ⟨k, h5, rfl⟩
    · obtain ⟨l, rfl⟩ : ∃ l, j' = l + 1 := ⟨j' - 1, by omega⟩
      exact h.2 ⟨k, l, by omega⟩ s (h3.trans h5)
    · exact h.1 (Or.inr ⟨k, h5, h3⟩)) hj
  rcases hx' with rfl | rfl
  exacts [this.1, this.2]

/-- The elements of `P_k` that are not inner. -/
lemma full_P {x : G} {k : ZMod L} (hx : (x : G ⧸ D) = g k) (hI : ¬ Inner b c g i x) :
    Re a b c g i neg (g k) x := by
  have t := C.turn k
  have m0 := orderOf_pos (c * b)
  have hB : ∀ y : G, (y : G ⧸ D) = g k → ¬ InB a b c g i neg y := by
    intro y hy h'
    obtain ⟨u, hu, h1, -⟩ := InB.pt H C h'
    exact Cut.not_P H C hu k (h1.symm.trans hy)
  have hC : ∀ j, i k < j → j < orderOf (c * b) → ¬ InC b c g i (g k * (c * b) ^ j) := by
    rintro j h1 h2 ⟨k', j', h3, h4⟩
    obtain rfl : k = k' := by
      refine C.inj _ _ ?_
      rcases h4 with h4 | h4 <;> have := congrArg (fun x : G => (x : G ⧸ D)) h4 <;>
        simpa only [pc H, p_pow H] using this
    rcases h4 with h4 | h4
    · have := pow_inj h2 (by omega) h4; omega
    · exact pow_ne_c xb xc rfl h4
  -- from the entry backwards
  have h1 : ∀ j, i k < j → j < orderOf (c * b) →
      Re a b c g i neg (g k * (c * b) ^ (i k + 1)) (g k * (c * b) ^ j) ∧
      Re a b c g i neg (g k * (c * b) ^ (i k + 1)) (g k * (c * b) ^ j * c) := by
    intro j hj hj'
    have := arc H I C (u := g k * (c * b) ^ (i k + 1)) (n := orderOf (c * b) - (i k + 1))
      (fun l hl => by rw [mul_assoc, ← pow_add]; exact hC _ (by omega) (by omega))
      (fun l hl => hB _ (by rw [pc H, p_pow H, p_pow H])) (j := j - (i k + 1)) (by omega)
    rwa [mul_assoc (g k), ← pow_add, show i k + 1 + (j - (i k + 1)) = j by omega] at this
  have h2 : Re a b c g i neg (g k) (g k * (c * b) ^ (i k + 1)) := by
    have h3 := step_b H I C (hB (g k) rfl)
    rw [mul_b_last H] at h3
    exact h3.trans (h1 _ (by omega) (by omega)).2.symm
  have h3 : Re a b c g i neg (g k) (g k * (c * b) ^ (i k) * c) := by
    refine h2.trans ?_
    rw [← pow_b H]
    exact step_b H I C (hB _ (p_pow H _ _))
  obtain ⟨j, hj, rfl | rfl⟩ := mem_coset H hx
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pow_zero, mul_one]
    · by_cases h4 : j ≤ i k
      · exact absurd ⟨k, j, h0, h4, Or.inl rfl⟩ hI
      · exact h2.trans (h1 j (by omega) hj).1
  · rcases lt_trichotomy j (i k) with h4 | rfl | h4
    · exact absurd ⟨k, j + 1, by omega, h4, Or.inr (pow_b H _ _).symm⟩ hI
    · exact h3
    · exact h2.trans (h1 j h4 hj).2

/-- The exit of `P_k`. -/
lemma to_nxt (k : ZMod L) : Re a b c g i neg (g k) (nxt a b c g i k) := by
  have t := C.turn k
  have h1 : InC b c g i (g k * (c * b) ^ (i k + 1) * b) := ⟨k, i k, le_rfl, Or.inr (pow_b H _ _)⟩
  refine (full_P H I xa xb xc C (x := g k * (c * b) ^ (i k + 1) * b) (k := k)
    (by rw [H.pb, p_pow H]) ?_).trans (step_a H I C (Or.inl h1))
  rintro ⟨k', j, h0, hj, h2⟩
  obtain rfl : k = k' := by
    refine C.inj _ _ ?_
    rcases h2 with h2 | h2 <;> have := congrArg (fun x : G => (x : G ⧸ D)) h2 <;>
      simpa only [H.pb, p_pow H] using this
  rcases h2 with h2 | h2
  · rw [pow_b H] at h2
    exact pow_ne_c xb xc rfl h2.symm
  · have := pow_inj (by omega) (by omega) (mul_right_cancel h2); omega

lemma to_succ (k : ZMod L) : Re a b c g i neg (g k) (g (k + 1)) := by
  have h1 := to_nxt H I xa xb xc C k
  by_cases h : neg k
  · have h2 : Cut a b c g i neg (nxt a b c g i k) := Or.inr ⟨k, h, rfl⟩
    rw [C.next' k h]
    exact (h1.trans (full_cut H I xa xb xc C h2 (H.pb _))).trans
      (step_a H I C (Or.inr ⟨_, h2, Or.inr rfl⟩))
  · rwa [C.next k h]

lemma P_reach (k l : ZMod L) : Re a b c g i neg (g k) (g l) := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have h : ∀ n : ℕ, Re a b c g i neg (g k) (g (k + n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := to_succ H I xa xb xc C (k + n)
      rw [add_assoc] at this
      push_cast
      exact ih.trans this
  have := h (l - k).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- An element of the long cycle. -/
lemma long_reach {x : G} (h : ¬ Inner b c g i x) (h' : OnC a b c D g i neg (x : G ⧸ D))
    (k : ZMod L) : Re a b c g i neg (g k) x := by
  rcases h' with ⟨l, hl⟩ | ⟨l, hl, h1⟩
  · exact (P_reach H I xa xb xc C k l).trans (full_P H I xa xb xc C hl h)
  · exact ((P_reach H I xa xb xc C k l).trans (to_nxt H I xa xb xc C l)).trans
      (full_cut H I xa xb xc C (Or.inr ⟨l, hl, rfl⟩) h1)

variable {Z : Type} (f : G ⧸ D → Z)

omit H I C [Finite G] xa xb xc in
lemma lab_inl {p : G ⧸ D} {z : Z} (h : (lab f p : Ver a b c D g i neg Z) = Sum.inl z) :
    OnC a b c D g i neg p := by
  unfold lab at h
  split_ifs at h with h1 h2
  exact h1

lemma ver_inl {x : G} {z : Z} (h : (ver f x : Ver a b c D g i neg Z) = Sum.inl z) :
    ¬ Inner b c g i x ∧ OnC a b c D g i neg (x : G ⧸ D) := by
  have h1 : ¬ Inner b c g i x := by
    rintro ⟨k, j, h0, hj, hx⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [ver_inner H C f (by omega) hx] at h
    cases h
  rw [ver_not f h1] at h
  exact ⟨h1, lab_inl f h⟩

/-- Elements of the vertex of an exploded hexagon. -/
lemma pair_reach {x : G} {q : Σ k, Fin (i k)}
    (h : (ver f x : Ver a b c D g i neg Z) = Sum.inr (Sum.inl q)) :
    Re a b c g i neg (g q.1 * (c * b) ^ (q.2.1 + 1)) x := by
  have hin : ∀ (k : ZMod L) (j : ℕ), 0 < j → j ≤ i k → InC b c g i (g k * (c * b) ^ j) ∧
      InC b c g i (g k * (c * b) ^ j * b) := fun k j h0 hj =>
    ⟨Inner.inC H ⟨k, j, h0, hj, Or.inl rfl⟩, Inner.inC H ⟨k, j, h0, hj, Or.inr rfl⟩⟩
  -- the inner edge
  have hb : ∀ (k : ZMod L) (j : ℕ), 0 < j → j ≤ i k →
      Re a b c g i neg (g k * (c * b) ^ j) (g k * (c * b) ^ j * b) := fun k j h0 hj =>
    step_b H I C fun h => not_both H C h (hin k j h0 hj).1
  by_cases hI : Inner b c g i x
  · obtain ⟨k, j, h0, hj, hx⟩ := hI
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [ver_inner H C f (by omega) hx] at h
    obtain rfl := Sum.inl.inj (Sum.inr.inj h)
    rcases hx with rfl | rfl
    · exact .refl _
    · exact hb k _ h0 hj
  · rw [ver_not f hI] at h
    rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) (x : G ⧸ D) with
      h1 | ⟨q', s, h1⟩ | h1
    · rw [lab_on f h1] at h; cases h
    · rw [h1, lab_pair H C f] at h
      obtain rfl := Sum.inl.inj (Sum.inr.inj h)
      obtain ⟨k, j, hj⟩ := q'
      have hi := hin k (j + 1) (by omega) hj
      cases s
      · have h2 : Cut a b c g i neg (g k * (c * b) ^ (j + 1) * a * b) :=
          Or.inl ⟨k, j + 1, by omega, hj, Or.inr rfl⟩
        refine (step_a H I C (Or.inl hi.1)).trans ?_
        exact (full_cut H I xa xb xc C h2 (H.pb _).symm).symm.trans
          (full_cut H I xa xb xc C h2 (h1.trans (H.pb _).symm))
      · have h2 : Cut a b c g i neg (g k * (c * b) ^ (j + 1) * b * a) :=
          Or.inl ⟨k, j + 1, by omega, hj, Or.inl rfl⟩
        exact ((hb k _ (by omega) hj).trans (step_a H I C (Or.inl hi.2))).trans
          (full_cut H I xa xb xc C h2 h1)
    · rw [lab_out f h1] at h
      cases h

/-- Elements with the same vertex are on one cycle, and so are all elements of the long cycle. -/
lemma reach_of_ver {x y : G} (h : (ver f x : Ver a b c D g i neg Z) = ver f y ∨
      ∃ z z', (ver f x : Ver a b c D g i neg Z) = Sum.inl z ∧
        (ver f y : Ver a b c D g i neg Z) = Sum.inl z') : Re a b c g i neg x y := by
  have key : ∀ z z', (ver f x : Ver a b c D g i neg Z) = Sum.inl z →
      (ver f y : Ver a b c D g i neg Z) = Sum.inl z' → Re a b c g i neg x y := by
    intro z z' h1 h2
    have h3 := ver_inl H I xa xb xc C f h1
    have h4 := ver_inl H I xa xb xc C f h2
    exact (long_reach H I xa xb xc C h3.1 h3.2 0).symm.trans
      (long_reach H I xa xb xc C h4.1 h4.2 0)
  rcases h with h | ⟨z, z', h1, h2⟩
  · rcases h1 : (ver f x : Ver a b c D g i neg Z) with z | q | p
    · exact key z z h1 (by rw [← h, h1])
    · exact (pair_reach H I xa xb xc C f h1).symm.trans
        (pair_reach H I xa xb xc C f (by rw [← h, h1]))
    · have hp : ∀ x : G, (ver f x : Ver a b c D g i neg Z) = Sum.inr (Sum.inr p) →
          (x : G ⧸ D) = p.1 := by
        intro x h2
        have hI : ¬ Inner b c g i x := by
          rintro ⟨k, j, h0, hj, hx⟩
          obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
          rw [ver_inner H C f (by omega) hx] at h2
          cases h2
        rw [ver_not f hI] at h2
        rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) (x : G ⧸ D) with
          h3 | ⟨q', s, h3⟩ | h3
        · rw [lab_on f h3] at h2; cases h2
        · rw [h3, lab_pair H C f] at h2; cases h2
        · rw [lab_out f h3] at h2
          rw [← Sum.inr.inj (Sum.inr.inj h2)]
      have h3 := hp x h1
      have h4 := hp y (by rw [← h, h1])
      exact full_out H I xa xb xc C (by rw [h3]; exact p.2) (h4.trans h3.symm)
  · exact key z z' h1 h2

/-! ### The results -/

/-- the vertex of an element when the long cycle is one vertex -/
noncomputable def ver₁ (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) : G → Ver a b c D g i neg Unit := ver fun _ => ()

/-- `ver₂`: the long cycle is two vertices, `true` for the third points `U_k`, `false` for the
points `P_k`. -/
noncomputable def ver₂ (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) : G → Ver a b c D g i neg Bool :=
  ver fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))

/-- **Lemma 1, the cycles.** Two elements are on one cycle iff they have the same vertex. -/
theorem ver₁_iff (x y : G) : ver₁ a b c D g i neg x = ver₁ a b c D g i neg y ↔ Re a b c g i neg x y := by
  refine ⟨fun h => reach_of_ver H I xa xb xc C _ (Or.inl h), fun h => ?_⟩
  rcases ver_reach H C (fun _ => ()) h with h | ⟨z, z', h1, h2⟩
  · exact h
  · exact h1.trans h2.symm

omit I xa xb xc [Finite G] in
lemma ver_surj' (v : Ver a b c D g i neg Z)
    (hz : ∀ z, v = Sum.inl z → ∃ x : G, ¬ Inner b c g i x ∧ OnC a b c D g i neg (x : G ⧸ D) ∧
      f (x : G ⧸ D) = z) : ∃ x, (ver f x : Ver a b c D g i neg Z) = v := by
  rcases v with z | q | ⟨p, hp⟩
  · obtain ⟨x, h1, h2, h3⟩ := hz z rfl
    exact ⟨x, by rw [ver_not f h1, lab_on f h2, h3]⟩
  · exact ⟨_, ver_inner H C f q.2.2 (Or.inl rfl)⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    refine ⟨x, ?_⟩
    rw [ver_not f, lab_out f hp]
    intro h
    obtain ⟨k, hk⟩ := InC.on H C (Inner.inC H h)
    exact hp.1 (Or.inl ⟨k, hk⟩)

omit I in
lemma g_not_inner (k : ZMod L) : ¬ Inner b c g i (g k) := by
  rintro ⟨k', j, h0, hj, h2⟩
  obtain rfl : k = k' := by
    refine C.inj _ _ ?_
    rcases h2 with h2 | h2 <;> have := congrArg (fun x : G => (x : G ⧸ D)) h2 <;>
      simpa only [H.pb, p_pow H] using this
  have t := C.turn k
  rcases h2 with h2 | h2
  · have := pow_inj (b := b) (c := c) (u := g k) (j := 0) (l := j) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; exact h2)
    omega
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [pow_b H] at h2
    exact pow_ne_c xb xc (u := g k) (v := g k) rfl (j := 0) (l := l)
      (by rw [pow_zero, mul_one]; exact h2)

omit I in
theorem ver₁_surj : Function.Surjective (ver₁ a b c D g i neg) := fun v =>
  ver_surj' H C _ v fun _ _ => ⟨g 0, g_not_inner H xa xb xc C 0, Or.inl ⟨0, rfl⟩, rfl⟩

omit I in
theorem ver₂_surj (hneg : ∃ k, neg k) : Function.Surjective (ver₂ a b c D g i neg) := fun v => by
  refine ver_surj' H C _ v fun z _ => ?_
  cases z
  · exact ⟨g 0, g_not_inner H xa xb xc C 0, Or.inl ⟨0, rfl⟩, by
      simpa using ⟨0, rfl⟩⟩
  · obtain ⟨k, hk⟩ := hneg
    refine ⟨nxt a b c g i k, fun h => ?_, Or.inr ⟨k, hk, rfl⟩, ?_⟩
    · obtain ⟨l, hl⟩ := InC.on H C (Inner.inC H h)
      exact C.third k l hk hl
    · simpa using fun l => C.third k l hk

/-- **The two directions of the long cycle.** With the long cycle as two vertices, one for the
points `U_k`, where the letter `b` is left out, and one for the points `P_k`, where `c` is left
out, the 2-factor is as `Split` wants it, for every set `S` of untouched hexagons. -/
theorem split (hneg : ∃ k, neg k) {S : Finset G}
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) :
    Split a b c (col0 a b c g i neg) (ver₂ a b c D g i neg) (Sum.inl true) (Sum.inl false)
      (fun x => ¬ ∃ k, (x : G ⧸ D) = g k) S := by
  have hnI : ∀ {x}, col0 a b c g i neg x = a → ¬ Inner b c g i x := fun {x} h h' => by
    rw [col_c H C (Inner.inC H h')] at h; exact I.ac h.symm
  have hl : ∀ {x : G} {z}, ver₂ a b c D g i neg x = Sum.inl z →
      decide (¬ ∃ k, (x : G ⧸ D) = g k) = z := fun {x z} h => by
    have h1 := ver_inl H I xa xb xc C _ h
    unfold ver₂ at h
    rw [ver_not _ h1.1, lab_on _ h1.2] at h
    exact Sum.inl.inj h
  refine ⟨fun x y h => reach_of_ver H I xa xb xc C _ (Or.inl h), fun x y h => ?_, fun x _ => ?_,
    fun x _ => ?_, fun x hx => ?_, ?_, fun x h => by simpa using hl h, fun x h => by simpa using hl h,
    fun e he e' he' x hx y hy h => ?_, hfree⟩
  · refine (ver_reach H C _ h).imp id ?_
    rintro ⟨z, z', h1, h2⟩
    unfold ver₂
    rw [h1, h2]
    cases z <;> cases z' <;> simp
  · rw [H.pb]
  · rw [pc H]
  · by_cases h1 : InC b c g i x
    · rw [col_c H C h1]
      simpa [I.bc.symm] using InC.on H C h1
    · by_cases h2 : InB a b c g i neg x
      · rw [col_b H C h2]
        obtain ⟨u, hu, h3, -⟩ := InB.pt H C h2
        simpa [h3] using Cut.not_P H C hu
      · exact absurd (col_a h1 h2) hx
  · obtain ⟨x, hx⟩ := ver₂_surj H xa xb xc C hneg (Sum.inl true)
    obtain ⟨y, hy⟩ := ver₂_surj H xa xb xc C hneg (Sum.inl false)
    exact ⟨x, y, hx, hy, reach_of_ver H I xa xb xc C _ (Or.inr ⟨_, _, hx, hy⟩)⟩
  · have h1 := hnI (hfree e he x hx)
    have h2 := hnI (hfree e' he' y hy)
    unfold ver₂ at h
    rw [ver_not _ h1, ver_not _ h2] at h
    have key : ∀ x y : G, (lab (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) (x : G ⧸ D) :
        Ver a b c D g i neg Bool) = lab (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) (y : G ⧸ D) →
        (∃ k, (x : G ⧸ D) = g k) → ∃ k, (y : G ⧸ D) = g k := by
      intro x y h h3
      rw [lab_on _ (Or.inl h3)] at h
      have h4 := lab_inl _ h.symm
      rw [lab_on _ h4] at h
      have h5 := Sum.inl.inj h
      simpa [h3] using h5
    exact not_congr ⟨key x y h, key y x h.symm⟩

end

end OddOrders
