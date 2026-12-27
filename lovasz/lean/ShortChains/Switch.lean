import ShortChains.Curve

/-! The 2-factor of a curve in which an outer point may lie on several exploded hexagons
(`SHORT_CHAINS.md`, Lemma 2). The 2-factor `col0` is the one of `OddOrders.Switch`; here the
exploded hexagons only have to miss the points `P_k`. -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- What the 2-factor needs. -/
structure Cv (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (L : ℕ) (g : ZMod L → G)
    (i : ZMod L → ℕ) (neg : ZMod L → Prop) : Prop extends Bas a b c D χ L g i neg where
  third : ∀ k l, neg k → ((nxt a b c g i k : G) : G ⧸ D) ≠ g l
  /-- the two other points of an exploded hexagon are not among the `P_l` -/
  nbP : ∀ k j, 0 < j → j ≤ i k → ∀ s l, ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) ≠ g l

section
variable (H : Pts a b c D) (C : Cv a b c D χ L g i neg)
include H C

lemma InC.on {x : G} (h : InC b c g i x) : ∃ k, (x : G ⧸ D) = g k := by
  obtain ⟨k, j, -, rfl | rfl⟩ := h
  · exact ⟨k, p_pow H _ _⟩
  · exact ⟨k, by rw [pc H, p_pow H]⟩

lemma Cut.not_P {u : G} (h : Cut a b c g i neg u) (k : ZMod L) : (u : G ⧸ D) ≠ g k := by
  rcases h with ⟨k', j, h0, hj, rfl | rfl⟩ | ⟨k', h1, rfl⟩
  · exact C.nbP k' j h0 hj true k
  · rw [H.pb]; exact C.nbP k' j h0 hj false k
  · exact C.third _ _ h1

lemma InB.pt {x : G} (h : InB a b c g i neg x) :
    ∃ u, Cut a b c g i neg u ∧ (x : G ⧸ D) = u ∧ (x = u ∨ x = u * b) := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  exacts [⟨_, hu, rfl, Or.inl rfl⟩, ⟨_, hu, H.pb _, Or.inr rfl⟩]

lemma not_both {x : G} (h : InB a b c g i neg x) : ¬ InC b c g i x := by
  intro h'
  obtain ⟨u, hu, h1, -⟩ := InB.pt H C h
  obtain ⟨k, h2⟩ := InC.on H C h'
  exact Cut.not_P H C hu k (h1.symm.trans h2)

lemma col_c {x : G} (h : InC b c g i x) : col0 a b c g i neg x = c := by
  unfold col0; rw [ite_eq_left h]

lemma col_b {x : G} (h : InB a b c g i neg x) : col0 a b c g i neg x = b := by
  unfold col0; rw [ite_eq_right (not_both H C h), ite_eq_left h]

omit H C in
lemma col_a {x : G} (h : ¬ InC b c g i x) (h' : ¬ InB a b c g i neg x) :
    col0 a b c g i neg x = a := by
  unfold col0; rw [ite_eq_right h, ite_eq_right h']

omit C in
lemma InC.mul_c {x : G} (h : InC b c g i x) : InC b c g i (x * c) := by
  obtain ⟨k, j, hj, rfl | rfl⟩ := h
  exacts [⟨k, j, hj, Or.inr rfl⟩, ⟨k, j, hj, Or.inl (cc H _)⟩]

omit C in
lemma InB.mul_b {x : G} (h : InB a b c g i neg x) : InB a b c g i neg (x * b) := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  exacts [⟨_, hu, Or.inr rfl⟩, ⟨_, hu, Or.inl (H.bb _)⟩]

/-- The `a`-edges of the changed elements lead to changed elements. -/
lemma act_a {x : G} (h : InC b c g i x ∨ InB a b c g i neg x) :
    InC b c g i (x * a) ∨ InB a b c g i neg (x * a) := by
  have e1 : ∀ y : G, y * b * a * b * a = y * a * b := fun y => by rw [← H.aba, H.aa]
  rcases h with ⟨k, j, hj, rfl | rfl⟩ | ⟨u, ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, hk, rfl⟩, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pow_zero, mul_one]
      have hk : k - 1 + 1 = k := by ring
      by_cases h1 : neg (k - 1)
      · have h2 := C.next' _ h1
        rw [hk] at h2
        rw [h2, H.aa]
        exact Or.inr ⟨_, Or.inr ⟨_, h1, rfl⟩, Or.inr rfl⟩
      · have h2 := C.next _ h1
        rw [hk] at h2
        rw [h2, nxt, H.aa]
        exact Or.inl ⟨k - 1, i (k - 1), le_rfl, Or.inr (pow_b H _ _)⟩
    · exact Or.inr ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, Or.inr (H.bb _).symm⟩
  · rw [← pow_b H]
    rcases Nat.lt_or_ge j (i k) with h1 | h1
    · exact Or.inr ⟨_, Or.inl ⟨k, j + 1, by omega, h1, Or.inl rfl⟩, Or.inl rfl⟩
    · obtain rfl : j = i k := le_antisymm hj h1
      by_cases h2 : neg k
      · exact Or.inr ⟨_, Or.inr ⟨k, h2, rfl⟩, Or.inl rfl⟩
      · exact Or.inl ⟨k + 1, 0, by omega, Or.inl (by rw [C.next k h2, pow_zero, mul_one]; rfl)⟩
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [H.aa]
    exact Or.inl ⟨k, l, by omega, Or.inr (pow_b H _ _)⟩
  · rw [e1]
    exact Or.inr ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, Or.inl rfl⟩
  · rw [H.aba]
    exact Or.inr ⟨_, Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩, Or.inr rfl⟩
  · rw [H.bb, H.aa]
    exact Or.inl ⟨k, j, hj, Or.inl rfl⟩
  · rw [nxt, H.aa]
    exact Or.inl ⟨k, i k, le_rfl, Or.inr (pow_b H _ _)⟩
  · rw [← C.next' k hk]
    exact Or.inl ⟨k + 1, 0, by omega, Or.inl (by rw [pow_zero, mul_one])⟩

/-- **The 2-factor is a 2-factor.** -/
theorem col0_valid : Valid a b c (col0 a b c g i neg) := by
  intro x
  by_cases h1 : InC b c g i x
  · rw [col_c H C h1, col_c H C (InC.mul_c H h1)]; simp
  by_cases h2 : InB a b c g i neg x
  · rw [col_b H C h2, col_b H C (InB.mul_b H h2)]; simp
  · rw [col_a h1 h2]
    refine ⟨by simp, ?_⟩
    have h3 : ¬ (InC b c g i (x * a) ∨ InB a b c g i neg (x * a)) := fun h => by
      have := act_a H C h
      rw [H.aa] at this
      tauto
    push Not at h3
    exact col_a h3.1 h3.2

end

/-! ### Parts of cycles -/

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (C : Cv a b c D χ L g i neg)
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
    (h2 : ∀ j, j + 1 < n → Re a b c g i neg (u * (c * b) ^ j * c) (u * (c * b) ^ j * c * b))
    {j : ℕ} (hj : j < n) :
    Re a b c g i neg u (u * (c * b) ^ j) ∧ Re a b c g i neg u (u * (c * b) ^ j * c) := by
  induction j with
  | zero =>
    have := step_c H I C (h1 0 hj)
    rw [pow_zero, mul_one] at this ⊢
    exact ⟨.refl _, this⟩
  | succ j ih =>
    have h3 := (ih (by omega)).2.trans (h2 j hj)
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

/-- All elements of a point are on one cycle, if the two ends of each cut edge at it are. -/
lemma full_heal {u x : G} (hP : ∀ k, (u : G ⧸ D) ≠ g k)
    (h : ∀ v, Cut a b c g i neg v → (v : G ⧸ D) = u → Re a b c g i neg v (v * b))
    (hx : (x : G ⧸ D) = u) : Re a b c g i neg u x := by
  obtain ⟨j, hj, hx'⟩ := mem_coset H hx
  have := arc H I C (u := u) (n := orderOf (c * b)) (fun j _ h2 => by
      obtain ⟨k, hk⟩ := InC.on H C h2
      exact hP k (by rw [← hk, p_pow H])) (fun j hj => by
    by_cases h2 : InB a b c g i neg (u * (c * b) ^ j * c)
    · obtain ⟨u', hu', h3, h4⟩ := InB.pt H C h2
      have h5 := h u' hu' (by rw [← h3, pc H, p_pow H])
      rcases h4 with h4 | h4 <;> rw [h4]
      · exact h5
      · rw [H.bb]; exact h5.symm
    · exact step_b H I C h2) hj
  rcases hx' with rfl | rfl
  exacts [this.1, this.2]

/-- All elements of a point with exactly one cut edge are on one cycle. -/
lemma full_cut {u x : G} (h : Cut a b c g i neg u)
    (huni : ∀ v, Cut a b c g i neg v → (v : G ⧸ D) = u → v = u) (hx : (x : G ⧸ D) = u) :
    Re a b c g i neg u x := by
  have h1 : ∀ y : G, (y : G ⧸ D) = u → ¬ InC b c g i y := by
    intro y hy h'
    obtain ⟨k, hk⟩ := InC.on H C h'
    exact Cut.not_P H C h k (hy.symm.trans hk)
  obtain ⟨j, hj, hx'⟩ := mem_coset H hx
  have := arc H I C (u := u) (n := orderOf (c * b)) (fun j _ => h1 _ (p_pow H _ _))
    (fun j hj => step_b H I C fun h2 => by
    obtain ⟨u', hu', h3, h4⟩ := InB.pt H C h2
    obtain rfl := huni _ hu' (by rw [← h3, pc H, p_pow H])
    rcases h4 with h4 | h4
    · exact pow_ne_c xb xc (u := u') (v := u') rfl (j := 0) (l := j) (by rw [h4]; simp)
    · rw [mul_b_last H u'] at h4
      have := pow_inj (by omega) (by have := orderOf_pos (c * b); omega) (mul_right_cancel h4)
      omega) hj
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
      (fun l hl => step_b H I C (hB _ (by rw [pc H, p_pow H, p_pow H]))) (j := j - (i k + 1)) (by omega)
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

/-- The two ends of an exploded hexagon: the cut edges at them are joined to each other. -/
lemma band_ends {k : ZMod L} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) :
    Re a b c g i neg (g k * (c * b) ^ j * a) (g k * (c * b) ^ j) ∧
    Re a b c g i neg (g k * (c * b) ^ j * a) (g k * (c * b) ^ j * b * a) ∧
    Re a b c g i neg (g k * (c * b) ^ j * a * b) (g k * (c * b) ^ j * b * a * b) := by
  have i1 : InC b c g i (g k * (c * b) ^ j) := ⟨k, j, hj, Or.inl rfl⟩
  have i2 : InC b c g i (g k * (c * b) ^ j * b) := by
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    exact ⟨k, l, by omega, Or.inr (pow_b H _ _)⟩
  have e1 := step_a H I C (Or.inl i1)
  have e2 := step_a H I C (Or.inl i2)
  have e3 := step_b H I C fun h => not_both H C h i1
  have e4 := step_a H I C (x := g k * (c * b) ^ j * a * b)
    (Or.inr ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, Or.inl rfl⟩)
  rw [H.aba] at e4
  exact ⟨e1.symm, (e1.symm.trans e3).trans e2, e4⟩

end

end ShortChains
