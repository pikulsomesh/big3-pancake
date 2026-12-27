import Reflection.Cycles

/-! The number of cycles of the 2-factor of the curve is odd if the number of points is even
(`ODD_OVERLAP.md`, Lemma 5 (iii)). The proof compares signs of permutations. -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

def atP (D : Subgroup G) (g : ZMod 2 → G) (x : G) : Prop := ∃ k, (x : G ⧸ D) = g k

def Ex (a b c : G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (x : G) : Prop :=
  ∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b x = hx a b (g k * (c * b) ^ j)

/-- The exit of `P_k`. -/
def ou (b c : G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (k : ZMod 2) : G := g k * (c * b) ^ (i k + 1) * b

noncomputable def f2 (b c : G) (D : Subgroup G) (g : ZMod 2 → G) (x : G) : G :=
  if atP D g x then x * b else x * c

noncomputable def f1 (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (x : G) : G :=
  if InC b c g i x ∨ InB a b c g i neg x then x * a else if atP D g x then x * c else x * b

noncomputable def f1' (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (x : G) : G :=
  if Ex a b c g i x then x * b else f1 a b c D g i neg x

noncomputable def f1'' (b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (x : G) : G :=
  if h : ∃ k, x = g k then ou b c g i h.choose else
  if h : ∃ k, x = ou b c g i k then g h.choose else
  if Inner b c g i x then x * b else if atP D g x then x * c else x * b

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R

lemma ou_p (k : ZMod 2) : ((ou b c g i k : G) : G ⧸ D) = g k := by rw [ou, H.pb, p_pow H]

lemma ou_chi (k : ZMod 2) : χ (ou b c g i k) = -1 := by
  rw [ou, chi_b xb, chi_pow xb xc, R.sign]

lemma inner_p {k : ZMod 2} {j : ℕ} {x : G} (h : x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * b) :
    (x : G ⧸ D) = g k := by
  rcases h with rfl | rfl
  exacts [p_pow H _ _, by rw [H.pb, p_pow H]]

lemma g_not_inner (k : ZMod 2) : ¬ Inner b c g i (g k) := by
  rintro ⟨k', j, h0, hj, h⟩
  obtain rfl := R.inj _ _ (inner_p H xb xc E R h)
  have t := R.turn k
  rcases h with h | h
  · have := pow_inj (b := b) (c := c) (u := g k) (j := 0) (l := j) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; exact h)
    omega
  · have := congrArg χ h
    rw [chi_b xb, chi_pow xb xc, R.sign] at this
    exact absurd this (by decide)

lemma ou_not_inner (k : ZMod 2) : ¬ Inner b c g i (ou b c g i k) := by
  rintro ⟨k', j, h0, hj, h⟩
  obtain rfl := R.inj _ _ ((ou_p H xb xc E R k).symm.trans (inner_p H xb xc E R h))
  have t := R.turn k
  rcases h with h | h
  · have := congrArg χ h
    rw [ou_chi H xb xc E R, chi_pow xb xc, R.sign] at this
    exact absurd this (by decide)
  · have := pow_inj (by omega) (by omega) (mul_right_cancel h)
    omega

lemma inC_iff {x : G} : InC b c g i x ↔
    (∃ k, x = g k) ∨ (∃ k, x = ou b c g i k) ∨ Inner b c g i x := by
  constructor
  · rintro ⟨k, j, hj, h | h⟩
    · rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact Or.inl ⟨k, by rw [h, pow_zero, mul_one]⟩
      · exact Or.inr (Or.inr ⟨k, j, h0, hj, Or.inl h⟩)
    · rw [← pow_b H] at h
      rcases Nat.lt_or_ge j (i k) with h1 | h1
      · exact Or.inr (Or.inr ⟨k, j + 1, by omega, h1, Or.inr h⟩)
      · obtain rfl : j = i k := le_antisymm hj h1
        exact Or.inr (Or.inl ⟨k, h⟩)
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩ | h)
    · exact ⟨k, 0, by omega, Or.inl (by rw [pow_zero, mul_one])⟩
    · exact ⟨k, i k, le_rfl, Or.inr (pow_b H _ _)⟩
    · exact Inner.inC H h

lemma inC_atP {x : G} (h : InC b c g i x) : atP D g x := InC.on H (cv H xb xc E R) h

lemma inB_atP {x : G} (h : InB a b c g i neg x) : ¬ atP D g x := by
  obtain ⟨u, hu, h1, -⟩ := InB.pt H (cv H xb xc E R) h
  rintro ⟨k, hk⟩
  exact Cut.not_P H (cv H xb xc E R) hu k (h1.symm.trans hk)

omit H xb xc E R in
lemma inner_ex (H : Pts a b c D) {x : G} (h : Inner b c g i x) : Ex a b c g i x := by
  obtain ⟨k, j, h0, hj, h⟩ := h
  refine ⟨k, j, h0, hj, ?_⟩
  rcases h with rfl | rfl
  exacts [rfl, hx_b H _]

lemma ex_atP {x : G} (h : Ex a b c g i x) (hp : atP D g x) : Inner b c g i x := by
  obtain ⟨k, j, h0, hj, h⟩ := h
  rcases hx_pts H h with h1 | ⟨s, h1⟩
  · exact ⟨k, j, h0, hj, h1⟩
  · obtain ⟨l, hl⟩ := hp
    exact absurd (Or.inl ⟨l, h1.symm.trans hl⟩) (exOff H xb xc E R h0 hj s)

lemma ex_in {x : G} (h : Ex a b c g i x) : InC b c g i x ∨ InB a b c g i neg x := by
  obtain ⟨k, j, h0, hj, h⟩ := h
  rcases hx_pts H h with h1 | ⟨s, h1⟩
  · exact Or.inl (Inner.inC H ⟨k, j, h0, hj, h1⟩)
  · right
    rcases same H (x := nb a b (g k * (c * b) ^ j) s) (y := x) (by rw [hx_nb H, h]) h1.symm with
      h2 | h2 <;> cases s
    · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, Or.inr (by rw [h2, H.bb]; rfl)⟩
    · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩, Or.inl h2⟩
    · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, Or.inl h2⟩
    · exact ⟨_, Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩, Or.inr h2⟩

/-- The cut edges that are not on exploded hexagons are at the third points. -/
lemma inB_ex {x : G} (h : InB a b c g i neg x) (h' : ¬ Ex a b c g i x) :
    ∃ k, neg k ∧ (x = nxt a b c g i k ∨ x = nxt a b c g i k * b) := by
  obtain ⟨u, hu, h1⟩ := h
  rcases cut_form H hu with ⟨k, hk, rfl⟩ | ⟨k, j, s, h0, hj, -, h5, -⟩
  · exact ⟨k, hk, h1⟩
  · refine absurd ⟨k, j, h0, hj, ?_⟩ h'
    rcases h1 with rfl | rfl
    exacts [h5, by rw [hx_b H, h5]]

/-! ### The pairings -/

lemma f1_in {x : G} (h : InC b c g i x ∨ InB a b c g i neg x) : f1 a b c D g i neg x = x * a := by
  unfold f1; rw [ite_eq_left h]

lemma f1_P {x : G} (h : ¬ InC b c g i x) (h' : atP D g x) : f1 a b c D g i neg x = x * c := by
  unfold f1
  rw [ite_eq_right fun h1 => h1.elim h fun h1 => inB_atP H xb xc E R h1 h', ite_eq_left h']

lemma f1_out {x : G} (h : ¬ InB a b c g i neg x) (h' : ¬ atP D g x) :
    f1 a b c D g i neg x = x * b := by
  unfold f1
  rw [ite_eq_right fun h1 => h1.elim (fun h1 => h' (inC_atP H xb xc E R h1)) h, ite_eq_right h']

lemma atP_b {x : G} : atP D g (x * b) ↔ atP D g x := by unfold atP; rw [H.pb]
lemma atP_c {x : G} : atP D g (x * c) ↔ atP D g x := by unfold atP; rw [pc H]

lemma inC_c {x : G} : InC b c g i (x * c) ↔ InC b c g i x :=
  ⟨fun h => by have := ShortChains.InC.mul_c H h; rwa [cc H] at this, ShortChains.InC.mul_c H⟩
lemma inB_b {x : G} : InB a b c g i neg (x * b) ↔ InB a b c g i neg x :=
  ⟨fun h => by have := ShortChains.InB.mul_b H h; rwa [H.bb] at this, ShortChains.InB.mul_b H⟩

lemma kinds2 (x : G) : (InC b c g i x ∨ InB a b c g i neg x) ∨ (¬ InC b c g i x ∧ atP D g x) ∨
    (¬ InB a b c g i neg x ∧ ¬ atP D g x) := by
  by_cases h1 : InC b c g i x
  · exact Or.inl (Or.inl h1)
  by_cases h2 : InB a b c g i neg x
  · exact Or.inl (Or.inr h2)
  by_cases h3 : atP D g x
  exacts [Or.inr (Or.inl ⟨h1, h3⟩), Or.inr (Or.inr ⟨h2, h3⟩)]

include xa in
lemma mat_f1 : Mat χ (f1 a b c D g i neg) := by
  constructor
  · intro x
    rcases kinds2 H xb xc E R x with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [f1_in H xb xc E R h, f1_in H xb xc E R (act_a H (cv H xb xc E R) h), H.aa]
    · rw [f1_P H xb xc E R h h', f1_P H xb xc E R (by rwa [inC_c H xb xc E R])
        ((atP_c H xb xc E R).2 h'), cc H]
    · rw [f1_out H xb xc E R h h', f1_out H xb xc E R (by rwa [inB_b H xb xc E R])
        (by rwa [atP_b H xb xc E R]), H.bb]
  · intro x
    unfold f1; split_ifs <;> simp [xa, xb, xc]

lemma ex_a {x : G} : Ex a b c g i (x * a) ↔ Ex a b c g i x := by unfold Ex; rw [hx_a H]
lemma ex_b {x : G} : Ex a b c g i (x * b) ↔ Ex a b c g i x := by unfold Ex; rw [hx_b H]

lemma f1'_ex {x : G} (h : Ex a b c g i x) : f1' a b c D g i neg x = x * b := by
  unfold f1'; rw [ite_eq_left h]
lemma f1'_not {x : G} (h : ¬ Ex a b c g i x) : f1' a b c D g i neg x = f1 a b c D g i neg x := by
  unfold f1'; rw [ite_eq_right h]

lemma ex_f1 {x : G} (h : ¬ Ex a b c g i x) : ¬ Ex a b c g i (f1 a b c D g i neg x) := by
  rcases kinds2 H xb xc E R x with h1 | ⟨h1, h'⟩ | ⟨h1, h'⟩
  · rwa [f1_in H xb xc E R h1, ex_a H xb xc E R]
  · rw [f1_P H xb xc E R h1 h']
    exact fun h2 => h1 ((inC_c H xb xc E R).1
      (Inner.inC H (ex_atP H xb xc E R h2 ((atP_c H xb xc E R).2 h'))))
  · rwa [f1_out H xb xc E R h1 h', ex_b H xb xc E R]

include xa in
lemma mat_f1' : Mat χ (f1' a b c D g i neg) := by
  have M := mat_f1 H xa xb xc E R
  constructor
  · intro x
    by_cases h : Ex a b c g i x
    · rw [f1'_ex H xb xc E R h, f1'_ex H xb xc E R ((ex_b H xb xc E R).2 h), H.bb]
    · rw [f1'_not H xb xc E R h, f1'_not H xb xc E R (ex_f1 H xb xc E R h), M.inv]
  · intro x
    unfold f1'; split_ifs
    · rw [chi_b xb]
    · exact M.col x

lemma mat_f2 : Mat χ (f2 b c D g) := by
  constructor
  · intro x
    by_cases h : atP D g x
    · unfold f2; rw [ite_eq_left h, ite_eq_left ((atP_b H xb xc E R).2 h), H.bb]
    · unfold f2; rw [ite_eq_right h, ite_eq_right (by rwa [atP_c H xb xc E R]), cc H]
  · intro x
    unfold f2; split_ifs <;> simp [xb, xc]

/-- The first step: rotations of the exploded hexagons. -/
lemma step1 (x : G) : let f := fun x => f1' a b c D g i neg (f1 a b c D g i neg x)
    f (f (f x)) = x := by
  intro f
  by_cases h : Ex a b c g i x
  · have key : ∀ y, Ex a b c g i y → f y = y * a * b ∧ Ex a b c g i (y * a * b) := fun y hy => by
      have h1 := (ex_a H xb xc E R).2 hy
      refine ⟨?_, (ex_b H xb xc E R).2 h1⟩
      simp only [f]
      rw [f1_in H xb xc E R (ex_in H xb xc E R hy), f1'_ex H xb xc E R h1]
    obtain ⟨e1, h1⟩ := key x h
    obtain ⟨e2, h2⟩ := key _ h1
    rw [e1, e2, (key _ h2).1]
    rw [H.aba, H.bb, H.bb, H.aa]
  · have e : f x = x := by
      simp only [f]
      by_cases h1 : InC b c g i x ∨ InB a b c g i neg x
      · rw [f1_in H xb xc E R h1, f1'_not H xb xc E R (by rwa [ex_a H xb xc E R]),
          f1_in H xb xc E R (act_a H (cv H xb xc E R) h1), H.aa]
      · rw [f1'_not H xb xc E R (ex_f1 H xb xc E R h)]
        rcases (kinds2 H xb xc E R x).resolve_left h1 with ⟨h2, h'⟩ | ⟨h2, h'⟩
        · rw [f1_P H xb xc E R h2 h', f1_P H xb xc E R (by rwa [inC_c H xb xc E R])
            ((atP_c H xb xc E R).2 h'), cc H]
        · rw [f1_out H xb xc E R h2 h', f1_out H xb xc E R (by rwa [inB_b H xb xc E R])
            (by rwa [atP_b H xb xc E R]), H.bb]
    rw [e, e, e]

/-! ### The third pairing keeps the points -/

lemma g_ne_ou (k l : ZMod 2) : g k ≠ ou b c g i l := fun h => by
  have := congrArg χ h
  rw [ou_chi H xb xc E R, R.sign] at this
  exact absurd this (by decide)

lemma f1''_g (k : ZMod 2) : f1'' b c D g i (g k) = ou b c g i k := by
  have h : ∃ l, g k = g l := ⟨k, rfl⟩
  unfold f1''
  rw [dite_eq_left h]
  congr 1
  exact (R.inj _ _ (congrArg _ h.choose_spec)).symm

lemma f1''_o (k : ZMod 2) : f1'' b c D g i (ou b c g i k) = g k := by
  have h : ∃ l, ou b c g i k = ou b c g i l := ⟨k, rfl⟩
  have h' : ¬ ∃ l, ou b c g i k = g l := fun ⟨l, hl⟩ => g_ne_ou H xb xc E R l k hl.symm
  unfold f1''
  rw [dite_eq_right h', dite_eq_left h]
  congr 1
  have := congrArg (fun x : G => (x : G ⧸ D)) h.choose_spec
  simp only [ou_p H xb xc E R] at this
  exact (R.inj _ _ this).symm

lemma f1''_inner {x : G} (h : Inner b c g i x) : f1'' b c D g i x = x * b := by
  unfold f1''
  rw [dite_eq_right (by rintro ⟨k, rfl⟩; exact g_not_inner H xb xc E R k h),
    dite_eq_right (by rintro ⟨k, rfl⟩; exact ou_not_inner H xb xc E R k h), ite_eq_left h]

lemma f1''_P {x : G} (h : ¬ InC b c g i x) (h' : atP D g x) : f1'' b c D g i x = x * c := by
  rw [inC_iff H xb xc E R] at h
  push Not at h
  unfold f1''
  rw [dite_eq_right (by push Not; exact h.1), dite_eq_right (by push Not; exact h.2.1),
    ite_eq_right h.2.2, ite_eq_left h']

lemma f1''_out {x : G} (h' : ¬ atP D g x) : f1'' b c D g i x = x * b := by
  have h : ¬ InC b c g i x := fun h => h' (inC_atP H xb xc E R h)
  rw [inC_iff H xb xc E R] at h
  push Not at h
  unfold f1''
  rw [dite_eq_right (by push Not; exact h.1), dite_eq_right (by push Not; exact h.2.1),
    ite_eq_right h.2.2, ite_eq_right h']

lemma kinds3 (x : G) : (∃ k, x = g k) ∨ (∃ k, x = ou b c g i k) ∨ Inner b c g i x ∨
    (¬ InC b c g i x ∧ atP D g x) ∨ ¬ atP D g x := by
  by_cases h1 : InC b c g i x
  · rcases (inC_iff H xb xc E R).1 h1 with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  by_cases h3 : atP D g x
  exacts [Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))), Or.inr (Or.inr (Or.inr (Or.inr h3)))]

lemma mat_f1'' : Mat χ (f1'' b c D g i) := by
  constructor
  · intro x
    rcases kinds3 H xb xc E R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
    · rw [f1''_g H xb xc E R, f1''_o H xb xc E R]
    · rw [f1''_o H xb xc E R, f1''_g H xb xc E R]
    · rw [f1''_inner H xb xc E R h, f1''_inner H xb xc E R ((Inner.mul_b H).2 h), H.bb]
    · rw [f1''_P H xb xc E R h h', f1''_P H xb xc E R (by rwa [inC_c H xb xc E R])
        ((atP_c H xb xc E R).2 h'), cc H]
    · rw [f1''_out H xb xc E R h, f1''_out H xb xc E R (by rwa [atP_b H xb xc E R]), H.bb]
  · intro x
    rcases kinds3 H xb xc E R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
    · rw [f1''_g H xb xc E R, ou_chi H xb xc E R, R.sign]
    · rw [f1''_o H xb xc E R, ou_chi H xb xc E R, R.sign, neg_neg]
    · rw [f1''_inner H xb xc E R h, chi_b xb]
    · rw [f1''_P H xb xc E R h h', map_mul, xc, mul_neg, mul_one]
    · rw [f1''_out H xb xc E R h, chi_b xb]

/-- `f1''` keeps the points. -/
lemma f1''_p (x : G) : ((f1'' b c D g i x : G) : G ⧸ D) = x := by
  rcases kinds3 H xb xc E R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
  · rw [f1''_g H xb xc E R, ou_p H xb xc E R]
  · rw [f1''_o H xb xc E R, ou_p H xb xc E R]
  · rw [f1''_inner H xb xc E R h, H.pb]
  · rw [f1''_P H xb xc E R h h', pc H]
  · rw [f1''_out H xb xc E R h, H.pb]

/-- The second step on the elements of colour 1: the two entries are exchanged, through the third
points if there are any; nothing else is moved. -/
lemma step2 : (∀ k, neg k → f1' a b c D g i neg (f1'' b c D g i (g k)) = nxt a b c g i k ∧
      f1' a b c D g i neg (f1'' b c D g i (nxt a b c g i k)) = g (k + 1)) ∧
    (∀ k, ¬ neg k → f1' a b c D g i neg (f1'' b c D g i (g k)) = g (k + 1)) ∧
    ∀ x, χ x = 1 → (∀ k, x ≠ g k) → (∀ k, neg k → x ≠ nxt a b c g i k) →
      f1' a b c D g i neg (f1'' b c D g i x) = x := by
  have C := cv H xb xc E R
  have e1 : ∀ k, f1' a b c D g i neg (f1'' b c D g i (g k)) = nxt a b c g i k := fun k => by
    have h1 : InC b c g i (ou b c g i k) := (inC_iff H xb xc E R).2 (Or.inr (Or.inl ⟨k, rfl⟩))
    rw [f1''_g H xb xc E R, f1'_not H xb xc E R fun h => ou_not_inner H xb xc E R k
      (ex_atP H xb xc E R h ⟨k, ou_p H xb xc E R k⟩), f1_in H xb xc E R (Or.inl h1)]
    rfl
  have nP : ∀ k, neg k → ¬ atP D g (nxt a b c g i k) := fun k hk ⟨l, hl⟩ => C.third k l hk hl
  have nE : ∀ k, neg k → ¬ Ex a b c g i (nxt a b c g i k) := by
    rintro k hk ⟨k', j, h0, hj, h⟩
    rw [nxt_nb, hx_nb H] at h
    have t := R.turn k
    have := ex_inj2 H xb xc E R h0 hj (k' := k) (j' := i k + 1) (by omega) h.symm
    obtain ⟨rfl, h⟩ := this
    omega
  refine ⟨fun k hk => ⟨e1 k, ?_⟩, fun k hk => by rw [e1, R.next k hk], fun x hx' hg hU => ?_⟩
  · rw [f1''_out H xb xc E R (nP k hk), f1'_not H xb xc E R (by
      rw [ex_b H xb xc E R]; exact nE k hk), f1_in H xb xc E R (Or.inr
      ⟨_, Or.inr ⟨k, hk, rfl⟩, Or.inr rfl⟩), R.next' k hk]
  · rcases kinds3 H xb xc E R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
    · exact absurd rfl (hg k)
    · rw [ou_chi H xb xc E R] at hx'; exact absurd hx' (by decide)
    · rw [f1''_inner H xb xc E R h, f1'_ex H xb xc E R
        ((ex_b H xb xc E R).2 (inner_ex H h)), H.bb]
    · have h1 : ¬ InC b c g i (x * c) := by rwa [inC_c H xb xc E R]
      have h2 := (atP_c H xb xc E R).2 h'
      rw [f1''_P H xb xc E R h h', f1'_not H xb xc E R
        (fun h3 => h1 (Inner.inC H (ex_atP H xb xc E R h3 h2))), f1_P H xb xc E R h1 h2, cc H]
    · rw [f1''_out H xb xc E R h]
      by_cases h1 : Ex a b c g i x
      · rw [f1'_ex H xb xc E R ((ex_b H xb xc E R).2 h1), H.bb]
      · have h2 : ¬ InB a b c g i neg x := fun h2 => by
          obtain ⟨k, hk, h3 | h3⟩ := inB_ex H xb xc E R h2 h1
          · exact hU k hk h3
          · have h4 := cut_sg H (χ := χ) (by
              have := H.braid
              have h5 := congrArg χ this
              simp only [map_mul, xb] at h5
              rcases Int.units_eq_one_or (χ a) with h6 | h6
              · rw [h6] at h5; exact absurd h5 (by decide)
              · exact h6) xb xc R (Or.inr ⟨k, hk, rfl⟩)
            rw [h3, chi_b xb, h4] at hx'
            exact absurd hx' (by decide)
        rw [f1'_not H xb xc E R (by rwa [ex_b H xb xc E R]), f1_out H xb xc E R
          (by rwa [inB_b H xb xc E R]) (by rwa [atP_b H xb xc E R]), H.bb]

/-! ### The symmetry -/

lemma sym_f {s : G} (hs : ∀ k, s * g k = g (k + 1)) :
    (∀ x, atP D g (s * x) ↔ atP D g x) ∧ ∀ x, f1'' b c D g i (s * x) = s * f1'' b c D g i x := by
  have hp : ∀ {x : G} {k}, (x : G ⧸ D) = g k → ((s * x : G) : G ⧸ D) = g (k + 1) := fun {x k} h => by
    rw [← hs]
    refine QuotientGroup.eq.2 ?_
    have := QuotientGroup.eq.1 h
    simpa [mul_assoc] using this
  have s2 : ∀ x, s * (s * x) = x := fun x => by
    have : s * s = 1 := by
      have h1 := hs (0 + 1)
      rw [← hs 0, (u1 0).2, ← mul_assoc] at h1
      exact mul_eq_right.1 h1
    rw [← mul_assoc, this, one_mul]
  have up : ∀ (Q : G → Prop), (∀ x, Q x → Q (s * x)) → ∀ x, Q (s * x) ↔ Q x := fun Q h x =>
    ⟨fun h1 => by have := h _ h1; rwa [s2] at this, h x⟩
  have k1 : ∀ x, atP D g (s * x) ↔ atP D g x := up _ fun x ⟨k, hk⟩ => ⟨k + 1, hp hk⟩
  have ho : ∀ k, s * ou b c g i k = ou b c g i (k + 1) := fun k => by
    rw [ou, ou, R.si, ← hs]; simp only [mul_assoc]
  have k2 : ∀ x, Inner b c g i (s * x) ↔ Inner b c g i x := up _ fun x ⟨k, j, h0, hj, h⟩ => by
    refine ⟨k + 1, j, h0, by rwa [R.si], ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl (by rw [← hs, mul_assoc])
    · exact Or.inr (by rw [← hs]; simp only [mul_assoc])
  have k3 : ∀ x, InC b c g i (s * x) ↔ InC b c g i x := up _ fun x ⟨k, j, hj, h⟩ => by
    refine ⟨k + 1, j, by rwa [R.si], ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl (by rw [← hs, mul_assoc])
    · exact Or.inr (by rw [← hs]; simp only [mul_assoc])
  refine ⟨k1, fun x => ?_⟩
  rcases kinds3 H xb xc E R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
  · rw [hs, f1''_g H xb xc E R, f1''_g H xb xc E R, ho]
  · rw [ho, f1''_o H xb xc E R, f1''_o H xb xc E R, hs]
  · rw [f1''_inner H xb xc E R h, f1''_inner H xb xc E R ((k2 _).2 h), mul_assoc]
  · rw [f1''_P H xb xc E R h h', f1''_P H xb xc E R (by rwa [k3]) ((k1 _).2 h'), mul_assoc]
  · rw [f1''_out H xb xc E R h, f1''_out H xb xc E R (by rwa [k1]), mul_assoc]

variable [Fintype G]
include I xa

omit H I E R xa xb xc in
lemma mat_mul {s : G} (h : s * s = 1) (hs : χ s = -1) : Mat χ (fun x : G => x * s) :=
  ⟨fun x => by rw [mul_assoc, h, mul_one], fun x => by rw [map_mul, hs, mul_neg, mul_one]⟩

/-- **The number of cycles is odd.** -/
theorem odd_cycles (hv : Even (Nat.card (G ⧸ D))) : Odd (Nat.card (Cyl a b c g i neg)) := by
  have C := cv H xb xc E R
  have h0 := ShortChains.col0_valid H C
  have M1 := mat_f1 H xa xb xc E R
  have M1' := mat_f1' H xa xb xc E R
  have M1'' := mat_f1'' H xb xc E R
  have M2 := mat_f2 H xb xc E R
  have Mb := mat_mul (χ := χ) H.b2 xb
  have Mc := mat_mul (χ := χ) H.c2 xc
  have adjf : ∀ {col : G → G}, Valid a b c col → ∀ {s t : G → G} , (∀ x, (s x = a ∨ s x = b ∨ s x = c) ∧
      (t x = a ∨ t x = b ∨ t x = c) ∧ s x ≠ col x ∧ t x ≠ col x ∧ s x ≠ t x) →
      ∀ x y, (fac a b c col).Adj x y ↔ y = x * s x ∨ y = x * t x := by
    intro col hcol s t hst x y
    obtain ⟨h1, h2, h3, h4, h5⟩ := hst x
    constructor
    · intro h
      obtain ⟨u, hu, rfl, h6, -⟩ := Invs.adj_iff h
      have h7 := (hcol x).1
      by_contra hcon
      push Not at hcon
      have n1 : u ≠ s x := fun h => hcon.1 (by rw [h])
      have n2 : u ≠ t x := fun h => hcon.2 (by rw [h])
      rcases hu with hu | hu | hu <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        rcases h7 with h7 | h7 | h7 <;> simp_all
    · rintro (rfl | rfl)
      exacts [I.adj hcol h1 x h3, I.adj hcol h2 x h4]
  -- the sign of the 2-factor
  have S1 := sign_th M1 M2 (fun x => ?_) (fac a b c (col0 a b c g i neg)) (fun x y => ?_)
  rotate_left
  · intro h
    rcases kinds2 H xb xc E R x with h1 | ⟨h1, h'⟩ | ⟨h1, h'⟩
    · rw [f1_in H xb xc E R h1] at h
      unfold f2 at h
      split_ifs at h
      exacts [I.ab (mul_left_cancel h), I.ac (mul_left_cancel h)]
    · rw [f1_P H xb xc E R h1 h'] at h
      unfold f2 at h
      rw [ite_eq_left h'] at h
      exact I.bc (mul_left_cancel h).symm
    · rw [f1_out H xb xc E R h1 h'] at h
      unfold f2 at h
      rw [ite_eq_right h'] at h
      exact I.bc (mul_left_cancel h)
  · have key := adjf h0 (s := fun x => if InC b c g i x ∨ InB a b c g i neg x then a else
        if atP D g x then c else b) (t := fun x => if atP D g x then b else c) (fun x => ?_) x y
    · rw [key]
      unfold f1 f2
      split_ifs <;> rfl
    · by_cases h1 : InC b c g i x
      · have := inC_atP H xb xc E R h1
        simp only [h1, this, true_or, ite_true, ShortChains.col_c H C h1]
        exact ⟨by simp, by simp, I.ac, I.bc, I.ab⟩
      by_cases h2 : InB a b c g i neg x
      · have := inB_atP H xb xc E R h2
        simp only [h2, this, or_true, ite_true, ite_false, ShortChains.col_b H C h2]
        exact ⟨by simp, by simp, I.ab, I.bc.symm, I.ac⟩
      rw [ShortChains.col_a h1 h2]
      by_cases h3 : atP D g x
      · simp only [h1, h2, h3, or_self, ite_true, ite_false]
        exact ⟨by simp, by simp, I.ac.symm, I.ab.symm, I.bc.symm⟩
      · simp only [h1, h2, h3, or_self, ite_false]
        exact ⟨by simp, by simp, I.ab.symm, I.ac.symm, I.bc⟩
  -- the sign of the circles
  have ha : Valid a b c fun _ : G => a := fun x => ⟨Or.inl rfl, rfl⟩
  have S2 := sign_th Mb Mc (fun x h => I.bc (mul_left_cancel h)) (fac a b c fun _ => a)
    (adjf ha (s := fun _ => b) (t := fun _ => c) fun x =>
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), I.ab.symm, I.ac.symm, I.bc⟩)
  have hcard : Nat.card (fac a b c fun _ => a).ConnectedComponent = Nat.card (G ⧸ D) := by
    have hc : ∀ x, OddOverlap.Circle a D (fun _ => a) x := fun _ _ _ => rfl
    refine Nat.card_congr (Equiv.ofBijective (fun K => K.lift (fun x : G => (x : G ⧸ D))
      fun x y w _ => (hc x).stay I H.b_mem H.c_mem ha w.reachable) ⟨?_, ?_⟩)
    · intro K K'
      induction K using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
      induction K' using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
      intro h
      exact SimpleGraph.ConnectedComponent.sound ((hc x).reach I ha H.D_eq h)
    · intro p
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨(fac a b c fun _ => a).connectedComponentMk x, rfl⟩
  -- step 1
  have T1 : Equiv.Perm.sign (th M1' M1) = 1 := sign_cube _ _ fun x _ => step1 H xb xc E R x
  -- step 2
  have T2 : Equiv.Perm.sign (th M1' M1'') = -1 := by
    obtain ⟨p1, p2, p3⟩ := step2 H xb xc E R
    let G' : ZMod 2 → {x : G // χ x = 1} := fun k => ⟨g k, R.sign k⟩
    have hG : ∀ k, G' k ≠ G' (k + 1) := fun k h =>
      (u1 k).1 (R.inj _ _ (congrArg (fun x : G => (x : G ⧸ D)) (congrArg Subtype.val h))).symm
    by_cases hn : neg 0
    · have hn' : ∀ k, neg k := fun k => by
        rcases t2 0 k with rfl | rfl
        exacts [hn, (R.sn 0).2 hn]
      let U : ZMod 2 → {x : G // χ x = 1} := fun k =>
        ⟨nxt a b c g i k, cut_sg H xa xb xc R (Or.inr ⟨k, hn' k, rfl⟩)⟩
      have hGU : ∀ k l, G' k ≠ U l := fun k l h => C.third l k (hn' l)
        (congrArg (fun x : G => (x : G ⧸ D)) (congrArg Subtype.val h)).symm
      have hU : ∀ k, U k ≠ U (k + 1) := fun k h => (u1 k).1 (third2 H xb xc E R (hn' k)
        (congrArg (fun x : G => (x : G ⧸ D)) (congrArg Subtype.val h))).symm
      have v1 : ∀ k, th M1' M1'' (G' k) = U k := fun k => Subtype.ext (p1 k (hn' k)).1
      have v2 : ∀ k, th M1' M1'' (U k) = G' (k + 1) := fun k => Subtype.ext (p1 k (hn' k)).2
      have e : th M1' M1'' = Equiv.swap (G' 0) (U 0) * (Equiv.swap (U 0) (G' (0 + 1)) *
          Equiv.swap (G' (0 + 1)) (U (0 + 1))) := by
        ext1 x
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        by_cases h1 : x = G' 0
        · subst h1
          rw [v1, Equiv.swap_apply_of_ne_of_ne (hG 0) (hGU _ _),
            Equiv.swap_apply_of_ne_of_ne (hGU _ _) (hG 0), Equiv.swap_apply_left]
        by_cases h2 : x = U 0
        · subst h2
          rw [v2, Equiv.swap_apply_of_ne_of_ne (hGU _ _).symm (hU 0), Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (hG 0).symm (hGU _ _)]
        by_cases h3 : x = G' (0 + 1)
        · subst h3
          rw [v1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (hU 0).symm (hGU _ _).symm,
            Equiv.swap_apply_of_ne_of_ne (hGU _ _).symm (hU 0).symm]
        by_cases h4 : x = U (0 + 1)
        · subst h4
          rw [v2, (u1 0).2, Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
        rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h2 h3,
          Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine Subtype.ext (p3 x.1 x.2 (fun k hk => ?_) fun k _ hk => ?_) <;> rcases t2 0 k with rfl | rfl
        exacts [h1 (Subtype.ext hk), h3 (Subtype.ext hk), h2 (Subtype.ext hk), h4 (Subtype.ext hk)]
      rw [e, map_mul, map_mul, Equiv.Perm.sign_swap (hGU _ _), Equiv.Perm.sign_swap (hGU _ _).symm,
        Equiv.Perm.sign_swap (hGU _ _)]
      decide
    · have hn' : ∀ k, ¬ neg k := fun k => by
        rcases t2 0 k with rfl | rfl
        exacts [hn, by rwa [R.sn 0]]
      have e : th M1' M1'' = Equiv.swap (G' 0) (G' (0 + 1)) := by
        ext1 x
        by_cases h1 : x = G' 0
        · subst h1
          rw [Equiv.swap_apply_left]; exact Subtype.ext (p2 0 (hn' 0))
        by_cases h3 : x = G' (0 + 1)
        · subst h3
          rw [Equiv.swap_apply_right]
          refine Subtype.ext ((p2 (0 + 1) (hn' _)).trans ?_)
          rw [(u1 0).2]
        rw [Equiv.swap_apply_of_ne_of_ne h1 h3]
        refine Subtype.ext (p3 x.1 x.2 (fun k hk => ?_) fun k hk _ => hn' k hk)
        rcases t2 0 k with rfl | rfl
        exacts [h1 (Subtype.ext hk), h3 (Subtype.ext hk)]
      rw [e, Equiv.Perm.sign_swap (hG 0)]
  -- step 3
  have T3 : Equiv.Perm.sign (th M1'' M2) = Equiv.Perm.sign (th Mb Mc) := by
    obtain ⟨s, hs⟩ := R.sym
    obtain ⟨q1, q2⟩ := sym_f H xb xc E R hs
    have hχ : χ s = 1 := by
      have := congrArg χ (hs 0)
      rwa [map_mul, R.sign, R.sign, mul_one] at this
    let σ : Equiv.Perm {x : G // χ x = 1} :=
      { toFun := fun x => ⟨s * x.1, by rw [map_mul, hχ, x.2, mul_one]⟩
        invFun := fun x => ⟨s⁻¹ * x.1, by rw [map_mul, map_inv, hχ, x.2, inv_one, mul_one]⟩
        left_inv := fun x => Subtype.ext (inv_mul_cancel_left _ _)
        right_inv := fun x => Subtype.ext (mul_inv_cancel_left _ _) }
    have f2p : ∀ x : G, ((f2 b c D g x : G) : G ⧸ D) = x := fun x => by
      unfold f2; split_ifs
      exacts [H.pb _, pc H _]
    have hρ : ∀ x, ((th M1'' M2 * th Mc Mb) x).1 = f1'' b c D g i (f2 b c D g (x.1 * b * c)) :=
      fun x => rfl
    have hinv : th Mc Mb = (th Mb Mc)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, th_mul]
      ext x; exact Mc.inv x.1
    have := sign_double (ρ := th M1'' M2 * th Mc Mb) (s := σ)
      (A := fun x => (x.1 : G ⧸ D) = g 0) (B := fun x => (x.1 : G ⧸ D) = g (0 + 1))
      (fun x h1 h2 => (u1 0).1 (R.inj _ _ (h2.symm.trans h1))) (fun x => ?_) (fun x => ?_)
      (fun x => Subtype.ext ?_) (fun x h1 h2 => Subtype.ext ?_)
    · rw [map_mul, hinv, map_inv] at this
      exact (mul_inv_eq_one.1 this)
    · change ((s * x.1 : G) : G ⧸ D) = _ ↔ _
      rw [← hs, QuotientGroup.eq, QuotientGroup.eq]
      simp [mul_assoc]
    · rw [hρ, f1''_p H xb xc E R, f2p, pc H, H.pb]
    · rw [hρ]
      change f1'' b c D g i (f2 b c D g (s * x.1 * b * c)) = s * _
      rw [hρ, ← q2]
      congr 1
      have e : s * x.1 * b * c = s * (x.1 * b * c) := by simp only [mul_assoc]
      rw [e]
      unfold f2
      by_cases h : atP D g (x.1 * b * c)
      · rw [ite_eq_left h, ite_eq_left ((q1 _).2 h), mul_assoc]
      · rw [ite_eq_right h, ite_eq_right (by rwa [q1]), mul_assoc]
    · rw [hρ]
      have h : ¬ atP D g x.1 := by
        rintro ⟨k, hk⟩
        rcases t2 0 k with rfl | rfl
        exacts [h1 hk, h2 hk]
      have h' : ¬ atP D g (x.1 * b) := by rwa [atP_b H xb xc E R]
      unfold f2
      rw [ite_eq_right (by rwa [atP_c H xb xc E R]), cc H, f1''_out H xb xc E R h', H.bb]
  -- together
  have key : Equiv.Perm.sign (th M1 M2) = - Equiv.Perm.sign (th Mb Mc) := by
    have k1 := sign_mul3 M1' M1 M2
    have k2 := sign_mul3 M1' M1'' M2
    rw [T1, one_mul] at k1
    rw [T2, T3] at k2
    rw [← k1, k2, neg_one_mul]
  rw [S1, S2, hcard, pow_add, pow_add, ← mul_neg, mul_right_inj, hv.neg_one_pow] at key
  by_contra hcon
  rw [Nat.not_odd_iff_even] at hcon
  rw [hcon.neg_one_pow] at key
  exact absurd key (by decide)

end

end Reflection
