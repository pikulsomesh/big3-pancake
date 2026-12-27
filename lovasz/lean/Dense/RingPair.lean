import Dense.RingBand
import Reflection.Parity

/-! The number of cycles of the 2-factor of a pure chain with an even value is odd if the number of
points is even. The proof compares signs of permutations. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Reflection (Mat th th_apply th_mul sign_mul3 sign_cube sign_th)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y : ℕ}

/-- The point of `x` is on the curve. -/
def atP (D : Subgroup G) (g : ZMod 3 → G) (x : G) : Prop := ∃ k, (x : G ⧸ D) = g k

/-- The hexagon of `x` is exploded. -/
def Ex (a b c : G) (g : ZMod 3 → G) (y : ℕ) (x : G) : Prop :=
  ∃ k j, 0 < j ∧ j < y ∧ hx a b x = hx a b (g k * (c * b) ^ j)

/-- The exit of `P_k`. -/
def ou (b c : G) (g : ZMod 3 → G) (y : ℕ) (k : ZMod 3) : G := g k * (c * b) ^ y * b

/-- An element of the curve. -/
abbrev iC (b c : G) (g : ZMod 3 → G) (y : ℕ) (x : G) : Prop := InC b c g (fun _ => y - 1) x

/-- An end of a cut edge. -/
abbrev iB (a b c : G) (g : ZMod 3 → G) (y : ℕ) (x : G) : Prop :=
  InB a b c g (fun _ => y - 1) (fun _ => False) x

/-- An inner element of the curve. -/
def iN (b c : G) (g : ZMod 3 → G) (y : ℕ) (x : G) : Prop :=
  ∃ k j, 0 < j ∧ j < y ∧ (x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * b)

/-- One pairing of the 2-factor. -/
noncomputable def f1 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (x : G) : G :=
  if iC b c g y x ∨ iB a b c g y x then x * a else if atP D g x then x * c else x * b

/-- The other pairing of the 2-factor. -/
noncomputable def f2 (b c : G) (D : Subgroup G) (g : ZMod 3 → G) (x : G) : G :=
  if atP D g x then x * b else x * c

/-- `f1`, changed on the exploded hexagons. -/
noncomputable def f1' (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (x : G) : G :=
  if Ex a b c g y x then x * b else f1 a b c D g y x

/-- A pairing that keeps the points. -/
noncomputable def f1'' (b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (x : G) : G :=
  if h : ∃ k, x = g k then ou b c g y h.choose else
  if h : ∃ k, x = ou b c g y k then g h.choose else
  if iN b c g y x then x * b else if atP D g x then x * c else x * b

/-- The pairing of the circles, with `b` and `c` exchanged at the curve. -/
noncomputable def f3 (b c : G) (D : Subgroup G) (g : ZMod 3 → G) (x : G) : G :=
  if atP D g x then x * c else x * b

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (R : Rg a b c D χ g y)
include H xa xb xc T R

lemma ou_p (k : ZMod 3) : ((ou b c g y k : G) : G ⧸ D) = g k := by rw [ou, H.pb, p_pow H]

lemma ou_chi (k : ZMod 3) : χ (ou b c g y k) = -1 := by
  rw [ou, chi_b xb, chi_pow xb xc, R.B.sign]

lemma iN_p {k : ZMod 3} {j : ℕ} {x : G} (h : x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * b) :
    (x : G ⧸ D) = g k := by
  rcases h with rfl | rfl
  exacts [p_pow H _ _, by rw [H.pb, p_pow H]]

lemma g_not_iN (k : ZMod 3) : ¬ iN b c g y (g k) := by
  rintro ⟨k', j, h0, hj, h⟩
  obtain rfl := R.B.inj _ _ (iN_p H xa xb xc T R h)
  have t := R.big
  rcases h with h | h
  · have := pow_inj (b := b) (c := c) (u := g k) (j := 0) (l := j) (by omega) (by omega)
      (by rw [pow_zero, mul_one]; exact h)
    omega
  · have := congrArg χ h
    rw [chi_b xb, chi_pow xb xc, R.B.sign] at this
    exact absurd this (by decide)

lemma ou_not_iN (k : ZMod 3) : ¬ iN b c g y (ou b c g y k) := by
  rintro ⟨k', j, h0, hj, h⟩
  obtain rfl := R.B.inj _ _ ((ou_p H xa xb xc T R k).symm.trans (iN_p H xa xb xc T R h))
  have t := R.big
  rcases h with h | h
  · have := congrArg χ h
    rw [ou_chi H xa xb xc T R, chi_pow xb xc, R.B.sign] at this
    exact absurd this (by decide)
  · have := pow_inj (by omega) (by omega) (mul_right_cancel h)
    omega

lemma iC_iff {x : G} : iC b c g y x ↔
    (∃ k, x = g k) ∨ (∃ k, x = ou b c g y k) ∨ iN b c g y x := by
  have t := R.y2
  constructor
  · rintro ⟨k, j, hj, h | h⟩
    · have hj : j ≤ y - 1 := hj
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact Or.inl ⟨k, by rw [h, pow_zero, mul_one]⟩
      · exact Or.inr (Or.inr ⟨k, j, h0, by omega, Or.inl h⟩)
    · have hj : j ≤ y - 1 := hj
      rw [← pow_b H] at h
      rcases Nat.lt_or_ge (j + 1) y with h1 | h1
      · exact Or.inr (Or.inr ⟨k, j + 1, by omega, h1, Or.inr h⟩)
      · obtain rfl : y = j + 1 := by omega
        exact Or.inr (Or.inl ⟨k, h⟩)
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, j, h0, hj, h⟩)
    · exact ⟨k, 0, by omega, Or.inl (by rw [pow_zero, mul_one])⟩
    · exact ⟨k, y - 1, le_rfl, Or.inr (by rw [← pow_b H, Nat.sub_add_cancel (by omega)]; rfl)⟩
    · exact Inner.inC H ⟨k, j, h0, Nat.le_sub_one_of_lt hj, h⟩

lemma iN_iC {x : G} (h : iN b c g y x) : iC b c g y x := (iC_iff H xa xb xc T R).2 (Or.inr (Or.inr h))

lemma iC_atP {x : G} (h : iC b c g y x) : atP D g x := InC.on H (R.B.cv3 H xb xc T) h

lemma iB_pt {x : G} (h : iB a b c g y x) : ∃ k j s, 0 < j ∧ j < y ∧
    (x = Uc a b c g k j s ∨ x = Uc a b c g k j s * b) := by
  obtain ⟨u, hu, h1⟩ := h
  obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc H xa xb xc T R hu
  exact ⟨k, j, s, h0, hj, h1⟩

lemma iB_atP {x : G} (h : iB a b c g y x) : ¬ atP D g x := by
  obtain ⟨k, j, s, h0, hj, h | h⟩ := iB_pt H xa xb xc T R h <;> rintro ⟨l, hl⟩ <;>
    refine Uc_notP H xa xb xc T R (k := k) s h0 hj l ?_ <;> rw [← hl, h]
  rw [H.pb]

lemma iB_ex {x : G} (h : iB a b c g y x) : Ex a b c g y x := by
  obtain ⟨k, j, s, h0, hj, h | h⟩ := iB_pt H xa xb xc T R h <;> refine ⟨k, j, h0, hj, ?_⟩ <;>
    rw [h, ← hx_Uc H xa xb xc T R k j s]
  rw [hx_b H]

lemma iN_ex {x : G} (h : iN b c g y x) : Ex a b c g y x := by
  obtain ⟨k, j, h0, hj, h⟩ := h
  refine ⟨k, j, h0, hj, ?_⟩
  rcases h with rfl | rfl
  exacts [rfl, hx_b H _]

lemma ex_cases {x : G} (h : Ex a b c g y x) : iN b c g y x ∨ iB a b c g y x := by
  obtain ⟨k, j, h0, hj, h⟩ := h
  rcases hx_pts H h with h1 | ⟨s, h1⟩
  · exact Or.inl ⟨k, j, h0, hj, h1⟩
  · right
    rcases same H (x := Uc a b c g k j s) (y := x) (by rw [hx_Uc H xa xb xc T R, h])
      (h1.symm ▸ pt_W H _ _) with h2 | h2
    · exact ⟨_, Uc_cut H xa xb xc T R s h0 hj, Or.inl h2⟩
    · exact ⟨_, Uc_cut H xa xb xc T R s h0 hj, Or.inr h2⟩

lemma ex_atP {x : G} (h : Ex a b c g y x) (hp : atP D g x) : iN b c g y x :=
  (ex_cases H xa xb xc T R h).resolve_right fun h1 => iB_atP H xa xb xc T R h1 hp

lemma ex_in {x : G} (h : Ex a b c g y x) : iC b c g y x ∨ iB a b c g y x :=
  (ex_cases H xa xb xc T R h).imp_left (iN_iC H xa xb xc T R)

/-! ### The pairings -/

lemma f1_in {x : G} (h : iC b c g y x ∨ iB a b c g y x) : f1 a b c D g y x = x * a := by
  unfold f1; rw [ite_eq_left h]

lemma f1_P {x : G} (h : ¬ iC b c g y x) (h' : atP D g x) : f1 a b c D g y x = x * c := by
  unfold f1
  rw [ite_eq_right fun h1 => h1.elim h fun h1 => iB_atP H xa xb xc T R h1 h', ite_eq_left h']

lemma f1_out {x : G} (h : ¬ iB a b c g y x) (h' : ¬ atP D g x) : f1 a b c D g y x = x * b := by
  unfold f1
  rw [ite_eq_right fun h1 => h1.elim (fun h1 => h' (iC_atP H xa xb xc T R h1)) h, ite_eq_right h']

lemma atP_b {x : G} : atP D g (x * b) ↔ atP D g x := by unfold atP; rw [H.pb]
lemma atP_c {x : G} : atP D g (x * c) ↔ atP D g x := by unfold atP; rw [pc H]

lemma iC_c {x : G} : iC b c g y (x * c) ↔ iC b c g y x :=
  ⟨fun h => by have := ShortChains.InC.mul_c H h; rwa [cc H] at this, ShortChains.InC.mul_c H⟩
lemma iB_b {x : G} : iB a b c g y (x * b) ↔ iB a b c g y x :=
  ⟨fun h => by have := ShortChains.InB.mul_b H h; rwa [H.bb] at this, ShortChains.InB.mul_b H⟩

lemma kinds2 (x : G) : (iC b c g y x ∨ iB a b c g y x) ∨ (¬ iC b c g y x ∧ atP D g x) ∨
    (¬ iB a b c g y x ∧ ¬ atP D g x) := by
  by_cases h1 : iC b c g y x
  · exact Or.inl (Or.inl h1)
  by_cases h2 : iB a b c g y x
  · exact Or.inl (Or.inr h2)
  by_cases h3 : atP D g x
  exacts [Or.inr (Or.inl ⟨h1, h3⟩), Or.inr (Or.inr ⟨h2, h3⟩)]

lemma mat_f1 : Mat χ (f1 a b c D g y) := by
  constructor
  · intro x
    rcases kinds2 H xa xb xc T R x with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [f1_in H xa xb xc T R h, f1_in H xa xb xc T R (act_a H (R.B.cv3 H xb xc T) h), H.aa]
    · rw [f1_P H xa xb xc T R h h', f1_P H xa xb xc T R (by rwa [iC_c H xa xb xc T R]) ((atP_c H xa xb xc T R).2 h'), cc H]
    · rw [f1_out H xa xb xc T R h h', f1_out H xa xb xc T R (by rwa [iB_b H xa xb xc T R]) (by rwa [atP_b H xa xb xc T R]), H.bb]
  · intro x
    unfold f1; split_ifs <;> simp [xa, xb, xc]

lemma ex_a {x : G} : Ex a b c g y (x * a) ↔ Ex a b c g y x := by unfold Ex; rw [hx_a H]
lemma ex_b {x : G} : Ex a b c g y (x * b) ↔ Ex a b c g y x := by unfold Ex; rw [hx_b H]

lemma f1'_ex {x : G} (h : Ex a b c g y x) : f1' a b c D g y x = x * b := by
  unfold f1'; rw [ite_eq_left h]
lemma f1'_not {x : G} (h : ¬ Ex a b c g y x) : f1' a b c D g y x = f1 a b c D g y x := by
  unfold f1'; rw [ite_eq_right h]

lemma ex_f1 {x : G} (h : ¬ Ex a b c g y x) : ¬ Ex a b c g y (f1 a b c D g y x) := by
  rcases kinds2 H xa xb xc T R x with h1 | ⟨h1, h'⟩ | ⟨h1, h'⟩
  · rwa [f1_in H xa xb xc T R h1, ex_a H xa xb xc T R]
  · rw [f1_P H xa xb xc T R h1 h']
    exact fun h2 => h1 ((iC_c H xa xb xc T R).1 (iN_iC H xa xb xc T R (ex_atP H xa xb xc T R h2 ((atP_c H xa xb xc T R).2 h'))))
  · rwa [f1_out H xa xb xc T R h1 h', ex_b H xa xb xc T R]

lemma mat_f1' : Mat χ (f1' a b c D g y) := by
  have M := mat_f1 H xa xb xc T R
  constructor
  · intro x
    by_cases h : Ex a b c g y x
    · rw [f1'_ex H xa xb xc T R h, f1'_ex H xa xb xc T R ((ex_b H xa xb xc T R).2 h), H.bb]
    · rw [f1'_not H xa xb xc T R h, f1'_not H xa xb xc T R (ex_f1 H xa xb xc T R h), M.inv]
  · intro x
    unfold f1'; split_ifs
    · rw [chi_b xb]
    · exact M.col x

lemma mat_f2 : Mat χ (f2 b c D g) := by
  constructor
  · intro x
    by_cases h : atP D g x
    · unfold f2; rw [ite_eq_left h, ite_eq_left ((atP_b H xa xb xc T R).2 h), H.bb]
    · unfold f2; rw [ite_eq_right h, ite_eq_right (by rwa [atP_c H xa xb xc T R]), cc H]
  · intro x
    unfold f2; split_ifs <;> simp [xb, xc]

lemma mat_f3 : Mat χ (f3 b c D g) := by
  constructor
  · intro x
    by_cases h : atP D g x
    · unfold f3; rw [ite_eq_left h, ite_eq_left ((atP_c H xa xb xc T R).2 h), cc H]
    · unfold f3; rw [ite_eq_right h, ite_eq_right (by rwa [atP_b H xa xb xc T R]), H.bb]
  · intro x
    unfold f3; split_ifs <;> simp [xb, xc]

/-- The first step: rotations of the exploded hexagons. -/
lemma step1 (x : G) : let f := fun x => f1' a b c D g y (f1 a b c D g y x)
    f (f (f x)) = x := by
  intro f
  by_cases h : Ex a b c g y x
  · have key : ∀ z, Ex a b c g y z → f z = z * a * b ∧ Ex a b c g y (z * a * b) := fun z hz => by
      have h1 := (ex_a H xa xb xc T R).2 hz
      refine ⟨?_, (ex_b H xa xb xc T R).2 h1⟩
      simp only [f]
      rw [f1_in H xa xb xc T R (ex_in H xa xb xc T R hz), f1'_ex H xa xb xc T R h1]
    obtain ⟨e1, h1⟩ := key x h
    obtain ⟨e2, h2⟩ := key _ h1
    rw [e1, e2, (key _ h2).1]
    rw [H.aba, H.bb, H.bb, H.aa]
  · have e : f x = x := by
      simp only [f]
      rw [f1'_not H xa xb xc T R (ex_f1 H xa xb xc T R h), (mat_f1 H xa xb xc T R).inv]
    rw [e, e, e]

/-! ### The third pairing keeps the points -/

lemma g_ne_ou (k l : ZMod 3) : g k ≠ ou b c g y l := fun h => by
  have := congrArg χ h
  rw [ou_chi H xa xb xc T R, R.B.sign] at this
  exact absurd this (by decide)

lemma f1''_g (k : ZMod 3) : f1'' b c D g y (g k) = ou b c g y k := by
  have h : ∃ l, g k = g l := ⟨k, rfl⟩
  unfold f1''
  rw [dite_eq_left h]
  congr 1
  exact (R.B.inj _ _ (congrArg _ h.choose_spec)).symm

lemma f1''_o (k : ZMod 3) : f1'' b c D g y (ou b c g y k) = g k := by
  have h : ∃ l, ou b c g y k = ou b c g y l := ⟨k, rfl⟩
  have h' : ¬ ∃ l, ou b c g y k = g l := fun ⟨l, hl⟩ => g_ne_ou H xa xb xc T R l k hl.symm
  unfold f1''
  rw [dite_eq_right h', dite_eq_left h]
  congr 1
  have := congrArg (fun x : G => (x : G ⧸ D)) h.choose_spec
  simp only [ou_p H xa xb xc T R] at this
  exact (R.B.inj _ _ this).symm

lemma f1''_iN {x : G} (h : iN b c g y x) : f1'' b c D g y x = x * b := by
  unfold f1''
  rw [dite_eq_right (by rintro ⟨k, rfl⟩; exact g_not_iN H xa xb xc T R k h),
    dite_eq_right (by rintro ⟨k, rfl⟩; exact ou_not_iN H xa xb xc T R k h), ite_eq_left h]

lemma f1''_P {x : G} (h : ¬ iC b c g y x) (h' : atP D g x) : f1'' b c D g y x = x * c := by
  rw [iC_iff H xa xb xc T R] at h
  push Not at h
  unfold f1''
  rw [dite_eq_right (by push Not; exact h.1), dite_eq_right (by push Not; exact h.2.1),
    ite_eq_right h.2.2, ite_eq_left h']

lemma f1''_out {x : G} (h' : ¬ atP D g x) : f1'' b c D g y x = x * b := by
  have h : ¬ iC b c g y x := fun h => h' (iC_atP H xa xb xc T R h)
  rw [iC_iff H xa xb xc T R] at h
  push Not at h
  unfold f1''
  rw [dite_eq_right (by push Not; exact h.1), dite_eq_right (by push Not; exact h.2.1),
    ite_eq_right h.2.2, ite_eq_right h']

lemma kinds3 (x : G) : (∃ k, x = g k) ∨ (∃ k, x = ou b c g y k) ∨ iN b c g y x ∨
    (¬ iC b c g y x ∧ atP D g x) ∨ ¬ atP D g x := by
  by_cases h1 : iC b c g y x
  · rcases (iC_iff H xa xb xc T R).1 h1 with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  by_cases h3 : atP D g x
  exacts [Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))), Or.inr (Or.inr (Or.inr (Or.inr h3)))]

lemma iN_b {x : G} (h : iN b c g y x) : iN b c g y (x * b) := by
  obtain ⟨k, j, h0, hj, rfl | rfl⟩ := h
  exacts [⟨k, j, h0, hj, Or.inr rfl⟩, ⟨k, j, h0, hj, Or.inl (H.bb _)⟩]

lemma mat_f1'' : Mat χ (f1'' b c D g y) := by
  constructor
  · intro x
    rcases kinds3 H xa xb xc T R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
    · rw [f1''_g H xa xb xc T R, f1''_o H xa xb xc T R]
    · rw [f1''_o H xa xb xc T R, f1''_g H xa xb xc T R]
    · rw [f1''_iN H xa xb xc T R h, f1''_iN H xa xb xc T R (iN_b H xa xb xc T R h), H.bb]
    · rw [f1''_P H xa xb xc T R h h', f1''_P H xa xb xc T R (by rwa [iC_c H xa xb xc T R]) ((atP_c H xa xb xc T R).2 h'), cc H]
    · rw [f1''_out H xa xb xc T R h, f1''_out H xa xb xc T R (by rwa [atP_b H xa xb xc T R]), H.bb]
  · intro x
    rcases kinds3 H xa xb xc T R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
    · rw [f1''_g H xa xb xc T R, ou_chi H xa xb xc T R, R.B.sign]
    · rw [f1''_o H xa xb xc T R, ou_chi H xa xb xc T R, R.B.sign, neg_neg]
    · rw [f1''_iN H xa xb xc T R h, chi_b xb]
    · rw [f1''_P H xa xb xc T R h h', map_mul, xc, mul_neg, mul_one]
    · rw [f1''_out H xa xb xc T R h, chi_b xb]

/-- The second step on the elements of colour 1: the three entries are rotated; nothing else is
moved. -/
lemma step2_g (k : ZMod 3) : f1' a b c D g y (f1'' b c D g y (g k)) = g (k + 1) := by
  rw [f1''_g H xa xb xc T R, f1'_not H xa xb xc T R fun h => ou_not_iN H xa xb xc T R k (ex_atP H xa xb xc T R h ⟨k, ou_p H xa xb xc T R k⟩),
    f1_in H xa xb xc T R (Or.inl ((iC_iff H xa xb xc T R).2 (Or.inr (Or.inl ⟨k, rfl⟩)))), R.st, ou, W]
  simp only [ite_true, mul_assoc]

lemma step2_e {x : G} (hx' : χ x = 1) (hg : ∀ k, x ≠ g k) :
    f1' a b c D g y (f1'' b c D g y x) = x := by
  rcases kinds3 H xa xb xc T R x with ⟨k, rfl⟩ | ⟨k, rfl⟩ | h | ⟨h, h'⟩ | h
  · exact absurd rfl (hg k)
  · rw [ou_chi H xa xb xc T R] at hx'; exact absurd hx' (by decide)
  · rw [f1''_iN H xa xb xc T R h, f1'_ex H xa xb xc T R ((ex_b H xa xb xc T R).2 (iN_ex H xa xb xc T R h)), H.bb]
  · have h1 : ¬ iC b c g y (x * c) := by rwa [iC_c H xa xb xc T R]
    have h2 := (atP_c H xa xb xc T R).2 h'
    rw [f1''_P H xa xb xc T R h h', f1'_not H xa xb xc T R (fun h3 => h1 (iN_iC H xa xb xc T R (ex_atP H xa xb xc T R h3 h2))), f1_P H xa xb xc T R h1 h2, cc H]
  · rw [f1''_out H xa xb xc T R h]
    by_cases h1 : Ex a b c g y x
    · rw [f1'_ex H xa xb xc T R ((ex_b H xa xb xc T R).2 h1), H.bb]
    · have h2 : ¬ iB a b c g y x := fun h2 => h1 (iB_ex H xa xb xc T R h2)
      rw [f1'_not H xa xb xc T R (by rwa [ex_b H xa xb xc T R]), f1_out H xa xb xc T R (by rwa [iB_b H xa xb xc T R]) (by rwa [atP_b H xa xb xc T R]), H.bb]

lemma step2 (x : G) (hx' : χ x = 1) : let f := fun x => f1' a b c D g y (f1'' b c D g y x)
    f (f (f x)) = x := by
  intro f
  by_cases h : ∃ k, x = g k
  · obtain ⟨k, rfl⟩ := h
    simp only [f, step2_g H xa xb xc T R]
    congr 1
    rw [add_assoc, add_assoc, show (1 + (1 + 1) : ZMod 3) = 0 by decide, add_zero]
  · push Not at h
    have e : f x = x := step2_e H xa xb xc T R hx' h
    rw [e, e, e]

/-- The third step on the elements of colour 1: at `P_k` the entry and the inner elements are
rotated; nothing else is moved. -/
lemma step3_in (k : ZMod 3) {j : ℕ} (hj : j + 1 < y) :
    f1'' b c D g y (f3 b c D g (g k * (c * b) ^ j)) = g k * (c * b) ^ (j + 1) := by
  have e : g k * (c * b) ^ j * c = g k * (c * b) ^ (j + 1) * b := (pow_b H _ _).symm
  rw [f3, ite_eq_left ⟨k, p_pow H _ _⟩, e, f1''_iN H xa xb xc T R ⟨k, j + 1, by omega, hj, Or.inr rfl⟩, H.bb]

lemma step3_last (k : ZMod 3) : f1'' b c D g y (f3 b c D g (g k * (c * b) ^ (y - 1))) = g k := by
  have t := R.y2
  have e : g k * (c * b) ^ (y - 1) * c = ou b c g y k := by
    rw [← pow_b H, Nat.sub_add_cancel (by omega)]; rfl
  rw [f3, ite_eq_left ⟨k, p_pow H _ _⟩, e, f1''_o H xa xb xc T R]

lemma step3_e {x : G} (hx' : χ x = 1) (hg : ∀ k j, j < y → x ≠ g k * (c * b) ^ j) :
    f1'' b c D g y (f3 b c D g x) = x := by
  have t := R.y2
  by_cases h : atP D g x
  · have h1 : ¬ iC b c g y x := by
      rw [iC_iff H xa xb xc T R]
      rintro (⟨k, h1⟩ | ⟨k, rfl⟩ | ⟨k, j, h0, hj, h1 | rfl⟩)
      · exact hg k 0 (by omega) (by rw [h1, pow_zero, mul_one])
      · rw [ou_chi H xa xb xc T R] at hx'; exact absurd hx' (by decide)
      · exact hg k j hj h1
      · rw [chi_b xb, chi_pow xb xc, R.B.sign] at hx'; exact absurd hx' (by decide)
    rw [f3, ite_eq_left h, f1''_P H xa xb xc T R (by rwa [iC_c H xa xb xc T R]) ((atP_c H xa xb xc T R).2 h), cc H]
  · rw [f3, ite_eq_right h, f1''_out H xa xb xc T R (by rwa [atP_b H xa xb xc T R]), H.bb]

end

end Dense
