import ReflFinal.RCurve
import Dense.RingPair

/-! The parity of the number of cycles in the preimage of the 2-factor of the curve. This file: the
elements that are changed, the pairings of the elements of `G`, and their products. -/

namespace ReflFinal

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Uc atP Ex ou iC iB iN)
open TheoremD hiding Good Good.const Good.connected
open Reflection (Mat th th_apply th_mul sign_mul3 sign_cube sign_th)
open EvenFull
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y n M : ℕ}
  {od : ℕ → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y n M od)
include H xa xb xc R

lemma ou_p (k : ZMod 3) : ((ou b c g y k : G) : G ⧸ D) = g k := by rw [ou, H.pb, p_pow H]

lemma ou_chi (k : ZMod 3) : χ (ou b c g y k) = -1 := by
  rw [ou, chi_b xb, chi_pow xb xc, R.B.sign]

lemma iN_p {k : ZMod 3} {j : ℕ} {x : G} (h : x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * b) :
    (x : G ⧸ D) = g k := by
  rcases h with rfl | rfl
  exacts [p_pow H _ _, by rw [H.pb, p_pow H]]

lemma g_not_iN (k : ZMod 3) : ¬ iN b c g y (g k) := by
  rintro ⟨k', j, h0, hj, h⟩
  obtain rfl := R.B.inj _ _ (iN_p H xa xb xc R h)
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
  obtain rfl := R.B.inj _ _ ((ou_p H xa xb xc R k).symm.trans (iN_p H xa xb xc R h))
  have t := R.big
  rcases h with h | h
  · have := congrArg χ h
    rw [ou_chi H xa xb xc R, chi_pow xb xc, R.B.sign] at this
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

lemma iN_iC {x : G} (h : iN b c g y x) : iC b c g y x := (iC_iff H xa xb xc R).2 (Or.inr (Or.inr h))

lemma iC_atP {x : G} (h : iC b c g y x) : atP D g x := InC.on H (R.cv H) h

lemma iB_pt {x : G} (h : iB a b c g y x) : ∃ k j s, 0 < j ∧ j < y ∧
    (x = Uc a b c g k j s ∨ x = Uc a b c g k j s * b) := by
  obtain ⟨u, hu, h1⟩ := h
  obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc' H R hu
  exact ⟨k, j, s, h0, hj, h1⟩

lemma iB_atP {x : G} (h : iB a b c g y x) : ¬ atP D g x := by
  obtain ⟨k, j, s, h0, hj, h | h⟩ := iB_pt H xa xb xc R h <;> rintro ⟨l, hl⟩ <;>
    refine Uc_notP' H R (k := k) s h0 hj l ?_ <;> rw [← hl, h]
  rw [H.pb]

lemma iB_ex {x : G} (h : iB a b c g y x) : Ex a b c g y x := by
  obtain ⟨k, j, s, h0, hj, h | h⟩ := iB_pt H xa xb xc R h <;> refine ⟨k, j, h0, hj, ?_⟩ <;>
    rw [h, ← hx_Uc' H k j s]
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
    rcases same H (x := Uc a b c g k j s) (y := x) (by rw [hx_Uc' H, h])
      (h1.symm ▸ pt_W H _ _) with h2 | h2
    · exact ⟨_, Uc_cut' H R s h0 hj, Or.inl h2⟩
    · exact ⟨_, Uc_cut' H R s h0 hj, Or.inr h2⟩

lemma ex_atP {x : G} (h : Ex a b c g y x) (hp : atP D g x) : iN b c g y x :=
  (ex_cases H xa xb xc R h).resolve_right fun h1 => iB_atP H xa xb xc R h1 hp

lemma ex_in {x : G} (h : Ex a b c g y x) : iC b c g y x ∨ iB a b c g y x :=
  (ex_cases H xa xb xc R h).imp_left (iN_iC H xa xb xc R)

lemma atP_b {x : G} : atP D g (x * b) ↔ atP D g x := by unfold atP; rw [H.pb]
lemma atP_c {x : G} : atP D g (x * c) ↔ atP D g x := by unfold atP; rw [pc H]

lemma iC_c {x : G} : iC b c g y (x * c) ↔ iC b c g y x :=
  ⟨fun h => by have := ShortChains.InC.mul_c H h; rwa [cc H] at this, ShortChains.InC.mul_c H⟩
lemma iB_b {x : G} : iB a b c g y (x * b) ↔ iB a b c g y x :=
  ⟨fun h => by have := ShortChains.InB.mul_b H h; rwa [H.bb] at this, ShortChains.InB.mul_b H⟩

lemma ex_a {x : G} : Ex a b c g y (x * a) ↔ Ex a b c g y x := by unfold Ex; rw [hx_a H]
lemma ex_b {x : G} : Ex a b c g y (x * b) ↔ Ex a b c g y x := by unfold Ex; rw [hx_b H]

lemma g_ne_ou (k l : ZMod 3) : g k ≠ ou b c g y l := fun h => by
  have := congrArg χ h
  rw [ou_chi H xa xb xc R, R.B.sign] at this
  exact absurd this (by decide)

lemma iN_b {x : G} : iN b c g y (x * b) ↔ iN b c g y x := by
  have key : ∀ {x : G}, iN b c g y x → iN b c g y (x * b) := by
    rintro x ⟨k, j, h0, hj, rfl | rfl⟩
    exacts [⟨k, j, h0, hj, Or.inr rfl⟩, ⟨k, j, h0, hj, Or.inl (H.bb _)⟩]
  exact ⟨fun h => by have := key h; rwa [H.bb] at this, key⟩

end

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {χq : Q →* ℤˣ} {g : ZMod 3 → Q} {y n M : ℕ} {od : ℕ → Prop}

/-- Elements over the changed ones, over the `P_k`, over exploded hexagons, over inner elements,
over entries and exits. -/
def pI (π : G →* Q) (a b c : G) (g : ZMod 3 → Q) (y : ℕ) (x : G) : Prop :=
  iC (π b) (π c) g y (π x) ∨ iB (π a) (π b) (π c) g y (π x)
def pP (π : G →* Q) (D : Subgroup G) (g : ZMod 3 → Q) (x : G) : Prop := atP (D.map π) g (π x)
def pE (π : G →* Q) (a b c : G) (g : ZMod 3 → Q) (y : ℕ) (x : G) : Prop :=
  Ex (π a) (π b) (π c) g y (π x)
def pN (π : G →* Q) (b c : G) (g : ZMod 3 → Q) (y : ℕ) (x : G) : Prop :=
  iN (π b) (π c) g y (π x)
def pG (π : G →* Q) (b c : G) (g : ZMod 3 → Q) (y : ℕ) (x : G) : Prop :=
  ∃ k, π x = g k ∨ π x = ou (π b) (π c) g y k

/-- The way through `P_k`. -/
def w (b c : G) (y : ℕ) : G := (c * b) ^ y * b

noncomputable def m1 (π : G →* Q) (a b c : G) (D : Subgroup G) (g : ZMod 3 → Q) (y : ℕ) (x : G) : G := if pI π a b c g y x then a else if pP π D g x then c else b
noncomputable def m1' (π : G →* Q) (a b c : G) (D : Subgroup G) (g : ZMod 3 → Q) (y : ℕ) (x : G) : G := if pE π a b c g y x then b else m1 π a b c D g y x
noncomputable def m3 (π : G →* Q) (b c : G) (D : Subgroup G) (g : ZMod 3 → Q) (y : ℕ) (x : G) : G := if pG π b c g y x then w b c y else if pN π b c g y x then b else
      if pP π D g x then c else b
noncomputable def m2 (π : G →* Q) (b c : G) (D : Subgroup G) (g : ZMod 3 → Q) (x : G) : G :=
  if pP π D g x then b else c

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (Hq : Pts (π a) (π b) (π c) (D.map π))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (R : Rg (π a) (π b) (π c) (D.map π) χq g y n M od)
include Hq ya yb yc R

lemma pI_a {x : G} (h : pI π a b c g y x) : pI π a b c g y (x * a) := by
  unfold pI; rw [map_mul]; exact act_a Hq (R.cv Hq) h
lemma pP_b {x : G} : pP π D g (x * b) ↔ pP π D g x := by
  unfold pP; rw [map_mul]; exact atP_b Hq ya yb yc R
lemma pP_c {x : G} : pP π D g (x * c) ↔ pP π D g x := by
  unfold pP; rw [map_mul]; exact atP_c Hq ya yb yc R
lemma pE_a {x : G} : pE π a b c g y (x * a) ↔ pE π a b c g y x := by
  unfold pE; rw [map_mul]; exact ex_a Hq ya yb yc R
lemma pE_b {x : G} : pE π a b c g y (x * b) ↔ pE π a b c g y x := by
  unfold pE; rw [map_mul]; exact ex_b Hq ya yb yc R
lemma pN_b {x : G} : pN π b c g y (x * b) ↔ pN π b c g y x := by
  unfold pN; rw [map_mul]; exact iN_b Hq ya yb yc R
lemma pE_I {x : G} (h : pE π a b c g y x) : pI π a b c g y x := ex_in Hq ya yb yc R h

/-- In a point `P_k` the changed elements are those over the segment. -/
lemma pI_P {x : G} (h : pP π D g x) : pI π a b c g y x ↔ iC (π b) (π c) g y (π x) :=
  ⟨fun h1 => h1.resolve_right fun h2 => iB_atP Hq ya yb yc R h2 h, Or.inl⟩
/-- Elsewhere they are those over a cut edge. -/
lemma pI_O {x : G} (h : ¬ pP π D g x) : pI π a b c g y x ↔ iB (π a) (π b) (π c) g y (π x) :=
  ⟨fun h1 => h1.resolve_left fun h2 => h (iC_atP Hq ya yb yc R h2), Or.inr⟩
lemma pI_c {x : G} (h : pP π D g x) : pI π a b c g y (x * c) ↔ pI π a b c g y x := by
  rw [pI_P Hq ya yb yc R h, pI_P Hq ya yb yc R ((pP_c Hq ya yb yc R).2 h), map_mul]
  exact iC_c Hq ya yb yc R
lemma pI_b {x : G} (h : ¬ pP π D g x) : pI π a b c g y (x * b) ↔ pI π a b c g y x := by
  rw [pI_O Hq ya yb yc R h, pI_O Hq ya yb yc R (by rwa [pP_b Hq ya yb yc R]), map_mul]
  exact iB_b Hq ya yb yc R

lemma pI_iff {x : G} (h : pP π D g x) : pI π a b c g y x ↔ pG π b c g y x ∨ pN π b c g y x := by
  rw [pI_P Hq ya yb yc R h, iC_iff Hq ya yb yc R, ← or_assoc]
  refine or_congr_left ?_
  unfold pG
  rw [← exists_or]
lemma pG_P {x : G} (h : pG π b c g y x) : pP π D g x := by
  obtain ⟨k, h | h⟩ := h <;> unfold pP <;> rw [h]
  exacts [⟨k, rfl⟩, ⟨k, ou_p Hq ya yb yc R k⟩]
lemma pN_P {x : G} (h : pN π b c g y x) : pP π D g x := iC_atP Hq ya yb yc R (iN_iC Hq ya yb yc R h)
lemma pN_E {x : G} (h : pN π b c g y x) : pE π a b c g y x := iN_ex Hq ya yb yc R h
lemma pE_P {x : G} (h : pE π a b c g y x) (h' : pP π D g x) : pN π b c g y x := ex_atP Hq ya yb yc R h h'
lemma pG_N {x : G} (h : pG π b c g y x) : ¬ pN π b c g y x := by
  obtain ⟨k, h | h⟩ := h <;> unfold pN <;> rw [h]
  exacts [g_not_iN Hq ya yb yc R k, ou_not_iN Hq ya yb yc R k]

/-- The way through `P_k` leads from the entry to the exit and back. -/
lemma pw (k : ZMod 3) : g k * π (w b c y) = ou (π b) (π c) g y k ∧
    ou (π b) (π c) g y k * π (w b c y) = g k := by
  have h1 : g k * π (w b c y) = ou (π b) (π c) g y k := by
    unfold w ou; simp only [map_mul, map_pow, mul_assoc]
  refine ⟨h1, ?_⟩
  rw [← h1, mul_assoc, ← map_mul]
  have : ∀ n : ℕ, (π c * π b) ^ n * π b * ((π c * π b) ^ n * π b) = 1 := fun n => by
    induction n with
    | zero => simpa using Hq.b2
    | succ n ih =>
      rw [pow_succ]
      have e : (π c * π b) ^ n * (π c * π b) = (π c * π b) * (π c * π b) ^ n := by
        rw [← pow_succ, pow_succ']
      nth_rw 2 [e]
      calc _ = (π c * π b) ^ n * π c * (π b * π b) * π c * (π b * (π c * π b) ^ n * π b) := by
            simp only [mul_assoc]
        _ = _ := by
            rw [Hq.b2, mul_one, mul_assoc _ (π c) (π c), Hq.c2, mul_one, ← ih]
            simp only [mul_assoc]
  unfold w
  simp only [map_mul, map_pow]
  rw [this, mul_one]

lemma pG_w {x : G} (h : pG π b c g y x) : pG π b c g y (x * w b c y) := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inr (by rw [map_mul, h, (pw Hq ya yb yc R k).1])⟩
  · exact ⟨k, Or.inl (by rw [map_mul, h, (pw Hq ya yb yc R k).2])⟩

omit Hq ya yb yc R in
include H in
lemma ww : w b c y * w b c y = 1 := by
  have : ∀ n : ℕ, (c * b) ^ n * b * ((c * b) ^ n * b) = 1 := fun n => by
    induction n with
    | zero => simpa using H.b2
    | succ n ih =>
      rw [pow_succ]
      have e : (c * b) ^ n * (c * b) = (c * b) * (c * b) ^ n := by rw [← pow_succ, pow_succ']
      nth_rw 2 [e]
      calc _ = (c * b) ^ n * c * (b * b) * c * (b * (c * b) ^ n * b) := by simp only [mul_assoc]
        _ = _ := by
            rw [H.b2, mul_one, mul_assoc _ c c, H.c2, mul_one, ← ih]
            simp only [mul_assoc]
  exact this _

include H

/-! ### The pairings are pairings -/

lemma m1_step (x : G) : m1 π a b c D g y (x * m1 π a b c D g y x) = m1 π a b c D g y x ∧
    m1 π a b c D g y x * m1 π a b c D g y x = 1 := by
  by_cases h : pI π a b c g y x
  · have e : m1 π a b c D g y x = a := ite_eq_left h
    rw [e]
    exact ⟨ite_eq_left (pI_a Hq ya yb yc R h), H.a2⟩
  by_cases h' : pP π D g x
  · have e : m1 π a b c D g y x = c := by unfold m1; rw [ite_eq_right h, ite_eq_left h']
    rw [e]
    refine ⟨?_, H.c2⟩
    unfold m1
    rw [ite_eq_right (by rwa [pI_c Hq ya yb yc R h']), ite_eq_left ((pP_c Hq ya yb yc R).2 h')]
  · have e : m1 π a b c D g y x = b := by unfold m1; rw [ite_eq_right h, ite_eq_right h']
    rw [e]
    refine ⟨?_, H.b2⟩
    unfold m1
    rw [ite_eq_right (by rwa [pI_b Hq ya yb yc R h']), ite_eq_right (by rwa [pP_b Hq ya yb yc R])]

/-- `m1` does not leave or enter the exploded hexagons. -/
lemma pE_m1 {x : G} (h : ¬ pE π a b c g y x) : ¬ pE π a b c g y (x * m1 π a b c D g y x) := by
  unfold m1
  split_ifs with h1 h2
  · rwa [pE_a Hq ya yb yc R]
  · intro h3
    have h4 := pE_P Hq ya yb yc R h3 ((pP_c Hq ya yb yc R).2 h2)
    exact h1 ((pI_c Hq ya yb yc R h2).1 (pE_I Hq ya yb yc R (pN_E Hq ya yb yc R h4)))
  · rwa [pE_b Hq ya yb yc R]

lemma m1'_step (x : G) : m1' π a b c D g y (x * m1' π a b c D g y x) = m1' π a b c D g y x ∧
    m1' π a b c D g y x * m1' π a b c D g y x = 1 := by
  by_cases h : pE π a b c g y x
  · have e : m1' π a b c D g y x = b := ite_eq_left h
    rw [e]
    exact ⟨ite_eq_left ((pE_b Hq ya yb yc R).2 h), H.b2⟩
  · have e : m1' π a b c D g y x = m1 π a b c D g y x := ite_eq_right h
    have h1 := m1_step H Hq ya yb yc R x
    rw [e]
    refine ⟨?_, h1.2⟩
    unfold m1'
    rw [ite_eq_right (pE_m1 H Hq ya yb yc R h), h1.1]

lemma m3_step (x : G) : m3 π b c D g y (x * m3 π b c D g y x) = m3 π b c D g y x ∧
    m3 π b c D g y x * m3 π b c D g y x = 1 := by
  by_cases h : pG π b c g y x
  · have e : m3 π b c D g y x = w b c y := ite_eq_left h
    rw [e]
    exact ⟨ite_eq_left (pG_w Hq ya yb yc R h), ww H⟩
  by_cases h' : pN π b c g y x
  · have e : m3 π b c D g y x = b := by unfold m3; rw [ite_eq_right h, ite_eq_left h']
    rw [e]
    refine ⟨?_, H.b2⟩
    have h2 := (pN_b Hq ya yb yc R).2 h'
    unfold m3
    rw [ite_eq_right (fun h3 => pG_N Hq ya yb yc R h3 h2), ite_eq_left h2]
  by_cases h2 : pP π D g x
  · have e : m3 π b c D g y x = c := by
      unfold m3; rw [ite_eq_right h, ite_eq_right h', ite_eq_left h2]
    rw [e]
    refine ⟨?_, H.c2⟩
    have h3 := (pP_c Hq ya yb yc R).2 h2
    have h4 : ¬ (pG π b c g y (x * c) ∨ pN π b c g y (x * c)) := by
      rw [← pI_iff Hq ya yb yc R h3, pI_c Hq ya yb yc R h2, pI_iff Hq ya yb yc R h2]
      exact fun h5 => h5.elim h h'
    unfold m3
    rw [ite_eq_right fun h5 => h4 (Or.inl h5), ite_eq_right fun h5 => h4 (Or.inr h5), ite_eq_left h3]
  · have e : ∀ z : G, ¬ pP π D g z → m3 π b c D g y z = b := fun z hy => by
      unfold m3
      rw [ite_eq_right fun h5 => hy (pG_P Hq ya yb yc R h5), ite_eq_right fun h5 => hy (pN_P Hq ya yb yc R h5),
        ite_eq_right hy]
    rw [e x h2]
    exact ⟨e _ (by rwa [pP_b Hq ya yb yc R]), H.b2⟩

omit H Hq ya yb yc R in
/-- A choice of generators that is constant on the pairs gives a pairing. -/
lemma mat_of {m : G → G} (h : ∀ x, m (x * m x) = m x ∧ m x * m x = 1) (hχ : ∀ x, χ (m x) = -1) :
    Mat χ (fun x => x * m x) :=
  ⟨fun x => by rw [(h x).1, mul_assoc, (h x).2, mul_one], fun x => by rw [map_mul, hχ]; simp⟩

omit H Hq ya yb yc R in
include xb xc in
lemma w_chi : χ (w b c y) = -1 := by unfold w; simp [xb, xc]

include xa xb xc

lemma M1 : Mat χ (fun x => x * m1 π a b c D g y x) :=
  mat_of (m1_step H Hq ya yb yc R) fun x => by unfold m1; split_ifs <;> assumption
lemma M1' : Mat χ (fun x => x * m1' π a b c D g y x) :=
  mat_of (m1'_step H Hq ya yb yc R) fun x => by unfold m1' m1; split_ifs <;> assumption
lemma M3 : Mat χ (fun x => x * m3 π b c D g y x) :=
  mat_of (m3_step H Hq ya yb yc R) fun x => by
    unfold m3; split_ifs <;> first | assumption | exact w_chi xb xc
lemma M2 : Mat χ (fun x => x * m2 π b c D g x) :=
  mat_of (fun x => by
    unfold m2
    by_cases h : pP π D g x
    · simp only [h, ite_true, pP_b Hq ya yb yc R, H.b2, and_self]
    · simp only [h, ite_false, pP_c Hq ya yb yc R, H.c2, and_self]) fun x => by
    unfold m2; split_ifs <;> assumption

/-- The first step: rotations of the exploded hexagons. -/
lemma sign1 [Fintype G] : Equiv.Perm.sign (th (M1' H xa xb xc Hq ya yb yc R) (M1 H xa xb xc Hq ya yb yc R)) = 1 := by
  refine sign_cube _ _ fun x _ => ?_
  by_cases h : pE π a b c g y x
  · have key : ∀ z, pE π a b c g y z → z * m1 π a b c D g y z *
        m1' π a b c D g y (z * m1 π a b c D g y z) = z * a * b ∧ pE π a b c g y (z * a * b) := by
      intro z hy
      have h1 := (pE_a Hq ya yb yc R).2 hy
      have e : m1 π a b c D g y z = a := ite_eq_left (pE_I Hq ya yb yc R hy)
      rw [e]
      exact ⟨by unfold m1'; rw [ite_eq_left h1], (pE_b Hq ya yb yc R).2 h1⟩
    obtain ⟨e1, h1⟩ := key x h
    obtain ⟨e2, h2⟩ := key _ h1
    rw [e1, e2, (key _ h2).1, H.aba, H.bb, H.bb, H.aa]
  · have e : x * m1 π a b c D g y x * m1' π a b c D g y (x * m1 π a b c D g y x) = x := by
      have h1 := m1_step H Hq ya yb yc R x
      unfold m1'
      rw [ite_eq_right (pE_m1 H Hq ya yb yc R h), h1.1, mul_assoc, h1.2, mul_one]
    rw [e, e, e]

end


end ReflFinal
