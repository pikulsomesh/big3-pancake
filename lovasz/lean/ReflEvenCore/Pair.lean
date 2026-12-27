import ReflEvenCore.Sets

/-! The parity of the number of cycles in the preimage of the 2-factor of the curve. This file: the
pairings of the elements of `G`, and their products. -/

namespace ReflEvenCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection (atP Ex ou t2 u1 nxt_nb Mat th th_apply sign_cube)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- Elements over the changed ones, over `P_0`, `P_1`, over exploded hexagons, over inner elements,
over entries and exits. -/
def pI (π : G →* Q) (a b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (x : G) : Prop :=
  InC (π b) (π c) g i (π x) ∨ InB (π a) (π b) (π c) g i neg (π x)
def pP (π : G →* Q) (D : Subgroup G) (g : ZMod 2 → Q) (x : G) : Prop := atP (D.map π) g (π x)
def pE (π : G →* Q) (a b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (x : G) : Prop :=
  Ex (π a) (π b) (π c) g i (π x)
def pN (π : G →* Q) (b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (x : G) : Prop :=
  Inner (π b) (π c) g i (π x)
def pG (π : G →* Q) (b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (x : G) : Prop :=
  ∃ k, π x = g k ∨ π x = ou (π b) (π c) g i k

/-- The way through `P_k`. -/
def w (b c : G) (i : ZMod 2 → ℕ) : G := (c * b) ^ (i 0 + 1) * b

noncomputable def m1 (π : G →* Q) (a b c : G) (D : Subgroup G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (x : G) : G := if pI π a b c g i neg x then a else if pP π D g x then c else b
noncomputable def m1' (π : G →* Q) (a b c : G) (D : Subgroup G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (x : G) : G := if pE π a b c g i x then b else m1 π a b c D g i neg x
noncomputable def m3 (π : G →* Q) (b c : G) (D : Subgroup G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ)
    (x : G) : G := if pG π b c g i x then w b c i else if pN π b c g i x then b else
      if pP π D g x then c else b
noncomputable def m2 (π : G →* Q) (b c : G) (D : Subgroup G) (g : ZMod 2 → Q) (x : G) : G :=
  if pP π D g x then b else c

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (Hq : Pts (π a) (π b) (π c) (D.map π))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (R : Wk (π a) (π b) (π c) (D.map π) χq g i neg)
include Hq yb yc R

lemma pI_a {x : G} (h : pI π a b c g i neg x) : pI π a b c g i neg (x * a) := by
  unfold pI; rw [map_mul]; exact act_a Hq (cv Hq yb yc R) h
lemma pP_b {x : G} : pP π D g (x * b) ↔ pP π D g x := by
  unfold pP; rw [map_mul]; exact atP_b Hq yb yc R
lemma pP_c {x : G} : pP π D g (x * c) ↔ pP π D g x := by
  unfold pP; rw [map_mul]; exact atP_c Hq yb yc R
lemma pE_a {x : G} : pE π a b c g i (x * a) ↔ pE π a b c g i x := by
  unfold pE; rw [map_mul]; exact ex_a Hq yb yc R
lemma pE_b {x : G} : pE π a b c g i (x * b) ↔ pE π a b c g i x := by
  unfold pE; rw [map_mul]; exact ex_b Hq yb yc R
lemma pN_b {x : G} : pN π b c g i (x * b) ↔ pN π b c g i x := by
  unfold pN; rw [map_mul]; exact Inner.mul_b Hq
lemma pE_I {x : G} (h : pE π a b c g i x) : pI π a b c g i neg x := ex_in Hq yb yc R h

/-- In a point `P_k` the changed elements are those over the segment. -/
lemma pI_P {x : G} (h : pP π D g x) : pI π a b c g i neg x ↔ InC (π b) (π c) g i (π x) :=
  ⟨fun h1 => h1.resolve_right fun h2 => inB_atP Hq yb yc R h2 h, Or.inl⟩
/-- Elsewhere they are those over a cut edge. -/
lemma pI_O {x : G} (h : ¬ pP π D g x) : pI π a b c g i neg x ↔ InB (π a) (π b) (π c) g i neg (π x) :=
  ⟨fun h1 => h1.resolve_left fun h2 => h (inC_atP Hq yb yc R h2), Or.inr⟩
lemma pI_c {x : G} (h : pP π D g x) : pI π a b c g i neg (x * c) ↔ pI π a b c g i neg x := by
  rw [pI_P Hq yb yc R h, pI_P Hq yb yc R ((pP_c Hq yb yc R).2 h), map_mul]
  exact inC_c Hq yb yc R
lemma pI_b {x : G} (h : ¬ pP π D g x) : pI π a b c g i neg (x * b) ↔ pI π a b c g i neg x := by
  rw [pI_O Hq yb yc R h, pI_O Hq yb yc R (by rwa [pP_b Hq yb yc R]), map_mul]
  exact inB_b Hq yb yc R

lemma pI_iff {x : G} (h : pP π D g x) : pI π a b c g i neg x ↔ pG π b c g i x ∨ pN π b c g i x := by
  rw [pI_P Hq yb yc R h, inC_iff Hq yb yc R, ← or_assoc]
  refine or_congr_left ?_
  unfold pG
  rw [← exists_or]
lemma pG_P {x : G} (h : pG π b c g i x) : pP π D g x := by
  obtain ⟨k, h | h⟩ := h <;> unfold pP <;> rw [h]
  exacts [⟨k, rfl⟩, ⟨k, ou_p Hq yb yc R k⟩]
lemma pN_P {x : G} (h : pN π b c g i x) : pP π D g x := inC_atP Hq yb yc R (Inner.inC Hq h)
lemma pN_E {x : G} (h : pN π b c g i x) : pE π a b c g i x := inner_ex Hq h
lemma pE_P {x : G} (h : pE π a b c g i x) (h' : pP π D g x) : pN π b c g i x := ex_atP Hq yb yc R h h'
lemma pG_N {x : G} (h : pG π b c g i x) : ¬ pN π b c g i x := by
  obtain ⟨k, h | h⟩ := h <;> unfold pN <;> rw [h]
  exacts [g_not_inner Hq yb yc R k, ou_not_inner Hq yb yc R k]

lemma ik (k : ZMod 2) : i k = i 0 := by
  rcases t2 0 k with rfl | rfl
  exacts [rfl, R.si 0]

/-- The way through `P_k` leads from the entry to the exit and back. -/
lemma pw (k : ZMod 2) : g k * π (w b c i) = ou (π b) (π c) g i k ∧
    ou (π b) (π c) g i k * π (w b c i) = g k := by
  have h1 : g k * π (w b c i) = ou (π b) (π c) g i k := by
    unfold w ou; rw [ik Hq yb yc R k]; simp only [map_mul, map_pow, mul_assoc]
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

lemma pG_w {x : G} (h : pG π b c g i x) : pG π b c g i (x * w b c i) := by
  obtain ⟨k, h | h⟩ := h
  · exact ⟨k, Or.inr (by rw [map_mul, h, (pw Hq yb yc R k).1])⟩
  · exact ⟨k, Or.inl (by rw [map_mul, h, (pw Hq yb yc R k).2])⟩

omit Hq yb yc R in
include H in
lemma ww : w b c i * w b c i = 1 := by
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

lemma m1_step (x : G) : m1 π a b c D g i neg (x * m1 π a b c D g i neg x) = m1 π a b c D g i neg x ∧
    m1 π a b c D g i neg x * m1 π a b c D g i neg x = 1 := by
  by_cases h : pI π a b c g i neg x
  · have e : m1 π a b c D g i neg x = a := ite_eq_left h
    rw [e]
    exact ⟨ite_eq_left (pI_a Hq yb yc R h), H.a2⟩
  by_cases h' : pP π D g x
  · have e : m1 π a b c D g i neg x = c := by unfold m1; rw [ite_eq_right h, ite_eq_left h']
    rw [e]
    refine ⟨?_, H.c2⟩
    unfold m1
    rw [ite_eq_right (by rwa [pI_c Hq yb yc R h']), ite_eq_left ((pP_c Hq yb yc R).2 h')]
  · have e : m1 π a b c D g i neg x = b := by unfold m1; rw [ite_eq_right h, ite_eq_right h']
    rw [e]
    refine ⟨?_, H.b2⟩
    unfold m1
    rw [ite_eq_right (by rwa [pI_b Hq yb yc R h']), ite_eq_right (by rwa [pP_b Hq yb yc R])]

/-- `m1` does not leave or enter the exploded hexagons. -/
lemma pE_m1 {x : G} (h : ¬ pE π a b c g i x) : ¬ pE π a b c g i (x * m1 π a b c D g i neg x) := by
  unfold m1
  split_ifs with h1 h2
  · rwa [pE_a Hq yb yc R]
  · intro h3
    have h4 := pE_P Hq yb yc R h3 ((pP_c Hq yb yc R).2 h2)
    exact h1 ((pI_c Hq yb yc R h2).1 (pE_I Hq yb yc R (pN_E Hq yb yc R h4)))
  · rwa [pE_b Hq yb yc R]

lemma m1'_step (x : G) : m1' π a b c D g i neg (x * m1' π a b c D g i neg x) = m1' π a b c D g i neg x ∧
    m1' π a b c D g i neg x * m1' π a b c D g i neg x = 1 := by
  by_cases h : pE π a b c g i x
  · have e : m1' π a b c D g i neg x = b := ite_eq_left h
    rw [e]
    exact ⟨ite_eq_left ((pE_b Hq yb yc R).2 h), H.b2⟩
  · have e : m1' π a b c D g i neg x = m1 π a b c D g i neg x := ite_eq_right h
    have h1 := m1_step H Hq yb yc R x
    rw [e]
    refine ⟨?_, h1.2⟩
    unfold m1'
    rw [ite_eq_right (pE_m1 H Hq yb yc R h), h1.1]

lemma m3_step (x : G) : m3 π b c D g i (x * m3 π b c D g i x) = m3 π b c D g i x ∧
    m3 π b c D g i x * m3 π b c D g i x = 1 := by
  by_cases h : pG π b c g i x
  · have e : m3 π b c D g i x = w b c i := ite_eq_left h
    rw [e]
    exact ⟨ite_eq_left (pG_w Hq yb yc R h), ww H⟩
  by_cases h' : pN π b c g i x
  · have e : m3 π b c D g i x = b := by unfold m3; rw [ite_eq_right h, ite_eq_left h']
    rw [e]
    refine ⟨?_, H.b2⟩
    have h2 := (pN_b Hq yb yc R).2 h'
    unfold m3
    rw [ite_eq_right (fun h3 => pG_N Hq yb yc R h3 h2), ite_eq_left h2]
  by_cases h2 : pP π D g x
  · have e : m3 π b c D g i x = c := by
      unfold m3; rw [ite_eq_right h, ite_eq_right h', ite_eq_left h2]
    rw [e]
    refine ⟨?_, H.c2⟩
    have h3 := (pP_c Hq yb yc R).2 h2
    have h4 : ¬ (pG π b c g i (x * c) ∨ pN π b c g i (x * c)) := by
      rw [← pI_iff Hq yb yc R h3, pI_c Hq yb yc R h2, pI_iff Hq yb yc R h2]
      exact fun h5 => h5.elim h h'
    unfold m3
    rw [ite_eq_right fun h5 => h4 (Or.inl h5), ite_eq_right fun h5 => h4 (Or.inr h5), ite_eq_left h3]
  · have e : ∀ y : G, ¬ pP π D g y → m3 π b c D g i y = b := fun y hy => by
      unfold m3
      rw [ite_eq_right fun h5 => hy (pG_P Hq yb yc R h5), ite_eq_right fun h5 => hy (pN_P Hq yb yc R h5),
        ite_eq_right hy]
    rw [e x h2]
    exact ⟨e _ (by rwa [pP_b Hq yb yc R]), H.b2⟩

omit H Hq yb yc R in
/-- A choice of generators that is constant on the pairs gives a pairing. -/
lemma mat_of {m : G → G} (h : ∀ x, m (x * m x) = m x ∧ m x * m x = 1) (hχ : ∀ x, χ (m x) = -1) :
    Mat χ (fun x => x * m x) :=
  ⟨fun x => by rw [(h x).1, mul_assoc, (h x).2, mul_one], fun x => by rw [map_mul, hχ]; simp⟩

omit H Hq yb yc R in
include xb xc in
lemma w_chi : χ (w b c i) = -1 := by unfold w; simp [xb, xc]

include xa xb xc

lemma M1 : Mat χ (fun x => x * m1 π a b c D g i neg x) :=
  mat_of (m1_step H Hq yb yc R) fun x => by unfold m1; split_ifs <;> assumption
lemma M1' : Mat χ (fun x => x * m1' π a b c D g i neg x) :=
  mat_of (m1'_step H Hq yb yc R) fun x => by unfold m1' m1; split_ifs <;> assumption
lemma M3 : Mat χ (fun x => x * m3 π b c D g i x) :=
  mat_of (m3_step H Hq yb yc R) fun x => by
    unfold m3; split_ifs <;> first | assumption | exact w_chi xb xc
lemma M2 : Mat χ (fun x => x * m2 π b c D g x) :=
  mat_of (fun x => by
    unfold m2
    by_cases h : pP π D g x
    · simp only [h, ite_true, pP_b Hq yb yc R, H.b2, and_self]
    · simp only [h, ite_false, pP_c Hq yb yc R, H.c2, and_self]) fun x => by
    unfold m2; split_ifs <;> assumption

/-- The first step: rotations of the exploded hexagons. -/
lemma sign1 [Fintype G] : Equiv.Perm.sign (th (M1' H xa xb xc Hq yb yc R) (M1 H xa xb xc Hq yb yc R)) = 1 := by
  refine sign_cube _ _ fun x _ => ?_
  by_cases h : pE π a b c g i x
  · have key : ∀ y, pE π a b c g i y → y * m1 π a b c D g i neg y *
        m1' π a b c D g i neg (y * m1 π a b c D g i neg y) = y * a * b ∧ pE π a b c g i (y * a * b) := by
      intro y hy
      have h1 := (pE_a Hq yb yc R).2 hy
      have e : m1 π a b c D g i neg y = a := ite_eq_left (pE_I Hq yb yc R hy)
      rw [e]
      exact ⟨by unfold m1'; rw [ite_eq_left h1], (pE_b Hq yb yc R).2 h1⟩
    obtain ⟨e1, h1⟩ := key x h
    obtain ⟨e2, h2⟩ := key _ h1
    rw [e1, e2, (key _ h2).1, H.aba, H.bb, H.bb, H.aa]
  · have e : x * m1 π a b c D g i neg x * m1' π a b c D g i neg (x * m1 π a b c D g i neg x) = x := by
      have h1 := m1_step H Hq yb yc R x
      unfold m1'
      rw [ite_eq_right (pE_m1 H Hq yb yc R h), h1.1, mul_assoc, h1.2, mul_one]
    rw [e, e, e]

end

end ReflEvenCore
