import ReflEvenCore.Parity
import OverlapDense.Strong

/-! The 2-factor of the curve after untouched hexagons are switched: which elements leave out the letter
`b` or `c`, and the hexagons on which all `a`-edges are used. -/

namespace ReflOdd

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore
open Reflection (atP t2 u1)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {cq : G → G}

/-- `cq` is obtained from `col0` by switching untouched hexagons. -/
structure Sd (a b c : G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (cq : G → G) : Prop where
  cc : ∀ x, cq x = c ↔ InC b c g i x
  bb : ∀ x, InB a b c g i neg x → cq x = b
  ss : ∀ x, cq x = b → InB a b c g i neg x ∨ ∀ y, hx a b y = hx a b x → cq y = b

/-- all `a`-edges of the hexagon of `q` are used -/
def Al (a b : G) (cq : G → G) (q : G) : Prop := ∀ x, hx a b x = hx a b q → cq x ≠ a

section
variable [Finite G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Wk a b c D χ g i neg)
include H I xa xb xc R

lemma fin_of_done {S : Finset G} (s1 : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a)
    (s4 : ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e')
    (hd : OverlapDense.Done a b c (col0 a b c g i neg) S cq) : Sd a b c g i neg cq := by
  have C := cv H xb xc R
  have h1 : ∀ x, InC b c g i x → cq x = c := fun x h => by
    rw [hd.off x fun e he hx' => I.ac ((s1 e he x hx').symm.trans (col_c H C h)), col_c H C h]
  have h2 : ∀ x, InB a b c g i neg x → cq x = b := fun x h => by
    rw [hd.off x fun e he hx' => I.ab ((s1 e he x hx').symm.trans (col_b H C h)), col_b H C h]
  have h3 : ∀ x, cq x ≠ a → (InC b c g i x ∧ cq x = c) ∨ (InB a b c g i neg x ∧ cq x = b) ∨
      ∀ y, hx a b y = hx a b x → cq y = b := by
    intro x hx'
    by_cases h : ∃ e ∈ S, x ∈ hexagon a b e
    · obtain ⟨e, he, hxe⟩ := h
      right; right
      have h5 := (hx_iff H).1 hxe
      rcases hd.on e he with h4 | h4
      · exact fun y hy => h4 y ((hx_iff H).2 (hy.trans h5))
      · refine absurd (h4 x hxe fun e' he' hne h6 => hne ?_) hx'
        exact s4 _ he' _ he (((hx_iff H).1 h6).symm.trans h5)
    · push Not at h
      have h4 := hd.off x h
      by_cases h5 : InC b c g i x
      · exact Or.inl ⟨h5, h1 x h5⟩
      by_cases h6 : InB a b c g i neg x
      · exact Or.inr (Or.inl ⟨h6, h2 x h6⟩)
      · rw [ShortChains.col_a h5 h6] at h4; exact absurd h4 hx'
  refine ⟨fun x => ⟨fun h => ?_, h1 x⟩, h2, fun x h => ?_⟩
  · rcases h3 x (by rw [h]; exact I.ac.symm) with h4 | ⟨-, h4⟩ | h4
    · exact h4.1
    · exact absurd (h4.symm.trans h) I.bc
    · exact absurd ((h4 x rfl).symm.trans h) I.bc
  · rcases h3 x (by rw [h]; exact I.ab.symm) with h4 | h4 | h4
    · exact absurd (h.symm.trans h4.2) I.bc
    · exact Or.inl h4.1
    · exact Or.inr h4

variable (F : Sd a b c g i neg cq)
include F

/-- The elements `g k (cb)^j` are different. -/
lemma g_inj {k l : ZMod 2} {j j' : ℕ} (hj : j ≤ i k) (hj' : j' ≤ i l)
    (h : g k * (c * b) ^ j = g l * (c * b) ^ j') : k = l ∧ j = j' := by
  have h1 : k = l := R.inj k l (by rw [← p_pow H (g k) j, h, p_pow H])
  subst h1
  have := R.turn k
  exact ⟨rfl, pow_injOn_Iio_orderOf (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (mul_left_cancel h)⟩

lemma chi_g (k : ZMod 2) (j : ℕ) : χ (g k * (c * b) ^ j) = 1 := by simp [R.sign, xb, xc]

/-- The even elements that leave out `c`. -/
lemma even_c {x : G} (h : cq x = c) (hx' : χ x = 1) : ∃ k j, j ≤ i k ∧ x = g k * (c * b) ^ j := by
  obtain ⟨k, j, hj, rfl | rfl⟩ := (F.cc x).1 h
  · exact ⟨k, j, hj, rfl⟩
  · rw [map_mul, chi_g H I xa xb xc R F, xc] at hx'; exact absurd hx' (by decide)

lemma chi_nxt (k : ZMod 2) : χ (nxt a b c g i k) = 1 := by simp [nxt, R.sign, xa, xb, xc]

lemma gb (h0 : Valid a b c cq) (k : ZMod 2) : cq (g k * b) = a := by
  have hP : atP D g (g k * b) := ⟨k, H.pb _⟩
  rcases (h0 (g k * b)).1 with h | h | h
  · exact h
  · rcases F.ss _ h with h1 | h1
    · exact absurd hP (inB_atP H xb xc R h1)
    · have h2 : cq (g k) = c := (F.cc _).2 ⟨k, 0, Nat.zero_le _, Or.inl (by simp)⟩
      exact absurd ((h1 (g k) (hx_b H _).symm).symm.trans h2) I.bc
  · obtain ⟨l, j, hj, h1 | h1⟩ := (F.cc _).1 h
    · have h2 := congrArg χ h1
      rw [chi_g H I xa xb xc R F, map_mul, R.sign, xb] at h2
      exact absurd h2 (by decide)
    · have h3 : k = l := R.inj k l (by rw [← H.pb (g k), h1, pc H, p_pow H])
      subst h3
      have h4 : (c * b) ^ (j + 1) = 1 := by
        have h5 := congrArg (· * b) (mul_left_cancel ((mul_assoc _ _ _).symm.trans h1.symm |>.trans rfl : g k * ((c * b) ^ j * c) = g k * b))
        simp only [I.b2] at h5
        rw [pow_succ, ← mul_assoc]; exact h5
      have h5 := Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h4)
      have := R.turn k
      omega

lemma not_al (h0 : Valid a b c cq) {k : ZMod 2} (hk : neg k) : ¬ Al a b cq (nxt a b c g i k) := fun h =>
  h (g (k + 1) * b) (by rw [hx_b H, R.next' k hk, hx_a H, hx_b H]) (gb H I xa xb xc R F h0 _)

lemma nxt_inj {k l : ZMod 2} (hk : neg k) (hl : neg l) (h : nxt a b c g i k = nxt a b c g i l) : k = l := by
  have h1 : g (k + 1) = g (l + 1) := by rw [R.next' k hk, R.next' l hl, h]
  exact add_right_cancel (R.inj _ _ (by rw [h1]))

lemma nxt_b {k : ZMod 2} (hk : neg k) : cq (nxt a b c g i k) = b ∧ cq (nxt a b c g i k * b) = b :=
  ⟨F.bb _ ⟨_, Or.inr ⟨k, hk, rfl⟩, Or.inl rfl⟩, F.bb _ ⟨_, Or.inr ⟨k, hk, rfl⟩, Or.inr rfl⟩⟩

/-- The even elements that leave out `b`. -/
lemma even_b {x : G} (h : cq x = b) (hx' : χ x = 1) :
    Al a b cq x ∨ ∃ k, neg k ∧ x = nxt a b c g i k := by
  rcases F.ss x h with ⟨u, hu, rfl | rfl⟩ | h1
  · rcases hu with ⟨k, j, j0, hj, hu⟩ | hu
    · left
      intro y hy
      have h1 : hx a b x = hx a b (g k * (c * b) ^ j) := by
        rcases hu with rfl | rfl
        · rw [hx_a H, hx_b H]
        · rw [hx_b H, hx_a H]
      have e1 : Cut a b c g i neg (g k * (c * b) ^ j * b * a) := Or.inl ⟨k, j, j0, hj, Or.inl rfl⟩
      have e2 : Cut a b c g i neg (g k * (c * b) ^ j * a * b) := Or.inl ⟨k, j, j0, hj, Or.inr rfl⟩
      have h2 := (hx_iff H).2 (hy.trans h1)
      rw [mem_hexagon] at h2
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2]
      · rw [(F.cc _).2 (Inner.inC H ⟨k, j, j0, hj, Or.inl rfl⟩)]; exact I.ac.symm
      · rw [(F.cc _).2 (Inner.inC H ⟨k, j, j0, hj, Or.inr rfl⟩)]; exact I.ac.symm
      · rw [F.bb _ ⟨_, e2, Or.inr (by rw [H.bb])⟩]; exact I.ab.symm
      · rw [F.bb _ ⟨_, e2, Or.inl rfl⟩]; exact I.ab.symm
      · rw [F.bb _ ⟨_, e1, Or.inl rfl⟩]; exact I.ab.symm
      · rw [F.bb _ ⟨_, e1, Or.inr rfl⟩]; exact I.ab.symm
    · exact Or.inr hu
  · have h2 : χ u = 1 := by
      rcases hu with ⟨k, j, -, -, rfl | rfl⟩ | ⟨k, -, rfl⟩ <;> simp [nxt, xa, xb, xc, R.sign]
    rw [map_mul, h2, xb] at hx'; exact absurd hx' (by decide)
  · exact Or.inl fun y hy => by rw [h1 y hy]; exact I.ab.symm

end

end ReflOdd
