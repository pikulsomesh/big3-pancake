import ReflTop.Special
import ReflDense.Bags

/-! The cycles of the 2-factor of the closed curve through `P₀`, `P₁`: each covers one point, the two ends
of a band, two bands with a common end, or the points of the curve. -/

namespace ReflMap

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- Points in one component of bands. -/
def Ch (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (p q : G ⧸ D) : Prop :=
  q = p ∨ Bd a b c D g i p q ∨ ∃ s, Cm a b c D g i s ∧ Bd a b c D g i p s ∧ Bd a b c D g i s q

/-- the bag of a point -/
noncomputable def bagC (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (p : G ⧸ D) : Cyl a b c g i neg :=
  if OnC a b c D g i neg p then cyl a b c g i neg (g 0) else cyl a b c g i neg p.out

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
variable [Finite G]
include H xa xb xc E R

/-- No band has both ends in two bands. -/
lemma no_rg {p q : G ⧸ D} (h : Bd a b c D g i p q) (hp : Cm a b c D g i p) : ¬ Cm a b c D g i q := by
  obtain ⟨k, j, s, h0, hj, rfl, rfl⟩ := h
  intro hq
  cases s
  · exact no_rings H xa xb xc E R h0 hj hp hq
  · exact no_rings H xa xb xc E R h0 hj hq hp

lemma ch_step {p q w : G ⧸ D} (h : Ch a b c D g i p q) (h' : Bd a b c D g i q w) :
    Ch a b c D g i p w := by
  rcases h with rfl | h | ⟨s, hs, h1, h2⟩
  · exact Or.inr (Or.inl h')
  · by_cases hw : w = p
    · exact Or.inl hw
    · exact Or.inr (Or.inr ⟨q, cm_of H xb xc E R h.symm h' hw, h, h'⟩)
  · by_cases hw : w = s
    · exact Or.inr (Or.inl (hw ▸ h1))
    · exact absurd (cm_of H xb xc E R h2.symm h' hw) (no_rg H xa xb xc E R h2 hs)

lemma ch_trans {p q w : G ⧸ D} (h : Ch a b c D g i p q) (h' : Ch a b c D g i q w) :
    Ch a b c D g i p w := by
  rcases h' with rfl | h' | ⟨s, -, h1, h2⟩
  · exact h
  · exact ch_step H xa xb xc E R h h'
  · exact ch_step H xa xb xc E R (ch_step H xa xb xc E R h h1) h2

lemma ch_off {p q : G ⧸ D} (h : Ch a b c D g i p q) (hp : ¬ OnC a b c D g i neg p) :
    ¬ OnC a b c D g i neg q := by
  rcases h with rfl | h | ⟨s, -, -, h⟩
  · exact hp
  · exact h.symm.choose_spec.off H xb xc E R
  · exact h.symm.choose_spec.off H xb xc E R

lemma ch_reach {x y : G} (h : Re a b c g i neg x y) :
    (OnC a b c D g i neg (rep a b c D g i x) ∧ OnC a b c D g i neg (rep a b c D g i y)) ∨
    (¬ OnC a b c D g i neg (rep a b c D g i x) ∧ Ch a b c D g i (rep a b c D g i x) (rep a b c D g i y)) := by
  have C := cv H xb xc E R
  have refl : ∀ {x y : G}, rep a b c D g i x = rep a b c D g i y →
    (OnC a b c D g i neg (rep a b c D g i x) ∧ OnC a b c D g i neg (rep a b c D g i y)) ∨
    (¬ OnC a b c D g i neg (rep a b c D g i x) ∧ Ch a b c D g i (rep a b c D g i x) (rep a b c D g i y)) := by
    intro x y h
    by_cases h1 : OnC a b c D g i neg (rep a b c D g i x)
    · exact Or.inl ⟨h1, h ▸ h1⟩
    · exact Or.inr ⟨h1, Or.inl h.symm⟩
  have hex : ∀ {x y : G} {k : ZMod 2} {j : ℕ} (_ : 0 < j) (_ : j ≤ i k)
      (_ : hx a b x = hx a b (g k * (c * b) ^ j)) (_ : hx a b y = hx a b (g k * (c * b) ^ j)),
    (OnC a b c D g i neg (rep a b c D g i x) ∧ OnC a b c D g i neg (rep a b c D g i y)) ∨
    (¬ OnC a b c D g i neg (rep a b c D g i x) ∧ Ch a b c D g i (rep a b c D g i x) (rep a b c D g i y)) := by
    intro x y k j h0 hj h1 h2
    obtain ⟨s, h1⟩ := rep_hex H xb xc E R h0 hj h1
    obtain ⟨s', h2⟩ := rep_hex H xb xc E R h0 hj h2
    by_cases hs : s = s'
    · subst hs; exact refl (h1.trans h2.symm)
    · obtain rfl := bnot_of_ne hs
      refine Or.inr ⟨?_, Or.inr (Or.inl ⟨k, j, s, h0, hj, h1, h2⟩)⟩
      rw [h1]; exact exOff H xb xc E R h0 hj s
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact refl rfl
  | @cons x z y h _ ih =>
    have hs : (OnC a b c D g i neg (rep a b c D g i x) ∧ OnC a b c D g i neg (rep a b c D g i z)) ∨
        (¬ OnC a b c D g i neg (rep a b c D g i x) ∧
          Ch a b c D g i (rep a b c D g i x) (rep a b c D g i z)) := by
      obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
      rcases hs with hs | hs | hs
      · rw [hs] at h1 h2 ⊢
        have h3 : InC b c g i x ∨ InB a b c g i neg x := by
          by_contra h3
          push Not at h3
          exact h1 (ShortChains.col_a h3.1 h3.2).symm
        by_cases h4 : ∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b x = hx a b (g k * (c * b) ^ j)
        · obtain ⟨k, j, h0, hj, h4⟩ := h4
          exact hex h0 hj h4 (by rw [hx_a H, h4])
        · push Not at h4
          exact Or.inl ⟨long2 H xb xc E R h3 h4, long2 H xb xc E R (act_a H C h3)
            (by simpa only [hx_a H] using h4)⟩
      · rw [hs] at h1 h2 ⊢
        by_cases hI : Inner b c g i x
        · obtain ⟨k, j, h0, hj, hx1⟩ := hI
          have h3 : hx a b x = hx a b (g k * (c * b) ^ j) := by
            rcases hx1 with rfl | rfl <;> simp only [hx_b H]
          exact hex h0 hj h3 (by rw [hx_b H, h3])
        · exact refl (by rw [rep_not hI, rep_not fun h => hI ((Inner.mul_b H).1 h), H.pb])
      · rw [hs] at h1 h2 ⊢
        exact refl (by
          rw [rep_not fun h => h1 (col_c H C (Inner.inC H h)).symm,
            rep_not fun h => h2 (col_c H C (Inner.inC H h)).symm, pc H])
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases ih with ⟨h3, h4⟩ | ⟨h3, -⟩
      · exact Or.inl ⟨h1, h4⟩
      · exact absurd h2 h3
    · rcases ih with ⟨h3, -⟩ | ⟨-, h4⟩
      · exact absurd h3 (ch_off H xa xb xc E R h2 h1)
      · exact Or.inr ⟨h1, ch_trans H xa xb xc E R h2 h4⟩

lemma rep_off {x : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D)) : rep a b c D g i x = (x : G ⧸ D) :=
  rep_not (not_inner H xb xc E R fun k h' => h (Or.inl ⟨k, h'⟩))

include I

/-- The bag of an element off the curve. -/
lemma bagC_mk {x : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D)) :
    bagC a b c D g i neg (x : G ⧸ D) = cyl a b c g i neg x := by
  rw [bagC, ite_eq_right h, cyl_eq]
  exact (full_off2 H I xa xb xc E R (fun k h' => h (Or.inl ⟨k, h'⟩)) (QuotientGroup.out_eq' _)).symm

lemma ch_iff {p q : G ⧸ D} (h : ¬ OnC a b c D g i neg p) :
    bagC a b c D g i neg q = bagC a b c D g i neg p ↔ Ch a b c D g i p q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  constructor
  · intro h1
    rw [bagC_mk H I xa xb xc E R h] at h1
    by_cases h2 : OnC a b c D g i neg (y : G ⧸ D)
    · rw [bagC, ite_eq_left h2, cyl_eq] at h1
      have h3 : rep a b c D g i (g 0) = (g 0 : G ⧸ D) ∨ True := Or.inr trivial
      rcases ch_reach H xa xb xc E R h1.symm with h4 | ⟨-, h4⟩
      · rw [rep_off H xa xb xc E R h] at h4; exact absurd h4.1 h
      · rw [rep_off H xa xb xc E R h] at h4
        have h5 := ch_off H xa xb xc E R h4 h
        have h6 : ¬ Inner b c g i (g 0) := by
          rintro ⟨k, j, h0, hj, h7⟩
          have t := R.turn k
          rcases t2 0 k with rfl | rfl
          · rcases h7 with h7 | h7
            · have h8 : g 0 * (c * b) ^ 0 = g 0 * (c * b) ^ j := by simpa using h7
              have := pow_inj (b := b) (c := c) (by omega) (by omega) h8
              omega
            · have := congrArg χ h7
              rw [chi_b xb, chi_pow xb xc, R.sign] at this
              exact absurd this (by decide)
          · refine pne H R 0 ?_
            rcases h7 with h7 | h7
            · rw [h7, p_pow H]
            · rw [h7, H.pb, p_pow H]
        rw [rep_not h6] at h5
        exact absurd (Or.inl ⟨0, rfl⟩) h5
    · rw [bagC_mk H I xa xb xc E R h2, cyl_eq] at h1
      rcases ch_reach H xa xb xc E R h1.symm with h4 | ⟨-, h4⟩
      · rw [rep_off H xa xb xc E R h] at h4; exact absurd h4.1 h
      · rwa [rep_off H xa xb xc E R h, rep_off H xa xb xc E R h2] at h4
  · intro h1
    have h2 := ch_off H xa xb xc E R h1 h
    rw [bagC_mk H I xa xb xc E R h, bagC_mk H I xa xb xc E R h2, cyl_eq]
    rcases h1 with h1 | h1 | ⟨s, -, h1, h3⟩
    · exact full_off2 H I xa xb xc E R (fun k h' => h2 (Or.inl ⟨k, h'⟩)) h1.symm
    · exact (ReflTop.reach_bd H I xa xb xc E R h1).symm
    · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective s
      exact ((ReflTop.reach_bd H I xa xb xc E R h1).trans (ReflTop.reach_bd H I xa xb xc E R h3)).symm

lemma bagC_on {p q : G ⧸ D} (h : OnC a b c D g i neg p) :
    bagC a b c D g i neg q = bagC a b c D g i neg p ↔ OnC a b c D g i neg q := by
  constructor
  · intro h1
    by_contra h2
    exact ch_off H xa xb xc E R ((ch_iff H I xa xb xc E R h2).1 h1.symm) h2 h
  · intro h1; rw [bagC, bagC, ite_eq_left h, ite_eq_left h1]

lemma bagC_surj : Function.Surjective (bagC a b c D g i neg) := by
  intro z
  obtain ⟨x, rfl⟩ := z.exists_rep
  change ∃ p, bagC a b c D g i neg p = cyl a b c g i neg x
  by_cases h : OnC a b c D g i neg (rep a b c D g i x)
  · refine ⟨(g 0 : G), ?_⟩
    rw [bagC, ite_eq_left (show OnC a b c D g i neg (g 0 : G ⧸ D) from Or.inl ⟨0, rfl⟩), cyl_eq]
    exact long_reach H I xa xb xc E R h 0
  · obtain ⟨y, -, y2, y3⟩ := rep_reach H I xa xb xc E R x
    refine ⟨(y : G ⧸ D), ?_⟩
    rw [bagC_mk H I xa xb xc E R (by rw [y2]; exact h), cyl_eq]
    exact y3.symm

/-- On a hexagon without two points in one bag, the cycles are the bags of the points. -/
lemma cyl_bag {x : G} (h : ∀ k j, 0 < j → j ≤ i k → hx a b x ≠ hx a b (g k * (c * b) ^ j)) :
    cyl a b c g i neg x = bagC a b c D g i neg (x : G ⧸ D) := by
  by_cases h1 : OnC a b c D g i neg (x : G ⧸ D)
  · rw [bagC, ite_eq_left h1, cyl_eq]
    refine (long_reach H I xa xb xc E R ?_ 0).symm
    rwa [Reflection.rep_not]
    rintro ⟨k, j, h0, hj, h2⟩
    refine h k j h0 hj ?_
    rcases h2 with rfl | rfl <;> simp only [hx_b H]
  · exact (bagC_mk H I xa xb xc E R h1).symm

end

end ReflMap
