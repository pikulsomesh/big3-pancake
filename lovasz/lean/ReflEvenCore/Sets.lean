import ReflEvenCore.Ring
import Reflection.Odd

/-! Sets of elements that the curve distinguishes, and how they behave under the three generators. -/

namespace ReflEvenCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection (atP Ex ou t2 u1 cyl_eq nxt_nb)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Wk a b c D χ g i neg)
include H xb xc R

lemma ou_p (k : ZMod 2) : ((ou b c g i k : G) : G ⧸ D) = g k := by rw [ou, H.pb, p_pow H]

lemma ou_chi (k : ZMod 2) : χ (ou b c g i k) = -1 := by
  rw [ou, chi_b xb, chi_pow xb xc, R.sign]

lemma inner_p {k : ZMod 2} {j : ℕ} {x : G} (h : x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * b) :
    (x : G ⧸ D) = g k := by
  rcases h with rfl | rfl
  exacts [p_pow H _ _, by rw [H.pb, p_pow H]]

lemma g_not_inner (k : ZMod 2) : ¬ Inner b c g i (g k) := by
  rintro ⟨k', j, h0, hj, h⟩
  obtain rfl := R.inj _ _ (inner_p H xb xc R h)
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
  obtain rfl := R.inj _ _ ((ou_p H xb xc R k).symm.trans (inner_p H xb xc R h))
  have t := R.turn k
  rcases h with h | h
  · have := congrArg χ h
    rw [ou_chi H xb xc R, chi_pow xb xc, R.sign] at this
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

lemma inC_atP {x : G} (h : InC b c g i x) : atP D g x := InC.on H (cv H xb xc R) h

lemma inB_atP {x : G} (h : InB a b c g i neg x) : ¬ atP D g x := by
  obtain ⟨u, hu, h1, -⟩ := InB.pt H (cv H xb xc R) h
  rintro ⟨k, hk⟩
  exact Cut.not_P H (cv H xb xc R) hu k (h1.symm.trans hk)

omit H xb xc R in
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
    exact absurd (Or.inl ⟨l, h1.symm.trans hl⟩) (exOff H xb xc R h0 hj s)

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

lemma atP_b {x : G} : atP D g (x * b) ↔ atP D g x := by unfold atP; rw [H.pb]
lemma atP_c {x : G} : atP D g (x * c) ↔ atP D g x := by unfold atP; rw [pc H]

lemma inC_c {x : G} : InC b c g i (x * c) ↔ InC b c g i x :=
  ⟨fun h => by have := ShortChains.InC.mul_c H h; rwa [cc H] at this, ShortChains.InC.mul_c H⟩
lemma inB_b {x : G} : InB a b c g i neg (x * b) ↔ InB a b c g i neg x :=
  ⟨fun h => by have := ShortChains.InB.mul_b H h; rwa [H.bb] at this, ShortChains.InB.mul_b H⟩

lemma ex_a {x : G} : Ex a b c g i (x * a) ↔ Ex a b c g i x := by unfold Ex; rw [hx_a H]
lemma ex_b {x : G} : Ex a b c g i (x * b) ↔ Ex a b c g i x := by unfold Ex; rw [hx_b H]

lemma kinds3 (x : G) : (∃ k, x = g k) ∨ (∃ k, x = ou b c g i k) ∨ Inner b c g i x ∨
    (¬ InC b c g i x ∧ atP D g x) ∨ ¬ atP D g x := by
  by_cases h1 : InC b c g i x
  · rcases (inC_iff H xb xc R).1 h1 with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  by_cases h3 : atP D g x
  exacts [Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))), Or.inr (Or.inr (Or.inr (Or.inr h3)))]

/-! ### The symmetry -/

lemma sym_f {s : G} (hs : ∀ k, s * g k = g (k + 1)) :
    (∀ x, atP D g (s * x) ↔ atP D g x) ∧ (∀ x, Inner b c g i (s * x) ↔ Inner b c g i x) ∧
    ∀ x, (∃ k, s * x = g k ∨ s * x = ou b c g i k) ↔ ∃ k, x = g k ∨ x = ou b c g i k := by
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
  refine ⟨k1, k2, up (fun x => ∃ k, x = g k ∨ x = ou b c g i k) ?_⟩
  rintro x ⟨k, rfl | rfl⟩
  exacts [⟨k + 1, Or.inl (hs k)⟩, ⟨k + 1, Or.inr (ho k)⟩]

end

end ReflEvenCore
