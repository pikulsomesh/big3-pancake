import EvenSparse.Crv
import ReflEvenCore.Sets

/-! The closed curve through two points that lie on two common hexagons, in two groups with the same
points: the cycles of the two 2-factors correspond to each other. -/

namespace EvenLast

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore
open Reflection (BK Bd Cm Dirty Cyl cyl cyl_eq t2 u1 nxt_nb)
open TheoremD hiding Good Good.const Good.connected
open ShortChains hiding rep_not rep_inner
open Reflection (rep_not rep_inner)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (W : Wk a b c D χ g i neg)
include H xb xc W

/-- An element of an exploded hexagon belongs to an end of its band. -/
lemma rep_hex {x : G} {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hx' : hx a b x = hx a b (g k * (c * b) ^ j)) :
    ∃ s, rep a b c D g i x = (nb a b (g k * (c * b) ^ j) s : G) := by
  rcases hx_pts H hx' with h | ⟨s, h⟩
  · rw [rep_inner ⟨k, j, h0, hj, h⟩]
    rcases h with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · refine ⟨s, ?_⟩
    rw [rep_not, h]
    intro h'
    obtain ⟨l, hl⟩ := InC.on H (cv H xb xc W) (Inner.inC H h')
    rw [h] at hl; exact (cv H xb xc W).nbP k j h0 hj s l hl

/-- The other changed elements are on the curve. -/
lemma long2 {x : G} (h : InC b c g i x ∨ InB a b c g i neg x)
    (hx' : ∀ k j, 0 < j → j ≤ i k → hx a b x ≠ hx a b (g k * (c * b) ^ j)) :
    OnC a b c D g i neg (rep a b c D g i x) := by
  have h1 : ¬ Inner b c g i x := by
    rintro ⟨k, j, h0, hj, h1⟩
    refine hx' k j h0 hj ?_
    rcases h1 with rfl | rfl <;> simp only [hx_b H]
  rw [rep_not h1]
  rcases h with h | h
  · exact Or.inl (InC.on H (cv H xb xc W) h)
  · obtain ⟨u, hu, h2, h3⟩ := InB.pt H (cv H xb xc W) h
    have h4 : hx a b x = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
    rcases cut_form H hu with ⟨k, h5, rfl⟩ | ⟨k, j, s, h0, hj, -, h5, -⟩
    · exact Or.inr ⟨k, h5, h2⟩
    · exact absurd (h4.trans h5) (hx' k j h0 hj)

/-- One step along a cycle: the point stays, or it is the other end of a band, or both are on the curve. -/
lemma adj_cases {x y : G} (h : (fac a b c (col0 a b c g i neg)).Adj x y) :
    rep a b c D g i x = rep a b c D g i y ∨
    (∃ k j s t, 0 < j ∧ j ≤ i k ∧ rep a b c D g i x = (nb a b (g k * (c * b) ^ j) s : G) ∧
      rep a b c D g i y = (nb a b (g k * (c * b) ^ j) t : G)) ∨
    (OnC a b c D g i neg (rep a b c D g i x) ∧ OnC a b c D g i neg (rep a b c D g i y)) := by
  have C := cv H xb xc W
  have hex : ∀ k j, 0 < j → j ≤ i k → hx a b x = hx a b (g k * (c * b) ^ j) →
      hx a b y = hx a b (g k * (c * b) ^ j) → ∃ k j s t, 0 < j ∧ j ≤ i k ∧
        rep a b c D g i x = (nb a b (g k * (c * b) ^ j) s : G) ∧
        rep a b c D g i y = (nb a b (g k * (c * b) ^ j) t : G) := fun k j h0 hj h1 h2 => by
    obtain ⟨s, h1⟩ := rep_hex H xb xc W h0 hj h1
    obtain ⟨t, h2⟩ := rep_hex H xb xc W h0 hj h2
    exact ⟨k, j, s, t, h0, hj, h1, h2⟩
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with hs | hs | hs
  · rw [hs] at h1 h2 hex ⊢
    have h3 : InC b c g i x ∨ InB a b c g i neg x := by
      by_contra h3
      push Not at h3
      exact h1 (ShortChains.col_a h3.1 h3.2).symm
    by_cases h4 : ∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b x = hx a b (g k * (c * b) ^ j)
    · obtain ⟨k, j, h0, hj, h4⟩ := h4
      exact Or.inr (Or.inl (hex k j h0 hj h4 (by rw [hx_a H, h4])))
    · push Not at h4
      exact Or.inr (Or.inr ⟨long2 H xb xc W h3 h4, long2 H xb xc W (act_a H C h3)
        (by simpa only [hx_a H] using h4)⟩)
  · rw [hs] at h1 h2 hex ⊢
    by_cases hI : Inner b c g i x
    · obtain ⟨k, j, h0, hj, hx1⟩ := hI
      have h3 : hx a b x = hx a b (g k * (c * b) ^ j) := by
        rcases hx1 with rfl | rfl <;> simp only [hx_b H]
      exact Or.inr (Or.inl (hex k j h0 hj h3 (by rw [hx_b H, h3])))
    · exact Or.inl (by rw [rep_not hI, rep_not fun h => hI ((Inner.mul_b H).1 h), H.pb])
  · rw [hs] at h1 h2 ⊢
    exact Or.inl (by
      rw [rep_not fun h => h1 (col_c H C (Inner.inC H h)).symm,
        rep_not fun h => h2 (col_c H C (Inner.inC H h)).symm, pc H])

variable [Finite G]
include I xa

/-- Each point has an element that is not inner. -/
lemma exists_el (p : G ⧸ D) : ∃ v : G, ¬ Inner b c g i v ∧ (v : G ⧸ D) = p := by
  by_cases h : ∃ k, p = g k
  · obtain ⟨k, rfl⟩ := h
    exact ⟨g k, ReflEvenCore.g_not_inner H xb xc W k, rfl⟩
  · push Not at h
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨v, not_inner H I xa xb xc W h, rfl⟩

/-- The elements of a point that are not inner are on one cycle. -/
lemma full_pt {x y : G} (hx' : ¬ Inner b c g i x) (hy : ¬ Inner b c g i y) (h : (x : G ⧸ D) = y) :
    Re a b c g i neg x y := by
  by_cases hP : ∃ k, (x : G ⧸ D) = g k
  · obtain ⟨k, hk⟩ := hP
    exact (full_P H I xa xb xc (cv H xb xc W) hk hx').symm.trans
      (full_P H I xa xb xc (cv H xb xc W) (h.symm.trans hk) hy)
  · push Not at hP
    exact full_off2 H I xa xb xc W hP h.symm

/-- The long cycle. -/
lemma onC_long {x : G} (hx' : ¬ Inner b c g i x) (h : OnC a b c D g i neg (x : G ⧸ D)) :
    Re a b c g i neg (g 0) x := by
  rcases h with ⟨k, h⟩ | ⟨k, hk, h⟩
  · exact (P_reach H I xa xb xc W k).trans (full_P H I xa xb xc (cv H xb xc W) h hx')
  · exact ((P_reach H I xa xb xc W k).trans (to_nxt H I xa xb xc (cv H xb xc W) k)).trans
      (full_U H I xa xb xc W hk h)

/-- The two ends of a band. -/
lemma band_pt {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) {x y : G} {s t : Bool}
    (hx' : (x : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G))
    (hy : (y : G ⧸ D) = (nb a b (g k * (c * b) ^ j) t : G)) : Re a b c g i neg x y := by
  have hP := (cv H xb xc W).nbP k j h0 hj
  have e1 := full_off2 H I xa xb xc W (hP s) hx'
  have e2 := full_off2 H I xa xb xc W (hP t) hy
  have b1 := (band_ends H I xa xb xc (cv H xb xc W) h0 hj).2.1
  refine e1.symm.trans (SimpleGraph.Reachable.trans ?_ e2)
  cases s <;> cases t
  exacts [.refl _, b1, b1.symm, .refl _]

end

/-- A map of points that respects the curve. -/
structure Same {G' : Type u} [Group G'] (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (a' b' c' : G')
    (D' : Subgroup G') (g' : ZMod 2 → G') (φ : G ⧸ D → G' ⧸ D') : Prop where
  p : ∀ k, φ (g k : G) = (g' k : G')
  n : ∀ k (j : ℕ) s, φ (nb a b (g k * (c * b) ^ j) s : G) = (nb a' b' (g' k * (c' * b') ^ j) s : G')

/-- **A cycle is carried to a cycle.** -/
theorem carry {G' : Type u} [Group G'] [Finite G'] {a' b' c' : G'} {D' : Subgroup G'} {χ' : G' →* ℤˣ}
    {g' : ZMod 2 → G'} (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (W : Wk a b c D χ g i neg)
    (H' : Pts a' b' c' D') (I' : Invs a' b' c') (xa' : χ' a' = -1) (xb' : χ' b' = -1) (xc' : χ' c' = -1)
    (W' : Wk a' b' c' D' χ' g' i neg) {φ : G ⧸ D → G' ⧸ D'} (F : Same a b c D g a' b' c' D' g' φ)
    {x y : G} (h : Re a b c g i neg x y) : ∀ {u v : G'}, ¬ Inner b' c' g' i u → ¬ Inner b' c' g' i v →
      (u : G' ⧸ D') = φ (rep a b c D g i x) → (v : G' ⧸ D') = φ (rep a b c D g i y) →
      Re a' b' c' g' i neg u v := by
  have hO : ∀ {p}, OnC a b c D g i neg p → OnC a' b' c' D' g' i neg (φ p) := by
    rintro p (⟨k, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨k, F.p k⟩
    · exact Or.inr ⟨k, hk, by rw [nxt_nb, F.n, nxt_nb]⟩
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact fun hu hv h1 h2 => full_pt H' I' xa' xb' xc' W' hu hv (h1.trans h2.symm)
  | @cons x x' y hadj _ ih =>
    intro u v hu hv h1 h2
    obtain ⟨u', hu', h3⟩ := exists_el H' I' xa' xb' xc' W' (φ (rep a b c D g i x'))
    refine SimpleGraph.Reachable.trans ?_ (ih hu' hv h3 h2)
    rcases adj_cases H xb xc W hadj with h4 | ⟨k, j, s, t, h0, hj, e1, e2⟩ | ⟨h4, h5⟩
    · exact full_pt H' I' xa' xb' xc' W' hu hu' (by rw [h1, h3, h4])
    · exact band_pt H' I' xa' xb' xc' W' h0 hj (by rw [h1, e1, F.n]) (by rw [h3, e2, F.n])
    · exact (onC_long H' I' xa' xb' xc' W' hu (by rw [h1]; exact hO h4)).symm.trans
        (onC_long H' I' xa' xb' xc' W' hu' (by rw [h3]; exact hO h5))

end EvenLast
