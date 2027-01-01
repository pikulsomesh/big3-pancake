import ReflOddAll.Class

/-! From one level to the next, and from the last level to one cycle. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset
open OddOverlap (pull pull_valid pull_iff pull_ker pull_same pull_down)
open Reflection (Cyl cyl cyl_eq t2 u1)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The set-up: the closed curve in `Q`, the kernel `⟨ζ⟩` of `G → Q`, the end `ζ^t` of the lift of the curve,
and a tree of untouched hexagons of `Q`. -/
structure Cxt {G Q : Type u} [Group G] [Group Q] (a b c : G) (D : Subgroup G) (π : G →* Q) (χ : G →* ℤˣ)
    (χq : Q →* ℤˣ) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (ζ g₀ : G) (t : ℤ)
    (S : Finset Q) : Prop where
  H : Pts a b c D
  I : Invs a b c
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  hπ : Function.Surjective π
  Iq : Invs (π a) (π b) (π c)
  Hq : Pts (π a) (π b) (π c) (D.map π)
  ya : χq (π a) = -1
  yb : χq (π b) = -1
  yc : χq (π c) = -1
  R : Wk (π a) (π b) (π c) (D.map π) χq g i neg
  hk : π.ker = Subgroup.zpowers ζ
  hζ : (c * b) ^ orderOf (π c * π b) = ζ
  hbc : b * c ∉ Subgroup.zpowers ζ
  hev : ∀ x, χq (π x) = 1 → x * ζ = ζ * x
  hg : π g₀ = g 0
  ht : g₀ * ste a b c i neg * ste a b c i neg * g₀⁻¹ = ζ ^ t
  s1 : ∀ e ∈ S, ∀ x ∈ hexagon (π a) (π b) e, col0 (π a) (π b) (π c) g i neg x = π a
  s2 : JoinsV (π a) (π b) (cyq π a b c g i neg) S
  s3 : 2 * S.card + 1 ≤ Nat.card (Cyl (π a) (π b) (π c) g i neg)
  s4 : ∀ e ∈ S, ∀ e' ∈ S, hx (π a) (π b) e = hx (π a) (π b) e' → e = e'

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q} {χ : G →* ℤˣ}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {ζ g₀ : G} {t : ℤ}
  {S T T' : Finset Q}

/-- the 2-factor of level `d` with the hexagons of `T` switched -/
abbrev Lv (π : G →* Q) (a b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (ζ : G)
    (T : Finset Q) (d : ℕ) (col : G → G) : Prop :=
  Lev π a b c g i neg ζ (cqT π a b c g i neg T) (rl (π a) (π b) (cyq π a b c g i neg) T) d col

section
variable [Finite G] [Fintype Q] (X : Cxt a b c D π χ χq g i neg ζ g₀ t S)
include X

lemma Cxt.ba3 : (b * a) ^ 3 = 1 := by
  have h1 : (b * a) ^ 3 = (b * a * b) * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [h1, ← X.H.braid, show a * b * a * (a * b * a) = a * b * (a * a) * b * a by simp only [mul_assoc], X.I.a2,
    mul_one, mul_assoc a b b, X.I.b2, mul_one, X.I.a2]

lemma Cxt.free (hT : T ⊆ S) : ∀ e ∈ T, ∀ x, hx (π a) (π b) x = hx (π a) (π b) e →
    col0 (π a) (π b) (π c) g i neg x = π a := fun e he x h =>
  X.s1 e (hT he) x ((hx_iff X.Hq).2 h)

/-- **Level 1.** -/
lemma Cxt.start : ∃ col, Lv π a b c g i neg ζ ∅ 1 col := by
  have h0 := ShortChains.col0_valid X.Hq (cv X.Hq X.yb X.yc X.R)
  have e : cqT π a b c g i neg ∅ = col0 (π a) (π b) (π c) g i neg := funext fun x => ite_eq_right (by simp)
  have hs : ∀ {s}, (s = a ∨ s = b ∨ s = c) → ∀ x, cqT π a b c g i neg ∅ (π x) ≠ π s →
      pull π a b c (col0 (π a) (π b) (π c) g i neg) x ≠ s := fun hs x h h1 => h (by
    rw [e]; exact (pull_iff X.Iq h0 X.I hs x).1 h1)
  have hB : ∀ x, InB (π a) (π b) (π c) g i neg x → col0 (π a) (π b) (π c) g i neg x = π b := fun x h =>
    ShortChains.col_b X.Hq (cv X.Hq X.yb X.yc X.R) h
  refine ⟨pull π a b c (col0 (π a) (π b) (π c) g i neg), pull_valid X.Iq h0, fun x => pull_ker ?_ x,
    hs (by simp), hs (by simp), fun x h => hs (by simp) x fun h1 => ?_, fun x h => ?_, fun x y h => ?_,
    fun x y h => ?_⟩
  · rw [← MonoidHom.mem_ker, X.hk]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · rcases h with h | h
    · exact X.Iq.ac (h1.symm.trans h)
    · rw [e, hB _ h] at h1; exact X.Iq.ab h1.symm
  · left
    intro y hy
    exact hs (by simp) y (h _ ((hx_iff X.Hq).1 (OddOverlap.map_hexagon ((hx_iff X.H).2 hy))))
  · exact rl_v (cyl_eq.2 (pull_down X.Iq h0 h))
  · have h1 : cyq π a b c g i neg (π x) = cyq π a b c g i neg (π y) :=
      rl_le (s := Setoid.ker (cyq π a b c g i neg)) (fun _ _ h => h) (by simp) h
    obtain ⟨κ, hκ, h2⟩ := pull_same X.Iq h0 X.I (cyl_eq.1 h1)
    rw [X.hk] at hκ
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hκ
    exact ⟨j, by rwa [pow_one]⟩

/-- **More hexagons at one level.** -/
lemma Cxt.more {d : ℕ} (hTT : T ⊆ T') (hT' : T' ⊆ S) (h : ∃ col, Lv π a b c g i neg ζ T d col) :
    ∃ col, Lv π a b c g i neg ζ T' d col := by
  have : Fintype (Cyl (π a) (π b) (π c) g i neg) := Fintype.ofFinite _
  have key : ∀ U : Finset Q, U ⊆ T' → ∃ col, Lv π a b c g i neg ζ (T ∪ U) d col := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; rwa [union_empty]
    | insert e U he ih =>
      intro hU
      obtain ⟨col, L⟩ := ih ((subset_insert _ _).trans hU)
      rw [union_insert]
      by_cases h1 : e ∈ T ∪ U
      · rw [insert_eq_self.2 h1]; exact ⟨col, L⟩
      · refine L.add_hexagon X.H X.I X.xa X.xb X.xc X.Iq X.Hq X.hk ?_ X.hbc (X.free subset_rfl)
          (fun x h => ShortChains.col_b X.Hq (cv X.Hq X.yb X.yc X.R) h) X.s4 X.s2 ?_ X.hπ
          ((union_subset hTT ((subset_insert _ _).trans hU)).trans hT') (hT' (hU (mem_insert_self _ _))) h1
        · rw [← X.hζ]
          refine Subgroup.pow_mem _ ?_ _
          rw [show c * b = (b * c)⁻¹ by
            rw [mul_inv_rev, inv_eq_of_mul_eq_one_left X.I.b2, inv_eq_of_mul_eq_one_left X.I.c2]]
          exact inv_mem (Subgroup.mem_zpowers _)
        · have := X.s3
          rwa [Nat.card_eq_fintype_card] at this
  have := key T' subset_rfl
  rwa [union_eq_right.2 hTT] at this

/-- **The next level for the same hexagons**, by the numbers of points of the classes. -/
lemma Cxt.next {d d' : ℕ} (hT : T ⊆ S) (d0 : 0 < d) (hdd : d ∣ d') (hd : d' ∣ orderOf ζ)
    (hoff : ∀ p : ℕ, p.Prime → p ∣ d' / d → ∀ x₀, ¬ rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0) →
      ¬ p ∣ npt π a b c D g i neg T x₀)
    (hon : ∀ p : ℕ, p.Prime → p ∣ d' / d →
      (¬ neg 0 ∧ ¬ (p : ℤ) ∣ t - npt π a b c D g i neg T (g 0)) ∨ (neg 0 ∧ T = ∅ ∧ ¬ (p : ℤ) ∣ t) ∨
        (p = 2 ∧ ¬ (2 : ℤ) ∣ t ∧ 2 ∣ npt π a b c D g i neg T (g 0)))
    (h : ∃ col, Lv π a b c g i neg ζ T d col) : ∃ col, Lv π a b c g i neg ζ T d' col := by
  obtain ⟨col, L⟩ := h
  refine ⟨col, L.next X.I X.hπ X.hk X.ba3 X.H X.Hq d0 hdd hd
    (fun y hy => al_rl X.Hq X.Iq X.ya X.yb X.yc X.R (X.free hT) hy) fun x₀ p pp hp f hf Z => ?_⟩
  by_cases hx0 : rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0)
  · have h1 := cls_on X.hπ X.Iq X.Hq X.ya X.yb X.yc X.R (X.free hT) X.hk hf X.I.b2 X.ba3 X.hζ X.hev Z hx0
      X.hg X.ht
    have e : npt π a b c D g i neg T x₀ = npt π a b c D g i neg T (g 0) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun p =>
        ⟨fun h => Setoid.trans' _ (Setoid.symm' _ hx0) h, fun h => Setoid.trans' _ hx0 h⟩)
    rw [e] at h1
    rcases hon p pp hp with ⟨hn, h2⟩ | ⟨hn, rfl, h2⟩ | ⟨rfl, h2, h3⟩
    · have hn' : ∀ k, ¬ neg k := fun k => by
        rcases t2 0 k with rfl | rfl
        exacts [hn, fun h => hn ((X.R.sn 0).1 h)]
      rw [sum_eq_zero fun k _ => ite_eq_right (hn' k), mul_zero, add_zero] at h1
      refine h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
      rw [Int.cast_sub, h1]; simp
    · exact h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        (cls_neg X.hπ X.Iq X.Hq X.ya X.yb X.yc X.R X.hk hf X.I.b2 X.ba3 X.hζ X.hev hn Z hx0 X.hg X.ht))
    · refine h2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
      rw [h1, (ZMod.natCast_eq_zero_iff _ _).2 h3, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
  · exact hoff p pp hp x₀ hx0 ((ZMod.natCast_eq_zero_iff _ _).1
      (cls_off X.hπ X.Iq X.Hq X.ya X.yb X.yc X.R (X.free hT) X.hk hf X.I.b2 X.ba3 X.hζ X.hev Z hx0))

/-- **The end.** -/
lemma Cxt.finish (h : ∃ col, Lv π a b c g i neg ζ S (orderOf ζ) col) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨col, L⟩ := h
  refine ⟨col, L.valid, fun x => ?_⟩
  obtain ⟨j, hj⟩ := L.up 1 x (rl_all X.s2 _ _)
  rwa [pow_orderOf_eq_one, one_zpow, one_mul] at hj

end

end ReflOddAll
