import ReflOddAll.Region

/-! What the function of `Lev.next` says about one class of cycles: the number of its points is 0 modulo `p`
if the curve is not in the class. For the class of the curve let `ζ^t` be the element at which the lift of
the curve ends: if the curve has no `b`-turn, the number of points is `t` modulo `p`. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset
open Reflection (Cyl cyl cyl_eq t2 u1)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {p : ℕ}
  {f : G → ZMod p} {ζ : G} {T : Finset Q}

/-- the cycles of the 2-factor of the curve, and the 2-factor with the hexagons of `T` switched -/
noncomputable abbrev cyq (π : G →* Q) (a b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) :
    Q → Cyl (π a) (π b) (π c) g i neg := cyl (π a) (π b) (π c) g i neg
noncomputable abbrev cqT (π : G →* Q) (a b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (T : Finset Q) : Q → Q := swc (π a) (π b) (col0 (π a) (π b) (π c) g i neg) T

/-- the number of points in the class of `x₀` -/
noncomputable def npt (π : G →* Q) (a b c : G) (D : Subgroup G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (T : Finset Q) (x₀ : Q) : ℕ :=
  Nat.card {p // rl (π a) (π b) (cyq π a b c g i neg) T x₀ (ne (π b) (π c) (D.map π) g i p)}

section
variable [Fintype Q] (hπ : Function.Surjective π)
  (Iq : Invs (π a) (π b) (π c)) (Hq : Pts (π a) (π b) (π c) (D.map π))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (R : Wk (π a) (π b) (π c) (D.map π) χq g i neg)
  (hT : ∀ e ∈ T, ∀ x, hx (π a) (π b) x = hx (π a) (π b) e → col0 (π a) (π b) (π c) g i neg x = π a)
  (hk : π.ker = Subgroup.zpowers ζ) (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) (b2 : b * b = 1)
  (hba : (b * a) ^ 3 = 1) (hζ : (c * b) ^ orderOf (π c * π b) = ζ)
  (hev : ∀ x, χq (π x) = 1 → x * ζ = ζ * x) {x₀ : Q}
  (Z : Zer hπ f a b c g i neg (cqT π a b c g i neg T)
    fun y => rl (π a) (π b) (cyq π a b c g i neg) T x₀ y)
include Iq Hq ya yb yc R hT hk hf b2 hba hζ hev Z

/-- **A class without the curve.** -/
theorem cls_off (h : ¬ rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0)) :
    (npt π a b c D g i neg T x₀ : ZMod p) = 0 := by
  have X := reg_rl Hq Iq ya yb yc R hT x₀
  have h1 := sum_reg hπ Iq Hq ya yb yc R (swc_valid Hq Iq ya yb yc R hT) (swc_sd Hq Iq ya yb yc R hT) X Z hk hf
    b2 hba hζ hev (card_pts Hq Iq ya yb yc R fun p =>
      rl (π a) (π b) (cyq π a b c g i neg) T x₀ (ne (π b) (π c) (D.map π) g i p))
  rw [ite_eq_right h, ite_eq_right h, sub_zero] at h1
  exact h1

/-- **The class of the curve.** -/
theorem cls_on (h : rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0)) {g₀ : G} (hg : π g₀ = g 0) {t : ℤ}
    (ht : g₀ * ste a b c i neg * ste a b c i neg * g₀⁻¹ = ζ ^ t) :
    ((t : ℤ) : ZMod p) = npt π a b c D g i neg T x₀ + 2 *
      ∑ k, (if neg k then dif hπ f b (nxt (π a) (π b) (π c) g i k) else 0) := by
  have X := reg_rl Hq Iq ya yb yc R hT x₀
  have hv := swc_valid Hq Iq ya yb yc R hT
  have F := swc_sd Hq Iq ya yb yc R hT
  have h1 := sum_reg hπ Iq Hq ya yb yc R hv F X Z hk hf b2 hba hζ hev (card_pts Hq Iq ya yb yc R fun p =>
      rl (π a) (π b) (cyq π a b c g i neg) T x₀ (ne (π b) (π c) (D.map π) g i p))
  rw [ite_eq_left h, ite_eq_left h] at h1
  have h2 := sum_ste hπ Iq Hq ya yb yc R hv F X Z hk hf b2 h h hg
  have h3 := sum_ste hπ Iq Hq ya yb yc R hv F X Z hk hf b2 h h (ste_pt Hq yb yc R hg)
  have two : ∀ s : ZMod 2 → ZMod p, ∑ k, s k = s 0 + s (0 + 1) := fun s => Fin.sum_univ_two s
  have h4 := hf t g₀
  rw [← ht, inv_mul_cancel_right] at h4
  change (npt π a b c D g i neg T x₀ : ZMod p) = _ at h1
  rw [two, two] at h1
  rw [two, h1]
  linear_combination h2 + h3 - h4

end

section
variable [Fintype Q] (hπ : Function.Surjective π)
  (Iq : Invs (π a) (π b) (π c)) (Hq : Pts (π a) (π b) (π c) (D.map π))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (R : Wk (π a) (π b) (π c) (D.map π) χq g i neg)
  (hk : π.ker = Subgroup.zpowers ζ) (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) (b2 : b * b = 1)
  (hba : (b * a) ^ 3 = 1) (hζ : (c * b) ^ orderOf (π c * π b) = ζ)
  (hev : ∀ x, χq (π x) = 1 → x * ζ = ζ * x) {x₀ : Q}
include Iq Hq ya yb yc R

/-- The points of the class of the curve, when no hexagon is switched. -/
lemma npt_C (h : rl (π a) (π b) (cyq π a b c g i neg) ∅ x₀ (g 0)) :
    npt π a b c D g i neg ∅ x₀ = Nat.card {p // OnC (π a) (π b) (π c) (D.map π) g i neg p} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  rw [← ne_onC Hq Iq ya yb yc R]
  constructor
  · intro h1
    exact (rl_le (s := Setoid.ker (cyq π a b c g i neg)) (fun _ _ h => h) (by simp)
      (Setoid.trans' _ (Setoid.symm' _ h) h1)).symm
  · exact fun h1 => Setoid.trans' _ h (rl_v h1.symm)

/-- The number of points of a curve with `b`-turns. -/
lemma card_onC (hn : neg 0) : Nat.card {p // OnC (π a) (π b) (π c) (D.map π) g i neg p} = 4 ∧
    Nat.card {p // OnC (π a) (π b) (π c) (D.map π) g i neg p ∧ ∀ k, p ≠ (g k : Q)} = 2 := by
  have C := cv Hq yb yc R
  have n1 : neg 1 := (R.sn 0).2 hn
  have g01 : (g 0 : Q ⧸ D.map π) ≠ g 1 := fun h => absurd (R.inj _ _ h) (by decide)
  have n01 : ((nxt (π a) (π b) (π c) g i 0 : Q) : Q ⧸ D.map π) ≠ (nxt (π a) (π b) (π c) g i 1 : Q) := fun h =>
    absurd (third2 Hq yb yc R hn h) (by decide)
  have hk : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  have e2 : ∀ p : Q ⧸ D.map π, (OnC (π a) (π b) (π c) (D.map π) g i neg p ∧ ∀ k, p ≠ (g k : Q)) ↔
      p ∈ ({((nxt (π a) (π b) (π c) g i 0 : Q) : Q ⧸ D.map π), ((nxt (π a) (π b) (π c) g i 1 : Q) : Q ⧸ D.map π)}
        : Finset (Q ⧸ D.map π)) := by
    intro p
    rw [mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨k, rfl⟩ | ⟨k, -, rfl⟩, h⟩
      · exact absurd rfl (h k)
      · rcases hk k with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨Or.inr ⟨0, hn, rfl⟩, fun k => C.third 0 k hn⟩
      · exact ⟨Or.inr ⟨1, n1, rfl⟩, fun k => C.third 1 k n1⟩
  have e1 : ∀ p : Q ⧸ D.map π, OnC (π a) (π b) (π c) (D.map π) g i neg p ↔
      p ∈ ({(g 0 : Q ⧸ D.map π), (g 1 : Q ⧸ D.map π), ((nxt (π a) (π b) (π c) g i 0 : Q) : Q ⧸ D.map π),
        ((nxt (π a) (π b) (π c) g i 1 : Q) : Q ⧸ D.map π)} : Finset (Q ⧸ D.map π)) := by
    intro p
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, -, rfl⟩) <;> rcases hk k with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inr ⟨0, hn, rfl⟩, Or.inr ⟨1, n1, rfl⟩]
  constructor
  · rw [Nat.card_congr (Equiv.subtypeEquivRight e1), Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using n01
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => C.third 0 1 hn h.symm, fun h => C.third 1 1 n1 h.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨g01, fun h => C.third 0 0 hn h.symm, fun h => C.third 1 0 n1 h.symm⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight e2), Nat.card_eq_fintype_card, Fintype.card_coe, card_pair n01]

include hk hf b2 hba hζ hev
/-- **The curve alone, with `b`-turns**: it ends at a multiple of `p`. -/
theorem cls_neg (hn : neg 0) (Z : Zer hπ f a b c g i neg (cqT π a b c g i neg ∅)
      fun y => rl (π a) (π b) (cyq π a b c g i neg) ∅ x₀ y)
    (h : rl (π a) (π b) (cyq π a b c g i neg) ∅ x₀ (g 0)) {g₀ : G} (hg : π g₀ = g 0) {t : ℤ}
    (ht : g₀ * ste a b c i neg * ste a b c i neg * g₀⁻¹ = ζ ^ t) : ((t : ℤ) : ZMod p) = 0 := by
  have hT : ∀ e ∈ (∅ : Finset Q), ∀ x, hx (π a) (π b) x = hx (π a) (π b) e →
    col0 (π a) (π b) (π c) g i neg x = π a := by simp
  have h1 := cls_on hπ Iq Hq ya yb yc R hT hk hf b2 hba hζ hev Z h hg ht
  obtain ⟨c4, c2⟩ := card_onC Iq Hq ya yb yc R hn
  rw [npt_C Iq Hq ya yb yc R h, c4] at h1
  have sub : ∀ y, (cyq π a b c g i neg (g 0) = cyq π a b c g i neg y ∧ ∀ k, (y : Q ⧸ D.map π) ≠ g k) →
      rl (π a) (π b) (cyq π a b c g i neg) ∅ x₀ y := fun y hy => Setoid.trans' _ h (rl_v hy.1)
  have h2 := sum_reg hπ Iq Hq ya yb yc R (swc_valid Hq Iq ya yb yc R hT) (swc_sd Hq Iq ya yb yc R hT)
    (reg_U Hq Iq ya yb yc R)
    ⟨fun y hy => Z.zc y (sub y hy), fun y hy => Z.zb y (sub y hy), fun y hy => Z.za y (sub y hy),
      fun y hy => Z.zs y (sub y hy)⟩ hk hf b2 hba hζ hev
    (card_pts Hq Iq ya yb yc R fun p => cyl (π a) (π b) (π c) g i neg (g 0) =
      cyl (π a) (π b) (π c) g i neg (ne (π b) (π c) (D.map π) g i p) ∧ ∀ k, p ≠ (g k : Q))
  rw [ite_eq_right not_false, ite_eq_left trivial, Nat.card_congr (Equiv.subtypeEquivRight fun p => by
    rw [eq_comm, ne_onC Hq Iq ya yb yc R]), c2] at h2
  rw [h1]
  push_cast at h2 ⊢
  linear_combination 2 * h2

end

end ReflOddAll
