import ReflOddAll.Levels
import ReflOddAll.Numbers
import ReflOddAll.Mod3

/-! Signs for the cycles. Beyond the points `U_k` of a curve with `b`-turns the points of the class of the
curve count with the sign `-1`. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset
open EvenLast (rep_hex full_pt)
open Reflection (Cyl cyl cyl_eq t2 u1 rep_not)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {T : Finset G}

/-- 1 on the cycle of the curve at the points `U_k` -/
noncomputable def uu (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (y : G) : ℚ :=
  if cyl a b c g i neg y = cyl a b c g i neg (g 0) ∧ ∀ k, (y : G ⧸ D) ≠ g k then 1 else 0

/-- the elements with the sign `-1` -/
def nv (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (F : Cyl a b c g i neg → ℚ) (y : G) : Prop :=
  F (cyl a b c g i neg y) + uu a b c D g i neg y ≠ F (cyl a b c g i neg (g 0))

/-- `F` is constant on the hexagons, except for the step at the points `U_k`. -/
def Fs (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (T : Finset G) (F : Cyl a b c g i neg → ℚ) : Prop :=
  ∀ e ∈ T, ∀ y, Vx a b e y → F (cyl a b c g i neg y) + uu a b c D g i neg y =
    F (cyl a b c g i neg e) + uu a b c D g i neg e

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (W : Wk a b c D χ g i neg) {F : Cyl a b c g i neg → ℚ}
include H I xa xb xc W

/-- An exploded hexagon has no element on the cycle of the curve. -/
lemma exp_ne {x : G} {k : ZMod 2} {j : ℕ} (j0 : 0 < j) (hj : j ≤ i k)
    (h1 : hx a b x = hx a b (g k * (c * b) ^ j)) : cyl a b c g i neg x ≠ cyl a b c g i neg (g 0) := fun h => by
  have h2 := (onC_cyl H I xa xb xc W h).2 (by
    rw [rep_not (g_not_inner H xb xc W 0)]; exact Or.inl ⟨0, rfl⟩)
  obtain ⟨s, hs⟩ := rep_hex H xb xc W j0 hj h1
  rw [hs] at h2
  exact exOff H xb xc W j0 hj s h2

/-- A hexagon with all `a`-edges that is not switched is exploded. -/
lemma al_exp (hT : ∀ e ∈ T, ∀ x, hx a b x = hx a b e → col0 a b c g i neg x = a) {y : G}
    (h : Al a b (swc a b (col0 a b c g i neg) T) y) (hy : ¬ ∃ e ∈ T, hx a b y = hx a b e) :
    ∃ (k : ZMod 2) (j : ℕ), 0 < j ∧ j ≤ i k ∧ hx a b y = hx a b (g k * (c * b) ^ j) := by
  have C := cv H xb xc W
  have h0 := ShortChains.col0_valid H C
  have off : ∀ x, hx a b x = hx a b y → swc a b (col0 a b c g i neg) T x = col0 a b c g i neg x := fun x hx' =>
    ite_eq_right fun ⟨e, he, h1⟩ => hy ⟨e, he, hx'.symm.trans h1⟩
  have na : ∀ x, hx a b x = hx a b y → col0 a b c g i neg x ≠ a := fun x hx' h1 =>
    h x hx' ((off x hx').trans h1)
  have key : ∀ x, hx a b x = hx a b y → ¬ InC b c g i x →
      ∃ (k : ZMod 2) (j : ℕ), 0 < j ∧ j ≤ i k ∧ hx a b y = hx a b (g k * (c * b) ^ j) := by
    intro x hx' hc
    have h3 : InB a b c g i neg x := by
      by_contra h3; exact na x hx' (ShortChains.col_a hc h3)
    obtain ⟨u, hu, h3⟩ := h3
    have h4 : hx a b x = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
    rcases cut_form H hu with ⟨k, hn, rfl⟩ | ⟨k, j, s, j0, hj, -, h5, -⟩
    · exact absurd (fun x hx1 => h x (hx1.trans (h4.symm.trans hx')))
        (not_al H I xa xb xc W (swc_sd H I xa xb xc W hT) (swc_valid H I xa xb xc W hT) hn)
    · exact ⟨k, j, j0, hj, hx'.symm.trans (h4.trans h5)⟩
  by_cases c1 : InC b c g i y
  swap
  · exact key y rfl c1
  by_cases c2 : InC b c g i (y * a)
  swap
  · exact key _ (hx_a H y) c2
  by_cases c3 : InC b c g i (y * b * a)
  swap
  · exact key _ (by rw [hx_a H, hx_b H]) c3
  exfalso
  obtain ⟨k1, e1⟩ := ShortChains.InC.on H C c1
  obtain ⟨k2, e2⟩ := ShortChains.InC.on H C c2
  obtain ⟨k3, e3⟩ := ShortChains.InC.on H C c3
  have aD := H.a_notMem
  have n1 : ((y : G) : G ⧸ D) ≠ ((y * a : G) : G ⧸ D) := fun h => aD (by
    have := QuotientGroup.eq.1 h; rwa [inv_mul_cancel_left] at this)
  have n2 : ((y : G) : G ⧸ D) ≠ ((y * b * a : G) : G ⧸ D) := fun h => aD (by
    have := QuotientGroup.eq.1 h
    rw [mul_assoc, inv_mul_cancel_left] at this
    have h1 := mul_mem H.b_mem this
    rwa [← mul_assoc, H.b2, one_mul] at h1)
  have n3 : ((y * a : G) : G ⧸ D) ≠ ((y * b * a : G) : G ⧸ D) := fun h => aD (by
    have h0 := QuotientGroup.eq.1 h
    have e : (y * a)⁻¹ * (y * b * a) = b * a * b := by
      rw [← H.braid, mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2]
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [e] at h0
    have h1 := mul_mem (mul_mem H.b_mem h0) H.b_mem
    rwa [show b * (b * a * b) * b = (b * b) * a * (b * b) by simp only [mul_assoc], H.b2, one_mul, mul_one] at h1)
  have h3 : ∀ k1 k2 k3 : ZMod 2, k1 = k2 ∨ k1 = k3 ∨ k2 = k3 := by decide
  have := h3 k1 k2 k3
  rcases this with rfl | rfl | rfl
  exacts [n1 (e1.trans e2.symm), n2 (e1.trans e3.symm), n3 (e2.trans e3.symm)]

/-- The sign of the elements of a hexagon with all `a`-edges. -/
lemma nv_al (hT : ∀ e ∈ T, ∀ x, hx a b x = hx a b e → col0 a b c g i neg x = a)
    (hF : Fs a b c D g i neg T F) {y : G} (h : Al a b (swc a b (col0 a b c g i neg) T) y) :
    nv a b c D g i neg F (y * (b * a)) ↔ nv a b c D g i neg F y := by
  have h0 := ShortChains.col0_valid H (cv H xb xc W)
  have hy : hx a b (y * (b * a)) = hx a b y := by rw [← mul_assoc, hx_a H, hx_b H]
  by_cases hyT : ∃ e ∈ T, hx a b y = hx a b e
  · obtain ⟨e, he, h1⟩ := hyT
    have key : ∀ x, hx a b x = hx a b e → F (cyl a b c g i neg x) + uu a b c D g i neg x =
        F (cyl a b c g i neg e) + uu a b c D g i neg e := by
      intro x hx'
      have eb : ∀ x, hx a b x = hx a b e → F (cyl a b c g i neg (x * b)) + uu a b c D g i neg (x * b) =
          F (cyl a b c g i neg x) + uu a b c D g i neg x := fun x hx' => by
        have : cyl a b c g i neg (x * b) = cyl a b c g i neg x :=
          (cyl_eq.2 (I.adj h0 (by simp) x (by rw [hT e he x hx']; exact I.ab.symm)).reachable).symm
        unfold uu; rw [this, H.pb]
      have m := (hx_iff H).2 hx'
      rw [mem_hexagon] at m
      have h2 := hF e he (e * a) (Or.inr (Or.inl rfl))
      have h3 := hF e he (e * b * a) (Or.inr (Or.inr rfl))
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact eb _ rfl
      · exact h2
      · exact (eb _ (by rw [hx_a H])).trans h2
      · exact h3
      · exact (eb _ (by rw [hx_a H, hx_b H])).trans h3
    unfold nv
    rw [key _ (hy.trans h1), key y h1]
  · obtain ⟨k, j, j0, hj, h1⟩ := al_exp H I xa xb xc W hT h hyT
    have n1 := exp_ne H I xa xb xc W j0 hj h1
    have n2 := exp_ne H I xa xb xc W j0 hj (hy.trans h1)
    unfold nv uu
    rw [ite_eq_right fun h => n2 h.1, ite_eq_right fun h => n1 h.1, exp_same H I xa xb xc W j0 hj (hy.trans h1) h1]

/-- **The elements with the sign `-1`** in the class of the curve. -/
lemma reg_nv (hT : ∀ e ∈ T, ∀ x, hx a b x = hx a b e → col0 a b c g i neg x = a)
    (hF : Fs a b c D g i neg T F) {x₀ : G} (h0 : rl a b (cyl a b c g i neg) T x₀ (g 0)) :
    Reg a b c D g i neg (swc a b (col0 a b c g i neg) T)
      (fun y => rl a b (cyl a b c g i neg) T x₀ y ∧ nv a b c D g i neg F y)
      (fun y => rl a b (cyl a b c g i neg) T x₀ (ne b c D g i (y : G ⧸ D)) ∧
        nv a b c D g i neg F (ne b c D g i (y : G ⧸ D))) False True := by
  have C := cv H xb xc W
  have X := reg_rl H I xa xb xc W hT x₀
  have hP : ∀ k, cyl a b c g i neg (g k) = cyl a b c g i neg (g 0) := fun k =>
    cyl_eq.2 (P_reach H I xa xb xc W k).symm
  have nP : ∀ (y : G) k, (y : G ⧸ D) = g k → ¬ Inner b c g i y → ¬ nv a b c D g i neg F y := by
    intro y k h1 h2 h3
    refine h3 ?_
    have : cyl a b c g i neg y = cyl a b c g i neg (g 0) :=
      (cyl_eq.2 (full_pt H I xa xb xc W h2 (g_not_inner H xb xc W k) h1)).trans (hP k)
    unfold uu; rw [ite_eq_right fun h => h.2 k h1, this, add_zero]
  refine ⟨fun y d hd => ?_, fun y h => ?_, fun y k h => ?_, fun y k h hy => ?_, fun y h => ?_, fun k hk => ?_⟩
  · simp only [QuotientGroup.mk_mul_of_mem _ hd]
  · refine and_congr (X.off y h) ?_
    have h1 := ne_cyl H I xa xb xc W (not_inner H I xa xb xc W h)
    unfold nv uu
    rw [h1, (ne_spec H I xa xb xc W (y : G ⧸ D)).2]
  · have h1 := ne_spec H I xa xb xc W (y : G ⧸ D)
    exact ⟨fun h2 => nP _ k (h1.2.trans h) h1.1 h2.2, False.elim⟩
  · exact ⟨fun h2 => nP _ k h hy h2.2, False.elim⟩
  · exact and_congr (X.al y h) (nv_al H I xa xb xc W hT hF h)
  · refine ⟨fun _ => trivial, fun _ => ?_⟩
    have h1 : cyl a b c g i neg (nxt a b c g i k) = cyl a b c g i neg (g 0) :=
      (cyl_eq.2 (ShortChains.to_nxt H I xa xb xc C k)).symm.trans (hP k)
    refine ⟨Setoid.trans' _ h0 (rl_v h1.symm), ?_⟩
    unfold nv uu
    rw [ite_eq_left ⟨h1, fun l => C.third k l hk⟩, h1]
    simp

end

section
variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}
  {χ : G →* ℤˣ} {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {ζ g₀ : G} {t : ℤ}
  {S T : Finset Q} {F : Cyl (π a) (π b) (π c) g i neg → ℚ}
variable [Finite G] [Fintype Q] (X : Cxt a b c D π χ χq g i neg ζ g₀ t S)

/-- the number of points with the sign `-1` in the class of `x₀` -/
noncomputable def nng (π : G →* Q) (a b c : G) (D : Subgroup G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (T : Finset Q) (F : Cyl (π a) (π b) (π c) g i neg → ℚ) (x₀ : Q) : ℕ :=
  Nat.card {p // rl (π a) (π b) (cyq π a b c g i neg) T x₀ (ne (π b) (π c) (D.map π) g i p) ∧
    nv (π a) (π b) (π c) (D.map π) g i neg F (ne (π b) (π c) (D.map π) g i p)}

include X
/-- **The class of the curve, with signs.** -/
theorem cls_sgn (hT : T ⊆ S) (hF : Fs (π a) (π b) (π c) (D.map π) g i neg T F) {p : ℕ} {f : G → ZMod p}
    (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) {x₀ : Q}
    (Z : Zer X.hπ f a b c g i neg (cqT π a b c g i neg T)
      fun y => rl (π a) (π b) (cyq π a b c g i neg) T x₀ y)
    (h : rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0)) :
    ((t : ℤ) : ZMod p) = npt π a b c D g i neg T x₀ - 2 * nng π a b c D g i neg T F x₀ := by
  have h1 := cls_on X.hπ X.Iq X.Hq X.ya X.yb X.yc X.R (X.free hT) X.hk hf X.I.b2 X.ba3 X.hζ X.hev Z h X.hg X.ht
  have h2 := sum_reg X.hπ X.Iq X.Hq X.ya X.yb X.yc X.R (swc_valid X.Hq X.Iq X.ya X.yb X.yc X.R (X.free hT))
    (swc_sd X.Hq X.Iq X.ya X.yb X.yc X.R (X.free hT)) (reg_nv X.Hq X.Iq X.ya X.yb X.yc X.R (X.free hT) hF h)
    ⟨fun y hy => Z.zc y hy.1, fun y hy => Z.zb y hy.1, fun y hy => Z.za y hy.1, fun y hy => Z.zs y hy.1⟩
    X.hk hf X.I.b2 X.ba3 X.hζ X.hev
    (card_pts X.Hq X.Iq X.ya X.yb X.yc X.R fun p =>
      rl (π a) (π b) (cyq π a b c g i neg) T x₀ (ne (π b) (π c) (D.map π) g i p) ∧
      nv (π a) (π b) (π c) (D.map π) g i neg F (ne (π b) (π c) (D.map π) g i p))
  rw [ite_eq_right not_false, ite_eq_left trivial] at h2
  change (nng π a b c D g i neg T F x₀ : ZMod p) = _ at h2
  rw [h1, h2]; ring

/-- **The next level, for the prime 3.** -/
lemma Cxt.next3 {d d' : ℕ} (hT : T ⊆ S) (hF : Fs (π a) (π b) (π c) (D.map π) g i neg T F) (d0 : 0 < d)
    (hdd : d ∣ d') (hd : d' ∣ orderOf ζ) (h3 : ∀ p : ℕ, p.Prime → p ∣ d' / d → p = 3)
    (hoff : ∀ x₀, ¬ rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0) → ¬ 3 ∣ npt π a b c D g i neg T x₀)
    (hon : ¬ (3 : ℤ) ∣ t - (npt π a b c D g i neg T (g 0) - 2 * nng π a b c D g i neg T F (g 0)))
    (h : ∃ col, Lv π a b c g i neg ζ T d col) : ∃ col, Lv π a b c g i neg ζ T d' col := by
  obtain ⟨col, L⟩ := h
  refine ⟨col, L.next X.I X.hπ X.hk X.ba3 X.H X.Hq d0 hdd hd
    (fun y hy => al_rl X.Hq X.Iq X.ya X.yb X.yc X.R (X.free hT) hy) fun x₀ p pp hp f hf Z => ?_⟩
  obtain rfl := h3 p pp hp
  by_cases hx0 : rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0)
  · have h1 := cls_sgn X hT hF hf Z hx0
    have r : ∀ y, rl (π a) (π b) (cyq π a b c g i neg) T x₀ y ↔ rl (π a) (π b) (cyq π a b c g i neg) T (g 0) y :=
      fun y => ⟨fun h => Setoid.trans' _ (Setoid.symm' _ hx0) h, fun h => Setoid.trans' _ hx0 h⟩
    have e : npt π a b c D g i neg T x₀ = npt π a b c D g i neg T (g 0) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun p => r _)
    have e' : nng π a b c D g i neg T F x₀ = nng π a b c D g i neg T F (g 0) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun p => and_congr_left' (r _))
    rw [e, e'] at h1
    refine hon ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_)
    push_cast
    rw [h1]; ring
  · exact hoff x₀ hx0 ((ZMod.natCast_eq_zero_iff _ _).1
      (cls_off X.hπ X.Iq X.Hq X.ya X.yb X.yc X.R (X.free hT) X.hk hf X.I.b2 X.ba3 X.hζ X.hev Z hx0))

end

end ReflOddAll
