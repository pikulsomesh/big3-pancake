import EvenLast.Trees
import EvenLast.Twin
import OverlapDense.Strong

/-! The Hamilton cycle with twin ears in the quotient in which the curve closes. -/

namespace EvenLast

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore
open Reflection (BK Bd Cm Dirty Cyl cyl cyl_eq t2 u1 Sm Fre Fl)
open OverlapDense (Band Ears done_of_tree)
open OddOverlap (Circle)
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open ShortChains hiding rep_not rep_inner Bd BK Dirty clean_band
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {θ : G →* Q}
  {χ : G →* ℤˣ} {χq : Q →* ℤˣ} {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (W : Wk a b c D χ g i neg)
include H I xa xb xc W

/-- A clean point on a band is one end of a pair. -/
lemma band_wk {p q : G ⧸ D} (h : Reflection.Bd a b c D g i p q)
    (hc : ¬ Reflection.Dirty a b c D g i neg p) :
    ∃ y, Band a b c D (col0 a b c g i neg) y ∧ ((y * a : G) : G ⧸ D) = p ∧
      ((y * b * a : G) : G ⧸ D) = q := by
  have cp : ¬ Cm a b c D g i p := fun h' => hc (Or.inr (Or.inl h'))
  have cq : ¬ Cm a b c D g i q := fun h' => hc (Or.inr (Or.inr ⟨q, h, h'⟩))
  obtain ⟨k, j, s, j0, hj, e1, e2⟩ := h
  have hcl : ∀ s, ¬ Cm a b c D g i (nb a b (g k * (c * b) ^ j) s : G) := fun s' => by
    by_cases hs : s = s'
    · subst hs; rwa [← e1]
    · obtain rfl : (!s) = s' := by cases s <;> cases s' <;> simp_all
      rwa [← e2]
  obtain ⟨⟨c1, c2⟩, hu⟩ := EvenSparse.col_band H I xa xb xc W j0 hj hcl rfl
  have hw1 : ∀ w ∈ D, ((g k * (c * b) ^ j * a * w : G) : G ⧸ D) = (g k * (c * b) ^ j * a * b : G) :=
    fun w hw => by rw [QuotientGroup.mk_mul_of_mem _ hw, H.pb]
  have key : Band a b c D (col0 a b c g i neg) (g k * (c * b) ^ j) := by
    refine ⟨c1, c2, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨-, h1, h2, h3⟩ := hu _ (Or.inl rfl)
      by_cases k1 : w = 1
      · subst k1; rw [H.bb] at h2; rw [mul_one]; exact Or.inr ⟨h2, Or.inl rfl⟩
      by_cases k2 : w = b
      · subst k2; exact Or.inr ⟨h1, Or.inr rfl⟩
      · exact Or.inl (h3 _ (hw1 w hw) (fun h => k2 (mul_left_cancel h)) fun h => k1 (by
          rw [H.bb] at h; exact mul_eq_left.1 h))
    · obtain ⟨-, h1, h2, h3⟩ := hu _ (Or.inr rfl)
      by_cases k1 : w = 1
      · subst k1; rw [mul_one]; exact Or.inr ⟨h1, Or.inl rfl⟩
      by_cases k2 : w = b
      · subst k2; exact Or.inr ⟨h2, Or.inr rfl⟩
      · exact Or.inl (h3 _ (QuotientGroup.mk_mul_of_mem _ hw) (fun h => k1 (mul_eq_left.1 h))
          fun h => k2 (mul_left_cancel h))
  cases s
  · exact ⟨_, key, e1.symm, e2.symm⟩
  · refine ⟨g k * (c * b) ^ j * b, ⟨key.y₂, by rw [H.bb]; exact key.y₁, key.p₂, by
      rw [H.bb]; exact key.p₁⟩, e1.symm, ?_⟩
    rw [H.bb]; exact e2.symm

end

/-- Points on one cycle, in `G` and in the quotient. -/
lemma th_sm (hK : θ.ker ≤ D) {x y : G} :
    Sm (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i (θ x : Q ⧸ D.map θ) (θ y : Q ⧸ D.map θ) ↔
      Sm a b c D g i (x : G ⧸ D) (y : G ⧸ D) := by
  unfold Sm; rw [th_pt hK, th_bd hK]

variable [Fintype G] [Fintype Q] {r : Q} {n : ℕ}

/-- **Twin ears.** If the images in `G/K` have the overlap `{1, r}`, then `G` has a Hamilton cycle with
twin ears. -/
theorem exists_ears (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (W : Wk a b c D χ g i neg) (hθ : Function.Surjective θ) (hK : θ.ker ≤ D)
    (Hq : Pts (θ a) (θ b) (θ c) (D.map θ)) (Iq : Invs (θ a) (θ b) (θ c)) (ya : χq (θ a) = -1)
    (yb : χq (θ b) = -1) (yc : χq (θ c) = -1)
    (E : Fl (θ a) (θ b) (θ c) (D.map θ) χq r n)
    (R : Reflection.Ring (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg)
    (hv : Even (Nat.card (Q ⧸ D.map θ))) (hD : Nat.card (D.map θ) = 2 * orderOf (θ c * θ b)) {L : ℕ}
    (hL : ColCommon (θ a) (D.map θ) L) (hm0 : 10 ^ 64 ≤ orderOf (θ c * θ b))
    (hm : 10 ^ 35 * L ≤ orderOf (θ c * θ b)) :
    ∃ col e, Ears a b c D col e := by
  have Wq : Wk (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg :=
    { toBas := R.toBas, toPl := (pl_map hK).2 W.toPl, sym := R.sym, si := R.si, sn := R.sn }
  obtain ⟨S, e₁, he₁, s1, s2, s3, d0, d1, n0, n1, hk, hS⟩ :=
    exists_twin_tree Hq Iq ya yb yc E R hv hD hL hm0 hm
  obtain ⟨S', t0, t1, t2, t3, t4, t5⟩ := lift_tree H I xa xb xc W hθ hK Hq Iq ya yb yc Wq s1 s2 s3
  obtain ⟨e, he, rfl⟩ := t1 e₁ he₁
  have hnb : ∀ s, nb (θ a) (θ b) (θ e) s = θ (nb a b e s) := fun s => by cases s <;> simp [nb]
  simp only [hnb, th_sm hK] at n0 n1 hS
  simp only [hnb, th_dirty hθ hK] at d0 d1
  have hbd : ∀ s, (∃ q, Reflection.Bd (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i
      (θ (nb a b e s) : Q ⧸ D.map θ) q) ↔ ∃ q, Reflection.Bd a b c D g i (nb a b e s : G) q := fun s => by
    constructor
    · rintro ⟨q, h⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨y, rfl⟩ := hθ y
      exact ⟨_, (th_bd hK).1 h⟩
    · rintro ⟨q, h⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨_, (th_bd hK).2 h⟩
  simp only [hnb] at hk
  rw [hbd, hbd] at hk
  have hS' : ∀ e' ∈ S', e' ≠ e → ∀ x ∈ hexagon a b e', ∀ s,
      ¬ Sm a b c D g i (x : G ⧸ D) (nb a b e s : G) := fun e' he' hne x hx' s h =>
    hS (θ e') (t0 e' he') (fun h' => hne (t2 e' he' e he h')) (θ x) (OddOverlap.map_hexagon (π := θ) hx') s
      ((th_sm hK).2 h)
  have C := cv H xb xc W
  have := Fintype.ofFinite (Cyl a b c g i neg)
  rw [Nat.card_eq_fintype_card] at t5
  obtain ⟨col, Dn⟩ := done_of_tree H.toHex I (ShortChains.col0_valid H C) (v := cyl a b c g i neg)
    (fun z => by induction z using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩)
    (fun x y => cyl_eq) t3 t4 t5
  refine ⟨col, e, ?_⟩
  by_cases hb : ∃ q, Reflection.Bd a b c D g i (nb a b e false : G) q
  · obtain ⟨q₁, h1⟩ := hb
    obtain ⟨q₂, h2⟩ := hk.1 ⟨q₁, h1⟩
    obtain ⟨y₁, B1, e1, e1'⟩ := band_wk H I xa xb xc W h1 (d1 false)
    obtain ⟨y₂, B2, e2, e2'⟩ := band_wk H I xa xb xc W h2 (d1 true)
    refine Dn.ears_band H I t3 he B1 B2 e1 e2 ?_ ?_ ?_ ?_ fun e' he' hne x hx' => ⟨?_, ?_, ?_, ?_⟩
    · rw [e1']; rintro rfl; exact n0 false (Or.inr h1.symm)
    · rw [e1']; rintro rfl; exact n1 (Or.inr h1)
    · rw [e2']; rintro rfl; exact n0 true (Or.inr h2.symm)
    · rw [e2']; rintro rfl; exact n1 (Or.inr h2.symm)
    · exact fun h => hS' e' he' hne x hx' false (Or.inl h.symm)
    · exact fun h => hS' e' he' hne x hx' true (Or.inl h.symm)
    · rw [e1']; rintro rfl; exact hS' e' he' hne x hx' false (Or.inr h1.symm)
    · rw [e2']; rintro rfl; exact hS' e' he' hne x hx' true (Or.inr h2.symm)
  · have hb' : ¬ ∃ q, Reflection.Bd a b c D g i (nb a b e true : G) q := fun h => hb (hk.2 h)
    push Not at hb hb'
    have f : ∀ s, Fre a b c D g i neg (nb a b e s : G) := fun s =>
      ⟨fun h => d1 s (Or.inl h), by cases s; exacts [hb, hb']⟩
    exact (Dn.ear H I he (fre_circle H xb xc W (f false)) (fre_circle H xb xc W (f true))
      fun e' he' hne x hx' => ⟨fun h => hS' e' he' hne x hx' false (Or.inl h),
        fun h => hS' e' he' hne x hx' true (Or.inl h)⟩).ears

end EvenLast
