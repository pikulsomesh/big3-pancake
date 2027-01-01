import EvenLast.Ears
import ReflTop.Twin

/-! The Hamilton cycle with twin ears, if at most `J` points are in a band at `P_0` and in one at `P_1`. -/

namespace ReflTop

set_option linter.unusedSectionVars false

open EvenLast (th_sm th_bd th_dirty band_wk lift_tree)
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

variable [Fintype G] [Fintype Q] {r : Q} {n : ℕ}

/-- **Twin ears.** If the images in `G/K` have the overlap `{1, r}`, then `G` has a Hamilton cycle with
twin ears. -/
theorem exists_ears (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (W : Wk a b c D χ g i neg) (hθ : Function.Surjective θ) (hK : θ.ker ≤ D)
    (Hq : Pts (θ a) (θ b) (θ c) (D.map θ)) (Iq : Invs (θ a) (θ b) (θ c)) (ya : χq (θ a) = -1)
    (yb : χq (θ b) = -1) (yc : χq (θ c) = -1)
    (E : Fl (θ a) (θ b) (θ c) (D.map θ) χq r n)
    (R : Reflection.Ring (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg)
    (hv : Even (Nat.card (Q ⧸ D.map θ))) (hD : Nat.card (D.map θ) = 2 * orderOf (θ c * θ b)) {L J K' : ℕ}
    (hL : ColCommon (θ a) (D.map θ) L)
    (hC : {p | Cm (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i p}.ncard ≤ J) (hK' : 20 ≤ K')
    (hm6 : 1000000 ≤ orderOf (θ c * θ b))
    (hm : 800 * (24 + 10 * J + 8 * K' + orderOf (θ c * θ b) / K') ≤ orderOf (θ c * θ b))
    (hm3 : 3000 * L ≤ orderOf (θ c * θ b) ∨ 400 * L ≤ orderOf (θ c * θ b) ∧
      2500 * (24 + 10 * J + 8 * K' + orderOf (θ c * θ b) / K') ≤ orderOf (θ c * θ b)) :
    ∃ col e, Ears a b c D col e := by
  have Wq : Wk (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg :=
    { toBas := R.toBas, toPl := (pl_map hK).2 W.toPl, sym := R.sym, si := R.si, sn := R.sn }
  obtain ⟨S, e₁, he₁, s1, s2, s3, d0, d1, n0, n1, hk, hS⟩ :=
    exists_twin_tree Hq Iq ya yb yc E R hv hD hL hC hK' hm6 hm hm3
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

end ReflTop
