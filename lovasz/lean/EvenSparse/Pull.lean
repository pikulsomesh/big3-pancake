import EvenSparse.Crv
import EvenSparse.Mk
import ReflEvenCore.Lift

/-! The 2-factor of the closed curve in `G/⟨(bc)^m⟩`, pulled back to `G`: bands and nice points. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore
open OddOverlap (Ker pull pull_iff pull_valid pull_down pull_same pull_circle pull_ker map_hexagon turn_inv Circle)
open Reflection (BK Bd Cm Dirty Fre cyl cyl_eq t2 u1 nxt_nb mem_of_map)
open EvenRefl (RotN exists_points)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {m : ℕ}

/-- The data: a closed curve in `Q = G/⟨(bc)^m⟩`, where `⟨(bc)^m⟩` has even order. -/
structure Dat (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (π : G →* Q) (χq : Q →* ℤˣ) (g : ZMod 2 → Q)
    (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (m : ℕ) : Prop where
  H : Pts a b c D
  I : Invs a b c
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  O : RotN a b c m
  O2 : RotN a b c (2 * m)
  hπ : Function.Surjective π
  hker : π.ker = Ker b c m
  Hq : Pts (π a) (π b) (π c) (D.map π)
  Iq : Invs (π a) (π b) (π c)
  ya : χq (π a) = -1
  yb : χq (π b) = -1
  yc : χq (π c) = -1
  R : Wk (π a) (π b) (π c) (D.map π) χq g i neg

/-- The 2-factor. -/
noncomputable abbrev Dat.col (_ : Dat a b c D χ π χq g i neg m) : G → G :=
  pull π a b c (col0 (π a) (π b) (π c) g i neg)

namespace Dat
variable (A : Dat a b c D χ π χq g i neg m)
include A

lemma hK : π.ker ≤ D := by
  rw [A.hker, Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem A.H.b_mem A.H.c_mem) m

lemma vq : Valid (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg) :=
  ShortChains.col0_valid A.Hq (cv A.Hq A.yb A.yc A.R)

lemma ctx : Ctx a b c D χ m A.col :=
  ⟨A.H, A.I, A.xb, A.xc, A.O, A.O2, pull_valid A.Iq A.vq, fun κ hκ x => pull_ker (by
    rwa [← MonoidHom.mem_ker, A.hker]) x⟩

lemma pt_iff {x y : G} : (x : G ⧸ D) = y ↔ (π x : Q ⧸ D.map π) = π y := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
  exact ⟨Subgroup.mem_map_of_mem π, mem_of_map A.hK⟩

lemma pc {s : G} (hs : s = a ∨ s = b ∨ s = c) (x : G) :
    A.col x = s ↔ col0 (π a) (π b) (π c) g i neg (π x) = π s := pull_iff A.Iq A.vq A.I hs x

lemma pow_ker {t : ℤ} : (π c * π b) ^ t = 1 ↔ (m : ℤ) ∣ t := by
  rw [← map_mul, ← map_zpow, ← MonoidHom.mem_ker, A.hker, A.ctx.ker_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (orderOf (c * b) : ℤ) ∣ t - m * k := orderOf_dvd_iff_zpow_eq_one.2 (by
      rw [zpow_sub, hk, mul_inv_cancel])
    have h2 : (m : ℤ) ∣ orderOf (c * b) :=
      (Dvd.intro_left (2 : ℤ) rfl).trans (by exact_mod_cast A.ctx.dvd2)
    have := dvd_add (h2.trans h1) (Dvd.intro k rfl : (m : ℤ) ∣ m * k)
    rwa [sub_add_cancel] at this
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩

/-- **A simple band.** -/
lemma bnd {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hc : ∀ s, ¬ Cm (π a) (π b) (π c) (D.map π) g i (nb (π a) (π b) (g k * (π c * π b) ^ j) s : Q))
    {x : G} (hx : π x = g k * (π c * π b) ^ j) : Bnd a b c m A.col x := by
  obtain ⟨⟨d1, d2⟩, hu⟩ := col_band A.Hq A.Iq A.ya A.yb A.yc A.R h0 hj hc hx
  have p0 : ∀ (u : G) (k : ℤ), π (u * (c * b) ^ (m * k : ℤ)) = π u := fun u k => by
    rw [map_mul, map_zpow, map_mul, A.pow_ker.2 (Dvd.intro k rfl), mul_one]
  have cbD : ∀ t : ℤ, (π c * π b) ^ t ∈ D.map π := fun t =>
    Subgroup.zpow_mem _ (mul_mem (Subgroup.mem_map_of_mem π A.H.c_mem) (Subgroup.mem_map_of_mem π A.H.b_mem)) t
  -- one point
  have key : ∀ u : G, (π u = π x * π a * π b ∨ π u = π x * π b * π a) →
      (∀ k : ℤ, A.col (u * (c * b) ^ (m * k : ℤ)) = b ∧ A.col (u * (c * b) ^ (m * k : ℤ) * b) = b) ∧
      ∀ t : ℤ, ¬ (m : ℤ) ∣ t → A.col (u * (c * b) ^ t) = a ∧ A.col (u * (c * b) ^ t * b) = a := by
    intro u h
    obtain ⟨-, h1, h2, h3⟩ := hu _ h
    refine ⟨fun k => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩
    · rw [A.pc (by simp), p0]; exact h1
    · rw [A.pc (by simp), map_mul, p0]; exact h2
    · rw [A.pc (by simp)]
      rw [map_mul, map_zpow, map_mul]
      refine h3 _ (QuotientGroup.mk_mul_of_mem _ (cbD t)) (fun h4 => ht (A.pow_ker.1 (mul_eq_left.1 h4))) ?_
      have := ne_b A.yb A.yc (π u) t 0
      rwa [zpow_zero, mul_one] at this
    · rw [A.pc (by simp)]
      rw [map_mul, map_mul, map_zpow, map_mul]
      refine h3 _ (by rw [A.Hq.pb]; exact QuotientGroup.mk_mul_of_mem _ (cbD t)) (fun h4 => ?_)
        fun h4 => ht (A.pow_ker.1 (mul_eq_left.1 (mul_right_cancel h4)))
      have := ne_b A.yb A.yc (π u) 0 t
      rw [zpow_zero, mul_one] at this
      exact this h4.symm
  have k1 := key (x * a * b) (Or.inl (by simp only [map_mul]))
  have k2 := key (x * b * a) (Or.inr (by simp only [map_mul]))
  refine ⟨k1.1, k1.2, k2.1, k2.2, fun k => ⟨?_, ?_⟩⟩
  · rw [A.pc (by simp), p0]; exact d1
  · rw [A.pc (by simp), map_mul, p0]; exact d2

/-- Points that are not special are nice. -/
lemma nice {z : G} (h : ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg (π z : Q ⧸ D.map π)) :
    Nice a b c D m A.col z := by
  by_cases hb : ∃ q, Bd (π a) (π b) (π c) (D.map π) g i (π z : Q ⧸ D.map π) q
  · obtain ⟨q, hq⟩ := hb
    have hc1 : ¬ Cm (π a) (π b) (π c) (D.map π) g i (π z : Q ⧸ D.map π) := fun h1 => h (Or.inr (Or.inl h1))
    have hc2 : ¬ Cm (π a) (π b) (π c) (D.map π) g i q := fun h1 => h (Or.inr (Or.inr ⟨q, hq, h1⟩))
    obtain ⟨k, j, s, h0, hj, e1, e2⟩ := hq
    obtain ⟨x, hx⟩ := A.hπ (g k * (π c * π b) ^ j)
    refine Or.inr ⟨x, A.bnd h0 hj (fun s' => ?_) hx, ?_⟩
    · by_cases hs : s' = s
      · rw [hs, ← e1]; exact hc1
      · rw [Reflection.bnot_of_ne (Ne.symm hs), ← e2]; exact hc2
    · rw [A.pt_iff, A.pt_iff, e1, ← hx]
      cases s
      · exact Or.inl (by simp [nb])
      · exact Or.inr (by simp [nb])
  · refine Or.inl (pull_circle A.Iq A.vq A.I (fre_circle A.Hq A.yb A.yc A.R ⟨fun h1 => h (Or.inl h1), fun q hq => hb ⟨q, hq⟩⟩))

/-- The points of the curve are not nice. -/
lemma not_nice_P [Finite G] {z : G} {k : ZMod 2} (h : (π z : Q ⧸ D.map π) = g k) :
    ¬ Nice a b c D m A.col z := by
  obtain ⟨x, hx⟩ := A.hπ (g k)
  have h1 : A.col x = c := by
    rw [A.pc (by simp), hx]
    unfold col0; rw [ite_eq_left (show InC (π b) (π c) g i _ from ⟨k, 0, Nat.zero_le _, Or.inl (by simp)⟩)]
  have h2 : (z : G ⧸ D) = x := by rw [A.pt_iff, hx, h]
  rintro (h3 | ⟨y, B, h3⟩)
  · exact A.I.ac ((Ctx.circ_col h3 h2).symm.trans h1)
  · rw [h2] at h3; exact A.ctx.band_col B h3 h1

/-- The base of a band is at `P_0` or `P_1`. -/
lemma base {x : G} (B : Bnd a b c m A.col x) : ∃ k, (π x : Q ⧸ D.map π) = g k := by
  have h1 := (B.d 0).1
  rw [mul_zero, zpow_zero, mul_one, A.pc (by simp)] at h1
  by_contra h
  push Not at h
  have h2 : ¬ InC (π b) (π c) g i (π x) := fun h3 => by
    obtain ⟨k, hk⟩ := InC.on A.Hq (cv A.Hq A.yb A.yc A.R) h3
    exact h k hk
  unfold col0 at h1
  rw [ite_eq_right h2] at h1
  split_ifs at h1
  exacts [A.Iq.bc h1, A.Iq.ac h1]

/-- A band point is next to `P_0` or `P_1`. -/
lemma band_nb {p : G ⧸ D} (h : BandPt a b c D m A.col p) :
    ∃ k, ∃ x : G, (π x : Q ⧸ D.map π) = g k ∧ Nb a D (x : G ⧸ D) p := by
  obtain ⟨x, B, h | h⟩ := h <;> obtain ⟨k, hk⟩ := A.base B
  · exact ⟨k, x, hk, x, rfl, h.symm⟩
  · exact ⟨k, x, hk, x * b, A.H.pb x, h.symm⟩

end Dat

end EvenSparse
