import ReflReduce.NAlg
import ReflEvenCore.Curve

/-! Every cycle of the pulled back 2-factor is mapped to itself by an element of `N` of order `|X|`. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflLiftAb
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Finite G] [Group Q] {a b c : G} {φ : G →* Q} {D : Subgroup Q} {χ : Q →* ℤˣ}

/-- A path of the quotient lifts. -/
lemma pull_up (I : Invs a b c) (I' : Invs (φ a) (φ b) (φ c)) {col : Q → Q} (h0 : Valid (φ a) (φ b) (φ c) col) {x y : Q}
    (h : (fac (φ a) (φ b) (φ c) col).Reachable x y) :
    ∀ x', φ x' = x → ∃ y', φ y' = y ∧ (fac a b c (pull a b c (φ a) (φ b) φ col)).Reachable x' y' := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact fun x' h => ⟨x', h, .refl _⟩
  | @cons x z y hadj _ ih =>
    intro x' hx
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
    obtain ⟨u, hu, rfl⟩ : ∃ u, (u = a ∨ u = b ∨ u = c) ∧ φ u = s := by
      rcases hs with rfl | rfl | rfl
      exacts [⟨a, by simp, rfl⟩, ⟨b, by simp, rfl⟩, ⟨c, by simp, rfl⟩]
    obtain ⟨y', h1, h2⟩ := ih (x' * u) (by rw [map_mul, hx])
    exact ⟨y', h1, (pull_adj I I' rfl rfl rfl h0 hu (by rwa [hx])).trans h2⟩

variable {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}
  {r₀ : G} {D₀ : Subgroup G} {k : ℤ} {d : ℕ}

section
variable (I : Invs a b c) (H : Pts (φ a) (φ b) (φ c) D) (I' : Invs (φ a) (φ b) (φ c)) (xa : χ (φ a) = -1) (xb : χ (φ b) = -1)
  (xc : χ (φ c) = -1) (E : Fl (φ a) (φ b) (φ c) D χ r n) (R : Ring (φ a) (φ b) (φ c) D χ g i neg)
  (S : Set' a b c r₀ D₀ k d) (hk : φ.ker = S.N) (hd : orderOf (φ c * φ b) = d) [Finite Q]
include I H I' xa xb xc E R S hk hd

/-- Every cycle of the quotient passes an element of a given kind. -/
lemma pass (x : Q) : (Re (φ a) (φ b) (φ c) g i neg x (g 0)) ∨
    (∃ y, Re (φ a) (φ b) (φ c) g i neg x y ∧ (∀ k, (y : Q ⧸ D) ≠ g k) ∧
      ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) ≠ y) ∨
    ∃ k j, 0 < j ∧ j ≤ i k ∧ Re (φ a) (φ b) (φ c) g i neg x (g k * (φ c * φ b) ^ j * φ a * φ b) := by
  obtain ⟨y, -, y2, y3⟩ := Reflection.rep_reach H I' xa xb xc E R x
  by_cases h : OnC (φ a) (φ b) (φ c) D g i neg (rep (φ a) (φ b) (φ c) D g i x)
  · exact Or.inl (Reflection.long_reach H I' xa xb xc E R h 0).symm
  right
  have hP : ∀ k, (y : Q ⧸ D) ≠ g k := fun k e => h (Or.inl ⟨k, by rw [← y2, e]⟩)
  by_cases hc : ∃ v, Cut (φ a) (φ b) (φ c) g i neg v ∧ (v : Q ⧸ D) = y
  swap
  · push Not at hc; exact Or.inl ⟨y, y3, hP, hc⟩
  obtain ⟨v, hv, hvy⟩ := hc
  right
  have h1 := y3.trans (full_off2 H I' xa xb xc E R hP hvy)
  rcases hv with ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · refine ⟨k, j, h0, hj, h1.trans ?_⟩
    have h2 := full_off2 H I' xa xb xc E R (x := g k * (φ c * φ b) ^ j * φ b * φ a)
      (y := g k * (φ c * φ b) ^ j * φ b * φ a * φ b) (by rw [hvy]; exact hP) (H.pb _)
    exact h2.trans (ShortChains.band_ends H I' xa xb xc (Reflection.cv H xb xc E R) h0 hj).2.2.symm
  · exact ⟨k, j, h0, hj, h1⟩
  · exact absurd (Or.inr ⟨k, hk, by rw [← y2, ← hvy]⟩) h

/-- From one element of the cycle to all. -/
lemma spread {x y : G} (h : Rl a b c φ g i neg x y) {w : G} (hw : w ∈ S.N) (h' : Rl a b c φ g i neg y (y * w)) :
    ∃ n ∈ φ.ker, orderOf n = orderOf w ∧ Rl a b c φ g i neg x (n * x) := by
  have hker : y * w * y⁻¹ ∈ φ.ker := by rw [hk]; exact S.normal.conj_mem w hw y
  refine ⟨y * w * y⁻¹, hker, ?_, ?_⟩
  · have := orderOf_injective (MulAut.conj y).toMonoidHom (MulAut.conj y).injective w
    exact this
  · have e : y * w = y * w * y⁻¹ * y := by group
    rw [e] at h'
    exact (h.trans h').trans (reach_left (fun z => pull_left (MonoidHom.mem_ker.1 hker) z) h.symm)

/-- **All cycles.** -/
theorem hol (hφ : Function.Surjective φ) (hJ : ∀ p, ¬ Cm (φ a) (φ b) (φ c) D g i p)
    (hcv : ∃ w : G, w ∈ S.N ∧ orderOf w = orderOf (Xx b c d) ∧ ∀ y, φ y = g 0 → Rl a b c φ g i neg y (y * w)) (x : G) :
    ∃ n ∈ φ.ker, orderOf n = orderOf (Xx b c d) ∧ Rl a b c φ g i neg x (n * x) := by
  have C := Reflection.cv H xb xc E R
  rcases pass I H I' xa xb xc E R S hk hd (φ x) with h | ⟨y, h, h1, h2⟩ | ⟨l, j, h0, hj, h⟩
  · obtain ⟨y', h3, h4⟩ := pull_up I I' (ShortChains.col0_valid H C) h x rfl
    obtain ⟨w, w1, w2, w3⟩ := hcv
    rw [← w2]
    exact spread I H I' xa xb xc E R S hk hd h4 w1 (w3 y' h3)
  · obtain ⟨y', h3, h4⟩ := pull_up I I' (ShortChains.col0_valid H C) h x rfl
    have := up_single I H I' xa xb xc E R (y := y') (by rw [h3]; exact h1) (by rw [h3]; exact h2)
    rw [hd] at this
    exact spread I H I' xa xb xc E R S hk hd h4 (by simpa using S.XN 1) this
  · obtain ⟨y', h3, h4⟩ := pull_up I I' (ShortChains.col0_valid H C) h x rfl
    have h5 := up_pair I H I' xa xb xc E R hJ S.braid h0 hj (z := y' * b * a) (by
      rw [map_mul, map_mul, h3, H.bb, H.aa])
    have e : y' * b * a * a * b = y' := by rw [mul_assoc (y' * b), S.a2, mul_one, mul_assoc, S.b2, mul_one]
    rw [e, hd] at h5
    have e2 : (c * b) ^ d * (a * b) * (c * b) ^ d * (b * a) = Xx b c d ^ (1 : ℤ) * Zz a b c d ^ (-1 : ℤ) := by
      have h6 := S.bE 1 0 (b * a)
      have h7 := S.aE (-1 - 0) 0 (b * (b * a))
      have : (c * b) ^ d * (a * b) * (c * b) ^ d * (b * a) = Xx b c d * (a * (b * (Xx b c d ^ (1 : ℤ) * (Zz a b c d ^ (0 : ℤ) * (b * a))))) := by
        simp only [zpow_one, zpow_zero, one_mul, mul_assoc]
      rw [this, h6, h7, ← mul_assoc b, S.b2, one_mul, S.a2, mul_one, zpow_zero, one_mul, zpow_one]; norm_num
    rw [e2] at h5
    rw [← S.ordE (i := 1) (j := -1) (isCoprime_one_left.neg_left)]
    exact spread I H I' xa xb xc E R S hk hd h4 ⟨1, -1, rfl⟩ h5

/-- The curve. -/
lemma curve_hol {N : ℕ} (h0 : 0 < N) (hN : N + 1 ≤ d) (hi : ∀ l, i l + 1 = N) {e : ℤ} {nP : Prop} (hneg : ∀ l, neg l ↔ nP)
    (hpos : ¬ nP → k = N + d * e ∧ IsCoprime (e + 1) (orderOf (Xx b c d) : ℤ))
    (hng : nP → k = -N + d * e ∧ IsCoprime (e - 3) (orderOf (Xx b c d) : ℤ)) :
    ∃ w : G, w ∈ S.N ∧ orderOf w = orderOf (Xx b c d) ∧ ∀ y, φ y = g 0 → Rl a b c φ g i neg y (y * w) := by
  have hs : ((c * b) ^ (d - N))⁻¹ = (c * b) ^ ((N : ℤ) - d) := by
    rw [← zpow_natCast, ← zpow_neg]; congr 1; push_cast [Nat.cast_sub (by omega : N ≤ d)]; ring
  by_cases hnP : nP
  · obtain ⟨h1, h2⟩ := hng hnP
    have e1 : ((c * b) ^ (d - N))⁻¹ * b * a * (c * b) ^ d * b * a =
        Xx b c d ^ (e - 1) * (b * r₀ * b) * a * Xx b c d * b * a := by
      have : ((c * b) ^ (d - N))⁻¹ * b = Xx b c d ^ (e - 1) * (b * r₀ * b) := by
        rw [hs, S.bsk, S.Xpow, ← mul_assoc, ← zpow_add]; congr 2; rw [h1]; ring
      rw [this]
    have h3 := S.w_neg (e - 1)
    rw [← e1, show e - 1 - 2 = e - 3 by ring] at h3
    refine ⟨Zz a b c d ^ (e - 3), S.ZN _, ?_, fun y hy => ?_⟩
    · have := S.ordE (i := 0) h2; rwa [zpow_zero, one_mul] at this
    · obtain ⟨p1, p2⟩ := (up_curve I H I' xa xb xc E R hy).2 ((hneg _).2 hnP)
      obtain ⟨p3, -⟩ := (up_curve I H I' xa xb xc E R p2).2 ((hneg _).2 hnP)
      rw [hi, hd] at p1 p3
      have := p1.trans p3
      rwa [hi, mul_assoc y, h3] at this
  · obtain ⟨h1, h2⟩ := hpos hnP
    have e1 : ((c * b) ^ (d - N))⁻¹ * b * a = Xx b c d ^ (-(e + 1)) * r₀ * a := by
      rw [hs, S.eq, S.Xpow, ← mul_assoc, ← zpow_add]; congr 3; rw [h1]; ring
    have h3 := S.w_pos (e + 1)
    rw [← e1] at h3
    refine ⟨Xx b c d ^ (-(e + 1)) * Zz a b c d ^ (e + 1), ⟨_, _, rfl⟩, S.ordE h2, fun y hy => ?_⟩
    obtain ⟨p1, p2⟩ := (up_curve I H I' xa xb xc E R hy).1 (fun h => hnP ((hneg _).1 h))
    obtain ⟨p3, -⟩ := (up_curve I H I' xa xb xc E R p2).1 (fun h => hnP ((hneg _).1 h))
    rw [hi, hd] at p1 p3
    have := p1.trans p3
    rwa [hi, mul_assoc y, h3] at this

/-- **The lift for the curve.** The hexagon `f` has three corners off the curve and off the bands. -/
theorem lift_curve {V : Type u} [Finite V] (braid : a * b * a = b * a * b) (hφ : Function.Surjective φ)
    (hJ : ∀ p, ¬ Cm (φ a) (φ b) (φ c) D g i p) (hodd : Odd (orderOf (Xx b c d)))
    (hcv : ∃ w : G, w ∈ S.N ∧ orderOf w = orderOf (Xx b c d) ∧ ∀ y, φ y = g 0 → Rl a b c φ g i neg y (y * w))
    {v : Q → V} (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ Re (φ a) (φ b) (φ c) g i neg x y) {T : Finset Q}
    (hfree : ∀ e ∈ T, ∀ x ∈ hexagon (φ a) (φ b) e, col0 (φ a) (φ b) (φ c) g i neg x = φ a) (hT : JoinsV (φ a) (φ b) v T)
    (hcd : Nat.card V = 2 * T.card + 1)
    {f : Q} (hf : f ∈ T) (hfs : ∀ y, y = f ∨ y = f * φ a ∨ y = f * φ b * φ a → (∀ k, (y : Q ⧸ D) ≠ g k) ∧
      ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) ≠ y) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨f, rfl⟩ := hφ f
  have C := Reflection.cv H xb xc E R
  have sg : ∀ y : G, φ y = φ f ∨ φ y = φ f * φ a ∨ φ y = φ f * φ b * φ a → Rl a b c φ g i neg y (y * Xx b c d) := fun y hy => by
    obtain ⟨h1, h2⟩ := hfs _ hy
    have := up_single I H I' xa xb xc E R (y := y) h1 h2
    rwa [hd] at this
  have nc := S.normal.conj_mem
  have hX : Xx b c d ∈ S.N := by simpa using S.XN 1
  have hZ : Zz a b c d ∈ S.N := by simpa using S.ZN 1
  have pX : φ (Xx b c d) = 1 := (S.kN hk).2 hX
  refine lift_cycle (G := G) (Q := Q) (V := V) (t := orderOf (Xx b c d)) (D := ⊤)
    ⟨S.a2, S.b2, braid, trivial⟩ I I' φ hφ rfl rfl rfl (ShortChains.col0_valid H C)
    hsurj hv hfree hT hcd hodd (by rw [hk]; exact S.Ncomm) (by rw [hk]; exact S.cardN) (by rw [hk]; exact S.Nt (pow_orderOf_eq_one _))
    (fun x => hol I H I' xa xb xc E R S hk hd hφ hJ hcv x)
    (f := f) (α := f * Xx b c d * f⁻¹) (β := f * Zz a b c d * f⁻¹) hf (by rw [hk]; exact nc _ hX f)
    (by rw [hk]; exact nc _ hZ f) ?_ ?_ ?_ ?_
  · rw [inv_mul_cancel_right]; exact sg f (Or.inl rfl)
  · have h1 := sg (f * a) (Or.inr (Or.inl (map_mul _ _ _)))
    have e : f * Zz a b c d * f⁻¹ * (f * a) = f * a * Xx b c d := by
      have := S.aX 1
      rw [zpow_one, zpow_one] at this
      rw [← mul_assoc, inv_mul_cancel_right, mul_assoc, ← this, mul_assoc]
    rw [e]; exact h1
  · have e : f * Xx b c d * f⁻¹ * (f * Zz a b c d * f⁻¹)⁻¹ * (f * b * a) * Xx b c d = f * b * a := by
      have h1 := S.aX 1
      have h2 := S.bZ' 1
      rw [zpow_one, zpow_one] at h1 
      rw [zpow_one] at h2
      have : f * b * a * Xx b c d = f * (Xx b c d)⁻¹ * Zz a b c d * (b * a) := by
        rw [mul_assoc _ a, h1, ← mul_assoc, mul_assoc f b, h2, zpow_neg, zpow_one]; simp only [mul_assoc]
      have h3 := S.Ncomm _ hX _ (S.N.inv_mem hZ)
      calc _ = f * (Xx b c d * (Zz a b c d)⁻¹) * f⁻¹ * (f * b * a * Xx b c d) := by group
        _ = _ := by rw [this, h3]; group
    have h1 := sg (f * Xx b c d * f⁻¹ * (f * Zz a b c d * f⁻¹)⁻¹ * (f * b * a)) (Or.inr (Or.inr (by
      have pZ : φ (Zz a b c d) = 1 := (S.kN hk).2 hZ
      simp only [map_mul, map_inv, pX, pZ]; group)))
    rw [e] at h1
    exact h1.symm
  · intro n hn
    rw [hk] at hn
    have := nc _ hn f⁻¹
    rw [inv_inv] at this
    obtain ⟨p, q, h⟩ := this
    have np : ∀ (x : G) (p : ℤ), ∃ m : ℕ, x ^ m = x ^ p := fun x p =>
      mem_powers_iff_mem_zpowers.2 ⟨p, rfl⟩
    obtain ⟨p', hp⟩ := np (Xx b c d) p
    obtain ⟨q', hq⟩ := np (Zz a b c d) q
    refine ⟨p', q', ?_⟩
    rw [conj_pow, conj_pow, hp, hq]
    have : n = f * (f⁻¹ * n * f) * f⁻¹ := by group
    rw [this, h]; group
end

end ReflReduce
