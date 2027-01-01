import ReflReduce.Hol2

/-! **The lift after one switch**: no condition on the holonomy of the curve. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflLiftAb
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- A tree with two special hexagons: `u` has a corner at `P₀` and two good corners; `f` has three good corners, not at the points
of `u`. -/
def Rainy2 {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) : Prop :=
  ∃ T : Finset G, (∀ e ∈ T, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
    JoinsV a b (cyl a b c g i neg) T ∧ Nat.card (Cyl a b c g i neg) = 2 * T.card + 1 ∧
    ∃ j, 0 < j ∧ j < orderOf (c * b) - (i 0 + 1) ∧ ∃ u, u = g 0 * (c * b) ^ (i 0 + 1 + j) ∧ u ∈ T ∧
      cyl a b c g i neg (g 0) = cyl a b c g i neg u ∧
      Gd a b c D g i neg ((u * a : G) : G ⧸ D) ∧ Gd a b c D g i neg ((u * b * a : G) : G ⧸ D) ∧
      ((u * a : G) : G ⧸ D) ≠ ((u * b * a : G) : G ⧸ D) ∧
      ∃ f ∈ T, ∀ y, y = f ∨ y = f * a ∨ y = f * b * a → Gd a b c D g i neg (y : G ⧸ D) ∧
        (y : G ⧸ D) ≠ (u * a : G) ∧ (y : G ⧸ D) ≠ (u * b * a : G)

variable {G Q : Type u} [Group G] [Finite G] [Group Q] {a b c : G} {φ : G →* Q} {D : Subgroup Q} {χ : Q →* ℤˣ}
  {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {r₀ : G} {D₀ : Subgroup G} {k : ℤ} {d : ℕ}

/-- Cycles that do not meet the switched hexagon are unchanged. -/
lemma stay (I : Invs a b c) (I' : Invs (φ a) (φ b) (φ c)) {col col₁ : Q → Q} (h0 : Valid (φ a) (φ b) (φ c) col)
    (h1 : Valid (φ a) (φ b) (φ c) col₁) {u₀ : Q} (hout : ∀ x, x ∉ hexagon (φ a) (φ b) u₀ → col₁ x = col x) {x y : G}
    (h : (fac a b c (pull a b c (φ a) (φ b) φ col)).Reachable x y)
    (hx : ∀ z, (fac (φ a) (φ b) (φ c) col).Reachable (φ x) z → z ∉ hexagon (φ a) (φ b) u₀) : Rm a b c φ col₁ x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | @cons x z y hadj _ ih =>
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
    have p := pull_spec I' rfl rfl rfl h0 x
    have inj : ∀ p q : G, (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) → φ p = φ q → p = q := by
      have n1 := I'.ab; have n2 := I'.ac; have n3 := I'.bc
      rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl) hh <;>
        first | rfl | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh.symm n1
              | exact absurd hh.symm n2 | exact absurd hh.symm n3
    have hne : φ s ≠ col (φ x) := fun h' => h3 (inj _ _ hs p.1 (h'.trans p.2.symm))
    have hs' : φ s = φ a ∨ φ s = φ b ∨ φ s = φ c := by
      rcases hs with rfl | rfl | rfl <;> simp
    have h4 := (I'.adj h0 hs' (φ x) hne).reachable
    refine (pull_adj I I' rfl rfl rfl h1 hs (by rwa [hout _ (hx _ (.refl _))])).trans (ih fun z hz => hx z ?_)
    rw [map_mul] at hz; exact h4.trans hz

section
variable (I : Invs a b c) (H : Pts (φ a) (φ b) (φ c) D) (I' : Invs (φ a) (φ b) (φ c)) (xa : χ (φ a) = -1) (xb : χ (φ b) = -1)
  (xc : χ (φ c) = -1) (E : Fl (φ a) (φ b) (φ c) D χ r n) (R : Ring (φ a) (φ b) (φ c) D χ g i neg)
  (S : Set' a b c r₀ D₀ k d) (hk : φ.ker = S.N) (hd : orderOf (φ c * φ b) = d) [Finite Q]
include I H I' xa xb xc E R S hk hd

/-- All cycles but the curve. -/
theorem hol_off (hJ : ∀ p, ¬ Cm (φ a) (φ b) (φ c) D g i p) (hφ : Function.Surjective φ) (x : G) :
    Re (φ a) (φ b) (φ c) g i neg (φ x) (g 0) ∨
    ∃ n ∈ φ.ker, orderOf n = orderOf (Xx b c d) ∧ Rl a b c φ g i neg x (n * x) := by
  have C := Reflection.cv H xb xc E R
  rcases pass I H I' xa xb xc E R S hk hd (φ x) with h | ⟨y, h, h1, h2⟩ | ⟨l, j, h0, hj, h⟩
  · exact Or.inl h
  · right
    obtain ⟨y', h3, h4⟩ := pull_up I I' (ShortChains.col0_valid H C) h x rfl
    have := up_single I H I' xa xb xc E R (y := y') (by rw [h3]; exact h1) (by rw [h3]; exact h2)
    rw [hd] at this
    exact spread I H I' xa xb xc E R S hk hd h4 (by simpa using S.XN 1) this
  · right
    obtain ⟨y', h3, h4⟩ := pull_up I I' (ShortChains.col0_valid H C) h x rfl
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

/-- **The lift after one switch.** -/
theorem lift_switch (one : Xx b c d ≠ 1) (hφ : Function.Surjective φ)
    (hJ : ∀ p, ¬ Cm (φ a) (φ b) (φ c) D g i p) (hodd : Odd (orderOf (Xx b c d)))
    {N : ℕ} (N0 : 0 < N) (hi : ∀ l, i l + 1 = N) {e : ℤ} {nP : Prop} (hneg : ∀ l, neg l ↔ nP)
    (hpos : ¬ nP → k = N + d * e) (hng : nP → k = -N + d * e)
    (hR : Rainy2 (φ a) (φ b) (φ c) D g i neg) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨T, t1, t2, t3, j, j0, hj, u, hu, huT, hug, gu1, gu2, une, f, hf, hfs⟩ := hR
  have C := Reflection.cv H xb xc E R
  have hval := ShortChains.col0_valid H C
  obtain ⟨col₁, hv₁, hin, hout, keep, rT1, rT2, hoth, hJ1, hc1⟩ := switch_one H.toHex I' hval
    (v := cyl (φ a) (φ b) (φ c) g i neg) (fun z => z.exists_rep) (fun x y => cyl_eq) t1 t2 t3 huT
  have hfu : f ≠ u := by
    rintro rfl
    exact (hfs _ (Or.inr (Or.inl rfl))).2.1 rfl
  obtain ⟨f, rfl⟩ := hφ f
  rw [hi, hd] at hj
  have upt : (u : Q ⧸ D) = g 0 := by rw [hu, p_pow H]
  -- a good point off `u`
  have hpf : ∀ y : Q, y = φ f ∨ y = φ f * φ a ∨ y = φ f * φ b * φ a → ∀ z : Q, (z : Q ⧸ D) = y → z ∉ hexagon (φ a) (φ b) u := by
    intro y hy z hz hmem
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hfs y hy
    rw [← hz] at h1 h2 h3
    rcases mem_hexagon.1 hmem with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h1 0 upt, h1 0 ((H.pb _).trans upt), h2 rfl, h2 (H.pb _), h3 rfl, h3 (H.pb _)]
  have sg : ∀ y : G, φ y = φ f ∨ φ y = φ f * φ a ∨ φ y = φ f * φ b * φ a → Rm a b c φ col₁ y (y * Xx b c d) := fun y hy => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hfs _ hy
    have := vp_single I H I' xa xb xc E R hv₁ hin hout (y := y) h1 h2 (hpf _ hy)
    rwa [hd] at this
  have nc := S.normal.conj_mem
  have hX : Xx b c d ∈ S.N := by simpa using S.XN 1
  have hZ : Zz a b c d ∈ S.N := by simpa using S.ZN 1
  have pX : φ (Xx b c d) = 1 := (S.kN hk).2 hX
  -- every cycle
  have hst : ∀ x, ∃ n ∈ φ.ker, orderOf n = orderOf (Xx b c d) ∧ Rm a b c φ col₁ x (n * x) := by
    intro x
    have hmerge : (fac (φ a) (φ b) (φ c) col₁).Reachable (φ x) u → ∃ n ∈ φ.ker, orderOf n = orderOf (Xx b c d) ∧
        Rm a b c φ col₁ x (n * x) := by
      intro h
      obtain ⟨y', h3, h4⟩ := pull_up I I' hv₁ h x rfl
      obtain ⟨y, hy⟩ : ∃ y, y = y' * ((c * b) ^ j)⁻¹ * (c * b) ^ (d - N) := ⟨_, rfl⟩
      have hyg : φ y = g 0 := by
        have hN2 : N < d := by omega
        have e1 : y * (c * b) ^ (N + j) = y' * (c * b) ^ d := by
          rw [hy, mul_assoc, ← pow_add, show d - N + (N + j) = j + d by omega, pow_add, ← mul_assoc, inv_mul_cancel_right]
        have e2 := congrArg φ e1
        have hp : ∀ m, φ ((c * b) ^ m) = (φ c * φ b) ^ m := fun m => by rw [map_pow, map_mul]
        rw [map_mul, map_mul, hp, hp, h3, hu, ← hd, pow_orderOf_eq_one, mul_one, hi] at e2
        exact mul_right_cancel e2
      obtain ⟨n, n1, n2, n3⟩ := merged_hol I H I' xa xb xc E R hv₁ hin hout S hk hd one N0 hi hneg hpos hng j0 hj hyg
        (f := y') (by rw [hy, mul_inv_cancel_right, inv_mul_cancel_right]) h3.symm
        (by rw [map_mul, h3]; exact gu1) (by rw [map_mul, map_mul, h3]; exact gu2) (by rw [map_mul, map_mul, map_mul, h3]; exact une)
      refine ⟨n, n1, n2, (h4.trans n3).trans ?_⟩
      exact (reach_left (fun z => pull_left (MonoidHom.mem_ker.1 n1) z) h4).symm
    by_cases hm : ∃ y ∈ hexagon (φ a) (φ b) u, Re (φ a) (φ b) (φ c) g i neg (φ x) y
    · obtain ⟨y, hy, hxy⟩ := hm
      refine hmerge ((keep _ _ hxy).trans ?_)
      have hb : ∀ z ∈ hexagon (φ a) (φ b) u, (fac (φ a) (φ b) (φ c) col₁).Reachable (z * φ b) z := fun z hz =>
        keep _ _ (I'.adj hval (by simp) z (by rw [t1 u huT z hz]; exact I'.ab.symm)).reachable.symm
      have k1 := hb u (mem_hexagon.2 (by simp))
      have k2 := (hb (u * φ a) (mem_hexagon.2 (by simp))).trans rT1.symm
      have k3 := (hb (u * φ b * φ a) (mem_hexagon.2 (by simp))).trans rT2.symm
      rcases mem_hexagon.1 hy with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [.refl _, k1, rT1.symm, k2, rT2.symm, k3]
    · push Not at hm
      rcases hol_off I H I' xa xb xc E R S hk hd hJ hφ x with h | ⟨n, n1, n2, n3⟩
      · exact absurd (h.trans (cyl_eq.1 hug)) (hm u (mem_hexagon.2 (by simp)))
      · exact ⟨n, n1, n2, stay I I' hval hv₁ hout n3 fun z hz hz' => hm z hz' hz⟩
  refine lift_cycle (G := G) (Q := Q) (t := orderOf (Xx b c d)) (D := ⊤)
    ⟨S.a2, S.b2, S.braid, trivial⟩ I I' φ hφ rfl rfl rfl hv₁
    (v := (fac (φ a) (φ b) (φ c) col₁).connectedComponentMk) (fun w => w.exists_rep)
    (fun x y => SimpleGraph.ConnectedComponent.eq) hoth hJ1 hc1 hodd (by rw [hk]; exact S.Ncomm)
    (by rw [hk]; exact S.cardN) (by rw [hk]; exact S.Nt (pow_orderOf_eq_one _)) hst
    (f := f) (α := f * Xx b c d * f⁻¹) (β := f * Zz a b c d * f⁻¹) (Finset.mem_erase.2 ⟨hfu, hf⟩) (by rw [hk]; exact nc _ hX f)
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
