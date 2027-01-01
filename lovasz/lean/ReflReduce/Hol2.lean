import ReflReduce.Walks2
import ReflReduce.Sw1
import ReflLiftAb.NegFinal

/-! **The curve after the switch of one hexagon.** The hexagon has one corner on the curve, at `P₀`, and two corners at
points off the curve and off the bands. The cycle that arises is mapped to itself by an element of order `|X|`, for every `k`. -/

namespace ReflLiftAb.Set'

universe u
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {k : ℤ} {d : ℕ} (S : Set' a b c r D k d)
include S

lemma ordE' {i j : ℤ} (h : IsCoprime i j) : orderOf (Xx b c d ^ i * Zz a b c d ^ j) = orderOf (Xx b c d) := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (S.Nt (pow_orderOf_eq_one _) _ ⟨i, j, rfl⟩)) ?_
  set n := orderOf (Xx b c d ^ i * Zz a b c d ^ j) with hn
  have h1 : (Xx b c d ^ i * Zz a b c d ^ j) ^ n = 1 := pow_orderOf_eq_one _
  rw [(S.cXZ i j).mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
  have h2 : Zz a b c d ^ (j * n) ∈ D := by
    rw [eq_inv_of_mul_eq_one_right h1]; exact D.inv_mem (S.XD _)
  have h3 := orderOf_dvd_iff_zpow_eq_one.2 (S.Z_free h2).1
  rw [(S.Z_free h2).2, mul_one] at h1
  have h4 := orderOf_dvd_iff_zpow_eq_one.2 h1
  obtain ⟨u, v, huv⟩ := h
  have : (n : ℤ) = u * (i * n) + v * (j * n) := by linear_combination -(n : ℤ) * huv
  have h6 := dvd_add (h4.mul_left u) (h3.mul_left v)
  rw [← this] at h6
  exact_mod_cast h6

/-- `s` maps `Z` to `XZ⁻¹`. -/
lemma sZ (one : Xx b c d ≠ 1) (m : ℤ) : (c * b) ^ m * Zz a b c d * (c * b) ^ (-m) = Zz a b c d ∨
    (c * b) ^ m * Zz a b c d * (c * b) ^ (-m) = Xx b c d * (Zz a b c d)⁻¹ := by
  obtain ⟨q, hq⟩ := S.even_d one
  have hk : Odd k := by
    by_contra h
    obtain ⟨p, hp⟩ := Int.not_odd_iff_even.1 h
    obtain ⟨u, v, huv⟩ := S.cop
    have h2 : (d : ℤ) = q + q := by exact_mod_cast hq
    rw [hp, h2] at huv
    have : 2 * (u * p + v * q) = 1 := by linear_combination huv
    omega
  have h1 := S.skZ
  have hX : ∀ m : ℤ, (c * b) ^ m * Xx b c d * (c * b) ^ (-m) = Xx b c d := fun m => by
    rw [(((Commute.refl (c * b)).zpow_left m).pow_right d).eq, zpow_neg, mul_inv_cancel_right]
  have h2 : Commute ((c * b) ^ (2 * k)) (Zz a b c d) := by
    have : (c * b) ^ (2 * k) * Zz a b c d * ((c * b) ^ (2 * k))⁻¹ = Zz a b c d := by
      calc _ = (c * b) ^ k * ((c * b) ^ k * Zz a b c d * (c * b) ^ (-k)) * (c * b) ^ (-k) := by
            rw [two_mul, zpow_add, zpow_neg]; group
        _ = (c * b) ^ k * (Xx b c d * (Zz a b c d)⁻¹) * (c * b) ^ (-k) := by rw [h1]
        _ = ((c * b) ^ k * Xx b c d * (c * b) ^ (-k)) * ((c * b) ^ k * Zz a b c d * (c * b) ^ (-k))⁻¹ := by
            rw [zpow_neg]
            generalize (c * b) ^ k = w
            generalize Xx b c d = X
            generalize Zz a b c d = Z
            group
        _ = _ := by rw [hX, h1, mul_inv_rev, inv_inv, ← mul_assoc, S.com.eq, mul_inv_cancel_right]
    exact mul_inv_eq_iff_eq_mul.1 this
  have h3 : Commute ((c * b) ^ (d : ℤ)) (Zz a b c d) := by rw [zpow_natCast]; exact S.com
  have h4 : Commute ((c * b) ^ (2 : ℤ)) (Zz a b c d) := by
    obtain ⟨u, v, huv⟩ := S.cop
    have := (h2.zpow_left u).mul_left (h3.zpow_left (2 * v))
    rwa [← zpow_mul, ← zpow_mul, ← zpow_add, show 2 * k * u + d * (2 * v) = 2 * (u * k + v * d) by ring, huv, mul_one] at this
  rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
  · left
    have := h4.zpow_left l
    rw [← zpow_mul] at this
    rw [this.eq, zpow_neg, mul_inv_cancel_right]
  · right
    obtain ⟨p, hp⟩ := hk
    have := h4.zpow_left (l - p)
    rw [← zpow_mul] at this
    have e : (c * b) ^ (2 * l + 1) = (c * b) ^ k * (c * b) ^ (2 * (l - p)) := by rw [← zpow_add]; congr 1; rw [hp]; ring
    rw [zpow_neg, e, mul_inv_rev, ← h1, zpow_neg]
    calc _ = (c * b) ^ k * ((c * b) ^ (2 * (l - p)) * Zz a b c d * ((c * b) ^ (2 * (l - p)))⁻¹) * ((c * b) ^ k)⁻¹ := by group
      _ = _ := by rw [this.eq, mul_inv_cancel_right]

/-- the order of the new holonomy -/
lemma ordW (one : Xx b c d ≠ 1) {W : G} (m u : ℤ) (hW : W = Zz a b c d ^ u ∨ W = Xx b c d ^ (-u) * Zz a b c d ^ u) :
    (c * b) ^ m * W * (c * b) ^ (-m) ∈ S.N ∧
    orderOf (Xx b c d * ((c * b) ^ m * W * (c * b) ^ (-m))) = orderOf (Xx b c d) := by
  have hX : (c * b) ^ m * Xx b c d * (c * b) ^ (-m) = Xx b c d := by
    rw [(((Commute.refl (c * b)).zpow_left m).pow_right d).eq, zpow_neg, mul_inv_cancel_right]
  have cj : ∀ (w : G) (i : ℤ), (c * b) ^ m * w ^ i * (c * b) ^ (-m) = ((c * b) ^ m * w * (c * b) ^ (-m)) ^ i := fun w i => by
    rw [zpow_neg, conj_zpow]
  have c2 : ∀ w w' : G, (c * b) ^ m * (w * w') * (c * b) ^ (-m) =
      ((c * b) ^ m * w * (c * b) ^ (-m)) * ((c * b) ^ m * w' * (c * b) ^ (-m)) := fun w w' => by rw [zpow_neg]; group
  have hc := S.cXZ
  have pw : (Xx b c d * (Zz a b c d)⁻¹) ^ u = Xx b c d ^ u * Zz a b c d ^ (-u) := by
    rw [(S.com.inv_right).mul_zpow, inv_zpow, zpow_neg]
  obtain ⟨i, j, e, hij⟩ : ∃ i j : ℤ, (c * b) ^ m * W * (c * b) ^ (-m) = Xx b c d ^ i * Zz a b c d ^ j ∧ IsCoprime (1 + i) j := by
    rcases hW with rfl | rfl <;> rcases S.sZ one m with h | h
    · exact ⟨0, u, by rw [cj, h]; simp, by simpa using isCoprime_one_left⟩
    · exact ⟨u, -u, by rw [cj, h, pw], ⟨1, 1, by ring⟩⟩
    · exact ⟨-u, u, by rw [c2, cj, cj, hX, h], ⟨1, 1, by ring⟩⟩
    · exact ⟨0, -u, by rw [c2, cj, cj, hX, h, pw, ← mul_assoc, ← zpow_add]; simp, by simpa using isCoprime_one_left⟩
  refine ⟨⟨i, j, e⟩, ?_⟩
  rw [e, ← mul_assoc, show Xx b c d * Xx b c d ^ i = Xx b c d ^ (1 + i) by rw [zpow_add, zpow_one]]
  exact S.ordE' hij

end ReflLiftAb.Set'

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflLiftAb
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Finite G] [Group Q] {a b c : G} {φ : G →* Q} {D : Subgroup Q} {χ : Q →* ℤˣ}
  {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {r₀ : G} {D₀ : Subgroup G} {k : ℤ} {d : ℕ}

section
variable (I : Invs a b c) (H : Pts (φ a) (φ b) (φ c) D) (I' : Invs (φ a) (φ b) (φ c)) (xa : χ (φ a) = -1) (xb : χ (φ b) = -1)
  (xc : χ (φ c) = -1) (E : Fl (φ a) (φ b) (φ c) D χ r n) (R : Ring (φ a) (φ b) (φ c) D χ g i neg)
  {u₀ : Q} {col₁ : Q → Q} (hv₁ : Valid (φ a) (φ b) (φ c) col₁) (hin : ∀ x ∈ hexagon (φ a) (φ b) u₀, col₁ x = φ b)
  (hout : ∀ x, x ∉ hexagon (φ a) (φ b) u₀ → col₁ x = col0 (φ a) (φ b) (φ c) g i neg x)
  (S : Set' a b c r₀ D₀ k d) (hk : φ.ker = S.N) (hd : orderOf (φ c * φ b) = d) [Finite Q]
include I H I' xa xb xc E R hv₁ hin hout S hk hd

/-- The curve from the exit of `P₀` back to `P₀`. -/
lemma curve_round {N : ℕ} (h0 : 0 < N) (hN : N + 1 ≤ d) (hi : ∀ l, i l + 1 = N) {e : ℤ} {nP : Prop} (hneg : ∀ l, neg l ↔ nP)
    (hpos : ¬ nP → k = N + d * e) (hng : nP → k = -N + d * e)
    (hoff : ∀ z : Q, (((z : Q) : Q ⧸ D) = g 1 ∨ ∃ l, neg l ∧ ((z : Q) : Q ⧸ D) = nxt (φ a) (φ b) (φ c) g i l) →
      z ∉ hexagon (φ a) (φ b) u₀) {y : G} (hy : φ y = g 0) :
    ∃ (W : G) (u : ℤ), (W = Zz a b c d ^ u ∨ W = Xx b c d ^ (-u) * Zz a b c d ^ u) ∧
      (φ (y * ((c * b) ^ (d - N))⁻¹ * b * a) = nxt (φ a) (φ b) (φ c) g i 0 →
        Rm a b c φ col₁ (y * ((c * b) ^ (d - N))⁻¹ * b * a) (y * W)) := by
  have hs : ((c * b) ^ (d - N))⁻¹ = (c * b) ^ ((N : ℤ) - d) := by
    rw [← zpow_natCast, ← zpow_neg]; congr 1; push_cast [Nat.cast_sub (by omega : N ≤ d)]; ring
  by_cases hnP : nP
  · have h1 := hng hnP
    have e1 : ((c * b) ^ (d - N))⁻¹ * b * a * (c * b) ^ d * b * a =
        Xx b c d ^ (e - 1) * (b * r₀ * b) * a * Xx b c d * b * a := by
      have : ((c * b) ^ (d - N))⁻¹ * b = Xx b c d ^ (e - 1) * (b * r₀ * b) := by
        rw [hs, S.bsk, S.Xpow, ← mul_assoc, ← zpow_add]; congr 2; rw [h1]; ring
      rw [this]
    have h3 := S.w_neg (e - 1)
    rw [← e1, show e - 1 - 2 = e - 3 by ring] at h3
    refine ⟨Zz a b c d ^ (e - 3), e - 3, Or.inl rfl, fun he => ?_⟩
    have n0 : neg 0 := (hneg _).2 hnP
    have n1 : neg 1 := (hneg _).2 hnP
    obtain ⟨p1, p2⟩ := vp_third I H I' xa xb xc E R hv₁ hin hout n0 he fun z hz => hoff z (Or.inr ⟨0, n0, by rw [hz, he]⟩)
    rw [zero_add] at p2
    obtain ⟨p3, p4⟩ := vp_exit I H I' xa xb xc E R hv₁ hin hout p2 fun z hz => hoff z (Or.inl (by rw [hz, p2]))
    obtain ⟨p5, -⟩ := vp_third I H I' xa xb xc E R hv₁ hin hout n1 p4 fun z hz => hoff z (Or.inr ⟨1, n1, by rw [hz, p4]⟩)
    rw [hi, hd] at p3 p5
    rw [hd] at p1
    have := (p1.trans p3).trans p5
    rw [← h3]
    simpa only [mul_assoc] using this
  · have h1 := hpos hnP
    have e1 : ((c * b) ^ (d - N))⁻¹ * b * a = Xx b c d ^ (-(e + 1)) * r₀ * a := by
      rw [hs, S.eq, S.Xpow, ← mul_assoc, ← zpow_add]; congr 3; rw [h1]; ring
    have h3 := S.w_pos (e + 1)
    rw [← e1] at h3
    refine ⟨Xx b c d ^ (-(e + 1)) * Zz a b c d ^ (e + 1), e + 1, Or.inr rfl, fun he => ?_⟩
    have p2 := he.trans (R.next 0 fun h => hnP ((hneg _).1 h)).symm
    rw [zero_add] at p2
    obtain ⟨p3, p4⟩ := vp_exit I H I' xa xb xc E R hv₁ hin hout p2 fun z hz => hoff z (Or.inl (by rw [hz, p2]))
    rw [hi, hd] at p3
    rw [← h3]
    simpa only [mul_assoc] using p3

/-- Around a corner of the hexagon. -/
lemma corner {v : G} (hg : (∀ l, (φ v : Q ⧸ D) ≠ g l) ∧ ∀ z, Cut (φ a) (φ b) (φ c) g i neg z → (z : Q ⧸ D) ≠ φ v)
    (hp : ∀ z : Q, (z : Q ⧸ D) = φ v → z ∈ hexagon (φ a) (φ b) u₀ → z = φ v ∨ z = φ v * φ b) :
    Rm a b c φ col₁ v (v * Xx b c d * b) := by
  have := vp_around I H I' xa xb xc E R hv₁ hin hout hg.1 hg.2 fun l hl hmem => by
    have e : φ (v * (c * b) ^ l * c) = φ v * (φ c * φ b) ^ l * φ c := by simp only [map_mul, map_pow]
    rcases hp _ (by rw [e, pc H, p_pow H]) hmem with h | h
    · rw [e] at h
      exact pow_ne_c xb xc (u := φ v) (v := φ v) rfl (j := 0) (l := l) (by rw [pow_zero, mul_one]; exact h.symm)
    · have h1 : φ v * (φ c * φ b) ^ (l + 1) = φ v := by
        have := congrArg (· * φ b) h
        beta_reduce at this
        rw [mul_assoc _ (φ b), H.b2, mul_one, e] at this
        rw [← this, pow_succ]
        nth_rewrite 2 [← this]
        simp only [mul_assoc]
      have h2 := mul_eq_left.1 h1
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)
      omega
  rwa [hd] at this

/-- **The new cycle.** -/
theorem merged_hol (one : Xx b c d ≠ 1) {N : ℕ} (h0 : 0 < N) (hi : ∀ l, i l + 1 = N) {e : ℤ} {nP : Prop} (hneg : ∀ l, neg l ↔ nP)
    (hpos : ¬ nP → k = N + d * e) (hng : nP → k = -N + d * e)
    {j : ℕ} (j0 : 0 < j) (hj : j < d - N) {y f : G} (hy : φ y = g 0) (hf : f = y * ((c * b) ^ (d - N))⁻¹ * (c * b) ^ j)
    (hu : u₀ = φ f)
    (g1 : (∀ l, (φ (f * a) : Q ⧸ D) ≠ g l) ∧ ∀ z, Cut (φ a) (φ b) (φ c) g i neg z → (z : Q ⧸ D) ≠ φ (f * a))
    (g2 : (∀ l, (φ (f * b * a) : Q ⧸ D) ≠ g l) ∧ ∀ z, Cut (φ a) (φ b) (φ c) g i neg z → (z : Q ⧸ D) ≠ φ (f * b * a))
    (hne : (φ (f * a) : Q ⧸ D) ≠ φ (f * b * a)) :
    ∃ n ∈ φ.ker, orderOf n = orderOf (Xx b c d) ∧ Rm a b c φ col₁ f (n * f) := by
  have fp : (φ f : Q ⧸ D) = g 0 := by
    have e1 : φ y = φ (y * ((c * b) ^ (d - N))⁻¹) * (φ c * φ b) ^ (d - N) := by
      rw [← map_mul φ c, ← map_pow, ← map_mul, inv_mul_cancel_right]
    have e2 : φ f = φ (y * ((c * b) ^ (d - N))⁻¹) * (φ c * φ b) ^ j := by
      rw [hf, ← map_mul φ c, ← map_pow, ← map_mul]
    rw [e2, p_pow H, ← hy, e1, p_pow H]
  have mem : ∀ z, z ∈ hexagon (φ a) (φ b) u₀ → (z = φ f ∨ z = φ f * φ b) ∨ (z = φ (f * a) ∨ z = φ (f * a) * φ b) ∨
      (z = φ (f * b * a) ∨ z = φ (f * b * a) * φ b) := fun z hz => by
    rw [hu] at hz
    simp only [map_mul]
    rcases mem_hexagon.1 hz with h | h | h | h | h | h <;> tauto
  have pt : ∀ {z v : Q}, z = v ∨ z = v * φ b → (z : Q ⧸ D) = v := by
    rintro z v (rfl | rfl); exacts [rfl, H.pb _]
  have hb0 : ∀ z : Q, (z : Q ⧸ D) = φ f → z ∈ hexagon (φ a) (φ b) u₀ → z = φ f ∨ z = φ f * φ b := fun z hz h => by
    rcases mem z h with h | h | h
    exacts [h, absurd ((pt h).symm.trans (hz.trans fp)) (g1.1 0), absurd ((pt h).symm.trans (hz.trans fp)) (g2.1 0)]
  have hb1 : ∀ z : Q, (z : Q ⧸ D) = φ (f * a) → z ∈ hexagon (φ a) (φ b) u₀ → z = φ (f * a) ∨ z = φ (f * a) * φ b := fun z hz h => by
    rcases mem z h with h | h | h
    exacts [absurd (hz.symm.trans ((pt h).trans fp)) (g1.1 0), h, absurd (hz.symm.trans (pt h)) hne]
  have hb2 : ∀ z : Q, (z : Q ⧸ D) = φ (f * b * a) → z ∈ hexagon (φ a) (φ b) u₀ → z = φ (f * b * a) ∨ z = φ (f * b * a) * φ b :=
    fun z hz h => by
    rcases mem z h with h | h | h
    exacts [absurd (hz.symm.trans ((pt h).trans fp)) (g2.1 0), absurd (hz.symm.trans (pt h)).symm hne, h]
  have hoff : ∀ z : Q, (((z : Q) : Q ⧸ D) = g 1 ∨ ∃ l, neg l ∧ ((z : Q) : Q ⧸ D) = nxt (φ a) (φ b) (φ c) g i l) →
      z ∉ hexagon (φ a) (φ b) u₀ := by
    intro z hz h
    rcases mem z h with h | h | h
    · rcases hz with hz | ⟨l, hl, hz⟩
      · exact pne H R 0 (((pt h).symm.trans hz).symm.trans fp |> fun h => by rw [zero_add]; exact h)
      · exact Cut.not_P H (Reflection.cv H xb xc E R) (Or.inr ⟨l, hl, rfl⟩) 0 (hz.symm.trans ((pt h).trans fp))
    · rcases hz with hz | ⟨l, hl, hz⟩
      · exact g1.1 1 ((pt h).symm.trans hz)
      · exact g1.2 _ (Or.inr ⟨l, hl, rfl⟩) (hz.symm.trans (pt h))
    · rcases hz with hz | ⟨l, hl, hz⟩
      · exact g2.1 1 ((pt h).symm.trans hz)
      · exact g2.2 _ (Or.inr ⟨l, hl, rfl⟩) (hz.symm.trans (pt h))
  obtain ⟨W, u, hW, hround⟩ := curve_round I H I' xa xb xc E R hv₁ hin hout S hk hd h0 (by omega) hi hneg hpos hng hoff hy
  obtain ⟨w, hw⟩ : ∃ w, w = y * ((c * b) ^ (d - N))⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hf hround
  obtain ⟨s1, s2, s3, s4⟩ := vp_split I H I' xa xb xc E R hv₁ hin hout (k := 0) (w := w) hy (by rw [hi, hd]; exact hw) (j := j) j0
    (by rw [hi, hd]; exact hj) (by
      intro z hz h
      rw [← hf]; exact hb0 z (by rw [hz, hy, fp]) h)
  rw [← hf] at s1 s2
  have s5 := hround s4
  -- the exponent
  have hyf : f = y * (c * b) ^ ((j : ℤ) - (d - N : ℕ)) := by
    rw [hf, hw, zpow_sub, zpow_natCast, zpow_natCast, mul_assoc]
    congr 1
    exact ((Commute.refl (c * b)).pow_pow (d - N) j).inv_left.eq
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = (j : ℤ) - (d - N : ℕ) := ⟨_, rfl⟩
  rw [← hm] at hyf
  obtain ⟨w1, w2⟩ := S.ordW one (-m) u hW
  rw [neg_neg] at w1 w2
  set W' := (c * b) ^ (-m) * W * (c * b) ^ m with hW'
  have hX : Xx b c d ∈ S.N := by simpa using S.XN 1
  have hZ : Zz a b c d ∈ S.N := by simpa using S.ZN 1
  have nc := S.normal.conj_mem
  have L : ∀ n ∈ S.N, ∀ x x' : G, Rm a b c φ col₁ x x' → Rm a b c φ col₁ (f * n * f⁻¹ * x) (f * n * f⁻¹ * x') := fun n hn x x' h =>
    reach_left (fun z => pull_left (MonoidHom.mem_ker.1 (by rw [hk]; exact nc n hn f)) z) h
  have hxm : ∀ z, z ∈ hexagon (φ a) (φ b) u₀ → ∀ v, φ v = z → Rm a b c φ col₁ v (v * a) := fun z hz v hv =>
    vp_a' I H I' xa xb xc E R hv₁ hin hout (by rw [hv]; exact hz)
  have hex : ∀ v, φ v = φ f ∨ φ v = φ f * φ b ∨ φ v = φ f * φ a * φ b → Rm a b c φ col₁ v (v * a) := fun v hv =>
    hxm _ (by rw [hu]; exact mem_hexagon.2 (by tauto)) v rfl
  have X1 : φ (Xx b c d) = 1 := (S.kN hk).2 hX
  have Z1 : φ (Zz a b c d) = 1 := (S.kN hk).2 hZ
  -- the two corners
  have c1 := corner I H I' xa xb xc E R hv₁ hin hout S hk hd g1 hb1
  have c2 := corner I H I' xa xb xc E R hv₁ hin hout S hk hd g2 hb2
  have aX1 : a * Xx b c d = Zz a b c d * a := by simpa using S.aX 1
  have bZ1 : b * Zz a b c d = (Xx b c d)⁻¹ * Zz a b c d * b := by have := S.bZ' 1; simpa [zpow_neg] using this
  have e1 : f * a * Xx b c d * b = f * Zz a b c d * a * b := by rw [mul_assoc f a, aX1]; simp only [mul_assoc]
  have e2 : f * b * a * Xx b c d * b = f * (Xx b c d)⁻¹ * Zz a b c d * (b * a * b) := by
    rw [mul_assoc _ a, aX1, ← mul_assoc, mul_assoc f b, bZ1]; simp only [mul_assoc]
  rw [e1] at c1
  rw [e2] at c2
  have bab : b * a * b * a = a * b := by rw [← S.braid, mul_assoc _ a a, S.a2, mul_one]
  have t1 := hex (f * b) (Or.inr (Or.inl (map_mul _ _ _)))
  have t2 : Rm a b c φ col₁ (f * (Xx b c d)⁻¹ * Zz a b c d * (b * a * b)) (f * (Xx b c d)⁻¹ * Zz a b c d * (a * b)) := by
    have := hex (f * (Xx b c d)⁻¹ * Zz a b c d * (a * b)) (Or.inr (Or.inr (by simp only [map_mul, map_inv, X1, Z1]; group)))
    have e3 : f * (Xx b c d)⁻¹ * Zz a b c d * (a * b) * a = f * (Xx b c d)⁻¹ * Zz a b c d * (b * a * b) := by
      rw [mul_assoc _ (a * b), S.braid]
    rw [e3] at this
    exact this.symm
  have t3 := L (Xx b c d)⁻¹ (S.N.inv_mem hX) _ _ c1
  have e4 : f * (Xx b c d)⁻¹ * f⁻¹ * (f * a) = f * (Xx b c d)⁻¹ * a := by group
  have e5 : f * (Xx b c d)⁻¹ * f⁻¹ * (f * Zz a b c d * a * b) = f * (Xx b c d)⁻¹ * Zz a b c d * (a * b) := by group
  rw [e4, e5] at t3
  have t4 := hex (f * (Xx b c d)⁻¹) (Or.inl (by simp only [map_mul, map_inv, X1]; group))
  have big : Rm a b c φ col₁ (f * b) (f * (Xx b c d)⁻¹) := ((t1.trans c2).trans t2).trans (t3.symm.trans t4.symm)
  have t5 := L W' w1 _ _ s1
  have e6 : f * W' * f⁻¹ * y = y * W := by rw [hW', hyf, zpow_neg]; group
  rw [e6, inv_mul_cancel_right] at t5
  have t6 : Rm a b c φ col₁ (f * (Xx b c d)⁻¹) (f * W') := (big.symm.trans (s2.symm.trans s3)).trans (s5.trans t5.symm)
  have t7 := L (Xx b c d) hX _ _ t6
  have e7 : f * Xx b c d * f⁻¹ * (f * (Xx b c d)⁻¹) = f := by group
  have e8 : f * Xx b c d * f⁻¹ * (f * W') = f * (Xx b c d * W') * f⁻¹ * f := by group
  rw [e7, e8] at t7
  refine ⟨f * (Xx b c d * W') * f⁻¹, by rw [hk]; exact nc _ (S.N.mul_mem hX w1) f, ?_, t7⟩
  rw [← w2]
  exact orderOf_injective (MulAut.conj f).toMonoidHom (MulAut.conj f).injective _

end

end ReflReduce
