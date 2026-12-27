import OrderFive.Checked.PowerE
import OrderFive.Checked.PowerF
import OrderFive.Exclude
import HardCase.LoopConnected

/-! If `p = abcbacabca` is a power of `t = abac`, then the points outside the loop are connected
(section 9b of `lovasz/order5/ORDER5.md`). -/

namespace OrderFive

universe u

open HardCase OrderSix

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "T0" => Subgroup.zpowers (turn a b c)

section
variable (O : Ok a b c 5 5) (hp : Holds a b c 14)
include O hp

lemma rel_far {i e : ℕ} {n : ℤ} (h : ev a b c (farW i e) = turn a b c ^ n) : ∀ v ∈ relW i e, ev a b c v = 1 := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact invRel_spec O.I hp.choose_spec v hv
  · exact invRel_spec O.I h v hv

lemma far {i e : ℕ} (hi : i < 2) (he : e < 10) (n : ℤ) : ev a b c (farW i e) ≠ turn a b c ^ n := by
  intro h
  have h := rel_far O hp h
  interval_cases i <;> interval_cases e
  exacts [far0_0 O h, far0_1 O h, far0_2 O h, far0_3 O h, far0_4 O h, far0_5 O h, far0_6 O h, far0_7 O h, far0_8 O h, far0_9 O h,
    far1_0 O h, far1_1 O h, far1_2 O h, far1_3 O h, far1_4 O h, far1_5 O h, far1_6 O h, far1_7 O h, far1_8 O h, far1_9 O h]

/-- the two points of the path from `abcbcaD` to the `xᵢ` are not on the loop -/
lemma far_not {Z : Finset (G ⧸ 𝔻)} (H : FlatX a b c χ 𝔻 Z) (X : Odd3 χ a b c) {i : ℕ} (hi : i < 2) :
    ((ev a b c (uW i) : G) : G ⧸ 𝔻) ∉ Z := by
  intro h
  have hχu : χ (ev a b c (uW i)) = -1 := by
    interval_cases i <;> simp [uW, ev_cons, X.xa, X.xb, X.xc]
  have hχt : ∀ n : ℤ, χ (turn a b c ^ n) = 1 := fun n => by
    rw [map_zpow, show χ (turn a b c) = 1 by simp [turn, X.xa, X.xb, X.xc], one_zpow]
  obtain ⟨τ, hτ, h⟩ := (H.mz _).1 h
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left O.I.a2
  rcases h with h | h
  · obtain ⟨e, he, h1⟩ := D_ex O (inv_mem h)
    have h2 : ev a b c (uW i) * ev a b c (dw e) = turn a b c ^ n := by rw [h1]; group
    have h3 : e % 2 = 1 := by
      have := congrArg χ h2
      rw [map_mul, hχu, X.dw, hχt] at this
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [Even.neg_one_pow (Nat.even_iff.2 h)] at this; exact absurd this (by decide)
      · exact h
    refine far O hp hi he n ?_
    rw [farW, ev_append, ev_append, ← mul_assoc, h2, show Nat.mod e 2 = 1 from h3]
    simp
  · obtain ⟨e, he, h1⟩ := D_ex O (inv_mem h)
    have h2 : ev a b c (uW i) * ev a b c (dw e) * a = turn a b c ^ n := by rw [h1, mul_inv_rev, ia]; simp [mul_assoc, O.I.a2]
    have h3 : e % 2 = 0 := by
      have := congrArg χ h2
      rw [map_mul, map_mul, hχu, X.dw, hχt, X.xa] at this
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · exact h
      · rw [Odd.neg_one_pow (Nat.odd_iff.2 h)] at this; exact absurd this (by decide)
    refine far O hp hi he n ?_
    rw [farW, ev_append, ev_append, ← mul_assoc, show Nat.mod e 2 = 0 from h3]
    simpa [ev_cons] using h2

variable [Finite G]

/-- **The points outside the loop are connected.** -/
theorem connected {Z : Finset (G ⧸ 𝔻)} (H : FlatX a b c χ 𝔻 Z) (X : Odd3 χ a b c) {p : G ⧸ 𝔻} (h : p ∉ Z) :
    HardCase.Rel a b 𝔻 Z (FlatX.ox a b c 𝔻) p := by
  classical
  have I := O.I
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have hl : 3 ≤ orderOf (a * c) := by rw [O.hl]; norm_num
  have hm : 3 ≤ orderOf (b * c) := by rw [O.hm]; norm_num
  have mb := H.bD
  have mc := H.cD
  have hR := invRel_spec I hp.choose_spec
  -- `D` by numbers
  have hD : ∀ {i}, i < 10 → i ≠ 0 → i ≠ 1 → ev a b c (dw i) ≠ 1 ∧ ev a b c (dw i) ≠ b := by
    intro i hi h0 h1
    refine ⟨D_ne O h0 hi, fun h => h1 (D_inj O hi (by norm_num) (h.trans ?_))⟩
    simp [dw, ev_cons]
  -- exits of `y₀`
  have nr : ∀ {i}, i < 10 → i ≠ 0 → i ≠ 1 → ¬ FlatX.Ring a b c (a * ev a b c (dw i)) := by
    intro i hi h0 h1 h
    have := H.ring_y (Subgroup.one_mem _) (dw_mem O i) (by rwa [one_mul])
    exact this.elim (hD hi h0 h1).1 (hD hi h0 h1).2
  have hy0 : ((a : G) : G ⧸ 𝔻) ∈ Z := by simpa using H.onZ_y (Subgroup.one_mem _)
  have on : ∀ i, ((a * ev a b c (dw i) : G) : G ⧸ 𝔻) ∈ Z := fun i => by
    rw [QuotientGroup.mk_mul_of_mem _ (dw_mem O i)]; exact hy0
  have out : ∀ {i}, i < 10 → i ≠ 0 → i ≠ 1 → ((a * ev a b c (dw i) * a : G) : G ⧸ 𝔻) ∉ Z :=
    fun hi h0 h1 => H.off (on _) (nr hi h0 h1)
  -- exits of the `xᵢ`
  have fx : ∀ {τ : G}, τ ∈ T0 → ∀ {i}, i < 10 → 2 ≤ i → i ≠ 8 → i ≠ 9 →
      HardCase.Rel a b 𝔻 Z (FlatX.ox a b c 𝔻) (τ * ev a b c (dw i) * a : G) := by
    intro τ hτ i hi h2 h8 h9
    refine H.from_x hl hm hτ (by rw [inv_mul_cancel_left]; exact dw_mem O i) fun h => ?_
    have e9 : ev a b c (dw 9) = c := by
      have h5 : (b * c) ^ 5 = 1 := by rw [← O.hm]; exact pow_orderOf_eq_one _
      rw [ev_dw]; simp only [Nat.reduceDiv, Nat.reduceMod, pow_one]
      have : (b * c) ^ 4 = c * b := by
        rw [← mul_left_inj (b * c), ← pow_succ, h5]
        simp only [mul_assoc]; rw [← mul_assoc b b, I.b2, one_mul, I.c2]
      rw [this, mul_assoc, I.b2, mul_one]
    have e8 : ev a b c (dw 8) = c * b := by
      have : ev a b c (dw 9) = ev a b c (dw 8) * b := by rw [ev_dw, ev_dw]; simp
      rw [this] at e9; rw [← mul_left_inj b, mul_assoc, I.b2, mul_one]; exact e9
    rcases H.ring_x hτ (dw_mem O i) h with h | h | h | h
    · exact (hD hi (by omega) (by omega)).1 h
    · exact (hD hi (by omega) (by omega)).2 h
    · exact h9 (D_inj O hi (by norm_num) (h.trans e9.symm))
    · exact h8 (D_inj O hi (by norm_num) (h.trans e8.symm))
  -- two neighbours of one point with a common hexagon
  have step : ∀ {g d : G} {p q : G ⧸ 𝔻}, d ∈ 𝔻 → ((g : G) : G ⧸ 𝔻) = p → ((g * d * a : G) : G ⧸ 𝔻) = q → p ∉ Z → q ∉ Z →
      HardCase.Rel a b 𝔻 Z p q := by
    rintro g d p q hd rfl rfl h1 h2
    refine HardCase.Rel.of_tri (g := g * d) h1 h2 ?_ (by simp [tri])
    rw [← QuotientGroup.mk_mul_of_mem g hd]; simp [tri]
  have mk : ∀ (g : G) {d : G}, d ∈ 𝔻 → ((g * d : G) : G ⧸ 𝔻) = g := fun g d hd => QuotientGroup.mk_mul_of_mem g hd
  have mw : ∀ i, ev a b c (dw i) ∈ 𝔻 := dw_mem O
  have h5 : ∀ x : G, b * (c * (b * (c * (b * (c * (b * (c * (b * (c * x))))))))) = x := fun x => by
    have h5 : (b * c) ^ 5 = 1 := by rw [← O.hm]; exact pow_orderOf_eq_one _
    simp only [pow_succ, pow_zero, one_mul, mul_assoc] at h5
    calc _ = (b * (c * (b * (c * (b * (c * (b * (c * (b * c))))))))) * x := by simp only [mul_assoc]
      _ = x := by rw [h5, one_mul]
  have a2 : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, I.a2, one_mul]
  have b2 : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, I.b2, one_mul]
  have c2 : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
  have md : ∀ w : List ℕ, (∀ g ∈ w, g = 1 ∨ g = 2) → ev a b c w ∈ 𝔻 := by
    intro w hw
    induction w with
    | nil => exact one_mem _
    | cons g w ih =>
      rw [ev_cons]
      refine mul_mem ?_ (ih fun g hg => hw g (by simp [hg]))
      rcases hw g (by simp) with rfl | rfl
      exacts [mb, mc]
  -- the exit `bc`
  have r2 : HardCase.Rel a b 𝔻 Z (FlatX.ox a b c 𝔻) (a * ev a b c (dw 2) * a : G) := by
    have hq := q1 O hR
    have hτ : ev a b c [0, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 2, 1, 2] ∈ T0 := by
      obtain ⟨n, hn⟩ := hp
      rw [q1W, ev_append, hn] at hq
      rw [eq_inv_of_mul_eq_one_left hq]
      exact inv_mem (Subgroup.zpow_mem_zpowers _ n)
    have h1 := fx hτ (i := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h1.trans (step (d := ev a b c [2, 1, 2, 1, 2, 1, 2]) (md _ (by simp)) rfl ?_ (out (by norm_num) (by norm_num) (by norm_num)) h1.2.1).symm
    rw [← mk _ mc]
    congr 1
    simp [ev_dw, ev_cons, pow_succ, mul_assoc, h5, I.a2]
  -- the exit `bcbc`
  have r4 : HardCase.Rel a b 𝔻 Z (FlatX.ox a b c 𝔻) (a * ev a b c (dw 4) * a : G) := by
    have hq := q2 O hR
    rw [q2W, ev_append, ev_tw] at hq
    have hτ := eq_inv_of_mul_eq_one_left hq ▸ inv_mem (Subgroup.mem_zpowers (turn a b c))
    have h1 := fx hτ (i := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have n0 := far_not O hp H X (i := 0) (by norm_num)
    have n1 := far_not O hp H X (i := 1) (by norm_num)
    have s1 := step (g := a * ev a b c (dw 4) * a) (d := ev a b c [2, 1, 2, 1, 2, 1]) (md _ (by simp)) rfl
      (by congr 1; simp [ev_dw, uW, ev_cons, pow_succ, mul_assoc]) (out (by norm_num) (by norm_num) (by norm_num)) n0
    have s2 := step (g := ev a b c (uW 0)) (d := ev a b c [2, 1, 2, 1, 2]) (md _ (by simp)) rfl
      (by congr 1; simp [uW, ev_cons, mul_assoc]) n0 n1
    refine h1.trans (s1.trans (s2.trans (step (d := ev a b c [2, 1]) (md _ (by simp)) rfl ?_ n1 h1.2.1))).symm
    rw [← mk _ (md [2, 1, 2, 1, 2, 1, 2, 1] (by simp))]
    congr 1
    simp [uW, ev_dw, ev_cons, pow_succ, mul_assoc, I.a2, a2, b2, c2]
  -- the symmetry `aba`
  have sym : ∀ {i j}, b * ev a b c (dw i) = ev a b c (dw j) → HardCase.Rel a b 𝔻 Z (FlatX.ox a b c 𝔻) (a * ev a b c (dw i) * a : G) →
      HardCase.Rel a b 𝔻 Z (FlatX.ox a b c 𝔻) (a * ev a b c (dw j) * a : G) := by
    intro i j e h
    have h2 := FlatX.rel_smul_of (x := a * b * a) (fun _ => H.s_mem) h
    rw [FlatX.ox, HardCase.Pts.smul_mk, HardCase.Pts.smul_mk] at h2
    have h3 := fx (FlatX.tT (a := a) (b := b) (c := c)) (i := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e1 : turn a b c * ev a b c (dw 7) * a = a * b * a * (1 * (b * c) * a) := by
      have := congrArg (b * ·) (h5 (c * a))
      simp only [c2, b2] at this
      simp [ev_dw, turn, pow_succ, mul_assoc, this]
    have e2 : a * b * a * (a * ev a b c (dw i) * a) = a * ev a b c (dw j) * a := by
      rw [← e]; simp only [mul_assoc, a2]
    rw [e1] at h3
    rw [e2] at h2
    exact h3.trans h2
  have r9 := sym (i := 2) (j := 9) (by
    have := h5 c
    simp only [mul_assoc, I.c2, mul_one] at this
    simp [ev_dw, pow_succ, mul_assoc, b2, this]) r2
  have r7 := sym (i := 4) (j := 7) (by
    have := h5 (c * (b * c))
    simp only [c2, b2, I.c2, mul_one] at this
    simp [ev_dw, pow_succ, mul_assoc, this, b2]) r4
  have next : ∀ {i}, i % 2 = 0 → 2 ≤ i → i < 10 →
      HardCase.Rel a b 𝔻 Z (a * ev a b c (dw i) * a : G) (a * ev a b c (dw (i + 1)) * a : G) := by
    intro i h0 h2 hi
    have := H.stepB (on i) (nr hi (by omega) (by omega))
    have e : a * ev a b c (dw i) * b * a = a * ev a b c (dw (i + 1)) * a := by
      rw [ev_dw, ev_dw, h0, show (i + 1) / 2 = i / 2 by omega, show (i + 1) % 2 = 1 by omega]; simp [mul_assoc]
    rwa [e] at this
  refine H.one_comp hl hm (fun δ hδ h1 hb => ?_) h
  obtain ⟨i, hi, rfl⟩ := D_ex O hδ
  interval_cases i
  · exact absurd (by simp [ev_dw]) h1
  · exact absurd (by simp [ev_dw]) hb
  · exact r2
  · exact r2.trans (next (by norm_num) (by norm_num) (by norm_num))
  · exact r4
  · exact r4.trans (next (by norm_num) (by norm_num) (by norm_num))
  · exact r7.trans (next (i := 6) (by norm_num) (by norm_num) (by norm_num)).symm
  · exact r7
  · exact r9.trans (next (i := 8) (by norm_num) (by norm_num) (by norm_num)).symm
  · exact r9

end

end OrderFive

#print axioms OrderFive.connected
