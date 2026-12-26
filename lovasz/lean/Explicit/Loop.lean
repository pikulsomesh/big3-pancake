import Explicit.Tiling

/-! The loop `… τ⁻¹, 1, τ, τ², …`, `τ = abac`, in the group `Δ`: its points `τⁱD`, `τⁱaD`, which of
them share a triple or a face, and which elements commute with `τ`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Tiling

open Tits

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}

/-! ### The axis of `τ` -/

noncomputable def om (l m : ℕ) : ℝ := lam l + gam m
noncomputable def zet (l m : ℕ) : ℝ := om l m + √(om l m ^ 2 - 1)

lemma om_gt (hl : 4 ≤ l) (hm : 5 ≤ m) : 1 < om l m := by
  unfold om; linarith [gam_ge hm, (lam_ge hl).1]
lemma zet_gt (hl : 4 ≤ l) (hm : 5 ≤ m) : 1 < zet l m := by
  unfold zet; linarith [om_gt hl hm, Real.sqrt_nonneg (om l m ^ 2 - 1)]
lemma zet_eq (hl : 4 ≤ l) (hm : 5 ≤ m) : zet l m ^ 2 - 2 * om l m * zet l m + 1 = 0 := by
  have := Real.sq_sqrt (show 0 ≤ om l m ^ 2 - 1 by nlinarith [om_gt hl hm])
  unfold zet; linear_combination this
lemma zet_inv (hl : 4 ≤ l) (hm : 5 ≤ m) : zet l m + (zet l m)⁻¹ = 2 * om l m := by
  have h := zet_eq hl hm
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  field_simp; linarith
lemma gam_om (l m : ℕ) : gam m = om l m - lam l := by unfold om; ring

/-- the two null vectors on the axis -/
noncomputable def v1 (l m : ℕ) : V := ![1, 1, zet l m]
noncomputable def v2 (l m : ℕ) : V := ![1, 1, (zet l m)⁻¹]
/-- the root of `aba` -/
def sr : V := ![1, 1, 0]

lemma Bsr (v : V) : BB hl hm v sr = 1 / 2 * (v 0 + v 1) - om l m * v 2 := by
  rw [B3]; simp [sr, om]; ring
lemma Bv (v : V) (x : ℝ) : BB hl hm v ![1, 1, x] = BB hl hm v sr + x * BB hl hm v (e 2) := by
  rw [Bsr, Be2, B3]; simp [om]; ring

variable {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

local notation "a" => cs.simple 0
local notation "b" => cs.simple 1
local notation "c" => cs.simple 2

/-- `τ = abac` -/
def tau : W := a * b * a * c

lemma ρaba (v : V) : ρ cs (a * b * a) v = v - (2 * BB hl hm v sr) • sr := by
  rw [Bsr, ρ_mul, ρ_mul, ρa, ρb, ρa]
  ext i; fin_cases i <;> simp [sr, om] <;> ring

lemma B_tau (X Y : V) : BB hl hm (ρ cs (tau cs) X) Y = BB hl hm X Y -
    2 * BB hl hm X (e 2) * BB hl hm Y (e 2) -
    2 * (BB hl hm X sr + 2 * om l m * BB hl hm X (e 2)) * BB hl hm Y sr := by
  have h1 : ρ cs c X = X - (2 * BB hl hm X (e 2)) • e 2 := by rw [ρ_simple, σ_apply]
  have h2 : BB hl hm (e 2) sr = - om l m := by rw [Bsr]; simp [e]
  rw [tau, ρ_mul, ρaba, h1]
  simp only [BB] at *
  simp only [B_sub, B_smul, h2, B_symm (e 2) Y, B_symm sr Y]; ring

/-- pairings with the null vectors -/
noncomputable def p1 (hl : 4 ≤ l) (hm : 5 ≤ m) (X : V) : ℝ := -BB hl hm X (v1 l m)
noncomputable def p2 (hl : 4 ≤ l) (hm : 5 ≤ m) (X : V) : ℝ := -BB hl hm X (v2 l m)

lemma tau_v1 : ρ cs (tau cs) (v1 l m) = (zet l m ^ 2)⁻¹ • v1 l m := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have h := zet_eq hl hm
  have hc : ρ cs c (v1 l m) = v2 l m := by
    rw [ρc, v1, v2, gam_om l m]
    ext i; fin_cases i <;> simp
    field_simp; linarith
  rw [tau, ρ_mul, hc, ρaba, Bsr]
  ext i; fin_cases i <;> simp [sr, v1, v2] <;> field_simp <;> linarith

lemma tau_v2 : ρ cs (tau cs) (v2 l m) = (zet l m ^ 2) • v2 l m := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have h := zet_eq hl hm
  have hc : ρ cs c (v2 l m) = v1 l m := by
    rw [ρc, v1, v2, gam_om l m]
    ext i; fin_cases i <;> simp
    field_simp; linarith
  rw [tau, ρ_mul, hc, ρaba, Bsr]
  ext i; fin_cases i <;> simp [sr, v1, v2] <;> field_simp <;> linarith

lemma p1_tau (X : V) : p1 hl hm (ρ cs (tau cs) X) = zet l m ^ 2 * p1 hl hm X := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have h := B_ρ cs (tau cs) X (v1 l m)
  rw [tau_v1, B_smul'] at h
  simp only [p1, BB]; rw [← h]; field_simp

lemma p2_tau (X : V) : p2 hl hm (ρ cs (tau cs) X) = (zet l m ^ 2)⁻¹ * p2 hl hm X := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have h := B_ρ cs (tau cs) X (v2 l m)
  rw [tau_v2, B_smul'] at h
  simp only [p2, BB]; rw [← h]; field_simp

noncomputable def eta (l m : ℕ) : ℝ := om l m ^ 2 - 1
lemma eta_pos (hl : 4 ≤ l) (hm : 5 ≤ m) : 0 < eta l m := by unfold eta; nlinarith [om_gt hl hm]
lemma eta_eq (hl : 4 ≤ l) (hm : 5 ≤ m) : 4 * eta l m = zet l m ^ 2 + (zet l m ^ 2)⁻¹ - 2 := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have h := zet_inv hl hm
  have : 4 * eta l m = (zet l m + (zet l m)⁻¹) ^ 2 - 4 := by rw [h, eta]; ring
  rw [this]; field_simp; ring

/-- the part of the form that `τ` does not see -/
noncomputable def rst (hl : 4 ≤ l) (hm : 5 ≤ m) (X Y : V) : ℝ :=
  BB hl hm X Y + (p1 hl hm X * p2 hl hm Y + p2 hl hm X * p1 hl hm Y) / (2 * eta l m)

lemma rst_tau (X Y : V) : rst hl hm (ρ cs (tau cs) X) Y = rst hl hm X Y := by
  unfold rst
  rw [p1_tau, p2_tau, B_tau]
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have hz := zet_gt hl hm
  have h1 : zet l m ^ 2 - 1 ≠ 0 := by nlinarith
  have h := zet_inv hl hm
  have ho : om l m = (zet l m + (zet l m)⁻¹) / 2 := by linarith
  have he : eta l m = (zet l m ^ 2 + (zet l m ^ 2)⁻¹ - 2) / 4 := by linarith [eta_eq hl hm]
  have he' : eta l m = (zet l m ^ 2 - 1) ^ 2 / (4 * zet l m ^ 2) := by rw [he]; field_simp; ring
  simp only [p1, p2, v1, v2, Bv]
  rw [he', ho]
  field_simp
  ring

lemma zp {f : V → ℝ} {z : ℝ} (hz : z ≠ 0) (h : ∀ X, f (ρ cs (tau cs) X) = z * f X) (n : ℤ) (X : V) :
    f (ρ cs (tau cs ^ n) X) = z ^ n * f X := by
  induction n using Int.induction_on with
  | zero => simp [ρ_one]
  | succ n ih => rw [add_comm, zpow_add, zpow_one, ρ_mul, h, ih, zpow_add₀ hz, zpow_one]; ring
  | pred n ih =>
    have := h (ρ cs (tau cs ^ (-(n : ℤ) - 1)) X)
    rw [← ρ_mul, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -n by ring, ih] at this
    rw [zpow_sub₀ hz, zpow_one, div_mul_eq_mul_div, this]; field_simp

/-! ### The points of the loop -/

/-- An element of the loop with its position: `τⁿ` at `2n`, `τⁿa` at `2n + 1`. -/
def OnLoop (z : W) (i : ℤ) : Prop :=
  (∃ n : ℤ, z = tau cs ^ n ∧ i = 2 * n) ∨ ∃ n : ℤ, z = tau cs ^ n * a ∧ i = 2 * n + 1

lemma p_q : p1 hl hm (q l m) = kap l m ∧ p2 hl hm (q l m) = kap l m := by
  constructor <;> simp [p1, p2, Bq, v1, v2]

lemma p_aq : p1 hl hm (ρ cs a (q l m)) = 2 * kap l m * lam l * zet l m ∧
    p2 hl hm (ρ cs a (q l m)) = 2 * kap l m * lam l * (zet l m)⁻¹ := by
  have h : ∀ x, BB hl hm (e 0) ![1, 1, x] = 1 / 2 - lam l * x := fun x => by
    rw [show BB hl hm _ _ = _ from B_symm _ _, show B _ _ _ = _ from Be0 _]; simp; ring
  have h' : ∀ x, BB hl hm (q l m) ![1, 1, x] = -kap l m := fun x => by rw [Bq]; simp
  constructor
  · rw [aq, p1, v1, BB, B_add, B_smul]
    simp only [BB] at h h'; rw [h, h']; ring
  · rw [aq, p2, v2, BB, B_add, B_smul]
    simp only [BB] at h h'; rw [h, h']; ring

/-- The coordinates of the points of the loop along the axis. -/
lemma loop_p {z : W} {i : ℤ} (h : OnLoop cs z i) : ∃ k > 0,
    p1 hl hm (ρ cs z (q l m)) = k * zet l m ^ i ∧ p2 hl hm (ρ cs z (q l m)) = k * zet l m ^ (-i) ∧
    (∀ s : ℤ, (s = 1 ∨ s = -1) → ∃ z', p1 hl hm (ρ cs z' (q l m)) = k * zet l m ^ (i + 2 * s) ∧
      p2 hl hm (ρ cs z' (q l m)) = k * zet l m ^ (-(i + 2 * s)) ∧
      ∀ Y, rst hl hm (ρ cs z' (q l m)) Y = rst hl hm (ρ cs z (q l m)) Y) := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have hk := kap_pos hl hm
  have hL := (lam_ge hl).1
  have e1 := zp cs (f := p1 hl hm) (pow_ne_zero 2 h0) (p1_tau cs)
  have e2 := zp cs (f := p2 hl hm) (inv_ne_zero (pow_ne_zero 2 h0)) (p2_tau cs)
  have e3 : ∀ Y n X, rst hl hm (ρ cs (tau cs ^ (n : ℤ)) X) Y = rst hl hm X Y := fun Y n X => by
    have := zp cs (f := fun X => rst hl hm X Y) one_ne_zero (fun X => by rw [rst_tau, one_mul]) n X
    simpa using this
  have z1 : ∀ n : ℤ, (zet l m ^ 2) ^ n = zet l m ^ (2 * n) := fun n => by
    rw [zpow_mul]; norm_cast
  have z2 : ∀ n : ℤ, ((zet l m ^ 2)⁻¹) ^ n = zet l m ^ (-(2 * n)) := fun n => by
    rw [inv_zpow, z1, zpow_neg]
  rcases h with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · refine ⟨kap l m, hk, ?_, ?_, fun s hs => ⟨tau cs ^ (n + s), ?_, ?_, fun Y => ?_⟩⟩
    · rw [e1, p_q.1, z1]; ring
    · rw [e2, p_q.2, z2]; ring
    · rw [e1, p_q.1, z1, mul_add]; ring
    · rw [e2, p_q.2, z2, mul_add]; ring
    · rw [e3, e3]
  · refine ⟨2 * kap l m * lam l, by positivity, ?_, ?_, fun s hs => ⟨tau cs ^ (n + s) * a, ?_, ?_, fun Y => ?_⟩⟩
    · rw [ρ_mul, e1, (p_aq cs).1, z1, zpow_add₀ h0, zpow_one]; ring
    · rw [ρ_mul, e2, (p_aq cs).2, z2, neg_add, zpow_add₀ h0, zpow_neg_one]; ring
    · rw [ρ_mul, e1, (p_aq cs).1, z1, show 2 * n + 1 + 2 * s = 2 * (n + s) + 1 by ring, zpow_add₀ h0,
        zpow_one]; ring
    · rw [ρ_mul, e2, (p_aq cs).2, z2, show -(2 * n + 1 + 2 * s) = -(2 * (n + s)) + -1 by ring,
        zpow_add₀ h0, zpow_neg_one]; ring
    · rw [ρ_mul, e3, ρ_mul, e3]

/-- a vertex of the chamber inside the cone -/
structure Vert (hl : 4 ≤ l) (hm : 5 ≤ m) (r : V) : Prop where
  ch : Ch (triM l m hl hm) r
  neg : BB hl hm r r < 0
  pos : 0 < r 0

/-- the point `gD` lies on the triple or face with centre `ρ h r` -/
def OnC (r : V) (g h : W) : Prop := BB hl hm (ρ cs g (q l m)) (ρ cs h r) = BB hl hm (q l m) r

lemma onC_of {S : Set (Fin 3)} {r : V} (hr : ∀ i ∈ S, B (triM l m hl hm) r (e i) = 0) {g h d x : W}
    (hd : d ∈ D cs) (hx : x ∈ Subgroup.closure (cs.simple '' S)) (he : h * x = g * d) :
    OnC cs r g h := by
  have h1 : ρ cs h r = ρ cs (g * d) r := by rw [← he, ρ_mul, simple_fix cs hr hx]
  rw [OnC, h1, ρ_mul, BB, B_ρ, B_symm, B_ρ_left, D_fix cs (inv_mem hd), B_symm]

variable {r : V}

lemma cen_pos (hr : Vert hl hm r) (h : W) : 0 < p1 hl hm (ρ cs h r) ∧ 0 < p2 hl hm (ρ cs h r) := by
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have hz := zet_inv hl hm
  have n1 : BB hl hm (ρ cs h r) (ρ cs h r) < 0 := by rw [BB, B_ρ]; exact hr.neg
  have n2 : 0 < ρ cs h r 0 := lt_of_lt_of_le hr.pos (up cs hr.ch h 0)
  have c1 : BB hl hm (v1 l m) (v1 l m) = 0 := by
    conv_lhs => rw [show BB hl hm (v1 l m) (v1 l m) = _ from Bv _ _, Bsr, Be2]
    simp [v1, gam_om l m]; linarith [zet_eq hl hm]
  have c2 : BB hl hm (v2 l m) (v2 l m) = 0 := by
    conv_lhs => rw [show BB hl hm (v2 l m) (v2 l m) = _ from Bv _ _, Bsr, Be2]
    simp [v2, gam_om l m]; field_simp; linarith [zet_eq hl hm]
  have k1 := cone c1.le (by simp [v1]) n1 n2
  have k2 := cone c2.le (by simp [v2]) n1 n2
  rw [show BB hl hm _ _ = _ from B_symm _ _] at k1 k2
  exact ⟨neg_pos.2 k1, neg_pos.2 k2⟩

/-- Where the centre of a triple or face at a point of the loop lies along the axis. -/
lemma loc (hr : Vert hl hm r) {z h : W} {i : ℤ} (hz : OnLoop cs z i) (hc : OnC cs r z h) :
    zet l m ^ (2 * i - 2) * p2 hl hm (ρ cs h r) ≤ p1 hl hm (ρ cs h r) ∧
    p1 hl hm (ρ cs h r) ≤ zet l m ^ (2 * i + 2) * p2 hl hm (ρ cs h r) := by
  have h1 := zet_gt hl hm
  have h0 : zet l m ≠ 0 := by linarith
  have hp : 0 < zet l m := by linarith
  obtain ⟨k, hk, e1, e2, hs⟩ := loop_p cs hz
  obtain ⟨r1, r2⟩ := cen_pos cs hr h
  set R := ρ cs h r with hR
  have he := eta_pos hl hm
  have key : ∀ s : ℤ, (s = 1 ∨ s = -1) →
      zet l m ^ i * p2 hl hm R + zet l m ^ (-i) * p1 hl hm R ≤
      zet l m ^ (i + 2 * s) * p2 hl hm R + zet l m ^ (-(i + 2 * s)) * p1 hl hm R := by
    intro s hs'
    obtain ⟨z', f1, f2, f3⟩ := hs s hs'
    have hle : BB hl hm (ρ cs z' (q l m)) R ≤ BB hl hm (ρ cs z (q l m)) R := by
      rw [show BB hl hm (ρ cs z (q l m)) R = _ from hc, hR, BB, B_ρ_left, ← ρ_mul]
      exact B_up cs hr.ch Ch_q _
    have h3 := f3 R
    unfold rst at h3
    rw [f1, f2, e1, e2] at h3
    have : (k * zet l m ^ i * p2 hl hm R + k * zet l m ^ (-i) * p1 hl hm R) / (2 * eta l m) ≤
        (k * zet l m ^ (i + 2 * s) * p2 hl hm R + k * zet l m ^ (-(i + 2 * s)) * p1 hl hm R) / (2 * eta l m) := by
      linarith
    rw [div_le_div_iff_of_pos_right (by positivity)] at this
    refine le_of_mul_le_mul_left ?_ hk
    linarith
  have z2 : zet l m ^ (2 : ℤ) = zet l m ^ 2 := by norm_cast
  have hzi : 0 < zet l m ^ i := zpow_pos hp _
  have hi : zet l m ^ (-i) = (zet l m ^ i)⁻¹ := zpow_neg _ _
  have hii : zet l m ^ (2 * i) = zet l m ^ i * zet l m ^ i := by rw [two_mul, zpow_add₀ h0]
  have z3 : 0 < zet l m ^ 2 - 1 := by nlinarith
  constructor
  · have := key (-1) (Or.inr rfl)
    rw [show i + 2 * (-1) = i + -2 by ring, neg_add, zpow_add₀ h0, zpow_add₀ h0 (-i),
      neg_neg, zpow_neg, zpow_neg, z2, ← sub_nonneg] at this
    rw [zpow_sub₀ h0, hii, z2, ← sub_nonneg]
    refine (mul_nonneg_iff_of_pos_left
      (show 0 < (zet l m ^ 2 - 1) * (zet l m ^ i)⁻¹ by positivity)).1 (this.trans_eq ?_)
    field_simp; ring
  · have := key 1 (Or.inl rfl)
    rw [show i + 2 * 1 = i + 2 by ring, neg_add, zpow_add₀ h0, zpow_add₀ h0 (-i),
      zpow_neg, zpow_neg, z2, ← sub_nonneg] at this
    rw [zpow_add₀ h0, hii, z2, ← sub_nonneg]
    refine (mul_nonneg_iff_of_pos_left
      (show 0 < (zet l m ^ 2 - 1) * (zet l m ^ i * zet l m ^ 2)⁻¹ by positivity)).1 (this.trans_eq ?_)
    field_simp; ring

/-- Two points of the loop on one triple or face are close to each other on the loop. -/
lemma near (hr : Vert hl hm r) {z z' h : W} {i j : ℤ} (hz : OnLoop cs z i) (hz' : OnLoop cs z' j)
    (hc : OnC cs r z h) (hc' : OnC cs r z' h) :
    i ≤ j + 2 ∧ (i = j + 2 → p1 hl hm (ρ cs h r) = zet l m ^ (2 * j + 2) * p2 hl hm (ρ cs h r)) := by
  obtain ⟨_, r2⟩ := cen_pos cs hr h
  have h1 := (loc cs hr hz hc).1
  have h2 := (loc cs hr hz' hc').2
  constructor
  · have := le_of_mul_le_mul_right (h1.trans h2) r2
    have := (zpow_le_zpow_iff_right₀ (zet_gt hl hm)).1 this
    omega
  · rintro rfl
    rw [show 2 * (j + 2) - 2 = 2 * j + 2 by ring] at h1
    exact le_antisymm h2 h1

end Tiling
