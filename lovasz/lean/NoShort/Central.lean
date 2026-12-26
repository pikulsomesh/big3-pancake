import NoShort.Tits
import NoShort.Tri

/-! The elements of the triangle group that commute with `abac`.

`central`: an element of even length that commutes with `τ = abac` is a power of `τ`. The proof
looks at the plane spanned by the roots `γ` of `c` and `β = a γ' ` of `aba`. Such an element
preserves the plane, and Tits' theorem forces it to come from the dihedral group `⟨aba, c⟩`. -/

open Real

namespace NoShort

section
variable {m l : ℕ} (d : Data m l) (hm : 3 ≤ m) (hl : 4 ≤ l)

local notation "a'" => ta m l
local notation "b'" => tb m l
local notation "c'" => tc m l

lemma R_add (n v w : W) : R n (v + w) = R n v + R n w := by
  ext <;> simp [R, B] <;> ring
lemma R_smul (n : W) (r : ℝ) (v : W) : R n (r • v) = r • R n v := by
  ext <;> simp [R, B] <;> ring

/-- A property of the generators that passes to products holds for the group. -/
lemma tri_induction {P : Tri m l → Prop} (ha : P a') (hb : P b') (hc : P c') (h1 : P 1)
    (hmul : ∀ x y, P x → P y → P (x * y)) (g : Tri m l) : P g := by
  have hg : g ∈ Subgroup.closure {a', b', c'} := by rw [tgen]; trivial
  have hs : ∀ s ∈ ({a', b', c'} : Set (Tri m l)), s⁻¹ = s ∧ P s := by
    rintro s (rfl | rfl | rfl)
    exacts [⟨inv_eq_of_mul_eq_one_left ta2, ha⟩, ⟨inv_eq_of_mul_eq_one_left tb2, hb⟩,
      ⟨inv_eq_of_mul_eq_one_left tc2, hc⟩]
  induction hg using Subgroup.closure_induction_right with
  | one => exact h1
  | mul_right x _ s h ih => exact hmul _ _ ih (hs s h).2
  | mul_inv_cancel x _ s h ih => exact hmul _ _ ih (by rw [(hs s h).1]; exact (hs s h).2)

lemma rho_lin (g : Tri m l) : (∀ v w, rho d hm hl g (v + w) = rho d hm hl g v + rho d hm hl g w) ∧
    ∀ (r : ℝ) v, rho d hm hl g (r • v) = r • rho d hm hl g v := by
  induction g using tri_induction with
  | ha => rw [rho_a]; exact ⟨R_add _, R_smul _⟩
  | hb => rw [rho_b]; exact ⟨R_add _, R_smul _⟩
  | hc => rw [rho_c]; exact ⟨R_add _, R_smul _⟩
  | h1 => simp
  | hmul x y hx hy =>
    rw [map_mul]
    exact ⟨fun v w => by simp only [Equiv.Perm.mul_apply]; rw [hy.1, hx.1],
      fun r v => by simp only [Equiv.Perm.mul_apply]; rw [hy.2, hx.2]⟩

/-- The action by linear maps. -/
noncomputable def rl : Tri m l →* Module.End ℝ W where
  toFun g := { toFun := rho d hm hl g, map_add' := (rho_lin d hm hl g).1, map_smul' := (rho_lin d hm hl g).2 }
  map_one' := by apply LinearMap.ext; intro v; simp
  map_mul' g g' := by apply LinearMap.ext; intro v; simp

lemma rl_apply (g : Tri m l) (v : W) : rl d hm hl g v = rho d hm hl g v := rfl
lemma rl_a (v : W) : rl d hm hl a' v = R d.na v := by rw [rl_apply, rho_a]; rfl
lemma rl_b (v : W) : rl d hm hl b' v = R d.nb v := by rw [rl_apply, rho_b]; rfl
lemma rl_c (v : W) : rl d hm hl c' v = R Data.nc v := by rw [rl_apply, rho_c]; rfl

lemma rl_B (g : Tri m l) : ∀ v w, B (rl d hm hl g v) (rl d hm hl g w) = B v w := by
  induction g using tri_induction with
  | ha => intro v w; rw [rl_a, rl_a, B_R d.naa]
  | hb => intro v w; rw [rl_b, rl_b, B_R d.nbb]
  | hc => intro v w; rw [rl_c, rl_c, B_R Data.ncc]
  | h1 => simp
  | hmul x y hx hy => intro v w; rw [map_mul]; exact (hx _ _).trans (hy v w)

lemma rl_cone (g : Tri m l) : ∀ v, Data.InCone v → Data.InCone (rl d hm hl g v) := by
  induction g using tri_induction with
  | ha => intro v h; rw [rl_a]; exact d.cone_a h
  | hb => intro v h; rw [rl_b]; exact d.cone_b h
  | hc => intro v h; rw [rl_c]; exact Data.cone_c h
  | h1 => simp
  | hmul x y hx hy => intro v h; rw [map_mul]; exact hx _ (hy v h)

/-- The parity. -/
def sgn (m l : ℕ) : Tri m l →* ℤˣ :=
  PresentedGroup.toGroup (f := fun _ => -1) (by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

/-- The determinant of three vectors. -/
def vol (u v w : W) : ℝ := u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

lemma vol_R {n : W} (hn : B n n = 1) (u v w : W) : vol (R n u) (R n v) (R n w) = - vol u v w := by
  have : vol (R n u) (R n v) (R n w) = vol u v w * (1 - 2 * B n n) := by
    simp only [vol, R, B, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [this, hn]; ring

lemma sgn_gen (i : Fin 3) : sgn m l (PresentedGroup.of i) = -1 := PresentedGroup.toGroup.of _

lemma rl_vol (g : Tri m l) : ∀ u v w, vol (rl d hm hl g u) (rl d hm hl g v) (rl d hm hl g w) =
    ((sgn m l g : ℤˣ) : ℤ) * vol u v w := by
  induction g using tri_induction with
  | ha => intro u v w; simp only [rl_a]; rw [vol_R d.naa, ta, sgn_gen]; simp
  | hb => intro u v w; simp only [rl_b]; rw [vol_R d.nbb, tb, sgn_gen]; simp
  | hc => intro u v w; simp only [rl_c]; rw [vol_R Data.ncc, tc, sgn_gen]; simp
  | h1 => simp
  | hmul x y hx hy =>
    intro u v w
    simp only [map_mul, Module.End.mul_apply]
    rw [hx, hy]; push_cast; ring

/-! ### The roots -/

lemma fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- The simple roots. -/
def al (i : Fin 3) : W := ![d.na, d.nb, Data.nc] i
/-- The generators. -/
def ge (m l : ℕ) (i : Fin 3) : Tri m l := ![ta m l, tb m l, tc m l] i
/-- The orders. -/
def od (m l : ℕ) (i j : Fin 3) : ℕ := !![1, 3, l; 3, 1, m; l, m, 1] i j

lemma al_ind : LinearIndependent ℝ (al d) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun v : W => v.2.1) h
  have h3 := congrArg (fun v : W => v.2.2) h
  simp [Fin.sum_univ_three, al, Data.na, Data.nb, Data.nc] at h1 h2 h3
  have e0 : g 0 = 0 := h1.resolve_right d.n0.ne'
  rw [e0] at h2 h3
  have e1 : g 1 = 0 := by
    have : g 1 * d.S = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right d.S0.ne'
  rw [e1] at h3
  intro i
  have := fin3 i
  rcases this with rfl | rfl | rfl
  exacts [e0, e1, by linarith]

lemma nbc' : B d.nb Data.nc = - d.C := by simp [B, Data.nb, Data.nc]
lemma nac' : B d.na Data.nc = - d.q := by simp [B, Data.na, Data.nc]

lemma cos3 : cos (π / (3 : ℕ)) = 1 / 2 := by push_cast; exact cos_pi_div_three

lemma cox : Cox (ge m l) (od m l) (rl d hm hl) (al d) (sgn m l) where
  sq i := by
    have := fin3 i
    rcases this with rfl | rfl | rfl
    exacts [ta2, tb2, tc2]
  gen g := by
    induction g using tri_induction with
    | ha => exact ⟨[0], by simp [ge]⟩
    | hb => exact ⟨[1], by simp [ge]⟩
    | hc => exact ⟨[2], by simp [ge]⟩
    | h1 => exact ⟨[], by simp⟩
    | hmul x y hx hy =>
      obtain ⟨L, rfl⟩ := hx
      obtain ⟨L', rfl⟩ := hy
      exact ⟨L ++ L', by simp⟩
  rel i j hij := by
    have sw : ∀ {x y : Tri m l} {k : ℕ}, x * x = 1 → y * y = 1 → (x * y) ^ k = 1 → (y * x) ^ k = 1 := by
      intro x y k hx hy h
      have : y * x = (x * y)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_left hy]
      rw [this, inv_pow, h, inv_one]
    have hi := fin3 i
    have hj := fin3 j
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    exacts [absurd rfl hij, tab, tac, sw ta2 tb2 tab, absurd rfl hij, tbc, sw ta2 tc2 tac,
      sw tb2 tc2 tbc, absurd rfl hij]
  two i j hij := by
    have hi := fin3 i
    have hj := fin3 j
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | (simp [od]; done) | (simp [od]; omega)
  neg i := by
    have := fin3 i
    have key : ∀ n : W, B n n = 1 → R n n = - n := fun n h => by rw [R, h]; module
    rcases this with rfl | rfl | rfl
    exacts [(rl_a d hm hl _).trans (key _ d.naa), (rl_b d hm hl _).trans (key _ d.nbb),
      (rl_c d hm hl _).trans (key _ Data.ncc)]
  act i j hij := by
    have hi := fin3 i
    have hj := fin3 j
    have key : ∀ (n v : W) (r : ℝ), B v n = - r → R n v = v + (2 * r) • n := fun n v r h => by
      rw [R, h]; module
    have h01 : B d.na d.nb = - (1 / 2) := by rw [d.nab]; norm_num
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact (rl_a d hm hl _).trans (key _ _ _ (by rw [B_symm]; exact h01.trans (by rw [← cos3]; rfl)))
    · exact (rl_a d hm hl _).trans (key _ _ _ (by rw [B_symm]; exact (nac' d).trans (by rw [d.hq]; rfl)))
    · exact (rl_b d hm hl _).trans (key _ _ _ (h01.trans (by rw [← cos3]; rfl)))
    · exact absurd rfl hij
    · exact (rl_b d hm hl _).trans (key _ _ _ (by rw [B_symm]; exact (nbc' d).trans (by rw [d.hC]; rfl)))
    · exact (rl_c d hm hl _).trans (key _ _ _ ((nac' d).trans (by rw [d.hq]; rfl)))
    · exact (rl_c d hm hl _).trans (key _ _ _ ((nbc' d).trans (by rw [d.hC]; rfl)))
    · exact absurd rfl hij
  symm i j := by
    have hi := fin3 i
    have hj := fin3 j
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rfl
  par i := by
    have := fin3 i
    rcases this with rfl | rfl | rfl <;> exact sgn_gen _

/-! ### The plane of the loop -/

/-- The root of `aba`. -/
def be : W := d.na + d.nb
/-- `- B β γ`. -/
def ka : ℝ := d.C + d.q

lemma be_be : B (be d) (be d) = 1 := by
  have h1 := d.naa; have h2 := d.nbb; have h3 := d.nab
  simp only [be, B, Data.na, Data.nb, Prod.fst_add, Prod.snd_add] at *; linarith
lemma be_nc : B (be d) Data.nc = - ka d := by
  simp [be, B, Data.na, Data.nb, Data.nc, ka]; ring

include hm in
lemma ka_gt : 1 < ka d := by
  have h1 := d.hSC
  have h2 := d.hx
  have h3 := d.key
  have h4 := d.hn
  have h9 := d.q0
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h8 : 1 / 2 ≤ d.C := by
    rw [d.hC, ← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm')
  have h10 : (d.n₀ * d.S) ^ 2 = 1 / 4 + d.q * d.C + d.q ^ 2 - 1 + d.C ^ 2 := by
    have : (d.n₀ * d.S) ^ 2 = (d.x * d.S) ^ 2 + (d.q ^ 2 - 1) * d.S ^ 2 := by
      rw [mul_pow, h4]; ring
    rw [this, h2]; nlinarith
  rw [mul_pow] at h10
  unfold ka
  by_contra h
  push Not at h
  have : 3 / 4 ≤ d.q * (d.q + d.C) := by nlinarith
  nlinarith

lemma rl_A (v : W) : rl d hm hl (a' * b' * a') v = R (be d) v := by
  simp only [map_mul, Module.End.mul_apply]
  rw [rl_a, rl_b, rl_a]
  have h1 := d.naa; have h3 := d.nab
  have h4 : B d.nb d.na = -1 / 2 := by rw [B_symm, h3]
  have e : ∀ w, B w (be d) = B w d.na + B w d.nb := fun w => by
    simp only [be, B, Prod.fst_add, Prod.snd_add]; ring
  simp only [R, B_sub, B_smul, e, h1, h3, h4]
  simp only [be]
  module

lemma sq_one {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x - 1) * (x + 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  exacts [Or.inl (by linarith), Or.inr (by linarith)]

/-- A vector in the plane of the loop. -/
def pl (x y : ℝ) : W := x • Data.nc + y • be d

lemma pl_1 (x y : ℝ) : (pl d x y).1 = y * d.n₀ := by simp [pl, Data.nc, be, Data.na, Data.nb]
lemma pl_2 (x y : ℝ) : (pl d x y).2.1 = y * (d.x - d.S) := by
  simp [pl, Data.nc, be, Data.na, Data.nb]; left; ring
lemma pl_3 (x y : ℝ) : (pl d x y).2.2 = y * ka d - x := by
  simp [pl, Data.nc, be, Data.na, Data.nb, ka]; ring

lemma pl_inj {x y x' y' : ℝ} (h : pl d x y = pl d x' y') : x = x' ∧ y = y' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun v : W => v.2.2) h
  simp only [pl_1, pl_3] at h1 h2
  have h3 := mul_right_cancel₀ d.n0.ne' h1
  subst h3
  exact ⟨by linarith, rfl⟩

lemma pl_B (x y x' y' : ℝ) : B (pl d x y) (pl d x' y') = x * x' + y * y' - ka d * (x * y' + y * x') := by
  have h1 := be_be d; have h2 := be_nc d; have h3 := Data.ncc
  have : B (pl d x y) (pl d x' y') = x * x' * B Data.nc Data.nc + y * y' * B (be d) (be d) +
      (x * y' + y * x') * B (be d) Data.nc := by
    simp only [pl, B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [this, h1, h2, h3]; ring

lemma pl_nc : pl d 1 0 = Data.nc := by simp [pl]
lemma pl_be : pl d 0 1 = be d := by simp [pl]

lemma pl_c (x y : ℝ) : rl d hm hl c' (pl d x y) = pl d (2 * ka d * y - x) y := by
  have h := pl_B d x y 1 0
  rw [pl_nc] at h
  rw [rl_c, R, h]; simp only [pl]; module
lemma pl_A (x y : ℝ) : rl d hm hl (a' * b' * a') (pl d x y) = pl d x (2 * ka d * x - y) := by
  have h := pl_B d x y 0 1
  rw [pl_be] at h
  rw [rl_A, R, h]; simp only [pl]; module

lemma pl_lin (g : Tri m l) (x y : ℝ) :
    rl d hm hl g (pl d x y) = x • rl d hm hl g Data.nc + y • rl d hm hl g (be d) := by
  rw [pl, map_add, map_smul, map_smul]

lemma pos_coef {x y z : ℝ} (h : Cox.Pos (al d) (x • d.na + y • d.nb + z • Data.nc)) :
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by
  obtain ⟨t, ht, h1⟩ := h
  have h2 := Fintype.linearIndependent_iff.1 (al_ind d) (fun i => ![x, y, z] i - t i) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← h1, Fin.sum_univ_three]
    simp [al])
  have e0 := h2 0; have e1 := h2 1; have e2 := h2 2
  simp at e0 e1 e2
  exact ⟨by linarith [ht 0], by linarith [ht 1], by linarith [ht 2]⟩

/-- The coefficients of a root have the same sign. -/
lemma root_sign (g : Tri m l) (i : Fin 3) {x y z : ℝ}
    (h : rl d hm hl g (al d i) = x • d.na + y • d.nb + z • Data.nc) :
    (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0) := by
  rcases (cox d hm hl).pos_or_neg g i with h1 | h1
  · rw [h] at h1; exact Or.inl (pos_coef d h1)
  · right
    rw [h, show -(x • d.na + y • d.nb + z • Data.nc) =
      (-x) • d.na + (-y) • d.nb + (-z) • Data.nc by module] at h1
    obtain ⟨h2, h3, h4⟩ := pos_coef d h1
    exact ⟨by linarith, by linarith, by linarith⟩

lemma pl_sign (g : Tri m l) {x y : ℝ} (h : rl d hm hl g Data.nc = pl d x y) :
    (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  have h1 := root_sign d hm hl g 2 (x := y) (y := y) (z := x) (by
    rw [show al d 2 = Data.nc from rfl, h, pl, be]; module)
  rcases h1 with h1 | h1
  exacts [Or.inl ⟨h1.2.2, h1.1⟩, Or.inr ⟨h1.2.2, h1.1⟩]

lemma pl_norm (g : Tri m l) {x y : ℝ} (h : rl d hm hl g Data.nc = pl d x y) :
    x ^ 2 + y ^ 2 - 2 * ka d * x * y = 1 := by
  have h1 := rl_B d hm hl g Data.nc Data.nc
  rw [h, pl_B, Data.ncc] at h1; linarith

/-- One step of the descent. -/
lemma shrink {x y z X κ : ℝ} (hX : 0 < X) (hx : |x| ≤ X) (hyx : |y| ≤ |x|) (hy : y ≠ 0)
    (h : x ^ 2 + y ^ 2 - 2 * κ * x * y = 1) (hz : z = 2 * κ * y - x)
    (h1 : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) (h2 : (0 ≤ z ∧ 0 ≤ y) ∨ (z ≤ 0 ∧ y ≤ 0)) :
    |z| ≤ X ∧ |z| + 1 / X ≤ |x| := by
  have h3 : x * z = y ^ 2 - 1 := by rw [hz]; linarith
  have h4 : |x| * |z| = y ^ 2 - 1 := by
    rw [← abs_mul, h3, abs_of_nonneg]
    rw [← h3]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact mul_nonneg h1.1 h2.1
    · exact absurd (le_antisymm h2.2 h1.2) hy
    · exact absurd (le_antisymm h1.2 h2.2) hy
    · exact mul_nonneg_of_nonpos_of_nonpos h1.1 h2.1
  have h5 : 0 < |y| := abs_pos.2 hy
  have h6 : 0 < |x| := by linarith
  have h7 : y ^ 2 ≤ |x| ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ h5.le hyx 2
  have h8 : 1 / X ≤ 1 / |x| := one_div_le_one_div_of_le h6 hx
  have h9 : |z| ≤ |x| - 1 / |x| := by
    have : |x| * (|x| - 1 / |x|) = |x| ^ 2 - 1 := by field_simp
    refine le_of_mul_le_mul_left ?_ h6
    rw [this, h4]; linarith
  have h10 : 0 < 1 / X := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **Descent.** A root of the plane is moved to `± γ` or `± β` by the group `⟨aba, c⟩`. -/
lemma descent {X : ℝ} (hX : 0 < X) (N : ℕ) : ∀ (g : Tri m l) (x y : ℝ), rl d hm hl g Data.nc = pl d x y →
    |x| ≤ X → |y| ≤ X → |x| + |y| ≤ N * (1 / X) → ∃ e ∈ Subgroup.closure {a' * b' * a', c'},
      ∃ x y, rl d hm hl (e * g) Data.nc = pl d x y ∧ (x = 0 ∧ y ^ 2 = 1 ∨ x ^ 2 = 1 ∧ y = 0) := by
  have hXi : 0 < 1 / X := by positivity
  have hAm : a' * b' * a' ∈ Subgroup.closure {a' * b' * a', c'} := Subgroup.subset_closure (by simp)
  have hcm : c' ∈ Subgroup.closure {a' * b' * a', c'} := Subgroup.subset_closure (by simp)
  induction N with
  | zero =>
    intro g x y h _ _ h1
    have h2 := pl_norm d hm hl g h
    have h3 : |x| = 0 := by have := abs_nonneg x; have := abs_nonneg y; push_cast at h1; linarith
    have h4 : |y| = 0 := by have := abs_nonneg x; have := abs_nonneg y; push_cast at h1; linarith
    rw [abs_eq_zero.1 h3, abs_eq_zero.1 h4] at h2; norm_num at h2
  | succ N ih =>
    intro g x y h hx hy h1
    have h2 := pl_norm d hm hl g h
    have h3 := pl_sign d hm hl g h
    push_cast at h1
    by_cases hx0 : x = 0
    · exact ⟨1, Subgroup.one_mem _, x, y, by rw [one_mul, h], Or.inl ⟨hx0, by rw [hx0] at h2; linarith⟩⟩
    by_cases hy0 : y = 0
    · exact ⟨1, Subgroup.one_mem _, x, y, by rw [one_mul, h], Or.inr ⟨by rw [hy0] at h2; linarith, hy0⟩⟩
    rcases le_total |y| |x| with hle | hle
    · have h4 : rl d hm hl (c' * g) Data.nc = pl d (2 * ka d * y - x) y := by
        rw [map_mul, Module.End.mul_apply, h, pl_c]
      obtain ⟨h5, h6⟩ := shrink hX hx hle hy0 h2 rfl h3 (pl_sign d hm hl _ h4)
      obtain ⟨e, he, r⟩ := ih _ _ _ h4 h5 hy (by linarith)
      exact ⟨e * c', Subgroup.mul_mem _ he hcm, by rwa [mul_assoc]⟩
    · have h4 : rl d hm hl (a' * b' * a' * g) Data.nc = pl d x (2 * ka d * x - y) := by
        rw [map_mul, Module.End.mul_apply, h, pl_A]
      obtain ⟨h5, h6⟩ := shrink (κ := ka d) hX hy hle hx0 (by linarith) rfl
        (h3.imp And.symm And.symm) ((pl_sign d hm hl _ h4).imp And.symm And.symm)
      obtain ⟨e, he, r⟩ := ih _ _ _ h4 hx h5 (by linarith)
      exact ⟨e * (a' * b' * a'), Subgroup.mul_mem _ he hAm, by rwa [mul_assoc e]⟩

/-- A vector is determined by its products with the plane and one determinant. -/
lemma vec_unique {w w' : W} (h1 : B w Data.nc = B w' Data.nc) (h2 : B w (be d) = B w' (be d))
    (h3 : vol w (be d) Data.nc = vol w' (be d) Data.nc) (hka : 1 < ka d) : w = w' := by
  have e1 : w.2.2 = w'.2.2 := by simp [B, Data.nc] at h1; exact h1
  have hb := be_be d
  have b1 : (be d).1 = d.n₀ := by simp [be, Data.na, Data.nb]
  have b2 : (be d).2.2 = ka d := by simp [be, Data.na, Data.nb, ka]; ring
  set t := (be d).2.1 with ht
  rw [B, ← ht, b1, b2] at hb
  rw [B, B, ← ht, b1, b2, e1] at h2
  rw [vol, vol, ← ht, b1, b2, e1] at h3
  simp only [Data.nc] at h3
  have hD : 0 < d.n₀ ^ 2 - t ^ 2 := by nlinarith
  have g1 : (w.1 - w'.1) * (d.n₀ ^ 2 - t ^ 2) = 0 := by linear_combination (-d.n₀) * h2 + t * h3
  have g2 : (w.2.1 - w'.2.1) * (d.n₀ ^ 2 - t ^ 2) = 0 := by linear_combination (-t) * h2 + d.n₀ * h3
  have k1 := (mul_eq_zero.1 g1).resolve_right hD.ne'
  have k2 := (mul_eq_zero.1 g2).resolve_right hD.ne'
  exact Prod.ext (by linarith) (Prod.ext (by linarith) e1)

/-- `τ = abac`. -/
def tau (m l : ℕ) : Tri m l := ta m l * tb m l * ta m l * tc m l

lemma aba_inv : (a' * b' * a')⁻¹ = a' * b' * a' := by
  simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left ta2, inv_eq_of_mul_eq_one_left tb2, mul_assoc]
lemma c_inv : (c')⁻¹ = c' := inv_eq_of_mul_eq_one_left tc2
lemma tau_inv : (tau m l)⁻¹ = c' * (a' * b' * a') := by
  rw [tau, mul_inv_rev, aba_inv, c_inv]
lemma c_tau : c' * tau m l = (tau m l)⁻¹ * c' := by
  rw [tau_inv, tau]; simp only [mul_assoc]

/-- The elements of `⟨aba, c⟩`. -/
lemma mem_loop {e : Tri m l} (he : e ∈ Subgroup.closure {a' * b' * a', c'}) :
    (∃ i : ℤ, e = tau m l ^ i) ∨ ∃ i : ℤ, e = tau m l ^ i * c' := by
  have h1 : a' * b' * a' = tau m l * c' := by rw [tau, mul_assoc _ c' c', tc2, mul_one]
  have h2 : ∀ s ∈ ({a' * b' * a', c'} : Set (Tri m l)), s⁻¹ = s := by
    rintro s (rfl | rfl); exacts [aba_inv, c_inv]
  have key : ∀ x, ((∃ i : ℤ, x = tau m l ^ i) ∨ ∃ i : ℤ, x = tau m l ^ i * c') →
      ∀ s ∈ ({a' * b' * a', c'} : Set (Tri m l)),
        (∃ i : ℤ, x * s = tau m l ^ i) ∨ ∃ i : ℤ, x * s = tau m l ^ i * c' := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) s (rfl | rfl)
    · exact Or.inr ⟨i + 1, by rw [h1, zpow_add_one, mul_assoc]⟩
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl ⟨i - 1, by rw [mul_assoc, ← tau_inv, zpow_sub_one]⟩
    · exact Or.inl ⟨i, by rw [mul_assoc, tc2, mul_one]⟩
  induction he using Subgroup.closure_induction_right with
  | one => exact Or.inl ⟨0, rfl⟩
  | mul_right x _ s hs ih => exact key x ih s hs
  | mul_inv_cancel x _ s hs ih => rw [h2 s hs]; exact key x ih s hs

lemma tau_pl (x y : ℝ) : rl d hm hl (tau m l) (pl d x y) =
    pl d (2 * ka d * y - x) (2 * ka d * (2 * ka d * y - x) - y) := by
  rw [tau, map_mul, Module.End.mul_apply, pl_c, pl_A]
lemma tau_inv_pl (x y : ℝ) : rl d hm hl (tau m l)⁻¹ (pl d x y) =
    pl d (2 * ka d * (2 * ka d * x - y) - x) (2 * ka d * x - y) := by
  rw [tau_inv, map_mul, Module.End.mul_apply, pl_A, pl_c]

lemma tau_sub (v : W) : ∃ x y, rl d hm hl (tau m l) v - v = pl d x y := by
  refine ⟨-(2 * B v Data.nc), -(2 * B (R Data.nc v) (be d)), ?_⟩
  rw [tau, map_mul, Module.End.mul_apply, rl_A, rl_c]
  simp only [pl]
  rw [show R (be d) (R Data.nc v) = R Data.nc v - (2 * B (R Data.nc v) (be d)) • be d from rfl]
  rw [show R Data.nc v = v - (2 * B v Data.nc) • Data.nc from rfl]
  module

/-- What commutes with `τ` preserves the plane. -/
lemma plane_inv {p : Tri m l} (hp : p * tau m l = tau m l * p) (x y : ℝ) :
    ∃ x' y', rl d hm hl p (pl d x y) = pl d x' y' := by
  have hκ := ka_gt d hm
  set κ := ka d with hk
  have hκ2 : 1 - κ ^ 2 ≠ 0 := by nlinarith
  -- a vector `v` of the plane with `τ v - v = pl x y`
  obtain ⟨s, t, h1⟩ : ∃ s t, rl d hm hl (tau m l) (pl d s t) - pl d s t = pl d x y := by
    refine ⟨(-(2 * κ ^ 2 - 1) * x + κ * y) / (2 * (κ ^ 2 - 1)) , (y - κ * x) / (2 * (κ ^ 2 - 1)), ?_⟩
    rw [tau_pl, ← hk]
    have hκ3 : κ ^ 2 - 1 ≠ 0 := by nlinarith
    have : ∀ s t s' t', pl d s t - pl d s' t' = pl d (s - s') (t - t') := fun s t s' t' => by
      simp only [pl]; module
    rw [this]
    congr 1 <;> field_simp <;> ring
  obtain ⟨x', y', h2⟩ := tau_sub d hm hl (rl d hm hl p (pl d s t))
  refine ⟨x', y', ?_⟩
  rw [← h1, map_sub, ← h2, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hp]

include d hm hl in
/-- **Lemma 16.** An element of even length that commutes with `τ = abac` is a power of `τ`. -/
theorem central_aux {p : Tri m l} (hp : p * tau m l = tau m l * p) (hs : sgn m l p = 1) :
    ∃ n : ℤ, p = tau m l ^ n := by
  have hκ := ka_gt d hm
  have hκ2 : 1 - ka d ^ 2 ≠ 0 := by nlinarith
  have hn0 := d.n0
  have hAm : a' * b' * a' ∈ Subgroup.closure {a' * b' * a', c'} := Subgroup.subset_closure (by simp)
  have hcm : c' ∈ Subgroup.closure {a' * b' * a', c'} := Subgroup.subset_closure (by simp)
  have sc : sgn m l c' = -1 := sgn_gen _
  have st : sgn m l (tau m l) = 1 := by
    have sa : sgn m l a' = -1 := sgn_gen _
    have sb : sgn m l b' = -1 := sgn_gen _
    simp only [tau, map_mul, sa, sb, sc]; decide
  -- move the root `γ` back
  obtain ⟨x₀, y₀, h0⟩ := plane_inv d hm hl hp 1 0
  rw [pl_nc] at h0
  obtain ⟨N, hN⟩ := exists_nat_ge ((|x₀| + |y₀|) * (|x₀| + |y₀| + 1))
  have hX : 0 < |x₀| + |y₀| + 1 := by positivity
  obtain ⟨e, he, x, y, h1, h2⟩ := descent d hm hl hX N p x₀ y₀ h0
    (by linarith [abs_nonneg y₀]) (by linarith [abs_nonneg x₀])
    (by rw [mul_one_div, le_div_iff₀ hX]; exact hN)
  obtain ⟨e, he, h3⟩ : ∃ e ∈ Subgroup.closure {a' * b' * a', c'},
      rl d hm hl (e * p) Data.nc = pl d 1 0 ∨ rl d hm hl (e * p) Data.nc = pl d 0 1 := by
    rcases h2 with ⟨rfl, h2⟩ | ⟨h2, rfl⟩
    · rcases sq_one h2 with rfl | rfl
      · exact ⟨e, he, Or.inr h1⟩
      · refine ⟨a' * b' * a' * e, Subgroup.mul_mem _ hAm he, Or.inr ?_⟩
        rw [mul_assoc, map_mul, Module.End.mul_apply, h1, pl_A]; congr 1; ring
    · rcases sq_one h2 with rfl | rfl
      · exact ⟨e, he, Or.inl h1⟩
      · refine ⟨c' * e, Subgroup.mul_mem _ hcm he, Or.inl ?_⟩
        rw [mul_assoc, map_mul, Module.End.mul_apply, h1, pl_c]; congr 1; ring
  -- the element `g = e p` commutes with `τ`, or inverts it and is odd
  set g := e * p with hg
  have hgτ : (g * tau m l = tau m l * g ∧ sgn m l g = 1) ∨
      (g * tau m l = (tau m l)⁻¹ * g ∧ sgn m l g = -1) := by
    rcases mem_loop he with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine Or.inl ⟨?_, by rw [hg, hi, map_mul, map_zpow, st, hs]; simp⟩
      rw [hg, hi, mul_assoc, hp, ← mul_assoc, ← mul_assoc]
      congr 1; exact (Commute.refl (tau m l)).zpow_left i
    · refine Or.inr ⟨?_, by rw [hg, hi, map_mul, map_mul, map_zpow, st, hs, sc]; simp⟩
      rw [hg, hi, mul_assoc, hp, ← mul_assoc, ← mul_assoc, mul_assoc _ c', c_tau, ← mul_assoc,
        ← mul_assoc]
      congr 2; exact ((Commute.refl (tau m l)).inv_right.zpow_left i)
  obtain ⟨x, y, h4⟩ : ∃ x y, rl d hm hl g (be d) = pl d x y := by
    obtain ⟨x, y, h5⟩ := plane_inv d hm hl hp 0 1
    have h6 : ∀ e ∈ Subgroup.closure {a' * b' * a', c'}, ∀ x y, ∃ x' y',
        rl d hm hl e (pl d x y) = pl d x' y' := by
      intro e he
      rcases mem_loop he with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact plane_inv d hm hl ((Commute.refl (tau m l)).zpow_left i)
      · intro x y
        rw [map_mul, Module.End.mul_apply, pl_c]
        exact plane_inv d hm hl ((Commute.refl (tau m l)).zpow_left i) _ _
    rw [pl_be] at h5
    rw [hg, map_mul, Module.End.mul_apply, h5]
    exact h6 e he x y
  have n1 := rl_B d hm hl g (be d) (be d)
  rw [h4, pl_B, be_be] at n1
  have n2 := rl_B d hm hl g (be d) Data.nc
  rw [h4, be_nc] at n2
  have hcone : 0 < (rl d hm hl g (be d + Data.nc)).1 := by
    refine (rl_cone d hm hl g _ ((Data.cone_iff _).2 ⟨?_, ?_⟩)).1
    · simp [be, Data.na, Data.nb, Data.nc, hn0]
    · have := pl_B d 1 1 1 1
      rw [show pl d 1 1 = be d + Data.nc by simp only [pl]; module] at this
      rw [this]; linarith
  rw [map_add, h4] at hcone
  have e2 : ∀ x y : ℝ, rl d hm hl g (pl d x y) = x • rl d hm hl g Data.nc + y • rl d hm hl g (be d) :=
    pl_lin d hm hl g
  have v1 := rl_vol d hm hl g d.na (be d) Data.nc
  have b1 := rl_B d hm hl g d.na (be d)
  have b2 := rl_B d hm hl g d.na Data.nc
  have b0 : B d.na (be d) = 1 / 2 := by
    have h1 := d.naa; have h3 := d.nab
    simp only [be, B, Prod.fst_add, Prod.snd_add] at *; linarith
  rcases h3 with h3 | h3
  · -- `g` fixes `γ`
    rw [h3, pl_B] at n2
    rw [h3, Prod.fst_add, pl_1, pl_1] at hcone
    have hy : 0 < y := by
      by_contra h; push Not at h; nlinarith [mul_nonneg (neg_nonneg.2 h) hn0.le]
    have hx : x = ka d * (y - 1) := by linarith
    have h5 : (y - 1) * ((y + 1) * (1 - ka d ^ 2)) = 0 := by rw [hx] at n1; linear_combination n1
    have hy1 : y = 1 := by
      rcases mul_eq_zero.1 h5 with h | h
      · linarith
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · exact absurd h hκ2
    have hx1 : x = 0 := by rw [hx, hy1]; ring
    rw [hx1, hy1] at h4
    rcases hgτ with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · -- `g = 1`
      have ga : rl d hm hl g d.na = d.na := by
        rw [h4, pl_be] at b1 v1
        rw [h3, pl_nc] at b2 v1
        exact vec_unique d b2 b1 (by rw [v1, h7]; simp) hκ
      have gb : rl d hm hl g d.nb = d.nb := by
        have : d.nb = be d - d.na := by rw [be]; module
        rw [this, map_sub, h4, ga, pl_be]
      have h8 : g = 1 := by
        refine (cox d hm hl).eq_one (al_ind d) g fun i => ?_
        have : rl d hm hl g (al d i) = al d i := by
          rcases fin3 i with rfl | rfl | rfl
          exacts [ga, gb, h3.trans (pl_nc d)]
        rw [this]; exact Cox.pos_α i
      have h9 : p = e⁻¹ := by rw [← mul_eq_one_iff_inv_eq'.1 (hg.symm.trans h8)] <;> simp
      rcases mem_loop he with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨-i, by rw [h9, hi, zpow_neg]⟩
      · exfalso
        rw [h9, hi, map_inv, map_mul, map_zpow, st, sc] at hs
        simp at hs
    · exfalso
      have h8 := congrArg (fun z => rl d hm hl z Data.nc) h6
      simp only [map_mul, Module.End.mul_apply] at h8
      rw [h3, tau_inv_pl, ← pl_nc, tau_pl, e2, h3, h4] at h8
      have h9 := (pl_inj d (show pl d _ _ = pl d _ _ from (by rw [← h8]; simp only [pl]; module :
        pl d (2 * ka d * 0 - 1) (2 * ka d * (2 * ka d * 0 - 1) - 0) = _))).2
      linarith
  · -- `g` moves `γ` to `β`
    rw [h3, pl_B] at n2
    rw [h3, Prod.fst_add, pl_1, pl_1] at hcone
    have hy : 0 < y + 1 := by
      by_contra h; push Not at h; nlinarith [mul_nonneg (neg_nonneg.2 h) hn0.le]
    have hy2 : y = ka d * (x - 1) := by linarith
    have h5 : (x - 1) * ((x + 1) * (1 - ka d ^ 2)) = 0 := by rw [hy2] at n1; linear_combination n1
    have hx1 : x = 1 := by
      rcases mul_eq_zero.1 h5 with h | h
      · linarith
      · rcases mul_eq_zero.1 h with h | h
        · have : x = -1 := by linarith
          rw [this] at hy2; linarith
        · exact absurd h hκ2
    have hy1 : y = 0 := by rw [hy2, hx1]; ring
    rw [hx1, hy1] at h4
    exfalso
    rcases hgτ with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · have h8 := congrArg (fun z => rl d hm hl z Data.nc) h6
      simp only [map_mul, Module.End.mul_apply] at h8
      rw [h3, tau_pl, ← pl_nc, tau_pl, e2, h3, h4] at h8
      have h9 := (pl_inj d (show pl d _ _ = pl d _ _ from (by rw [← h8]; simp only [pl]; module :
        pl d (2 * ka d * (2 * ka d * 0 - 1) - 0) (2 * ka d * 0 - 1) = _))).1
      linarith
    · -- the root `g α_a` would have coefficients of both signs
      set t := (1 / 2 + d.q) / (1 + ka d) with ht
      have hq := d.q0
      have ht0 : 0 < t := by positivity
      have ht1 : t * (1 + ka d) = 1 / 2 + d.q := div_mul_cancel₀ _ (by linarith)
      have ga : rl d hm hl g d.na = d.na - t • (be d - Data.nc) := by
        rw [h4, pl_nc] at b1 v1
        rw [h3, pl_be] at b2 v1
        have c1 : B (be d - Data.nc) Data.nc = - (1 + ka d) := by rw [B_sub, be_nc, Data.ncc]; ring
        have c2 : B (be d - Data.nc) (be d) = 1 + ka d := by rw [B_sub, be_be, B_symm, be_nc]; ring
        refine vec_unique d ?_ ?_ ?_ hκ
        · rw [b1, b0, B_sub, B_smul, c1, nac']; linarith
        · rw [b2, nac', B_sub, B_smul, c2, b0]; linarith
        · have e3 : ∀ w, vol w (be d) Data.nc = - vol w Data.nc (be d) := fun w => by simp only [vol]; ring
          rw [e3, v1, h7]
          simp only [vol, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          push_cast; ring
      have h8 := root_sign d hm hl g 0 (x := 1 - t) (y := -t) (z := t)
        (by rw [show al d 0 = d.na from rfl, ga, be]; module)
      rcases h8 with h8 | h8 <;> linarith [h8.2.1, h8.2.2]

end

/-- **Lemma 16** of `NO_SHORT_RELATIONS.md`. -/
theorem central {m l : ℕ} (hm : 3 ≤ m) (hl : 4 ≤ l) {p : Tri m l} (hp : p * tau m l = tau m l * p)
    (hs : sgn m l p = 1) : ∃ n : ℤ, p = tau m l ^ n := by
  obtain ⟨d⟩ := exists_data hm hl
  exact central_aux d hm hl hp hs

end NoShort
