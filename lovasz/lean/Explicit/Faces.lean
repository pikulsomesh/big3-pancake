import Explicit.Loop

/-! Which points of the loop share a triple or a face, and which elements commute with `τ`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Tiling

open Tits

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}

/-- the centre of a face -/
noncomputable def rF (l m : ℕ) : V :=
  ![(1 / 2 + lam l * gam m) / (1 - lam l ^ 2), 1, (gam m + lam l / 2) / (1 - lam l ^ 2)]
/-- the centre of a triple -/
noncomputable def rT (l m : ℕ) : V :=
  ![(lam l + gam m / 2) / (3 / 4), (gam m + lam l / 2) / (3 / 4), 1]

lemma lden (hl : 4 ≤ l) : 0 < 1 - lam l ^ 2 := by nlinarith [(lam_ge hl).1, lam_lt hl]

lemma rF0 : BB hl hm (rF l m) (e 0) = 0 := by
  have := (lden hl).ne'; rw [Be0]; simp [rF]; field_simp; ring
lemma rF2 : BB hl hm (rF l m) (e 2) = 0 := by
  have := (lden hl).ne'; rw [Be2]; simp [rF]; field_simp; ring
lemma rF1 : BB hl hm (rF l m) (e 1) < 0 := by
  have h := lden hl
  have : BB hl hm (rF l m) (e 1) =
      (1 - lam l ^ 2 - 1 / 4 - gam m ^ 2 - lam l * gam m) / (1 - lam l ^ 2) := by
    rw [Be1]; simp [rF]; field_simp; ring
  rw [this]; exact div_neg_of_neg_of_pos (by nlinarith [gam_ge hm, (lam_ge hl).1, (lam_ge hl).2]) h

lemma rT0 : BB hl hm (rT l m) (e 0) = 0 := by rw [Be0]; simp [rT]; ring
lemma rT1 : BB hl hm (rT l m) (e 1) = 0 := by rw [Be1]; simp [rT]; ring
lemma rT2 : BB hl hm (rT l m) (e 2) < 0 := by
  rw [Be2]; simp [rT]; nlinarith [gam_ge hm, (lam_ge hl).1, (lam_ge hl).2]

lemma vF : Vert hl hm (rF l m) where
  ch i := by
    fin_cases i
    exacts [(rF0 (hl := hl) (hm := hm)).le, rF1.le, (rF2 (hl := hl) (hm := hm)).le]
  neg := by
    have h := rF1 (hl := hl) (hm := hm)
    rw [BB, B_eq, Fin.sum_univ_three]
    simp only [BB] at h
    rw [show B _ (rF l m) (e 0) = 0 from rF0 (hl := hl) (hm := hm),
      show B _ (rF l m) (e 2) = 0 from rF2 (hl := hl) (hm := hm)]
    simpa [rF] using h
  pos := div_pos (by nlinarith [gam_ge hm, (lam_ge hl).1]) (lden hl)

lemma vT : Vert hl hm (rT l m) where
  ch i := by
    fin_cases i
    exacts [(rT0 (hl := hl) (hm := hm)).le, (rT1 (hl := hl) (hm := hm)).le, rT2.le]
  neg := by
    have h := rT2 (hl := hl) (hm := hm)
    rw [BB, B_eq, Fin.sum_univ_three]
    simp only [BB] at h
    rw [show B _ (rT l m) (e 0) = 0 from rT0 (hl := hl) (hm := hm),
      show B _ (rT l m) (e 1) = 0 from rT1 (hl := hl) (hm := hm)]
    simpa [rT] using h
  pos := div_pos (by nlinarith [gam_ge hm, (lam_ge hl).1]) (by norm_num)

variable {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

local notation "a" => cs.simple 0
local notation "b" => cs.simple 1
local notation "c" => cs.simple 2

/-- `⟨a, c⟩` -/
def F : Subgroup W := Subgroup.closure {a, c}
/-- `⟨a, b⟩` -/
def T : Subgroup W := Subgroup.closure {a, b}

lemma aF : a ∈ F cs := Subgroup.subset_closure (by simp)
lemma cF : c ∈ F cs := Subgroup.subset_closure (by simp)
lemma aT : a ∈ T cs := Subgroup.subset_closure (by simp)
lemma bT : b ∈ T cs := Subgroup.subset_closure (by simp)

lemma F_eq : F cs = Subgroup.closure (cs.simple '' {0, 2}) := by rw [F, Set.image_pair]
lemma T_eq : T cs = Subgroup.closure (cs.simple '' {0, 1}) := by rw [T, Set.image_pair]

lemma F0 : ∀ i ∈ ({0, 2} : Set (Fin 3)), B (triM l m hl hm) (rF l m) (e i) = 0 := by
  rintro i (rfl | rfl)
  exacts [rF0 (hl := hl) (hm := hm), rF2 (hl := hl) (hm := hm)]
lemma T0 : ∀ i ∈ ({0, 1} : Set (Fin 3)), B (triM l m hl hm) (rT l m) (e i) = 0 := by
  rintro i (rfl | rfl)
  exacts [rT0 (hl := hl) (hm := hm), rT1 (hl := hl) (hm := hm)]

lemma F_fix {x : W} (hx : x ∈ F cs) : ρ cs x (rF l m) = rF l m := simple_fix cs F0 (F_eq cs ▸ hx)

/-! ### words -/

lemma aa (x : W) : a * (a * x) = x := by simp
lemma bb (x : W) : b * (b * x) = x := by simp
lemma cc (x : W) : c * (c * x) = x := by simp
lemma br : a * (b * a) = b * (a * b) := by
  have h := cs.simple_mul_simple_pow 0 1
  have h' : (a * b) ^ 3 = 1 := by simpa [triM] using h
  have : a * (b * a) * (b * (a * b)) = 1 := by rw [← h']; simp [pow_succ, mul_assoc]
  have h2 := eq_inv_of_mul_eq_one_left this
  rw [h2]; simp [mul_assoc]
lemma br' (x : W) : a * (b * (a * x)) = b * (a * (b * x)) := by
  have := congrArg (· * x) (br cs); simpa [mul_assoc] using this

/-- An element that fixes the plane of a face of the chamber is trivial. -/
lemma stab0 {g : W} (h1 : ρ cs g (q l m) = q l m) (h2 : ρ cs g (rF l m) = rF l m)
    (h3 : ρ cs g (e 2) = e 2) : g = 1 := by
  have k1 : (q l m : V) = e 0 + mu l m • e 1 + nu l m • e 2 := by
    ext i; fin_cases i <;> simp [q, e]
  have k2 : (rF l m : V) = rF l m 0 • e 0 + e 1 + rF l m 2 • e 2 := by
    ext i; fin_cases i <;> simp [rF, e]
  have hp : 1 < rF l m 0 := by
    simp only [rF, Matrix.cons_val_zero]
    rw [lt_div_iff₀ (lden hl)]; nlinarith [gam_ge hm, (lam_ge hl).1, (lam_ge hl).2]
  have hd : rF l m 0 * mu l m - 1 ≠ 0 := by nlinarith [mu_gt hl hm]
  have k3 : (e 1 : V) = (rF l m 0 * mu l m - 1)⁻¹ • (rF l m 0 • q l m - rF l m -
      (rF l m 0 * nu l m - rF l m 2) • e 2) := by
    rw [eq_inv_smul_iff₀ hd]
    conv_rhs => rw [k1]; enter [1, 2]; rw [k2]
    module
  have h4 : ρ cs g (e 1) = e 1 := by
    rw [k3, map_smul, map_sub, map_sub, map_smul, map_smul, h1, h2, h3]
  have k4 : (e 0 : V) = q l m - mu l m • e 1 - nu l m • e 2 := by rw [k1]; module
  refine faithful cs fun i => ?_
  fin_cases i
  · change ρ cs g (e 0) = e 0
    rw [k4, map_sub, map_sub, map_smul, map_smul, h1, h3, h4]
  · exact h4
  · exact h3

lemma stab {d : W} (hd : d ∈ D cs) (h : ρ cs d (rF l m) = rF l m) : d = 1 ∨ d = c := by
  have hq := D_fix cs hd
  set X := ρ cs d (e 2) with hX
  have x0 : X 0 = 0 := by rw [hX, D0 cs hd]; simp [e]
  have e1 : BB hl hm (rF l m) X = 0 := by
    have := B_ρ cs d (rF l m) (e 2)
    rw [h] at this
    exact this.trans rF2
  have x1 : X 1 = 0 := by
    rw [BB, B_eq, Fin.sum_univ_three, x0,
      show B _ (rF l m) (e 2) = 0 from rF2 (hl := hl) (hm := hm)] at e1
    have := rF1 (hl := hl) (hm := hm)
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_eq_zero] at e1
    exact e1.resolve_right this.ne
  have x2 : X 2 * X 2 = 1 := by
    have : BB hl hm X X = 1 := by
      rw [hX, BB, B_ρ, show B _ _ _ = _ from Be2 _]; simp [e]
    rw [B3, x0, x1] at this; linarith
  rcases mul_self_eq_one_iff.1 x2 with h2 | h2
  · left
    refine stab0 cs hq h ?_
    rw [← hX]; ext i; fin_cases i <;> simp [x0, x1, h2, e]
  · right
    have : c * d = 1 := by
      refine stab0 cs (D_fix cs (mul_mem (cD cs) hd)) ?_ ?_
      · rw [ρ_mul, h]; exact F_fix cs (cF cs)
      · rw [ρ_mul, ← hX, ρc]
        ext i; fin_cases i <;> simp [x0, x1, h2, e]
    have := eq_inv_of_mul_eq_one_right this
    rwa [cs.inv_simple] at this

lemma DF {d : W} (hd : d ∈ D cs) (h : d ∈ F cs) : d = 1 ∨ d = c := stab cs hd (F_fix cs h)

/-- `ρ d r` for a centre `r` and `d ∈ D` -/
lemma up_D {d : W} (hd : d ∈ D cs) : ρ cs d (rF l m) 0 = rF l m 0 ∧ rF l m 1 ≤ ρ cs d (rF l m) 1 ∧
    rF l m 2 ≤ ρ cs d (rF l m) 2 :=
  ⟨D0 cs hd _, up cs (vF (hl := hl) (hm := hm)).ch d 1, up cs (vF (hl := hl) (hm := hm)).ch d 2⟩

/-- `D` and `aD` are together on the face `F` only. -/
lemma edge {d d' x : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hx : x ∈ F cs) (h : d * x = a * d') :
    d = 1 ∨ d = c := by
  have h1 := onC_of cs F0 hd' (F_eq cs ▸ hx) h
  have h2 := onC_of cs F0 (g := 1) (h := d) hd (one_mem _) (by simp)
  have hk := kap_pos hl hm
  obtain ⟨u0, u1, u2⟩ := up_D cs hd
  unfold OnC at h1 h2
  rw [aq, BB, B_add, B_smul] at h1
  rw [ρ_one] at h2
  simp only [BB] at h1 h2
  have h3 : BB hl hm (ρ cs d (rF l m)) (e 0) = 0 := by
    rw [BB, B_symm]
    have : 2 * kap l m * B (triM l m hl hm) (e 0) (ρ cs d (rF l m)) = 0 := by linarith
    simpa [hk.ne'] using this
  have h4 := rF0 (hl := hl) (hm := hm)
  rw [Be0] at h3 h4
  have hL := (lam_ge hl).1
  refine stab cs hd (funext fun i => ?_)
  fin_cases i
  · exact u0
  · change ρ cs d (rF l m) 1 = rF l m 1
    exact le_antisymm (by nlinarith) u1
  · change ρ cs d (rF l m) 2 = rF l m 2
    exact le_antisymm (by nlinarith) u2

/-- `aD` and `caD` are together on the face `F` only. -/
lemma edge' {d d' x : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hx : x ∈ F cs) (h : a * d * x = c * a * d') :
    d = 1 ∨ d = c := by
  have hy : c * a = tau cs ^ (-1 : ℤ) * a * b := by simp [tau, mul_assoc]
  have h1 : OnC cs (rF l m) a (a * d) := onC_of cs F0 hd (one_mem _) (by simp)
  have h2 : OnC cs (rF l m) (tau cs ^ (-1 : ℤ) * a) (a * d) :=
    onC_of cs F0 (mul_mem (bD cs) hd') (F_eq cs ▸ hx) (by rw [h, hy, mul_assoc])
  have h3 := (near cs vF (i := 1) (j := -1) (Or.inr ⟨0, by simp, by norm_num⟩)
    (Or.inr ⟨-1, rfl, by norm_num⟩) h1 h2).2 (by norm_num)
  have h0 : zet l m ≠ 0 := by linarith [zet_gt hl hm]
  have h4 : BB hl hm (ρ cs (a * d) (rF l m)) (e 2) = 0 := by
    norm_num [p1, p2, v1, v2, Bv] at h3
    rcases h3 with h3 | h3
    · have h5 := zet_gt hl hm
      have h6 : (zet l m)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h5
      linarith
    · rwa [ρ_mul]
  obtain ⟨u0, u1, u2⟩ := up_D cs hd
  have r0 := rF0 (hl := hl) (hm := hm)
  have r2 := rF2 (hl := hl) (hm := hm)
  have nn : BB hl hm (ρ cs d (rF l m)) (ρ cs d (rF l m)) = BB hl hm (rF l m) (rF l m) := B_ρ cs _ _ _
  rw [ρ_mul, ρa, Be2] at h4
  rw [Be0] at r0
  rw [Be2] at r2
  rw [B3, B3] at nn
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h4
  have hL := lam_ge hl
  have hG := gam_ge hm
  set Y := ρ cs d (rF l m) with hY
  have k1 : (Y 2 - rF l m 2) * (1 - 2 * lam l ^ 2) = (Y 1 - rF l m 1) * (gam m + lam l) := by
    rw [u0] at h4; linear_combination h4 - r2 - 2 * lam l * r0
  have k2 : Y 1 - rF l m 1 = 0 := by
    have : 0 ≤ (Y 2 - rF l m 2) * (2 * lam l ^ 2 - 1) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ (Y 1 - rF l m 1) * (gam m + lam l) := mul_nonneg (by linarith) (by linarith)
    have h0 : (Y 1 - rF l m 1) * (gam m + lam l) = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_right (by linarith)
  have k3 : (Y 2 - rF l m 2) ^ 2 = 0 := by
    have k2' : Y 1 = rF l m 1 := by linarith
    rw [u0, k2'] at nn
    linear_combination nn - 2 * (Y 2 - rF l m 2) * r2
  refine stab cs hd (funext fun i => ?_)
  rw [← hY]
  fin_cases i
  · exact u0
  · change Y 1 = rF l m 1; linarith
  · change Y 2 = rF l m 2; have := pow_eq_zero_iff (two_ne_zero) |>.1 k3; linarith

/-! ### the lists -/

/-- the elements `τⁿ` and `τⁿa` -/
def Lp (z : W) : Prop := ∃ n : ℤ, z = tau cs ^ n ∨ z = tau cs ^ n * a

lemma near' {r : V} (hr : Vert hl hm r) {z h : W} {i j : ℤ} {z' : W} (hz : OnLoop cs z i)
    (hz' : OnLoop cs z' j) (hc : OnC cs r z h) (hc' : OnC cs r z' h) : i ≤ j + 2 ∧ j ≤ i + 2 :=
  ⟨(near cs hr hz hz' hc hc').1, (near cs hr hz' hz hc' hc).1⟩

lemma lp1 : OnLoop cs 1 0 := Or.inl ⟨0, by simp, by simp⟩
lemma lpa : OnLoop cs a 1 := Or.inr ⟨0, by simp, by simp⟩

/-- the loop elements at positions `-2, …, 3` -/
lemma list1 {z : W} {j : ℤ} (hz : OnLoop cs z j) :
    (j = 0 → z = 1) ∧ (j = 1 → z = a) ∧ (j = -1 → z = c * (a * b)) ∧ (j = 2 → z = b * (a * (b * c))) ∧
    (j = -2 → z = c * (b * (a * b))) ∧ (j = 3 → z = b * (a * (b * (c * a)))) := by
  have t1 : tau cs = b * (a * (b * c)) := by simp [tau, mul_assoc, br' cs]
  have t2 : (tau cs)⁻¹ = c * (b * (a * b)) := by rw [t1]; simp [mul_assoc]
  have hk : ∀ n : ℤ, (n = 0 ∨ n = 1 ∨ n = -1) → tau cs ^ n =
      if n = 0 then 1 else if n = 1 then b * (a * (b * c)) else c * (b * (a * b)) := by
    rintro n (rfl | rfl | rfl)
    · simp
    · simp [t1]
    · simp [t2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> rcases hz with ⟨n, rfl, h⟩ | ⟨n, rfl, h⟩ <;>
    first
    | omega
    | (rw [hk n (by omega)]
       rcases (show n = 0 ∨ n = 1 ∨ n = -1 by omega) with rfl | rfl | rfl <;>
         first
         | omega
         | (simp [mul_assoc, br cs]))

lemma ne_bc : b ≠ c := fun h => by
  have h1 := val_b cs; have h2 := val_c cs; rw [h, h2] at h1; linarith [(lam_ge hl).2]
lemma bc_ne : b * c ≠ 1 := fun h => by
  have := val_bc cs; rw [h, val_one] at this; linarith
lemma cb_ne : c * b ≠ 1 := fun h => bc_ne cs (by simpa using congrArg (·⁻¹) h)
lemma bcb_ne : b * c * b ≠ 1 ∧ b * c * b ≠ c := by
  constructor <;> intro h
  · exact c_ne cs (by simpa [mul_assoc] using congrArg (fun x => b * x * b) h)
  · have h1 : val cs (b * c * b) = 2 * lam l ^ 2 := by rw [h, val_c]
    rw [val_eq] at h1; simp [ρ_mul, ρb, ρc, e] at h1
    nlinarith [gam_ge hm, (lam_ge hl).1]

/-- **Triples.** If two different points of the loop are on a triple, it is one of the loop. -/
theorem loop_triple {u z' d d' : W} (hu : u = 1 ∨ u = a) (hz : Lp cs z') (hd : d ∈ D cs)
    (hd' : d' ∈ D cs) (h : u * d * a = z' * d') : ∃ k : ℤ, (tau cs ^ k)⁻¹ * (u * d) ∈ T cs := by
  obtain ⟨j, hz⟩ : ∃ j, OnLoop cs z' j := by
    obtain ⟨n, rfl | rfl⟩ := hz
    exacts [⟨_, Or.inl ⟨n, rfl, rfl⟩⟩, ⟨_, Or.inr ⟨n, rfl, rfl⟩⟩]
  have c1 : OnC cs (rT l m) u (u * d) := onC_of cs T0 hd (one_mem _) (by simp)
  have c2 : OnC cs (rT l m) z' (u * d) := onC_of cs T0 hd' (T_eq cs ▸ aT cs) h
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := list1 cs hz
  have hbD := bD cs
  have hcD := cD cs
  -- `d` is determined by a neighbour
  have fx : ∀ x ∈ D cs, a * (x⁻¹ * d) * a ∈ D cs → d = x := fun x hx hy =>
    (inv_mul_eq_one.1 (fix_aD cs (mul_mem (inv_mem hx) hd) hy)).symm
  have hk := kap_pos hl hm
  have hta : ∀ x ∈ D cs, ht cs (x * a) = 1 + 2 * kap l m := fun x hx => by
    unfold ht; rw [ρ_mul, D0 cs hx, aq]; simp [q, e]
  have htc : 1 + 2 * kap l m < ht cs (a * c * a) := by
    rw [ht_ada cs c hcD, val_c]; nlinarith [(lam_ge hl).2]
  rcases hu with rfl | rfl
  · obtain ⟨n1, n2⟩ := near' cs vT (lp1 cs) hz c1 c2
    have : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with hj | hj | hj | hj | hj
    · rw [l4 hj, one_mul] at h
      have := fx (c * b) (mul_mem hcD hbD) (by
        rw [show a * ((c * b)⁻¹ * d) * a = a * (b * (c * (d * a))) by simp [mul_assoc], h]
        simpa [mul_assoc, br' cs] using mul_mem hbD hd')
      refine ⟨-1, ?_⟩
      subst this
      have e : (tau cs ^ (-1 : ℤ))⁻¹ * (1 * (c * b)) = a * b * a * b := by simp [tau, mul_assoc]
      rw [e]; exact mul_mem (mul_mem (mul_mem (aT cs) (bT cs)) (aT cs)) (bT cs)
    · rw [l2 hj, one_mul] at h
      have := fx c hcD (by
        rw [show a * (c⁻¹ * d) * a = a * (c * (d * a)) by simp [mul_assoc], h]
        rw [show a * (c * (c * (a * b) * d')) = b * d' by simp [mul_assoc]]
        exact mul_mem hbD hd')
      refine ⟨-1, ?_⟩
      subst this
      have e : (tau cs ^ (-1 : ℤ))⁻¹ * (1 * c) = a * b * a := by simp [tau, mul_assoc]
      rw [e]; exact mul_mem (mul_mem (aT cs) (bT cs)) (aT cs)
    · rw [l0 hj, one_mul, one_mul] at h
      exact absurd ((Subgroup.mul_mem_cancel_left _ hd).1 (h ▸ hd')) (a_notMem cs)
    · rw [l1 hj, one_mul] at h
      have := fx 1 (one_mem _) (by
        rw [show a * (1⁻¹ * d) * a = a * (d * a) by simp [mul_assoc], h]; simpa using hd')
      exact ⟨0, by simp [this, one_mem]⟩
    · rw [l3 hj, one_mul] at h
      have := fx b hbD (by
        rw [show a * (b⁻¹ * d) * a = a * (b * (d * a)) by simp [mul_assoc], h]
        simpa [mul_assoc, br' cs] using mul_mem hbD (mul_mem hcD hd'))
      exact ⟨0, by simp [this, bT cs]⟩
  · obtain ⟨n1, n2⟩ := near' cs vT (lpa cs) hz c1 c2
    have : j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with hj | hj | hj | hj | hj
    · exfalso
      rw [l2 hj] at h
      have e : d * a = a * c * a * (b * d') := by
        rw [← aa cs (d * a), ← mul_assoc a d, h]; simp [mul_assoc]
      have := hta d hd
      rw [e, ht_mul_D cs _ (mul_mem hbD hd')] at this; linarith
    · rw [l0 hj, one_mul] at h
      have := fx 1 (one_mem _) (by simpa [h] using hd')
      exact ⟨0, by simp [this, aT cs]⟩
    · rw [l1 hj, mul_assoc] at h
      have := mul_left_cancel h
      exact absurd ((Subgroup.mul_mem_cancel_left _ hd).1 (this ▸ hd')) (a_notMem cs)
    · rw [l3 hj] at h
      have := fx b hbD (by
        rw [show a * (b⁻¹ * d) * a = a * (b * (a * (a * d * a))) by simp [mul_assoc], h]
        simpa [mul_assoc, br' cs] using mul_mem hcD hd')
      exact ⟨0, by simpa [this] using mul_mem (aT cs) (bT cs)⟩
    · exfalso
      rw [l5 hj] at h
      have e : b * d * a = a * c * a * d' := by
        rw [show b * d * a = b * (a * (a * d * a)) by simp [mul_assoc], h]
        have : b * (a * (b * (a * (b * (c * a)) * d'))) = a * c * a * d' := by
          simp [mul_assoc, br' cs]
        simpa [mul_assoc, br' cs] using this
      have := hta (b * d) (mul_mem hbD hd)
      rw [e, ht_mul_D cs _ hd'] at this; linarith

/-- **Faces.** If two different points of the loop are on a face, it is `τᵏF` or `τᵏbF`. -/
theorem loop_face {u z' d d' x : W} (hu : u = 1 ∨ u = a) (hz : Lp cs z') (hd : d ∈ D cs)
    (hd' : d' ∈ D cs) (hx : x ∈ F cs) (h : u * d * x = z' * d') : (x = 1 ∨ x = c) ∨
    (∃ k : ℤ, (tau cs ^ k)⁻¹ * (u * d) ∈ F cs) ∨ ∃ k : ℤ, (tau cs ^ k * b)⁻¹ * (u * d) ∈ F cs := by
  obtain ⟨j, hz⟩ : ∃ j, OnLoop cs z' j := by
    obtain ⟨n, rfl | rfl⟩ := hz
    exacts [⟨_, Or.inl ⟨n, rfl, rfl⟩⟩, ⟨_, Or.inr ⟨n, rfl, rfl⟩⟩]
  have c1 : OnC cs (rF l m) u (u * d) := onC_of cs F0 hd (one_mem _) (by simp)
  have c2 : OnC cs (rF l m) z' (u * d) := onC_of cs F0 hd' (F_eq cs ▸ hx) h
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := list1 cs hz
  have hbD := bD cs
  have hcD := cD cs
  have haF := aF cs
  have hcF := cF cs
  have h1c : ∀ y, y = 1 ∨ y = c → y ∈ F cs := by
    rintro y (rfl | rfl); exacts [one_mem _, hcF]
  rcases hu with rfl | rfl
  · obtain ⟨n1, n2⟩ := near' cs vF (lp1 cs) hz c1 c2
    have : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with hj | hj | hj | hj | hj
    · rw [l4 hj, one_mul] at h
      have := h1c _ (edge cs (d := b * c * d) (d' := b * d') (mul_mem (mul_mem hbD hcD) hd) (mul_mem hbD hd') hx (by
        rw [show b * c * d * x = b * (c * (d * x)) by simp [mul_assoc], h]; simp [mul_assoc]))
      refine Or.inr (Or.inr ⟨-1, ?_⟩)
      have e : (tau cs ^ (-1 : ℤ) * b)⁻¹ * (1 * d) = a * (b * c * d) := by
        simp [tau, mul_assoc, br' cs]
      rw [e]; exact mul_mem haF this
    · rw [l2 hj, one_mul] at h
      have := h1c _ (edge cs (d := c * d) (d' := b * d') (mul_mem hcD hd) (mul_mem hbD hd') hx (by
        rw [show c * d * x = c * (d * x) by simp [mul_assoc], h]; simp [mul_assoc]))
      exact Or.inr (Or.inl ⟨0, by simpa using mul_mem hcF this⟩)
    · rw [l0 hj, one_mul, one_mul] at h
      exact Or.inl (DF cs ((Subgroup.mul_mem_cancel_left _ hd).1 (h ▸ hd')) hx)
    · rw [l1 hj, one_mul] at h
      exact Or.inr (Or.inl ⟨0, by simpa using h1c _ (edge cs hd hd' hx h)⟩)
    · rw [l3 hj, one_mul] at h
      have := h1c _ (edge cs (d := b * d) (d' := b * (c * d')) (mul_mem hbD hd)
        (mul_mem hbD (mul_mem hcD hd')) hx (by
          rw [show b * d * x = b * (d * x) by simp [mul_assoc], h]; simp [mul_assoc]))
      exact Or.inr (Or.inr ⟨0, by simpa using this⟩)
  · obtain ⟨n1, n2⟩ := near' cs vF (lpa cs) hz c1 c2
    have : j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    -- the face of `τ`
    have hτ : ∀ y, y = b * d → y = 1 ∨ y = c → (tau cs ^ (1 : ℤ))⁻¹ * (a * d) ∈ F cs := by
      intro y hy hy'
      have e : (tau cs ^ (1 : ℤ))⁻¹ * (a * d) = c * (a * (b * d)) := by
        simp [tau, mul_assoc, br' cs]
      rw [e, ← hy]; exact mul_mem hcF (mul_mem haF (h1c _ hy'))
    rcases this with hj | hj | hj | hj | hj
    · rw [l2 hj] at h
      have := h1c _ (edge' cs (d' := b * d') hd (mul_mem hbD hd') hx (by rw [h]; simp [mul_assoc]))
      exact Or.inr (Or.inl ⟨0, by simpa using mul_mem haF this⟩)
    · rw [l0 hj, one_mul] at h
      have := h1c _ (edge cs hd hd' hx (by rw [← h]; simp [mul_assoc]))
      exact Or.inr (Or.inl ⟨0, by simpa using mul_mem haF this⟩)
    · rw [l1 hj, mul_assoc] at h
      have := mul_left_cancel h
      exact Or.inl (DF cs ((Subgroup.mul_mem_cancel_left _ hd).1 (this ▸ hd')) hx)
    · rw [l3 hj] at h
      have := edge cs (d := b * d) (d' := c * d') (mul_mem hbD hd) (mul_mem hcD hd') hx (by
        rw [show b * d * x = b * (a * (a * d * x)) by simp [mul_assoc], h]; simp [mul_assoc, br' cs])
      exact Or.inr (Or.inl ⟨1, hτ _ rfl this⟩)
    · rw [l5 hj] at h
      have := edge' cs (d := b * d) (d' := d') (mul_mem hbD hd) hd' hx (by
        rw [show a * (b * d) * x = a * (b * (a * (a * d * x))) by simp [mul_assoc], h]
        simp [mul_assoc, br' cs])
      exact Or.inr (Or.inl ⟨1, hτ _ rfl this⟩)

/-- the points of the loop on the face `F` -/
theorem loop_F {z' d' x : W} (hz : Lp cs z') (hd' : d' ∈ D cs) (hx : x ∈ F cs) (h : x = z' * d') :
    x = 1 ∨ x = c ∨ x = a ∨ x = a * c ∨ x = c * a ∨ x = c * a * c := by
  obtain ⟨j, hz⟩ : ∃ j, OnLoop cs z' j := by
    obtain ⟨n, rfl | rfl⟩ := hz
    exacts [⟨_, Or.inl ⟨n, rfl, rfl⟩⟩, ⟨_, Or.inr ⟨n, rfl, rfl⟩⟩]
  have c1 : OnC cs (rF l m) 1 1 := onC_of cs F0 (one_mem _) (one_mem _) rfl
  have c2 : OnC cs (rF l m) z' 1 := onC_of cs F0 hd' (F_eq cs ▸ hx) (by rw [one_mul, h])
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := list1 cs hz
  have hbD := bD cs
  have hcD := cD cs
  have haF := aF cs
  have hcF := cF cs
  obtain ⟨n1, n2⟩ := near' cs vF (lp1 cs) hz c1 c2
  have : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with hj | hj | hj | hj | hj
  · rw [l4 hj] at h
    rcases edge cs (d := b * c) (d' := b * d') (mul_mem hbD hcD) (mul_mem hbD hd') hx (by
      rw [h]; simp [mul_assoc]) with h' | h'
    · exact absurd h' (bc_ne cs)
    · exact absurd (by simpa using h') (b_ne cs)
  · rw [l2 hj] at h
    have e : a * c * x = b * d' := by rw [h]; simp [mul_assoc]
    have hx' : x = c * (a * (a * c * x)) := by simp [mul_assoc]
    rcases DF cs (d := a * c * x) (e ▸ mul_mem hbD hd') (mul_mem (mul_mem haF hcF) hx) with h' | h'
    · rw [h'] at hx'; right; right; right; right; left; simpa using hx'
    · rw [h'] at hx'; right; right; right; right; right; simpa [mul_assoc] using hx'
  · rw [l0 hj, one_mul] at h
    rcases DF cs (h ▸ hd') hx with h' | h'
    exacts [Or.inl h', Or.inr (Or.inl h')]
  · rw [l1 hj] at h
    have e : a * x = d' := by rw [h]; simp
    have hx' : x = a * (a * x) := by simp
    rcases DF cs (d := a * x) (e ▸ hd') (mul_mem haF hx) with h' | h'
    · rw [h'] at hx'; right; right; left; simpa using hx'
    · rw [h'] at hx'; right; right; right; left; exact hx'
  · rw [l3 hj] at h
    rcases edge cs (d := b) (d' := b * (c * d')) hbD (mul_mem hbD (mul_mem hcD hd')) hx (by
      rw [h]; simp [mul_assoc]) with h' | h'
    · exact absurd h' (b_ne cs)
    · exact absurd h' (ne_bc cs)

/-- the points of the loop on the face `bF` -/
theorem loop_bF {z' d' x : W} (hz : Lp cs z') (hd' : d' ∈ D cs) (hx : x ∈ F cs) (h : b * x = z' * d') :
    x = 1 ∨ x = c ∨ x = a ∨ x = a * c := by
  obtain ⟨j, hz⟩ : ∃ j, OnLoop cs z' j := by
    obtain ⟨n, rfl | rfl⟩ := hz
    exacts [⟨_, Or.inl ⟨n, rfl, rfl⟩⟩, ⟨_, Or.inr ⟨n, rfl, rfl⟩⟩]
  have hbD := bD cs
  have hcD := cD cs
  have haF := aF cs
  have hcF := cF cs
  have c1 : OnC cs (rF l m) 1 b := onC_of cs F0 (d := b) hbD (one_mem _) (by simp)
  have c2 : OnC cs (rF l m) z' b := onC_of cs F0 hd' (F_eq cs ▸ hx) h
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := list1 cs hz
  obtain ⟨n1, n2⟩ := near' cs vF (lp1 cs) hz c1 c2
  have : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with hj | hj | hj | hj | hj
  · rw [l4 hj] at h
    rcases edge cs (d := b * c * b) (d' := b * d') (mul_mem (mul_mem hbD hcD) hbD) (mul_mem hbD hd') hx (by
      rw [mul_assoc, h]; simp [mul_assoc]) with h' | h'
    · exact absurd h' (bcb_ne cs).1
    · exact absurd h' (bcb_ne cs).2
  · rw [l2 hj] at h
    rcases edge cs (d := c * b) (d' := b * d') (mul_mem hcD hbD) (mul_mem hbD hd') hx (by
      rw [mul_assoc, h]; simp [mul_assoc]) with h' | h'
    · exact absurd h' (cb_ne cs)
    · exact absurd (by simpa using h') (b_ne cs)
  · rw [l0 hj, one_mul] at h
    have : x = b * d' := by rw [← h]; simp
    rcases DF cs (this ▸ mul_mem hbD hd') hx with h' | h'
    exacts [Or.inl h', Or.inr (Or.inl h')]
  · rw [l1 hj] at h
    rcases edge cs hbD hd' hx h with h' | h'
    · exact absurd h' (b_ne cs)
    · exact absurd h' (ne_bc cs)
  · rw [l3 hj] at h
    have e : a * x = b * (c * d') := by
      rw [show a * x = a * (b * (b * x)) by simp, h]; simp [mul_assoc]
    have hx' : x = a * (a * x) := by simp
    rcases DF cs (d := a * x) (e ▸ mul_mem hbD (mul_mem hcD hd')) (mul_mem haF hx) with h' | h'
    · rw [h'] at hx'; right; right; left; simpa using hx'
    · rw [h'] at hx'; right; right; right; exact hx'

end Tiling
