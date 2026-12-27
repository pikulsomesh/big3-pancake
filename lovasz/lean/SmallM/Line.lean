import Sparse.Walks
import Explicit.Main

/-! The curve of `SMALL_M.md` for every `|bc| ≥ 5`: a shortest closed walk that does not lift to the
tiling. Here the tiling group is the Coxeter group of the matrix `triM l m`, `l = |ac|`, `m = |bc|`. Two
consequences are used: short relations hold in the Coxeter group (`inj`), and a point off the curve cannot
be joined to the curve by short walks that go round it (`Wind`). -/

namespace SmallM

open HardCase OddOrders Sparse Tits
open NoChainLarge hiding cs
open Tiling hiding nb nxt OnC

universe u

section
variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

include cs in
/-- The tiling has no highest point. -/
lemma infinite_W : Infinite W := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  obtain ⟨g, hg⟩ := Finite.exists_max (ht cs)
  have hbc : cs.simple 1 * cs.simple 2 ∈ D cs := mul_mem (bD cs) (cD cs)
  rcases down cs (one_mem (D cs)) hbc (hg _) (hg _) with h | h | h <;>
  · have h2 := val_bc cs
    have hL := lam_lt hl
    have hL' := lam_ge hl
    try simp only [one_mul] at h
    first
    | (rw [h, val_one] at h2; norm_num at h2)
    | exact c_ne cs (by simpa using h)
    | exact b_ne cs (by simpa using h)

end

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- **No short walks around the curve.** `n + 1` walks with `x 0, …, x n` steps from nodes of the curve, in
this order, to one point; the last starts where the first starts, one turn later. -/
def Wind (a b : G) (D : Subgroup G) {L : ℕ} (y : ZMod L → G) : Prop :=
  ∀ (p : G ⧸ D) (n : ℕ) (t : ℕ → ℤ) (x : ℕ → ℕ), (∀ i ≤ n, Rn (x i) (ndZ a b D y (t i)) (Sum.inl p)) →
    (∀ i < n, t i ≤ t (i + 1) ∧ x i + x (i + 1) + (t (i + 1) - t i) < 2 * L) → t n = t 0 + 2 * L →
    x 0 + x n < 2 * L → False

/-- The curve run through in the other sense. -/
lemma ndZ_rev (H : Pts a b c D) {L : ℕ} {y : ZMod L → G} (g : Geo a b D y) (t : ℤ) :
    ndZ a b D (fun k => y (-k) * a) t = ndZ a b D y (2 - t) := by
  unfold ndZ nod
  by_cases h : t % 2 = 1
  · have h' : (2 - t) % 2 = 1 := by omega
    simp only [h, h', decide_true, ite_true, hx_a H]
    rw [show (2 - t) / 2 = -(t / 2) by omega]; push_cast; rfl
  · have h' : ¬ (2 - t) % 2 = 1 := by omega
    simp only [h, h', decide_false, Bool.false_eq_true, ite_false]
    rw [g.adj, show (2 - t) / 2 = -(t / 2) + 1 by omega]; push_cast; rfl

lemma Wind.rev (H : Pts a b c D) {L : ℕ} {y : ZMod L → G} (g : Geo a b D y) (h : Wind a b D y) :
    Wind a b D fun k => y (-k) * a := by
  intro p n t x h1 h2 h3 h4
  refine h p n (fun i => 2 - t (n - i)) (fun i => x (n - i)) (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
  · rw [← ndZ_rev H g]; exact h1 _ (by omega)
  · obtain ⟨e1, e2⟩ := h2 (n - (i + 1)) (by omega)
    rw [show n - (i + 1) + 1 = n - i by omega] at e1 e2
    beta_reduce; constructor <;> omega
  · beta_reduce; rw [Nat.sub_self, Nat.sub_zero, h3]; ring
  · beta_reduce; rw [Nat.sub_self, Nat.sub_zero]; omega

/-- A walk along a line. -/
lemma line_rn {E : Type u} [Group E] {A B : E} {D' : Subgroup E} {Q : ℤ → Nd A B D'}
    (h : ∀ t, Ed (Q t) (Q (t + 1))) (t : ℤ) (n : ℕ) : Rn n (Q t) (Q (t + n)) := by
  have := rn_seq (q := fun i : ℕ => Q (t + i)) (n := n) (fun i _ => by
    have := h (t + i); rwa [add_assoc] at this) (i := 0) n (by omega)
  simpa using this

theorem _root_.Sparse.Cov.wind {E : Type u} [Group E] {π : E →* G} {A B C : E} (V : Cov π A B C a b c D) {L : ℕ}
    {y : ZMod L → G} (hmin : ∀ k, Op π A B C k → 2 * L ≤ k) {ν : E} {Q : ℤ → Nd A B (Dt B C)}
    (hν : ν ≠ 1) (hν' : π ν = 1) (h1 : ∀ t, Ed (Q t) (Q (t + 1))) (h2 : ∀ t, Q (t + 2 * L) = mv ν (Q t))
    (h3 : ∀ t, V.pn (Q t) = ndZ a b D y t) : Wind a b D y := by
  intro p n t x hx ht hn h0
  have r0 := hx 0 (by omega)
  rw [← h3] at r0
  obtain ⟨z, hz, hzp⟩ := V.lift r0
  have key : ∀ i ≤ n, Rn (x i) (Q (t i)) z := by
    intro i
    induction i with
    | zero => exact fun _ => hz
    | succ i ih =>
      intro hi
      have r1 := ih (by omega)
      have r2 := hx (i + 1) hi
      rw [← h3] at r2
      obtain ⟨z', hz', hzp'⟩ := V.lift r2
      obtain ⟨μ, hμ, rfl⟩ := V.fib (hzp.trans hzp'.symm)
      obtain ⟨g1, g2⟩ := ht i (by omega)
      by_cases hμ1 : μ = 1
      · rwa [hμ1, mv_one] at hz'
      · have r3 := line_rn h1 (t i) (t (i + 1) - t i).toNat
        rw [show t i + ((t (i + 1) - t i).toNat : ℤ) = t (i + 1) by omega] at r3
        have := hmin _ ⟨μ, z, hμ1, hμ, (r1.symm.trans r3).trans hz'⟩
        omega
  have r := key n le_rfl
  rw [hn, h2] at r
  have := hmin _ ⟨ν, _, hν, hν', hz.trans r.symm⟩
  omega

/-- **The curve.** Its length `L` is the least number of letters `a` in a relation that does not hold in the tiling. -/
theorem exists_line [Finite G] (H : Pts a b c D) (hG : NoShort a b D) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hl : 4 ≤ orderOf (a * c)) (hm : 5 ≤ orderOf (b * c)) {W : Type} [Group W]
    (cs : CoxeterSystem (triM (orderOf (a * c)) (orderOf (b * c)) hl hm) W) :
    ∃ (L : ℕ) (y : ZMod L → G) (π : W →* G), 5 ≤ L ∧ Geo a b D y ∧ (¬ ∀ k, y (k + 1) = y k * a * c) ∧
      Wind a b D y ∧ (∀ i, π (cs.simple i) = ![a, b, c] i) ∧ (∀ g, Few cs (L - 1) g → π g = 1 → g = 1) ∧
        ∃ g, Few cs L g ∧ π g = 1 ∧ g ≠ 1 := by
  have xbc : ∀ n : ℤ, χ ((b * c) ^ n) = 1 := fun n => by rw [map_zpow, map_mul, xb, xc]; simp
  have xab : ∀ n : ℤ, χ ((a * b) ^ n) = 1 := fun n => by rw [map_zpow, map_mul, xb, xa]; simp
  have ab3 : (a * b) ^ 3 = 1 := by
    have : (a * b) ^ 3 = (a * b * a) * b * (a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, H.braid, show b * a * b * b * (a * b) = b * a * (b * b) * (a * b) by group, H.b2, mul_one,
      show b * a * (a * b) = b * (a * a) * b by group, H.a2, mul_one, H.b2]
  obtain ⟨π₀, hπ₀⟩ := exists_map hl hm cs H.a2 H.b2 H.c2 ab3 (pow_orderOf_eq_one _) (pow_orderOf_eq_one _)
  have p0 : π₀ (cs.simple 0) = a := hπ₀ 0
  have p1 : π₀ (cs.simple 1) = b := hπ₀ 1
  have p2 : π₀ (cs.simple 2) = c := hπ₀ 2
  let e : W ≃* ULift.{u} W := MulEquiv.ulift.symm
  let π : ULift.{u} W →* G := π₀.comp e.symm.toMonoidHom
  let A := e (cs.simple 0)
  let B := e (cs.simple 1)
  let C := e (cs.simple 2)
  have πe : ∀ w, π (e w) = π₀ w := fun w => by simp [π]
  have pA : π A = a := (πe _).trans p0
  have pB : π B = b := (πe _).trans p1
  have pC : π C = c := (πe _).trans p2
  have A2 : A * A = 1 := by rw [← map_mul, cs.simple_mul_simple_self, map_one]
  have B2 : B * B = 1 := by rw [← map_mul, cs.simple_mul_simple_self, map_one]
  have C2 : C * C = 1 := by rw [← map_mul, cs.simple_mul_simple_self, map_one]
  have AB3 : (A * B) ^ 3 = 1 := by
    rw [← map_mul, ← map_pow, show (cs.simple 0 * cs.simple 1) ^ 3 = 1 by simpa [triM] using cs.simple_mul_simple_pow 0 1, map_one]
  have BCm : (B * C) ^ orderOf (b * c) = 1 := by
    rw [← map_mul, ← map_pow, show (cs.simple 1 * cs.simple 2) ^ orderOf (b * c) = 1 by
      simpa [triM] using cs.simple_mul_simple_pow 1 2, map_one]
  have ACl : (A * C) ^ orderOf (a * c) = 1 := by
    rw [← map_mul, ← map_pow, show (cs.simple 0 * cs.simple 2) ^ orderOf (a * c) = 1 by
      simpa [triM] using cs.simple_mul_simple_pow 0 2, map_one]
  have hgen : ∀ w : W, e w ∈ Subgroup.closure ({A, B, C} : Set (ULift.{u} W)) := by
    intro w
    obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [cs.wordProd_cons, map_mul]
      refine mul_mem (Subgroup.subset_closure ?_) ih
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have V : Cov π A B C a b c D := by
    refine ⟨pA, pB, pC, H.D_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx h
      obtain ⟨n, rfl | rfl⟩ := (HardCase.mem_dihedral B2 C2).1 hx
      · rw [map_zpow, map_mul, pB, pC] at h
        obtain ⟨k, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.2 h
        rw [zpow_mul, zpow_natCast, BCm, one_zpow]
      · have h1 := congrArg χ h
        rw [map_mul π, map_zpow, map_mul π, pB, pC, map_mul χ, xbc, xc, map_one] at h1
        exact absurd h1 (by decide)
    · intro x hx h
      obtain ⟨n, rfl | rfl⟩ := (HardCase.mem_dihedral A2 B2).1 hx
      · rw [map_zpow, map_mul, pA, pB] at h
        have h3 : orderOf (a * b) = 3 := by
          have := Fact.mk Nat.prime_three
          refine orderOf_eq_prime ab3 fun h' => H.a_notMem ?_
          rw [mul_eq_one_iff_eq_inv.1 h']; exact D.inv_mem H.b_mem
        have := orderOf_dvd_iff_zpow_eq_one.2 h
        rw [h3] at this
        obtain ⟨k, rfl⟩ := this
        rw [zpow_mul, zpow_natCast, AB3, one_zpow]
      · have h1 := congrArg χ h
        rw [map_mul π, map_zpow, map_mul π, pA, pB, map_mul χ, xab, xb, map_one] at h1
        exact absurd h1 (by decide)
    · rw [eq_top_iff]
      intro x _
      have := hgen (e.symm x)
      rwa [e.apply_symm_apply] at this
    · have := infinite_W cs
      obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite π₀
      refine ⟨e (x⁻¹ * y), fun h' => hxy ?_, by rw [πe, map_mul, map_inv, h, inv_mul_cancel]⟩
      exact inv_mul_eq_one.1 (e.injective (h'.trans (map_one e).symm))
    · intro n h
      obtain ⟨k, rfl⟩ := orderOf_dvd_of_pow_eq_one h
      rw [pow_mul, ACl, one_pow]
  obtain ⟨L, y, h1, h2, h3, h4, ν, Q, h5, h6, h7, h8, h9⟩ := V.geo_line H hG
  refine ⟨L, y, π₀, h1, h2, h3, V.wind h4 h5 h6 h7 h8 h9, hπ₀, ?_, ?_⟩
  rotate_left
  · -- the word of the curve
    have eD : ∀ x ∈ Dt B C, e.symm x ∈ Tiling.D cs := by
      have : Dt B C ≤ (Tiling.D cs).map e.toMonoidHom := by
        rw [Subgroup.closure_le]
        rintro y (rfl | rfl)
        exacts [⟨_, Tiling.bD cs, rfl⟩, ⟨_, Tiling.cD cs, rfl⟩]
      intro x hx
      obtain ⟨w, hw, rfl⟩ := this hx
      simpa using hw
    have eT : ∀ x ∈ Subgroup.closure {A, B}, e.symm x ∈ Tiling.T cs := by
      have : Subgroup.closure {A, B} ≤ (Tiling.T cs).map e.toMonoidHom := by
        rw [Subgroup.closure_le]
        rintro y (rfl | rfl)
        exacts [⟨_, Tiling.aT cs, rfl⟩, ⟨_, Tiling.bT cs, rfl⟩]
      intro x hx
      obtain ⟨w, hw, rfl⟩ := this hx
      simpa using hw
    obtain ⟨x, hx⟩ : ∃ x : ULift.{u} W, Q 0 = Sum.inl (x : ULift.{u} W ⧸ Dt B C) := by
      rcases nd_cases (Q 0) with h | ⟨x, h⟩
      · exact h
      · have := h9 0
        rw [h, V.pn_hx] at this
        simp [ndZ, nod] at this
    have st : ∀ n : ℕ, ∃ w, Few cs n w ∧ Q (2 * n) = Sum.inl ((x * e w : ULift.{u} W) : ULift.{u} W ⧸ Dt B C) := by
      intro n
      induction n with
      | zero => exact ⟨1, Few.one, by rw [map_one, mul_one]; simpa using hx⟩
      | succ n ih =>
        obtain ⟨w, hw, hQ⟩ := ih
        have e1 := h7 (2 * n)
        have e2 := h7 (2 * n + 1)
        rw [hQ] at e1
        rcases hq1 : Q (2 * n + 1) with u | u
        · rw [hq1] at e1; exact e1.elim
        rcases hq2 : Q (2 * n + 1 + 1) with v | v
        swap
        · rw [hq1, hq2] at e2; exact e2.elim
        rw [hq1] at e1 e2
        rw [hq2] at e2
        obtain ⟨X, hX, hXu⟩ := (e1 : Inc _ u)
        obtain ⟨Y, hY, hYu⟩ := (e2 : Inc v u)
        have d1 := eD _ (QuotientGroup.eq.1 hX.symm)
        have d2 := eT _ (QuotientGroup.eq.1 (hXu.trans hYu.symm))
        refine ⟨w * (e.symm ((x * e w)⁻¹ * X) * e.symm (X⁻¹ * Y)), hw.mul ((Few.ofD d1).mul (Few.ofT d2) |>.mono (by omega)), ?_⟩
        rw [show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = 2 * n + 1 + 1 by push_cast; ring, hq2, ← hY]
        congr 2
        rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]; group
    obtain ⟨w, hw, hQ⟩ := st L
    have h10 := h8 0
    rw [zero_add, hQ, hx, mv_pt] at h10
    have h11 := QuotientGroup.eq.1 (Sum.inl.inj h10)
    have d := eD _ h11
    refine ⟨w * e.symm ((x * e w)⁻¹ * (ν * x)), (hw.mul (Few.ofD d)).mono (by omega), ?_, fun h => h5 ?_⟩
    · rw [← πe, map_mul, e.apply_symm_apply, show e w * ((x * e w)⁻¹ * (ν * x)) = x⁻¹ * ν * x by group, map_mul, map_mul, h6,
        mul_one, ← map_mul, inv_mul_cancel, map_one]
    · have h12 := congrArg e h
      rw [map_mul, e.apply_symm_apply, map_one, show e w * ((x * e w)⁻¹ * (ν * x)) = x⁻¹ * ν * x by group] at h12
      calc ν = x * (x⁻¹ * ν * x) * x⁻¹ := by group
        _ = 1 := by rw [h12]; group
  have walk : ∀ ω : List (Fin 3), ∀ x : ULift.{u} W, Rn (2 * ω.count 0)
      (Sum.inl (x : ULift.{u} W ⧸ Dt B C) : Nd A B (Dt B C)) (Sum.inl ((x * e (cs.wordProd ω) : ULift.{u} W) : ULift.{u} W ⧸ Dt B C)) := by
    intro ω
    induction ω with
    | nil => intro x; rw [cs.wordProd_nil, map_one, mul_one]; exact ⟨.nil, rfl⟩
    | cons i ω ih =>
      intro x
      have h := ih (x * e (cs.simple i))
      rw [cs.wordProd_cons, map_mul, ← mul_assoc]
      by_cases hi : i = 0
      · subst hi
        rw [List.count_cons_self]
        have r1 : Rn 1 (Sum.inl (x : ULift.{u} W ⧸ Dt B C) : Nd A B (Dt B C)) (Sum.inr (hx A B x)) := rn_one (inc_mk x)
        have r2 : Rn 1 (Sum.inr (hx A B x) : Nd A B (Dt B C)) (Sum.inl ((x * A : ULift.{u} W) : ULift.{u} W ⧸ Dt B C)) :=
          rn_one (show Inc _ _ from ⟨x * A, rfl, QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))⟩)
        have := (r1.trans r2).trans h
        rwa [show 1 + 1 + 2 * List.count 0 ω = 2 * (List.count 0 ω + 1) by ring] at this
      · rw [List.count_cons_of_ne (fun h => hi h)]
        rwa [QuotientGroup.mk_mul_of_mem x (show e (cs.simple i) ∈ Dt B C from Subgroup.subset_closure (by
          fin_cases i
          · exact absurd rfl hi
          · exact Or.inl rfl
          · exact Or.inr rfl))] at h
  rintro g ⟨ω, hω, rfl⟩ hg
  by_contra hne
  have h := walk ω 1
  rw [one_mul] at h
  have := h4 _ ⟨e (cs.wordProd ω), Sum.inl ((1 : ULift.{u} W) : ULift.{u} W ⧸ Dt B C), fun h' => hne (e.injective (h'.trans (map_one e).symm)), by rw [πe, hg], by
    rw [mv_pt, mul_one]; exact h⟩
  omega

end

end SmallM
