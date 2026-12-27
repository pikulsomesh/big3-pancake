import Sparse.Short

/-! The tiling group as a group of pairs, and the walks without sharp turns in `G`
(`SPARSE.md`, section 7 (c)). -/

namespace Sparse

open HardCase OddOrders NoChainLarge

universe u

/-- **Different short walks without sharp turns have different ends.** -/
def Spr {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (L : ℕ) : Prop :=
  ∀ l l' : List G, l.length = l'.length → 2 * l.length < L → (∀ d ∈ l, d ∈ D) → (∀ d ∈ l', d ∈ D) →
    (∀ d ∈ l.tail, ¬ Near b c 2 d) → (∀ d ∈ l'.tail, ¬ Near b c 2 d) →
    ((ev a l : G) : G ⧸ D) = ev a l' → l = l'

section
variable {E G : Type u} [Group E] [Group G] {π : E →* G} {A B C : E} {a b c : G} {D : Subgroup G}

lemma Cov.map_ev (V : Cov π A B C a b c D) (l : List E) : π (ev A l) = ev a (l.map π) := by
  induction l with
  | nil => simp [ev]
  | cons d l ih => simp only [ev, List.map_cons, map_mul, V.hA, ih]

lemma ev_walk (x : E) (l : List E) (h : ∀ d ∈ l, d ∈ Dt B C) :
    Rn (2 * l.length) (Sum.inl (x : E ⧸ Dt B C) : Nd A B (Dt B C))
      (Sum.inl ((x * ev A l : E) : E ⧸ Dt B C)) := by
  induction l generalizing x with
  | nil => rw [ev, mul_one]; exact ⟨.nil, rfl⟩
  | cons d l ih =>
    have h1 := ih (x * d * A) fun d hd => h d (by simp [hd])
    have h2 : Rn 1 (Sum.inl (x : E ⧸ Dt B C) : Nd A B (Dt B C)) (Sum.inr (hx A B (x * d))) :=
      rn_one ⟨x * d, QuotientGroup.mk_mul_of_mem _ (h d (by simp)), rfl⟩
    have h3 : Rn 1 (Sum.inr (hx A B (x * d)) : Nd A B (Dt B C)) (Sum.inl ((x * d * A : E) : E ⧸ Dt B C)) :=
      rn_one ⟨x * d * A, rfl, QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))⟩
    have h4 := (h2.trans h3).trans h1
    rw [show x * d * A * ev A l = x * ev A (d :: l) by simp only [ev, mul_assoc]] at h4
    rw [List.length_cons, show 2 * (l.length + 1) = 1 + 1 + 2 * l.length by ring]
    exact h4

lemma Cov.lift_list (V : Cov π A B C a b c D) (l : List G) (h : ∀ d ∈ l, d ∈ D) :
    ∃ l' : List E, l'.map π = l ∧ ∀ d ∈ l', d ∈ Dt B C := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons d l ih =>
    obtain ⟨l', h1, h2⟩ := ih fun d hd => h d (by simp [hd])
    obtain ⟨x, hx, hx'⟩ := V.liftD (h d (by simp))
    exact ⟨x :: l', by simp [h1, hx'], by simpa using ⟨hx, h2⟩⟩

lemma Cov.near (V : Cov π A B C a b c D) {T : ℕ} {d : E} (h : Near B C T d) : Near b c T (π d) := by
  obtain ⟨j, hj, rfl | rfl⟩ := h
  · exact ⟨j, hj, Or.inl (by rw [map_zpow, map_mul, V.hB, V.hC])⟩
  · exact ⟨j, hj, Or.inr (by rw [map_mul, map_zpow, map_mul, V.hB, V.hC])⟩

theorem Cov.spr (V : Cov π A B C a b c D) {ρ : E →* Equiv.Perm P3} {m : ℕ} {lam : ℝ}
    (S : Act A B C ρ m lam) {L : ℕ} (hmin : ∀ k, Op π A B C k → 2 * L ≤ k) : Spr a b c D L := by
  intro l l' hl hL h1 h1' h2 h2' he
  obtain ⟨s, rfl, hs⟩ := V.lift_list l h1
  obtain ⟨s', rfl, hs'⟩ := V.lift_list l' h1'
  rw [← V.map_ev, ← V.map_ev] at he
  rw [List.length_map] at hl hL
  rw [List.length_map] at hl
  have e1 : V.pn (Sum.inl ((ev A s : E) : E ⧸ Dt B C)) = V.pn (Sum.inl ((ev A s' : E) : E ⧸ Dt B C)) := by
    rw [V.pn_pt, V.pn_pt, he]
  obtain ⟨ν, hν, hh⟩ := V.fib e1
  have w1 := ev_walk (A := A) 1 s hs
  have w2 := ev_walk (A := A) 1 s' hs'
  rw [one_mul] at w1 w2
  have hν1 : ν = 1 := by
    by_contra h
    rw [hh] at w2
    have := hmin _ ⟨ν, _, h, hν, w1.symm.trans w2⟩
    omega
  rw [hν1, mv_one, Sum.inl.injEq] at hh
  have h3 := QuotientGroup.eq.1 hh
  have h4 := S.fix h3
  have tl : ∀ {s : List E}, (∀ d ∈ (s.map π).tail, ¬ Near b c 2 d) → ∀ d ∈ s.tail, ¬ Near B C 2 d := by
    intro s h d hd h'
    refine h (π d) ?_ (V.near h')
    rw [← List.map_tail]; exact List.mem_map_of_mem hd
  rw [S.inj hl hs hs' (tl h2) (tl h2') ?_]
  rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_eq_iff_eq] at h4
  exact h4

end

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

lemma chi_ne {x : G} (h : χ x = -1) : x ≠ 1 := by rintro rfl; rw [map_one] at h; exact absurd h (by decide)

/-- **The curve and the walks.** -/
theorem exists_curve [Finite G] (H : Pts a b c D) (hG : NoShort a b D) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hm : 21 ≤ orderOf (c * b)) :
    ∃ (L : ℕ) (y : ZMod L → G), 5 ≤ L ∧ Geo a b D y ∧ (¬ ∀ k, y (k + 1) = y k * a * c) ∧
      Spr a b c D L := by
  set m := orderOf (c * b) with hmd
  have xcb : ∀ n : ℤ, χ ((c * b) ^ n) = 1 := fun n => by rw [map_zpow, map_mul, xb, xc]; simp
  have xab : ∀ n : ℤ, χ ((a * b) ^ n) = 1 := fun n => by rw [map_zpow, map_mul, xb, xa]; simp
  have hcb : c ≠ b := by
    rintro rfl; rw [H.c2, orderOf_one] at hmd; omega
  set l := orderOf (a * c) with hld
  have l5 : 5 ≤ l := by
    by_contra h
    refine hG (List.replicate l c) ?_ (by simp; omega) ?_ ?_
    · have := orderOf_pos (a * c)
      rw [Ne, List.replicate_eq_nil_iff]; omega
    · intro x hx
      rw [List.eq_of_mem_replicate hx]
      exact ⟨H.c_mem, chi_ne xc, hcb⟩
    · rw [List.map_replicate, List.prod_replicate, hld, pow_orderOf_eq_one]
  set lam := 2 * Real.cos (Real.pi / l) with hlam
  have hl5 : (5 : ℝ) ≤ l := by exact_mod_cast l5
  have lam1 : 8 / 5 ≤ lam := by
    have h1 : Real.cos (Real.pi / 5) ≤ Real.cos (Real.pi / l) := by
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]
      · gcongr
    rw [Real.cos_pi_div_five] at h1
    have h2 : (2.2 : ℝ) ≤ √5 := by apply Real.le_sqrt_of_sq_le; norm_num
    rw [hlam]; linarith
  have lam2 : lam ≤ 2 := by rw [hlam]; linarith [Real.cos_le_one (Real.pi / l)]
  set θ := Real.pi / m with hθ
  let qa : G × Equiv.Perm P3 := (a, pa lam)
  let qb : G × Equiv.Perm P3 := (b, pb θ)
  let qc : G × Equiv.Perm P3 := (c, pc θ lam)
  let S := Subgroup.closure {qa, qb, qc}
  let A : S := ⟨qa, Subgroup.subset_closure (by simp)⟩
  let B : S := ⟨qb, Subgroup.subset_closure (by simp)⟩
  let C : S := ⟨qc, Subgroup.subset_closure (by simp)⟩
  let π : S →* G := (MonoidHom.fst G (Equiv.Perm P3)).comp S.subtype
  let ρ : S →* Equiv.Perm P3 := (MonoidHom.snd G (Equiv.Perm P3)).comp S.subtype
  have ext : ∀ x y : S, π x = π y → ρ x = ρ y → x = y := fun x y h h' =>
    Subtype.ext (Prod.ext h h')
  have pA : π A = a := rfl
  have pB : π B = b := rfl
  have pC : π C = c := rfl
  have rA : ρ A = pa lam := rfl
  have rB : ρ B = pb θ := rfl
  have rC : ρ C = pc θ lam := rfl
  have pCB : π (C * B) = c * b := rfl
  have pAB : π (A * B) = a * b := rfl
  have xpow : ∀ n : ℕ, χ ((c * b) ^ n) = 1 := fun n => by rw [← zpow_natCast]; exact xcb n
  have A2 : A * A = 1 := ext _ _ (by rw [map_mul, pA, H.a2, map_one]) (by rw [map_mul, rA, pa_sq, map_one])
  have B2 : B * B = 1 := ext _ _ (by rw [map_mul, pB, H.b2, map_one]) (by rw [map_mul, rB, pb_sq, map_one])
  have C2 : C * C = 1 := ext _ _ (by rw [map_mul, pC, H.c2, map_one]) (by rw [map_mul, rC, pc_sq, map_one])
  have CBm : (C * B) ^ m = 1 := ext _ _
    (by rw [map_pow, map_mul, pB, pC, hmd, pow_orderOf_eq_one, map_one])
    (by rw [map_pow, map_mul, rB, rC, pcb (by omega), map_one])
  have ab3 : (a * b) ^ 3 = 1 := by
    have : (a * b) ^ 3 = (a * b * a) * b * (a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, H.braid, show b * a * b * b * (a * b) = b * a * (b * b) * (a * b) by group, H.b2, mul_one,
      show b * a * (a * b) = b * (a * a) * b by group, H.a2, mul_one, H.b2]
  have AB3 : (A * B) ^ 3 = 1 := ext _ _ (by rw [map_pow, map_mul, pA, pB, ab3, map_one])
    (by rw [map_pow, map_mul, rA, rB, pab, map_one])
  have ACl : (A * C) ^ l = 1 := ext _ _ (by rw [map_pow, map_mul, pA, pC, hld, pow_orderOf_eq_one, map_one])
    (by
      rw [map_pow, map_mul, rA, rC, map_one]
      have h := pca (l := l) (by omega) θ
      have e : pa lam * pc θ lam = (pc θ lam * pa lam)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (pa_sq lam), inv_eq_of_mul_eq_one_left (pc_sq θ lam)]
      rw [e, inv_pow, h, inv_one])
  have Sact : Act A B C ρ m lam := ⟨rA, rB, rC, B2, C2, CBm, hm, lam1, lam2⟩
  have V : Cov π A B C a b c D := by
    refine ⟨pA, pB, pC, H.D_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx h
      obtain ⟨j, hj, rfl | rfl⟩ := Sact.dih hx
      · rw [map_pow, map_mul, pB, pC] at h
        have := Nat.eq_zero_of_dvd_of_lt (orderOf_dvd_of_pow_eq_one h) (by omega)
        rw [this, pow_zero]
      · have h1 := congrArg χ h
        rw [map_mul π, map_pow, pCB, pB, map_mul χ, xpow, xb, map_one] at h1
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
        rw [map_mul π, map_zpow, pAB, pB, map_mul χ, xab, xb, map_one] at h1
        exact absurd h1 (by decide)
    · have h1 : ({A, B, C} : Set S) = Subtype.val ⁻¹' {qa, qb, qc} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff]; rfl
      rw [h1]; exact Subgroup.closure_closure_coe_preimage
    · -- an element of infinite order
      have hn : ¬ Near B C 2 ((C * B) ^ 2) := by
        rintro ⟨j, hj, h | h⟩
        · have h1 := congrArg π h
          rw [map_pow, map_zpow, map_mul, pB, pC, ← zpow_natCast] at h1
          have h2 : (c * b) ^ (((2 : ℕ) : ℤ) - j) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
          have h3 := Int.le_of_dvd (by omega) (orderOf_dvd_iff_zpow_eq_one.2 h2)
          omega
        · have h1 := congrArg χ (congrArg π h)
          rw [map_pow, map_mul π (_ ^ _), map_zpow, pCB, pB, map_mul χ, xcb, xb, xpow] at h1
          exact absurd h1 (by decide)
      have hd : (C * B) ^ 2 ∈ Subgroup.closure {B, C} :=
        Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) _
      have hr : ∀ k, ev A (List.replicate k ((C * B) ^ 2)) = ((C * B) ^ 2 * A) ^ k := by
        intro k
        induction k with
        | zero => simp [ev]
        | succ k ih => rw [List.replicate_succ, ev, ih, pow_succ' ((C * B) ^ 2 * A) k]
      have hk := orderOf_pos (π ((C * B) ^ 2 * A))
      obtain ⟨k, hk⟩ : ∃ k, orderOf (π ((C * B) ^ 2 * A)) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
      refine ⟨((C * B) ^ 2 * A) ^ (k + 1), ?_, by rw [map_pow, ← hk, pow_orderOf_eq_one]⟩
      rw [← hr, List.replicate_succ]
      refine Sact.ne_one fun x hx => ?_
      rw [← List.replicate_succ] at hx
      rw [List.eq_of_mem_replicate hx]; exact ⟨hd, hn⟩
    · intro n h
      obtain ⟨k, rfl⟩ := orderOf_dvd_of_pow_eq_one h
      rw [pow_mul, ACl, one_pow]
  obtain ⟨L, y, h1, h2, h3, h4⟩ := V.geo H hG
  exact ⟨L, y, h1, h2, h3, V.spr Sact h4⟩

end

end Sparse
