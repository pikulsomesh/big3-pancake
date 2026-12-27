import Sparse.Cone
import OddOrders.Chain

/-! Walks without sharp turns in the tiling have different ends (`SPARSE.md`, section 7 (c)), by the
cone of `Sparse.Cone`. -/

namespace Sparse

open Real HardCase OddOrders

lemma ra_ra (lam : ℝ) (f : P3) : ra lam (ra lam f) = f := by
  simp only [ra]; ext <;> simp

/-- The three reflections as permutations. -/
def pa (lam : ℝ) : Equiv.Perm P3 := Function.Involutive.toPerm (ra lam) (ra_ra lam)
noncomputable def pb (θ : ℝ) : Equiv.Perm P3 := Function.Involutive.toPerm (rb (2 * cos θ)) (rb_rb _)
noncomputable def pc (θ lam : ℝ) : Equiv.Perm P3 :=
  Function.Involutive.toPerm (rc (2 * cos θ) lam) (rc_rc _ _)

@[simp] lemma pa_apply (lam : ℝ) (f : P3) : pa lam f = ra lam f := rfl
@[simp] lemma pb_apply (θ : ℝ) (f : P3) : pb θ f = rb (2 * cos θ) f := rfl
@[simp] lemma pc_apply (θ lam : ℝ) (f : P3) : pc θ lam f = rc (2 * cos θ) lam f := rfl

lemma pa_sq (lam : ℝ) : pa lam * pa lam = 1 := Equiv.ext fun f => ra_ra lam f
lemma pb_sq (θ : ℝ) : pb θ * pb θ = 1 := Equiv.ext fun f => rb_rb _ f
lemma pc_sq (θ lam : ℝ) : pc θ lam * pc θ lam = 1 := Equiv.ext fun f => rc_rc _ _ f

lemma pab (θ lam : ℝ) : (pa lam * pb θ) ^ 3 = 1 := by
  refine Equiv.ext fun f => ?_
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, pa_apply, pb_apply, ra, rb,
    Equiv.Perm.one_apply]
  ext <;> simp <;> ring

lemma pcb {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) : (pc (π / m) lam * pb (π / m)) ^ m = 1 := by
  refine Equiv.ext fun f => ?_
  rw [← Equiv.Perm.iterate_eq_pow]
  exact turn_order hm lam f

/-- exchange of the first two coordinates -/
def sw (f : P3) : P3 := (f.2.1, f.1, f.2.2)

lemma pca {l : ℕ} (hl : 2 ≤ l) (θ : ℝ) : (pc θ (2 * cos (π / l)) * pa (2 * cos (π / l))) ^ l = 1 := by
  refine Equiv.ext fun f => ?_
  rw [← Equiv.Perm.iterate_eq_pow]
  have h1 : ∀ f, sw ((pc θ (2 * cos (π / l)) * pa (2 * cos (π / l))) f) =
      rc (2 * cos (π / l)) (2 * cos θ) (rb (2 * cos (π / l)) (sw f)) := by
    intro f
    simp only [Equiv.Perm.mul_apply, pa_apply, pc_apply, ra, rb, rc, sw]
  have h2 := Function.Semiconj.iterate_right (f := sw)
    (ga := ⇑(pc θ (2 * cos (π / l)) * pa (2 * cos (π / l))))
    (gb := fun f => rc (2 * cos (π / l)) (2 * cos θ) (rb (2 * cos (π / l)) f)) h1 l f
  rw [turn_order hl] at h2
  have h3 : ∀ x y, sw x = sw y → x = y := fun x y h => by
    simp only [sw, Prod.mk.injEq] at h; ext <;> simp [h]
  exact h3 _ _ h2

/-! ### Words -/

section
variable {E : Type*} [Group E]

/-- The element at the end of a walk with the letters `l`. -/
def ev (A : E) : List E → E
  | [] => 1
  | d :: l => d * A * ev A l

/-- The setting: a group that acts on `ℝ³` by the reflections of the tiling. -/
structure Act (A B C : E) (ρ : E →* Equiv.Perm P3) (m : ℕ) (lam : ℝ) : Prop where
  ha : ρ A = pa lam
  hb : ρ B = pb (π / m)
  hc : ρ C = pc (π / m) lam
  B2 : B * B = 1
  C2 : C * C = 1
  ord : (C * B) ^ m = 1
  hm : 21 ≤ m
  l1 : 8 / 5 ≤ lam
  l2 : lam ≤ 2

variable {A B C : E} {ρ : E →* Equiv.Perm P3} {m : ℕ} {lam : ℝ} (S : Act A B C ρ m lam)
include S

lemma Act.th : 0 < π / m ∧ 21 * (π / m) ≤ π ∧ (m : ℝ) * (π / m) = π := by
  have h : (21 : ℝ) ≤ m := by exact_mod_cast S.hm
  have h1 : 0 < π / m := by positivity
  have h2 : (m : ℝ) * (π / m) = π := by field_simp
  exact ⟨h1, by nlinarith, h2⟩

/-- An element of `⟨B, C⟩`, with the number `j` of its turns. -/
lemma Act.dih {d : E} (hd : d ∈ Subgroup.closure {B, C}) :
    ∃ j < m, d = (C * B) ^ j ∨ d = (C * B) ^ j * B := by
  have hm := S.hm
  rw [Set.pair_comm] at hd
  have h2 : ∀ n : ℤ, ∃ j < m, (C * B) ^ n = (C * B) ^ j := by
    intro n
    have h3 := Int.emod_nonneg n (b := m) (by omega)
    have h4 := Int.emod_lt_of_pos n (b := m) (by omega)
    refine ⟨(n % m).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg h3]
    conv_lhs => rw [← Int.emod_add_mul_ediv n m]
    rw [zpow_add, zpow_mul, zpow_natCast, S.ord, one_zpow, mul_one]
  obtain ⟨n, h | h⟩ := (HardCase.mem_dihedral S.C2 S.B2).1 hd <;> obtain ⟨j, hj, h4⟩ := h2 n
  · exact ⟨j, hj, Or.inl (h.trans h4)⟩
  · exact ⟨j, hj, Or.inr (by rw [h, h4])⟩

lemma Act.pol_pow (j : ℕ) (H r φ : ℝ) :
    ρ ((C * B) ^ j) (pol (π / m) lam H r φ) = pol (π / m) lam H r (2 * (π / m) * j + φ) := by
  obtain ⟨h0, h1, -⟩ := S.th
  rw [map_pow, map_mul, S.hb, S.hc, ← Equiv.Perm.iterate_eq_pow]
  exact turn_pol (sin_pos_of_pos_of_lt_pi h0 (by linarith)).ne' j H r φ

lemma Act.pol_b (H r φ : ℝ) :
    ρ B (pol (π / m) lam H r φ) = pol (π / m) lam H r (-φ) := by
  rw [S.hb]; exact rb_pol H r φ

/-- A letter moves the angle. -/
lemma Act.letter {d : E} (hd : d ∈ Subgroup.closure {B, C}) : ∃ j < m,
    (d = (C * B) ^ j ∧ ∀ H r φ, ρ d (pol (π / m) lam H r φ) = pol (π / m) lam H r (2 * (π / m) * j + φ)) ∨
    (d = (C * B) ^ j * B ∧
      ∀ H r φ, ρ d (pol (π / m) lam H r φ) = pol (π / m) lam H r (2 * (π / m) * j - φ)) := by
  obtain ⟨j, hj, rfl | rfl⟩ := S.dih hd
  · exact ⟨j, hj, Or.inl ⟨rfl, S.pol_pow j⟩⟩
  · refine ⟨j, hj, Or.inr ⟨rfl, fun H r φ => ?_⟩⟩
    rw [map_mul, Equiv.Perm.mul_apply, S.pol_b, S.pol_pow, sub_eq_add_neg]

lemma Act.fix {d : E} (hd : d ∈ Subgroup.closure {B, C}) : ρ d (1, 0, 0) = (1, 0, 0) := by
  have h : Subgroup.closure {B, C} ≤ (MulAction.stabilizer (Equiv.Perm P3) ((1, 0, 0) : P3)).comap ρ := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · simp [MulAction.mem_stabilizer_iff, S.hb, rb]
    · simp [MulAction.mem_stabilizer_iff, S.hc, rc]
  simpa [MulAction.mem_stabilizer_iff] using h hd

/-- A letter that is not sharp, followed by `A`, maps the cone into itself. -/
lemma Act.step {d : E} (hd : d ∈ Subgroup.closure {B, C}) (hn : ¬ Near B C 2 d) {f : P3}
    (hf : Cone f) : Cone (ρ (A * d) f) := by
  obtain ⟨h0, h1, h2⟩ := S.th
  obtain ⟨H, r, φ, hr, p1, p2, rfl⟩ := pol_wedge (μ := lam) h0 (by linarith) hf.1 hf.2.1
  rw [map_mul, Equiv.Perm.mul_apply, S.ha]
  obtain ⟨j, hj, hh⟩ := S.letter hd
  have j2 : 2 ≤ j := by
    by_contra h
    exact hn ⟨j, by omega, by simp only [zpow_natCast]; exact hh.imp (·.1) (·.1)⟩
  have j3 : j + 2 ≤ m := by
    by_contra h
    have e : (C * B) ^ (-1 : ℤ) = (C * B) ^ j := by
      rw [zpow_neg_one, inv_eq_iff_mul_eq_one, ← pow_succ', show j + 1 = m by omega, S.ord]
    exact hn ⟨-1, by simp, by rw [e]; exact hh.imp (·.1) (·.1)⟩
  have j2' : (2 : ℝ) ≤ j := by exact_mod_cast j2
  have j3' : (j : ℝ) + 2 ≤ m := by exact_mod_cast j3
  have k1 : 2 * (π / m) * 2 ≤ 2 * (π / m) * j := by gcongr
  have k2 : 2 * (π / m) * (j + 2) ≤ 2 * (π / m) * m := by gcongr
  rcases hh with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact cone_step h0 h1 S.l1 S.l2 hr p1 p2 hf (by linarith) (by linarith)
  · exact cone_step h0 h1 S.l1 S.l2 hr p1 p2 hf (by linarith) (by linarith)

/-- Only the letter 1 maps a point of the cone into the cone. -/
lemma Act.uniq {d : E} (hd : d ∈ Subgroup.closure {B, C}) {f : P3} (hf : Cone f)
    (hf' : Cone (ρ d f)) : d = 1 := by
  obtain ⟨h0, h1, h2⟩ := S.th
  have hm := S.hm
  obtain ⟨H, r, φ, hr, p1, p2, rfl⟩ := pol_wedge (μ := lam) h0 (by linarith) hf.1 hf.2.1
  obtain ⟨j, hj, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := S.letter hd <;> rw [h] at hf'
  · obtain ⟨rfl, -⟩ := cone_unique rfl (by omega) hr p1 p2 hj (Or.inl rfl) hf'
    exact pow_zero _
  · obtain ⟨rfl, h3⟩ := cone_unique rfl (by omega) hr p1 p2 hj (Or.inr rfl) hf'
    simp at h3; linarith

/-- The end of a walk without sharp turns, seen after the letter `A`. -/
lemma Act.cone {l : List E} (h : ∀ d ∈ l, d ∈ Subgroup.closure {B, C} ∧ ¬ Near B C 2 d) :
    Cone (ρ (A * ev A l) (1, 0, 0)) := by
  induction l with
  | nil => rw [ev, mul_one, S.ha]; exact cone_one S.l1
  | cons d l ih =>
    have h1 := S.step (h d (by simp)).1 (h d (by simp)).2 (ih fun d hd => h d (by simp [hd]))
    rwa [← Equiv.Perm.mul_apply, ← map_mul, show A * d * (A * ev A l) = A * ev A (d :: l) by
      simp only [ev, mul_assoc]] at h1

/-- **Different walks have different ends.** Only the first turn may be sharp. -/
theorem Act.inj {l : List E} : ∀ {l' : List E}, l.length = l'.length →
    (∀ d ∈ l, d ∈ Subgroup.closure {B, C}) → (∀ d ∈ l', d ∈ Subgroup.closure {B, C}) →
    (∀ d ∈ l.tail, ¬ Near B C 2 d) → (∀ d ∈ l'.tail, ¬ Near B C 2 d) →
    ρ (ev A l) (1, 0, 0) = ρ (ev A l') (1, 0, 0) → l = l' := by
  induction l with
  | nil => intro l' h; intros; exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons d l ih =>
    intro l' h h1 h1' h2 h2' he
    rcases l' with _ | ⟨d', l'⟩
    · simp at h
    simp only [List.length_cons, Nat.add_right_cancel_iff, List.tail_cons, List.mem_cons,
      forall_eq_or_imp] at h h1 h1' h2 h2'
    have c1 := S.cone fun x hx => ⟨h1.2 x hx, h2 x hx⟩
    have c2 := S.cone fun x hx => ⟨h1'.2 x hx, h2' x hx⟩
    have e : ρ (d'⁻¹ * d) (ρ (A * ev A l) (1, 0, 0)) = ρ (A * ev A l') (1, 0, 0) := by
      rw [ev, ev, mul_assoc, mul_assoc, map_mul, map_mul ρ d', Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply] at he
      rw [map_mul, Equiv.Perm.mul_apply, he, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Equiv.Perm.one_apply]
    have e1 := S.uniq (Subgroup.mul_mem _ (Subgroup.inv_mem _ h1'.1) h1.1) c1 (by rw [e]; exact c2)
    obtain rfl : d = d' := by rw [inv_mul_eq_one] at e1; exact e1.symm
    rw [inv_mul_cancel, map_one, Equiv.Perm.one_apply, map_mul, map_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply] at e
    rw [ih h h1.2 h1'.2 (fun x hx => h2 x (List.mem_of_mem_tail hx))
      (fun x hx => h2' x (List.mem_of_mem_tail hx)) ((ρ A).injective e)]

/-- A walk without sharp turns does not come back. -/
lemma Act.ne_one {d : E} {l : List E}
    (h : ∀ x ∈ d :: l, x ∈ Subgroup.closure {B, C} ∧ ¬ Near B C 2 x) : ev A (d :: l) ≠ 1 := by
  intro he
  have c := S.cone fun x hx => h x (List.mem_cons_of_mem _ hx)
  have h1 : ρ d (ρ (A * ev A l) (1, 0, 0)) = (1, 0, 0) := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, ← mul_assoc, ← ev, he, map_one, Equiv.Perm.one_apply]
  have h2 := S.fix (Subgroup.inv_mem _ (h d (by simp)).1)
  rw [← h1, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h2
  rw [h2, h1] at c
  exact absurd c.1 (by simp)

end

end Sparse
