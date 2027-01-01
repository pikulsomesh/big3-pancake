import PancakeBounds.ThreeFar

/-!
# The counting part: choice of the phases

`Loc`: a group counts as good if it can be made for all phases that agree with `φ` on the intervals near the group. This version of `Gd` follows the
same rules and depends on few phases. `avg`: many events that depend on few phases each happen together for suitable phases.
-/

namespace Pancake.Three
open Finset Classical

def Loc (H : ℤ) (p : Equiv.Perm ℤ) (Gd : (ℤ → ZMod 3) → ℤ → Prop) (φ : ℤ → ZMod 3) (m : ℤ) : Prop :=
  ∀ ψ : ℤ → ZMod 3, (∀ x, Ball p 50 m x → x / H ≠ m / H → ψ (x / H) = φ (x / H)) → Gd ψ m

theorem Ball.nine {p : Equiv.Perm ℤ} {k : ℕ} {m x : ℤ} (h : Ball p k m x) {d : ℤ} (h1 : -2 ≤ d) (h2 : d ≤ 2) : Ball p (k + 2) m (x + d) := by
  have a : ∀ {y : ℤ}, Ball p 1 y (y + 1) := Ball.one (Or.inl rfl)
  have b : ∀ {y : ℤ}, Ball p 1 y (y - 1) := Ball.one (Or.inr (Or.inl rfl))
  have h3 : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h3 with rfl | rfl | rfl | rfl | rfl
  · have := (h.trans b).trans b; rwa [show x - 1 - 1 = x + -2 by ring] at this
  · exact (h.trans b).le (by omega)
  · rw [add_zero]; exact h.le (by omega)
  · exact (h.trans a).le (by omega)
  · have := (h.trans a).trans a; rwa [show x + 1 + 1 = x + 2 by ring] at this
theorem Ball.up {p : Equiv.Perm ℤ} {k : ℕ} {m x : ℤ} (h : Ball p k m x) : Ball p (k + 1) m (p x) := h.trans (Ball.one (Or.inr (Or.inr (Or.inl rfl))))
theorem Ball.dn {p : Equiv.Perm ℤ} {k : ℕ} {m x w : ℤ} (h : Ball p k m x) (hw : p w = x) : Ball p (k + 1) m w :=
  h.trans (Ball.one (Or.inr (Or.inr (Or.inr hw))))

section
variable {H m : ℤ} {p : Equiv.Perm ℤ} {φ ψ : ℤ → ZMod 3}

theorem kpI (h : ∀ x, Ball p 50 m x → x / H ≠ m / H → ψ (x / H) = φ (x / H)) {x : ℤ} {k : ℕ} (hb : Ball p k m x) (hk : k ≤ 50) :
    Kp H ψ m x ↔ Kp H φ m x := by
  unfold Kp
  by_cases hx : x / H = m / H
  · simp [hx]
  · rw [h x (hb.le hk) hx]

theorem exI (h : ∀ x, Ball p 50 m x → x / H ≠ m / H → ψ (x / H) = φ (x / H)) {X Y : ℤ} {k l : ℕ} {L : List ℤ} (hX : Ball p k m X) (hY : Ball p l m Y)
    (hk : k ≤ 40) (hl : l ≤ 40) (hE : Ex p (Rl (Kp H φ m) L) X Y) : Ex p (Rl (Kp H ψ m) L) X Y := by
  have rl : ∀ {x : ℤ} {j : ℕ}, Ball p j m x → j ≤ 50 → (Rl (Kp H ψ m) L x ↔ Rl (Kp H φ m) L x) := fun hb hj => by
    unfold Rl; rw [kpI h hb hj]
  rcases hE with ⟨e, ⟨h1, h2⟩, h3⟩ | ⟨e, ⟨h1, h2⟩, h3⟩
  · refine Or.inl ⟨e, ?_, h3⟩
    rcases h2 with h2 | ⟨u, h4, h5, h6⟩
    · exact ⟨by rwa [rl (hX.dn h2) (by omega)], Or.inl h2⟩
    · exact ⟨by rwa [rl ((hX.dn h5).dn h6) (by omega)], Or.inr ⟨u, (rl (hX.dn h5) (by omega)).2 h4, h5, h6⟩⟩
  · refine Or.inr ⟨e, ?_, h3⟩
    rcases h2 with h2 | ⟨h4, h5⟩
    · subst h2; exact ⟨by rwa [rl hY.up (by omega)], Or.inl rfl⟩
    · subst h5; exact ⟨by rwa [rl hY.up.up (by omega)], Or.inr ⟨(rl hY.up (by omega)).2 h4, rfl⟩⟩

theorem Loc.self {Gd : (ℤ → ZMod 3) → ℤ → Prop} (h : Loc H p Gd φ m) : Gd φ m := h φ fun _ _ _ => rfl
theorem Loc.loc {Gd : (ℤ → ZMod 3) → ℤ → Prop} (h : ∀ x, Ball p 50 m x → x / H ≠ m / H → ψ (x / H) = φ (x / H)) (hG : Loc H p Gd φ m) : Loc H p Gd ψ m :=
  fun χ hχ => hG χ fun x h1 h2 => (hχ x h1 h2).trans (h x h1 h2)

theorem ball0 (p : Equiv.Perm ℤ) (m : ℤ) : Ball p 0 m m := rfl

theorem Rules.loc {n : ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop} (hR : Rules n H p top Gd Gd₂ Dp) :
    Rules n H p top (Loc H p Gd) Gd₂ Dp where
  s0 := fun φ m a b c ψ h => hR.s0 ψ m a b (by rwa [kpI h (ball0 p m).up (by omega)])
  s1 := by
    intro φ m q d a b hq k a1 a2 a3 k1 a4 a5 ψ h
    have bq : Ball p 1 m q := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d) (by have := a3.1; omega) (by have := a3.1; omega)
    exact hR.s1 ψ m q d a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 (by rwa [kpI h br.up (by omega)]) a4 a5
  s1y := by
    intro φ m q d e a b hq k a1 a2 a3 he a4 e1 e2 e3 e4 ψ h
    have hd := a3.1
    have bq : Ball p 1 m q := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d) (by omega) (by omega)
    have bf := bq.nine (d := 2 * d) (by omega) (by omega)
    have bz := (ball0 p m).nine (d := e) (by omega) (by omega)
    have hy := (ball0 p m).nine (d := -e) (by omega) (by omega)
    exact hR.s1y ψ m q d e a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 he a4 (exI h br bz (by omega) (by omega) e1) (exI h br bq (by omega) (by omega) e2)
      (exI h br bf (by omega) (by omega) e3) (exI h bz hy (by omega) (by omega) e4)
  s1y' := by
    intro φ m q d e a b hq k a1 a2 a3 he a4 e1 e2 e3 e4 ψ h
    have hd := a3.1
    have bq : Ball p 1 m q := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d) (by omega) (by omega)
    have bf := bq.nine (d := 2 * d) (by omega) (by omega)
    have bz := (ball0 p m).nine (d := e) (by omega) (by omega)
    have hy := (ball0 p m).nine (d := -e) (by omega) (by omega)
    exact hR.s1y' ψ m q d e a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 he a4 (exI h br bz (by omega) (by omega) e1)
      (exI h (ball0 p m) bf (by omega) (by omega) e2) (exI h br bf (by omega) (by omega) e3) (exI h bz hy (by omega) (by omega) e4)
  s1y'' := by
    intro φ m q d e a b hq k a1 a2 a3 he a4 e1 e2 e3 e4 e5 ψ h
    have hd := a3.1
    have bq : Ball p 1 m q := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d) (by omega) (by omega)
    have bf := bq.nine (d := 2 * d) (by omega) (by omega)
    have bz := (ball0 p m).nine (d := e) (by omega) (by omega)
    have hy := (ball0 p m).nine (d := -e) (by omega) (by omega)
    exact hR.s1y'' ψ m q d e a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 he a4 (exI h br bz (by omega) (by omega) e1)
      (exI h br bq (by omega) (by omega) e2) (exI h bz hy (by omega) (by omega) e3) (exI h bf bq (by omega) (by omega) e4)
      (exI h (ball0 p m) bz (by omega) (by omega) e5)
  s1t := by
    intro φ m e a b he a1 k ψ h
    have hy := (ball0 p m).nine (d := -e) (by omega) (by omega)
    exact hR.s1t ψ m e a b he a1 (by rwa [kpI h (x := p (m - e)) hy.up (by omega)])
  s2 := by
    intro φ m q₁ d₁ q₂ d₂ a b hq k a1 a2 a3 hq2 k2 i2 a4 a5 a6 k3 a7 a8 a9 a10 ψ h
    have hd := a3.1
    have hd2 := a6.1
    have bq : Ball p 1 m q₁ := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d₁) (by omega) (by omega)
    have bq2 : Ball p 4 m q₂ := hq2 ▸ br.up
    have br2 := bq2.nine (d := d₂) (by omega) (by omega)
    exact hR.s2 ψ m q₁ d₁ q₂ d₂ a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 hq2 ((kpI h bq2 (by omega)).2 k2) i2 a4 a5 a6
      (by rwa [kpI h br2.up (by omega)]) a7 a8 a9 a10
  s2f := by
    intro φ m q₁ d₁ q₂ d₂ a b hq k a1 a2 a3 hq2 k2 i2 a4 a5 a6 a7 e1 e2 e3 ψ h
    have hd := a3.1
    have hd2 := a6.1
    have bq : Ball p 1 m q₁ := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d₁) (by omega) (by omega)
    have bq2 : Ball p 4 m q₂ := hq2 ▸ br.up
    have br2 := bq2.nine (d := d₂) (by omega) (by omega)
    have bf2 := bq2.nine (d := 2 * d₂) (by omega) (by omega)
    exact hR.s2f ψ m q₁ d₁ q₂ d₂ a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 hq2 ((kpI h bq2 (by omega)).2 k2) i2 a4 a5 a6 a7
      (exI h br2 bq (by omega) (by omega) e1) (exI h br2 bq2 (by omega) (by omega) e2) (exI h br2 bf2 (by omega) (by omega) e3)
  s2f' := by
    intro φ m q₁ d₁ q₂ d₂ a b hq k a1 a2 a3 hq2 k2 i2 a4 a5 a6 a7 e1 e2 e3 e4 ψ h
    have hd := a3.1
    have hd2 := a6.1
    have bq : Ball p 1 m q₁ := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d₁) (by omega) (by omega)
    have bq2 : Ball p 4 m q₂ := hq2 ▸ br.up
    have bf2 := bq2.nine (d := 2 * d₂) (by omega) (by omega)
    exact hR.s2f' ψ m q₁ d₁ q₂ d₂ a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 hq2 ((kpI h bq2 (by omega)).2 k2) i2 a4 a5 a6 a7
      (exI h br bf2 (by omega) (by omega) e1) (exI h br bq (by omega) (by omega) e2)
      (exI h br ((ball0 p m).nine (d := 1) (by omega) (by omega)) (by omega) (by omega) e3)
      (exI h br ((ball0 p m).nine (d := -1) (by omega) (by omega)) (by omega) (by omega) e4)
  s2t := by
    intro φ m q₁ d₁ e a b hq k a1 a2 a3 he a4 k2 a5 a6 a7 ψ h
    have bq : Ball p 1 m q₁ := hq ▸ (ball0 p m).up
    have hy := (ball0 p m).nine (d := -e) (by omega) (by omega)
    exact hR.s2t ψ m q₁ d₁ e a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 he a4 (by rwa [kpI h (x := p (m - e)) hy.up (by omega)]) a5 a6 a7
  s2tf := by
    intro φ m q₁ d₁ e a b hq k a1 a2 a3 he a4 a5 e1 e2 ψ h
    have hd := a3.1
    have bq : Ball p 1 m q₁ := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d₁) (by omega) (by omega)
    exact hR.s2tf ψ m q₁ d₁ e a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 he a4 a5
      (exI h (ball0 p m) (a4 ▸ br.up) (by omega) (by omega) e1) (exI h br bq (by omega) (by omega) e2)
  s2tf' := by
    intro φ m q₁ d₁ e a b hq k a1 a2 a3 he a4 a5 e1 e2 e3 ψ h
    have hd := a3.1
    have bq : Ball p 1 m q₁ := hq ▸ (ball0 p m).up
    have br := bq.nine (d := d₁) (by omega) (by omega)
    have bz := (ball0 p m).nine (d := e) (by omega) (by omega)
    have hy := (ball0 p m).nine (d := -e) (by omega) (by omega)
    exact hR.s2tf' ψ m q₁ d₁ e a b hq ((kpI h bq (by omega)).2 k) a1 a2 a3 he a4 a5
      (exI h hy bz (by omega) (by omega) e1) (exI h hy bq (by omega) (by omega) e2) (exI h br bq (by omega) (by omega) e3)
  s2s := by
    intro φ m q₂ d₂ e a b he a1 hq2 k2 i2 a2 a3 k3 a4 a5 ψ h
    have hd := a3.1
    have hy := (ball0 p m).nine (d := -e) (by omega) (by omega)
    have bq2 : Ball p 3 m q₂ := hq2 ▸ hy.up
    have br2 := bq2.nine (d := d₂) (by omega) (by omega)
    exact hR.s2s ψ m q₂ d₂ e a b he a1 hq2 ((kpI h bq2 (by omega)).2 k2) i2 a2 a3 (by rwa [kpI h br2.up (by omega)]) a4 a5
  s2tt := by
    intro φ m e a b he a1 a2 k a3 ψ h
    have bz := (ball0 p m).nine (d := e) (by omega) (by omega)
    exact hR.s2tt ψ m e a b he a1 a2 (by rwa [kpI h bz.up (by omega)]) a3
  s0x := by
    intro φ m a b k a1 a2 ψ h
    refine hR.s0x ψ m a b (by rwa [kpI h (ball0 p m).up (by omega)]) (fun x hx => ?_) (fun x hx => ?_)
    · rw [kpI h (((ball0 p m).nine (d := -1) (by omega) (by omega)).dn hx) (by omega)]; exact a1 x hx
    · rw [kpI h (((ball0 p m).nine (d := 1) (by omega) (by omega)).dn hx) (by omega)]; exact a2 x hx
  dg := hR.dg
  dp := hR.dp
end

theorem avg' {ι : Type*} (S : Finset ℤ) : ∀ (P : Finset ι) (D : ι → Finset ℤ) (χ : ι → ℤ → ZMod 3), (∀ a ∈ P, D a ⊆ S) →
    ∃ φ : ℤ → ZMod 3, ∑ a ∈ P, (1 / 3 : ℚ) ^ #(D a) ≤ #{a ∈ P | ∀ j ∈ D a, φ j = χ a j} := by
  induction S using Finset.induction_on with
  | empty =>
    intro P D χ h
    refine ⟨fun _ => 0, ?_⟩
    rw [filter_true_of_mem fun a ha j hj => absurd (h a ha hj) (notMem_empty j), card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun a ha => ?_
    rw [subset_empty.1 (h a ha)]; simp
  | insert s S hs ih =>
    intro P D χ h
    by_contra hcon
    push Not at hcon
    have h1 : ∀ v : ZMod 3, ∑ a ∈ P with (s ∈ D a → χ a s = v), (1 / 3 : ℚ) ^ #((D a).erase s) < ∑ a ∈ P, (1 / 3 : ℚ) ^ #(D a) := by
      intro v
      obtain ⟨φ, hφ⟩ := ih ({a ∈ P | s ∈ D a → χ a s = v}) (fun a => (D a).erase s) χ (by
        intro a ha j hj
        have h2 := h a (mem_filter.1 ha).1 (mem_of_mem_erase hj)
        exact (mem_insert.1 h2).resolve_left (ne_of_mem_erase hj))
      refine hφ.trans_lt (lt_of_le_of_lt ?_ (hcon (Function.update φ s v)))
      refine Nat.cast_le.2 (card_le_card ?_)
      intro a ha
      simp only [mem_filter] at ha ⊢
      refine ⟨ha.1.1, fun j hj => ?_⟩
      by_cases hjs : j = s
      · subst hjs; rw [Function.update_self, ha.1.2 hj]
      · rw [Function.update_of_ne hjs]; exact ha.2 j (mem_erase.2 ⟨hjs, hj⟩)
    have h2 : ∑ v : ZMod 3, ∑ a ∈ P with (s ∈ D a → χ a s = v), (1 / 3 : ℚ) ^ #((D a).erase s) = 3 * ∑ a ∈ P, (1 / 3 : ℚ) ^ #(D a) := by
      simp only [sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases hsa : s ∈ D a
      · simp only [hsa, true_implies, sum_ite_eq, mem_univ, ite_true]
        rw [← card_erase_add_one hsa, pow_succ]; ring
      · simp only [hsa, false_implies, ite_true, sum_const, card_univ, ZMod.card, erase_eq_of_notMem hsa]
        simp
    have h3 := sum_lt_sum_of_nonempty (univ_nonempty (α := ZMod 3)) fun v _ => h1 v
    rw [h2] at h3
    simp [ZMod.card] at h3

/-- **Choice of the phases**: each event depends on at most `B` phases; then suitable phases give a share `3 ^ (-B)` of them. -/
theorem avg {ι : Type*} (P : Finset ι) (D : ι → Finset ℤ) (χ : ι → ℤ → ZMod 3) (B : ℕ) (hB : ∀ a ∈ P, #(D a) ≤ B) :
    ∃ φ : ℤ → ZMod 3, (#P : ℚ) ≤ 3 ^ B * #{a ∈ P | ∀ j ∈ D a, φ j = χ a j} := by
  obtain ⟨φ, h⟩ := avg' (P.biUnion D) P D χ fun a ha => subset_biUnion_of_mem D ha
  refine ⟨φ, ?_⟩
  have h1 : #P • (1 / 3 : ℚ) ^ B ≤ ∑ a ∈ P, (1 / 3 : ℚ) ^ #(D a) :=
    card_nsmul_le_sum _ _ _ fun a ha => pow_le_pow_of_le_one (by norm_num) (by norm_num) (hB a ha)
  have h2 := h1.trans h
  rw [nsmul_eq_mul, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h2
  linarith
end Pancake.Three
