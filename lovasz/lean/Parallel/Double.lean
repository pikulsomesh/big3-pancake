import Parallel.Lines

/-! The step for two cosets of `⟨x⟩` that share one new line: all opposite lines are old or new
together. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C] {x r : C} {S U : Set C}

lemma ob_inj : Function.Injective ob := by decide

lemma ob_ne (t : Fin 4) : ob t ≠ (0, 1) ∧ ob t ≠ (1, 0) := by revert t; decide

lemma last1_ob (τ : Fin 4 → Fin 4) (t : Fin 4) : last1 τ (ob t) = ob (τ t) := by
  fin_cases t <;> rfl

lemma nx2_orb (τ : Fin 4 → Fin 4) (s : Fin 4) (k : ℕ) (n : (Fin 2 × Fin 4) × Fin 4)
    (hn : n.1 = ob s) : ∃ t ∈ orb τ s, ((nx2 (last1 τ))^[k] n).1 = ob t := by
  induction k with
  | zero => exact ⟨s, by simp [orb, List.iterate], hn⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    rw [Function.iterate_succ_apply']
    have h1 := ob_ne t
    rw [← h] at h1
    unfold nx2 at h1 ⊢
    rw [ite_eq_right h1.1, ite_eq_right h1.2]
    split
    · refine ⟨τ t, ?_, ?_⟩
      · have := orb_closed (τ 0) (τ 1) (τ 2) (τ 3) s t (by rw [vec4]; exact ht)
        rwa [vec4] at this
      · unfold nx2 at h; rw [h, last1_ob]
    · exact ⟨t, ht, h⟩

lemma good2_spec {σ : Fin 2 × Fin 4 → Fin 2 × Fin 4} {pt : Fin 2 → Fin 4 → Bool}
    (h : good2 σ pt = true) (n : (Fin 2 × Fin 4) × Fin 4) :
    ∃ k, (stp2 σ pt)^[k] ((0, 0), 0) = n := by
  unfold good2 at h
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, List.contains_iff_mem] at h
  have := h n.1.1 n.1.2 n.2
  rw [List.mem_iterate] at this
  obtain ⟨k, -, hk⟩ := this
  exact ⟨k, hk.symm⟩

/-- **Two cosets of `⟨x⟩`.** -/
theorem double [Finite C] {e M : ℕ} (H : Hyp x r e) (hr : orderOf r = e * M) (hM : 48 * e < M)
    (G : Good x r e S U) (p0 : C) {j : ℕ} (hj0 : 0 < j) (hje : j < e)
    (hj : x ^ 2 * r ^ j * x ^ 2 ∉ Subgroup.zpowers r)
    (hxE : x ∉ Subgroup.closure ({r, x ^ 2} : Set C))
    (hjE : x * r ^ j * x ∉ Subgroup.closure ({r, x ^ 2} : Set C))
    (h00 : p0 ∈ U) (h02 : p0 * x ^ 2 ∈ U) (h01 : p0 * x ∉ U) (h03 : p0 * x ^ 3 ∉ U)
    (h12 : p0 * x * r ^ j * x ^ 2 ∉ U)
    (h13 : p0 * x * r ^ j * x ∈ U ↔ p0 * x * r ^ j * x ^ 3 ∈ U) :
    ∃ S' U', Good x r e S' U' ∧ U ⊆ U' ∧ p0 * x ∈ U' := by
  classical
  have he := H.he
  have hm := H.hm
  set E := Subgroup.closure ({r, x ^ 2} : Set C) with hE
  have rE : r ∈ E := Subgroup.subset_closure (by simp)
  have xE : x ^ 2 ∈ E := Subgroup.subset_closure (by simp)
  have zE : ∀ k : ℤ, r ^ k ∈ E := fun k => zpow_mem rE k
  obtain ⟨i, hi⟩ := window hr hM he G.cnt ![p0, p0 * x ^ 2,
    if p0 * x * r ^ j * x ∈ U then p0 * x * r ^ j * x else p0,
    if p0 * x * r ^ j * x ∈ U then p0 * x * r ^ j * x ^ 3 else p0]
  set B : Fin 2 → C := ![p0 * r ^ (e * i), p0 * r ^ (e * i) * x * r ^ j] with hB
  set P : Fin 2 × Fin 4 → C := fun b => B b.1 * x ^ (b.2 : ℕ) with hP
  have cx : ∀ s : ℕ, r ^ (e * i) * x ^ s = x ^ s * r ^ (e * i) := fun s => (H.cen_pow s i).symm
  have B0 : B 0 = p0 * r ^ (e * i) := rfl
  have B1 : B 1 = p0 * r ^ (e * i) * x * r ^ j := rfl
  have hP0 : ∀ s, P (0, s) = p0 * x ^ (s : ℕ) * r ^ (e * i) := fun s => by
    show B 0 * x ^ (s : ℕ) = _
    rw [B0, mul_assoc, cx, mul_assoc]
  have hP1 : ∀ s, P (1, s) = p0 * x * r ^ j * x ^ (s : ℕ) * r ^ (e * i) := fun s => by
    show B 1 * x ^ (s : ℕ) = _
    have h1 : p0 * r ^ (e * i) * x * r ^ j = p0 * x * r ^ j * r ^ (e * i) := by
      have h2 := cx 1
      rw [pow_one] at h2
      rw [mul_assoc p0, h2, ← mul_assoc, mul_assoc _ (r ^ (e * i)), ← pow_add, add_comm, pow_add,
        ← mul_assoc]
    rw [B1, h1, mul_assoc _ (r ^ (e * i)), cx, ← mul_assoc]
  have u0 : ∀ s, P (0, s) ∈ U ↔ p0 * x ^ (s : ℕ) ∈ U := fun s => by rw [hP0, G.line_pow]
  have u1 : ∀ s, P (1, s) ∈ U ↔ p0 * x * r ^ j * x ^ (s : ℕ) ∈ U := fun s => by
    rw [hP1, G.line_pow]
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have U00 : P (0, 0) ∈ U := by rw [u0, v0, pow_zero, mul_one]; exact h00
  have U02 : P (0, 2) ∈ U := by rw [u0, v2]; exact h02
  have U01 : P (0, 1) ∉ U := by rw [u0, v1, pow_one]; exact h01
  have U03 : P (0, 3) ∉ U := by rw [u0, v3]; exact h03
  have U10 : P (1, 0) ∉ U := by rw [u1, v0, pow_zero, mul_one, G.line_pow]; exact h01
  have U12 : P (1, 2) ∉ U := by rw [u1, v2]; exact h12
  have U13 : P (1, 1) ∈ U ↔ P (1, 3) ∈ U := by rw [u1, u1, v1, v3, pow_one]; exact h13
  have c11 : P (1, 1) ∈ U ↔ p0 * x * r ^ j * x ∈ U := by rw [u1, v1, pow_one]
  have hP10 : P (1, 0) = P (0, 1) * r ^ j := by
    show B 1 * x ^ ((0 : Fin 4) : ℕ) = B 0 * x ^ ((1 : Fin 4) : ℕ) * r ^ j
    rw [B0, B1, v0, v1, pow_zero, pow_one, mul_one]
  -- free passes on the old lines
  have hfree : ∀ b, P b ∈ U → ∀ k < 3 * e, P b * r ^ k ∉ S := by
    rintro ⟨κ, s⟩ hb k hk
    have f0 := hi 0 k hk
    have f1 := hi 1 k hk
    have f2 := hi 2 k hk
    have f3 := hi 3 k hk
    simp only [Matrix.cons_val] at f0 f1 f2 f3
    fin_cases κ
    · fin_cases s
      · have := hP0 0; rw [v0, pow_zero, mul_one] at this
        exact fun h => f0 (by rw [← this]; exact h)
      · exact absurd hb U01
      · have := hP0 2; rw [v2] at this
        exact fun h => f1 (by rw [← this]; exact h)
      · exact absurd hb U03
    · fin_cases s
      · exact absurd hb U10
      · have h5 : P (1, 1) ∈ U := hb
        rw [ite_eq_left (c11.1 h5)] at f2
        have := hP1 1; rw [v1, pow_one] at this
        exact fun h => f2 (by rw [← this]; exact h)
      · exact absurd hb U12
      · have h5 : P (1, 1) ∈ U := U13.2 hb
        rw [ite_eq_left (c11.1 h5)] at f3
        have := hP1 3; rw [v3] at this
        exact fun h => f3 (by rw [← this]; exact h)
  have hU : ∀ (b : Fin 2 × Fin 4) (k : ℤ), P b * r ^ k ∈ U ↔ P b ∈ U := fun b k => G.line_zpow _ k
  -- the lines of the two cosets
  have x4 : x ^ 4 = 1 := H.x4
  have cross : ∀ (s t : Fin 4) (k : ℤ), t ≠ 0 → P (0, s) * r ^ k ≠ P (1, t) := by
    intro s t k ht h
    have h1 : x ^ (s : ℕ) * r ^ k = x * r ^ j * x ^ (t : ℕ) := by
      have h2 : B 0 * x ^ (s : ℕ) * r ^ k = B 1 * x ^ (t : ℕ) := h
      rw [B1, ← B0] at h2
      apply mul_left_cancel (a := B 0)
      rw [← mul_assoc, h2]; simp only [mul_assoc]
    have rj : r ^ j ∈ E := pow_mem rE j
    have rz : ∀ k : ℤ, r ^ k ∈ Subgroup.zpowers r := Subgroup.zpow_mem_zpowers r
    have rjz : r ^ j ∈ Subgroup.zpowers r := Subgroup.npow_mem_zpowers r j
    have old : P (0, s) ∈ U ↔ P (1, t) ∈ U := by rw [← hU _ k, h]
    have c1 : s = 1 → x ^ (t : ℕ) ∈ Subgroup.zpowers r := by
      rintro rfl
      rw [v1, pow_one, mul_assoc, mul_right_inj] at h1
      have : x ^ (t : ℕ) = (r ^ j)⁻¹ * r ^ k := by rw [h1, inv_mul_cancel_left]
      rw [this]; exact mul_mem (inv_mem rjz) (rz k)
    have c3 : s = 3 → x ^ 2 * r ^ k = r ^ j * x ^ (t : ℕ) := by
      rintro rfl
      rw [v3, pow_succ', mul_assoc, mul_assoc, mul_right_inj] at h1
      exact h1
    fin_cases t
    · exact ht rfl
    · -- `t = 1`
      fin_cases s
      · apply hjE; simp only [] at h1; norm_num at h1; rw [← h1]; exact zE k
      · have := c1 rfl; simp at this; exact H.x1 this
      · apply hjE; norm_num at h1; rw [← h1]; exact mul_mem xE (zE k)
      · have h2 := c3 rfl
        norm_num at h2
        apply hxE
        have : x = (r ^ j)⁻¹ * (x ^ 2 * r ^ k) := by rw [h2, inv_mul_cancel_left]
        rw [this]; exact mul_mem (inv_mem rj) (mul_mem xE (zE k))
    · -- `t = 2`
      fin_cases s
      · exact U12 (old.1 U00)
      · exact H.x2 (c1 rfl)
      · exact U12 (old.1 U02)
      · have h2 : x ^ 2 * r ^ k = r ^ j * x ^ 2 := c3 rfl
        apply hj
        rw [mul_assoc, ← h2, ← mul_assoc, ← pow_add, x4, one_mul]; exact rz k
    · -- `t = 3`
      have x5 : x ^ 3 * x ^ 2 = x := by rw [← pow_add, pow_succ, x4, one_mul]
      fin_cases s
      · apply hjE
        have h2 : r ^ k = x * r ^ j * x ^ 3 := by norm_num at h1; exact h1
        have : x * r ^ j * x = r ^ k * x ^ 2 := by rw [h2, mul_assoc _ (x ^ 3), x5]
        rw [this]; exact mul_mem (zE k) xE
      · exact H.x3 (c1 rfl)
      · apply hjE
        have h2 : x ^ 2 * r ^ k = x * r ^ j * x ^ 3 := h1
        have : x * r ^ j * x = x ^ 2 * r ^ k * x ^ 2 := by rw [h2, mul_assoc _ (x ^ 3), x5]
        rw [this]; exact mul_mem (mul_mem xE (zE k)) xE
      · have h2 : x ^ 2 * r ^ k = r ^ j * x ^ 3 := c3 rfl
        apply hxE
        have : x = (r ^ j)⁻¹ * (x ^ 2 * r ^ k) * x ^ 2 := by
          rw [h2, inv_mul_cancel_left, x5]
        rw [this]; exact mul_mem (mul_mem (inv_mem rj) (mul_mem xE (zE k))) xE
  set ln : Fin 2 × Fin 4 → Fin 2 × Fin 4 := fun b => if b = (1, 0) then (0, 1) else b with hln
  set off : Fin 2 × Fin 4 → ℕ := fun b => if b = (1, 0) then j else 0 with hoff
  have hoj : ∀ b, off b < e := fun b => by simp only [hoff]; split <;> omega
  have hPl : ∀ b, P b = P (ln b) * r ^ off b := fun b => by
    simp only [hln, hoff]
    split
    · rename_i h; rw [h, hP10]
    · simp
  have rel : ∀ b b' (k : ℤ), P (ln b) * r ^ k = P (ln b') → ln b = ln b' := by
    have ln0 : ∀ b, (∃ s, ln b = (0, s)) ∨ ∃ t, t ≠ 0 ∧ ln b = (1, t) := by decide
    intro b b' k h
    rcases ln0 b with ⟨s, hs⟩ | ⟨s, hs0, hs⟩ <;> rcases ln0 b' with ⟨t, ht⟩ | ⟨t, ht0, ht⟩ <;>
      rw [hs, ht] at h ⊢
    · have h1 : B 0 * x ^ (s : ℕ) * r ^ k = B 0 * x ^ (t : ℕ) := h
      rw [H.sep h1]
    · exact absurd h (cross s t k ht0)
    · refine absurd ?_ (cross t s (-k) hs0)
      rw [← h, mul_assoc, ← zpow_add]; simp
    · have h1 : B 1 * x ^ (s : ℕ) * r ^ k = B 1 * x ^ (t : ℕ) := h
      rw [H.sep h1]
  have bnd : ∀ c : Fin 4, e * (c : ℕ) ≤ e * 3 := fun c => Nat.mul_le_mul_left e (by omega)
  have gap : ∀ (b : Fin 2 × Fin 4) (c : Fin 4) (k : ℕ) (n : (Fin 2 × Fin 4) × Fin 4),
      off b + e * (c : ℕ) + k < orderOf r → str r e P (b, c) * r ^ k = str r e P n →
      ln b = ln n.1 ∧ off b + e * (c : ℕ) + k = off n.1 + e * (n.2 : ℕ) := by
    rintro b c k ⟨b', c'⟩ hk h
    simp only [str] at h
    rw [hPl b, hPl b'] at h
    simp only [mul_assoc, ← pow_add] at h
    have hb : ln b = ln b' := by
      apply rel b b' (((off b + e * (c : ℕ) + k : ℕ) : ℤ) - ((off b' + e * (c' : ℕ) : ℕ) : ℤ))
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc]
      exact mul_inv_eq_of_eq_mul h
    refine ⟨hb, ?_⟩
    rw [hb] at h
    have := bnd c'
    have := hoj b'
    have := H.expo (by omega) (by omega) h
    simp only []; omega
  -- marked points
  have two : ∀ b b' : Fin 2 × Fin 4, ln b = ln b' → b = b' ∨ (b = (0, 1) ∧ b' = (1, 0)) ∨
      (b = (1, 0) ∧ b' = (0, 1)) := by decide
  have nj : ∀ i : ℤ, r ^ ((j : ℤ) + (e : ℤ) * i) ≠ 1 := fun i h => by
    have h1 := orderOf_dvd_iff_zpow_eq_one.2 h
    have h2 : (e : ℤ) ∣ (orderOf r : ℤ) := by rw [hr]; push_cast; exact dvd_mul_right _ _
    have h3 : (e : ℤ) ∣ j := (dvd_add_left (dvd_mul_right (e : ℤ) i)).1 (h2.trans h1)
    have h4 := Nat.le_of_dvd hj0 (Int.natCast_dvd_natCast.1 h3)
    omega
  have hsep : ∀ b b' (i : ℤ), P b * (r ^ e) ^ i = P b' → b = b' := by
    intro b b' i h
    have h0 : (r ^ e) ^ i = r ^ ((e : ℤ) * i) := by rw [zpow_mul, zpow_natCast]
    rw [h0] at h
    have h1 : ln b = ln b' := by
      apply rel b b' ((off b : ℤ) + (e : ℤ) * i - off b')
      have h2 := h
      rw [hPl b, hPl b'] at h2
      rw [zpow_sub, zpow_add, zpow_natCast, zpow_natCast, ← mul_assoc, ← mul_assoc, h2,
        mul_inv_cancel_right]
    rcases two b b' h1 with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exfalso
      rw [hP10, mul_right_inj] at h
      apply nj (-i)
      rw [zpow_add, zpow_natCast, ← h, ← zpow_add]; simp
    · exfalso
      rw [hP10, mul_assoc] at h
      have h3 := mul_eq_left.1 h
      apply nj i
      rw [zpow_add, zpow_natCast]; exact h3
  have hinj : Function.Injective (str r e P) := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ h
    have h' := h
    simp only [str] at h'
    have hb : b = b' := by
      apply hsep b b' ((c : ℤ) - c')
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, ← mul_assoc, h',
        mul_inv_cancel_right]
    subst hb
    have h2 : ∀ c : Fin 4, e * (c : ℕ) < orderOf r := fun c => by have := bnd c; omega
    have h4 : (c : ℕ) = c' := Nat.eq_of_mul_eq_mul_left he (H.expo (h2 c) (h2 c') h')
    rw [Fin.ext h4]
  have hunused : ∀ b (i : ℤ), P b * (r ^ e) ^ i ∉ S := by
    rintro ⟨κ, s⟩ k h
    have h0 : (r ^ e) ^ k = r ^ ((e : ℤ) * k) := by rw [zpow_mul, zpow_natCast]
    have h1 : ∀ s : Fin 4, P (κ, s) * (r ^ e) ^ k = B κ * (r ^ e) ^ k * x ^ (s : ℕ) :=
      fun s => by
        show B κ * x ^ (s : ℕ) * (r ^ e) ^ k = _
        rw [mul_assoc, mul_assoc,
          (((show Commute x (r ^ e) from H.cen).zpow_right k).pow_left (s : ℕ)).eq]
    rw [h1, G.inv.pow] at h
    have h2 : ∀ s : Fin 4, P (κ, s) ∈ U := fun s => by
      have := (G.inv.pow _ (s : ℕ)).2 h
      rw [← h1, h0] at this
      exact (hU _ _).1 (G.sub this)
    fin_cases κ
    · exact U01 (h2 1)
    · exact U10 (h2 0)
  have steps : ∀ c c' : ℕ, (c' ≤ c ∧ e * c' ≤ e * c) ∨ (c + 1 ≤ c' ∧ e * c + e ≤ e * c') := by
    intro c c'
    rcases Nat.lt_or_ge c c' with h | h
    · refine Or.inr ⟨h, ?_⟩
      have := Nat.mul_le_mul_left e h
      rwa [Nat.succ_eq_add_one, mul_add, mul_one] at this
    · exact Or.inl ⟨h, Nat.mul_le_mul_left e h⟩
  have up : ∀ c : Fin 4, c ≠ 3 → ((c + 1 : Fin 4) : ℕ) = (c : ℕ) + 1 := fun c hc => by
    have : (c : ℕ) ≠ 3 := fun h => hc (Fin.ext h)
    rw [Fin.val_add]; have := c.2; simp; omega
  have o0 : ∀ b, b ≠ (1, 0) → off b = 0 := fun b h => by simp [hoff, h]
  have oj : off (1, 0) = j := by simp [hoff]
  have l0 : ∀ b b', b ≠ (1, 0) → b ≠ (0, 1) → ln b = ln b' → b' = b := by decide
  have freeA : ∀ (b : Fin 2 × Fin 4) (c : Fin 4), c ≠ 3 → ∀ k < e, str r e P (b, c) * r ^ k ∉ S := by
    intro b c hc k hk
    simp only [str, mul_assoc, ← pow_add]
    by_cases h : P b ∈ U
    · refine hfree b h _ ?_
      have : (c : ℕ) ≤ 2 := by have := c.2; have : (c : ℕ) ≠ 3 := fun h => hc (Fin.ext h); omega
      nlinarith
    · exact G.new_free h _
  have retA : ∀ (b : Fin 2 × Fin 4) (c : Fin 4), b ≠ (1, 0) → b ≠ (0, 1) → c ≠ 3 →
      ret (sw x r S G.inv) (str r e P) (b, c) = (b, c + 1) := by
    intro b c hb1 hb2 hc
    refine ret_step G.inv hinj he ?_ (freeA b c hc) ?_
    · simp only [str, mul_assoc, ← pow_add, up c hc]; rw [mul_add, mul_one]
    · rintro ⟨b', c'⟩ k h0 hk h
      have h1 := bnd c
      have h2 := o0 b hb1
      obtain ⟨h3, h4⟩ := gap b c k _ (by omega) h
      have h5 := l0 b b' hb1 hb2 h3
      simp only [] at h4
      rw [h5, h2] at h4
      rcases steps c c' with ⟨-, h6⟩ | ⟨-, h6⟩ <;> omega
  have retS : ∀ c : Fin 4, ret (sw x r S G.inv) (str r e P) ((0, 1), c) = ((1, 0), c) := by
    intro c
    refine ret_step G.inv hinj hj0 ?_ ?_ ?_
    · simp only [str, hP10, mul_assoc, ← pow_add]; rw [add_comm]
    · intro k _
      simp only [str, mul_assoc, ← pow_add]
      exact G.new_free U01 _
    · rintro ⟨b', c'⟩ k h0 hk h
      have h1 := bnd c
      have h2 := o0 (0, 1) (by decide)
      obtain ⟨h3, h4⟩ := gap (0, 1) c k _ (by omega) h
      simp only [] at h4
      rw [h2] at h4
      rcases two _ _ h3 with h5 | ⟨-, h5⟩ | ⟨h5, -⟩
      · obtain rfl : b' = (0, 1) := h5.symm
        rw [h2] at h4
        rcases steps c c' with ⟨-, h6⟩ | ⟨-, h6⟩ <;> omega
      · obtain rfl : b' = (1, 0) := h5
        rw [oj] at h4
        rcases steps c c' with ⟨-, h6⟩ | ⟨-, h6⟩
        · rcases steps c' c with ⟨-, h7⟩ | ⟨-, h7⟩ <;> omega
        · omega
      · exact absurd h5 (by decide)
  have retT : ∀ c : Fin 4, c ≠ 3 →
      ret (sw x r S G.inv) (str r e P) ((1, 0), c) = ((0, 1), c + 1) := by
    intro c hc
    refine ret_step (d := e - j) G.inv hinj (by omega) ?_ ?_ ?_
    · simp only [str, hP10, mul_assoc, ← pow_add, up c hc]
      congr 2; rw [mul_add, mul_one]; omega
    · intro k _
      simp only [str, mul_assoc, ← pow_add]
      exact G.new_free U10 _
    · rintro ⟨b', c'⟩ k h0 hk h
      have h1 := bnd c
      have h2 := o0 (0, 1) (by decide)
      obtain ⟨h3, h4⟩ := gap (1, 0) c k _ (by omega) h
      simp only [] at h4
      rw [oj] at h4
      rcases two _ _ h3 with h5 | ⟨h5, -⟩ | ⟨-, h5⟩
      · obtain rfl : b' = (1, 0) := h5.symm
        rw [oj] at h4
        rcases steps c c' with ⟨-, h6⟩ | ⟨-, h6⟩ <;> omega
      · exact absurd h5 (by decide)
      · obtain rfl : b' = (0, 1) := h5
        rw [h2] at h4
        rcases steps c c' with ⟨-, h6⟩ | ⟨-, h6⟩ <;> omega
  have retW : ret (sw x r S G.inv) (str r e P) ((1, 0), 3) = ((0, 1), 0) := by
    refine ret_step (d := orderOf r - e * 3 - j) G.inv hinj (by omega) ?_ ?_ ?_
    · simp only [str, hP10, mul_assoc, ← pow_add, v3, v0]
      have : j + e * 3 + (orderOf r - e * 3 - j) = orderOf r := by omega
      rw [this, pow_orderOf_eq_one]; simp
    · intro k _
      simp only [str, mul_assoc, ← pow_add]
      exact G.new_free U10 _
    · rintro ⟨b', c'⟩ k h0 hk h
      have h2 := o0 (0, 1) (by decide)
      obtain ⟨h3, h4⟩ := gap (1, 0) 3 k _ (by rw [oj, v3]; omega) h
      simp only [] at h4
      rw [oj, v3] at h4
      have h1 := bnd c'
      rcases two _ _ h3 with h5 | ⟨h5, -⟩ | ⟨-, h5⟩
      · obtain rfl : b' = (1, 0) := h5.symm
        rw [oj] at h4; omega
      · exact absurd h5 (by decide)
      · obtain rfl : b' = (0, 1) := h5
        rw [h2] at h4; omega
  have retB : ∀ b, b ≠ (1, 0) → b ≠ (0, 1) → P b ∉ U →
      ret (sw x r S G.inv) (str r e P) (b, 3) = (b, 0) := by
    intro b hb1 hb2 hb
    refine ret_step (d := orderOf r - e * 3) G.inv hinj (by omega) ?_ ?_ ?_
    · simp only [str, mul_assoc, ← pow_add, v3, v0]
      have : e * 3 + (orderOf r - e * 3) = orderOf r := by omega
      rw [this, pow_orderOf_eq_one]; simp
    · intro k _
      simp only [str, mul_assoc, ← pow_add]
      exact G.new_free hb _
    · rintro ⟨b', c'⟩ k h0 hk h
      have h2 := o0 b hb1
      obtain ⟨h3, h4⟩ := gap b 3 k _ (by rw [h2, v3]; omega) h
      have h5 := l0 b b' hb1 hb2 h3
      simp only [] at h4
      rw [h5, h2, v3] at h4
      have h1 := bnd c'
      omega
  have hstr : ∀ b c, str r e P (b, c) ∈ U ↔ P b ∈ U := fun b c => by
    simp only [str]; rw [G.line_pow]
  have retC : ∀ b, P b ∈ U → ∃ b', P b' ∈ U ∧
      ret (sw x r S G.inv) (str r e P) (b, 3) = (b', 0) := by
    intro b h
    have h1 := ret_old (p := P) G (n := (b, 3)) ((hstr _ _).2 h)
    obtain ⟨b', c, hn⟩ : ∃ t c, ret (sw x r S G.inv) (str r e P) (b, 3) = (t, c) := ⟨_, _, rfl⟩
    rw [hn, hstr] at h1
    refine ⟨b', h1, ?_⟩
    rw [hn]
    by_cases hc : c = 0
    · rw [hc]
    · exfalso
      have h2 : ret (sw x r S G.inv) (str r e P) (b', c - 1) = (b', c) := by
        rw [retA b' (c - 1) (fun h => U10 (h ▸ h1)) (fun h => U01 (h ▸ h1))
          (by intro h; apply hc; rw [sub_eq_iff_eq_add] at h; rw [h]; rfl)]
        simp
      have h3 := ret_injective _ hinj (h2.trans hn.symm)
      have h4 : c - 1 = 3 := congrArg Prod.snd h3
      apply hc; rw [sub_eq_iff_eq_add] at h4; rw [h4]; rfl
  -- the final step for a given order of the old lines
  have fin : ∀ (σ : Fin 2 × Fin 4 → Fin 2 × Fin 4) (k : Fin 4),
      ret (sw x r S G.inv) (str r e P) = nx2 σ → good2 σ (pats k) = true →
      ∃ S' U', Good x r e S' U' ∧ U ⊆ U' ∧ p0 * x ∈ U' := by
    intro σ k hret hgood
    obtain ⟨S', U', G', h1, h2⟩ := op G H.cen he hm.le P (fun b => (b.1, b.2 + 1))
      (fun b => H.next _ _) (fun b => ⟨(b.1, b.2 - 1), by simp⟩) hsep hunused
      (fun b c => pats k b.1 c) (fun _ _ => rfl) ⟨(0, 0), U00⟩ ((0, 0), 0) (fun n => by
        obtain ⟨k', hk⟩ := good2_spec hgood n
        refine ⟨k', ?_⟩
        rw [hret]; exact hk)
    refine ⟨S', U', G', h1, ?_⟩
    have := h2 (0, 1)
    rwa [hP0, G'.line_pow, v1, pow_one] at this
  have same : ∀ b b', P b ∈ U → P b' ∈ U →
      ∃ k, (ret (sw x r S G.inv) (str r e P))^[k] (b, 3) = (b', 3) := fun b b' h h' =>
    ret_trans _ hinj (G.one _ ((hstr _ _).2 h) _ ((hstr _ _).2 h'))
  by_cases h11 : P (1, 1) ∈ U
  · -- both cosets meet the old cycle
    have hob : ∀ t, P (ob t) ∈ U := by
      intro t; fin_cases t
      · exact U00
      · exact U02
      · exact h11
      · exact U13.1 h11
    have hob' : ∀ b, P b ∈ U → ∃ t, b = ob t := by
      have : ∀ b : Fin 2 × Fin 4, (∃ t, b = ob t) ∨ b = (0, 1) ∨ b = (0, 3) ∨ b = (1, 0) ∨
          b = (1, 2) := by decide
      intro b hb
      rcases this b with h | rfl | rfl | rfl | rfl
      exacts [h, absurd hb U01, absurd hb U03, absurd hb U10, absurd hb U12]
    have hτ : ∀ s : Fin 4, ∃ t : Fin 4,
        ret (sw x r S G.inv) (str r e P) (ob s, 3) = (ob t, 0) := fun s => by
      obtain ⟨b', hb', h⟩ := retC (ob s) (hob s)
      obtain ⟨t, rfl⟩ := hob' b' hb'
      exact ⟨t, h⟩
    choose τ hτ using hτ
    have hret : ret (sw x r S G.inv) (str r e P) = nx2 (last1 τ) := by
      funext ⟨b, c⟩
      unfold nx2
      by_cases h1 : b = (0, 1)
      · subst h1; rw [retS]; simp
      by_cases h2 : b = (1, 0)
      · subst h2
        by_cases hc : c = 3
        · subst hc; rw [retW]; simp
        · rw [retT c hc]; simp [hc]
      by_cases hc : c = 3
      · subst hc
        by_cases h : P b ∈ U
        · obtain ⟨t, rfl⟩ := hob' b h
          rw [hτ]; simp [h1, h2, last1_ob]
        · rw [retB b h2 h1 h]
          have h3 : last1 τ b = b := by
            have : ∀ t, b ≠ ob t := fun t ht => h (by rw [ht]; exact hob t)
            unfold last1
            rw [ite_eq_right (show b ≠ (0, 0) from this 0), ite_eq_right (show b ≠ (0, 2) from this 1),
              ite_eq_right (show b ≠ (1, 1) from this 2), ite_eq_right (show b ≠ (1, 3) from this 3)]
          simp [h1, h2, h3]
      · rw [retA b c h2 h1 hc]; simp [h1, h2, hc]
    obtain ⟨k, hk⟩ := table2 (τ 0) (τ 1) (τ 2) (τ 3) (fun s t => by
      rw [vec4]
      obtain ⟨k, hk⟩ := same (ob s) (ob t) (hob s) (hob t)
      rw [hret] at hk
      obtain ⟨t', ht', h⟩ := nx2_orb τ s k (ob s, 3) rfl
      rw [hk] at h
      rw [ob_inj h]; exact ht')
    rw [vec4] at hk
    exact fin _ k hret hk
  · -- only the first coset meets the old cycle
    have h13' : P (1, 3) ∉ U := fun h => h11 (U13.2 h)
    have hob' : ∀ b, P b ∈ U → b = (0, 0) ∨ b = (0, 2) := by
      have : ∀ b : Fin 2 × Fin 4, (b = (0, 0) ∨ b = (0, 2)) ∨ b = (0, 1) ∨ b = (0, 3) ∨ b = (1, 0) ∨
          b = (1, 2) ∨ b = (1, 1) ∨ b = (1, 3) := by decide
      intro b hb
      rcases this b with h | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h, absurd hb U01, absurd hb U03, absurd hb U10, absurd hb U12, absurd hb h11,
        absurd hb h13']
    have nofix : ∀ b b', P b ∈ U → P b' ∈ U → b ≠ b' →
        ret (sw x r S G.inv) (str r e P) (b, 3) ≠ (b, 0) := by
      intro b b' hb hb' hne h
      obtain ⟨k, hk⟩ := same b b' hb hb'
      have : ∀ k, ((ret (sw x r S G.inv) (str r e P))^[k] (b, 3)).1 = b := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          obtain ⟨c, hc⟩ : ∃ c, (ret (sw x r S G.inv) (str r e P))^[k] (b, 3) = (b, c) :=
            ⟨_, Prod.ext ih rfl⟩
          rw [hc]
          by_cases h3 : c = 3
          · rw [h3, h]
          · rw [retA b c (fun h => U10 (h ▸ hb)) (fun h => U01 (h ▸ hb)) h3]
      have h4 := this k
      rw [hk] at h4; exact hne h4.symm
    have r0 : ret (sw x r S G.inv) (str r e P) ((0, 0), 3) = ((0, 2), 0) := by
      obtain ⟨b', hb', h⟩ := retC (0, 0) U00
      rcases hob' b' hb' with rfl | rfl
      · exact absurd h (nofix _ _ U00 U02 (by decide))
      · exact h
    have r2 : ret (sw x r S G.inv) (str r e P) ((0, 2), 3) = ((0, 0), 0) := by
      obtain ⟨b', hb', h⟩ := retC (0, 2) U02
      rcases hob' b' hb' with rfl | rfl
      · exact h
      · exact absurd h (nofix _ _ U02 U00 (by decide))
    have hret : ret (sw x r S G.inv) (str r e P) = nx2 last2 := by
      funext ⟨b, c⟩
      unfold nx2
      by_cases h1 : b = (0, 1)
      · subst h1; rw [retS]; simp
      by_cases h2 : b = (1, 0)
      · subst h2
        by_cases hc : c = 3
        · subst hc; rw [retW]; simp
        · rw [retT c hc]; simp [hc]
      by_cases hc : c = 3
      · subst hc
        by_cases h : P b ∈ U
        · rcases hob' b h with rfl | rfl
          · rw [r0]; simp [last2]
          · rw [r2]; simp [last2]
        · rw [retB b h2 h1 h]
          have h3 : last2 b = b := by
            unfold last2
            rw [ite_eq_right (fun h' => h (by rw [h']; exact U00)),
              ite_eq_right (fun h' => h (by rw [h']; exact U02))]
          simp [h1, h2, h3]
      · rw [retA b c h2 h1 hc]; simp [h1, h2, hc]
    exact fin _ 0 hret table3

end Parallel
