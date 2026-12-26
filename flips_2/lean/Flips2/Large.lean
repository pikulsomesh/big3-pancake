import Flips2.Chain
import Flips2.Close

/-!
# Closing the circle for every `n ≥ 10`

The windows are the pairs `p < q` of neighbours of the largest bead. Window `(p, q)` is joined to
`(p, q + 1)`, and `(p, m + 3)` to `(p - 1, m + 3)`.
-/

namespace Flips2
open List

variable {m : ℕ} {T : Set (W × ℕ)} {b : Item → W} {tJ tK tN : List (ℕ × ℕ)} {n : ℕ}

/-- window `(p, m + 3)` -/
def col (b : Item → W) : ℕ → W
  | 0 => 1
  | p + 1 => col b p * b (.L ((col b p)⁻¹ (p + 1))) * (s 4 * s 5) * s 2 * s 0 * (b (.L 1))⁻¹

/-- window `(p, m + 3 - j)` -/
def row (m : ℕ) (b : Item → W) (p : ℕ) : ℕ → W
  | 0 => col b p
  | j + 1 => row m b p j * b (.J ((row m b p j)⁻¹ (m + 2 - j))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹

theorem G_sup {w M : ℕ} (h : w < M) {x : W} (hx : x ∈ G w) : Sup M x := fun i hi => hx i (.inr (by omega))
theorem Sup.mul {M} {x y : W} (hx : Sup M x) (hy : Sup M y) : Sup M (x * y) := fun i hi => by
  rw [Equiv.Perm.mul_apply, hy i hi, hx i hi]
theorem s_sup {M j} (h : j + 1 < M) : Sup M (s j) := fun i hi => s_ne (by omega) (by omega)

theorem inv_rng {x : W} {p q v : ℕ} (h1 : Sup (m + 4) x) (h2 : x 0 = p) (h3 : x (m + 3) = q)
    (hv : v ≤ m + 3 ∧ v ≠ p ∧ v ≠ q) : 1 ≤ x⁻¹ v ∧ x⁻¹ v ≤ m + 2 ∧ x (x⁻¹ v) = v := by
  have e3 : x (x⁻¹ v) = v := by simp
  refine ⟨?_, ?_, e3⟩
  · by_contra h; rw [show x⁻¹ v = 0 by omega, h2] at e3; omega
  · by_contra h
    rcases Nat.eq_or_lt_of_le (show m + 3 ≤ x⁻¹ v by omega) with h' | h'
    · rw [← h', h3] at e3; omega
    · rw [h1 _ (by omega)] at e3; omega

theorem col_ok (hm : 4 ≤ m) (h : Full m T b tJ tK) : ∀ p ≤ m + 2,
    Sup (m + 4) (col b p) ∧ col b p 0 = p ∧ col b p (m + 3) = m + 3 ∧ (1 ≤ p → col b p 1 = p - 1) := by
  have hL : ∀ e, 1 ≤ e → e ≤ m + 2 → b (.L e) ∈ G (m + 2) := fun e h1 h2 =>
    h.win.bm _ (.inr (.inr ⟨e, h1, h2, rfl⟩))
  intro p
  induction p with
  | zero => intro _; exact ⟨fun _ _ => rfl, rfl, rfl, by omega⟩
  | succ p ih =>
    intro hp
    obtain ⟨h1, h2, h3, _⟩ := ih (by omega)
    obtain ⟨e1, e2, e3⟩ := inv_rng (v := p + 1) h1 h2 h3 (by omega)
    have hL1 := inv_mem (hL 1 (by omega) (by omega))
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    · exact ((((h1.mul (G_sup (by omega) (hL _ e1 e2))).mul ((s_sup (by omega)).mul (s_sup (by omega)))).mul
        (s_sup (by omega))).mul (s_sup (by omega))).mul (G_sup (by omega) hL1)
    · show (col b p * b (.L ((col b p)⁻¹ (p + 1))) * (s 4 * s 5) * s 2 * s 0 * (b (.L 1))⁻¹) 0 = _
      simp only [Equiv.Perm.mul_apply]
      rw [hL1 0 (.inl rfl), show s 0 0 = 1 from s_l _, show s 2 1 = 1 from s_ne (by omega) (by omega),
        show s 5 1 = 1 from s_ne (by omega) (by omega), show s 4 1 = 1 from s_ne (by omega) (by omega),
        h.L _ e1 e2, e3]
    · show (col b p * b (.L ((col b p)⁻¹ (p + 1))) * (s 4 * s 5) * s 2 * s 0 * (b (.L 1))⁻¹) (m + 3) = _
      simp only [Equiv.Perm.mul_apply]
      rw [hL1 (m + 3) (.inr (by omega)), show s 0 (m + 3) = m + 3 from s_ne (by omega) (by omega),
        show s 2 (m + 3) = m + 3 from s_ne (by omega) (by omega),
        show s 5 (m + 3) = m + 3 from s_ne (by omega) (by omega),
        show s 4 (m + 3) = m + 3 from s_ne (by omega) (by omega), hL _ e1 e2 (m + 3) (.inr (by omega)), h3]
    · show (col b p * b (.L ((col b p)⁻¹ (p + 1))) * (s 4 * s 5) * s 2 * s 0 * (b (.L 1))⁻¹) 1 = _
      simp only [Equiv.Perm.mul_apply]
      have : (b (.L 1))⁻¹ 1 = 1 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (h.L 1 (by omega) (by omega)).symm
      rw [this, show s 0 1 = 0 from s_r _, show s 2 0 = 0 from s_ne (by omega) (by omega),
        show s 5 0 = 0 from s_ne (by omega) (by omega), show s 4 0 = 0 from s_ne (by omega) (by omega),
        hL _ e1 e2 0 (.inl rfl), h2]; omega

theorem row_ok (hm : 4 ≤ m) (h : Full m T b tJ tK) {p : ℕ} (hp : p ≤ m + 2) : ∀ j, p + j ≤ m + 2 →
    Sup (m + 4) (row m b p j) ∧ row m b p j 0 = p ∧ row m b p j (m + 3) = m + 3 - j ∧
      (1 ≤ j → row m b p j 1 = m + 4 - j) := by
  have hJ : ∀ e, 1 ≤ e → e ≤ m + 2 → b (.J e) ∈ G (m + 2) := fun e h1 h2 =>
    h.win.bm _ (.inr (.inl ⟨e, h1, h2, rfl⟩))
  intro j
  induction j with
  | zero => intro _; obtain ⟨h1, h2, h3, _⟩ := col_ok hm h p hp; exact ⟨h1, h2, h3, by omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3, _⟩ := ih (by omega)
    obtain ⟨e1, e2, e3⟩ := inv_rng (v := m + 2 - j) h1 h2 h3 (by omega)
    have hJ1 := inv_mem (hJ 1 (by omega) (by omega))
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    · exact ((((h1.mul (G_sup (by omega) (hJ _ e1 e2))).mul ((s_sup (by omega)).mul (s_sup (by omega)))).mul
        (s_sup (by omega))).mul (s_sup (by omega))).mul (G_sup (by omega) hJ1)
    · show (row m b p j * b (.J ((row m b p j)⁻¹ (m + 2 - j))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹) 0 = _
      simp only [Equiv.Perm.mul_apply]
      rw [hJ1 0 (.inl rfl), show s (m + 2) 0 = 0 from s_ne (by omega) (by omega),
        show s m 0 = 0 from s_ne (by omega) (by omega),
        show s 2 0 = 0 from s_ne (by omega) (by omega), show s 1 0 = 0 from s_ne (by omega) (by omega),
        hJ _ e1 e2 0 (.inl rfl), h2]
    · show (row m b p j * b (.J ((row m b p j)⁻¹ (m + 2 - j))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹) (m + 3) = _
      simp only [Equiv.Perm.mul_apply]
      rw [hJ1 (m + 3) (.inr (by omega)), show s (m + 2) (m + 3) = m + 2 from s_r _,
        show s m (m + 2) = m + 2 from s_ne (by omega) (by omega),
        show s 2 (m + 2) = m + 2 from s_ne (by omega) (by omega),
        show s 1 (m + 2) = m + 2 from s_ne (by omega) (by omega), h.J _ e1 e2, e3]; omega
    · show (row m b p j * b (.J ((row m b p j)⁻¹ (m + 2 - j))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹) 1 = _
      simp only [Equiv.Perm.mul_apply]
      have : (b (.J 1))⁻¹ 1 = m + 2 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (h.J 1 (by omega) (by omega)).symm
      rw [this, show s (m + 2) (m + 2) = m + 3 from s_l _,
        show s m (m + 3) = m + 3 from s_ne (by omega) (by omega),
        show s 2 (m + 3) = m + 3 from s_ne (by omega) (by omega),
        show s 1 (m + 3) = m + 3 from s_ne (by omega) (by omega),
        hJ _ e1 e2 (m + 3) (.inr (by omega)), h3]; omega

/-- equal ends give the same window -/
theorem same_window {x y : W} (hx : Sup (m + 4) x) (hy : Sup (m + 4) y) (h0 : x 0 = y 0)
    (h1 : x (m + 3) = y (m + 3)) : x⁻¹ * y ∈ G (m + 2) := by
  intro i hi
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  rcases hi with rfl | hi
  · exact h0.symm
  · by_cases h : i = m + 3
    · subst h; exact h1.symm
    · rw [hx i (by omega), hy i (by omega)]

/-- the pairs `(p, j)` with `p < m + 3 - j` -/
abbrev Pairs (m : ℕ) := {k : ℕ × ℕ // k.1 + k.2 ≤ m + 2}

theorem ham_large (hm : 4 ≤ m) (h : Full m T b tJ tK) (hT : TyOK tJ tN n) (hK : Good tK nu) (hN : tN ≠ []) :
    ∃ p, ∃ w : (flipGraph (m + 5) 2).Walk p p, w.IsHamiltonianCycle := by
  let c : Pairs m → W := fun k => row m b k.1.1 k.1.2
  have ok : ∀ k : Pairs m, Sup (m + 4) (c k) ∧ c k 0 = k.1.1 ∧ c k (m + 3) = m + 3 - k.1.2 ∧
      (1 ≤ k.1.2 → c k 1 = m + 4 - k.1.2) := fun k => row_ok hm h (by have := k.2; omega) _ k.2
  let par : Pairs m → Pairs m := fun k =>
    if k.1.2 = 0 then ⟨(k.1.1 - 1, 0), by have := k.2; dsimp only; omega⟩
    else ⟨(k.1.1, k.1.2 - 1), by have := k.2; dsimp only; omega⟩
  let e : ℕ → ℕ → ℕ := fun p j => (row m b p j)⁻¹ (m + 2 - j)
  let f : ℕ → ℕ := fun p => (col b p)⁻¹ (p + 1)
  have he : ∀ p j, p + j + 1 ≤ m + 2 → 1 ≤ e p j ∧ e p j ≤ m + 2 ∧ row m b p j (e p j) = m + 2 - j := by
    intro p j hpj
    obtain ⟨h1, h2, h3, _⟩ := row_ok hm h (show p ≤ m + 2 by omega) j (by omega)
    exact inv_rng h1 h2 h3 (by omega)
  have hf : ∀ p, p + 1 ≤ m + 2 → 1 ≤ f p ∧ f p ≤ m + 2 ∧ col b p (f p) = p + 1 := by
    intro p hp
    obtain ⟨h1, h2, h3, _⟩ := col_ok hm h p (by omega)
    exact inv_rng h1 h2 h3 (by omega)
  let r : Pairs m := ⟨(0, 0), by simp⟩
  have hr : ∀ k : Pairs m, k ≠ r → k.1.2 = 0 → 1 ≤ k.1.1 := by
    intro k hk h0
    by_contra hc
    exact hk (Subtype.ext (Prod.ext (show k.1.1 = 0 by omega) h0))
  let ex : Pairs m → Item := fun k => if k.1.2 = 0 then .L (f (k.1.1 - 1)) else .J (e k.1.1 (k.1.2 - 1))
  let en : Pairs m → Item := fun k => if k.1.2 = 0 then .L 1 else .J 1
  have cosE : ∀ x, Sup (m + 4) x → ∀ k : Pairs m, x 0 = k.1.1 → x (m + 3) = m + 3 - k.1.2 → (c k)⁻¹ * x ∈ G (m + 2) :=
    fun x hx k h0 h1 => same_window (ok k).1 hx (by rw [(ok k).2.1, h0]) (by rw [(ok k).2.2.1, h1])
  refine close (ι := Pairs m) (c := c) (r := r) (par := par) (ex := ex) (en := en) hm h.win ?_ hT hK ?_
    (fun k => (ok k).1) (fun k => ?_) ?_ (k1 := ⟨(1, 0), by dsimp only; omega⟩) (fun h => by
      have := congrArg (fun k : Pairs m => k.1.1) h; simp [r] at this) hN
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have := k.2
      by_cases h0 : k.1.2 = 0
      · simp only [ex, h0, ite_true]
        have := hr k hk h0
        obtain ⟨a1, a2, _⟩ := hf (k.1.1 - 1) (by omega)
        exact .inr (.inr ⟨_, a1, a2, rfl⟩)
      · simp only [ex, h0, ite_false]
        obtain ⟨a1, a2, _⟩ := he k.1.1 (k.1.2 - 1) (by omega)
        exact .inr (.inl ⟨_, a1, a2, rfl⟩)
    · intro k _
      by_cases h0 : k.1.2 = 0
      · simp only [en, h0, ite_true]; exact .inr (.inr ⟨1, le_rfl, by omega, rfl⟩)
      · simp only [en, h0, ite_false]; exact .inr (.inl ⟨1, le_rfl, by omega, rfl⟩)
    · intro k _
      by_cases h0 : k.1.2 = 0
      · simp only [ex, en, h0, ite_true]; exact .inr ⟨_, _, rfl, rfl⟩
      · simp only [ex, en, h0, ite_false]; exact .inl ⟨_, _, rfl, rfl⟩
    · rintro ⟨⟨p, j⟩, hpj⟩ hk
      rcases j with _ | j
      · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hr _ hk rfl; dsimp only at this; omega⟩
        simp only [c, par, ex, en, ite_true, row, Nat.add_sub_cancel]
        show col b p * b (.L ((col b p)⁻¹ (p + 1))) * (s 4 * s 5) * s 2 * s 0 * (b (.L 1))⁻¹ * b (.L 1) = _
        rw [inv_mul_cancel_right]; rfl
      · simp only [c, par, ex, en, Nat.add_sub_cancel, show j + 1 ≠ 0 by omega, ite_false]
        show row m b p j * b (.J ((row m b p j)⁻¹ (m + 2 - j))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹ * b (.J 1) = _
        rw [inv_mul_cancel_right]; rfl
    · intro k k' hk hk' h1 h2
      have a1 := congrArg (fun k : Pairs m => k.1.1) h1
      have a2 := congrArg (fun k : Pairs m => k.1.2) h1
      by_cases h0 : k.1.2 = 0 <;> by_cases h0' : k'.1.2 = 0
      · have := hr k hk h0; have := hr k' hk' h0'
        simp only [par, h0, h0', ite_true] at a1
        exact Subtype.ext (Prod.ext (by omega) (by omega))
      · simp only [ex, h0, h0', ite_true, ite_false] at h2; cases h2
      · simp only [ex, h0, h0', ite_true, ite_false] at h2; cases h2
      · simp only [par, h0, h0', ite_false] at a1 a2
        exact Subtype.ext (Prod.ext (by omega) (by omega))
    · intro k k' hk hk' h1 h2
      subst h1
      have := k'.2
      by_cases h0 : k'.1.2 = 0
      · have h3 := hr k' hk' h0
        have h4 : (par k').1 = (k'.1.1 - 1, 0) := by simp [par, h0]
        have h5 := hr _ hk (by rw [h4])
        rw [h4] at h5
        simp only [ex, en, h0, h4, ite_true, Item.L.injEq] at h2
        have h6 := (hf (k'.1.1 - 1) (by omega)).2.2
        rw [h2, (col_ok hm h (k'.1.1 - 1) (by omega)).2.2.2 h5] at h6
        omega
      · have h4 : (par k').1 = (k'.1.1, k'.1.2 - 1) := by simp [par, h0]
        by_cases h5 : k'.1.2 - 1 = 0
        · simp only [ex, en, h0, h4, h5, ite_true, ite_false] at h2; cases h2
        · simp only [ex, en, h0, h4, h5, ite_false, Item.J.injEq] at h2
          have h6 := (he k'.1.1 (k'.1.2 - 1) (by omega)).2.2
          rw [h2, (row_ok hm h (show k'.1.1 ≤ m + 2 by omega) (k'.1.2 - 1) (by omega)).2.2.2 (by omega)] at h6
          omega
    · intro k k' hk
      have h0 := hk 0 (.inl rfl)
      have h1 := hk (m + 3) (.inr (by omega))
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at h0 h1
      rw [(ok k).2.1, (ok k').2.1] at h0
      rw [(ok k).2.2.1, (ok k').2.2.1] at h1
      have := k.2; have := k'.2
      exact Subtype.ext (Prod.ext (by omega) (by omega))
  · refine built_rank (fun k => k.1.1 * (m + 4) + k.1.2) ?_ (by simp [r]) ((m + 4) * (m + 4) + (m + 2)) ?_ ?_
    · intro k k' hk
      have h1 := k.2; have h2 := k'.2
      dsimp only at hk
      have e1 : k.1.1 = k'.1.1 := by
        have := congrArg (· / (m + 4)) hk
        rwa [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_comm, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), add_zero, add_zero] at this
      rw [e1] at hk
      exact Subtype.ext (Prod.ext e1 (by omega))
    · intro k
      have h1 := k.2
      have : k.1.1 * (m + 4) ≤ (m + 4) * (m + 4) := Nat.mul_le_mul_right _ (by omega)
      show k.1.1 * (m + 4) + k.1.2 ≤ _
      omega
    · intro k hk
      by_cases h0 : k.1.2 = 0
      · have h1 := hr k hk h0
        have h4 : (par k).1 = (k.1.1 - 1, 0) := by simp [par, h0]
        rw [h4, h0]
        have := (Nat.mul_lt_mul_right (show 0 < m + 4 by omega)).2 (show k.1.1 - 1 < k.1.1 by omega)
        omega
      · have h4 : (par k).1 = (k.1.1, k.1.2 - 1) := by simp [par, h0]
        rw [h4]; show k.1.1 * (m + 4) + (k.1.2 - 1) < _; omega
  · rw [(ok k).2.1, (ok k).2.2.1]; have := k.2; omega
  · intro x hx hlt
    have hq : x (m + 3) ≤ m + 3 := by
      by_contra hc
      have := x.injective (hx (x (m + 3)) (by omega)); omega
    refine ⟨⟨(x 0, m + 3 - x (m + 3)), by dsimp only; omega⟩, cosE x hx _ rfl ?_⟩
    dsimp only; omega

end Flips2
