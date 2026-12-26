import Flips2.Step

/-!
# The induction on the width
-/

namespace Flips2
open List

/-- trees whose nodes are numbered, parents first, can be built up -/
theorem built_rank {ι : Type*} {r : ι} {par : ι → ι} (f : ι → ℕ) (hf : Function.Injective f) (hr : f r = 0)
    (N : ℕ) (hN : ∀ k, f k ≤ N) (h : ∀ k, k ≠ r → f (par k) < f k) : Built r par Set.univ := by
  have key : ∀ j, Built r par {k | f k ≤ j} := by
    intro j
    induction j with
    | zero =>
      have : {k | f k ≤ 0} = {r} := by
        ext k
        exact ⟨fun h => hf (by rw [hr]; exact Nat.le_zero.1 h), fun h => by rw [h]; exact hr.le⟩
      rw [this]; exact .root
    | succ j ih =>
      by_cases hj : ∃ k, f k = j + 1
      · obtain ⟨k, hk⟩ := hj
        have h1 : {k | f k ≤ j + 1} = insert k {k | f k ≤ j} := by
          ext k'
          constructor
          · intro h'
            rcases Nat.eq_or_lt_of_le (show f k' ≤ j + 1 from h') with h2 | h2
            · exact .inl (hf (h2.trans hk.symm))
            · exact .inr (Nat.le_of_lt_succ h2)
          · rintro (rfl | h')
            · exact hk.le
            · exact Nat.le_succ_of_le h'
        rw [h1]
        refine .add ih (fun h' => ?_) ?_
        · have : f k ≤ j := h'; omega
        · have := h k (fun e => by rw [e, hr] at hk; omega)
          show f (par k) ≤ j; omega
      · have h1 : {k | f k ≤ j + 1} = {k | f k ≤ j} := by
          ext k'
          exact ⟨fun h' => Nat.le_of_lt_succ (lt_of_le_of_ne h' fun e => hj ⟨k', e⟩), fun h' => Nat.le_succ_of_le h'⟩
        rw [h1]; exact ih
  have h1 : (Set.univ : Set ι) = {k | f k ≤ N} := (Set.eq_univ_of_forall hN).symm
  rw [h1]; exact key N

theorem built_fin {N : ℕ} [NeZero N] {par : Fin N → Fin N} (h : ∀ k, k ≠ 0 → par k < k) :
    Built 0 par Set.univ :=
  built_rank (fun k => k.1) Fin.val_injective rfl N (fun k => k.2.le) h

variable {m : ℕ} {T : Set (W × ℕ)} {b : Item → W} {tJ tK tN : List (ℕ × ℕ)} {n : ℕ}

/-- the windows with last letters `1, 2, …`, each joined to the one before -/
def chain (m : ℕ) (b : Item → W) : ℕ → W
  | 0 => Equiv.swap 1 (m + 3)
  | k + 1 => chain m b k * b (.J ((chain m b k)⁻¹ (k + 2))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹

theorem chain_ok (hm : 4 ≤ m) (h : Full m T b tJ tK) : ∀ k ≤ m + 2,
    chain m b k ∈ G (m + 3) ∧ chain m b k (m + 3) = k + 1 ∧ (1 ≤ k → chain m b k 1 = k) := by
  have hJ : ∀ e, 1 ≤ e → e ≤ m + 2 → b (.J e) ∈ G (m + 2) := fun e h1 h2 =>
    h.win.bm _ (.inr (.inl ⟨e, h1, h2, rfl⟩))
  have G23 : G (m + 2) ≤ G (m + 3) := G_mono (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun i hi => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_right _ _, by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨e1, e2, e3⟩ := inv_range h1 h2 (by omega) hk
    refine ⟨?_, ?_, fun _ => ?_⟩
    · refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem h1 (G23 (hJ _ e1 e2))) ?_) ?_) ?_) (inv_mem (G23 (hJ 1 (by omega) (by omega))))
      · exact mul_mem (s_mem (by omega) (by omega)) (s_mem (by omega) (by omega))
      · exact s_mem (by omega) (by omega)
      · exact s_mem (by omega) (by omega)
    · show (chain m b k * b (.J ((chain m b k)⁻¹ (k + 2))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹) (m + 3) = _
      simp only [Equiv.Perm.mul_apply]
      rw [inv_mem (hJ 1 (by omega) (by omega)) (m + 3) (.inr (by omega)), show s (m + 2) (m + 3) = m + 2 from s_r _,
        show s m (m + 2) = m + 2 from s_ne (by omega) (by omega),
        show s 2 (m + 2) = m + 2 from s_ne (by omega) (by omega),
        show s 1 (m + 2) = m + 2 from s_ne (by omega) (by omega), h.J _ e1 e2, e3]
    · show (chain m b k * b (.J ((chain m b k)⁻¹ (k + 2))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹) 1 = _
      simp only [Equiv.Perm.mul_apply]
      have : (b (.J 1))⁻¹ 1 = m + 2 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact (h.J 1 (by omega) (by omega)).symm
      rw [this, show s (m + 2) (m + 2) = m + 3 from s_l _,
        show s m (m + 3) = m + 3 from s_ne (by omega) (by omega),
        show s 2 (m + 3) = m + 3 from s_ne (by omega) (by omega),
        show s 1 (m + 3) = m + 3 from s_ne (by omega) (by omega),
        hJ _ e1 e2 (m + 3) (.inr (by omega)), h2]
where
  inv_range {k : ℕ} (h1 : chain m b k ∈ G (m + 3)) (h2 : chain m b k (m + 3) = k + 1) (h0 : 0 < k + 2)
      (hk : k + 1 ≤ m + 2) : 1 ≤ (chain m b k)⁻¹ (k + 2) ∧ (chain m b k)⁻¹ (k + 2) ≤ m + 2 ∧
        chain m b k ((chain m b k)⁻¹ (k + 2)) = k + 2 := by
    have e3 : chain m b k ((chain m b k)⁻¹ (k + 2)) = k + 2 := by simp
    refine ⟨?_, ?_, e3⟩
    · by_contra h; rw [h1 _ (.inl (by omega))] at e3; omega
    · by_contra h
      rcases Nat.eq_or_lt_of_le (show m + 3 ≤ (chain m b k)⁻¹ (k + 2) by omega) with h' | h'
      · rw [← h', h2] at e3; omega
      · rw [h1 _ (.inr (by omega))] at e3; omega

/-- **The induction step.** -/
theorem Full.next (hm : 4 ≤ m) (h : Full m T b tJ tK) (hT : TyOK tJ tN n) (hK : Good tK nu) :
    ∃ T' b', Full (m + 1) T' b' tK tN := by
  have ok := chain_ok hm h
  let c : Fin (m + 3) → W := fun k => chain m b k
  let e : ℕ → ℕ := fun k => (chain m b k)⁻¹ (k + 2)
  have he : ∀ k ≤ m + 1, 1 ≤ e k ∧ e k ≤ m + 2 ∧ chain m b k (e k) = k + 2 := fun k hk =>
    chain_ok.inv_range (ok k (by omega)).1 (ok k (by omega)).2.1 (by omega) (by omega)
  have cosets : ∀ x ∈ G (m + 3), ∀ k : Fin (m + 3), x (m + 3) = k + 1 → (c k)⁻¹ * x ∈ G (m + 2) := by
    intro x hx k hk i hi
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    obtain ⟨h1, h2, _⟩ := ok k (by omega)
    by_cases h' : i = m + 3
    · subst h'; rw [hk]; exact h2.symm
    · rw [hx i (by omega), show c k i = i from h1 i (by omega)]
  refine grow (ι := Fin (m + 3)) (c := c) (r := 0) (par := fun k => ⟨k - 1, by omega⟩)
    (ex := fun k => .J (e (k - 1))) (en := fun _ => .J 1) hm h.win ?_ hT hK (.inl rfl) (fun k _ => ⟨_, rfl⟩)
    (built_fin ?_) (fun k => (ok k (by omega)).1) ?_ (k1 := 1) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _; obtain ⟨h1, h2, _⟩ := he (k - 1) (by omega); exact .inr (.inl ⟨_, h1, h2, rfl⟩)
    · intro k _; exact .inr (.inl ⟨1, le_rfl, by omega, rfl⟩)
    · intro k _; exact .inl ⟨_, _, rfl, rfl⟩
    · rintro ⟨k, hk⟩ hk0
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp [Fin.ext_iff] at hk0; omega⟩
      show chain m b (k + 1) * b (.J 1) = chain m b (k + 1 - 1) * b (.J (e (k + 1 - 1))) * (s 1 * s 2) * s m * s (m + 2)
      rw [Nat.add_sub_cancel]
      show chain m b k * b (.J ((chain m b k)⁻¹ (k + 2))) * (s 1 * s 2) * s m * s (m + 2) * (b (.J 1))⁻¹ * b (.J 1) = _
      rw [inv_mul_cancel_right]
    · intro k k' h1 h2 h3 _
      simp only [Fin.ext_iff, Fin.val_zero, ne_eq] at h1 h2 h3 ⊢; omega
    · intro k k' h1 h2 h3 h4
      simp only [Fin.ext_iff, Fin.val_zero, ne_eq, Item.J.injEq] at h1 h2 h3 h4
      rw [h3] at h4
      have h5 := (he k (by omega)).2.2
      rw [h4, (ok k (by omega)).2.2 (by omega)] at h5; omega
    · intro k k' hk
      have := hk (m + 3) (.inr (by omega))
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at this
      have h1 : c k' (m + 3) = k' + 1 := (ok k' (by omega)).2.1
      have h2 : c k (m + 3) = k + 1 := (ok k (by omega)).2.1
      rw [h1, h2] at this; exact Fin.ext (by omega)
  · intro k hk; simp only [Fin.ext_iff, Fin.val_zero, ne_eq] at hk; rw [Fin.lt_def]; dsimp only; omega
  · intro x hx
    have h1 : 1 ≤ x (m + 3) := by
      by_contra h
      have h0 : x 0 = 0 := hx 0 (.inl rfl)
      have : x (m + 3) = x 0 := by omega
      have := x.injective this; omega
    have h2 : x (m + 3) ≤ m + 3 := by
      by_contra h
      have h0 := hx (x (m + 3)) (.inr (by omega))
      have := x.injective h0; omega
    exact ⟨⟨x (m + 3) - 1, by omega⟩, cosets x hx _ (by dsimp only; omega)⟩
  · simp
  · intro f h1 h2
    -- a window whose last letter is not `f`
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 3), (k : ℕ) + 1 ≠ f := by
      by_cases h : f = 1
      · exact ⟨⟨1, by omega⟩, by dsimp only; omega⟩
      · exact ⟨⟨0, by omega⟩, by dsimp only; omega⟩
    obtain ⟨g1, g2, _⟩ := ok k (by omega)
    have e3 : chain m b k ((chain m b k)⁻¹ f) = f := by simp
    have e1 : 1 ≤ (chain m b k)⁻¹ f := by
      by_contra h; rw [g1 _ (.inl (by omega))] at e3; omega
    have e2 : (chain m b k)⁻¹ f ≤ m + 2 := by
      by_contra h
      rcases Nat.eq_or_lt_of_le (show m + 3 ≤ (chain m b k)⁻¹ f by omega) with h' | h'
      · rw [← h', g2] at e3; omega
      · rw [g1 _ (.inr (by omega))] at e3; omega
    refine ⟨k, _, .inr (.inr ⟨_, e1, e2, rfl⟩), ?_⟩
    rw [h.L _ e1 e2]; exact e3

theorem ok0 : TyOK T0 T1 0 := ⟨by omega, gad0, nu0, nu1⟩
theorem ok1 : TyOK T1 T2 1 := ⟨by omega, gad1, nu1, nu2⟩
theorem ok2 : TyOK T2 T0 1 := ⟨by omega, gad2, nu2, nu0⟩

/-- the three types -/
def Ty3 (t : List (ℕ × ℕ)) : Prop := t = T0 ∨ t = T1 ∨ t = T2

theorem Ty3.good {t} (h : Ty3 t) : Good t nu := by
  rcases h with rfl | rfl | rfl
  · exact nu0
  · exact nu1
  · exact nu2
theorem Ty3.ok {t} (h : Ty3 t) : ∃ t' n, TyOK t t' n ∧ Ty3 t' := by
  rcases h with rfl | rfl | rfl
  · exact ⟨_, _, ok0, .inr (.inl rfl)⟩
  · exact ⟨_, _, ok1, .inr (.inr rfl)⟩
  · exact ⟨_, _, ok2, .inl rfl⟩

/-- Full windows of every width, once there is one of width 7. -/
theorem all_widths (h7 : ∃ T b tJ tK, Full 5 T b tJ tK ∧ Ty3 tJ ∧ Ty3 tK) : ∀ m, 5 ≤ m →
    ∃ T b tJ tK, Full m T b tJ tK ∧ Ty3 tJ ∧ Ty3 tK := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h7
  | succ m hm ih =>
    obtain ⟨T, b, tJ, tK, h, h1, h2⟩ := ih
    obtain ⟨tN, n, h3, h4⟩ := h1.ok
    obtain ⟨T', b', h'⟩ := h.next (by omega) h3 h2.good
    exact ⟨T', b', tK, tN, h', h2, h4⟩

end Flips2
