import PancakeBounds.ThreeIns
import PancakeBounds.ShapeLists

/-!
# The rules follow from the lists
-/

namespace Pancake.Three
open Pancake.FT

/-! ### The blocks of the shapes -/
section
variable {p : Equiv.Perm ℤ} {ψ : ℤ → ℤ} {Out : ℤ → Prop} {i₀ : ℕ}

/-- the values of `rr` at a single `q` that is joined to the pair beside it in direction `d` -/
structure RK (ψ : ℤ → ℤ) (q d : ℤ) : Prop where
  dir : d = 1 ∨ d = -1
  r0 : rr ψ q = 0
  r1 : d = 1 → rr ψ (q + 1) = 1 ∧ rr ψ (q + 2) = 2 ∧ rr ψ (q - 1) = 2
  r2 : d = -1 → rr ψ (q - 1) = 2 ∧ rr ψ (q - 2) = 1 ∧ rr ψ (q + 1) = 1
/-- the values of `rr` at a letter `s` of a pair `s, s + δ` -/
structure RN (ψ : ℤ → ℤ) (s δ : ℤ) : Prop where
  dir : δ = 1 ∨ δ = -1
  r1 : δ = 1 → rr ψ (s - 1) = 0 ∧ rr ψ s = 1 ∧ rr ψ (s + 1) = 2 ∧ rr ψ (s + 2) = 0 ∧ rr ψ (s + 3) = 1
  r2 : δ = -1 → rr ψ (s + 1) = 0 ∧ rr ψ s = 2 ∧ rr ψ (s - 1) = 1 ∧ rr ψ (s - 2) = 0 ∧ rr ψ (s - 3) = 2
/-- the values of `rr` near the centre -/
structure RM (ψ : ℤ → ℤ) (m : ℤ) : Prop where
  l3 : rr ψ (m - 3) = 2
  l2 : rr ψ (m - 2) = 0
  l1 : rr ψ (m - 1) = 1
  c0 : rr ψ m = 2
  u1 : rr ψ (m + 1) = 2
  u2 : rr ψ (m + 2) = 0
  u3 : rr ψ (m + 3) = 1

theorem RK.blk {q d : ℤ} (h : RK ψ q d) : Blk p ψ Out ⟨i₀, 3, q, d⟩ := by
  obtain ⟨hd, r0, r1, r2⟩ := h
  rcases hd with rfl | rfl
  · obtain ⟨a1, a2, a3⟩ := r1 rfl
    have key : ∀ x, Bk.In ⟨i₀, 3, q, 1⟩ x ↔ x = q ∨ x = q + 1 ∨ x = q + 2 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inl rfl, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨q + 1, by rw [key]; simp, a1⟩, fun _ _ h => ?_⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl <;> omega
    · simp only at h; omega
  · obtain ⟨a1, a2, a3⟩ := r2 rfl
    have key : ∀ x, Bk.In ⟨i₀, 3, q, -1⟩ x ↔ x = q ∨ x = q - 1 ∨ x = q - 2 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inr rfl, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨q - 2, by rw [key]; simp, a2⟩, fun _ _ h => ?_⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl <;> omega
    · simp only [sub_neg_eq_add] at h; omega

theorem RN.blk {s δ : ℤ} (h : RN ψ s δ) (hu : Out (s - δ) → Out (s + 2 * δ) → p (s + δ) = s - δ → p s ≠ s + 2 * δ) : Blk p ψ Out ⟨i₀, 2, s, δ⟩ := by
  obtain ⟨hd, r1, r2⟩ := h
  have hunc : Out (s - δ) → Out (s + δ * ((2 : ℕ) : ℤ)) → rr ψ (s - δ) = 0 → rr ψ (s + δ * ((2 : ℕ) : ℤ)) = 0 →
      p (Bk.at' ⟨i₀, 2, s, δ⟩ (2 - 1)) = s - δ → p s ≠ s + δ * ((2 : ℕ) : ℤ) := by
    have e1 : s + δ * ((2 : ℕ) : ℤ) = s + 2 * δ := by push_cast; ring
    have e2 : Bk.at' ⟨i₀, 2, s, δ⟩ (2 - 1) = s + δ := by simp [Bk.at']
    rw [e1, e2]; exact fun h1 h2 _ _ => hu h1 h2
  rcases hd with rfl | rfl
  · obtain ⟨a0, a1, a2, a3, a4⟩ := r1 rfl
    have key : ∀ x, Bk.In ⟨i₀, 2, s, 1⟩ x ↔ x = s ∨ x = s + 1 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inl rfl, le_rfl, fun x hx h => ?_, fun x hx h => ?_, ⟨s, by rw [key]; simp, a1⟩, hunc⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega
  · obtain ⟨a0, a1, a2, a3, a4⟩ := r2 rfl
    have key : ∀ x, Bk.In ⟨i₀, 2, s, -1⟩ x ↔ x = s ∨ x = s - 1 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inr rfl, le_rfl, fun x hx h => ?_, fun x hx h => ?_, ⟨s - 1, by rw [key]; simp, a2⟩, hunc⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega

theorem RN.blkc {s δ : ℤ} (h : RN ψ s δ) : Blk p ψ Out ⟨i₀, 4, s + 2 * δ, -δ⟩ := by
  obtain ⟨hd, r1, r2⟩ := h
  rcases hd with rfl | rfl
  · obtain ⟨a0, a1, a2, a3, a4⟩ := r1 rfl
    have key : ∀ x, Bk.In ⟨i₀, 4, s + 2 * 1, -1⟩ x ↔ x = s - 1 ∨ x = s ∨ x = s + 1 ∨ x = s + 2 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inr rfl, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨s, by rw [key]; simp, a1⟩, fun _ _ h => ?_⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · simp only [show s + 2 * 1 - -1 = s + 3 by ring] at h; omega
  · obtain ⟨a0, a1, a2, a3, a4⟩ := r2 rfl
    have key : ∀ x, Bk.In ⟨i₀, 4, s + 2 * -1, - -1⟩ x ↔ x = s + 1 ∨ x = s ∨ x = s - 1 ∨ x = s - 2 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inl rfl, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨s - 1, by rw [key]; simp, a2⟩, fun _ _ h => ?_⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · simp only [show s + 2 * -1 - - -1 = s - 3 by ring] at h; omega

theorem RM.blk3 {m e : ℤ} (h : RM ψ m) (he : e = 1 ∨ e = -1) (hc : ¬ Cr p m) : Blk p ψ Out ⟨i₀, 3, m - e, e⟩ := by
  obtain ⟨l3, l2, l1, c0, u1, u2, u3⟩ := h
  have key : ∀ x, Bk.In ⟨i₀, 3, m - e, e⟩ x ↔ x = m - 1 ∨ x = m ∨ x = m + 1 := fun x => by unfold Bk.In; norm_num; omega
  refine ⟨he, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨m - 1, by rw [key]; simp, l1⟩, fun _ _ _ _ h1 h2 => hc ?_⟩
  · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl <;> omega
  · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl <;> omega
  · simp only [Bk.at'] at h1 h2
    rcases he with rfl | rfl
    · rw [show m - 1 + 1 * ((3 - 1 : ℕ) : ℤ) = m + 1 by omega, show m - 1 - 1 = m - 2 by ring] at h1
      rw [show m - 1 + 1 * ((3 : ℕ) : ℤ) = m + 2 by omega] at h2
      exact ⟨h1, h2⟩
    · rw [show m - -1 + -1 * ((3 - 1 : ℕ) : ℤ) = m - 1 by omega, show m - -1 - -1 = m + 2 by ring] at h1
      rw [show m - -1 = m + 1 by ring, show m + 1 + -1 * ((3 : ℕ) : ℤ) = m - 2 by omega] at h2
      exact ⟨h2, h1⟩
theorem RM.blk4 {m e : ℤ} (h : RM ψ m) (he : e = 1 ∨ e = -1) : Blk p ψ Out ⟨i₀, 4, m - 2 * e, e⟩ := by
  obtain ⟨l3, l2, l1, c0, u1, u2, u3⟩ := h
  rcases he with rfl | rfl
  · have key : ∀ x, Bk.In ⟨i₀, 4, m - 2 * 1, 1⟩ x ↔ x = m - 2 ∨ x = m - 1 ∨ x = m ∨ x = m + 1 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inl rfl, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨m - 1, by rw [key]; simp, l1⟩, fun _ _ h => ?_⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · simp only [show m - 2 * 1 - 1 = m - 3 by ring] at h; omega
  · have key : ∀ x, Bk.In ⟨i₀, 4, m - 2 * -1, -1⟩ x ↔ x = m + 2 ∨ x = m - 1 ∨ x = m ∨ x = m + 1 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inr rfl, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨m - 1, by rw [key]; simp, l1⟩, fun _ _ h => ?_⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> omega
    · simp only [show m - 2 * -1 - -1 = m + 3 by ring] at h; omega
theorem RM.blk5 {m e : ℤ} (h : RM ψ m) (he : e = 1 ∨ e = -1) : Blk p ψ Out ⟨i₀, 5, m - 2 * e, e⟩ := by
  obtain ⟨l3, l2, l1, c0, u1, u2, u3⟩ := h
  have key : ∀ x, Bk.In ⟨i₀, 5, m - 2 * e, e⟩ x ↔ x = m - 2 ∨ x = m - 1 ∨ x = m ∨ x = m + 1 ∨ x = m + 2 := fun x => by unfold Bk.In; norm_num; omega
  refine ⟨he, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨m - 1, by rw [key]; simp, l1⟩, fun _ _ h => ?_⟩
  · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only at h
    rcases he with rfl | rfl
    · rw [show m - 2 * 1 - 1 = m - 3 by ring] at h; omega
    · rw [show m - 2 * -1 - -1 = m + 3 by ring] at h; omega
end
end Pancake.Three
