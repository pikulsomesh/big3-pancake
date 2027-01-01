import PancakeBounds.ThreeGd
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
structure RK' (ψ : ℤ → ℤ) (q d : ℤ) : Prop where
  dir : d = 1 ∨ d = -1
  r0 : rr ψ q = 0
  r1 : d = 1 → rr ψ (q + 1) = 1 ∧ rr ψ (q + 2) = 2 ∧ rr ψ (q - 1) = 2
  r2 : d = -1 → rr ψ (q - 1) = 2 ∧ rr ψ (q - 2) = 1 ∧ rr ψ (q + 1) = 1
/-- the values of `rr` at a letter `s` of a pair `s, s + δ` -/
structure RN' (ψ : ℤ → ℤ) (s δ : ℤ) : Prop where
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

theorem RK'.blk {q d : ℤ} (h : RK' ψ q d) : Blk p ψ Out ⟨i₀, 3, q, d⟩ := by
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

theorem RN'.blk {s δ : ℤ} (h : RN' ψ s δ) (hu : Out (s - δ) → Out (s + 2 * δ) → p (s + δ) = s - δ → p s ≠ s + 2 * δ) : Blk p ψ Out ⟨i₀, 2, s, δ⟩ := by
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

theorem RN'.blkc {s δ : ℤ} (h : RN' ψ s δ) : Blk p ψ Out ⟨i₀, 4, s + 2 * δ, -δ⟩ := by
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

/-- a kept single `q`, joined to the pair beside it in direction `d`; around it the phase is constant -/
structure RK (ψ : ℤ → ℤ) (m q d : ℤ) : Prop where
  dir : d = 1 ∨ d = -1
  c : ∃ c, (q - c) % 3 = 0 ∧ (∀ x, q - 2 ≤ x → x ≤ q + 2 → ψ x = c) ∧ (q + 2 ≤ m - 3 ∨ m + 3 ≤ q - 2)
/-- a letter `s` of the pair `s, s + δ`; around it the phase is constant -/
structure RN (ψ : ℤ → ℤ) (m s δ : ℤ) : Prop where
  c : ∃ c, (δ = 1 ∧ (s - c) % 3 = 1 ∧ (∀ x, s - 1 ≤ x → x ≤ s + 3 → ψ x = c) ∧ (s + 2 ≤ m - 2 ∨ m + 2 ≤ s - 1)) ∨
    (δ = -1 ∧ (s - c) % 3 = 2 ∧ (∀ x, s - 3 ≤ x → x ≤ s + 1 → ψ x = c) ∧ (s + 1 ≤ m - 2 ∨ m + 2 ≤ s - 2))

theorem RK.old {m q d : ℤ} (h : RK ψ m q d) : RK' ψ q d := by
  obtain ⟨hd, c, h0, h1, -⟩ := h
  have e : ∀ x, q - 2 ≤ x → x ≤ q + 2 → rr ψ x = (x - c) % 3 := fun x a b => by unfold rr; rw [h1 x a b]
  refine ⟨hd, by rw [e q (by omega) (by omega)]; exact h0, fun _ => ⟨?_, ?_, ?_⟩, fun _ => ⟨?_, ?_, ?_⟩⟩ <;> rw [e _ (by omega) (by omega)] <;> omega
theorem RN.dir {m s δ : ℤ} (h : RN ψ m s δ) : δ = 1 ∨ δ = -1 := by obtain ⟨c, ⟨h, -⟩ | ⟨h, -⟩⟩ := h; exacts [.inl h, .inr h]
theorem RN.old {m s δ : ℤ} (h : RN ψ m s δ) : RN' ψ s δ := by
  obtain ⟨c, ⟨rfl, h0, h1, -⟩ | ⟨rfl, h0, h1, -⟩⟩ := h
  · have e : ∀ x, s - 1 ≤ x → x ≤ s + 3 → rr ψ x = (x - c) % 3 := fun x a b => by unfold rr; rw [h1 x a b]
    refine ⟨.inl rfl, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => by omega⟩ <;> rw [e _ (by omega) (by omega)] <;> omega
  · have e : ∀ x, s - 3 ≤ x → x ≤ s + 1 → rr ψ x = (x - c) % 3 := fun x a b => by unfold rr; rw [h1 x a b]
    refine ⟨.inr rfl, fun h => by omega, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> rw [e _ (by omega) (by omega)] <;> omega

/-! ### Blocks are disjoint -/
/-- a block around the centre -/
def Mid (m : ℤ) (b : Bk) : Prop := ∀ x, b.In x → m - 2 ≤ x ∧ x ≤ m + 2
theorem mid3 {m e : ℤ} : Mid m ⟨i₀, 3, m - e, e⟩ := fun x h => by unfold Bk.In at h; simp only at h; omega
theorem mid4 {m e : ℤ} : Mid m ⟨i₀, 4, m - 2 * e, e⟩ := fun x h => by unfold Bk.In at h; simp only at h; omega
theorem mid5 {m e : ℤ} : Mid m ⟨i₀, 5, m - 2 * e, e⟩ := fun x h => by unfold Bk.In at h; simp only at h; omega

theorem dis_MK {m q d : ℤ} {b : Bk} {i : ℕ} (hb : Mid m b) (h : RK ψ m q d) : ∀ x, b.In x → Bk.In ⟨i, 3, q, d⟩ x → False := fun x h1 h2 => by
  have := hb x h1
  obtain ⟨hd, c, -, -, h3⟩ := h
  unfold Bk.In at h2; simp only at h2; omega
theorem dis_MN {m s δ : ℤ} {b : Bk} {i : ℕ} (hb : Mid m b) (l : rr ψ (m - 2) = 0) (u : rr ψ (m + 2) = 0) (h : RN ψ m s δ) : ∀ x, b.In x → Bk.In ⟨i, 2, s, δ⟩ x → False := fun x h1 h2 => by
  have h3 := hb x h1
  unfold rr at l u
  unfold Bk.In at h2
  obtain ⟨c, ⟨rfl, h4, h5, h6⟩ | ⟨rfl, h4, h5, h6⟩⟩ := h
  · norm_num at h2
    have h7 := h5 x (by omega) (by omega)
    rcases h6 with h6 | h6
    · obtain rfl : x = m - 2 := by omega
      rw [h7] at l; omega
    · obtain rfl : x = m + 2 := by omega
      rw [h7] at u; omega
  · norm_num at h2
    have h7 := h5 x (by omega) (by omega)
    rcases h6 with h6 | h6
    · obtain rfl : x = m - 2 := by omega
      rw [h7] at l; omega
    · obtain rfl : x = m + 2 := by omega
      rw [h7] at u; omega
theorem dis_KK {m q d q' d' : ℤ} {i i' : ℕ} (h : RK ψ m q d) (h' : RK ψ m q' d') (hne : q ≠ q') (hdd : q - 4 ≤ q' → q' ≤ q + 4 → d = d') :
    ∀ x, Bk.In ⟨i, 3, q, d⟩ x → Bk.In ⟨i', 3, q', d'⟩ x → False := fun x h1 h2 => by
  obtain ⟨hd, c, a1, a2, a3⟩ := h; obtain ⟨hd', c', b1, b2, b3⟩ := h'
  unfold Bk.In at h1 h2; simp only at h1 h2
  have e1 := a2 x (by omega) (by omega); have e2 := b2 x (by omega) (by omega)
  have := hdd (by omega) (by omega)
  omega
theorem dis_KN {m q d s δ : ℤ} {i i' : ℕ} (h : RK ψ m q d) (h' : RN ψ m s δ) (h1 : s ≠ q + d) (h2 : s ≠ q + 2 * d) :
    ∀ x, Bk.In ⟨i, 3, q, d⟩ x → Bk.In ⟨i', 2, s, δ⟩ x → False := fun x h3 h4 => by
  obtain ⟨hd, c, a1, a2, a3⟩ := h
  unfold Bk.In at h3 h4; simp only at h3 h4
  have e1 := a2 x (by omega) (by omega)
  obtain ⟨c', ⟨rfl, b1, b2, b3⟩ | ⟨rfl, b1, b2, b3⟩⟩ := h'
  · have e2 := b2 x (by omega) (by omega); omega
  · have e2 := b2 x (by omega) (by omega); omega
end

/-! ### The picture of a group -/
theorem zm (a b : ℤ) : ((a : ℤ) : ZMod 3) = ((b : ℤ) : ZMod 3) ↔ (a - b) % 3 = 0 := by
  rw [ZMod.intCast_eq_intCast_iff]; unfold Int.ModEq; push_cast; omega
theorem zv (a : ZMod 3) : (((a.val : ℕ) : ℤ) : ZMod 3) = a := by simp

section
variable {n H top : ℤ} {p : Equiv.Perm ℤ} {φ : ℤ → ZMod 3} {m : ℤ} {W : ℕ}

theorem Clean.same (hH : 0 < H) (hC : Clean n H p top W m) {x y : ℤ} (hb : Ball p W m x) (h1 : x - 9 ≤ y) (h2 : y ≤ x + 9) : y / H = x / H := by
  have h := (hC x hb).2.2.1
  have a := Int.ediv_le_ediv hH h1; have b := Int.ediv_le_ediv hH h2
  have a' := Int.ediv_le_ediv hH (show x - 9 ≤ x by omega); have b' := Int.ediv_le_ediv hH (show x ≤ x + 9 by omega)
  omega

theorem pic_far {x : ℤ} (h : x / H ≠ m / H) : pic H φ m x = ((φ (x / H)).val : ℤ) := by unfold pic; rw [ite_eq_right h]
theorem pic_left {x : ℤ} (h : x / H = m / H) (h1 : x ≤ m) : pic H φ m x = m + 1 := by unfold pic; rw [ite_eq_left h, ite_eq_left h1]
theorem pic_right {x : ℤ} (h : x / H = m / H) (h1 : m < x) : pic H φ m x = m + 2 := by unfold pic; rw [ite_eq_left h, ite_eq_right (by omega)]

theorem Kp_iff (x : ℤ) : Kp H φ m x ↔ rr (pic H φ m) x = 0 := by
  have e1 : ((x : ℤ) : ZMod 3) = m + 1 ↔ (x - (m + 1)) % 3 = 0 := by rw [← zm]; push_cast; rfl
  have e2 : ((x : ℤ) : ZMod 3) = m + 2 ↔ (x - (m + 2)) % 3 = 0 := by rw [← zm]; push_cast; rfl
  unfold Kp rr
  rw [e1, e2]
  by_cases h : x / H = m / H
  · by_cases h1 : x ≤ m
    · rw [pic_left h h1]; simp only [h, true_and, ne_eq, not_true_eq_false, false_and, or_false]; omega
    · rw [pic_right h (by omega)]; simp only [h, true_and, ne_eq, not_true_eq_false, false_and, or_false]; omega
  · have e3 : ((x : ℤ) : ZMod 3) = φ (x / H) ↔ (x - ((φ (x / H)).val : ℤ)) % 3 = 0 := by rw [← zm, zv]
    rw [pic_far h, e3]; simp only [h, false_and, ne_eq, not_false_eq_true, true_and, false_or]

theorem Kp.rk (hH : 0 < H) (hC : Clean n H p top W m) {q d : ℤ} (hb : Ball p W m q) (hk : Kp H φ m q) (h1 : q ≠ m - 2) (h2 : q ≠ m + 2) (hd : Dir H m q d) :
    RK (pic H φ m) m q d := by
  refine ⟨hd.1, ?_⟩
  rw [Kp_iff] at hk
  unfold rr at hk
  by_cases h : q / H = m / H
  · have hs : ∀ x, q - 2 ≤ x → x ≤ q + 2 → x / H = m / H := fun x a b => (hC.same hH hb (by omega) (by omega)).trans h
    by_cases h3 : q ≤ m
    · rw [pic_left h h3] at hk
      exact ⟨m + 1, hk, fun x a b => pic_left (hs x a b) (by omega), by omega⟩
    · rw [pic_right h (by omega)] at hk
      exact ⟨m + 2, hk, fun x a b => pic_right (hs x a b) (by omega), by omega⟩
  · rw [pic_far h] at hk
    refine ⟨_, hk, fun x a b => ?_, ?_⟩
    · have := hC.same hH hb (y := x) (by omega) (by omega)
      rw [pic_far (by rw [this]; exact h), this]
    · by_contra h4
      exact h (hC.same hH hb (y := m) (by omega) (by omega)).symm
theorem new_rn (hH : 0 < H) (hC : Clean n H p top W m) {s : ℤ} (hb : Ball p W m s) (hk : ¬ Kp H φ m s) (h0 : s ≠ m) (h1 : s ≠ m - 1) (h2 : s ≠ m + 1) :
    ∃ δ, RN (pic H φ m) m s δ := by
  rw [Kp_iff] at hk
  unfold rr at hk
  have hh : ∀ c : ℤ, (s - c) % 3 ≠ 0 → (s - c) % 3 = 1 ∨ (s - c) % 3 = 2 := fun c h => by omega
  by_cases h : s / H = m / H
  · have hs : ∀ x, s - 3 ≤ x → x ≤ s + 3 → x / H = m / H := fun x a b => (hC.same hH hb (by omega) (by omega)).trans h
    by_cases h3 : s ≤ m
    · rw [pic_left h h3] at hk
      rcases hh _ hk with h4 | h4
      · exact ⟨1, _, .inl ⟨rfl, h4, fun x a b => pic_left (hs x (by omega) (by omega)) (by omega), by omega⟩⟩
      · exact ⟨-1, _, .inr ⟨rfl, h4, fun x a b => pic_left (hs x (by omega) (by omega)) (by omega), by omega⟩⟩
    · rw [pic_right h (by omega)] at hk
      rcases hh _ hk with h4 | h4
      · exact ⟨1, _, .inl ⟨rfl, h4, fun x a b => pic_right (hs x (by omega) (by omega)) (by omega), by omega⟩⟩
      · exact ⟨-1, _, .inr ⟨rfl, h4, fun x a b => pic_right (hs x (by omega) (by omega)) (by omega), by omega⟩⟩
  · rw [pic_far h] at hk
    have hs : ∀ x, s - 3 ≤ x → x ≤ s + 3 → pic H φ m x = ((φ (s / H)).val : ℤ) := fun x a b => by
      have := hC.same hH hb (y := x) (by omega) (by omega)
      rw [pic_far (by rw [this]; exact h), this]
    have hf : s + 9 < m ∨ m < s - 9 := by
      by_contra h4
      exact h (hC.same hH hb (y := m) (by omega) (by omega)).symm
    rcases hh _ hk with h4 | h4
    · exact ⟨1, _, .inl ⟨rfl, h4, fun x a b => hs x (by omega) (by omega), by omega⟩⟩
    · exact ⟨-1, _, .inr ⟨rfl, h4, fun x a b => hs x (by omega) (by omega), by omega⟩⟩
theorem pic_rm (hH : 0 < H) (hC : Clean n H p top W m) : RM (pic H φ m) m := by
  have hs : ∀ x, m - 3 ≤ x → x ≤ m + 3 → x / H = m / H := fun x a b => hC.same hH ((Ball.zero m).mono (Nat.zero_le _)) (by omega) (by omega)
  have hl : ∀ x, m - 3 ≤ x → x ≤ m → rr (pic H φ m) x = (x - (m + 1)) % 3 := fun x a b => by unfold rr; rw [pic_left (hs x a (by omega)) b]
  have hr : ∀ x, m < x → x ≤ m + 3 → rr (pic H φ m) x = (x - (m + 2)) % 3 := fun x a b => by unfold rr; rw [pic_right (hs x (by omega) b) a]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl _ (by omega) (by omega)]; omega
  · rw [hl _ (by omega) (by omega)]; omega
  · rw [hl _ (by omega) (by omega)]; omega
  · rw [hl _ (by omega) (by omega)]; omega
  · rw [hr _ (by omega) (by omega)]; omega
  · rw [hr _ (by omega) (by omega)]; omega
  · rw [hr _ (by omega) (by omega)]; omega
end
end Pancake.Three
