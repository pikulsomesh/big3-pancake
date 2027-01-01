import PancakeBounds.ThreeIns
import PancakeBounds.ThreeRules

/-!
# Between the rules and the last assembly

The predicates `Gd`, `Gd₂`, `Dp` for which the rules of `ThreeRules.lean` are proved from the lists (`RulesHold`), and what the last assembly needs
about them: a shape stays a shape if the phases are changed away from it (`Ins.congr`).
-/

namespace Pancake.Three
open Pancake.FT

/-- the phase at `x` in the picture of a group at `m`: one step up directly after `m` -/
def pic (H : ℤ) (φ : ℤ → ZMod 3) (m x : ℤ) : ℤ :=
  if x / H = m / H then (if x ≤ m then m + 1 else m + 2) else ((φ (x / H)).val : ℤ)
/-- the phase at `z` in the picture of a double group at `x < x'`, with the pairs `(t, t + 1)`, `(t + 2, t + 3)` in between -/
def pic₂ (H : ℤ) (φ : ℤ → ZMod 3) (x t x' z : ℤ) : ℤ :=
  if z / H = x / H then (if z ≤ x then x + 1 else if z ≤ t + 1 then x + 2 else if z ≤ x' then x + 1 else x + 2) else ((φ (z / H)).val : ℤ)
/-- the phase at `x` without groups -/
def pic₀ (H : ℤ) (φ : ℤ → ZMod 3) (x : ℤ) : ℤ := ((φ (x / H)).val : ℤ)

/-- two base pairs in one block -/
def Two (ψ : ℤ → ℤ) (S : Shape) (g : ℕ → ℤ) (dir : ℕ → Bool) : Prop :=
  ∃ B ∈ S.blk, ∃ e e', e ≠ e' ∧
    (rr ψ e = 1 ∧ ∃ i i', [i, i'] <:+: B ∧ ((dir i = true ∧ g i = e) ∨ (dir i = false ∧ g i' = e))) ∧
    (rr ψ e' = 1 ∧ ∃ i i', [i, i'] <:+: B ∧ ((dir i = true ∧ g i = e') ∨ (dir i = false ∧ g i' = e')))

/-- the group at `m` can be made at the phases `φ` -/
def Gd (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (φ : ℤ → ZMod 3) (m : ℤ) : Prop :=
  Clean n H p top 50 m ∧ ∃ S g dir, Ins p (pic H φ m) m S g dir
/-- the double group at `x < x'` can be made -/
def Gd₂ (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (x x' : ℤ) : Prop :=
  Clean n H p top 50 x ∧ Clean n H p top 50 x' ∧ x / H = x' / H ∧ ∃ t, x < t ∧ t + 3 < x' ∧ (x : ZMod 3) = t ∧ (x' : ZMod 3) = t ∧
    ∀ φ : ℤ → ZMod 3, ∃ g dir g' dir', Ins p (pic₂ H φ x t x') x Shape.s0 g dir ∧ Ins p (pic₂ H φ x t x') x' Shape.s0 g' dir' ∧
      ∀ i < Shape.s0.k, ∀ j < Shape.s0.k, g i ≠ g' j
/-- a direct place at `m`, in base phase `m` -/
def Dp (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (m : ℤ) : Prop :=
  Clean n H p top 50 m ∧ ∀ φ : ℤ → ZMod 3, φ (m / H) = m → ∃ S g dir, Ins p (pic₀ H φ) m S g dir ∧ Two (pic₀ H φ) S g dir

/-- **The rules follow from the lists** (statement; the proof is `rules_hold` in `ThreeHold.lean`) -/
def RulesHold : Prop := ∀ (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ), 0 < H → (∀ x, 0 ≤ x → x < n → p x ≠ x) →
  Rules n H p top (Gd n H p top) (Gd₂ n H p top) (Dp n H p top)

/-- **The goal** -/
def Below : Prop := ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (P n : ℚ) ≤ (4 / 3 - δ) * n + C

theorem Dn.congr {p : Equiv.Perm ℤ} {κ κ' : ℤ → Prop} {X e m : ℤ} {k : ℕ} (hX : Ball p k m X) (h : ∀ x, Ball p (k + 2) m x → (κ x ↔ κ' x)) (hd : Dn p κ X e) : Dn p κ' X e := by
  obtain ⟨h1, h2 | ⟨u, h2, h3, h4⟩⟩ := hd
  · exact ⟨fun h3 => h1 ((h e ((hX.step (.inr (.inr (.inr h2)))).mono (by omega))).2 h3), .inl h2⟩
  · have a1 : Ball p (k + 1) m u := hX.step (.inr (.inr (.inr h3)))
    exact ⟨fun h5 => h1 ((h e (a1.step (.inr (.inr (.inr h4))))).2 h5), .inr ⟨u, (h u (a1.mono (by omega))).1 h2, h3, h4⟩⟩
theorem Up.congr {p : Equiv.Perm ℤ} {κ κ' : ℤ → Prop} {Y e m : ℤ} {k : ℕ} (hY : Ball p k m Y) (h : ∀ x, Ball p (k + 2) m x → (κ x ↔ κ' x)) (hd : Up p κ Y e) : Up p κ' Y e := by
  have a1 : Ball p (k + 1) m (p Y) := hY.step (.inr (.inr (.inl rfl)))
  obtain ⟨h1, rfl | ⟨h2, rfl⟩⟩ := hd
  · exact ⟨fun h3 => h1 ((h _ (a1.mono (by omega))).2 h3), .inl rfl⟩
  · exact ⟨fun h3 => h1 ((h _ (a1.step (.inr (.inr (.inl rfl))))).2 h3), .inr ⟨(h _ (a1.mono (by omega))).1 h2, rfl⟩⟩
theorem Ex.congr {p : Equiv.Perm ℤ} {κ κ' : ℤ → Prop} {X Y m : ℤ} {k : ℕ} (hX : Ball p k m X) (hY : Ball p k m Y) (h : ∀ x, Ball p (k + 2) m x → (κ x ↔ κ' x))
    (hd : Ex p κ X Y) : Ex p κ' X Y := by
  rcases hd with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
  · exact .inl ⟨e, h1.congr hX h, h2⟩
  · exact .inr ⟨e, h1.congr hY h, h2⟩

/-- **Phases may be changed away from the shape.** -/
theorem Ins.congr {p : Equiv.Perm ℤ} {ψ ψ' : ℤ → ℤ} {m : ℤ} {S : Shape} {g : ℕ → ℤ} {dir : ℕ → Bool} (h : Ins p ψ m S g dir) (he : ∀ x, Ball p 14 m x → rr ψ' x = rr ψ x) :
    Ins p ψ' m S g dir := by
  have hg : ∀ i < S.k, rr ψ' (g i) = rr ψ (g i) := fun i hi => he _ ((h.ball i hi).mono (by omega))
  have hS : ∀ x, Ball p 14 m x → (Sgl ψ S g x ↔ Sgl ψ' S g x) := fun x hx => by unfold Sgl; rw [he x hx]
  have hmem : ∀ B ∈ S.blk, ∀ i i', [i, i'] <:+: B → i < S.k ∧ i' < S.k := fun B hB i i' hi => by
    have := hi.subset
    exact ⟨h.ok.1 B hB i (this (by simp)), h.ok.1 B hB i' (this (by simp))⟩
  refine ⟨h.good, h.ok, h.inn, h.size, h.mid, h.right, h.inj, h.run, h.up, h.ball, fun i hi h1 => h.one i hi (hg i hi ▸ h1), fun i hi h1 => h.two i hi (hg i hi ▸ h1), ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, i', h1, h2⟩ := h.base B hB
    obtain ⟨hi, hi'⟩ := hmem B hB i i' h1
    exact ⟨i, i', h1, by rw [hg i hi, hg i' hi']; exact h2⟩
  · intro B hB i i' u w h1 h2 h3 h4 h5
    have hi := h.ok.1 B hB i (List.mem_of_mem_head? h1); have hi' := h.ok.1 B hB i' (List.mem_of_mem_getLast? h2)
    have b1 := h.ball i hi; have b2 := h.ball i' hi'
    have hu : Ball p 12 m u ∧ Ball p 12 m w := by
      rcases h3 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact ⟨b1, b2⟩
      · exact ⟨b2, b1⟩
    exact h.uncr B hB i i' u w h1 h2 h3 ((hS _ (hu.1.sub1.mono (by omega))).2 h4) ((hS _ (hu.2.add1.mono (by omega))).2 h5)
  · intro pat hpat
    obtain ⟨x, y, h1, h2, h3, h4⟩ := h.excl pat hpat
    exact ⟨x, y, h1, h2, h3, h4.congr (h.ball x h2) (h.ball y h3) hS⟩

theorem Two.congr {p : Equiv.Perm ℤ} {ψ ψ' : ℤ → ℤ} {m : ℤ} {S : Shape} {g : ℕ → ℤ} {dir : ℕ → Bool} (hI : Ins p ψ m S g dir) (h : Two ψ S g dir)
    (he : ∀ x, Ball p 14 m x → rr ψ' x = rr ψ x) : Two ψ' S g dir := by
  obtain ⟨B, hB, e, e', hne, ⟨h1, i, i', h2, h3⟩, ⟨h4, j, j', h5, h6⟩⟩ := h
  have hmem : ∀ i i', [i, i'] <:+: B → Ball p 12 m (g i) ∧ Ball p 12 m (g i') := fun i i' hi => by
    have := hi.subset
    exact ⟨hI.ball _ (hI.ok.1 B hB i (this (by simp))), hI.ball _ (hI.ok.1 B hB i' (this (by simp)))⟩
  have b1 : Ball p 14 m e := by
    have := hmem i i' h2
    rcases h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact this.1.mono (by omega)
    · exact this.2.mono (by omega)
  have b2 : Ball p 14 m e' := by
    have := hmem j j' h5
    rcases h6 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact this.1.mono (by omega)
    · exact this.2.mono (by omega)
  exact ⟨B, hB, e, e', hne, ⟨by rw [he e b1]; exact h1, i, i', h2, h3⟩, ⟨by rw [he e' b2]; exact h4, j, j', h5, h6⟩⟩
end Pancake.Three
