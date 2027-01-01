import PancakeBounds.ThreeNear6

/-!
# The counting part, near half: steps 7 and 8

If moreover every domino has a letter that is a `q₁`, we get a contradiction.
-/

namespace Pancake.Three
section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {c : ℤ} {A : (ℤ → ZMod 3) → Prop}

/-- every domino has a letter that is a `q₁` -/
def AllD (H : ℤ) (p : Equiv.Perm ℤ) (V : ℤ → Prop) (c : ℤ) : Prop :=
  ∀ u e, V u → (e = 1 ∨ e = -1) → (u - c - e) % 3 = 0 → Q1 H p c u ∨ Q1 H p c (u + e)

theorem q12 {u : ℤ} (h1 : Q1 H p c u) (h2 : Q2 H p c u) : False := by
  obtain ⟨m, a1, a2, a3, a4⟩ := h1
  obtain ⟨m', e, b1, b2, b3, b4, b5, b6⟩ := h2
  have h := p.injective (a4.trans b6.symm)
  have := b4.2.2
  rcases b3 with rfl | rfl <;> omega

/-- letters outside the class `c` are a `q₁` or a `q₂` -/
theorem w7a (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {u : ℤ} (hu : Nz H p V 21 u) (hc : (u - c) % 3 ≠ 0) :
    Q1 H p c u ∨ Q2 H p c u := by
  rcases hU u hu.self hc with h | h | ⟨m, e, a1, a2, a3, a4⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have i := hZ.nb hH hu.self (d := -2 * e) (by omega) (by omega)
    rw [show u + -2 * e = m by rw [a4]; ring] at i
    have i1 := hZ.nb hH hu.self (d := -3 * e) (by omega) (by omega)
    rw [show u + -3 * e = m - e by rw [a4]; ring] at i1
    have h1 := (hu.go (y := m - e) (stepB (by rw [a2.up a3, a4])) i1)
    have h2 : Nz H p V 19 m := h1.go (by rcases a3 with rfl | rfl; exacts [Or.inl (by ring), Or.inr (Or.inl (by ring))]) (i.trans i1.symm)
    exact absurd a2 (w6 hZ hH hU h2 a1)

/-- the letter above a `q₁`, if it is near, is in the class `c` -/
theorem w7b (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {u : ℤ} (hu : Nz H p V 22 u) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hc : (u - c - e) % 3 = 0) (h : Q1 H p c u) (hi : p u / H = u / H) : (p u - c) % 3 = 0 := by
  by_contra h1
  rcases w7a hZ hH hU (hu.go (stepP p u) hi) h1 with ⟨m, a1, a2, a3, a4⟩ | ⟨m, e', a1, a2, a3, a4, a5, a6⟩
  · have := p.injective a4; rcases he with rfl | rfl <;> omega
  · have a7 := p.injective a6
    have a8 := a4.2.2
    obtain rfl : e' = -e := by rcases he with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    exact w4 hZ hH hU (hu.le (by omega)) he hc h ⟨m, a1, a2, by rw [a5, hi]; exact (hZ.nb hH hu.self (by omega) (by omega)).symm, by omega⟩

/-- **Step 7**: `q₂` is beside `m` -/
theorem w7 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) (hD : AllD H p V c) {m : ℤ} (hm : Nz H p V 9 m) (hc : (m - c) % 3 = 0)
    (hx : ¬ Cr p m) {e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m (p m) e) : ∃ g, (g = 1 ∨ g = -1) ∧ p (p m + e) = m - g := by
  rcases v2 hZ hH (hm.le (by omega)) hc hx he h with ⟨e', he', h'⟩ | ⟨-, h' | h'⟩
  · exfalso
    have h1 := w5 hZ hH hU hm hc hx he h he' h'
    have hq := hm.go (stepP p m) h.1
    have hri := hZ.nb hH hq.self (d := e) (by omega) (by omega)
    have hq2 := (hq.go (Ball.near _ he) hri).go (stepP p _) (h'.1.trans (hri.trans h.1).symm)
    have := h'.2.2
    rcases hD _ e' hq2.self he' (by omega) with h2 | h2
    · exact q12 h2 ⟨m, e, hc, hx, he, h, h'.1.symm, rfl⟩
    · exact q12 h2 h1
  · exact ⟨1, Or.inl rfl, h'⟩
  · exact ⟨-1, Or.inr rfl, by rw [h']; ring⟩

set_option maxHeartbeats 2000000 in
/-- **Step 8**: the contradiction. -/
theorem w8 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) (hD : AllD H p V c) {m : ℤ} (hm : Nz H p V 30 m)
    (hc : (m - c) % 3 = 0) : False := by
  have hx := w6 hZ hH hU (hm.le (by omega)) hc
  obtain ⟨e, he, h⟩ := v1 hZ hm.self hc hx
  have n1 := w3' hZ hH hU (hm.le (by omega)) hc hx he h
  obtain ⟨g, hg, h2⟩ := w7 hZ hH hU hD (hm.le (by omega)) hc hx he h
  have hq := hm.go (stepP p m) h.1
  have hri := hZ.nb hH hq.self (d := e) (by omega) (by omega)
  have hr := hq.go (Ball.near _ he) hri
  have hfi : (p m + 2 * e) / H = p m / H := hZ.nb hH hq.self (by omega) (by omega)
  have iz : (m + g) / H = m / H := hZ.nb hH hm.self (by omega) (by omega)
  have hz := hm.go (Ball.near _ hg) iz
  have k := h.2
  have Q1q : Q1 H p c (p m) := ⟨m, hc, hx, h.1.symm, rfl⟩
  -- `z` is a `q₁`
  have z1 : Q1 H p c (m + g) := by
    refine (w7a hZ hH hU (hz.le (by omega)) (by rcases hg with rfl | rfl <;> omega)).resolve_right ?_
    rintro ⟨m', e', a1, a2, a3, a4, a5, a6⟩
    have hs : Step p (p m' + e') (p m') := by rcases a3 with rfl | rfl; exacts [Or.inr (Or.inl (by ring)), Or.inl (by ring)]
    have i2 := (hZ.clean _ hz.self).nb hH (Ball.le (Ball.one (stepB a6)) (by omega)) (d := -e') (by omega) (by omega)
    rw [show p m' + e' + -e' = p m' by ring, a4.1, a5] at i2
    have hm' : Nz H p V 26 m' := ((hz.go (stepB a6) i2.symm).go hs (by rw [a4.1, a5, i2])).go (stepB rfl) a4.1.symm
    obtain ⟨g', hg', h3⟩ := w7 hZ hH hU hD (hm'.le (by omega)) a1 a2 a3 a4
    have : m' = m := by rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;> omega
    subst this
    have a8 := a4.2.2
    obtain rfl : e' = e := by rcases he with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    rcases hg with rfl | rfl <;> omega
  obtain ⟨z', b1, b2, b3, b4⟩ := id z1
  have nz' : ∀ φ, ¬ Kp H φ m z' := fun φ => nk0 (b3.trans iz) (by omega)
  -- `r₁` is the `q₂` of `f₁`
  have r2 : Q2 H p c (p m + e) :=
    (w7a hZ hH hU (hr.le (by omega)) (by rcases he with rfl | rfl <;> omega)).resolve_left fun h3 =>
      w4 hZ hH hU (hq.le (by omega)) he (by omega) Q1q h3
  obtain ⟨m', e', a1, a2, a3, a4, a5, a6⟩ := r2
  have hs : Step p (p m' + e') (p m') := by rcases a3 with rfl | rfl; exacts [Or.inr (Or.inl (by ring)), Or.inl (by ring)]
  have i2 := (hZ.clean _ hr.self).nb hH (Ball.le (Ball.one (stepB a6)) (by omega)) (d := -e') (by omega) (by omega)
  rw [show p m' + e' + -e' = p m' by ring, a4.1, a5] at i2
  have hE := (hr.go (stepB a6) i2.symm).go hs (by rw [a4.1, a5, i2])
  have hm' : Nz H p V 25 m' := hE.go (stepB rfl) a4.1.symm
  obtain ⟨g', hg', h3⟩ := w7 hZ hH hU hD (hm'.le (by omega)) a1 a2 a3 a4
  have hf : m' = p m + 2 * e := by rcases he with rfl | rfl <;> rcases hg' with rfl | rfl <;> omega
  have E1 : Q1 H p c (p m') := ⟨m', a1, a2, a4.1.symm, rfl⟩
  have a8 := a4.2.2
  have iE : p m' / H = m / H := by rw [a4.1, a5, hri, h.1]
  have iE' : (p m' + e') / H = m / H := by rw [← i2, hri, h.1]
  have y0 := hZ.rules
  have c0 := hZ.clean m hm.self
  have zy : ∀ φ, Ex p (Rl (Kp H φ m) [p m]) (m + g) (m - g) := fun φ => ex_dn' b4 (nz' φ) (by rcases hg with rfl | rfl <;> omega)
  by_cases hk : ∃ d, (d = 1 ∨ d = -1) ∧ Kn H m (p m' + e') d
  swap
  · -- the letter below `r₁` is not kept
    push Not at hk
    have nE : ∀ φ, ¬ Kp H φ m (p m' + e') := fun φ => nk iE' hk
    obtain ⟨φ, hφ⟩ := hZ.ne
    refine hZ.bad m hm.self hc φ hφ (y0.s1y φ m _ e g c0 hx rfl (h.kp he _) (h.ne he n1).1 (h.ne he n1).2 (h.dir he) hg h2
      (ex_dn' a6 (nE φ) ?_) (ex_dn' a6 (nE φ) (ne_of_nk (nE φ) (h.kp he _)).symm) (ex_dn' a6 (nE φ) ?_) (zy φ))
    · intro h4
      exact w4 hZ hH hU (hE.le (by omega)) a3 (by omega) E1 (by rwa [← h4])
    · rcases a3 with rfl | rfl <;> rcases he with rfl | rfl <;> omega
  · -- it is kept, so the letter above `f₁` is not
    obtain ⟨d, hd, kd⟩ := hk
    have k2 := kd.2
    obtain rfl : d = -e' := by rcases hd with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    have nE : ∀ φ, ¬ Kp H φ m (p m') := fun φ => nke iE a3 (by omega) (by rcases a3 with rfl | rfl <;> omega)
    have up : p (m + g) ≠ p m + e := by
      intro h4
      have := p.injective (h4.trans a6.symm)
      exact w4 hZ hH hU (hE.le (by omega)) a3 (by omega) E1 (by rwa [← this])
    have fin : ∀ φ, A φ → ¬ Kp H φ m (p (m + g)) → False := fun φ hφ h4 =>
      hZ.bad m hm.self hc φ hφ (y0.s1y' φ m _ e g c0 hx rfl (h.kp he _) (h.ne he n1).1 (h.ne he n1).2 (h.dir he) hg h2
        (ex_up h4 up) (ex_up (by rw [← hf]; exact nE φ) (by rw [← hf]; rcases a3 with rfl | rfl <;> omega))
        (ex_up (by rw [← hf]; exact nE φ) (by
          rw [← hf]; intro h5
          have := p.injective (h5.trans a6.symm)
          rcases a3 with rfl | rfl <;> omega)) (zy φ))
    by_cases h4 : p (m + g) / H = (m + g) / H
    · obtain ⟨φ, hφ⟩ := hZ.ne
      have := w7b hZ hH hU (hz.le (by omega)) hg (by omega) z1 h4
      exact fin φ hφ (nk0 (h4.trans iz) (by omega))
    · obtain ⟨φ, hφ, h5⟩ := hZ.far _ _ hz.self (stepP p _) h4
      exact fin φ hφ fun h6 => h5 ((kp_far (by rwa [← iz])).1 h6)
end
end Pancake.Three
