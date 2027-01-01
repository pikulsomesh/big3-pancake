import PancakeBounds.ThreeNear

/-!
# The counting part, near half: step 5
-/

namespace Pancake.Three
section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {c : ℤ} {A : (ℤ → ZMod 3) → Prop}

theorem ne_of_nk {κ : ℤ → Prop} {x y : ℤ} (h : ¬ κ x) (h' : κ y) : x ≠ y := fun h1 => h (h1 ▸ h')

/-- going down from `X` to a letter that is not kept -/
theorem ex_dn' {κ : ℤ → Prop} {l : List ℤ} {X w : ℤ} (hw : p w = X) (h : ¬ κ w) {Y : ℤ} (h' : Y ≠ w) : Ex p (Rl κ l) X Y := ex_dn hw h h'.symm

set_option maxHeartbeats 1000000 in
/-- **Step 5**: if `q₂` is kept, its partner is a `q₂` of another letter. -/
theorem w5 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {m : ℤ} (hm : Nz H p V 9 m) (hc : (m - c) % 3 = 0) (hx : ¬ Cr p m)
    {e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m (p m) e) {e' : ℤ} (he' : e' = 1 ∨ e' = -1) (h' : Kn H m (p (p m + e)) e') :
    Q2 H p c (p (p m + e) + e') := by
  obtain ⟨g1, g2⟩ := w3 hZ hH hU (hm.le (by omega)) hc hx he h he' h'
  have hq := hm.go (stepP p m) h.1
  have hri := hZ.nb hH hq.self (d := e) (by omega) (by omega)
  have hr := hq.go (Ball.near _ he) hri
  have hq2 := hr.go (stepP p _) (h'.1.trans (hri.trans h.1).symm)
  have hr2i := hZ.nb hH hq2.self (d := e') (by omega) (by omega)
  have hr2 := hq2.go (Ball.near _ he') hr2i
  have c0 := hZ.clean m hm.self
  obtain ⟨φ₀, hφ₀⟩ := hZ.ne
  have lq := hZ.links hq.self
  have lr2 : p (p (p m + e) + 2 * e') ≠ p (p m + e) + e' := by
    have := hZ.nb hH hr2.self (d := e') (by omega) (by omega)
    have := hZ.links (hr2.go (Ball.near _ he') this).self
    rw [show p (p m + e) + e' + e' = p (p m + e) + 2 * e' by ring] at this
    rcases he' with rfl | rfl
    · intro h; exact this.2 (by rw [h]; ring)
    · intro h; exact this.1 (by rw [h]; ring)
  by_contra hcon
  have hw : ∃ w, p w = p (p m + e) + e' ∧ (∀ φ, ¬ Kp H φ m w) ∧ w ≠ m + e' := by
    have k2 := h'.2
    rcases hU _ hr2.self (by rcases he' with rfl | rfl <;> omega) with ⟨m', a1, a2, a3, a4⟩ | h1 | ⟨m', e₁, a1, a2, a3, a4⟩
    · exact ⟨m', a4, fun φ => nk0 (a3.trans (hr2i.trans h'.1)) (by omega), by rcases he' with rfl | rfl <;> omega⟩
    · exact absurd h1 hcon
    · obtain rfl : e₁ = e' := by rcases he' with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
      have hw : p (m' - e₁) = p (p m + e) + e₁ := by rw [a2.up a3, a4]
      have i1 := hZ.nb hH hr2.self (d := -3 * e₁) (by omega) (by omega)
      rw [show p (p m + e) + e₁ + -3 * e₁ = m' - e₁ by rw [a4]; ring] at i1
      refine ⟨_, hw, fun φ => nke (e := -e₁) (i1.trans (hr2i.trans h'.1)) (by omega) (by omega) ?_, ?_⟩ <;>
        rcases he' with rfl | rfl <;> omega
  obtain ⟨w, w1, w2, w3⟩ := hw
  have wf : p (p m + e) + 2 * e' ≠ w := by rintro rfl; exact lr2 w1
  by_cases h3 : p (p m + e) = m - 2 * e'
  swap
  · refine hZ.bad m hm.self hc φ₀ hφ₀ (hZ.rules.s2f φ₀ m _ e _ e' c0 hx rfl (h.kp he _) (h.ne he g1).1 (h.ne he g1).2 (h.dir he) rfl (h'.kp he' _) h'.1
      (h'.ne he' h3).1 (h'.ne he' h3).2 (h'.dir he') g2 (ex_dn' w1 (w2 _) ?_) (ex_dn' w1 (w2 _) ?_) (ex_dn' w1 (w2 _) wf))
    · exact (ne_of_nk (w2 φ₀) (h.kp he _)).symm
    · exact (ne_of_nk (w2 φ₀) (h'.kp he' _)).symm
  have e3 : p (p m + e) + e' = m - e' := by omega
  rw [e3] at g2 w1
  have fin : ∀ φ, A φ → Ex p (Rl (Kp H φ m) [p m, m - 2 * e']) (p m + e) (p m) → False := fun φ hφ hE =>
    hZ.bad m hm.self hc φ hφ (hZ.rules.s2tf' φ m _ e e' c0 hx rfl (h.kp he _) (h.ne he g1).1 (h.ne he g1).2 (h.dir he) he' h3 g2
      (ex_dn' w1 (w2 _) w3.symm) (ex_dn' w1 (w2 _) (ne_of_nk (w2 φ) (h.kp he _)).symm) hE)
  have up : p (p m) ≠ p m + e := by rcases he with rfl | rfl; exacts [lq.1, lq.2]
  by_cases h4 : p (p m) / H = m / H
  swap
  · obtain ⟨φ, hφ, h5⟩ := hZ.far _ _ hq.self (stepP p _) (by rwa [h.1])
    exact fin φ hφ (ex_up (fun h6 => h5 ((kp_far h4).1 h6)) up)
  by_cases h5 : (p (p m) - c) % 3 = 0
  · exact fin φ₀ hφ₀ (ex_up (nk0 h4 (by omega)) up)
  have k1 := h.2
  rcases hU _ (hq.go (stepP p _) (h4.trans h.1.symm)).self h5 with ⟨m', a1, a2, a3, a4⟩ | ⟨m', e₁, a1, a2, a3, a4, a5, a6⟩ | ⟨m', e₁, a1, a2, a3, a4⟩
  · have := p.injective a4; rcases he with rfl | rfl <;> omega
  · have a7 := p.injective a6
    have a8 := a4.2.2
    obtain rfl : e₁ = -e := by rcases he with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    exact w4 hZ hH hU (hq.le (by omega)) he (by omega) ⟨m, hc, hx, h.1.symm, rfl⟩ ⟨m', a1, a2, by rw [a5, hri, h4, h.1], by omega⟩
  · have a5 := a4
    rw [← a2.up a3] at a5
    have a6 := p.injective a5
    obtain rfl : e₁ = -e := by rcases he with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    have a7 := a2.up he
    have i1 := hZ.nb hH hq.self (d := -2 * e) (by omega) (by omega)
    rw [show p m + -2 * e = m' - e by rw [a6]; ring] at i1
    refine fin φ₀ hφ₀ (ex_dn' (w := m' - e) (by rw [a7, a6]; ring) (nke (e := -e) (i1.trans h.1) (by omega) ?_ ?_) ?_) <;>
      rcases he with rfl | rfl <;> omega
end
end Pancake.Three
