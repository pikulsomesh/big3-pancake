import PancakeBounds.ThreeNear5

/-!
# The counting part, near half: step 6 (crossed letters)
-/

namespace Pancake.Three
section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {c : ℤ} {A : (ℤ → ZMod 3) → Prop}

/-- **Step 6 (a)**: the letter below `m ± 1`, if `m` is crossed -/
theorem w6a (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {m : ℤ} (hm : Nz H p V 13 m) (hc : (m - c) % 3 = 0) (hx : Cr p m)
    {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ w, p w = m + e ∧ w / H = m / H ∧ (((w - c) % 3 = 0 ∧ ¬ Cr p w) ∨ (w = m + 4 * e ∧ Cr p (m + 3 * e))) := by
  have i1 := hZ.nb hH hm.self (d := e) (by omega) (by omega)
  have hz := hm.go (Ball.near _ he) i1
  rcases hU _ hz.self (by rcases he with rfl | rfl <;> omega) with ⟨m', a1, a2, a3, a4⟩ | ⟨m', e₁, a1, a2, a3, a4, a5, a6⟩ | ⟨m', e₁, a1, a2, a3, a4⟩
  · exact ⟨m', a4, a3.trans i1, Or.inl ⟨a1, a2⟩⟩
  · exfalso
    have hne : m' ≠ m := by rintro rfl; exact a2 hx
    have hs : Step p (p m' + e₁) (p m') := by rcases a3 with rfl | rfl; exacts [Or.inr (Or.inl (by ring)), Or.inl (by ring)]
    have i2 := (hZ.clean _ hz.self).nb hH (Ball.le (Ball.one (stepB a6)) (by omega)) (d := -e₁) (by omega) (by omega)
    rw [show p m' + e₁ + -e₁ = p m' by ring, a4.1, a5] at i2
    have hm' : Nz H p V 9 m' := ((hz.go (stepB a6) i2.symm).go hs (by rw [a4.1, a5, i2])).go (stepB rfl) a4.1.symm
    have i3 : (m + 2 * e) / H = m / H := hZ.nb hH hm.self (by omega) (by omega)
    rcases v2 hZ hH (hm'.le (by omega)) a1 a2 a3 a4 with ⟨e', he', h'⟩ | ⟨-, h'⟩
    · have h1 := w5 hZ hH hU hm' a1 a2 a3 a4 he' h'
      have k1 := h'.2
      rw [a6] at k1 h1
      obtain rfl : e' = e := by rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
      obtain ⟨m₂, e₂, b1, b2, b3, b4, b5, b6⟩ := h1
      rw [add_assoc, ← two_mul, ← hx.up he] at b6
      have b7 := p.injective b6
      have b8 := b4.2.2
      obtain rfl : e₂ = e' := by rcases he with rfl | rfl <;> rcases b3 with rfl | rfl <;> omega
      have b9 : p m₂ = m + 2 * -e₂ := by omega
      rw [← hx.up (e := -e₂) (by omega)] at b9
      have := p.injective b9
      rcases he with rfl | rfl <;> omega
    · rw [a6] at h'
      rcases he with rfl | rfl <;> omega
  · obtain rfl : e₁ = -e := by rcases he with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    obtain rfl : m' = m + 3 * e := by omega
    refine ⟨m + 4 * e, ?_, hZ.nb hH hm.self (by omega) (by omega), Or.inr ⟨rfl, a2⟩⟩
    have := a2.up a3
    rw [show m + 3 * e - -e = m + 4 * e by ring] at this
    rw [this]; ring

set_option maxHeartbeats 4000000 in
/-- **Step 6**: no letter of the class `c` is crossed. -/
theorem w6 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {m : ℤ} (hm : Nz H p V 19 m) (hc : (m - c) % 3 = 0) : ¬ Cr p m := by
  intro hx
  have a := fun (e : ℤ) (he : e = 1 ∨ e = -1) => w6a hZ hH hU (hm.le (by omega)) hc hx he
  have c0 := hZ.clean m hm.self
  have i0 : ∀ {d : ℤ}, -9 ≤ d → d ≤ 9 → (m + d) / H = m / H := fun h1 h2 => hZ.nb hH hm.self h1 h2
  obtain ⟨φ₀, hφ₀⟩ := hZ.ne
  -- the letters below `m ± 1` are not kept
  have ak : ∀ e, (e = 1 ∨ e = -1) → ∀ w, p w = m + e → w / H = m / H ∧ ∀ φ, ¬ Kp H φ m w := by
    intro e he w hw
    obtain ⟨w', b1, b2, b3⟩ := a e he
    obtain rfl := p.injective (hw.trans b1.symm)
    refine ⟨b2, fun φ => ?_⟩
    rcases b3 with ⟨b3, -⟩ | ⟨rfl, -⟩
    · exact nk0 b2 (by omega)
    · exact nke b2 he (by omega) (by rcases he with rfl | rfl <;> omega)
  have hsi : p m / H = m / H := by
    by_contra h
    obtain ⟨φ, hφ, h1⟩ := hZ.far m _ hm.self (stepP p m) h
    refine hZ.bad m hm.self hc φ hφ (hZ.rules.s0x φ m c0 hx (fun h2 => h1 ((kp_far h).1 h2)) (fun x h2 => ?_) (fun x h2 => ?_))
    · obtain ⟨h3, h4⟩ := ak (-1) (Or.inr rfl) x h2
      exact ⟨h4 φ, by rintro rfl; exact h h3⟩
    · obtain ⟨h3, h4⟩ := ak 1 (Or.inl rfl) x h2
      exact ⟨h4 φ, by rintro rfl; exact h h3⟩
  have hsc := w2 hU (hm.le (by omega)) hc hx hsi
  have hs := hm.go (stepP p m) hsi
  -- (b)
  have hb : ∃ e, (e = 1 ∨ e = -1) ∧ p (p m) = m - e := by
    by_contra h
    push Not at h
    have h1 := h 1 (Or.inl rfl)
    have h2 := h (-1) (Or.inr rfl)
    refine hZ.bad m hm.self hc φ₀ hφ₀ (hZ.rules.s0x φ₀ m c0 hx (nk0 hsi (by omega)) (fun x h3 => ⟨(ak (-1) (Or.inr rfl) x h3).2 φ₀, ?_⟩)
      (fun x h3 => ⟨(ak 1 (Or.inl rfl) x h3).2 φ₀, ?_⟩))
    · rintro rfl; exact h1 h3
    · rintro rfl; exact h2 (by rw [h3]; ring)
  obtain ⟨e, he, hy⟩ := hb
  have he' : -e = 1 ∨ -e = -1 := by omega
  have iy : (m - e) / H = m / H := i0 (d := -e) (by omega) (by omega)
  have nsx : ¬ Cr p (p m) := by
    intro h
    have := w2 hU (hs.le (by omega)) hsc h (by rw [hy, iy, hsi])
    rw [hy] at this
    rcases he with rfl | rfl <;> omega
  have zl := ak e he
  set s := p m with hsd
  have cs := hZ.clean s hs.self
  have j0 : ∀ {d : ℤ}, -9 ≤ d → d ≤ 9 → (s + d) / H = m / H := fun h1 h2 => (hZ.nb hH hs.self h1 h2).trans hsi
  obtain ⟨e₁, he₁, ks⟩ := v1 hZ hs.self hsc nsx
  have n1 := w3' hZ hH hU (hs.le (by omega)) hsc nsx he₁ ks
  have k1 := ks.2
  rw [hy] at k1 n1
  obtain rfl : e₁ = -e := by rcases he with rfl | rfl <;> rcases he₁ with rfl | rfl <;> omega
  have dist : e * (s - m) ≤ -6 := by rcases he with rfl | rfl <;> omega
  have r1 : p s + -e = m - 2 * e := by rw [hy]; ring
  have w1 : p (m + e) = p s + -e := by
    have := hx.up he'
    rw [sub_neg_eq_add] at this; rw [this, r1]; ring
  have iz : (m + e) / H = s / H := by rw [hsi]; exact i0 (by omega) (by omega)
  have w1k : ∀ φ, ¬ Kp H φ s (m + e) := fun φ => nke iz he (by omega) (by rcases he with rfl | rfl <;> omega)
  have n2 := ks.ne he' (by rw [hy]; omega)
  have hr : Nz H p V 16 (m - 2 * e) := by
    have h1 := (hs.go (stepP p s) ks.1).go (Ball.near _ he') (by rw [r1, hy, iy]; exact i0 (d := -2 * e) (by omega) (by omega) |> fun h => by rw [← h]; ring_nf)
    rwa [r1] at h1
  have ir : (m - 2 * e) / H = m / H := by have := i0 (d := -2 * e) (by omega) (by omega); rw [← this]; ring_nf
  have E1 : ∀ φ l Y, Y ≠ m + e → Ex p (Rl (Kp H φ s) l) (p s + -e) Y := fun φ l Y h => ex_dn' w1 (w1k φ) h
  have q1ne : p s ≠ m + e := by rw [hy]; rcases he with rfl | rfl <;> omega
  -- `q₂`
  have hq2 : ∃ d, (d = 1 ∨ d = -1) ∧ p (m - 2 * e) = s + d := by
    rcases v2 hZ hH (hs.le (by omega)) hsc nsx he' ks with ⟨d, hd, kd⟩ | ⟨-, h | h⟩
    swap; · exact ⟨-1, Or.inr rfl, by rw [← r1, h]; ring⟩
    swap; · exact ⟨1, Or.inl rfl, by rw [← r1, h]⟩
    exfalso
    obtain ⟨-, hT⟩ := w3 hZ hH hU (hs.le (by omega)) hsc nsx he' ks hd kd
    have kk := kd.2
    by_cases h3 : p (p s + -e) = s - 2 * d
    · have e3 : p (p s + -e) + d = s - d := by omega
      rw [e3] at hT
      refine hZ.bad s hs.self hsc φ₀ hφ₀ (hZ.rules.s2tf φ₀ s _ (-e) d cs nsx rfl (ks.kp he' _) n2.1 n2.2 (ks.dir he') hd h3 hT ?_ (E1 _ _ _ q1ne))
      have h5 := w5 hZ hH hU (hs.le (by omega)) hsc nsx he' ks hd kd
      rw [e3] at h5
      obtain ⟨m', e₂, b1, b2, b3, b4, b5, b6⟩ := h5
      have isd : (s - d) / H = s / H := by rw [hsi]; exact j0 (d := -d) (by omega) (by omega)
      have hsd' := hs.go (y := s - d) (by rcases hd with rfl | rfl; exacts [Or.inr (Or.inl rfl), Or.inl (by ring)]) isd
      have hst : Step p (p m' + e₂) (p m') := by rcases b3 with rfl | rfl; exacts [Or.inr (Or.inl (by ring)), Or.inl (by ring)]
      have i2 := (hZ.clean _ hsd'.self).nb hH (Ball.le (Ball.one (stepB b6)) (by omega)) (d := -e₂) (by omega) (by omega)
      rw [show p m' + e₂ + -e₂ = p m' by ring, b4.1, b5] at i2
      have hm' : Nz H p V 14 m' := ((hsd'.go (stepB b6) i2.symm).go hst (by rw [b4.1, b5, i2])).go (stepB rfl) b4.1.symm
      rcases v2 hZ hH (hm'.le (by omega)) b1 b2 b3 b4 with ⟨d', hd', k'⟩ | ⟨-, k'⟩
      · have k2 := k'.2
        rw [b6] at k2
        obtain rfl : d' = -d := by rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl <;> omega
        obtain ⟨c1, c2⟩ := w3 hZ hH hU (hm'.le (by omega)) b1 b2 b3 b4 hd' k'
        obtain ⟨c3, -⟩ := v3 hZ hH (hm'.le (by omega)) b1 b2 b3 b4 hd' k'
        rw [b6, show s - d + -d = s - 2 * d by ring] at c2 c3
        have b8 := b4.2.2
        refine ex_up (nk0 (c3.trans (b5.trans isd)) ?_) ?_
        · rw [c2]; rcases b3 with rfl | rfl <;> omega
        · intro h
          have := p.injective (h.trans hsd)
          rcases hd with rfl | rfl <;> omega
      · rw [b6] at k'
        have : m' = s := by rcases hd with rfl | rfl <;> omega
        subst this
        have b8 := b4.2.2
        rw [hy] at b8
        obtain rfl : e₂ = -e := by rcases he with rfl | rfl <;> rcases b3 with rfl | rfl <;> omega
        rcases hd with rfl | rfl <;> omega
    · refine hZ.bad s hs.self hsc φ₀ hφ₀ (hZ.rules.s2f' φ₀ s _ (-e) _ d cs nsx rfl (ks.kp he' _) n2.1 n2.2 (ks.dir he') rfl (kd.kp hd _) kd.1
        (kd.ne hd h3).1 (kd.ne hd h3).2 (kd.dir hd) hT (E1 _ _ _ ?_) (E1 _ _ _ q1ne) (E1 _ _ _ ?_) (E1 _ _ _ ?_))
      · rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> omega
      · rcases he with rfl | rfl <;> omega
      · rcases he with rfl | rfl <;> omega
  obtain ⟨d, hd, hq2⟩ := hq2
  have isd : (s + d) / H = m / H := j0 (by omega) (by omega)
  have hsdV := hs.go (Ball.near _ hd) (isd.trans hsi.symm)
  -- `t`
  have ht : p (s + d) / H = m / H ∧ (p (s + d) - m) % 3 ≠ 0 := by
    have fin : ∀ φ, A φ → ¬ Kp H φ s (p (s + d)) → p (s + d) ≠ s - d → False := by
      intro φ hφ h1 h2
      have hd' : -d = 1 ∨ -d = -1 := by omega
      refine hZ.bad s hs.self hsc φ hφ (hZ.rules.s1y φ s _ (-e) (-d) cs nsx rfl (ks.kp he' _) n2.1 n2.2 (ks.dir he') hd' (by rw [r1, hq2]; ring)
        (E1 _ _ _ ?_) (E1 _ _ _ q1ne) (E1 _ _ _ ?_) ?_)
      · rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> omega
      · rw [hy]; rcases he with rfl | rfl <;> omega
      · rw [sub_neg_eq_add]; exact ex_up h1 h2
    by_cases h1 : p (s + d) / H = m / H
    · refine ⟨h1, fun h2 => fin φ₀ hφ₀ (nk0 (h1.trans hsi.symm) (by omega)) (by rcases hd with rfl | rfl <;> omega)⟩
    · exfalso
      obtain ⟨φ, hφ, h2⟩ := hZ.far _ _ hsdV.self (stepP p _) (by rwa [isd])
      refine fin φ hφ (fun h3 => h2 ((kp_far (by rwa [hsi])).1 h3)) (fun h3 => h1 (by rw [h3]; exact j0 (d := -d) (by omega) (by omega)))
  -- the letter above `b`
  have hbb : (p (m + 2 * e) - m) % 3 ≠ 0 ∧ p (m + 2 * e) / H = m / H ∧ p (m + 2 * e) ≠ m + e := by
    obtain ⟨w, b1, b2, b3⟩ := a e he
    rcases b3 with ⟨b3, b4⟩ | ⟨rfl, b4⟩
    · have hwV : Nz H p V 17 w := (hm.go (Ball.near _ he) (i0 (by omega) (by omega))).go (stepB b1) (b2.trans (i0 (by omega) (by omega)).symm)
      obtain ⟨e₃, he₃, k⟩ := v1 hZ hwV.self b3 b4
      have k2 := k.2
      rw [b1] at k2
      have e4 : e₃ = e := by rcases he with rfl | rfl <;> rcases he₃ with rfl | rfl <;> omega
      rw [e4] at k
      have k3 := v2 hZ hH (hwV.le (by omega)) b3 b4 he k
      rw [b1, add_assoc, ← two_mul] at k3
      refine ⟨?_, ?_, ?_⟩
      · rcases k3 with ⟨e', he', -, -, k3⟩ | ⟨-, k3⟩
        · rcases he' with rfl | rfl <;> omega
        · omega
      · rcases k3 with ⟨e', he', k3, -⟩ | ⟨-, k3 | k3⟩
        · exact k3.trans b2
        · rw [k3]; exact (hZ.nb hH hwV.self (d := -1) (by omega) (by omega)).trans b2
        · rw [k3]; exact (hZ.nb hH hwV.self (d := 1) (by omega) (by omega)).trans b2
      · intro h
        have := p.injective (h.trans b1.symm)
        rcases he with rfl | rfl <;> omega
    · have b5 := b4.up he
      rw [show m + 3 * e - e = m + 2 * e by ring, show m + 3 * e + 2 * e = m + 5 * e by ring] at b5
      rw [b5]
      exact ⟨by rcases he with rfl | rfl <;> omega, i0 (by omega) (by omega), by rcases he with rfl | rfl <;> omega⟩
  refine hZ.dp m hm.self hc (hZ.rules.dp m e s d c0 he hd hx rfl ((cast_eq _ _).2 (by omega)) hsi ?_ hy hq2
    (fun h => ht.2 ((cast_eq _ _).1 h)) ht.1 ?_ ?_ ?_ ?_ (fun h => hbb.1 ((cast_eq _ _).1 h)) hbb.2.1 hbb.2.2)
  · rcases he with rfl | rfl
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  · intro h
    rw [← r1, ← w1] at h
    have := p.injective h
    rcases he with rfl | rfl <;> omega
  · intro h
    rw [← hy] at h
    have := p.injective h
    omega
  · intro h
    obtain ⟨w, b1, b2, b3⟩ := a e he
    have := p.injective (h.trans b1.symm)
    rcases b3 with ⟨b3, -⟩ | ⟨b3, -⟩ <;> rcases he with rfl | rfl <;> omega
  · intro h
    rw [← hx.up he] at h
    have := p.injective h
    rcases he with rfl | rfl <;> omega
end
end Pancake.Three
