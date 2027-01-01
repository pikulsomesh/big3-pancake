import PancakeBounds.ThreeFar4

/-!
# The counting part, far half: steps 5 and 6

If there are no interior arrows, there are no far arrows (SHORT.md, section 6, steps 5 and 6).
-/

namespace Pancake.Three
section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {J : ℤ → ℤ} {Φ : ℤ → ZMod 3 → ZMod 3}

/-- **(3)** -/
theorem three (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) (hI : ∀ x e, V x → (e = 1 ∨ e = -1) → ¬ In4 H p x e) {m : ℤ} (hm : Nb p V 4 m)
    {e : ℤ} (he : e = 1 ∨ e = -1) (h : Nr H p m e) : p (p m + e) = m + e :=
  (step3 hC hH hm he h).resolve_right fun h1 => hI m e hm.self he ⟨h, h1⟩

theorem zm3 : ∀ a b c : ZMod 3, a ≠ b → a ≠ c → b ≠ c → ∀ x, x ≠ b → x ≠ c → x = a := by decide
theorem zm3a : ∀ a : ZMod 3, a ≠ a + 1 ∧ a ≠ a - 1 ∧ a + 1 ≠ a - 1 := by decide
theorem zm3' (F : ZMod 3 → ZMod 3) (hF : Function.Injective F) (a c : ZMod 3) (h1 : F (a + 1) ≠ c) (h2 : F (a - 1) ≠ c) : F a = c :=
  (zm3 (F a) (F (a + 1)) (F (a - 1)) (fun h => (zm3a a).1 (hF h)) (fun h => (zm3a a).2.1 (hF h)) (fun h => (zm3a a).2.2 (hF h)) c h1.symm h2.symm).symm

/-- **Step 5**, one side -/
theorem step5a (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) (hI : ∀ x e, V x → (e = 1 ∨ e = -1) → ¬ In4 H p x e) {m : ℤ} (hm : Nb p V 7 m)
    (h : Fr p H J Φ m) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    J (p m) = m / H ∧ Fr p H J Φ (p m + d) ∧ p (p m + d) / H = m / H ∧
      ∃ e, (e = 1 ∨ e = -1) ∧ (p (p m + d) = m - e ∨ ((p (p m + d) - m - e) % 3 = 0 ∧ 0 < e * (m - p (p m + d)))) := by
  obtain ⟨h1, h2⟩ := h
  have hd9 : -9 ≤ d ∧ d ≤ 9 := by omega
  have hq : Nb p V 6 (p m) := hm.go (stepP p m)
  have hr : Nb p V 5 (p m + d) := hq.go (Ball.near _ hd)
  have ht : Nb p V 4 (p (p m + d)) := hr.go (stepP p _)
  have hJm := hC.far m hm.self
  set q := p m with hqd
  have ri : (q + d) / H = J m := (hC.nb hH hq.self hd9.1 hd9.2).trans h1
  have sr : Sees H J Φ q (q + d) := hC.sees hq.self hr.self ((Ball.one (Ball.near _ hd)).le (by omega)) (ri.trans h1.symm)
  have m1 : (m - 1) / H = m / H := hC.nb hH hm.self (d := -1) (by omega) (by omega)
  have m2 : (m + 1) / H = m / H := hC.nb hH hm.self (by omega) (by omega)
  have m3 : (m - 2) / H = m / H := hC.nb hH hm.self (d := -2) (by omega) (by omega)
  have m4 : (m + 2) / H = m / H := hC.nb hH hm.self (by omega) (by omega)
  have qi : q / H ≠ m / H := by rw [h1]; exact hJm
  have good : ∀ φ, φ (J m) = Φ m m → ¬ Kp H φ m (p (q + d)) → p (q + d) ≠ m - 1 → p (q + d) ≠ m + 1 → False := fun φ hφ b1 b2 b3 =>
    hC.bad m hm.self φ hφ (hC.rules.s1 φ m q d (hC.clean m hm.self) (not_cr hC hH (hm.le (by omega))) rfl
      (by rw [kp_far qi, h1, hφ, h2]) (fun h => qi (by rw [h, m3])) (fun h => qi (by rw [h, m4])) ⟨hd, fun h => absurd h qi⟩ b1 b2 b3)
  obtain ⟨φ₀, hφ₀⟩ := fits J Φ m
  have far1 : ∀ x, x / H ≠ m / H → x ≠ m - 1 ∧ x ≠ m + 1 := fun x hx => ⟨fun h => hx (by rw [h, m1]), fun h => hx (by rw [h, m2])⟩
  rcases step1 hC hH (hr.le (k := 1) (by omega)) with ⟨e', he2, b1, b2, b3⟩ | hF
  · exfalso
    have b4 : p (q + d) / H = J m := b1.trans ri
    have b5 : p (q + d) / H ≠ m / H := by rw [b4]; exact hJm
    by_cases hee : e' = d
    · refine good φ₀ hφ₀ ?_ (far1 _ b5).1 (far1 _ b5).2
      rw [kp_far b5, b4, hφ₀, ← h2, cast_eq]
      rw [hee] at b3
      rcases hd with rfl | rfl <;> omega
    · obtain rfl : e' = -d := by rcases hd with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
      have b6 := three hC hH hI (hr.le (by omega)) he2 ⟨b1, b2, b3⟩
      rw [show q + d + -d = q by ring, hqd] at b6
      have b7 := p.injective b6
      refine b5 ?_
      rw [← b7]
      exact (hC.nb hH ht.self (by omega) (by omega)).symm
  · obtain ⟨b1, b2⟩ := id hF
    have b3 : J q = m / H := by
      by_contra b3
      rw [sr.J] at b1
      have b4 : p (q + d) / H ≠ m / H := by rw [b1]; exact b3
      have b5 : p (q + d) / H ≠ J m := by rw [b1, ← h1]; exact hC.far q hq.self
      refine good (ph (J m) (Φ m m) (p (q + d) / H) (p (q + d) : ℤ)) (ph_self _ _ _ _) ?_ (far1 _ b4).1 (far1 _ b4).2
      rw [kp_far b4, ph, ite_eq_right b5, ite_eq_left rfl]
      generalize ((p (q + d) : ℤ) : ZMod 3) = a; revert a; decide
    have b4 : p (q + d) / H = m / H := by rw [b1, sr.J, b3]
    refine ⟨b3, hF, b4, ?_⟩
    by_contra hcon
    push Not at hcon
    have c1 := hcon 1 (Or.inl rfl)
    have c2 := hcon (-1) (Or.inr rfl)
    refine good φ₀ hφ₀ ?_ c1.1 (fun h => c2.1 (by rw [h]; ring))
    rw [kp_near (e := 1) (Or.inl rfl) b4]
    rintro (⟨c3, c4⟩ | ⟨c3, c4⟩)
    · have := c1.2 c3; omega
    · have := c2.2 (by omega); omega

/-- **(4)** -/
theorem four (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) (hI : ∀ x e, V x → (e = 1 ∨ e = -1) → ¬ In4 H p x e) {m : ℤ} (hm : Nb p V 7 m)
    (h : Fr p H J Φ m) : Φ (p m) (p m : ℤ) = m := by
  have hq : Nb p V 6 (p m) := hm.go (stepP p m)
  have key : ∀ d : ℤ, (d = 1 ∨ d = -1) → Φ (p m) ((p m : ℤ) + (d : ℤ) : ℤ) ≠ m := by
    intro d hd h3
    obtain ⟨-, ⟨-, b2⟩, -, e, he, b3⟩ := step5a hC hH hI hm h hd
    have hr : Nb p V 5 (p m + d) := hq.go (Ball.near _ hd)
    have sr := hC.sees hq.self hr.self ((Ball.one (Ball.near _ hd)).le (by omega)) (hC.nb hH hq.self (by omega) (by omega))
    rw [sr.Φ, h3, cast_eq] at b2
    rcases he with rfl | rfl <;> omega
  refine zm3' _ (hC.inj _ hq.self) _ _ ?_ ?_
  · have := key 1 (Or.inl rfl); push_cast at this; exact this
  · have := key (-1) (Or.inr rfl); push_cast at this; rwa [← sub_eq_add_neg] at this

set_option maxHeartbeats 2000000 in
/-- **Steps 5 and 6**: no letter starts a far arrow. -/
theorem no_far (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) (hI : ∀ x e, V x → (e = 1 ∨ e = -1) → ¬ In4 H p x e) {m : ℤ} (hm : Nb p V 14 m) :
    ¬ Fr p H J Φ m := by
  intro h
  have hq : Nb p V 13 (p m) := hm.go (stepP p m)
  have hr : Nb p V 12 (p m + 1) := hq.go (Ball.near _ (Or.inl rfl))
  have ht : Nb p V 11 (p (p m + 1)) := hr.go (stepP p _)
  obtain ⟨g1, g2, g3, e, he, g4⟩ := step5a hC hH hI (hm.le (by omega)) h (Or.inl rfl : (1 : ℤ) = 1 ∨ _)
  have g5 := four hC hH hI (hm.le (by omega)) h
  have g6 := four hC hH hI (hr.le (by omega)) g2
  have g7 := step5a hC hH hI (hr.le (by omega)) g2 he
  have he' : -e = 1 ∨ -e = -1 := by omega
  have he9 : -9 ≤ e ∧ e ≤ 9 := by omega
  have bq : Ball p 1 m (p m) := .one (stepP p m)
  have br : Ball p 2 m (p m + 1) := bq.trans (.one (Ball.near _ (Or.inl rfl)))
  have bt : Ball p 3 m (p (p m + 1)) := br.trans (.one (stepP p _))
  obtain ⟨h1, h2⟩ := id h
  have hJm := hC.far m hm.self
  have lq := hC.links hq.self
  have s2q := step2 hC hH (hq.le (k := 2) (by omega)) (Or.inr rfl : (-1 : ℤ) = 1 ∨ _)
  set q := p m with hqd
  have ri : (q + 1) / H = J m := (hC.nb hH hq.self (by omega) (by omega)).trans h1
  have fi : (q + 2) / H = J m := (hC.nb hH hq.self (by omega) (by omega)).trans h1
  have sr : Sees H J Φ q (q + 1) := hC.sees hq.self hr.self ((Ball.one (Ball.near _ (Or.inl rfl))).le (by omega)) (ri.trans h1.symm)
  have sam : ∀ {d : ℤ}, -9 ≤ d → d ≤ 9 → (m + d) / H = m / H := fun h1 h2 => hC.nb hH hm.self h1 h2
  have qi : q / H ≠ m / H := by rw [h1]; exact hJm
  have riN : (q + 1) / H ≠ m / H := by rw [ri]; exact hJm
  have fiN : (q + 2) / H ≠ m / H := by rw [fi]; exact hJm
  have ncm := not_cr hC hH (hm.le (k := 1) (by omega))
  have cm := hC.clean m hm.self
  have q2N : q ≠ m - 2 ∧ q ≠ m + 2 := ⟨fun h => qi (by rw [h]; exact sam (d := -2) (by omega) (by omega)), fun h => qi (by rw [h]; exact sam (by omega) (by omega))⟩
  have hdir : Dir H m q 1 := ⟨Or.inl rfl, fun h => absurd h qi⟩
  have kq : ∀ φ, φ (J m) = Φ m m → Kp H φ m q := fun φ hφ => by rw [kp_far qi, h1, hφ, h2]
  obtain ⟨φ₀, hφ₀⟩ := fits J Φ m
  -- (5)
  have npq : ∀ φ, φ (J m) = Φ m m → ¬ Kp H φ m (p q) ∧ (p q / H = m / H → (p q - m) % 3 = 0) := by
    intro φ hφ
    rcases step1 hC hH (hq.le (k := 1) (by omega)) with ⟨e', he2, a1, a2, a3⟩ | ⟨a1, a2⟩
    · have a4 := a1.trans h1
      refine ⟨?_, fun h => absurd (a1.symm.trans h) qi⟩
      rw [kp_far (a1.trans_ne qi), a4, hφ, ← h2, cast_eq]
      rcases he2 with rfl | rfl <;> omega
    · rw [g5, cast_eq] at a2
      refine ⟨?_, fun _ => a2⟩
      rw [kp_near he (a1.trans g1)]
      rcases he with rfl | rfl <;> omega
  have er1 : ∀ φ l, φ (J m) = Φ m m → Ex p (Rl (Kp H φ m) l) (q + 1) q := fun φ l hφ => ex_up (npq φ hφ).1 lq.1
  rcases g4 with g4 | ⟨g4, g4'⟩
  · -- the letter above `q + 1` stands beside `m`
    have hy : Nb p V 13 (m + -e) := hm.go (Ball.near _ he')
    have hz : Nb p V 13 (m + e) := hm.go (Ball.near _ he)
    have sy : Sees H J Φ m (m + -e) := hC.sees hm.self hy.self ((Ball.one (Ball.near _ he')).le (by omega)) (sam (by omega) (by omega))
    have sz : Sees H J Φ m (m + e) := hC.sees hm.self hz.self ((Ball.one (Ball.near _ he)).le (by omega)) (sam (by omega) (by omega))
    have npy := two hC hH hm.self (hy.le (by omega)) sy he' (by omega) (by rcases he with rfl | rfl <;> omega) hφ₀
    have npz := two hC hH hm.self (hz.le (by omega)) sz he (by omega) (by rcases he with rfl | rfl <;> omega) hφ₀
    have lz := hC.links hz.self
    have hpy : p (m + -e) ≠ m + e := by
      have := step2 hC hH (hy.le (k := 2) (by omega)) he'
      intro h; apply this; rw [h]; ring
    rw [g4, sub_eq_add_neg] at g6
    have hzr : p (m + e) ≠ q + 1 := by
      intro h
      rcases step1 hC hH (hz.le (k := 1) (by omega)) with ⟨e', he2, a1, -, -⟩ | ⟨a1, a2⟩
      · rw [h, sz.int] at a1; exact riN a1
      · rw [h, sz.Φ, ← g6, sy.Φ] at a2
        have := hC.inj m hm.self a2
        rw [cast_eq] at this; rcases he with rfl | rfl <;> omega
    refine hC.bad m hm.self φ₀ hφ₀ (hC.rules.s1y'' φ₀ m q 1 e cm ncm rfl (kq _ hφ₀) q2N.1 q2N.2 hdir he g4
      (ex_up npz hzr) (er1 _ _ hφ₀) ?_ (ex_up (npq _ hφ₀).1 (by intro h; apply s2q; rw [h]; ring)) (ex_up npz ?_))
    · rw [sub_eq_add_neg]; exact ex_up npy hpy
    · intro h; rcases he with rfl | rfl
      · exact lz.2 (by rw [h]; ring)
      · exact lz.1 (by rw [h]; ring)
  -- it is kept
  set q₂ := p (q + 1) with hq2d
  have hr2 : Nb p V 10 (q₂ + e) := ht.go (Ball.near _ he)
  have br2 : Ball p 4 m (q₂ + e) := bt.trans (.one (Ball.near _ he))
  have r2i : (q₂ + e) / H = m / H := (hC.nb hH ht.self he9.1 he9.2).trans g3
  have s2 : Sees H J Φ m q₂ := hC.sees hm.self ht.self (bt.le (by omega)) g3
  have sr2 : Sees H J Φ m (q₂ + e) := hC.sees hm.self hr2.self (br2.le (by omega)) r2i
  have npq2 : ∀ φ, φ (J m) = Φ m m → ¬ Kp H φ m (p q₂) := fun φ hφ =>
    two hC hH hm.self (ht.le (by omega)) s2 he g4 (by rcases he with rfl | rfl <;> omega) hφ
  have kq2 : ∀ φ, Kp H φ m q₂ := fun φ => (kp_near he g3).2 (Or.inl ⟨g4, g4'⟩)
  have hdir2 : Dir H m q₂ e := ⟨he, fun _ => by rcases he with rfl | rfl <;> omega⟩
  -- the letter above `r₂`
  obtain ⟨-, ⟨x1, x2⟩, x3, -⟩ := g7
  have xi : p (q₂ + e) / H = J m := x3.trans ri
  have xN : p (q₂ + e) / H ≠ m / H := by rw [xi]; exact hJm
  have xa : ((p (q₂ + e) : ℤ) : ZMod 3) ≠ Φ m m := by
    rw [x2, sr2.Φ]; intro h; have := hC.inj m hm.self h
    rw [cast_eq] at this; rcases he with rfl | rfl <;> omega
  have xr : p (q₂ + e) ≠ q + 1 := by
    intro h
    rw [h, ← g6, sr2.Φ, s2.Φ] at x2
    have := hC.inj m hm.self x2
    rw [cast_eq] at this; rcases he with rfl | rfl <;> omega
  have xk : ∀ φ, φ (J m) = Φ m m → ¬ Kp H φ m (p (q₂ + e)) := fun φ hφ => by rw [kp_far xN, xi, hφ]; exact xa
  have x4 : p (q₂ + e) ≠ m - 1 := fun h => xN (by rw [h]; exact sam (d := -1) (by omega) (by omega))
  have x5 : p (q₂ + e) ≠ m + 1 := fun h => xN (by rw [h]; exact sam (by omega) (by omega))
  by_cases hT : q₂ = m - 2 * e
  · have hy : q₂ + e = m - e := by omega
    rw [hy] at xN xr xk x4 x5
    by_cases x6 : p (m - e) = q + 2 * 1
    · refine hC.bad m hm.self φ₀ hφ₀ (hC.rules.s2tf φ₀ m q 1 e cm ncm rfl (kq _ hφ₀) q2N.1 q2N.2 hdir he hT x6 ?_ (er1 _ _ hφ₀))
      rw [← hT]
      refine ex_up (npq2 _ hφ₀) ?_
      have := step2 hC hH (ht.le (k := 2) (by omega)) he'
      intro h; apply this; rw [h]; omega
    · refine hC.bad m hm.self φ₀ hφ₀ (hC.rules.s2t φ₀ m q 1 e cm ncm rfl (kq _ hφ₀) q2N.1 q2N.2 hdir he hT (xk _ hφ₀) ?_ xr x6)
      intro h; exact xN (by rw [h]; exact sam he9.1 he9.2)
  have q2N' : q₂ ≠ m - 2 ∧ q₂ ≠ m + 2 := by rcases he with rfl | rfl <;> constructor <;> omega
  by_cases x6 : p (q₂ + e) = q + 2 * 1
  swap
  · exact hC.bad m hm.self φ₀ hφ₀ (hC.rules.s2 φ₀ m q 1 q₂ e cm ncm rfl (kq _ hφ₀) q2N.1 q2N.2 hdir rfl (kq2 _) g3 q2N'.1 q2N'.2 hdir2
      (xk _ hφ₀) x4 x5 xr x6)
  have l2 := hC.links ht.self
  have goodF : ∀ φ, φ (J m) = Φ m m → Ex p (Rl (Kp H φ m) [q, q₂]) (q₂ + e) (q₂ + 2 * e) → False := by
    intro φ hφ hE
    refine hC.bad m hm.self φ hφ (hC.rules.s2f φ m q 1 q₂ e cm ncm rfl (kq _ hφ) q2N.1 q2N.2 hdir rfl (kq2 _) g3 q2N'.1 q2N'.2 hdir2 x6
      (ex_up (npq _ hφ).1 ?_) (ex_up (npq2 _ hφ) ?_) hE)
    · intro h
      have := (npq _ hφ).2 (by rw [h, r2i])
      rw [h] at this; rcases he with rfl | rfl <;> omega
    · rcases he with rfl | rfl
      · exact l2.1
      · exact l2.2
  have hf2 : Nb p V 9 (q₂ + e + e) := hr2.go (Ball.near _ he)
  have e1 : q₂ + e + e = q₂ + 2 * e := by ring
  rw [e1] at hf2
  have lf := hC.links hf2.self
  obtain ⟨w, hw⟩ : ∃ w, p w = q₂ + e := ⟨p.symm (q₂ + e), by simp⟩
  have hVw : Nb p V 9 w := hr2.go (Or.inr (Or.inr (Or.inr hw)))
  have hwk : ∀ φ, φ (J m) = Φ m m → Kp H φ m w := by
    intro φ hφ
    by_contra h
    refine goodF φ hφ (ex_dn hw h ?_)
    rintro rfl
    rw [hw] at lf
    rcases he with rfl | rfl <;> omega
  have bw : Ball p 5 m w := br2.trans (.one (Or.inr (Or.inr (Or.inr hw))))
  by_cases hwi : w / H = m / H
  · have a1 := (kp_near he hwi).1 (hwk φ₀ hφ₀)
    have sw : Sees H J Φ m w := hC.sees hm.self hVw.self (bw.le (by omega)) hwi
    rcases step1 hC hH (hVw.le (k := 1) (by omega)) with ⟨e', he2, b1, b2, b3⟩ | ⟨b1, -⟩
    · obtain rfl : e' = e := by rw [hw] at b3; rcases he with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
      have b5 := three hC hH hI (hVw.le (by omega)) he ⟨b1, b2, b3⟩
      rw [hw, e1] at b5
      have b6 : (w + e') / H = m / H := (hC.nb hH hVw.self he9.1 he9.2).trans hwi
      rw [hw] at b3
      refine goodF φ₀ hφ₀ (ex_up (by rw [b5, kp_near he b6]; rcases he with rfl | rfl <;> omega) ?_)
      rw [b5]
      rcases he with rfl | rfl <;> omega
    · rw [hw, r2i] at b1; exact hC.far m hm.self (by rw [b1, sw.J])
  · have a1 : w / H = J m := by
      by_contra h
      have := (kp_far hwi).1 (hwk (ph (J m) (Φ m m) (w / H) (w : ℤ)) (ph_self _ _ _ _))
      rw [ph, ite_eq_right h, ite_eq_left rfl] at this
      revert this; generalize (w : ZMod 3) = a; revert a; decide
    have a2 : (w : ZMod 3) = Φ m m := by rw [(kp_far hwi).1 (hwk φ₀ hφ₀), a1, hφ₀]
    have bqw : Ball p 6 q w := (Ball.one (Or.inr (Or.inr (Or.inr rfl)))).trans bw
    have sw : Sees H J Φ q w := hC.sees hq.self hVw.self (bqw.le (by omega)) (a1.trans h1.symm)
    rcases step1 hC hH (hVw.le (k := 1) (by omega)) with ⟨e', he2, b1, -⟩ | ⟨-, b2⟩
    · rw [hw, r2i] at b1; exact hwi b1.symm
    · rw [hw, sw.Φ, a2, ← h2, g5, cast_eq] at b2
      rcases he with rfl | rfl <;> omega
end
end Pancake.Three
