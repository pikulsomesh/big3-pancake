import PancakeBounds.ThreeFar

/-!
# The counting part, far half: step 4

An interior arrow has two interior children (SHORT.md, section 6, step 4).
-/

namespace Pancake.Three
section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {J : ℤ → ℤ} {Φ : ℤ → ZMod 3 → ZMod 3}

theorem stepP (p : Equiv.Perm ℤ) (x : ℤ) : Step p x (p x) := Or.inr (Or.inr (Or.inl rfl))
theorem stepS (p : Equiv.Perm ℤ) (x : ℤ) : Step p x (p.symm x) := Or.inr (Or.inr (Or.inr (by simp)))

theorem ex_up {κ : ℤ → Prop} {l : List ℤ} {X Y : ℤ} (h : ¬ κ (p Y)) (h' : p Y ≠ X) : Ex p (Rl κ l) X Y :=
  Or.inr ⟨p Y, ⟨fun h1 => h h1.1, Or.inl rfl⟩, h'⟩
theorem ex_dn {κ : ℤ → Prop} {l : List ℤ} {X Y w : ℤ} (hw : p w = X) (h : ¬ κ w) (h' : w ≠ Y) : Ex p (Rl κ l) X Y :=
  Or.inl ⟨w, ⟨fun h1 => h h1.1, Or.inl hw⟩, h'⟩

theorem kp_near {φ : ℤ → ZMod 3} {m x e : ℤ} (he : e = 1 ∨ e = -1) (hx : x / H = m / H) :
    Kp H φ m x ↔ ((x - m - e) % 3 = 0 ∧ 0 < e * (m - x)) ∨ ((x - m + e) % 3 = 0 ∧ 0 < e * (x - m)) := by
  simp only [Kp, hx, true_and, not_true_eq_false, false_and, or_false, ne_eq, cast_eq1, cast_eq2]
  rcases he with rfl | rfl <;> omega

theorem kp_far {φ : ℤ → ZMod 3} {m x : ℤ} (hx : x / H ≠ m / H) : Kp H φ m x ↔ (x : ZMod 3) = φ (x / H) := by
  simp [Kp, hx]

/-- an interior arrow in direction `-e` -/
def In4 (H : ℤ) (p : Equiv.Perm ℤ) (m e : ℤ) : Prop := Nr H p m e ∧ Inn H p m e

set_option maxHeartbeats 2000000 in
/-- **Step 4**: an interior arrow has two interior children in the other direction. -/
theorem step4 (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {m : ℤ} (hm : Nb p V 12 m) {e : ℤ} (he : e = 1 ∨ e = -1) (h : In4 H p m e) :
    In4 H p (p m + e) (-e) ∧ (In4 H p (p (p m + e) + e) (-e) ∨ (In4 H p (p (p m + e) + 2 * e) (-e) ∧ ∃ w, p w = p (p m + e) + e ∧ w / H ≠ m / H)) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have he' : -e = 1 ∨ -e = -1 := by omega
  have he9 : -9 ≤ e ∧ e ≤ 9 := by omega
  have hq : Nb p V 11 (p m) := hm.go (stepP p m)
  have hr : Nb p V 10 (p m + e) := hq.go (Ball.near _ he)
  have hq' : Nb p V 9 (p (p m + e)) := hr.go (stepP p _)
  have hr' : Nb p V 8 (p (p m + e) + e) := hq'.go (Ball.near _ he)
  have hf' : Nb p V 7 (p (p m + e) + 2 * e) := by
    have := hr'.go (Ball.near _ he); rwa [add_assoc, ← two_mul] at this
  have bq : Ball p 1 m (p m) := .one (stepP p m)
  have br : Ball p 2 m (p m + e) := bq.trans (.one (Ball.near _ he))
  have bq' : Ball p 3 m (p (p m + e)) := br.trans (.one (stepP p _))
  have br' : Ball p 4 m (p (p m + e) + e) := bq'.trans (.one (Ball.near _ he))
  have bf' : Ball p 5 m (p (p m + e) + 2 * e) := by
    have := br'.trans (.one (Ball.near _ he)); rwa [add_assoc, ← two_mul] at this
  set q := p m with hqd
  have ri : (q + e) / H = m / H := (hC.nb hH hq.self (by omega) (by omega)).trans h1
  set q' := p (q + e) with hqd'
  have ri' : (q' + e) / H = m / H := (hC.nb hH hq'.self (by omega) (by omega)).trans h4
  have fi' : (q' + 2 * e) / H = m / H := (hC.nb hH hq'.self (by omega) (by omega)).trans h4
  have fi : (q + 2 * e) / H = m / H := (hC.nb hH hq.self (by omega) (by omega)).trans h1
  have yi : (m - e) / H = m / H := by rw [sub_eq_add_neg]; exact hC.nb hH hm.self (by omega) (by omega)
  have zi : (m + e) / H = m / H := hC.nb hH hm.self (by omega) (by omega)
  have sq : Sees H J Φ m q := hC.sees hm.self hq.self (bq.le (by omega)) h1
  have sr : Sees H J Φ m (q + e) := hC.sees hm.self hr.self (br.le (by omega)) ri
  have sq' : Sees H J Φ m q' := hC.sees hm.self hq'.self (bq'.le (by omega)) h4
  have sr' : Sees H J Φ m (q' + e) := hC.sees hm.self hr'.self (br'.le (by omega)) ri'
  have sf' : Sees H J Φ m (q' + 2 * e) := hC.sees hm.self hf'.self (bf'.le (by omega)) fi'
  have ncm := not_cr hC hH (hm.le (k := 1) (by omega))
  have cm := hC.clean m hm.self
  have hq2 : q ≠ m - 2 ∧ q ≠ m + 2 := by
    have a1 := step2 hC hH (hm.le (k := 2) (by omega)) he
    rcases he with rfl | rfl <;> constructor <;> omega
  have kq : ∀ φ, Kp H φ m q := fun φ => (kp_near he h1).2 (Or.inl ⟨by omega, h2⟩)
  have kq' : ∀ φ, Kp H φ m q' := fun φ => (kp_near he h4).2 (Or.inl ⟨by omega, by omega⟩)
  have hdir : Dir H m q e := ⟨he, fun _ => by rcases he with rfl | rfl <;> omega⟩
  have hdir' : Dir H m q' e := ⟨he, fun _ => by rcases he with rfl | rfl <;> omega⟩
  have npq : ∀ φ, φ (J m) = Φ m m → ¬ Kp H φ m (p q) := fun φ hφ =>
    two hC hH hm.self (hq.le (by omega)) sq he (by omega) (by rcases he with rfl | rfl <;> omega) hφ
  have npq' : ∀ φ, φ (J m) = Φ m m → ¬ Kp H φ m (p q') := fun φ hφ =>
    two hC hH hm.self (hq'.le (by omega)) sq' he (by omega) (by rcases he with rfl | rfl <;> omega) hφ
  refine ⟨?_, ?_⟩
  · -- child 1
    have n1 : Nr H p (q + e) (-e) := ⟨by rw [← hqd', h4, ri], by rw [← hqd']; rcases he with rfl | rfl <;> omega, by rw [← hqd']; omega⟩
    refine ⟨n1, ?_⟩
    rcases step3 hC hH (hr.le (by omega)) he' n1 with a1 | a1
    · exfalso
      rw [← hqd', show q + e + -e = q by ring, hqd] at a1
      have := p.injective a1
      rcases he with rfl | rfl <;> omega
    · exact a1
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc2, hc3⟩ := hcon
  have ar' := step1 hC hH (hr'.le (k := 1) (by omega))
  obtain ⟨φ₀, hφ₀⟩ := fits J Φ m
  by_cases hT : q' = m - 2 * e
  · -- `q'` beside `m`
    have hy : q' + e = m - e := by omega
    rw [hy] at hr' sr' ar' br' ri'
    have nx := two hC hH hm.self (hr'.le (by omega)) sr' he' (by omega) (by rcases he with rfl | rfl <;> omega) hφ₀
    have x1 : p (m - e) ≠ m + e := by
      have := step2 hC hH (hr'.le (k := 2) (by omega)) he'
      intro h; apply this; rw [h]; ring
    have x2 : p (m - e) ≠ q + e := by
      intro h
      rcases ar' with ⟨e', he2, a1, a2, a3⟩ | ⟨a1, -⟩
      · rw [h] at a3; rcases he2 with rfl | rfl <;> omega
      · rw [h, ri] at a1; exact hC.far m hm.self (by rw [a1, sr'.J])
    by_cases x3 : p (m - e) = q + 2 * e
    · refine hC.bad m hm.self φ₀ hφ₀ (hC.rules.s2tf φ₀ m q e e cm ncm rfl (kq _) hq2.1 hq2.2 hdir he (by rw [← hqd', hT]) x3 ?_ ?_)
      · rw [← hT]
        refine ex_up (npq' _ hφ₀) ?_
        have := step2 hC hH (hq'.le (k := 2) (by omega)) he'
        intro h; apply this; rw [h]; omega
      · refine ex_up (npq _ hφ₀) ?_
        have := hC.links hq.self
        rcases he with rfl | rfl
        · exact this.1
        · exact this.2
    · exact hC.bad m hm.self φ₀ hφ₀ (hC.rules.s2t φ₀ m q e e cm ncm rfl (kq _) hq2.1 hq2.2 hdir he (by rw [← hqd', hT]) nx x1 x2 x3)
  have hq2' : q' ≠ m - 2 ∧ q' ≠ m + 2 := by rcases he with rfl | rfl <;> constructor <;> omega
  -- the value of `r'` is the last letter of the first block
  have hx : p (q' + e) = q + 2 * e := by
    by_contra hx
    have good : ¬ Kp H φ₀ m (p (q' + e)) → p (q' + e) ≠ m - 1 → p (q' + e) ≠ m + 1 → p (q' + e) ≠ q + e → False := fun a1 a2 a3 a4 =>
      hC.bad m hm.self φ₀ hφ₀ (hC.rules.s2 φ₀ m q e q' e cm ncm rfl (kq _) hq2.1 hq2.2 hdir rfl (kq' _) h4 hq2'.1 hq2'.2 hdir' a1 a2 a3 a4 hx)
    have m1 : (m - 1) / H = m / H := hC.nb hH hm.self (d := -1) (by omega) (by omega)
    have m2 : (m + 1) / H = m / H := hC.nb hH hm.self (by omega) (by omega)
    rcases ar' with ⟨e', he2, a1, a2, a3⟩ | ⟨a1, a2⟩
    · have xi := a1.trans ri'
      by_cases hee : e' = e
      · subst hee
        refine good (by rw [kp_near he xi]; rcases he with rfl | rfl <;> omega) ?_ ?_ ?_ <;> rcases he with rfl | rfl <;> omega
      · obtain rfl : e' = -e := by omega
        by_cases b1 : p (q' + e) = m + e
        · have n2 : Nr H p (q' + e) (-e) := ⟨a1, a2, a3⟩
          rcases step3 hC hH (hr'.le (by omega)) he' n2 with b2 | ⟨b2, b3, b4, b5⟩
          · rw [b1, show m + e + -e = m by ring, ← hqd] at b2
            rcases he with rfl | rfl <;> omega
          · rw [b1, show m + e + -e = m by ring, ← hqd] at b4
            rcases he with rfl | rfl <;> omega
        · by_cases b2 : 0 < e * (m - p (q' + e))
          · have n2 : Nr H p (q' + e) (-e) := ⟨a1, a2, a3⟩
            rcases step3 hC hH (hr'.le (by omega)) he' n2 with b3 | b3
            · rw [show q' + e + -e = q' by ring] at b3
              have := p.injective (b3.trans hqd')
              rcases he with rfl | rfl <;> omega
            · exact hc2 ⟨n2, b3⟩
          · refine good (by rw [kp_near he xi]; rcases he with rfl | rfl <;> omega) ?_ ?_ ?_ <;> rcases he with rfl | rfl <;> omega
    · have a3 : p (q' + e) / H ≠ m / H := by rw [a1, sr'.J]; exact hC.far m hm.self
      refine good ?_ (fun h => a3 (by rw [h, m1])) (fun h => a3 (by rw [h, m2])) (fun h => a3 (by rw [h, ri]))
      rw [kp_far a3, a1, sr'.J, hφ₀, a2, sr'.Φ]
      intro h
      have := hC.inj m hm.self h
      rw [cast_eq] at this; omega
  -- list (F)
  have goodF : ∀ φ, φ (J m) = Φ m m → Ex p (Rl (Kp H φ m) [q, q']) (q' + e) (q' + 2 * e) → False := by
    intro φ hφ hE
    refine hC.bad m hm.self φ hφ (hC.rules.s2f φ m q e q' e cm ncm rfl (kq _) hq2.1 hq2.2 hdir rfl (kq' _) h4 hq2'.1 hq2'.2 hdir' hx
      (ex_up (npq _ hφ) ?_) (ex_up (npq' _ hφ) ?_) hE)
    · intro h
      rcases step1 hC hH (hq.le (k := 1) (by omega)) with ⟨e', he2, a1, a2, a3⟩ | ⟨a1, -⟩
      · rw [h] at a2 a3
        rcases he with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
      · rw [h, ri'] at a1; exact hC.far m hm.self (by rw [a1, sq.J])
    · have := hC.links hq'.self
      rcases he with rfl | rfl
      · exact this.1
      · exact this.2
  have hlf := hC.links hf'.self
  obtain ⟨w, hw⟩ : ∃ w, p w = q' + e := ⟨p.symm (q' + e), by simp⟩
  have hVw : Nb p V 7 w := hr'.go (Or.inr (Or.inr (Or.inr hw)))
  have hwk : ∀ φ, φ (J m) = Φ m m → Kp H φ m w := by
    intro φ hφ
    by_contra h
    refine goodF φ hφ (ex_dn hw h ?_)
    rintro rfl
    rw [hw] at hlf
    rcases he with rfl | rfl <;> omega
  have bw : Ball p 5 m w := br'.trans (.one (Or.inr (Or.inr (Or.inr hw))))
  by_cases hwi : w / H = m / H
  · -- `w` near
    have a1 := (kp_near he hwi).1 (hwk φ₀ hφ₀)
    have sw : Sees H J Φ m w := hC.sees hm.self hVw.self (bw.le (by omega)) hwi
    rcases step1 hC hH (hVw.le (k := 1) (by omega)) with ⟨e', he2, b1, b2, b3⟩ | ⟨b1, -⟩
    · obtain rfl : e' = e := by rw [hw] at b3; rcases he with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
      have n3 : Nr H p w e' := ⟨b1, b2, b3⟩
      have b4 : p (q' + 2 * e') / H = m / H ∧ (p (q' + 2 * e') - m + e') % 3 = 0 ∧ e' * (p (q' + 2 * e') - m) < 0 := by
        have e1 : q' + e' + e' = q' + 2 * e' := by ring
        rcases step3 hC hH (hVw.le (by omega)) he n3 with b5 | ⟨b5, b6, b7, b8⟩
        · rw [hw, e1] at b5
          rw [b5]
          refine ⟨(hC.nb hH hVw.self he9.1 he9.2).trans hwi, ?_⟩
          rw [hw] at b3
          rcases he with rfl | rfl
          · constructor <;> omega
          · constructor <;> omega
        · rw [hw, e1] at b5 b6 b7 b8
          refine ⟨b5.trans hwi, ?_⟩
          rw [hw] at b3
          rcases he with rfl | rfl <;> omega
      refine goodF φ₀ hφ₀ (ex_up (by rw [kp_near he b4.1]; rcases he with rfl | rfl <;> omega) ?_)
      rcases he with rfl | rfl <;> omega
    · rw [hw, ri'] at b1; exact hC.far m hm.self (by rw [b1, sw.J])
  · -- `w` far
    have a1 : w / H = J m := by
      by_contra h
      have := (kp_far hwi).1 (hwk (ph (J m) (Φ m m) (w / H) (w : ℤ)) (ph_self _ _ _ _))
      rw [ph, ite_eq_right h, ite_eq_left rfl] at this
      revert this; generalize (w : ZMod 3) = a; revert a; decide
    have a2 : (w : ZMod 3) = Φ m m := by rw [(kp_far hwi).1 (hwk φ₀ hφ₀), a1, hφ₀]
    have a3 : J w = m / H ∧ ((q' + e : ℤ) : ZMod 3) = Φ w w := by
      rcases step1 hC hH (hVw.le (k := 1) (by omega)) with ⟨e', he2, b1, -⟩ | ⟨b1, b2⟩
      · rw [hw, ri'] at b1; exact absurd b1.symm hwi
      · rw [hw] at b1 b2; exact ⟨by rw [← b1, ri'], b2⟩
    obtain ⟨φ, hφ⟩ := fits J Φ w
    have rw1 : ∀ x, x / H = m / H → x / H ≠ w / H := fun x h1 h2 => hwi (by rw [← h2, h1])
    have w1 : (w - 1) / H = w / H := hC.nb hH hVw.self (d := -1) (by omega) (by omega)
    have w2 : (w + 1) / H = w / H := hC.nb hH hVw.self (by omega) (by omega)
    have w3 : (w - 2) / H = w / H := hC.nb hH hVw.self (d := -2) (by omega) (by omega)
    have w4 : (w + 2) / H = w / H := hC.nb hH hVw.self (by omega) (by omega)
    have e1 : q' + e + e = q' + 2 * e := by ring
    have good : ¬ Kp H φ w (p (q' + 2 * e)) → p (q' + 2 * e) ≠ w - 1 → p (q' + 2 * e) ≠ w + 1 → False := by
      intro b1 b2 b3
      refine hC.bad w hVw.self φ hφ (hC.rules.s1 φ w (q' + e) e (hC.clean w hVw.self) (not_cr hC hH (hVw.le (by omega))) hw ?_ ?_ ?_
        ⟨he, fun h => absurd h (rw1 _ ri')⟩ (by rwa [e1]) (by rwa [e1]) (by rwa [e1]))
      · rw [kp_far (rw1 _ ri'), ri', ← a3.1, hφ, a3.2]
      · intro h; exact rw1 _ ri' (by rw [h, w3])
      · intro h; exact rw1 _ ri' (by rw [h, w4])
    rcases step1 hC hH (hf'.le (k := 1) (by omega)) with ⟨e', he2, b1, b2, b3⟩ | ⟨b1, b2⟩
    · have ui := b1.trans fi'
      by_cases hee : e' = e
      · subst hee
        refine good ?_ (fun h => rw1 _ ui (by rw [h, w1])) (fun h => rw1 _ ui (by rw [h, w2]))
        rw [kp_far (rw1 _ ui), ui, ← a3.1, hφ, ← a3.2, cast_eq]
        clear good
        rcases he with rfl | rfl <;> omega
      · obtain rfl : e' = -e := by rcases he with rfl | rfl <;> rcases he2 with rfl | rfl <;> omega
        have n3 : Nr H p (q' + 2 * e) (-e) := ⟨b1, b2, b3⟩
        rcases step3 hC hH (hf'.le (by omega)) he' n3 with b4 | b4
        · rw [show q' + 2 * e + -e = q' + e by ring, ← hw] at b4
          have b5 := p.injective b4
          refine rw1 _ ui ?_
          rw [← b5]
          exact (hC.nb hH (hf'.go (stepP p _)).self (by omega) (by omega)).symm
        · exact hc3 ⟨⟨n3, b4⟩, w, hw, hwi⟩
    · rw [sf'.J, ← a1] at b1
      have b3 : ((p (q' + 2 * e) : ℤ) : ZMod 3) = w := by
        rw [b2, sf'.Φ, a2]; congr 1; rw [cast_eq]; rcases he with rfl | rfl <;> omega
      rw [cast_eq] at b3
      refine good ?_ (by omega) (by omega)
      rw [kp_near he b1]
      rcases he with rfl | rfl <;> omega
end
end Pancake.Three
