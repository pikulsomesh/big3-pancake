import PancakeBounds.ThreeRules

/-!
# The counting part, far half: steps 1 to 3

SHORT.md, section 6. `Ctx` collects what is known in rigid blocks: every letter `x` of `V` has one far interval `J x` and a permutation `Φ x` of the
classes, and the group at `x` cannot be made at any phases `φ` with `φ (J x) = Φ x (x mod 3)`.
-/

namespace Pancake.Three

theorem cast_eq (a b : ℤ) : (a : ZMod 3) = b ↔ (a - b) % 3 = 0 := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; omega
theorem cast_eq1 (a b : ℤ) : (a : ZMod 3) = b + 1 ↔ (a - b) % 3 = 1 := by
  have := cast_eq a (b + 1); push_cast at this; rw [this]; omega
theorem cast_eq2 (a b : ℤ) : (a : ZMod 3) = b + 2 ↔ (a - b) % 3 = 2 := by
  have := cast_eq a (b + 2); push_cast at this; rw [this]; omega

theorem Ball.mono1 {p : Equiv.Perm ℤ} {k : ℕ} {x y : ℤ} (h : Ball p k x y) : Ball p (k + 1) x y := ⟨y, h, Or.inl rfl⟩
theorem Ball.le {p : Equiv.Perm ℤ} {k l : ℕ} {x y : ℤ} (h : Ball p k x y) (hl : k ≤ l) : Ball p l x y := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih.mono1
theorem Ball.trans {p : Equiv.Perm ℤ} {k : ℕ} {x y : ℤ} (h : Ball p k x y) : ∀ {l : ℕ} {z : ℤ}, Ball p l y z → Ball p (k + l) x z
  | 0, _, h' => by cases h'; exact h
  | _ + 1, _, ⟨w, h1, h2⟩ => ⟨w, h.trans h1, h2⟩
theorem Ball.one {p : Equiv.Perm ℤ} {x y : ℤ} (h : Step p x y) : Ball p 1 x y := ⟨x, rfl, Or.inr h⟩
theorem Step.symm {p : Equiv.Perm ℤ} {x y : ℤ} (h : Step p x y) : Step p y x := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inr (Or.inr (Or.inl h.symm))

/-- a rigid surrounding -/
structure Ctx (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (Gd : (ℤ → ZMod 3) → ℤ → Prop) (Gd₂ : ℤ → ℤ → Prop) (Dp : ℤ → Prop)
    (V : ℤ → Prop) (J : ℤ → ℤ) (Φ : ℤ → ZMod 3 → ZMod 3) : Prop where
  rules : Rules n H p top Gd Gd₂ Dp
  clean : ∀ x, V x → Clean n H p top 50 x
  far : ∀ x, V x → J x ≠ x / H
  same : ∀ x y, V x → V y → Ball p 30 x y → x / H = y / H → J y = J x ∧ Φ y = Φ x
  inj : ∀ x, V x → Function.Injective (Φ x)
  two : ∀ x, V x → p (p x) ≠ x
  bad : ∀ x, V x → ∀ φ : ℤ → ZMod 3, φ (J x) = Φ x x → ¬ Gd φ x

/-- all letters within `k` steps are in `V` -/
def Nb (p : Equiv.Perm ℤ) (V : ℤ → Prop) (k : ℕ) (x : ℤ) : Prop := ∀ y, Ball p k x y → V y

theorem Nb.self {p : Equiv.Perm ℤ} {V : ℤ → Prop} {k : ℕ} {x : ℤ} (h : Nb p V k x) : V x := h x (Ball.le (k := 0) rfl (Nat.zero_le _))
theorem Nb.go {p : Equiv.Perm ℤ} {V : ℤ → Prop} {k : ℕ} {x y : ℤ} (h : Nb p V (k + 1) x) (hs : Step p x y) : Nb p V k y :=
  fun z hz => h z (by rw [Nat.add_comm]; exact (Ball.one hs).trans hz)
theorem Nb.le {p : Equiv.Perm ℤ} {V : ℤ → Prop} {k l : ℕ} {x : ℤ} (h : Nb p V l x) (hl : k ≤ l) : Nb p V k x := fun z hz => h z (hz.le hl)

section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {J : ℤ → ℤ} {Φ : ℤ → ZMod 3 → ZMod 3}

/-- neighbours lie in the same interval -/
theorem Clean.nb {W : ℕ} {m x : ℤ} (hH : 0 < H) (h : Clean n H p top W m) (hx : Ball p W m x) {d : ℤ} (h1 : -9 ≤ d) (h2 : d ≤ 9) : (x + d) / H = x / H := by
  obtain ⟨-, -, h3, -⟩ := h x hx
  have a1 := Int.ediv_le_ediv hH (show x - 9 ≤ x + d by omega)
  have a2 := Int.ediv_le_ediv hH (show x + d ≤ x + 9 by omega)
  have a3 := Int.ediv_le_ediv hH (show x - 9 ≤ x by omega)
  have a4 := Int.ediv_le_ediv hH (show x ≤ x + 9 by omega)
  omega

theorem Ctx.nb (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {x : ℤ} (hx : V x) {d : ℤ} (h1 : -9 ≤ d) (h2 : d ≤ 9) : (x + d) / H = x / H :=
  (hC.clean x hx).nb hH (Ball.le (k := 0) rfl (Nat.zero_le _)) h1 h2

theorem Ctx.links (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) {x : ℤ} (hx : V x) : p x ≠ x + 1 ∧ p x ≠ x - 1 := by
  obtain ⟨-, -, -, -, -, h⟩ := hC.clean x hx x (Ball.le (k := 0) rfl (Nat.zero_le _))
  exact h

/-- where the arrow from `x` may go -/
def Arrow (H : ℤ) (p : Equiv.Perm ℤ) (J : ℤ → ℤ) (Φ : ℤ → ZMod 3 → ZMod 3) (x : ℤ) : Prop :=
  (p x / H = x / H ∧ ((p x < x ∧ (p x - x) % 3 = 1) ∨ (x < p x ∧ (p x - x) % 3 = 2))) ∨
    (p x / H = J x ∧ ((p x : ℤ) : ZMod 3) = Φ x x)

/-- the phases that we look at: the far interval has the bad phase, and interval `j` avoids the class `a` -/
def ph (i : ℤ) (c : ZMod 3) (j : ℤ) (a : ZMod 3) : ℤ → ZMod 3 := fun k => if k = i then c else if k = j then a + 1 else 0

theorem ph_self (i : ℤ) (c : ZMod 3) (j : ℤ) (a : ZMod 3) : ph i c j a i = c := by simp [ph]

/-- **Step 1** for letters that are not crossed -/
theorem step1' (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) {x : ℤ} (hx : V x) (hc : ¬ Cr p x) : Arrow H p J Φ x := by
  by_contra h
  refine hC.bad x hx (ph (J x) (Φ x x) (p x / H) (p x : ℤ)) (ph_self _ _ _ _) (hC.rules.s0 _ x (hC.clean x hx) hc ?_)
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · refine h (Or.inl ⟨h1, ?_⟩)
    rwa [cast_eq1, cast_eq2] at h2
  · by_cases h3 : p x / H = J x
    · exact h (Or.inr ⟨h3, by rw [h2, h3, ph_self]⟩)
    · rw [ph, ite_eq_right h3, ite_eq_left rfl] at h2
      revert h2; generalize ((p x : ℤ) : ZMod 3) = a; revert a; decide

/-- letters are not crossed -/
theorem not_cr (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {x : ℤ} (hx : Nb p V 1 x) : ¬ Cr p x := by
  rintro ⟨h1, h2⟩
  have hz : V (x + 1) := (hx.go (Or.inl rfl)).self
  have h3 : ¬ Cr p (x + 1) := by
    rintro ⟨h4, -⟩
    exact hC.two (x - 1) (hx.go (Or.inr (Or.inl rfl))).self (by rw [h2, show x + 2 = x + 1 + 1 by ring, h4]; ring)
  have h4 := hC.nb hH hx.self (d := -2) (by omega) (by omega)
  have h5 := hC.nb hH hx.self (d := 1) (by omega) (by omega)
  rcases step1' hC hz h3 with ⟨-, h6⟩ | ⟨h6, -⟩
  · rw [h1] at h6; omega
  · rw [h1] at h6
    exact hC.far _ hz (by rw [← h6, h5, ← h4]; rfl)

/-- a near arrow from `x` in direction `-e` -/
def Nr (H : ℤ) (p : Equiv.Perm ℤ) (x e : ℤ) : Prop := p x / H = x / H ∧ 0 < e * (x - p x) ∧ (p x - x - e) % 3 = 0
/-- a far arrow from `x` -/
def Fr (p : Equiv.Perm ℤ) (H : ℤ) (J : ℤ → ℤ) (Φ : ℤ → ZMod 3 → ZMod 3) (x : ℤ) : Prop := p x / H = J x ∧ ((p x : ℤ) : ZMod 3) = Φ x x

/-- **Step 1** -/
theorem step1 (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {x : ℤ} (hx : Nb p V 1 x) :
    (∃ e, (e = 1 ∨ e = -1) ∧ Nr H p x e) ∨ Fr p H J Φ x := by
  rcases step1' hC hx.self (not_cr hC hH hx) with ⟨h1, h2 | h2⟩ | h
  · exact Or.inl ⟨1, Or.inl rfl, h1, by omega, by omega⟩
  · exact Or.inl ⟨-1, Or.inr rfl, h1, by omega, by omega⟩
  · exact Or.inr h

/-- `x` is a letter near `m` that is seen in the same surrounding -/
structure Sees (H : ℤ) (J : ℤ → ℤ) (Φ : ℤ → ZMod 3 → ZMod 3) (m x : ℤ) : Prop where
  int : x / H = m / H
  J : J x = J m
  Φ : Φ x = Φ m

theorem Ctx.sees (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) {m x : ℤ} (hm : V m) (hx : V x) (hb : Ball p 30 m x) (h : x / H = m / H) :
    Sees H J Φ m x := ⟨h, (hC.same m x hm hx hb h.symm).1, (hC.same m x hm hx hb h.symm).2⟩

/-- **(2)** letters of the class `m + e` on the side of `m + e`, or in the middle, have a letter above that is not kept -/
theorem two (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {m x : ℤ} (hm : V m) (hx : Nb p V 1 x) (hs : Sees H J Φ m x) {e : ℤ}
    (he : e = 1 ∨ e = -1) (h1 : (x - m - e) % 3 = 0) (h2 : e * (x - m) ≤ 1) {φ : ℤ → ZMod 3} (hφ : φ (J m) = Φ m m) : ¬ Kp H φ m (p x) := by
  rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
  · rw [cast_eq1, cast_eq2] at h4
    rcases step1 hC hH hx with ⟨e', he', h5, h6, h7⟩ | ⟨h5, -⟩
    · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
    · exact hC.far x hx.self (by rw [← h5, h3, hs.int])
  · rcases step1 hC hH hx with ⟨e', he', h5, h6, h7⟩ | ⟨h5, h6⟩
    · exact h3 (h5.trans hs.int)
    · rw [h5, hs.J, hφ] at h4
      rw [hs.Φ, h4] at h6
      have := hC.inj m hm h6
      rw [cast_eq] at this
      omega

/-- phases that fit to `m` -/
theorem fits (J : ℤ → ℤ) (Φ : ℤ → ZMod 3 → ZMod 3) (m : ℤ) : ∃ φ : ℤ → ZMod 3, φ (J m) = Φ m m := ⟨fun _ => Φ m m, rfl⟩

theorem Ball.near {p : Equiv.Perm ℤ} {x : ℤ} (e : ℤ) (he : e = 1 ∨ e = -1) : Step p x (x + e) := by
  rcases he with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (by ring))

/-- **Step 2** -/
theorem step2 (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {m : ℤ} (hm : Nb p V 2 m) {e : ℤ} (he : e = 1 ∨ e = -1) :
    p m ≠ m - 2 * e := by
  intro h
  have he' : -e = 1 ∨ -e = -1 := by omega
  have hy : Nb p V 1 (m + -e) := hm.go (Ball.near _ he')
  obtain ⟨φ, hφ⟩ := fits J Φ m
  have hs : Sees H J Φ m (m + -e) := hC.sees hm.self hy.self ((Ball.one (Ball.near _ he')).le (by omega))
    (hC.nb hH hm.self (by omega) (by omega))
  refine hC.bad m hm.self φ hφ (hC.rules.s1t φ m e (hC.clean m hm.self) (not_cr hC hH (hm.le (by omega))) he h ?_)
  rw [sub_eq_add_neg]
  exact two hC hH hm.self hy hs he' (by omega) (by rcases he with rfl | rfl <;> omega) hφ

/-- the arrow from `m` has an interior arrow beside its end -/
def Inn (H : ℤ) (p : Equiv.Perm ℤ) (m e : ℤ) : Prop :=
  p (p m + e) / H = m / H ∧ 6 ≤ e * (p (p m + e) - p m) ∧ 2 ≤ e * (m - p (p m + e)) ∧ (p (p m + e) - p m) % 3 = 0

/-- **Step 3** -/
theorem step3 (hC : Ctx n H p top Gd Gd₂ Dp V J Φ) (hH : 0 < H) {m : ℤ} (hm : Nb p V 4 m) {e : ℤ} (he : e = 1 ∨ e = -1) (h : Nr H p m e) :
    p (p m + e) = m + e ∨ Inn H p m e := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq : Nb p V 3 (p m) := hm.go (Or.inr (Or.inr (Or.inl rfl)))
  have hr : Nb p V 2 (p m + e) := hq.go (Ball.near _ he)
  have hri : (p m + e) / H = m / H := (hC.nb hH hq.self (by omega) (by omega)).trans h1
  have hs : Sees H J Φ m (p m + e) := hC.sees hm.self hr.self
    (((Ball.one (Or.inr (Or.inr (Or.inl rfl)))).trans (Ball.one (Ball.near _ he))).le (by omega)) hri
  obtain ⟨φ, hφ⟩ := fits J Φ m
  have s2 := step2 hC hH (hm.le (k := 2) (by omega)) he
  have s2' := step2 hC hH hr he
  have s2'' := step2 hC hH hr (e := -e) (by omega)
  have hn2 : p m ≠ m - 2 ∧ p m ≠ m + 2 := by rcases he with rfl | rfl <;> constructor <;> omega
  by_contra hcon
  rw [not_or] at hcon
  have hkq : Kp H φ m (p m) := Or.inl ⟨h1, by rw [cast_eq1, cast_eq2]; rcases he with rfl | rfl <;> omega⟩
  have hdir : Dir H m (p m) e := ⟨he, fun _ => by rcases he with rfl | rfl <;> omega⟩
  refine hC.bad m hm.self φ hφ (hC.rules.s1 φ m (p m) e (hC.clean m hm.self) (not_cr hC hH (hm.le (by omega))) rfl hkq hn2.1 hn2.2 hdir ?_ ?_ ?_)
  · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
    · rw [cast_eq1, cast_eq2] at h5
      rcases step1 hC hH (hr.le (k := 1) (by omega)) with ⟨e', he', h6, h7, h8⟩ | ⟨h6, -⟩
      · refine hcon.2 ⟨h4, ?_⟩
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
      · exact hC.far _ hr.self (by rw [← h6, h4, hri])
    · rcases step1 hC hH (hr.le (k := 1) (by omega)) with ⟨e', he', h6, h7, h8⟩ | ⟨h6, h7⟩
      · exact h4 (h6.trans hri)
      · rw [h6, hs.J, hφ] at h5
        rw [hs.Φ, h5] at h7
        have := hC.inj m hm.self h7
        rw [cast_eq] at this
        rcases he with rfl | rfl <;> omega
  all_goals
    intro h4
    have h9 := hC.nb hH hm.self (d := 1) (by omega) (by omega)
    have h10 : (m - 1) / H = m / H := hC.nb hH hm.self (d := -1) (by omega) (by omega)
    rcases step1 hC hH (hr.le (k := 1) (by omega)) with ⟨e', he', h6, h7, h8⟩ | ⟨h6, -⟩
    · rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
    · exact hC.far _ hr.self (by rw [← h6, h4, hri]; first | exact h9 | exact h10)

end

end Pancake.Three
