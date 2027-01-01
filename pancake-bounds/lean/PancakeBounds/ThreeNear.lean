import PancakeBounds.ThreeFar4

/-!
# The counting part, near half: local steps

SHORT.md, section 4 (Lemma 1). `Zn` collects what is known in a zone for the class `c`: no group of class `c` can be made at the phases in `A`,
and for every far letter next to a letter of `V` there are phases in `A` at which it is not kept.
-/

namespace Pancake.Three

structure Zn (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (Gd : (ℤ → ZMod 3) → ℤ → Prop) (Gd₂ : ℤ → ℤ → Prop) (Dp : ℤ → Prop)
    (V : ℤ → Prop) (c : ℤ) (A : (ℤ → ZMod 3) → Prop) : Prop where
  rules : Rules n H p top Gd Gd₂ Dp
  clean : ∀ x, V x → Clean n H p top 50 x
  ne : ∃ φ, A φ
  far : ∀ x w, V x → Step p x w → w / H ≠ x / H → ∃ φ, A φ ∧ (w : ZMod 3) ≠ φ (w / H)
  bad : ∀ x, V x → (x - c) % 3 = 0 → ∀ φ, A φ → ¬ Gd φ x
  bad2 : ∀ x x', V x → V x' → (x - c) % 3 = 0 → (x' - c) % 3 = 0 → x < x' → ¬ Gd₂ x x'
  dp : ∀ x, V x → (x - c) % 3 = 0 → ¬ Dp x

/-- all letters reached by at most `k` near steps are in `V` -/
def Nz (H : ℤ) (p : Equiv.Perm ℤ) (V : ℤ → Prop) : ℕ → ℤ → Prop
  | 0, x => V x
  | k + 1, x => V x ∧ ∀ y, Step p x y → y / H = x / H → Nz H p V k y

section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {c : ℤ} {A : (ℤ → ZMod 3) → Prop}

theorem Nz.self {k : ℕ} {x : ℤ} (h : Nz H p V k x) : V x := by cases k <;> [exact h; exact h.1]
theorem Nz.go {k : ℕ} {x y : ℤ} (h : Nz H p V (k + 1) x) (hs : Step p x y) (hi : y / H = x / H) : Nz H p V k y := h.2 y hs hi
theorem Nz.down {k : ℕ} : ∀ {x : ℤ}, Nz H p V (k + 1) x → Nz H p V k x := by
  induction k with
  | zero => exact fun h => h.1
  | succ k ih => exact fun h => ⟨h.1, fun y h1 h2 => ih (h.2 y h1 h2)⟩
theorem Nz.le {k l : ℕ} {x : ℤ} (h : Nz H p V l x) (hl : k ≤ l) : Nz H p V k x := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih h.down

theorem stepB {p : Equiv.Perm ℤ} {x w : ℤ} (h : p w = x) : Step p x w := Or.inr (Or.inr (Or.inr h))

theorem Zn.nb (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) {x : ℤ} (hx : V x) {d : ℤ} (h1 : -9 ≤ d) (h2 : d ≤ 9) : (x + d) / H = x / H :=
  (hZ.clean x hx).nb hH (Ball.le (k := 0) rfl (Nat.zero_le _)) h1 h2
theorem Zn.links (hZ : Zn n H p top Gd Gd₂ Dp V c A) {x : ℤ} (hx : V x) : p x ≠ x + 1 ∧ p x ≠ x - 1 := by
  obtain ⟨-, -, -, -, -, h⟩ := hZ.clean x hx x (Ball.le (k := 0) rfl (Nat.zero_le _))
  exact h

/-- the near letter `x` of the class `m + e` is kept in the picture of `m` -/
def Kn (H m x e : ℤ) : Prop := x / H = m / H ∧ 0 < e * (m - x) ∧ (x - m - e) % 3 = 0

theorem Kn.kp {m x e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m x e) (φ : ℤ → ZMod 3) : Kp H φ m x := (kp_near he h.1).2 (Or.inl ⟨h.2.2, h.2.1⟩)
theorem kn_of {φ : ℤ → ZMod 3} {m x : ℤ} (hx : x / H = m / H) (h : Kp H φ m x) : ∃ e, (e = 1 ∨ e = -1) ∧ Kn H m x e := by
  rcases (kp_near (Or.inl rfl) hx).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨1, Or.inl rfl, hx, h2, h1⟩
  · exact ⟨-1, Or.inr rfl, hx, by omega, by omega⟩
theorem Kn.dir {m x e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m x e) : Dir H m x e :=
  ⟨he, fun _ => by have := h.2.1; rcases he with rfl | rfl <;> omega⟩
/-- a near letter that is not kept -/
theorem nk {φ : ℤ → ZMod 3} {m x : ℤ} (hx : x / H = m / H) (h : ∀ e, (e = 1 ∨ e = -1) → ¬ Kn H m x e) : ¬ Kp H φ m x := fun h1 => by
  obtain ⟨e, he, h2⟩ := kn_of hx h1; exact h e he h2
theorem nk0 {φ : ℤ → ZMod 3} {m x : ℤ} (hx : x / H = m / H) (h : (x - m) % 3 = 0) : ¬ Kp H φ m x := nk hx fun e he h1 => by
  have := h1.2.2; rcases he with rfl | rfl <;> omega
theorem nke {φ : ℤ → ZMod 3} {m x e : ℤ} (hx : x / H = m / H) (he : e = 1 ∨ e = -1) (h : (x - m - e) % 3 = 0) (h' : e * (m - x) ≤ 0) : ¬ Kp H φ m x :=
  nk hx fun e' he' ⟨_, h1, h2⟩ => by rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega

/-- if `w` is kept whenever the phases are in `A`, then `w` is near and kept -/
theorem Zn.near (hZ : Zn n H p top Gd Gd₂ Dp V c A) {m x w : ℤ} (hx : V x) (hm : x / H = m / H) (hs : Step p x w)
    (h : ∀ φ, A φ → Kp H φ m w) : ∃ e, (e = 1 ∨ e = -1) ∧ Kn H m w e := by
  by_cases h1 : w / H = m / H
  · obtain ⟨φ, hφ⟩ := hZ.ne
    exact kn_of h1 (h φ hφ)
  · obtain ⟨φ, hφ, h2⟩ := hZ.far x w hx hs (by rwa [hm])
    exact absurd ((kp_far h1).1 (h φ hφ)) h2

/-- **Step 1**, `q₁` -/
theorem v1 (hZ : Zn n H p top Gd Gd₂ Dp V c A) {m : ℤ} (hm : V m) (hc : (m - c) % 3 = 0) (hx : ¬ Cr p m) :
    ∃ e, (e = 1 ∨ e = -1) ∧ Kn H m (p m) e :=
  hZ.near hm rfl (stepP p m) fun φ hφ => by
    by_contra h
    exact hZ.bad m hm hc φ hφ (hZ.rules.s0 φ m (hZ.clean m hm) hx h)

theorem Kn.ne {m x e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m x e) (h' : x ≠ m - 2 * e) : x ≠ m - 2 ∧ x ≠ m + 2 := by
  obtain ⟨-, h1, h2⟩ := h; rcases he with rfl | rfl <;> constructor <;> omega

/-- **Step 1**, `q₂` -/
theorem v2 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) {m : ℤ} (hm : Nz H p V 2 m) (hc : (m - c) % 3 = 0) (hx : ¬ Cr p m)
    {e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m (p m) e) :
    (∃ e', (e' = 1 ∨ e' = -1) ∧ Kn H m (p (p m + e)) e') ∨ (p m ≠ m - 2 * e ∧ (p (p m + e) = m - 1 ∨ p (p m + e) = m + 1)) := by
  have hq := hm.go (stepP p m) h.1
  have hri := hZ.nb hH hq.self (d := e) (by omega) (by omega)
  have hr := hq.go (Ball.near _ he) hri
  by_contra hcon
  rw [not_or] at hcon
  refine hcon.1 (hZ.near hr.self (hri.trans h.1) (stepP p _) fun φ hφ => ?_)
  by_contra h1
  refine hZ.bad m hm.self hc φ hφ ?_
  by_cases h2 : p m = m - 2 * e
  · exact hZ.rules.s1t φ m e (hZ.clean m hm.self) hx he h2 (by rwa [h2, show m - 2 * e + e = m - e by ring] at h1)
  · have h3 := hcon.2
    push Not at h3
    exact hZ.rules.s1 φ m _ e (hZ.clean m hm.self) hx rfl (h.kp he φ) (h.ne he h2).1 (h.ne he h2).2 (h.dir he) h1 (h3 h2).1 (h3 h2).2

/-- **Step 1**, `q₃` -/
theorem v3 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) {m : ℤ} (hm : Nz H p V 4 m) (hc : (m - c) % 3 = 0) (hx : ¬ Cr p m)
    {e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m (p m) e) {e' : ℤ} (he' : e' = 1 ∨ e' = -1) (h' : Kn H m (p (p m + e)) e') :
    p (p (p m + e) + e') / H = m / H ∧ ((p (p (p m + e) + e') - c) % 3 = 0 → p m ≠ m - 2 * e ∧ p (p (p m + e) + e') = p m + 2 * e) := by
  have hq := hm.go (stepP p m) h.1
  have hri := hZ.nb hH hq.self (d := e) (by omega) (by omega)
  have hr := hq.go (Ball.near _ he) hri
  have hq2 := hr.go (stepP p _) (h'.1.trans (hri.trans h.1).symm)
  have hr2i := hZ.nb hH hq2.self (d := e') (by omega) (by omega)
  have hr2 := hq2.go (Ball.near _ he') hr2i
  have c0 := hZ.clean m hm.self
  have hqq : p (p m + e) ≠ p m := fun h1 => by
    have := p.injective h1; obtain ⟨-, a1, a2⟩ := h; rcases he with rfl | rfl <;> omega
  have key : ∀ φ, A φ → ¬ Kp H φ m (p (p (p m + e) + e')) → p (p (p m + e) + e') ≠ m - 1 → p (p (p m + e) + e') ≠ m + 1 →
      p (p (p m + e) + e') ≠ p m + e → ¬ (p m ≠ m - 2 * e ∧ p (p (p m + e) + e') = p m + 2 * e) → False := by
    intro φ hφ b1 b2 b3 b4 b5
    refine hZ.bad m hm.self hc φ hφ ?_
    by_cases h2 : p m = m - 2 * e
    · have e1 : p m + e = m - e := by omega
      rw [e1] at b1 b2 b3 h' hqq
      by_cases h3 : p (m - e) = m + 2 * e
      · have e2 : e' = -e := by
          obtain ⟨-, a1, a2⟩ := h'; rw [h3] at a1 a2; rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
        have e3 : p (m - e) + e' = m + e := by omega
        rw [e3] at b1 b2 b3
        exact hZ.rules.s2tt φ m e c0 hx he h2 h3 b1 (by rcases he with rfl | rfl; exacts [b2, by rwa [sub_neg_eq_add]])
      · exact hZ.rules.s2s φ m _ e' e c0 hx he h2 rfl (h'.kp he' φ) h'.1 h3 (h'.dir he') b1 b2 b3
    · have b6 : p (p (p m + e) + e') ≠ p m + 2 * e := fun h => b5 ⟨h2, h⟩
      by_cases h3 : p (p m + e) = m - 2 * e'
      · have e3 : p (p m + e) + e' = m - e' := by omega
        rw [e3] at b1 b2 b3 b4 b6
        exact hZ.rules.s2t φ m _ e e' c0 hx rfl (h.kp he φ) (h.ne he h2).1 (h.ne he h2).2 (h.dir he) he' h3 b1
          (by rcases he' with rfl | rfl; exacts [b3, by rwa [← sub_eq_add_neg]]) b4 b6
      · exact hZ.rules.s2 φ m _ e _ e' c0 hx rfl (h.kp he φ) (h.ne he h2).1 (h.ne he h2).2 (h.dir he) rfl (h'.kp he' φ) h'.1
          (h'.ne he' h3).1 (h'.ne he' h3).2 (h'.dir he') b1 b2 b3 b4 b6
  have i1 := hZ.nb hH hm.self (d := -1) (by omega) (by omega)
  have i2 := hZ.nb hH hm.self (d := 1) (by omega) (by omega)
  have i3 : (p m + 2 * e) / H = p m / H := hZ.nb hH hq.self (by omega) (by omega)
  have hT : p (p (p m + e) + e') / H = m / H := by
    by_contra h1
    obtain ⟨φ, hφ, h2⟩ := hZ.far _ _ hr2.self (stepP p _) (by rwa [hr2i, h'.1])
    exact key φ hφ (fun h3 => h2 ((kp_far h1).1 h3)) (fun h3 => h1 (by rw [h3]; exact i1)) (fun h3 => h1 (by rw [h3]; exact i2))
      (fun h3 => h1 (by rw [h3]; exact hri.trans h.1)) (fun h3 => h1 (by rw [h3.2]; exact i3.trans h.1))
  refine ⟨hT, fun h1 => ?_⟩
  by_contra h2
  obtain ⟨φ, hφ⟩ := hZ.ne
  obtain ⟨-, a1, a2⟩ := h
  exact key φ hφ (nk0 hT (by omega)) (by omega) (by omega) (by rcases he with rfl | rfl <;> omega) h2

/-- the unit `u` is a `q₁` -/
def Q1 (H : ℤ) (p : Equiv.Perm ℤ) (c u : ℤ) : Prop := ∃ m, (m - c) % 3 = 0 ∧ ¬ Cr p m ∧ m / H = u / H ∧ p m = u
/-- the unit `u` is a `q₂` -/
def Q2 (H : ℤ) (p : Equiv.Perm ℤ) (c u : ℤ) : Prop := ∃ m e, (m - c) % 3 = 0 ∧ ¬ Cr p m ∧ (e = 1 ∨ e = -1) ∧ Kn H m (p m) e ∧ m / H = u / H ∧ p (p m + e) = u
/-- the unit `u` belongs to a crossed letter -/
def Qx (p : Equiv.Perm ℤ) (c u : ℤ) : Prop := ∃ m e, (m - c) % 3 = 0 ∧ Cr p m ∧ (e = 1 ∨ e = -1) ∧ u = m + 2 * e

theorem Cr.up {m e : ℤ} (h : Cr p m) (he : e = 1 ∨ e = -1) : p (m - e) = m + 2 * e := by
  rcases he with rfl | rfl
  · exact h.2
  · rw [sub_neg_eq_add, h.1]; ring

/-- all letters of `V` outside the class `c` are units -/
def AllU (H : ℤ) (p : Equiv.Perm ℤ) (V : ℤ → Prop) (c : ℤ) : Prop := ∀ u, V u → (u - c) % 3 ≠ 0 → Q1 H p c u ∨ Q2 H p c u ∨ Qx p c u

/-- **Step 2** for crossed letters -/
theorem w2 (hU : AllU H p V c) {m : ℤ} (hm : Nz H p V 1 m) (hc : (m - c) % 3 = 0) (hx : Cr p m) (hi : p m / H = m / H) : (p m - c) % 3 = 0 := by
  by_contra h
  rcases hU _ (hm.go (stepP p m) hi) h with ⟨m', a1, a2, a3, a4⟩ | ⟨m', e, a1, a2, a3, a4, a5, a6⟩ | ⟨m', e, a1, a2, a3, a4⟩
  · rw [p.injective a4] at a2; exact a2 hx
  · have := p.injective a6; have := a4.2.2; rcases a3 with rfl | rfl <;> omega
  · rw [← a2.up a3] at a4; have := p.injective a4; rcases a3 with rfl | rfl <;> omega

/-- **Step 3** -/
theorem w3 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {m : ℤ} (hm : Nz H p V 5 m) (hc : (m - c) % 3 = 0) (hx : ¬ Cr p m)
    {e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m (p m) e) {e' : ℤ} (he' : e' = 1 ∨ e' = -1) (h' : Kn H m (p (p m + e)) e') :
    p m ≠ m - 2 * e ∧ p (p (p m + e) + e') = p m + 2 * e := by
  obtain ⟨h1, h2⟩ := v3 hZ hH (hm.le (by omega)) hc hx he h he' h'
  apply h2
  by_contra h3
  have hq := hm.go (stepP p m) h.1
  have hri := hZ.nb hH hq.self (d := e) (by omega) (by omega)
  have hr := hq.go (Ball.near _ he) hri
  have hq2 := hr.go (stepP p _) (h'.1.trans (hri.trans h.1).symm)
  have hr2i := hZ.nb hH hq2.self (d := e') (by omega) (by omega)
  have hr2 := hq2.go (Ball.near _ he') hr2i
  have hT := hr2.go (stepP p _) (h1.trans (hr2i.trans h'.1).symm)
  obtain ⟨-, b1, b2⟩ := h
  obtain ⟨-, b3, b4⟩ := h'
  rcases hU _ hT h3 with ⟨m', a1, a2, a3, a4⟩ | ⟨m', e₁, a1, a2, a3, a4, a5, a6⟩ | ⟨m', e₁, a1, a2, a3, a4⟩
  · have := p.injective a4; rcases he' with rfl | rfl <;> omega
  · have a7 := p.injective a6
    have a8 := a4.2.2
    have a9 : p (p m + e) = p m' := by rcases he' with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    have := p.injective a9; rcases he with rfl | rfl <;> omega
  · rw [← a2.up a3] at a4
    have a7 := p.injective a4
    have a8 : p (p m + e) = m' + 2 * -e₁ := by rcases he' with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    rw [← a2.up (e := -e₁) (by omega)] at a8
    have a9 := p.injective a8
    have a10 : p m = m' + 2 * e₁ := by rcases he with rfl | rfl <;> rcases a3 with rfl | rfl <;> omega
    rw [← a2.up a3] at a10
    have := p.injective a10; rcases a3 with rfl | rfl <;> omega

/-- **Step 3**: `q₁` is never `m ± 2` -/
theorem w3' (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {m : ℤ} (hm : Nz H p V 5 m) (hc : (m - c) % 3 = 0) (hx : ¬ Cr p m)
    {e : ℤ} (he : e = 1 ∨ e = -1) (h : Kn H m (p m) e) : p m ≠ m - 2 * e := by
  rcases v2 hZ hH (hm.le (by omega)) hc hx he h with ⟨e', he', h'⟩ | h'
  · exact (w3 hZ hH hU hm hc hx he h he' h').1
  · exact h'.1

/-- **Step 4**: not both letters of a domino are a `q₁` -/
theorem w4 (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) {l : ℤ} (hl : Nz H p V 7 l) {e : ℤ} (he : e = 1 ∨ e = -1)
    (h1 : (l - c - e) % 3 = 0) (h2 : Q1 H p c l) (h3 : Q1 H p c (l + e)) : False := by
  have hi := hZ.nb hH hl.self (d := e) (by omega) (by omega)
  have hl' := hl.go (Ball.near _ he) hi
  have main : ∀ l, Nz H p V 6 l → Nz H p V 6 (l + 1) → (l + 1) / H = l / H → (l - c - 1) % 3 = 0 → Q1 H p c l → Q1 H p c (l + 1) → False := by
    rintro l hl hl' hi h1 ⟨m, a1, a2, a3, a4⟩ ⟨m', b1, b2, b3, b4⟩
    have hm := hl.go (stepB a4) a3
    have hm' := hl'.go (stepB b4) b3
    obtain ⟨e₁, he₁, k1⟩ := v1 hZ hm.self a1 a2
    obtain ⟨e₂, he₂, k2⟩ := v1 hZ hm'.self b1 b2
    have n1 := w3' hZ hH hU hm a1 a2 he₁ k1
    have n2 := w3' hZ hH hU hm' b1 b2 he₂ k2
    obtain ⟨-, k3, k4⟩ := k1
    obtain ⟨-, k5, k6⟩ := k2
    rw [a4] at n1 k3 k4
    rw [b4] at n2 k5 k6
    refine hZ.bad2 m' m hm'.self hm.self b1 a1 (by rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> omega) (hZ.rules.dg m' (l - 1) m (hZ.clean _ hm'.self) (hZ.clean _ hm.self) b2 a2
      ((cast_eq _ _).2 (by omega)) ((cast_eq _ _).2 (by omega)) ?_ ?_ (by rw [b3, hi, a3]) (by rw [b4]; ring) (by rw [a4]; ring))
    · rcases he₂ with rfl | rfl <;> omega
    · rcases he₁ with rfl | rfl <;> omega
  rcases he with rfl | rfl
  · exact main l (hl.le (by omega)) hl' hi h1 h2 h3
  · have e0 : l + -1 + 1 = l := by ring
    rw [← e0] at h2 hl
    replace hi : (l + -1) / H = (l + -1 + 1) / H := by rw [hi, e0]
    exact main (l + -1) hl' (hl.le (by omega)) hi.symm (by omega) h3 h2
end
end Pancake.Three
