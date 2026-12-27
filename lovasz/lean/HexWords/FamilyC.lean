import HexWords.FamilyMain
import HexWords.FamilyCModel
import TheoremD.Switching

/-! Theorem C: Hamilton cycles in the family of order `144 n²` for odd `n` and
`p² - pq + q²` prime to `n`. -/

namespace HexWords.Family.C

open Equiv TheoremD

universe u

/-- `s` and `t` are neighbours in the hexagon `1, a, ab, aba, ba, b`: multiplication by `a`, `b`. -/
def ia : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
def ib : Fin 6 → Fin 6 := ![5, 2, 1, 4, 3, 0]

/-- The letter left out at the corner `i`, if the hexagon is entered and left at `s` and `t`. -/
def cl (s t i : Fin 6) : Fin 3 := if i = s ∨ i = t then (if ia s = t then 0 else 1) else 2

lemma cl_ab : ∀ s t i, (ia s = t ∨ ib s = t) →
    (cl s t (ia i) = 0 ↔ cl s t i = 0) ∧ (cl s t (ib i) = 1 ↔ cl s t i = 1) := by decide

lemma cl_c : ∀ s t i, cl s t i = 2 ↔ ¬ (i = s ∨ i = t) := by decide

lemma cl_around : ∀ s t i, (ia s = t ∨ ib s = t) →
    (cl s t i = 0 → cl s t i ≠ 1 ∧ cl s t (ib i) ≠ 0 ∧ cl s t (ia (ib i)) ≠ 1 ∧
      cl s t (ib (ia (ib i))) ≠ 0 ∧ cl s t (ia (ib (ia (ib i)))) ≠ 1 ∧
      ib (ia (ib (ia (ib i)))) = ia i) ∧
    (cl s t i = 1 → cl s t i ≠ 0 ∧ cl s t (ia i) ≠ 1 ∧ cl s t (ib (ia i)) ≠ 0 ∧
      cl s t (ia (ib (ia i))) ≠ 1 ∧ cl s t (ib (ia (ib (ia i)))) ≠ 0 ∧
      ia (ib (ia (ib (ia i)))) = ib i) := by decide

/-- Hamilton cycles from two matchings of the hexagons. `κ g` is the hexagon of `g` and its
corner, `st x i` is the hexagon behind the corner `i` of `x`, and the cycle uses the corners
`l₁ x`, `l₂ x` of `x`. -/
theorem ham_of_matchings {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (I : Invs a b c) {X : Type*} (κ : G → X × Fin 6) (inj : Function.Injective κ)
    (st : X → Fin 6 → X) (invol : ∀ x i, st (st x i) i = x)
    (ka : ∀ g, κ (g * a) = ((κ g).1, ia (κ g).2)) (kb : ∀ g, κ (g * b) = ((κ g).1, ib (κ g).2))
    (kc : ∀ g, κ (g * c) = (st (κ g).1 (κ g).2, (κ g).2))
    (l₁ l₂ : X → Fin 6) (adj : ∀ x, ia (l₁ x) = l₂ x ∨ ib (l₁ x) = l₂ x)
    (h₁ : ∀ x, l₁ (st x (l₁ x)) = l₁ x) (h₂ : ∀ x, l₂ (st x (l₂ x)) = l₂ x)
    (joined : ∀ {Q : Type u} (V : X → Q), (∀ x, V (st x (l₁ x)) = V x) →
      (∀ x, V (st x (l₂ x)) = V x) → ∀ x y, V x = V y) :
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, W.IsHamiltonianCycle := by
  classical
  let k : G → Fin 3 := fun g => cl (l₁ (κ g).1) (l₂ (κ g).1) (κ g).2
  let col : G → G := fun g => ![a, b, c] (k g)
  have c3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have kA : ∀ g, k (g * a) = 0 ↔ k g = 0 := fun g => by
    simp only [k, ka]; exact (cl_ab _ _ _ (adj _)).1
  have kB : ∀ g, k (g * b) = 1 ↔ k g = 1 := fun g => by
    simp only [k, kb]; exact (cl_ab _ _ _ (adj _)).2
  have hv : Valid a b c col := by
    intro g
    rcases c3 (k g) with h | h | h
    · have e : col g = a := by simp [col, h]
      exact ⟨Or.inl e, by rw [e]; simp [col, (kA g).2 h]⟩
    · have e : col g = b := by simp [col, h]
      exact ⟨Or.inr (Or.inl e), by rw [e]; simp [col, (kB g).2 h]⟩
    · have e : col g = c := by simp [col, h]
      refine ⟨Or.inr (Or.inr e), ?_⟩
      rw [e]
      have : k (g * c) = 2 := by
        simp only [k, kc]
        rw [cl_c, not_or]
        have h' := (cl_c _ _ _).1 h
        rw [not_or] at h'
        constructor
        · intro h3
          have := h₁ (st (κ g).1 (κ g).2)
          rw [← h3, invol] at this
          exact h'.1 this.symm
        · intro h3
          have := h₂ (st (κ g).1 (κ g).2)
          rw [← h3, invol] at this
          exact h'.2 this.symm
      simp [col, this]
  -- edges
  have ea : ∀ g, k g ≠ 0 → (fac a b c col).Reachable g (g * a) := fun g h => by
    refine (I.adj hv (by simp) g ?_).reachable
    rcases c3 (k g) with h' | h' | h' <;> simp [col, h'] <;>
      (first | exact h h' | exact I.ab | exact I.ac)
  have eb : ∀ g, k g ≠ 1 → (fac a b c col).Reachable g (g * b) := fun g h => by
    refine (I.adj hv (by simp) g ?_).reachable
    rcases c3 (k g) with h' | h' | h' <;> simp [col, h'] <;>
      (first | exact h h' | exact I.ab.symm | exact I.bc)
  have ec : ∀ g, k g ≠ 2 → (fac a b c col).Reachable g (g * c) := fun g h => by
    refine (I.adj hv (by simp) g ?_).reachable
    rcases c3 (k g) with h' | h' | h' <;> simp [col, h'] <;>
      (first | exact h h' | exact I.ac.symm | exact I.bc.symm)
  -- a hexagon is connected
  have ra : ∀ g, (fac a b c col).Reachable g (g * a) := fun g => by
    by_cases h : k g = 0
    · obtain ⟨-, a2, a3, a4, a5, a6⟩ := (cl_around _ _ _ (adj _)).1 h
      have e : g * b * a * b * a * b = g * a := inj (by simp only [ka, kb, a6])
      rw [← e]
      have k1 : ∀ x, (κ x).1 = (κ g).1 → k x = cl (l₁ (κ g).1) (l₂ (κ g).1) (κ x).2 :=
        fun x hx => by simp only [k, hx]
      refine ((((eb g (by rw [h]; decide)).trans (ea _ ?_)).trans (eb _ ?_)).trans
        (ea _ ?_)).trans (eb _ ?_) <;> rw [k1 _ (by simp only [ka, kb])] <;>
        simp only [ka, kb] <;> assumption
    · exact ea g h
  have rb : ∀ g, (fac a b c col).Reachable g (g * b) := fun g => by
    by_cases h : k g = 1
    · obtain ⟨-, a2, a3, a4, a5, a6⟩ := (cl_around _ _ _ (adj _)).2 h
      have e : g * a * b * a * b * a = g * b := inj (by simp only [ka, kb, a6])
      rw [← e]
      have k1 : ∀ x, (κ x).1 = (κ g).1 → k x = cl (l₁ (κ g).1) (l₂ (κ g).1) (κ x).2 :=
        fun x hx => by simp only [k, hx]
      refine ((((ea g (by rw [h]; decide)).trans (eb _ ?_)).trans (ea _ ?_)).trans
        (eb _ ?_)).trans (ea _ ?_) <;> rw [k1 _ (by simp only [ka, kb])] <;>
        simp only [ka, kb] <;> assumption
    · exact eb g h
  have corner : ∀ g i, ∃ g', κ g' = ((κ g).1, i) ∧ (fac a b c col).Reachable g g' := by
    intro g i
    have all : ∀ i j : Fin 6, i = j ∨ i = ia j ∨ i = ib j ∨ i = ia (ib j) ∨ i = ib (ia j) ∨
      i = ia (ib (ia j)) := by decide
    rcases all i (κ g).2 with h | h | h | h | h | h
    · exact ⟨g, by rw [h], .refl _⟩
    · exact ⟨g * a, by rw [h, ka], ra g⟩
    · exact ⟨g * b, by rw [h, kb], rb g⟩
    · exact ⟨g * b * a, by rw [h, ka, kb], (rb g).trans (ra _)⟩
    · exact ⟨g * a * b, by rw [h, kb, ka], (ra g).trans (rb _)⟩
    · exact ⟨g * a * b * a, by rw [h, ka, kb, ka], ((ra g).trans (rb _)).trans (ra _)⟩
  have hex : ∀ g g', (κ g).1 = (κ g').1 → (fac a b c col).Reachable g g' := by
    intro g g' h
    obtain ⟨g'', e, r⟩ := corner g (κ g').2
    have : g'' = g' := inj (by rw [e, h])
    rwa [this] at r
  -- the classes of the hexagons
  let V : X → Option (fac a b c col).ConnectedComponent := fun x =>
    if h : ∃ g, (κ g).1 = x then some ((fac a b c col).connectedComponentMk h.choose) else none
  have hV : ∀ g, V (κ g).1 = some ((fac a b c col).connectedComponentMk g) := fun g => by
    have h : ∃ g', (κ g').1 = (κ g).1 := ⟨g, rfl⟩
    simp only [V, dite_eq_left h, Option.some.injEq]
    exact SimpleGraph.ConnectedComponent.eq.2 (hex _ _ h.choose_spec)
  have step : ∀ g i, (i = l₁ (κ g).1 ∨ i = l₂ (κ g).1) → V (st (κ g).1 i) = V (κ g).1 := by
    intro g i hi
    obtain ⟨g', e, r⟩ := corner g i
    have e' : κ (g' * c) = (st (κ g).1 i, i) := by rw [kc, e]
    have : V (st (κ g).1 i) = V (κ (g' * c)).1 := by rw [e']
    rw [this, hV, hV]
    refine congrArg some (SimpleGraph.ConnectedComponent.eq.2 ?_)
    refine (r.trans (ec g' ?_)).symm
    simp only [k, e]
    exact fun h => (cl_c _ _ _).1 h hi
  have sym : ∀ (l : X → Fin 6), (∀ x, l (st x (l x)) = l x) → (∀ x, l x = l₁ x ∨ l x = l₂ x) →
      ∀ x, V (st x (l x)) = V x := by
    intro l hl hl' x
    by_cases h : ∃ g, (κ g).1 = x
    · obtain ⟨g, rfl⟩ := h
      exact step g _ (hl' _)
    · by_cases h' : ∃ g, (κ g).1 = st x (l x)
      · obtain ⟨g, hg⟩ := h'
        have := step g (l x) (by rw [hg]; have := hl' (st x (l x)); rwa [hl] at this)
        rw [hg, invol] at this
        exact this.symm
      · simp only [V, dif_neg h, dif_neg h']
  have all := joined V (sym l₁ h₁ fun _ => Or.inl rfl) (sym l₂ h₂ fun _ => Or.inr rfl)
  refine I.hamiltonian hv fun g => ?_
  have := all (κ 1).1 (κ g).1
  rw [hV, hV, Option.some.injEq] at this
  exact SimpleGraph.ConnectedComponent.eq.1 this

/-! ### The hexagons of the family -/

/-- Vectors whose two entries are integer combinations of `p` and `q`. -/
abbrev V4 := ℤ × ℤ × ℤ × ℤ

/-- The code of a permutation in the tables below. -/
def code (σ : Perm (Fin 4)) : ℕ := 16 * (σ 0).val + 4 * (σ 1).val + (σ 2).val

/-- The first matching, the second matching, and the first matching after a switch. -/
def m1 (σ : Perm (Fin 4)) : Fin 6 := List.getD [
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 2, 0, 0, 0, 0, 4, 0, 0, 2, 4, 0,
    4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 4, 0, 4, 0, 4, 0, 4, 2, 0, 0,
    0, 0, 0, 0] (code σ) 0
def m2 (σ : Perm (Fin 4)) : Fin 6 := List.getD [
    0, 0, 0, 0, 0, 0, 1, 3, 0, 5, 0, 5, 0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 0, 0, 3, 0, 0, 1, 5, 0,
    5, 0, 0, 5, 0, 5, 1, 0, 0, 3, 0, 0, 0, 0, 1, 3, 0, 0, 0, 1, 3, 0, 5, 0, 5, 0, 3, 1, 0, 0,
    0, 0, 0, 0] (code σ) 0
def al (σ : Perm (Fin 4)) : Fin 6 := List.getD [
    0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0,
    0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 2, 2, 0, 0,
    0, 0, 0, 0] (code σ) 0

/-- The place of a hexagon inside its gadget. -/
def sh (σ : Perm (Fin 4)) : V4 :=
  if code σ ∈ [13, 39] then (2, 0, 2, 2)
  else if code σ ∈ [18, 56] then (-2, -2, 0, -2)
  else if code σ ∈ [27, 30, 49, 52] then (0, -2, 2, 0)
  else 0

/-- The hexagons at which the cycles arrive at a gadget, and those behind it. -/
def ar : Fin 6 → V4 × Perm (Fin 4) := ![
  (0, 1),
  ((0, -2, 2, 0), swap 0 1 * swap 1 3),
  ((2, 0, 2, 2), swap 1 2 * swap 0 1 * swap 1 3 * swap 1 2),
  (0, swap 1 2 * swap 0 1 * swap 1 2 * swap 1 3),
  ((0, -2, 2, 0), swap 1 2 * swap 1 3 * swap 0 1 * swap 1 2),
  ((2, 0, 2, 2), swap 1 2 * swap 1 3)]
def be : Fin 6 → V4 × Perm (Fin 4) := ![
  (0, swap 1 2),
  ((-2, -2, 0, -2), swap 0 1),
  ((0, -2, 2, 0), swap 0 1 * swap 1 3 * swap 1 2),
  (0, swap 1 3 * swap 1 2 * swap 0 1),
  ((-2, -2, 0, -2), swap 1 3 * swap 0 1 * swap 1 2),
  ((0, -2, 2, 0), swap 1 2 * swap 1 3 * swap 0 1)]

/-- The hexagon behind a corner: translation part and permutation. -/
def KT : Fin 6 → V4 :=
  ![0, (-2, 0, 0, 0), (-2, -2, 0, -2), (-2, -2, -2, -2), (-2, 0, -2, -2), (0, 0, 0, -2)]
def tau : Fin 6 → Perm (Fin 4) :=
  ![swap 1 2, swap 1 3, swap 0 1, swap 1 2, swap 1 3, swap 0 1]

/-- The step `c` at the corner `i`, for symbolic translation parts. -/
def st4 (x : V4 × Perm (Fin 4)) (i : Fin 6) : V4 × Perm (Fin 4) :=
  (if Perm.sign x.2 = 1 then x.1 + KT i else x.1 - KT i, x.2 * tau i)

/-- The step along a line in the direction `h`. -/
def dT : Fin 6 → V4 :=
  ![(2, 0, 0, 2), (-2, 2, -2, 0), (0, -2, 2, -2), (2, 0, 0, 2), (-2, 2, -2, 0), (0, -2, 2, -2)]

lemma sign_tau : ∀ i, Perm.sign (tau i) = -1 := by decide
lemma tau_tau : ∀ i, tau i * tau i = 1 := by decide

lemma m1_adj : ∀ σ, ia (m1 σ) = m2 σ ∨ ib (m1 σ) = m2 σ := by decide +kernel
lemma al_adj : ∀ σ, ia (al σ) = m2 σ ∨ ib (al σ) = m2 σ := by decide +kernel
lemma m1_inv : ∀ σ, m1 (σ * tau (m1 σ)) = m1 σ := by decide +kernel
lemma m2_inv : ∀ σ, m2 (σ * tau (m2 σ)) = m2 σ := by decide +kernel
lemma al_inv : ∀ σ, al (σ * tau (al σ)) = al σ := by decide +kernel
lemma sh_m1 : ∀ σ, sh (st4 (sh σ, σ) (m1 σ)).2 = (st4 (sh σ, σ) (m1 σ)).1 ∨
    al σ = m1 σ ∧ al (σ * tau (m1 σ)) = m1 (σ * tau (m1 σ)) := by decide +kernel
lemma sh_al : ∀ σ, sh (st4 (sh σ, σ) (al σ)).2 = (st4 (sh σ, σ) (al σ)).1 ∨
    al σ = m1 σ ∧ al (σ * tau (m1 σ)) = m1 (σ * tau (m1 σ)) := by decide +kernel

/-- Between two gadgets on a line there are two more hexagons. -/
lemma between : ∀ h, al (st4 (be h) (m2 (be h).2)).2 = m1 (st4 (be h) (m2 (be h).2)).2 ∧
    st4 (st4 (st4 (be h) (m2 (be h).2)) (m1 (st4 (be h) (m2 (be h).2)).2))
      (m2 (st4 (st4 (be h) (m2 (be h).2)) (m1 (st4 (be h) (m2 (be h).2)).2)).2) =
        ((ar (h + 3)).1 + dT h, (ar (h + 3)).2) := by decide +kernel

lemma ar_m1 : ∀ h, st4 (ar h) (m1 (ar h).2) = be h ∧ sh (ar h).2 = (ar h).1 := by decide +kernel
lemma ar_al : ∀ h, st4 (ar h) (al (ar h).2) = be (h + 1) := by decide +kernel

lemma places : ∀ σ, ∃ h, σ = (be h).2 ∨ σ = (ar (h + 3)).2 ∨
    σ = (st4 (be h) (m2 (be h).2)).2 ∨
    σ = (st4 (st4 (be h) (m2 (be h).2)) (m1 (st4 (be h) (m2 (be h).2)).2)).2 := by decide +kernel

variable {n : ℕ} (p q : ZMod n)

/-- The value of a symbolic vector. -/
def ev : V4 →+ ZMod n × ZMod n where
  toFun u := (u.1 * p + u.2.1 * q, u.2.2.1 * p + u.2.2.2 * q)
  map_zero' := by simp
  map_add' u v := by ext <;> simp <;> ring

/-- The step `c` at the corner `i`. -/
def st (x : (ZMod n × ZMod n) × Perm (Fin 4)) (i : Fin 6) : (ZMod n × ZMod n) × Perm (Fin 4) :=
  (if Perm.sign x.2 = 1 then x.1 + ev p q (KT i) else x.1 - ev p q (KT i), x.2 * tau i)

/-- A symbolic hexagon moved by `t`. -/
def re (t : ZMod n × ZMod n) (y : V4 × Perm (Fin 4)) : (ZMod n × ZMod n) × Perm (Fin 4) :=
  (t + ev p q y.1, y.2)

lemma st_re (t : ZMod n × ZMod n) (y) (i) : st p q (re p q t y) i = re p q t (st4 y i) := by
  unfold st re st4
  by_cases h : Perm.sign y.2 = 1
  · simp [h, add_assoc]
  · simp [h, add_sub_assoc]

lemma st_st (x) (i) : st p q (st p q x i) i = x := by
  obtain ⟨t, σ⟩ := x
  have h1 := sign_tau i
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;>
    simp [st, h, h1, mul_assoc, tau_tau]

/-- Coordinates on the lattice: `v` stands for `v₁ d₀ + v₂ d₁`. -/
def lin : ZMod n × ZMod n →+ ZMod n × ZMod n where
  toFun v := (v.1 * (2 * p) + v.2 * (-2 * p + 2 * q), v.1 * (2 * q) + v.2 * (-2 * p))
  map_zero' := by simp
  map_add' u v := by ext <;> simp <;> ring

lemma lin_d (h : Fin 6) : lin p q (d n h) = ev p q (dT h) := by
  fin_cases h <;> ext <;> simp [lin, d, ev, dT] <;> ring

lemma lin_bij (hn : Odd n) (hu : IsUnit (p ^ 2 - p * q + q ^ 2)) :
    Function.Bijective (lin p q) := by
  have two : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hn)
  obtain ⟨u, hu⟩ := (two.mul two).mul hu
  have e : (u : ZMod n) * (u⁻¹ : (ZMod n)ˣ) = 1 := Units.mul_inv u
  rw [hu] at e
  set r := ((u⁻¹ : (ZMod n)ˣ) : ZMod n)
  refine Function.bijective_iff_has_inverse.2 ⟨fun t =>
    (r * (2 * p * t.1 + (-2 * p + 2 * q) * t.2), r * (2 * q * t.1 - 2 * p * t.2)), ?_, ?_⟩
  · intro v
    ext <;> simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    · linear_combination v.1 * e
    · linear_combination v.2 * e
  · intro t
    ext <;> simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    · linear_combination t.1 * e
    · linear_combination t.2 * e

open Classical in
/-- The first corner of a hexagon: the gadgets at the points of `S` are switched. -/
noncomputable def l1 (k : ℕ) (x : (ZMod n × ZMod n) × Perm (Fin 4)) : Fin 6 :=
  if x.1 - ev p q (sh x.2) ∈ lin p q '' S n k then al x.2 else m1 x.2

lemma l1_adj (k : ℕ) (x) : ia (l1 p q k x) = m2 x.2 ∨ ib (l1 p q k x) = m2 x.2 := by
  unfold l1; split_ifs
  exacts [al_adj _, m1_adj _]

lemma place (x : (ZMod n × ZMod n) × Perm (Fin 4)) :
    x = re p q (x.1 - ev p q (sh x.2)) (sh x.2, x.2) := by
  ext <;> simp [re]

lemma l1_inv (k : ℕ) (x) : l1 p q k (st p q x (l1 p q k x)) = l1 p q k x := by
  have b : ∀ i, sh (st4 (sh x.2, x.2) i).2 = (st4 (sh x.2, x.2) i).1 →
      (st p q x i).1 - ev p q (sh (st p q x i).2) = x.1 - ev p q (sh x.2) := by
    intro i h
    have e := st_re p q (x.1 - ev p q (sh x.2)) (sh x.2, x.2) i
    rw [← place] at e
    rw [e]
    simp only [re]; rw [h]; simp
  by_cases h : x.1 - ev p q (sh x.2) ∈ lin p q '' S n k
  · have e : l1 p q k x = al x.2 := by simp only [l1, ite_eq_left h]
    rw [e]
    rcases sh_al x.2 with h1 | ⟨h1, h2⟩
    · unfold l1
      rw [b _ h1, ite_eq_left h]
      exact al_inv x.2
    · unfold l1
      have : (st p q x (al x.2)).2 = x.2 * tau (m1 x.2) := by rw [h1]; rfl
      rw [this, h2, ite_self, m1_inv, h1]
  · have e : l1 p q k x = m1 x.2 := by simp only [l1, ite_eq_right h]
    rw [e]
    rcases sh_m1 x.2 with h1 | ⟨h1, h2⟩
    · unfold l1
      rw [b _ h1, ite_eq_right h]
      exact m1_inv x.2
    · unfold l1
      have : (st p q x (m1 x.2)).2 = x.2 * tau (m1 x.2) := rfl
      rw [this, h2, ite_self, m1_inv]

/-- All hexagons are joined. -/
lemma hex_joined {k : ℕ} (hk : n = 2 * k + 1) (hk1 : 1 ≤ k)
    (hu : IsUnit (p ^ 2 - p * q + q ^ 2)) {Q : Type*}
    (V : (ZMod n × ZMod n) × Perm (Fin 4) → Q) (h1 : ∀ x, V (st p q x (l1 p q k x)) = V x)
    (h2 : ∀ x, V (st p q x (m2 x.2)) = V x) (x y) : V x = V y := by
  have bij := lin_bij p q ⟨k, hk⟩ hu
  have ev2 : ∀ t y, V (re p q t (st4 y (m2 y.2))) = V (re p q t y) := fun t y => by
    rw [← st_re]; exact h2 _
  have ev1 : ∀ t y, al y.2 = m1 y.2 → V (re p q t (st4 y (m1 y.2))) = V (re p q t y) :=
    fun t y h => by
      rw [← st_re, ← h1 (re p q t y)]
      congr 2
      unfold l1; simp only [re, h]; exact (ite_self _).symm
  let U : Fin 6 → ZMod n × ZMod n → Q := fun h v => V (re p q (lin p q v) (be h))
  -- the four hexagons between two gadgets
  have w1 : ∀ h v, V (re p q (lin p q v) (st4 (be h) (m2 (be h).2))) = U h v := fun h v =>
    ev2 _ _
  have w2 : ∀ h v, V (re p q (lin p q v) (st4 (st4 (be h) (m2 (be h).2))
      (m1 (st4 (be h) (m2 (be h).2)).2))) = U h v := fun h v =>
    (ev1 _ _ (between h).1).trans (w1 h v)
  have w3 : ∀ h v, V (re p q (lin p q (v + d n h)) (ar (h + 3))) = U h v := fun h v => by
    rw [← w2, ← ev2 _ (st4 (st4 (be h) _) _), (between h).2, map_add, lin_d]
    congr 1; ext <;> simp [re, add_assoc, add_comm, add_left_comm]
  have w3' : ∀ h v, U (h + 3) (v - d n h) = V (re p q (lin p q v) (ar h)) := fun h v => by
    rw [← w3, d3, f33, sub_add_cancel]
  have F : Flow (S n k) U := by
    constructor
    · intro h v hv
      rw [w3', ← h1]
      have : l1 p q k (re p q (lin p q v) (ar h)) = m1 (ar h).2 := by
        unfold l1
        rw [ite_eq_right]; · rfl
        simp only [re, (ar_m1 h).2, add_sub_cancel_right]
        rintro ⟨v', hv', e⟩
        exact hv (bij.1 e ▸ hv')
      rw [this, st_re, (ar_m1 h).1]
    · intro h v hv
      rw [w3', ← h1]
      have : l1 p q k (re p q (lin p q v) (ar h)) = al (ar h).2 := by
        unfold l1
        rw [ite_eq_left]; · rfl
        simp only [re, (ar_m1 h).2, add_sub_cancel_right]
        exact ⟨v, hv, rfl⟩
      rw [this, st_re, ar_al h]
  have all : ∀ x, V x = U 0 0 := by
    rintro ⟨t, σ⟩
    have sol : ∀ s : V4, ∃ v, t = lin p q v + ev p q s := fun s => by
      obtain ⟨v, hv⟩ := bij.2 (t - ev p q s)
      exact ⟨v, by rw [hv]; simp⟩
    obtain ⟨h, e | e | e | e⟩ := places σ <;> subst e
    · obtain ⟨v, rfl⟩ := sol (be h).1
      exact joined hk hk1 F h v
    · obtain ⟨v, rfl⟩ := sol (ar (h + 3)).1
      have := w3 h (v - d n h)
      rw [sub_add_cancel] at this
      exact this.trans (joined hk hk1 F h _)
    · obtain ⟨v, rfl⟩ := sol (st4 (be h) (m2 (be h).2)).1
      exact (w1 h v).trans (joined hk hk1 F h v)
    · obtain ⟨v, rfl⟩ := sol (st4 (st4 (be h) (m2 (be h).2))
        (m1 (st4 (be h) (m2 (be h).2)).2)).1
      exact (w2 h v).trans (joined hk hk1 F h v)
  rw [all x, all y]

/-! ### The group -/

/-- The reflection `s_α` followed by a translation by `-p α`, and `(3 4)`. -/
def Ap : H n :=
  (Function.Involutive.toPerm (fun v => (-v.1 + v.2 - p, v.2)) (fun v => by ext <;> simp <;> ring),
    swap 2 3)

/-- The reflection `s_β` followed by a translation by `-q β`, and `(1 3)`. -/
def Bq : H n :=
  (Function.Involutive.toPerm (fun v => (v.1, v.1 - v.2 - q)) (fun v => by ext <;> simp <;> ring),
    swap 0 2)

/-- The point reflection in `0`, and `(2 3)`. -/
def C0 (n : ℕ) : H n := C 0

@[simp] lemma Ap_apply (v : ZMod n × ZMod n) : (Ap p).1 v = (-v.1 + v.2 - p, v.2) := rfl
@[simp] lemma Bq_apply (v : ZMod n × ZMod n) : (Bq q).1 v = (v.1, v.1 - v.2 - q) := rfl
@[simp] lemma C0_apply (v : ZMod n × ZMod n) : (C0 n).1 v = -v := by simp [C0]
@[simp] lemma Ap_snd : (Ap p).2 = swap 2 3 := rfl
@[simp] lemma Bq_snd : (Bq q).2 = swap 0 2 := rfl
@[simp] lemma C0_snd : (C0 n).2 = swap 1 2 := rfl

/-- The corners `1, a, ab, aba, ba, b` of a hexagon. -/
def E : Fin 6 → H n :=
  ![1, Ap p, Ap p * Bq q, Ap p * Bq q * Ap p, Bq q * Ap p, Bq q]

lemma E_a (i : Fin 6) : E p q i * Ap p = E p q (ia i) := by
  fin_cases i <;> refine Prod.ext (Equiv.ext fun v => ?_) ?_ <;>
    first
      | (simp only [E, ia, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Prod.snd_mul, Prod.snd_one, Ap_snd, Bq_snd]; decide)
      | (ext <;> simp [E, ia] <;> ring)

lemma E_b (i : Fin 6) : E p q i * Bq q = E p q (ib i) := by
  fin_cases i <;> refine Prod.ext (Equiv.ext fun v => ?_) ?_ <;>
    first
      | (simp only [E, ib, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Prod.snd_mul, Prod.snd_one, Ap_snd, Bq_snd]; decide)
      | (ext <;> simp [E, ib] <;> ring)

lemma E_c (i : Fin 6) : E p q i * C0 n = nf (ev p q (KT i)) (tau i) * E p q i := by
  refine Prod.ext (Equiv.ext fun v => ?_) ?_
  · rw [Prod.fst_mul, Prod.fst_mul, Perm.mul_apply, Perm.mul_apply, nf_odd _ _ (sign_tau i)]
    fin_cases i <;> ext <;> simp [E, ev, KT] <;> ring
  · fin_cases i <;> simp only [E, tau, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      Prod.snd_mul, Prod.snd_one, Ap_snd, Bq_snd, C0_snd, nf_snd] <;> decide

lemma nf_st (x : (ZMod n × ZMod n) × Perm (Fin 4)) (i : Fin 6) :
    nf x.1 x.2 * nf (ev p q (KT i)) (tau i) = nf (st p q x i).1 (st p q x i).2 := by
  rcases Int.units_eq_one_or (Perm.sign x.2) with h | h
  · rw [nf_mul_even _ _ h]; simp [st, h]
  · rw [nf_mul_odd _ _ h]; simp [st, h]

lemma nf_diff (t u v : ZMod n × ZMod n) (σ : Perm (Fin 4)) :
    (nf t σ).1 u - (nf t σ).1 v = if Perm.sign σ = 1 then u - v else -(u - v) := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h
  · rw [nf_even _ _ h, nf_even _ _ h, ite_eq_left h]; abel
  · rw [nf_odd _ _ h, nf_odd _ _ h, ite_eq_right (by rw [h]; decide)]; abel

lemma form_inj (hn : 2 < n) {x x' : (ZMod n × ZMod n) × Perm (Fin 4)} {i j : Fin 6}
    (h : nf x.1 x.2 * E p q i = nf x'.1 x'.2 * E p q j) : x = x' ∧ i = j := by
  have : Fact (1 < n) := ⟨by omega⟩
  have two : (2 : ZMod n) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have n1 : (1 : ZMod n) ≠ -1 := fun h => two (by linear_combination h)
  have n2 : (-1 : ZMod n) ≠ 1 := n1.symm
  have ev : ∀ v, (nf x.1 x.2).1 ((E p q i).1 v) - (nf x.1 x.2).1 ((E p q i).1 0) =
      (nf x'.1 x'.2).1 ((E p q j).1 v) - (nf x'.1 x'.2).1 ((E p q j).1 0) := fun v => by
    have := fun v => congrArg (fun y : H n => y.1 v) h
    simp only [Prod.fst_mul, Perm.mul_apply] at this
    rw [this v, this 0]
  have L : ∃ L : Fin 6 → ZMod n × ZMod n → ZMod n × ZMod n,
      L = ![fun v => v, fun v => (-v.1 + v.2, v.2), fun v => (-v.2, v.1 - v.2),
        fun v => (-v.2, -v.1), fun v => (-v.1 + v.2, -v.1), fun v => (v.1, v.1 - v.2)] ∧
      ∀ i v, (E p q i).1 v - (E p q i).1 0 = L i v := ⟨_, rfl, fun i v => by
        fin_cases i <;> ext <;> simp [E] <;> ring⟩
  obtain ⟨L, hL, hE⟩ := L
  have hij : i = j := by
    have e1 := ev (1, 0)
    have e2 := ev (0, 1)
    simp only [nf_diff, hE] at e1 e2
    clear ev hE h
    subst hL
    split_ifs at e1 e2 <;>
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [n1, n2] at e1 e2)
  subst hij
  have := nf_inj (mul_right_cancel h)
  exact ⟨Prod.ext this.1 this.2, rfl⟩

/-- `a`, `b`, `c` in `G` stand for the three maps with the constants `p` and `q`. -/
structure RepC (p q : ZMod n) {G : Type*} [Group G] (a b c : G) where
  φ : G →* H n
  inj : Function.Injective φ
  ha : φ a = Ap p
  hb : φ b = Bq q
  hc : φ c = C0 n
  gen : Subgroup.closure {a, b, c} = ⊤

lemma sq_Ap : Ap p * Ap p = 1 := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by
    simp only [Prod.snd_mul, Prod.snd_one, Ap_snd]; decide)
  ext <;> simp <;> ring
lemma sq_Bq : Bq q * Bq q = 1 := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by
    simp only [Prod.snd_mul, Prod.snd_one, Bq_snd]; decide)
  ext <;> simp <;> ring

namespace RepC
variable {p q : ZMod n} {G : Type u} [Group G] {a b c : G} (D : RepC p q a b c)
include D

lemma invs : Invs a b c := by
  have a2 : a * a = 1 := D.inj (by rw [map_mul, D.ha, sq_Ap, map_one])
  have b2 : b * b = 1 := D.inj (by rw [map_mul, D.hb, sq_Bq, map_one])
  have c2 : c * c = 1 := D.inj (by rw [map_mul, D.hc, C0, sq_C, map_one])
  have ne : ∀ {x y : G}, (D.φ x).2 ≠ (D.φ y).2 → x ≠ y := by rintro x y h rfl; exact h rfl
  refine ⟨a2, b2, c2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ne ?_ <;>
    simp only [D.ha, D.hb, D.hc, Ap_snd, Bq_snd, C0_snd, map_one, Prod.snd_one] <;> decide

/-- Every element has a hexagon and a corner. -/
lemma coords (hn : 2 < n) : ∃ κ : G → ((ZMod n × ZMod n) × Perm (Fin 4)) × Fin 6,
    Function.Injective κ ∧ (∀ g, κ (g * a) = ((κ g).1, ia (κ g).2)) ∧
    (∀ g, κ (g * b) = ((κ g).1, ib (κ g).2)) ∧
    ∀ g, κ (g * c) = (st p q (κ g).1 (κ g).2, (κ g).2) := by
  have I := D.invs
  let P : G → (((ZMod n × ZMod n) × Perm (Fin 4)) × Fin 6) → Prop := fun g y =>
    D.φ g = nf y.1.1 y.1.2 * E p q y.2
  have Pa : ∀ g y, P g y → P (g * a) (y.1, ia y.2) := fun g y h => by
    simp only [P] at h ⊢; rw [map_mul, h, D.ha, mul_assoc, E_a]
  have Pb : ∀ g y, P g y → P (g * b) (y.1, ib y.2) := fun g y h => by
    simp only [P] at h ⊢; rw [map_mul, h, D.hb, mul_assoc, E_b]
  have Pc : ∀ g y, P g y → P (g * c) (st p q y.1 y.2, y.2) := fun g y h => by
    simp only [P] at h ⊢; rw [map_mul, h, D.hc, mul_assoc, E_c, ← mul_assoc, nf_st]
  have ex : ∀ g, ∃ y, P g y := by
    intro g
    have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [D.gen]; trivial
    have stp : ∀ x y, y ∈ ({a, b, c} : Set G) → (∃ z, P x z) → ∃ z, P (x * y) z := by
      rintro x y (rfl | rfl | rfl) ⟨z, hz⟩
      exacts [⟨_, Pa _ _ hz⟩, ⟨_, Pb _ _ hz⟩, ⟨_, Pc _ _ hz⟩]
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨((0, 1), 0), by simp only [P, map_one, nf_one]; simp [E]⟩
    | mul_right x _ y hy ih => exact stp _ _ hy ih
    | mul_inv_cancel x _ y hy ih =>
      have : y⁻¹ = y := by
        rcases hy with rfl | rfl | rfl
        exacts [inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2,
          inv_eq_of_mul_eq_one_left I.c2]
      rw [this]; exact stp _ _ hy ih
  have uniq : ∀ g y y', P g y → P g y' → y = y' := fun g y y' h h' => by
    have := form_inj p q hn (h.symm.trans h')
    exact Prod.ext this.1 this.2
  choose κ hκ using ex
  refine ⟨κ, fun g g' h => D.inj ?_, fun g => uniq _ _ _ (hκ _) (Pa _ _ (hκ g)),
    fun g => uniq _ _ _ (hκ _) (Pb _ _ (hκ g)), fun g => uniq _ _ _ (hκ _) (Pc _ _ (hκ g))⟩
  have h1 := hκ g
  rw [h] at h1
  exact h1.trans (hκ g').symm

/-- **Theorem C.** For odd `n ≥ 3` and `p² - pq + q²` a unit modulo `n`, the Cayley graph has a
Hamilton cycle. -/
theorem hamilton [Fintype G] [DecidableEq G] (hn : 1 < n) (hodd : Odd n)
    (hu : IsUnit (p ^ 2 - p * q + q ^ 2)) :
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, W.IsHamiltonianCycle := by
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  obtain ⟨κ, inj, ka, kb, kc⟩ := D.coords (by omega)
  exact ham_of_matchings D.invs κ inj (st p q) (st_st p q) ka kb kc (l1 p q k) (fun x => m2 x.2)
    (l1_adj p q k) (l1_inv p q k) (fun x => m2_inv x.2)
    (fun V h1 h2 => hex_joined p q hk hk1 hu V h1 h2)

/-- Under the same conditions the group has order `144 n²`. -/
theorem card (hn : 1 < n) (hodd : Odd n) (hu : IsUnit (p ^ 2 - p * q + q ^ 2)) :
    Nat.card G = 144 * n ^ 2 := by
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨κ, inj, ka, kb, kc⟩ := D.coords (by omega)
  have corner : ∀ g i, ∃ g', κ g' = ((κ g).1, i) := by
    intro g i
    have all : ∀ i j : Fin 6, i = j ∨ i = ia j ∨ i = ib j ∨ i = ia (ib j) ∨ i = ib (ia j) ∨
      i = ia (ib (ia j)) := by decide
    rcases all i (κ g).2 with h | h | h | h | h | h
    · exact ⟨g, by rw [h]⟩
    · exact ⟨g * a, by rw [h, ka]⟩
    · exact ⟨g * b, by rw [h, kb]⟩
    · exact ⟨g * b * a, by rw [h, ka, kb]⟩
    · exact ⟨g * a * b, by rw [h, kb, ka]⟩
    · exact ⟨g * a * b * a, by rw [h, ka, kb, ka]⟩
  let V : (ZMod n × ZMod n) × Perm (Fin 4) → Prop := fun x => ∃ g, (κ g).1 = x
  have s1 : ∀ x i, V x → V (st p q x i) := by
    rintro _ i ⟨g, rfl⟩
    obtain ⟨g', e⟩ := corner g i
    exact ⟨g' * c, by rw [kc, e]⟩
  have s2 : ∀ x i, V (st p q x i) = V x := fun x i =>
    propext ⟨fun h => by simpa only [st_st] using s1 _ i h, s1 x i⟩
  have all := hex_joined p q hk hk1 hu V (fun x => s2 _ _) (fun x => s2 _ _)
  have surj : Function.Surjective κ := by
    rintro ⟨x, i⟩
    have : V x := by rw [all x (κ 1).1]; exact ⟨1, rfl⟩
    obtain ⟨g, rfl⟩ := this
    exact corner g i
  rw [Nat.card_congr (Equiv.ofBijective κ ⟨inj, surj⟩)]
  have h24 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, h24, Nat.card_zmod, Nat.card_fin]
  ring

end RepC

/-! ### The concrete groups -/

/-- The group `F(n; p, q)` for odd `n`, generated by three pairs. -/
abbrev FC (p q : ZMod n) : Subgroup (H n) := Subgroup.closure {Ap p, Bq q, C0 n}

/-- The data of `RepC` exist for every `n`, `p`, `q`. -/
def repFC (p q : ZMod n) : RepC p q
    (⟨Ap p, Subgroup.subset_closure (by simp)⟩ : FC p q)
    (⟨Bq q, Subgroup.subset_closure (by simp)⟩ : FC p q)
    (⟨C0 n, Subgroup.subset_closure (by simp)⟩ : FC p q) where
  φ := (FC p q).subtype
  inj := (FC p q).subtype_injective
  ha := rfl
  hb := rfl
  hc := rfl
  gen := by
    have : ({(⟨Ap p, Subgroup.subset_closure (by simp)⟩ : FC p q),
        (⟨Bq q, Subgroup.subset_closure (by simp)⟩ : FC p q),
        (⟨C0 n, Subgroup.subset_closure (by simp)⟩ : FC p q)} : Set (FC p q)) =
        Subtype.val ⁻¹' {Ap p, Bq q, C0 n} := by
      ext ⟨x, hx⟩; simp [Subtype.ext_iff]
    rw [this]; exact Subgroup.closure_closure_coe_preimage

/-- **Theorem C** for the concrete groups and integers `p`, `q`: the group has order `144 n²` and
its Cayley graph has a Hamilton cycle. -/
theorem hamilton_FC (n : ℕ) (hn : 1 < n) (hodd : Odd n) (p q : ℤ)
    (h : IsCoprime (p ^ 2 - p * q + q ^ 2) (n : ℤ)) [Fintype (FC (p : ZMod n) (q : ZMod n))]
    [DecidableEq (FC (p : ZMod n) (q : ZMod n))] :
    Nat.card (FC (p : ZMod n) (q : ZMod n)) = 144 * n ^ 2 ∧
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({⟨Ap p, Subgroup.subset_closure (by simp)⟩,
      ⟨Bq q, Subgroup.subset_closure (by simp)⟩, ⟨C0 n, Subgroup.subset_closure (by simp)⟩} :
      Set (FC (p : ZMod n) (q : ZMod n)))).Walk g g, W.IsHamiltonianCycle := by
  have hu : IsUnit ((p : ZMod n) ^ 2 - p * q + (q : ZMod n) ^ 2) := by
    obtain ⟨x, y, e⟩ := h
    refine IsUnit.of_mul_eq_one (x : ZMod n) ?_
    have := congrArg (Int.cast : ℤ → ZMod n) e
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, add_zero] at this
    rw [mul_comm]; exact this
  exact ⟨(repFC _ _).card hn hodd hu, (repFC _ _).hamilton hn hodd hu⟩

/-- **Theorem C** for the groups of `Family.lean`. The change of coordinates `v ↦ 2v - w` turns
the maps with the constant `w` into the maps with the constants `p = 2w₁ - w₂`, `q = 2w₂ - w₁`. -/
theorem _root_.HexWords.Family.Rep.hamilton_norm {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] {a b c : G} {w : ZMod n × ZMod n} (D : Rep n w a b c) (hn : 1 < n)
    (hodd : Odd n) (hu : IsUnit ((2 * w.1 - w.2) ^ 2 - (2 * w.1 - w.2) * (2 * w.2 - w.1) +
      (2 * w.2 - w.1) ^ 2)) :
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, W.IsHamiltonianCycle := by
  have two : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hodd)
  obtain ⟨u, hu2⟩ := two
  have e : (2 : ZMod n) * (u⁻¹ : (ZMod n)ˣ) = 1 := by rw [← hu2]; exact Units.mul_inv u
  set r := ((u⁻¹ : (ZMod n)ˣ) : ZMod n)
  let T : Perm (ZMod n × ZMod n) :=
    { toFun := fun v => (2 * v.1 - w.1, 2 * v.2 - w.2)
      invFun := fun v => (r * (v.1 + w.1), r * (v.2 + w.2))
      left_inv := fun v => by
        ext <;> simp only
        · linear_combination v.1 * e
        · linear_combination v.2 * e
      right_inv := fun v => by
        ext <;> simp only
        · linear_combination (v.1 + w.1) * e
        · linear_combination (v.2 + w.2) * e }
  have cj : ∀ (g : G) (X : H n), (∀ v, T ((D.φ g).1 v) = X.1 (T v)) → (D.φ g).2 = X.2 →
      ((MulAut.conj ((T, 1) : H n)).toMonoidHom.comp D.φ) g = X := by
    intro g X h1 h2
    have : ((T, 1) : H n) * D.φ g = X * (T, 1) :=
      Prod.ext (Equiv.ext h1) (by simpa using h2)
    change (T, 1) * D.φ g * (T, 1)⁻¹ = X
    rw [this, mul_inv_cancel_right]
  refine RepC.hamilton (p := 2 * w.1 - w.2) (q := 2 * w.2 - w.1)
    { φ := (MulAut.conj ((T, 1) : H n)).toMonoidHom.comp D.φ
      inj := (MulAut.conj ((T, 1) : H n)).injective.comp D.inj
      ha := cj _ _ (fun v => ?_) (by rw [D.ha]; rfl)
      hb := cj _ _ (fun v => ?_) (by rw [D.hb]; rfl)
      hc := cj _ _ (fun v => ?_) (by rw [D.hc]; rfl)
      gen := D.gen } hn hodd hu
  · rw [D.ha]; ext <;> simp [T] <;> ring
  · rw [D.hb]; ext <;> simp [T] <;> ring
  · rw [D.hc]; ext <;> simp [T] <;> ring

/-- The case `p = q`, for all odd `n`. -/
theorem _root_.HexWords.Family.Rep.hamilton_same {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] {a b c : G} {w : ZMod n × ZMod n} (D : Rep n w a b c) (hn : 1 < n)
    (hodd : Odd n) (hp : IsUnit (2 * w.1 - w.2)) (hpq : 2 * w.1 - w.2 = 2 * w.2 - w.1) :
    ∃ g, ∃ W : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, W.IsHamiltonianCycle := by
  refine D.hamilton_norm hn hodd ?_
  rw [← hpq]
  convert hp.pow 2 using 1; ring

end HexWords.Family.C
