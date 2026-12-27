import OddOrders.Points

/-! Points and hexagons without triangles, and closed chains of 4 hexagons
(`SHORT_CHAINS.md`, Lemma 1 and Lemma 4 (i), for 4-chains). -/

namespace ShortChains

open HardCase PathTheorem OddOrders

universe u

/-- Points `P`, lines `H`: two points are on at most one line, and there are no triangles. -/
structure Lin {P H : Type*} (I : P → H → Prop) : Prop where
  two : ∀ {p q h h'}, p ≠ q → I p h → I q h → I p h' → I q h' → h = h'
  tri : ∀ {p q r h₁ h₂ h₃}, p ≠ q → q ≠ r → r ≠ p → I p h₁ → I q h₁ → I q h₂ → I r h₂ →
    I r h₃ → I p h₃ → h₁ = h₂

/-- A closed chain `P 0, h 0, P 1, h 1, P 2, h 2, P 3, h 3`. -/
structure Ch4 {P H : Type*} (I : P → H → Prop) (p : ZMod 4 → P) (h : ZMod 4 → H) : Prop where
  inj : ∀ k l, p k = p l → k = l
  on : ∀ k, I (p k) (h k)
  on' : ∀ k, I (p (k + 1)) (h k)
  ne : ∀ k, h k ≠ h (k + 1)

lemma four (k j : ZMod 4) : j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 := by
  revert k j; decide

lemma s1 (k : ZMod 4) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 3 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 1 ≠ k + 3 ∧
    k + 2 ≠ k + 3 ∧ k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k + 3 ∧ k + 3 + 1 = k := by
  revert k; decide

section
variable {P H : Type*} {I : P → H → Prop} (T : Lin I) {p : ZMod 4 → P} {h : ZMod 4 → H}
  (C : Ch4 I p h)
include T C

omit T in
lemma Ch4.pne {k l : ZMod 4} (hkl : k ≠ l) : p k ≠ p l := fun h => hkl (C.inj _ _ h)

/-- The points of the chain on a hexagon of the chain. -/
lemma Ch4.on_iff {j k : ZMod 4} (hj : I (p j) (h k)) : j = k ∨ j = k + 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, e1, e2, e3⟩ := s1 k
  rcases four k j with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have h1 := C.on' (k + 1)
    rw [e1] at h1
    exact absurd (T.two (C.pne a4) (C.on' k) hj (C.on (k + 1)) h1) (C.ne k)
  · have h1 := C.on' (k + 3)
    rw [e3] at h1
    have h2 := C.ne (k + 3)
    rw [e3] at h2
    exact absurd (T.two (C.pne a3) (C.on _) h1 hj (C.on k)) h2

/-- A hexagon at `P_k` off the chain contains no other `P_j`. -/
lemma Ch4.off {k j : ZMod 4} {e : H} (he : I (p k) e) (h1 : e ≠ h k) (h2 : e ≠ h (k + 3))
    (hj : I (p j) e) : j = k := by
  obtain ⟨a1, a2, a3, a4, a5, a6, e1, e2, e3⟩ := s1 k
  have on3 := C.on' (k + 3)
  rw [e3] at on3
  have on1 := C.on' (k + 1)
  rw [e1] at on1
  rcases four k j with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (T.two (C.pne a1) hj he (C.on' k) (C.on k)) h1
  · exact absurd (T.tri (C.pne a1.symm) (C.pne a4) (C.pne a2) (C.on k) (C.on' k) (C.on _) on1
      hj he) (C.ne k)
  · exact absurd (T.two (C.pne a3) hj he (C.on _) on3) h2

/-- and no third point `u` of a hexagon of the chain. -/
lemma Ch4.offU {k l : ZMod 4} {e : H} {u : P} (hu : ∀ j, u ≠ p j) (he : I (p k) e) (h1 : e ≠ h k)
    (h2 : e ≠ h (k + 3)) (hue : I u e) (hul : I u (h l)) : False := by
  obtain ⟨a1, a2, a3, a4, a5, a6, e1, e2, e3⟩ := s1 k
  have on3 := C.on' (k + 3)
  rw [e3] at on3
  have on2 := C.on' (k + 2)
  rw [e2] at on2
  have n2 := C.ne (k + 2)
  rw [e2] at n2
  rcases four k l with rfl | rfl | rfl | rfl
  · exact h1 (T.two (hu _) hue he hul (C.on _))
  · exact h1 (T.tri (hu k) (C.pne a1.symm) (hu _).symm hue he (C.on k) (C.on' k) (C.on _) hul)
  · exact n2 (T.tri (C.pne a3.symm) (hu _).symm (hu k) on3 (C.on (k + 3)) on2 hul hue he).symm
  · exact h2 (T.two (hu _) hue he hul on3)

/-- The third points are different. -/
lemma Ch4.uu {k l : ZMod 4} {u : P} (hu : ∀ j, u ≠ p j) (h1 : I u (h k)) (h2 : I u (h l)) :
    k = l := by
  have key : ∀ k, I u (h k) → ¬ I u (h (k + 1)) := fun k h1 h2 =>
    C.ne k (T.two (hu (k + 1)) h1 (C.on' k) h2 (C.on _))
  have key2 : ∀ k, I u (h k) → ¬ I u (h (k + 2)) := fun k h1 h2 => by
    obtain ⟨a1, a2, a3, a4, a5, a6, e1, e2, e3⟩ := s1 k
    have on1 := C.on' (k + 1)
    rw [e1] at on1
    exact C.ne k (T.tri (hu _) (C.pne a4) (hu _).symm h1 (C.on' k) (C.on _) on1 (C.on _) h2)
  obtain ⟨-, -, -, -, -, -, -, -, e3⟩ := s1 k
  rcases four k l with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd h2 (key _ h1)
  · exact absurd h2 (key2 _ h1)
  · have := key _ h2
    rw [e3] at this
    exact absurd h1 this

/-- A point off the chain on hexagons at `P_k` and `P_j`, both off the chain. -/
lemma Ch4.bands {k j : ZMod 4} {e e' : H} {r : P} (hr : ∀ j, r ≠ p j) (he : I (p k) e)
    (h1 : e ≠ h k) (h2 : e ≠ h (k + 3)) (hre : I r e) (he' : I (p j) e') (hre' : I r e') :
    (j = k ∧ e = e') ∨ j = k + 2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, e1, e2, e3⟩ := s1 k
  have on3 := C.on' (k + 3)
  rw [e3] at on3
  rcases four k j with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, T.two (hr _) hre he hre' he'⟩
  · exact absurd (T.tri (hr k) (C.pne a1.symm) (hr _).symm hre he (C.on k) (C.on' k) he' hre') h1
  · exact Or.inr rfl
  · exact absurd (T.tri (hr k) (C.pne a3.symm) (hr _).symm hre he on3 (C.on _) he' hre') h2

/-- No band has at both ends a second band. -/
lemma Ch4.no_path {k j l : ZMod 4} {e e' e'' : H} {r s : P} (hr : ∀ j, r ≠ p j)
    (hs : ∀ j, s ≠ p j) (hrs : r ≠ s) (he : I (p k) e) (h1 : e ≠ h k) (h2 : e ≠ h (k + 3))
    (hre : I r e) (hse : I s e) (he' : I (p j) e') (hre' : I r e') (hn' : e' ≠ e)
    (he'' : I (p l) e'') (hse'' : I s e'') (hn'' : e'' ≠ e) : False := by
  rcases C.bands T hr he h1 h2 hre he' hre' with ⟨-, h3⟩ | rfl
  · exact hn' h3.symm
  rcases C.bands T hs he h1 h2 hse he'' hse'' with ⟨-, h3⟩ | rfl
  · exact hn'' h3.symm
  exact hn' (T.tri (hr _).symm hrs (hs _) he' hre' hre hse hse'' he'')

end

/-! ### The group -/

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- A point on a hexagon. -/
def On (a b : G) (D : Subgroup G) (p : G ⧸ D) (h : G ⧸ Subgroup.closure {a, b}) : Prop :=
  ∃ y : G, hx a b y = h ∧ (y : G ⧸ D) = p

/-- No closed chain of at most `r` hexagons: no relation `a x₁ a x₂ ⋯ a x_s = 1` with `1 ≤ s ≤ r`
and all `xᵢ ∈ D \ {1, b}`. -/
def NoChain (r : ℕ) (a b : G) (D : Subgroup G) : Prop :=
  ∀ l : List G, l ≠ [] → l.length ≤ r → (∀ x ∈ l, x ∈ D ∧ x ≠ 1 ∧ x ≠ b) →
    (l.map fun x => a * x).prod ≠ 1

section
variable (H : Pts a b c D)
include H

lemma on_self (x : G) : On a b D (x : G ⧸ D) (hx a b x) := ⟨x, rfl, rfl⟩

lemma flagOn {p q : G ⧸ D} {h} (hpq : p ≠ q) (hp : On a b D p h) (hq : On a b D q h) :
    ∃ x : G, hx a b x = h ∧ (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) = q := by
  obtain ⟨x, h1, rfl⟩ := hp
  obtain ⟨y, h2, rfl⟩ := hq
  obtain ⟨z, h3, h4, h5⟩ := flag H (h1.trans h2.symm) hpq
  exact ⟨z, h3.trans h1, h4, h5⟩

lemma letter {x y : G} (hp : ((x * a : G) : G ⧸ D) = y) (hh : hx a b x ≠ hx a b y) :
    (x * a)⁻¹ * y ∈ D ∧ (x * a)⁻¹ * y ≠ 1 ∧ (x * a)⁻¹ * y ≠ b := by
  refine ⟨QuotientGroup.eq.1 hp, fun h => hh ?_, fun h => hh ?_⟩
  · rw [← hx_a H x, inv_mul_eq_one.1 h]
  · rw [inv_mul_eq_iff_eq_mul.1 h, hx_b H, hx_a H]

theorem lin_of_noChain (hN : NoChain 3 a b D) : Lin (On a b D) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have two : ∀ {p q h h'}, p ≠ q → On a b D p h → On a b D q h → On a b D p h' →
      On a b D q h' → h = h' := by
    intro p q h h' hpq h1 h2 h3 h4
    by_contra hne
    obtain ⟨x, rfl, x1, x2⟩ := flagOn H hpq h1 h2
    obtain ⟨y, rfl, y1, y2⟩ := flagOn H hpq.symm h4 h3
    refine hN [(x * a)⁻¹ * y, (y * a)⁻¹ * x] (by simp) (by simp) ?_ (by simp; group)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨letter H (x2.trans y1.symm) hne, letter H (y2.trans x1.symm) (Ne.symm hne)⟩
  refine ⟨two, ?_⟩
  intro p q r h₁ h₂ h₃ hpq hqr hrp p1 q1 q2 r2 r3 p3
  by_contra h12
  have h23 : h₂ ≠ h₃ := fun h => h12 (two hpq p1 q1 (h ▸ p3) q2)
  have h31 : h₃ ≠ h₁ := fun h => h12 (two hqr q1 (h ▸ r3) q2 r2)
  obtain ⟨x, rfl, x1, x2⟩ := flagOn H hpq p1 q1
  obtain ⟨y, rfl, y1, y2⟩ := flagOn H hqr q2 r2
  obtain ⟨z, rfl, z1, z2⟩ := flagOn H hrp r3 p3
  refine hN [(x * a)⁻¹ * y, (y * a)⁻¹ * z, (z * a)⁻¹ * x] (by simp) (by simp) ?_ (by simp; group)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨letter H (x2.trans y1.symm) h12, letter H (y2.trans z1.symm) h23,
    letter H (z2.trans x1.symm) h31⟩

end

end ShortChains
