import ShortestLoop.Face

/-! Theorems Q and Q′ of `lovasz/SHORTEST_LOOP.md` and the corollary on shortest loops. -/

open Finset Equiv

namespace ShortestLoop

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- A set of disjoint loops, as a permutation: each even element on a loop goes to the next even
element of its loop, `g ↦ gab` or `g ↦ gac`, and all other elements are fixed. The loops are the
cycles of `π`, the number of steps in all is the number of elements that are moved, and the number
of loops is `Multiset.card π.cycleType`. -/
def IsLoops (a b c : G) (χ : G →* ℤˣ) (π : Perm G) : Prop :=
  ∀ g, π g ≠ g → χ g = 1 ∧ (π g = g * a * b ∨ π g = g * a * c)

/-- The set of edges of the loops, mod 2, as a function of (element, letter): for each step from `g`
the edge `{g, ga}`, seen from its two ends, and the edge from `ga` to `π g`, seen from its two
ends. -/
def edges (a b c : G) (π : Perm G) : G → Fin 3 → ZMod 2 :=
  swE (rt (gen a b c)) 0 (fun g => if π g = g * a * b then 1 else 2) π

/-- Steps plus number of loops, mod 2. -/
def parity (π : Perm G) : ZMod 2 := π.support.card + Multiset.card π.cycleType

/-- The boundary, mod 2, of a set of faces: `f₁`, `f₂`, `f₃` are the characteristic functions of
the sets of faces with letters `a, b`, with `a, c` and with `b, c`. -/
def bdry (a b c : G) (f₁ : G ⧸ Subgroup.closure {a, b} → ZMod 2)
    (f₂ : G ⧸ Subgroup.closure {a, c} → ZMod 2) (f₃ : G ⧸ Subgroup.closure {b, c} → ZMod 2)
    (g : G) (k : Fin 3) : ZMod 2 :=
  if k = 0 then f₁ g + f₂ g else if k = 1 then f₁ g + f₃ g else f₂ g + f₃ g

/-- Characteristic function mod 2. -/
def ind {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ZMod 2 := if x ∈ S then 1 else 0

variable {a b c : G} {χ : G →* ℤˣ}

omit [Fintype G] [DecidableEq G] in
lemma bdry_eq (f₁ : G ⧸ Subgroup.closure {a, b} → ZMod 2)
    (f₂ : G ⧸ Subgroup.closure {a, c} → ZMod 2) (f₃ : G ⧸ Subgroup.closure {b, c} → ZMod 2) :
    bdry a b c f₁ f₂ f₃ = faceZ (gen a b c) 0 1 f₁ + faceZ (gen a b c) 0 2 f₂
      + faceZ (gen a b c) 1 2 f₃ := by
  funext g k
  fin_cases k <;> simp [bdry, faceZ] <;> rfl

lemma IsLoops.isSw (P : Odd3 a b c χ) {π : Perm G} (h : IsLoops a b c χ π) :
    IsSw (rt (gen a b c)) (ev χ) 0 (fun g => if π g = g * a * b then 1 else 2) π := by
  intro g hg
  obtain ⟨h1, h2⟩ := h g hg
  refine ⟨by simp [ev, h1], ?_, ?_⟩
  · dsimp only; split_ifs <;> decide
  · dsimp only
    by_cases h3 : π g = g * a * b
    · rw [if_pos h3, h3]; rfl
    · rw [if_neg h3, h2.resolve_left h3]; rfl

lemma IsLoops.isZ (P : Odd3 a b c χ) {π : Perm G} (h : IsLoops a b c χ π) :
    IsZ (rt (gen a b c)) (edges a b c π) :=
  (swE_QF ord_ord P.inv3.col (by decide) π (h.isSw P)).1

/-- The quadratic form of the Cayley graph. -/
noncomputable def Qv (a b c : G) (χ : G →* ℤˣ) (z : G → Fin 3 → ZMod 2) : ZMod 2 :=
  QF ord (rt (gen a b c)) (ev χ) z

lemma IsLoops.val (P : Odd3 a b c χ) {π : Perm G} (h : IsLoops a b c χ π) :
    Qv a b c χ (edges a b c π) = parity π :=
  (swE_QF ord_ord P.inv3.col (by decide) π (h.isSw P)).2

omit [Fintype G] [DecidableEq G] in
lemma bdry_isZ (f₁ : G ⧸ Subgroup.closure {a, b} → ZMod 2)
    (f₂ : G ⧸ Subgroup.closure {a, c} → ZMod 2) (f₃ : G ⧸ Subgroup.closure {b, c} → ZMod 2) :
    IsZ (rt (gen a b c)) (bdry a b c f₁ f₂ f₃) := by
  rw [bdry_eq]
  exact ((faceZ_isZ (by decide) _).add (faceZ_isZ (by decide) _)).add (faceZ_isZ (by decide) _)

omit [DecidableEq G] in
lemma I_bdry (P : Odd3 a b c χ) {z : G → Fin 3 → ZMod 2} (hz : IsZ (rt (gen a b c)) z)
    (f₁ : G ⧸ Subgroup.closure {a, b} → ZMod 2)
    (f₂ : G ⧸ Subgroup.closure {a, c} → ZMod 2) (f₃ : G ⧸ Subgroup.closure {b, c} → ZMod 2) :
    I (bdry a b c f₁ f₂ f₃) z = 0 := by
  have h1 := I_face (x := 0) (y := 1) P.inv3 (by decide) hz f₁
  have h2 := I_face (x := 0) (y := 2) P.inv3 (by decide) hz f₂
  have h3 := I_face (x := 1) (y := 2) P.inv3 (by decide) hz f₃
  rw [bdry_eq]
  unfold I at *
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  rw [h1, h2, h3]; simp

section
variable [Fintype (G ⧸ Subgroup.closure {a, b})] [Fintype (G ⧸ Subgroup.closure {a, c})]
  [Fintype (G ⧸ Subgroup.closure {b, c})]

/-- The value on a boundary: each face of length `2j` counts `j + 1`. -/
lemma Qv_bdry (P : Odd3 a b c χ) (f₁ : G ⧸ Subgroup.closure {a, b} → ZMod 2)
    (f₂ : G ⧸ Subgroup.closure {a, c} → ZMod 2) (f₃ : G ⧸ Subgroup.closure {b, c} → ZMod 2) :
    Qv a b c χ (bdry a b c f₁ f₂ f₃) = (orderOf (a * b) + 1) * ∑ q, f₁ q
      + (orderOf (a * c) + 1) * ∑ q, f₂ q + (orderOf (b * c) + 1) * ∑ q, f₃ q := by
  have z1 := faceZ_isZ (d := gen a b c) (x := 0) (y := 1) (by decide) f₁
  have z2 := faceZ_isZ (d := gen a b c) (x := 0) (y := 2) (by decide) f₂
  have z3 := faceZ_isZ (d := gen a b c) (x := 1) (y := 2) (by decide) f₃
  letI : Fintype (Fc (gen a b c) 0 1) := ‹Fintype (G ⧸ Subgroup.closure {a, b})›
  letI : Fintype (Fc (gen a b c) 0 2) := ‹Fintype (G ⧸ Subgroup.closure {a, c})›
  letI : Fintype (Fc (gen a b c) 1 2) := ‹Fintype (G ⧸ Subgroup.closure {b, c})›
  have q1 : QF ord (rt (gen a b c)) (ev χ) (faceZ (gen a b c) 0 1 f₁)
      = (orderOf (a * b) + 1) * ∑ q, f₁ q :=
    QF_face ord_ord P.inv3 (x := 0) (y := 1) (by decide) f₁
  have q2 : QF ord (rt (gen a b c)) (ev χ) (faceZ (gen a b c) 0 2 f₂)
      = (orderOf (a * c) + 1) * ∑ q, f₂ q :=
    QF_face ord_ord P.inv3 (x := 0) (y := 2) (by decide) f₂
  have q3 : QF ord (rt (gen a b c)) (ev χ) (faceZ (gen a b c) 1 2 f₃)
      = (orderOf (b * c) + 1) * ∑ q, f₃ q :=
    QF_face ord_ord P.inv3 (x := 1) (y := 2) (by decide) f₃
  have i12 := I_face (x := 0) (y := 1) P.inv3 (by decide) z2 f₁
  have i13 := I_face (x := 0) (y := 1) P.inv3 (by decide) z3 f₁
  have i23 := I_face (x := 0) (y := 2) P.inv3 (by decide) z3 f₂
  have i : I (faceZ (gen a b c) 0 1 f₁ + faceZ (gen a b c) 0 2 f₂) (faceZ (gen a b c) 1 2 f₃) = 0 := by
    unfold I at *
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    rw [i13, i23, add_zero]
  unfold Qv
  have t1 := QF_add ord_ord P.inv3.col (z1.add z2) z3
  have t2 := QF_add ord_ord P.inv3.col z1 z2
  rw [i, add_zero] at t1
  rw [i12, add_zero] at t2
  rw [bdry_eq]
  refine t1.trans ?_
  rw [t2]
  exact congrArg₂ _ (congrArg₂ _ q1 q2) q3

lemma Qv_add_bdry (P : Odd3 a b c χ) {z z' : G → Fin 3 → ZMod 2} (hz : IsZ (rt (gen a b c)) z)
    (hz' : IsZ (rt (gen a b c)) z') {f₁ : G ⧸ Subgroup.closure {a, b} → ZMod 2}
    {f₂ : G ⧸ Subgroup.closure {a, c} → ZMod 2} {f₃ : G ⧸ Subgroup.closure {b, c} → ZMod 2}
    (h : z + z' = bdry a b c f₁ f₂ f₃) :
    Qv a b c χ z + Qv a b c χ z' = (orderOf (a * b) + 1) * ∑ q, f₁ q
      + (orderOf (a * c) + 1) * ∑ q, f₂ q + (orderOf (b * c) + 1) * ∑ q, f₃ q := by
  rw [← Qv_bdry P, ← h]
  have h1 : I (z + z') z = 0 := by rw [h]; exact I_bdry P hz _ _ _
  have h2 : I z z = 0 := I_self ord_ord P.inv3.col hz
  have h3 : I z' z = 0 := by
    unfold I at *
    simp only [Pi.add_apply, add_mul, sum_add_distrib] at h1
    rw [h2, zero_add] at h1
    exact h1
  unfold Qv
  rw [add_comm z, QF_add ord_ord P.inv3.col hz' hz, h3, add_zero, add_comm]

omit [Fintype G] [DecidableEq G] [Fintype (G ⧸ Subgroup.closure {a, b})]
  [Fintype (G ⧸ Subgroup.closure {a, c})] [Fintype (G ⧸ Subgroup.closure {b, c})] in
lemma ind_count {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (n : ℕ) :
    ((n : ZMod 2) + 1) * ∑ q, ind S q = ((if Even n then S.card else 0 : ℕ) : ZMod 2) := by
  have : ∑ q, ind S q = (S.card : ZMod 2) := by simp [ind]
  rw [this]
  split_ifs with h
  · rw [(ZMod.natCast_eq_zero_iff_even).2 h, zero_add, one_mul]
  · rw [(ZMod.natCast_eq_one_iff_odd).2 (Nat.not_even_iff_odd.1 h)]
    rw [two, zero_mul, Nat.cast_zero]

variable [DecidableEq (G ⧸ Subgroup.closure {a, b})] [DecidableEq (G ⧸ Subgroup.closure {a, c})]
  [DecidableEq (G ⧸ Subgroup.closure {b, c})]

/-- **Theorem Q′.** If the sets of disjoint loops `π` and `π'` together are the boundary of a set of
faces, then the values of (steps + loops) differ, mod 2, by the number of faces of that set whose
length is `2j` with `j` even. The orders `|ab|`, `|ac|`, `|bc|` are arbitrary. -/
theorem theorem_Q' (P : Odd3 a b c χ) {π π' : Perm G} (h : IsLoops a b c χ π)
    (h' : IsLoops a b c χ π') (S₁ : Finset (G ⧸ Subgroup.closure {a, b}))
    (S₂ : Finset (G ⧸ Subgroup.closure {a, c})) (S₃ : Finset (G ⧸ Subgroup.closure {b, c}))
    (hS : edges a b c π + edges a b c π' = bdry a b c (ind S₁) (ind S₂) (ind S₃)) :
    parity π + parity π' = ((if Even (orderOf (a * b)) then S₁.card else 0 : ℕ) : ZMod 2)
      + ((if Even (orderOf (a * c)) then S₂.card else 0 : ℕ) : ZMod 2)
      + ((if Even (orderOf (b * c)) then S₃.card else 0 : ℕ) : ZMod 2) := by
  rw [← h.val P, ← h'.val P, Qv_add_bdry P (h.isZ P) (h'.isZ P) hS, ind_count, ind_count, ind_count]

end

/-- Homologous mod 2: the sum is the boundary of a set of faces. -/
def Homologous (a b c : G) (z z' : G → Fin 3 → ZMod 2) : Prop :=
  ∃ f₁ f₂ f₃, z + z' = bdry a b c f₁ f₂ f₃

/-- All three orders are odd. In `SHORTEST_LOOP.md` the order of `ab` is 3. -/
structure OddOrders (a b c : G) : Prop where
  ab : Odd (orderOf (a * b))
  ac : Odd (orderOf (a * c))
  bc : Odd (orderOf (b * c))

omit [Fintype G] [DecidableEq G] in
lemma odd_cast {n : ℕ} (h : Odd n) : (n : ZMod 2) + 1 = 0 := by
  rw [(ZMod.natCast_eq_one_iff_odd).2 h, two]

lemma Qv_hom (P : Odd3 a b c χ) (O : OddOrders a b c) {z z' : G → Fin 3 → ZMod 2}
    (hz : IsZ (rt (gen a b c)) z) (hz' : IsZ (rt (gen a b c)) z') (h : Homologous a b c z z') :
    Qv a b c χ z = Qv a b c χ z' := by
  classical
  obtain ⟨f₁, f₂, f₃, h⟩ := h
  apply eq_of_add
  rw [Qv_add_bdry P hz hz' h, odd_cast O.ab, odd_cast O.ac, odd_cast O.bc]
  simp

/-- **Theorem Q.** If the orders of `ab`, `ac`, `bc` are odd, then (steps + loops) mod 2 of a set of
disjoint loops depends only on the mod 2 homology class. -/
theorem theorem_Q (P : Odd3 a b c χ) (O : OddOrders a b c) {π π' : Perm G}
    (h : IsLoops a b c χ π) (h' : IsLoops a b c χ π')
    (hh : Homologous a b c (edges a b c π) (edges a b c π')) : parity π = parity π' := by
  rw [← h.val P, ← h'.val P]
  exact Qv_hom P O (h.isZ P) (h'.isZ P) hh

omit [Fintype G] in
lemma parity_isCycle [Fintype G] {π : Perm G} (h : π.IsCycle) :
    parity π = π.support.card + 1 := by
  simp [parity, h.cycleType]

lemma exists_even {π : Perm G} (h : parity π = 1) : ∃ n ∈ π.cycleType, Even n := by
  by_contra hne
  push Not at hne
  have key : ∀ s : Multiset ℕ, (∀ n ∈ s, ¬ Even n) → ((s.sum : ℕ) : ZMod 2) = Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons n s ih =>
      intro hs
      rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_add,
        ih fun m hm => hs m (Multiset.mem_cons_of_mem hm),
        (ZMod.natCast_eq_one_iff_odd).2 (Nat.not_even_iff_odd.1 (hs n (Multiset.mem_cons_self n s)))]
      push_cast; ring
  have := key _ hne
  rw [Perm.sum_cycleType] at this
  unfold parity at h
  rw [this, two] at h
  exact zero_ne_one h

/-- A set of disjoint loops with odd (steps + loops) has a member with an even number of steps. -/
lemma IsLoops.exists_even_loop {π : Perm G} (h : IsLoops a b c χ π) (hp : parity π = 1) :
    ∃ σ ∈ π.cycleFactorsFinset, IsLoops a b c χ σ ∧ σ.IsCycle ∧ Even σ.support.card := by
  obtain ⟨n, hn, he⟩ := exists_even hp
  rw [Perm.cycleType_def] at hn
  obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hn
  obtain ⟨h1, h2⟩ := Perm.mem_cycleFactorsFinset_iff.1 (hσ)
  refine ⟨σ, hσ, fun g hg => ?_, h1, he⟩
  have := h2 g (Perm.mem_support.2 hg)
  rw [this] at hg ⊢
  exact h g hg

/-- **Corollary (shortening).** Let the three orders be odd, and let `W` be a loop with an even
number of steps that is shortest among all such loops. Then no set of disjoint loops homologous to
`W` has fewer steps. -/
theorem shortest_loop (P : Odd3 a b c χ) (O : OddOrders a b c) {W : Perm G}
    (hW : IsLoops a b c χ W) (hc : W.IsCycle) (he : Even W.support.card)
    (hmin : ∀ W' : Perm G, IsLoops a b c χ W' → W'.IsCycle → Even W'.support.card →
      W.support.card ≤ W'.support.card)
    {L : Perm G} (hL : IsLoops a b c χ L)
    (hh : Homologous a b c (edges a b c L) (edges a b c W)) : W.support.card ≤ L.support.card := by
  have hp : parity L = 1 := by
    rw [theorem_Q P O hL hW hh, parity_isCycle hc, (ZMod.natCast_eq_zero_iff_even).2 he, zero_add]
  obtain ⟨σ, hσ, h1, h2, h3⟩ := hL.exists_even_loop hp
  exact (hmin σ h1 h2 h3).trans (card_le_card (Perm.mem_cycleFactorsFinset_support_le hσ))

/-- A loop with an even number of steps does not bound a set of faces. -/
theorem even_loop_not_bdry (P : Odd3 a b c χ) (O : OddOrders a b c) {W : Perm G}
    (hW : IsLoops a b c χ W) (hc : W.IsCycle) (he : Even W.support.card) (f₁ f₂ f₃) :
    edges a b c W ≠ bdry a b c f₁ f₂ f₃ := by
  intro h
  have h1 := Qv_hom P O (hW.isZ P) IsZ.zero ⟨f₁, f₂, f₃, by rw [add_zero, h]⟩
  rw [hW.val P, parity_isCycle hc, (ZMod.natCast_eq_zero_iff_even).2 he, Qv, QF_zero] at h1
  exact absurd h1 (by decide)

end ShortestLoop
