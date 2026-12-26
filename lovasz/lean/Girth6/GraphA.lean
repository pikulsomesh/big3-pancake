import Girth6.Core

/-! From a graph on pairs (hexagon, position) to a system of hexagons with links. -/

open Finset

namespace Girth6

lemma step_up : ∀ a b c : Fin 6, b = a + 1 → (c = b + 1 ∨ b = c + 1) → c ≠ a → c = b + 1 := by decide
lemma step_down : ∀ a b c : Fin 6, a = b + 1 → (c = b + 1 ∨ b = c + 1) → c ≠ a → b = c + 1 := by
  decide

lemma dihedral_up : ∀ a : Fin 6, ∃ π : Equiv.Perm (Fin 3), ∃ fl : Bool, ∀ i,
    sa (a + i) = π (if fl then sb i else sa i) ∧ sb (a + i) = π (if fl then sa i else sb i) := by
  decide

lemma dihedral_down : ∀ a : Fin 6, ∃ π : Equiv.Perm (Fin 3), ∃ fl : Bool, ∀ i,
    sa (a - i) = π (if fl then sb i else sa i) ∧ sb (a - i) = π (if fl then sa i else sb i) := by
  decide

/-- A symmetry of a hexagon permutes the slots and possibly exchanges the two matchings. -/
lemma dihedral (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (hs : ∀ i, f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1) :
    ∃ π : Equiv.Perm (Fin 3), ∃ fl : Bool, ∀ i,
      sa (f i) = π (if fl then sb i else sa i) ∧ sb (f i) = π (if fl then sa i else sb i) := by
  have ne : ∀ i j : Fin 6, i ≠ j → f i ≠ f j := fun i j h h' => h (hf h')
  rcases hs 0 with h | h
  · have h1 : f 1 = f 0 + 1 := h
    have h2 : f 2 = f 1 + 1 := step_up _ _ _ h1 (hs 1) (ne 2 0 (by decide))
    have h3 : f 3 = f 2 + 1 := step_up _ _ _ h2 (hs 2) (ne 3 1 (by decide))
    have h4 : f 4 = f 3 + 1 := step_up _ _ _ h3 (hs 3) (ne 4 2 (by decide))
    have h5 : f 5 = f 4 + 1 := step_up _ _ _ h4 (hs 4) (ne 5 3 (by decide))
    have key : ∀ i, f i = f 0 + i := by
      have k1 : f 1 = f 0 + 1 := h1
      have k2 : f 2 = f 0 + 2 := by rw [h2, k1]; generalize f 0 = a; revert a; decide
      have k3 : f 3 = f 0 + 3 := by rw [h3, k2]; generalize f 0 = a; revert a; decide
      have k4 : f 4 = f 0 + 4 := by rw [h4, k3]; generalize f 0 = a; revert a; decide
      have k5 : f 5 = f 0 + 5 := by rw [h5, k4]; generalize f 0 = a; revert a; decide
      have k0 : f 0 = f 0 + 0 := by generalize f 0 = a; revert a; decide
      intro i
      fin_cases i
      exacts [k0, k1, k2, k3, k4, k5]
    obtain ⟨π, fl, h⟩ := dihedral_up (f 0)
    exact ⟨π, fl, fun i => by rw [key i]; exact h i⟩
  · have h1 : f 0 = f 1 + 1 := h
    have h2 : f 1 = f 2 + 1 := step_down _ _ _ h1 (hs 1) (ne 2 0 (by decide))
    have h3 : f 2 = f 3 + 1 := step_down _ _ _ h2 (hs 2) (ne 3 1 (by decide))
    have h4 : f 3 = f 4 + 1 := step_down _ _ _ h3 (hs 3) (ne 4 2 (by decide))
    have h5 : f 4 = f 5 + 1 := step_down _ _ _ h4 (hs 4) (ne 5 3 (by decide))
    have down : ∀ a b : Fin 6, a = b + 1 → b = a - 1 := by decide
    have key : ∀ i, f i = f 0 - i := by
      have k1 : f 1 = f 0 - 1 := down _ _ h1
      have k2 : f 2 = f 0 - 2 := by
        rw [down _ _ h2, k1]; generalize f 0 = a; revert a; decide
      have k3 : f 3 = f 0 - 3 := by
        rw [down _ _ h3, k2]; generalize f 0 = a; revert a; decide
      have k4 : f 4 = f 0 - 4 := by
        rw [down _ _ h4, k3]; generalize f 0 = a; revert a; decide
      have k5 : f 5 = f 0 - 5 := by
        rw [down _ _ h5, k4]; generalize f 0 = a; revert a; decide
      have k0 : f 0 = f 0 - 0 := by generalize f 0 = a; revert a; decide
      intro i
      fin_cases i
      exacts [k0, k1, k2, k3, k4, k5]
    obtain ⟨π, fl, h⟩ := dihedral_down (f 0)
    exact ⟨π, fl, fun i => by rw [key i]; exact h i⟩

variable {H : Type*} [DecidableEq H] [Fintype H]

omit [DecidableEq H] [Fintype H] in
lemma nb_symm {x y : H × Fin 6} (h : nb x y) : nb y x := ⟨h.1.symm, h.2.symm⟩

/-- A permutation of the vertices that respects hexagons and links is a symmetry. -/
theorem exists_sym {τ : H × Fin 6 → H × Fin 6} (φ : H × Fin 6 → H × Fin 6)
    (hinj : Function.Injective φ) (hcomm : ∀ x, τ (φ x) = φ (τ x))
    (hnbφ : ∀ a b, nb a b → nb (φ a) (φ b)) : ∃ g : Sym τ, ∀ x, g.app x = φ x := by
  have s1 : ∀ h i, (φ (h, i + 1)).1 = (φ (h, i)).1 := fun h i =>
    ((hnbφ (h, i) (h, i + 1) ⟨rfl, Or.inl rfl⟩).1).symm
  have s2 : ∀ h i, (φ (h, i)).1 = (φ (h, 0)).1 := by
    intro h i
    have e1 := s1 h 0; have e2 := s1 h 1; have e3 := s1 h 2; have e4 := s1 h 3; have e5 := s1 h 4
    change (φ (h, 1)).1 = _ at e1
    change (φ (h, 2)).1 = _ at e2
    change (φ (h, 3)).1 = _ at e3
    change (φ (h, 4)).1 = _ at e4
    change (φ (h, 5)).1 = _ at e5
    fin_cases i
    · rfl
    · exact e1
    · exact e2.trans e1
    · exact e3.trans (e2.trans e1)
    · exact e4.trans (e3.trans (e2.trans e1))
    · exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
  let j : H → Fin 6 → Fin 6 := fun h i => (φ (h, i)).2
  have hφ' : ∀ h i, φ (h, i) = ((φ (h, 0)).1, j h i) := fun h i => Prod.ext (s2 h i) rfl
  have hj : ∀ h, Function.Injective (j h) := by
    intro h i i' hi
    have : φ (h, i) = φ (h, i') := by rw [hφ' h i, hφ' h i', hi]
    exact (Prod.mk.inj (hinj this)).2
  have hσ : Function.Injective fun h => (φ (h, 0)).1 := by
    intro h h' hh
    obtain ⟨i, hi⟩ := (Finite.surjective_of_injective (hj h)) (j h' 0)
    have : φ (h, i) = φ (h', 0) := by
      rw [hφ' h i, hφ' h' 0, hi]; exact Prod.ext hh rfl
    exact (Prod.mk.inj (hinj this)).1
  have hd := fun h => dihedral (j h) (hj h) fun i => (hnbφ (h, i) (h, i + 1) ⟨rfl, Or.inl rfl⟩).2
  choose π fl hd using hd
  let σ : Equiv.Perm H := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hσ)
  refine ⟨⟨σ, π, fl, j, fun h i => (hd h i).1, fun h i => (hd h i).2, fun h i => ?_⟩, ?_⟩
  · change τ ((φ (h, 0)).1, j h i) = ((φ ((τ (h, i)).1, 0)).1, j _ _)
    rw [← hφ', hcomm, ← hφ']
  · intro x; exact (hφ' x.1 x.2).symm

omit [DecidableEq H] in
/-- In a connected graph only the set of all hexagons is closed under links. -/
lemma conn_of {τ : H × Fin 6 → H × Fin 6} {X : SimpleGraph (H × Fin 6)} (hX : X.Connected)
    (hadj : ∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y) (S : Finset H) (hne : S.Nonempty)
    (hS : ∀ x, x.1 ∈ S → (τ x).1 ∈ S) : S = univ := by
  obtain ⟨h₀, hh⟩ := hne
  rw [Finset.eq_univ_iff_forall]
  intro k
  obtain ⟨q⟩ := hX.preconnected (h₀, 0) (k, 0)
  have key : ∀ a b : H × Fin 6, X.Walk a b → a.1 ∈ S → b.1 ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj' _ ih =>
      intro h
      apply ih
      rcases (hadj _ _).1 hadj' with rfl | h'
      · exact hS _ h
      · rw [← h'.1]; exact h
  exact key _ _ q hh

/-- The edges outside the hexagons are links, and the symmetry assumptions hold. -/
theorem exists_good (X : SimpleGraph (H × Fin 6)) (hX : X.Connected) (hnb : ∀ x y, nb x y → X.Adj x y)
    (h3 : ∀ x, (X.neighborSet x).ncard = 3)
    (tr : ∀ x y, ∃ φ : X ≃g X, φ x = y ∧ ∀ a b, nb a b ↔ nb (φ a) (φ b)) :
    ∃ τ, Good τ ∧ (∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y) ∧ ∀ x, ¬ nb x (τ x) := by
  classical
  -- the third neighbour
  have h1 : ∀ x : H × Fin 6, ∃ y, {y | X.Adj x y ∧ ¬ nb x y} = {y} := by
    intro x
    rw [← Set.ncard_eq_one]
    have e1 : {y | nb x y} = {(x.1, x.2 + 1), (x.1, x.2 - 1)} := by
      ext ⟨h, i⟩
      have key : ∀ i j : Fin 6, i = j + 1 ↔ j = i - 1 := by decide
      simp only [nb, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
        key x.2 i]
      constructor
      · rintro ⟨rfl, h | h⟩
        exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        exacts [⟨rfl, Or.inl h⟩, ⟨rfl, Or.inr h⟩]
    have e2 : {y | nb x y}.ncard = 2 := by
      rw [e1, Set.ncard_pair]
      intro h
      have key : ∀ i : Fin 6, i + 1 ≠ i - 1 := by decide
      exact key _ (Prod.mk.inj h).2
    have e3 : {y | X.Adj x y ∧ ¬ nb x y} = X.neighborSet x \ {y | nb x y} := rfl
    have e4 : {y | nb x y} ⊆ X.neighborSet x := fun y hy => hnb x y hy
    rw [e3, Set.ncard_sdiff e4 (Set.toFinite _), h3, e2]
  choose τ hτ using h1
  have hτ' : ∀ x y, (X.Adj x y ∧ ¬ nb x y) ↔ y = τ x := fun x y => by
    have := Set.ext_iff.1 (hτ x) y
    simpa using this
  have ha : ∀ x, X.Adj x (τ x) := fun x => ((hτ' x _).2 rfl).1
  have hn : ∀ x, ¬ nb x (τ x) := fun x => ((hτ' x _).2 rfl).2
  have hadj : ∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y := by
    intro x y
    constructor
    · intro h
      by_cases h' : nb x y
      · exact Or.inr h'
      · exact Or.inl ((hτ' x y).1 ⟨h, h'⟩)
    · rintro (rfl | h)
      exacts [ha x, hnb x y h]
  have htr : ∀ x y, ∃ g : Sym τ, g.app x = y := by
    intro x y
    obtain ⟨φ, hφ, hnbφ⟩ := tr x y
    have hcomm : ∀ x, τ (φ x) = φ (τ x) := fun x =>
      ((hτ' _ _).1 ⟨φ.map_adj_iff.2 (ha x), fun h => hn x ((hnbφ _ _).2 h)⟩).symm
    obtain ⟨g, hg⟩ := exists_sym φ φ.injective hcomm fun a b h => (hnbφ a b).1 h
    exact ⟨g, (hg x).trans hφ⟩
  refine ⟨τ, ⟨⟨?_, fun x h => (ha x).ne h.symm, exists_rot htr⟩, ?_,
    fun x y => (htr x y).imp fun g hg => Or.inl hg, Or.inl fun h k =>
      (htr (h, 0) (k, 0)).imp fun g hg => congrArg Prod.fst hg⟩, hadj, hn⟩
  · intro x
    exact ((hτ' _ _).1 ⟨(ha x).symm, fun h => hn x (nb_symm h)⟩).symm
  · exact conn_of hX hadj

theorem from_nb (X : SimpleGraph (H × Fin 6)) (hX : X.Connected) (hnb : ∀ x y, nb x y → X.Adj x y)
    (h3 : ∀ x, (X.neighborSet x).ncard = 3)
    (tr : ∀ x y, ∃ φ : X ≃g X, φ x = y ∧ ∀ a b, nb a b ↔ nb (φ a) (φ b)) : Concl X := by
  obtain ⟨τ, G, hadj, hn⟩ := exists_good X hX hnb h3 tr
  exact core X hX G hadj hn

end Girth6
