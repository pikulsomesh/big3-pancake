import Girth6.Core
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Parity. If the copies of the vertices have a proper two-colouring, the number of cycles has the
same parity for every choice of matchings. With `4k + 2` hexagons, two to a vertex, it is odd. -/

open Finset SimpleGraph Equiv

namespace Girth6

/-- The sign of an involution. -/
lemma sign_sq {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} (h : σ ^ 2 = 1) :
    Perm.sign σ = (-1) ^ (σ.support.card / 2) := by
  have h1 := Perm.card_fixedPoints σ
  rw [Perm.sign_of_pow_two_eq_one h, h1, Perm.sum_cycleType,
    Nat.sub_sub_self (Finset.card_le_univ _)]

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

omit [DecidableEq H] [Fintype H] in
lemma col_mate {col : H × Fin 6 → Bool} (h2 : ∀ x y, nb x y → col y = !col x) (d : H → Bool)
    (x : H × Fin 6) : col (mate d x) = !col x := h2 _ _ (nb_mate d x)

/-- On the vertices of one colour: walk along a chosen edge and then along a link. -/
def walk (inv : ∀ x, τ (τ x) = x) (col : H × Fin 6 → Bool) (h1 : ∀ x, col (τ x) = !col x)
    (h2 : ∀ x y, nb x y → col y = !col x) (d : H → Bool) : Perm {x : H × Fin 6 // col x = true} where
  toFun x := ⟨τ (mate d x.1), by rw [h1, col_mate h2, x.2]; rfl⟩
  invFun x := ⟨mate d (τ x.1), by rw [col_mate h2, h1, x.2]; rfl⟩
  left_inv x := Subtype.ext (by simp [inv, mate_mate])
  right_inv x := Subtype.ext (by simp [inv, mate_mate])

variable (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (hin : ∀ x, ¬ nb x (τ x))
  (col : H × Fin 6 → Bool) (h1 : ∀ x, col (τ x) = !col x) (h2 : ∀ x y, nb x y → col y = !col x)

omit [DecidableEq H] [Fintype H] in
lemma walk_apply (d : H → Bool) (x) : (walk inv col h1 h2 d x).1 = τ (mate d x.1) := rfl

omit [DecidableEq H] [Fintype H] in
lemma walk_inv (d : H → Bool) (x) : ((walk inv col h1 h2 d)⁻¹ x).1 = mate d (τ x.1) := rfl

omit [DecidableEq H] [Fintype H] in
include hin in
lemma walk_ne (d : H → Bool) (x) : walk inv col h1 h2 d x ≠ x := fun h =>
  hin x.1 (by
    have h3 : τ (mate d x.1) = x.1 := congrArg Subtype.val h
    rw [← h3, inv, h3]; exact nb_mate d x.1)

omit [DecidableEq H] in
include inv h1 in
/-- Half of the vertices have the first colour. -/
lemma card_col : Fintype.card {x : H × Fin 6 // col x = true} = 3 * Fintype.card H := by
  have e1 : Fintype.card {x : H × Fin 6 // col x = true}
      = Fintype.card {x : H × Fin 6 // ¬ col x = true} := by
    refine Fintype.card_congr ⟨fun x => ⟨τ x.1, by rw [h1, x.2]; decide⟩,
      fun x => ⟨τ x.1, by rw [h1]; simpa using x.2⟩, fun x => Subtype.ext (inv _),
      fun x => Subtype.ext (inv _)⟩
  have e2 := Fintype.card_subtype_compl fun x : H × Fin 6 => col x = true
  have e3 : Fintype.card {x : H × Fin 6 // col x = true} ≤ Fintype.card (H × Fin 6) :=
    Fintype.card_subtype_le _
  rw [Fintype.card_prod, Fintype.card_fin] at e2 e3
  omega

/-- All choices have the same sign. -/
lemma walk_sign_eq (c d : H → Bool) :
    Perm.sign (walk inv col h1 h2 c) = Perm.sign (walk inv col h1 h2 d) := by
  have hcube : ((walk inv col h1 h2 d)⁻¹ * walk inv col h1 h2 c) ^ 3 = 1 := by
    ext x : 1
    apply Subtype.ext
    have e : ∀ y : {x : H × Fin 6 // col x = true},
        (((walk inv col h1 h2 d)⁻¹ * walk inv col h1 h2 c) y).1 = mate d (mate c y.1) := fun y => by
      rw [Perm.mul_apply, walk_inv, walk_apply, inv]
    rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply, e, e, e, Perm.one_apply]
    obtain ⟨⟨h, i⟩, _⟩ := x
    have k1 : ∀ i, ma (ma i) = i := by decide
    have k2 : ∀ i, mb (mb i) = i := by decide
    have k3 : ∀ i, ma (mb (ma (mb (ma (mb i))))) = i := by decide
    have k4 : ∀ i, mb (ma (mb (ma (mb (ma i))))) = i := by decide
    cases hc : c h <;> cases hd : d h <;> simp [mate, hc, hd, k1, k2, k3, k4]
  have h4 := congrArg Perm.sign hcube
  rw [map_pow, map_one, Int.units_pow_eq_pow_mod_two, map_mul, map_inv] at h4
  simp only [Nat.reduceMod, pow_one] at h4
  exact (inv_mul_eq_one.1 h4).symm

include hin in
/-- The sign counts the components of the 2-factor. -/
theorem walk_sign (c : H → Bool) : Perm.sign (walk inv col h1 h2 c)
    = (-1) ^ (3 * Fintype.card H + Nat.card (fac inv ne c).ConnectedComponent) := by
  classical
  let r : H × Fin 6 → {x : H × Fin 6 // col x = true} := fun x => if h : col x = true then ⟨x, h⟩ else
    ⟨mate c x, by rw [col_mate h2]; simpa using h⟩
  have hr1 : ∀ x (h : col x = true), r x = ⟨x, h⟩ := fun x h => dif_pos h
  have hr2 : ∀ x (h : ¬ col x = true), (r x).1 = mate c x := fun x h =>
    congrArg Subtype.val (dif_neg h)
  have hτc : ∀ x, col x = true → (walk inv col h1 h2 c).SameCycle (r (τ x)) (r x) := by
    intro x hx
    have h4 : walk inv col h1 h2 c (r (τ x)) = r x := by
      apply Subtype.ext
      rw [walk_apply, hr2 _ (by rw [h1, hx]; decide), mate_mate, inv, hr1 x hx]
    rw [← h4]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hstep : ∀ x y, (fac inv ne c).Adj x y → (walk inv col h1 h2 c).SameCycle (r x) (r y) := by
    rintro x y (rfl | rfl)
    · by_cases hx : col x = true
      · exact (hτc x hx).symm
      · have := hτc (τ x) (by rw [h1]; simpa using hx)
        rwa [inv] at this
    · have h4 : r (mate c x) = r x := by
        apply Subtype.ext
        by_cases hx : col x = true
        · rw [hr2 _ (by rw [col_mate h2, hx]; decide), mate_mate, hr1 x hx]
        · rw [hr1 _ (by rw [col_mate h2]; simpa using hx), hr2 x hx]
      rw [h4]
  have hrs : ∀ x y, (fac inv ne c).Reachable x y → (walk inv col h1 h2 c).SameCycle (r x) (r y) := by
    rintro x y ⟨p⟩
    induction p with
    | nil => exact Perm.SameCycle.refl _ _
    | cons hab _ ih => exact (hstep _ _ hab).trans ih
  have hpow : ∀ (n : ℕ) (x : {x : H × Fin 6 // col x = true}), (fac inv ne c).Reachable x.1 (((walk inv col h1 h2 c) ^ n) x).1 := by
    intro n
    induction n with
    | zero => intro x; exact Reachable.refl _
    | succ n ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, walk_apply]
      refine (ih x).trans ?_
      exact (show (fac inv ne c).Adj _ (mate c _) from Or.inr rfl).reachable.trans
        (show (fac inv ne c).Adj _ (τ _) from Or.inl rfl).reachable
  have hrr : ∀ x, (fac inv ne c).Reachable x (r x).1 := by
    intro x
    by_cases hx : col x = true
    · rw [hr1 x hx]
    · rw [hr2 x hx]; exact (show (fac inv ne c).Adj x (mate c x) from Or.inr rfl).reachable
  have hsr : ∀ x y, (walk inv col h1 h2 c).SameCycle (r x) (r y) → (fac inv ne c).Reachable x y := by
    intro x y h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have := hpow n (r x)
    rw [hn] at this
    exact (hrr x).trans (this.trans (hrr y).symm)
  have hsup : ∀ x, x ∈ (walk inv col h1 h2 c).support := fun x =>
    Perm.mem_support.2 (walk_ne inv hin col h1 h2 c x)
  have hcyc : (walk inv col h1 h2 c).cycleType.card = Nat.card (fac inv ne c).ConnectedComponent := by
    haveI : Fintype (fac inv ne c).ConnectedComponent := Fintype.ofFinite _
    rw [Perm.cycleType_def, Multiset.card_map, Nat.card_eq_fintype_card, ← Finset.card_univ]
    choose out hout using fun K : (fac inv ne c).ConnectedComponent => K.exists_rep
    symm
    refine Finset.card_bij (t := (walk inv col h1 h2 c).cycleFactorsFinset)
      (fun K _ => (walk inv col h1 h2 c).cycleOf (r (out K))) ?_ ?_ ?_
    · exact fun K _ => Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (hsup _)
    · intro K _ K' _ h
      have h3 := hsr _ _ ((Perm.sameCycle_iff_cycleOf_eq_of_mem_support (hsup _) (hsup _)).2 h)
      rw [← hout K, ← hout K']
      exact ConnectedComponent.sound h3
    · intro g hg
      obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hg).1.nonempty_support
      refine ⟨(fac inv ne c).connectedComponentMk x.1, mem_univ _, ?_⟩
      rw [Perm.cycle_is_cycleOf hx hg]
      apply Perm.SameCycle.cycleOf_eq
      have h3 := hrs _ _ (ConnectedComponent.exact (hout ((fac inv ne c).connectedComponentMk x.1)))
      rwa [hr1 x.1 x.2] at h3
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, hcyc]
  congr 2
  rw [← card_col inv col h1, ← Finset.card_univ]
  congr 1
  ext x; simp only [hsup x, mem_univ]

include hin h1 h2 in
/-- The number of components has the same parity for all choices of matchings. -/
theorem parity (c d : H → Bool) : Nat.card (fac inv ne c).ConnectedComponent % 2
    = Nat.card (fac inv ne d).ConnectedComponent % 2 := by
  have h := walk_sign_eq inv col h1 h2 c d
  rw [walk_sign inv ne hin, walk_sign inv ne hin, pow_add, pow_add, mul_right_inj,
    Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (-1) (Nat.card _)] at h
  rcases Nat.mod_two_eq_zero_or_one (Nat.card (fac inv ne c).ConnectedComponent) with h3 | h3 <;>
    rcases Nat.mod_two_eq_zero_or_one (Nat.card (fac inv ne d).ConnectedComponent) with h4 | h4 <;>
    rw [h3, h4] at h ⊢ <;> exact absurd h (by decide)

omit [DecidableEq H] in
/-- With an odd number of components, any three vertices of which two are always connected, there is
only one component. -/
lemma one_of_odd {W : Type*} [Finite W] {A : SimpleGraph W}
    (h3 : ∀ u v w, A.Reachable u v ∨ A.Reachable u w ∨ A.Reachable v w)
    (ho : Nat.card A.ConnectedComponent % 2 = 1) (u v : W) : A.Reachable u v := by
  classical
  haveI : Fintype A.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at ho
  by_contra huv
  have hne : A.connectedComponentMk u ≠ A.connectedComponentMk v :=
    fun h => huv (ConnectedComponent.exact h)
  have hu : (univ : Finset A.ConnectedComponent) =
      {A.connectedComponentMk u, A.connectedComponentMk v} := by
    ext K
    induction K using ConnectedComponent.ind with
    | h w =>
      simp only [mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases h3 u v w with h | h | h
      exacts [absurd h huv, Or.inl (ConnectedComponent.sound h).symm,
        Or.inr (ConnectedComponent.sound h).symm]
  rw [← Finset.card_univ, hu, Finset.card_pair hne] at ho
  omega

include hin h1 h2 in
/-- With `4k + 2` hexagons whose vertices lie on two hexagons each, two components are impossible. -/
theorem one_of_two (hA : ∀ x, τ (mA x) = mA (τ x)) (hn : Fintype.card H % 4 = 2) (c : H → Bool)
    (h3 : ∀ u v w, (fac inv ne c).Reachable u v ∨ (fac inv ne c).Reachable u w ∨
      (fac inv ne c).Reachable v w) (u v : H × Fin 6) : (fac inv ne c).Reachable u v := by
  classical
  refine one_of_odd h3 ?_ u v
  -- the choice that uses the doubled edges
  let a : H → Bool := fun _ => true
  have ha : Perm.sign (walk inv col h1 h2 a) = -1 := by
    have hsq : (walk inv col h1 h2 a) ^ 2 = 1 := by
      ext x : 1
      apply Subtype.ext
      have e : ∀ y, mate a y = mA y := fun _ => rfl
      rw [pow_two, Perm.mul_apply, walk_apply, walk_apply, e, e, hA, inv, mA_mA]; rfl
    have hs : (walk inv col h1 h2 a).support = univ := by
      ext x; simp only [Perm.mem_support, mem_univ, iff_true]; exact walk_ne inv hin col h1 h2 a x
    rw [sign_sq hsq, hs, Finset.card_univ, card_col inv col h1]
    exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  have h := walk_sign inv ne hin col h1 h2 c
  rw [walk_sign_eq inv col h1 h2 c a, ha, pow_add,
    Even.neg_one_pow (n := 3 * _) (Nat.even_iff.2 (by omega)), one_mul] at h
  by_contra ho
  rw [Even.neg_one_pow (Nat.even_iff.2 (by omega))] at h
  exact absurd h (by decide)

end Girth6
