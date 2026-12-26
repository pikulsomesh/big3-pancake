import Girth6.TwoHex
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

/-- The sign of a permutation with exactly two cycles and no fixed point. -/
lemma sign_two {α : Type*} [Fintype α] [DecidableEq α] {ρ : Perm α} (hfix : ∀ x, ρ x ≠ x) {u v : α}
    (huv : ¬ ρ.SameCycle u v) (h : ∀ x, ρ.SameCycle u x ∨ ρ.SameCycle v x) :
    Perm.sign ρ = (-1) ^ Fintype.card α := by
  have hd : (ρ.cycleOf u).Disjoint (ρ.cycleOf v) := by
    intro x
    by_cases h1 : ρ.SameCycle u x
    · right
      exact Perm.cycleOf_apply_of_not_sameCycle fun h2 => huv (h1.trans h2.symm)
    · left; exact Perm.cycleOf_apply_of_not_sameCycle h1
  have hρ : ρ = ρ.cycleOf u * ρ.cycleOf v := by
    ext x
    rw [Perm.mul_apply]
    by_cases h1 : ρ.SameCycle u x
    · have h2 : ¬ ρ.SameCycle v x := fun h2 => huv (h1.trans h2.symm)
      rw [Perm.cycleOf_apply_of_not_sameCycle h2, h1.cycleOf_apply]
    · have h2 := (h x).resolve_left h1
      have h3 : ¬ ρ.SameCycle u (ρ x) := fun h3 => h1 (Perm.sameCycle_apply_right.1 h3)
      rw [h2.cycleOf_apply, Perm.cycleOf_apply_of_not_sameCycle h3]
  have hs : ρ.support = univ := by
    ext x; simp [hfix x]
  have hc := hd.card_support_mul
  rw [← hρ, hs, Finset.card_univ] at hc
  have h1 := (Perm.isCycle_cycleOf ρ (hfix u)).sign
  have h2 := (Perm.isCycle_cycleOf ρ (hfix v)).sign
  rw [hρ, map_mul, h1, h2, hc, pow_add]
  simp

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

/-- With `4k + 2` hexagons whose vertices lie on two hexagons each, two components are impossible. -/
theorem one_of_two (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (hin : ∀ x, (τ x).1 ≠ x.1)
    (hA : ∀ x, τ (mA x) = mA (τ x)) (col : H × Fin 6 → Bool) (h1 : ∀ x, col (τ x) = !col x)
    (h2 : ∀ x y, nb x y → col y = !col x) (hn : Fintype.card H % 4 = 2) (c : H → Bool)
    (h3 : ∀ u v w, (fac inv ne c).Reachable u v ∨ (fac inv ne c).Reachable u w ∨
      (fac inv ne c).Reachable v w) (u v : H × Fin 6) : (fac inv ne c).Reachable u v := by
  classical
  let C := {x : H × Fin 6 // col x = true}
  have hm : ∀ (d : H → Bool) x, col (mate d x) = !col x := fun d x => h2 _ _ (nb_mate d x)
  -- walk along a chosen edge and then along a link
  let ρ : (H → Bool) → Perm C := fun d =>
    { toFun := fun x => ⟨τ (mate d x.1), by rw [h1, hm, x.2]; rfl⟩
      invFun := fun x => ⟨mate d (τ x.1), by rw [hm, h1, x.2]; rfl⟩
      left_inv := fun x => Subtype.ext (by simp [inv, mate_mate])
      right_inv := fun x => Subtype.ext (by simp [inv, mate_mate]) }
  have hρ : ∀ d x, (ρ d x).1 = τ (mate d x.1) := fun _ _ => rfl
  have hρi : ∀ d x, ((ρ d)⁻¹ x).1 = mate d (τ x.1) := fun _ _ => rfl
  have hfix : ∀ d x, ρ d x ≠ x := fun d x h =>
    hin (mate d x.1) (congrArg (fun y : C => y.1.1) h)
  -- the number of vertices of one colour
  have hcard : Fintype.card C = 3 * Fintype.card H := by
    have e1 : Fintype.card C = Fintype.card {x : H × Fin 6 // ¬ col x = true} := by
      refine Fintype.card_congr ⟨fun x => ⟨τ x.1, by rw [h1, x.2]; decide⟩,
        fun x => ⟨τ x.1, by rw [h1]; simpa using x.2⟩, fun x => Subtype.ext (inv _),
        fun x => Subtype.ext (inv _)⟩
    have e2 := Fintype.card_subtype_compl fun x : H × Fin 6 => col x = true
    have e3 : Fintype.card C ≤ Fintype.card (H × Fin 6) := Fintype.card_subtype_le _
    rw [Fintype.card_prod, Fintype.card_fin] at e2 e3
    change _ = Fintype.card H * 6 - Fintype.card C at e2
    omega
  -- all choices have the same sign
  let a : H → Bool := fun _ => true
  have hsame : Perm.sign (ρ c) = Perm.sign (ρ a) := by
    have hcube : ((ρ a)⁻¹ * ρ c) ^ 3 = 1 := by
      ext x : 1
      apply Subtype.ext
      have e : ∀ y : C, (((ρ a)⁻¹ * ρ c) y).1 = mate a (mate c y.1) := fun y => by
        rw [Perm.mul_apply, hρi, hρ, inv]
      rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply, e, e, e, Perm.one_apply]
      obtain ⟨⟨h, i⟩, _⟩ := x
      have k1 : ∀ i, ma (ma i) = i := by decide
      have k2 : ∀ i, ma (mb (ma (mb (ma (mb i))))) = i := by decide
      cases hc : c h <;> simp [mate, a, hc, k1, k2]
    have h4 := congrArg Perm.sign hcube
    rw [map_pow, map_one, Int.units_pow_eq_pow_mod_two, map_mul, map_inv] at h4
    simp only [Nat.reduceMod, pow_one] at h4
    exact (inv_mul_eq_one.1 h4).symm
  -- the choice that uses the doubled edges
  have ha : Perm.sign (ρ a) = -1 := by
    have hsq : (ρ a) ^ 2 = 1 := by
      ext x : 1
      apply Subtype.ext
      have e : ∀ y, mate a y = mA y := fun _ => rfl
      rw [pow_two, Perm.mul_apply, hρ, hρ, e, e, hA, inv, mA_mA]; rfl
    have hs : (ρ a).support = univ := by
      ext x; simp only [Perm.mem_support, mem_univ, iff_true]; exact hfix a x
    rw [sign_sq hsq, hs, Finset.card_univ, hcard]
    exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  -- cycles and components
  let r : H × Fin 6 → C := fun x => if h : col x = true then ⟨x, h⟩ else
    ⟨mate c x, by rw [hm]; simpa using h⟩
  have hr1 : ∀ x (h : col x = true), r x = ⟨x, h⟩ := fun x h => dif_pos h
  have hr2 : ∀ x (h : ¬ col x = true), (r x).1 = mate c x := fun x h =>
    congrArg Subtype.val (dif_neg h)
  have hτc : ∀ x, col x = true → (ρ c).SameCycle (r (τ x)) (r x) := by
    intro x hx
    have h4 : ρ c (r (τ x)) = r x := by
      apply Subtype.ext
      rw [hρ, hr2 _ (by rw [h1, hx]; decide), mate_mate, inv, hr1 x hx]
    rw [← h4]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hstep : ∀ x y, (fac inv ne c).Adj x y → (ρ c).SameCycle (r x) (r y) := by
    rintro x y (rfl | rfl)
    · by_cases hx : col x = true
      · exact (hτc x hx).symm
      · have := hτc (τ x) (by rw [h1]; simpa using hx)
        rwa [inv] at this
    · have h4 : r (mate c x) = r x := by
        apply Subtype.ext
        by_cases hx : col x = true
        · rw [hr2 _ (by rw [hm, hx]; decide), mate_mate, hr1 x hx]
        · rw [hr1 _ (by rw [hm]; simpa using hx), hr2 x hx]
      rw [h4]
  have hrs : ∀ x y, (fac inv ne c).Reachable x y → (ρ c).SameCycle (r x) (r y) := by
    rintro x y ⟨p⟩
    induction p with
    | nil => exact Perm.SameCycle.refl _ _
    | cons hab _ ih => exact (hstep _ _ hab).trans ih
  have hpow : ∀ (n : ℕ) (x : C), (fac inv ne c).Reachable x.1 (((ρ c) ^ n) x).1 := by
    intro n
    induction n with
    | zero => intro x; exact Reachable.refl _
    | succ n ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, hρ]
      refine (ih x).trans ?_
      exact (show (fac inv ne c).Adj _ (mate c _) from Or.inr rfl).reachable.trans
        (show (fac inv ne c).Adj _ (τ _) from Or.inl rfl).reachable
  have hrr : ∀ x, (fac inv ne c).Reachable x (r x).1 := by
    intro x
    by_cases hx : col x = true
    · rw [hr1 x hx]
    · rw [hr2 x hx]; exact (show (fac inv ne c).Adj x (mate c x) from Or.inr rfl).reachable
  have hsr : ∀ x y, (ρ c).SameCycle (r x) (r y) → (fac inv ne c).Reachable x y := by
    intro x y h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have := hpow n (r x)
    rw [hn] at this
    exact (hrr x).trans (this.trans (hrr y).symm)
  by_contra huv
  have h5 := sign_two (hfix c) (u := r u) (v := r v) (fun h => huv (hsr _ _ h)) fun x => by
    have hx : r x.1 = x := hr1 _ x.2
    rcases h3 u v x.1 with h | h | h
    · exact absurd h huv
    · left; rw [← hx]; exact hrs _ _ h
    · right; rw [← hx]; exact hrs _ _ h
  rw [hsame, ha, hcard, Even.neg_one_pow (Nat.even_iff.2 (by omega))] at h5
  exact absurd h5 (by decide)

end Girth6
