import OddOverlap.Lift

/-! The number of cycles of a union of two perfect matchings, modulo 2, from the sign of the
permutation "first matching, then second matching" of one colour class. -/

namespace Reflection

open Equiv SimpleGraph
open Classical

universe u

section
variable {G : Type u} [Fintype G] {φ : G → ℤˣ}

/-- A fixed-point-free pairing of `G` that changes the colour `φ`. -/
structure Mat (φ : G → ℤˣ) (p : G → G) : Prop where
  inv : ∀ x, p (p x) = x
  col : ∀ x, φ (p x) = -φ x

variable {p q r : G → G}

/-- First `q`, then `p`, on the elements of colour 1. -/
def th (P : Mat φ p) (Q : Mat φ q) : Perm {x : G // φ x = 1} where
  toFun x := ⟨p (q x.1), by rw [P.col, Q.col, x.2]; decide⟩
  invFun x := ⟨q (p x.1), by rw [Q.col, P.col, x.2]; decide⟩
  left_inv x := Subtype.ext (by simp [P.inv, Q.inv])
  right_inv x := Subtype.ext (by simp [P.inv, Q.inv])

variable (P : Mat φ p) (Q : Mat φ q) (R : Mat φ r)

lemma th_apply (x) : (th P Q x).1 = p (q x.1) := rfl

lemma th_mul : th P Q * th Q R = th P R := by
  ext x; simp only [Perm.mul_apply, th_apply, Q.inv]

lemma sign_mul3 : Perm.sign (th P R) = Perm.sign (th P Q) * Perm.sign (th Q R) := by
  rw [← th_mul P Q R, map_mul]

lemma sign_cube (h : ∀ x : G, φ x = 1 → p (q (p (q (p (q x))))) = x) : Perm.sign (th P Q) = 1 := by
  have h1 : th P Q ^ 3 = 1 := by
    ext x; simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, th_apply]
    exact h x.1 x.2
  have h2 := congrArg Perm.sign h1
  rw [map_pow, map_one, Int.units_pow_eq_pow_mod_two] at h2
  simpa using h2

/-- The sign counts the components. -/
theorem sign_th (hne : ∀ x, p x ≠ q x) (F : SimpleGraph G)
    (hF : ∀ x y, F.Adj x y ↔ y = p x ∨ y = q x) :
    Perm.sign (th P Q) = (-1) ^ (Fintype.card {x : G // φ x = 1} + Nat.card F.ConnectedComponent) := by
  have u1 : ∀ x, φ x ≠ 1 → φ x = -1 := fun x h => (Int.units_eq_one_or _).resolve_left h
  have hm : ∀ x, φ x ≠ 1 → φ (q x) = 1 := fun x h => by rw [Q.col, u1 x h, neg_neg]
  let r : G → {x : G // φ x = 1} := fun x => if h : φ x = 1 then ⟨x, h⟩ else ⟨q x, hm x h⟩
  have hr1 : ∀ x (h : φ x = 1), r x = ⟨x, h⟩ := fun x h => dif_pos h
  have hr2 : ∀ x (h : φ x ≠ 1), (r x).1 = q x := fun x h => congrArg Subtype.val (dif_neg h)
  have n1 : ∀ x, φ x = 1 → φ (q x) ≠ 1 := fun x h => by rw [Q.col, h]; decide
  have n1' : ∀ x, φ x = 1 → φ (p x) ≠ 1 := fun x h => by rw [P.col, h]; decide
  have hτc : ∀ x, φ x = 1 → (th P Q).SameCycle (r (p x)) (r x) := by
    intro x hx
    have h4 : th P Q (r (p x)) = r x := by
      apply Subtype.ext
      rw [th_apply, hr2 _ (n1' x hx), Q.inv, P.inv, hr1 x hx]
    rw [← h4]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hstep : ∀ x y, F.Adj x y → (th P Q).SameCycle (r x) (r y) := by
    intro x y h
    rcases (hF x y).1 h with rfl | rfl
    · by_cases hx : φ x = 1
      · exact (hτc x hx).symm
      · have := hτc (p x) (by rw [P.col, u1 x hx, neg_neg])
        rwa [P.inv] at this
    · have h4 : r (q x) = r x := by
        apply Subtype.ext
        by_cases hx : φ x = 1
        · rw [hr2 _ (n1 x hx), Q.inv, hr1 x hx]
        · rw [hr1 _ (hm x hx), hr2 x hx]
      rw [h4]
  have hrs : ∀ x y, F.Reachable x y → (th P Q).SameCycle (r x) (r y) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Perm.SameCycle.refl _ _
    | cons hab _ ih => exact (hstep _ _ hab).trans ih
  have hpow : ∀ (n : ℕ) (x : {x : G // φ x = 1}), F.Reachable x.1 (((th P Q) ^ n) x).1 := by
    intro n
    induction n with
    | zero => intro x; exact Reachable.refl _
    | succ n ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, th_apply]
      refine (ih x).trans ?_
      exact ((hF _ _).2 (Or.inr rfl)).reachable.trans ((hF _ _).2 (Or.inl rfl)).reachable
  have hrr : ∀ x, F.Reachable x (r x).1 := by
    intro x
    by_cases hx : φ x = 1
    · rw [hr1 x hx]
    · rw [hr2 x hx]; exact ((hF _ _).2 (Or.inr rfl)).reachable
  have hsr : ∀ x y, (th P Q).SameCycle (r x) (r y) → F.Reachable x y := by
    intro x y h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have := hpow n (r x)
    rw [hn] at this
    exact (hrr x).trans (this.trans (hrr y).symm)
  have hsup : ∀ x, x ∈ (th P Q).support := fun x => Perm.mem_support.2 fun h => by
    have h1 : p (q x.1) = x.1 := congrArg Subtype.val h
    exact hne x.1 (by rw [← h1, P.inv, h1])
  have hcyc : (th P Q).cycleType.card = Nat.card F.ConnectedComponent := by
    haveI : Fintype F.ConnectedComponent := Fintype.ofFinite _
    rw [Perm.cycleType_def, Multiset.card_map, Nat.card_eq_fintype_card, ← Finset.card_univ]
    choose out hout using fun K : F.ConnectedComponent => K.exists_rep
    symm
    refine Finset.card_bij (t := (th P Q).cycleFactorsFinset)
      (fun K _ => (th P Q).cycleOf (r (out K))) ?_ ?_ ?_
    · exact fun K _ => Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (hsup _)
    · intro K _ K' _ h
      have h3 := hsr _ _ ((Perm.sameCycle_iff_cycleOf_eq_of_mem_support (hsup _) (hsup _)).2 h)
      rw [← hout K, ← hout K']
      exact ConnectedComponent.sound h3
    · intro g hg
      obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hg).1.nonempty_support
      refine ⟨F.connectedComponentMk x.1, Finset.mem_univ _, ?_⟩
      rw [Perm.cycle_is_cycleOf hx hg]
      apply Perm.SameCycle.cycleOf_eq
      have h3 := hrs _ _ (ConnectedComponent.exact (hout (F.connectedComponentMk x.1)))
      rwa [hr1 x.1 x.2] at h3
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, hcyc]
  congr 2
  rw [← Finset.card_univ]
  congr 1
  ext x; simp only [hsup x, Finset.mem_univ]

/-- A permutation that keeps a set `A` and its copy under a conjugation, and is the identity
elsewhere, is even. -/
lemma sign_double {α : Type*} [Fintype α] [DecidableEq α] {ρ s : Perm α} {A B : α → Prop}
    (hAB : ∀ x, A x → ¬ B x) (hs : ∀ x, B (s x) ↔ A x) (hA : ∀ x, A (ρ x) ↔ A x)
    (hc : ∀ x, ρ (s x) = s (ρ x)) (ho : ∀ x, ¬ A x → ¬ B x → ρ x = x) : Perm.sign ρ = 1 := by
  let σ : Perm α := Perm.ofSubtype (ρ.subtypePerm hA)
  have s1 : ∀ x, A x → σ x = ρ x := fun x h => by
    simp only [σ]; rw [Perm.ofSubtype_apply_of_mem _ h]; rfl
  have s2 : ∀ x, ¬ A x → σ x = x := fun x h => Perm.ofSubtype_apply_of_not_mem _ h
  have e : ρ = σ * (s * σ * s⁻¹) := by
    ext x
    obtain ⟨y, rfl⟩ := s.surjective x
    have hi : s⁻¹ (s y) = y := s.symm_apply_apply y
    simp only [Perm.mul_apply, hi]
    by_cases h : A y
    · have h1 : B (s y) := (hs y).2 h
      rw [s1 y h, s2, hc]
      exact fun h2 => hAB _ h2 ((hs _).2 ((hA y).2 h))
    · rw [s2 y h]
      by_cases h2 : A (s y)
      · rw [s1 _ h2]
      · rw [s2 _ h2, ho _ h2 fun h3 => h ((hs y).1 h3)]
  rw [e]
  simp only [map_mul, map_inv]
  have key : ∀ u v : ℤˣ, u * (v * u * v⁻¹) = 1 := by decide
  exact key _ _

end

end Reflection
