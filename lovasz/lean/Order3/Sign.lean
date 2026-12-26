import Order3.Mixed

/-! Theorem U: a component with sites of one kind only cannot exist when `|ac|` is odd, by the signs
of the permutations of its darts. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

/-- The map `f` on `A`, the identity elsewhere. -/
noncomputable def pm (A : Finset G) (f : G → G) (hf : Function.Injective f)
    (h : ∀ g ∈ A, f g ∈ A) : Equiv.Perm G :=
  Equiv.ofBijective (fun g => if g ∈ A then f g else g) (Finite.injective_iff_bijective.1 (by
    intro g g' e
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact hf e
    · exact absurd (e ▸ h g h1) h2
    · exact absurd (e ▸ h g' h2) h1
    · exact e))

variable {A : Finset G} {f : G → G} (hf : Function.Injective f) (h : ∀ g ∈ A, f g ∈ A)

lemma pm_in {g : G} (hg : g ∈ A) : pm A f hf h g = f g := ite_eq_left hg
lemma pm_out {g : G} (hg : g ∉ A) : pm A f hf h g = g := ite_eq_right hg

lemma pm_pow (n : ℕ) :
    (∀ g ∈ A, (pm A f hf h ^ n) g = f^[n] g ∧ f^[n] g ∈ A) ∧
      ∀ g ∉ A, (pm A f hf h ^ n) g = g := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨h1, h2⟩ := ih.1 g hg
      rw [pow_succ', Equiv.Perm.mul_apply, h1, pm_in hf h h2, Function.iterate_succ_apply']
      exact ⟨rfl, h _ h2⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, ih.2 g hg, pm_out hf h hg]

lemma sign_invol {σ : Equiv.Perm G} (h : σ ^ 2 = 1) :
    Equiv.Perm.sign σ = (-1) ^ (σ.support.card / 2) := by
  have h1 := Equiv.Perm.card_fixedPoints σ
  rw [Equiv.Perm.sign_of_pow_two_eq_one h, h1, Equiv.Perm.sum_cycleType,
    Nat.sub_sub_self (Finset.card_le_univ _)]

/-- If an odd iterate of `f` is an involution without fixed points on `A`, the sign is known. -/
lemma pm_sign (n : ℕ) (hn : n % 2 = 1) (h1 : ∀ g ∈ A, f^[n] g ≠ g)
    (h2 : ∀ g ∈ A, f^[n * 2] g = g) :
    2 ∣ A.card ∧ Equiv.Perm.sign (pm A f hf h) = (-1) ^ (A.card / 2) := by
  have hs : (pm A f hf h ^ n).support = A := by
    ext g
    rw [Equiv.Perm.mem_support]
    by_cases hg : g ∈ A
    · rw [((pm_pow hf h n).1 g hg).1]; simp [hg, h1 g hg]
    · rw [(pm_pow hf h n).2 g hg]; simp [hg]
  have hsq : (pm A f hf h ^ n) ^ 2 = 1 := by
    rw [← pow_mul]
    ext g
    by_cases hg : g ∈ A
    · rw [((pm_pow hf h _).1 g hg).1, h2 g hg]; simp
    · rw [(pm_pow hf h _).2 g hg]; simp
  refine ⟨hs ▸ Equiv.Perm.two_dvd_card_support hsq, ?_⟩
  have h3 := sign_invol hsq
  rw [hs, map_pow, Int.units_pow_eq_pow_mod_two, hn, pow_one] at h3
  exact h3

lemma cube_one {e : ℤˣ} (h : e ^ 3 = 1) : e = 1 := by
  rw [Int.units_pow_eq_pow_mod_two] at h; simpa using h

/-- A permutation all of whose cycles have the same even length, an odd number of them. -/
lemma sign_regular {σ : Equiv.Perm G} {n q : ℕ} (hn : n % 2 = 0) (hn0 : 0 < n) (hq : q % 2 = 1)
    (h1 : σ ^ n = 1) (h2 : ∀ g ∈ σ.support, ∀ i : ℕ, (σ ^ i) g = g → n ∣ i)
    (h3 : σ.support.card = n * q) : Equiv.Perm.sign σ = -1 := by
  have h4 : ∀ m ∈ σ.cycleType, m = n := by
    intro m hm
    have h5 : m ∣ n := (Equiv.Perm.dvd_of_mem_cycleType hm).trans (orderOf_dvd_of_pow_eq_one h1)
    obtain ⟨c, τ, rfl, hd, hc, hcm⟩ := Equiv.Perm.mem_cycleType_iff.1 hm
    refine Nat.dvd_antisymm h5 ?_
    have hc' := hc
    obtain ⟨g, hg, -⟩ := hc
    have hτ : τ g = g := (hd g).resolve_left hg
    have key : ∀ i : ℕ, ((c * τ) ^ i) g = (c ^ i) g := by
      intro i
      rw [hd.commute.mul_pow, Equiv.Perm.mul_apply, Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hτ]
    refine h2 g ?_ m ?_
    · rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, hτ]; exact hg
    · rw [key, ← hcm, ← hc'.orderOf, pow_orderOf_eq_one]; rfl
  have h5 := Multiset.eq_replicate_card.2 h4
  have h6 := σ.sum_cycleType
  rw [h5, Multiset.sum_replicate, smul_eq_mul, h3, mul_comm] at h6
  have h7 : σ.cycleType.card = q := Nat.eq_of_mul_eq_mul_left hn0 h6
  rw [Equiv.Perm.sign_of_cycleType, h7, σ.sum_cycleType, h3]
  apply Odd.neg_one_pow
  have h8 : n * q % 2 = 0 := by rw [Nat.mul_mod, hn, zero_mul]; rfl
  rw [Nat.odd_iff]; omega

lemma par (n : ℕ) : ((-1 : ℤˣ)) ^ n = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, ite_eq_left (Nat.even_iff.1 h)]
  · rw [h.neg_one_pow, ite_eq_right (by rw [Nat.odd_iff.1 h]; norm_num)]

end Order3
