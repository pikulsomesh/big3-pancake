import Girth6.GraphA
import Girth6.TwoHex
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Coordinates on a group from the cosets of a cyclic subgroup, and the last step from two
partner maps to a Hamilton cycle or path of the Cayley graph. -/

open Finset SimpleGraph Subgroup

namespace TwoGen

variable {G : Type*} [Group G] [Fintype G]

/-- Coset and position: `(q, i)` stands for `q.out * a ^ i`. -/
noncomputable def ce (a : G) (n : ℕ) (h : orderOf a = n) : (G ⧸ zpowers a) × Fin n ≃ G :=
  Equiv.ofBijective (fun x => x.1.out * a ^ (x.2 : ℕ)) (by
    constructor
    · rintro ⟨q, i⟩ ⟨q', j⟩ e
      have key : ∀ (q : G ⧸ zpowers a) (i : ℕ), ((q.out * a ^ i : G) : G ⧸ zpowers a) = q := by
        intro q i
        rw [QuotientGroup.mk_mul_of_mem _ (npow_mem_zpowers a i)]
        exact Quotient.out_eq q
      have e' : q.out * a ^ (i : ℕ) = q'.out * a ^ (j : ℕ) := e
      have h1 : q = q' := by rw [← key q i, ← key q' j, e']
      subst h1
      have h2 := pow_injOn_Iio_orderOf (by rw [h]; exact i.2) (by rw [h]; exact j.2)
        (mul_left_cancel e')
      exact Prod.ext rfl (Fin.ext h2)
    · intro g
      classical
      obtain ⟨⟨k, hk⟩, e⟩ := QuotientGroup.mk_out_eq_mul (zpowers a) g
      have h1 := (zpowers a).inv_mem hk
      rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at h1
      obtain ⟨i, hi, hi'⟩ := h1
      rw [Finset.mem_range, h] at hi
      refine ⟨((g : G ⧸ zpowers a), ⟨i, hi⟩), ?_⟩
      change (g : G ⧸ zpowers a).out * a ^ i = g
      rw [hi', e]; simp)

lemma ce_apply (a : G) (n : ℕ) (h : orderOf a = n) (q : G ⧸ zpowers a) (i : Fin n) :
    ce a n h (q, i) = q.out * a ^ (i : ℕ) := rfl

omit [Fintype G] in
lemma pow_mod {a : G} {n : ℕ} (h : orderOf a = n) (k : ℕ) : a ^ (k % n) = a ^ k := by
  rw [← h, pow_mod_orderOf]

lemma ce_add (a : G) (n : ℕ) [NeZero n] (h : orderOf a = n) (q : G ⧸ zpowers a) (i j : Fin n) :
    ce a n h (q, i + j) = ce a n h (q, i) * a ^ (j : ℕ) := by
  rw [ce_apply, ce_apply, Fin.val_add, mul_assoc, ← pow_add, pow_mod h]

lemma ce_mk (a : G) (n : ℕ) (h : orderOf a = n) (x : (G ⧸ zpowers a) × Fin n) :
    ((ce a n h x : G) : G ⧸ zpowers a) = x.1 := by
  obtain ⟨q, i⟩ := x
  rw [ce_apply, QuotientGroup.mk_mul_of_mem _ (npow_mem_zpowers a i)]
  exact Quotient.out_eq q

omit [Fintype G] in
/-- A function that does not change under right multiplication by generators is constant. -/
lemma const_of_gen [Finite G] {X : Type*} {a b : G} (hgen : closure {a, b} = ⊤) {f : G → X}
    (ha : ∀ g, f (g * a) = f g) (hb : ∀ g, f (g * b) = f g) (x y : G) : f x = f y := by
  have key : ∀ k, ∀ g, f (g * k) = f g := by
    intro k
    have hk : k ∈ closure {a, b} := by rw [hgen]; exact mem_top k
    induction hk using closure_induction with
    | mem k hk =>
      rcases hk with rfl | hk
      · exact ha
      · rw [Set.mem_singleton_iff] at hk; subst hk; exact hb
    | one => intro g; rw [mul_one]
    | mul k l _ _ h1 h2 => intro g; rw [← mul_assoc, h2, h1]
    | inv k _ h1 => intro g; rw [← h1 (g * k⁻¹), inv_mul_cancel_right]
  rw [← key (x⁻¹ * y) x, mul_inv_cancel_left]

lemma coset_const {X : Type*} {a : G} {n : ℕ} [NeZero n] (h : orderOf a = n) {f : G → X}
    (hf : ∀ g, f (g * a) = f g) (q : G ⧸ zpowers a) (i j : Fin n) :
    f (ce a n h (q, i)) = f (ce a n h (q, j)) := by
  have key : ∀ (k : ℕ) g, f (g * a ^ k) = f g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro g; rw [pow_succ, ← mul_assoc, hf, ih]
  rw [ce_apply, ce_apply, key, key]

lemma of_coset_const {X : Type*} {a : G} {n : ℕ} [NeZero n] (h : orderOf a = n) {f : G → X}
    (hf : ∀ q i, f (ce a n h (q, i)) = f (ce a n h (q, 0))) (g : G) : f (g * a) = f g := by
  obtain ⟨⟨q, i⟩, rfl⟩ := (ce a n h).surjective g
  have h1 : ce a n h (q, i) * a = ce a n h (q, i + 1) := by
    rw [ce_add, Fin.val_one', pow_mod h, pow_one]
  rw [h1, hf, hf q i]

/-! ### Partner maps -/

omit [Fintype G] in
/-- `α` and `β` pair off the group along `a`-edges and along `b`-edges. -/
structure Pairing (a b : G) (α β : G → G) : Prop where
  αα : ∀ g, α (α g) = g
  ββ : ∀ g, β (β g) = g
  hα : ∀ g, α g = g * a ∨ g = α g * a
  hβ : ∀ g, β g = g * b ∨ g = β g * b

namespace Pairing
variable {a b : G} {α β : G → G}

/-- The chosen edges. -/
def fac (P : Pairing a b α β) (ha : a ≠ 1) (hb : b ≠ 1) : SimpleGraph G where
  Adj x y := y = α x ∨ y = β x
  symm := ⟨by
    rintro x y (rfl | rfl)
    · left; rw [P.αα]
    · right; rw [P.ββ]⟩
  loopless := ⟨by
    rintro x (h | h)
    · rcases P.hα x with h' | h' <;> rw [← h] at h' <;> exact ha (left_eq_mul.1 h')
    · rcases P.hβ x with h' | h' <;> rw [← h] at h' <;> exact hb (left_eq_mul.1 h')⟩

variable [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
lemma facts (P : Pairing a b α β) (ha : a ≠ 1) (hb : b ≠ 1) (h1 : a ≠ b) (h2 : a * b ≠ 1) :
    P.fac ha hb ≤ mulCayley ({a, b} : Set G) ∧ (P.fac ha hb).IsCycles ∧
      ∀ v, ((P.fac ha hb).neighborSet v).Nonempty := by
  refine ⟨?_, ?_, fun v => ⟨α v, Or.inl rfl⟩⟩
  · intro x y hxy
    refine (mulCayley_adj' _ x y).2 ⟨hxy.ne, ?_⟩
    rcases hxy with rfl | rfl
    · exact ⟨a, by simp, (P.hα x).imp Eq.symm id⟩
    · exact ⟨b, by simp, (P.hβ x).imp Eq.symm id⟩
  · intro x _
    have hs : (P.fac ha hb).neighborSet x = {α x, β x} := by ext y; exact Iff.rfl
    rw [hs, Set.ncard_pair]
    intro h
    have e1 := P.hα x
    have e2 := P.hβ x
    rw [← h] at e2
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact h1 (mul_left_cancel (e1.symm.trans e2))
    · rw [e1, mul_assoc] at e2; exact h2 (left_eq_mul.1 e2)
    · rw [e2, mul_assoc] at e1
      have := left_eq_mul.1 e1
      exact h2 (mul_eq_one_comm.1 this)
    · exact h1 (mul_left_cancel (e1.symm.trans e2))

theorem cycle (P : Pairing a b α β) (ha : a ≠ 1) (hb : b ≠ 1) (h1 : a ≠ b) (h2 : a * b ≠ 1)
    (hc : ∀ x y, (P.fac ha hb).Reachable x y) :
    ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨f1, f2, f3⟩ := P.facts ha hb h1 h2
  exact ⟨1, Girth6.ham_cycle f1 f2 f3 1 (hc 1)⟩

/-- If only constant functions agree on partners, there is a Hamilton cycle. -/
theorem cycle_of_const (P : Pairing a b α β) (ha : a ≠ 1) (hb : b ≠ 1) (h1 : a ≠ b)
    (h2 : a * b ≠ 1) (hc : ∀ f : G → ZMod 2, (∀ x, f (α x) = f x) → (∀ x, f (β x) = f x) →
      ∀ x y, f x = f y) :
    ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  classical
  refine P.cycle ha hb h1 h2 fun x y => ?_
  have key : ∀ u w, (P.fac ha hb).Adj u w →
      ((P.fac ha hb).Reachable x w ↔ (P.fac ha hb).Reachable x u) := fun u w h =>
    ⟨fun h' => h'.trans h.symm.reachable, fun h' => h'.trans h.reachable⟩
  have h3 := hc (fun z => if (P.fac ha hb).Reachable x z then 1 else 0)
    (fun z => by simp only [key z (α z) (Or.inl rfl)])
    (fun z => by simp only [key z (β z) (Or.inr rfl)]) x y
  by_contra h4
  simp [h4] at h3

end Pairing

omit [Fintype G] in
lemma cay_conn {a b : G} (hgen : closure {a, b} = ⊤) [Finite G] :
    (mulCayley ({a, b} : Set G)).Connected := by
  classical
  have : Nonempty G := ⟨1⟩
  refine ⟨fun x y => ?_⟩
  have key : ∀ c ∈ ({a, b} : Set G), ∀ g, (mulCayley ({a, b} : Set G)).Reachable x (g * c)
      = (mulCayley ({a, b} : Set G)).Reachable x g := by
    intro c hc g
    by_cases h : g = g * c
    · rw [← h]
    · have h1 : (mulCayley ({a, b} : Set G)).Adj g (g * c) :=
        (mulCayley_adj' _ _ _).2 ⟨h, c, hc, Or.inl rfl⟩
      exact propext ⟨fun h' => h'.trans h1.symm.reachable, fun h' => h'.trans h1.reachable⟩
  rw [const_of_gen hgen (key a (by simp)) (key b (by simp)) y x]

end TwoGen
