import ShortestLoop.ThmT
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Corollary 2 of Theorem T: the loop `(abac)ᵏ`, and the number of classes with value 1. -/

open Finset Equiv

namespace ShortestLoop

universe u
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- If `ab` is a power of `abac`, the even elements form a cyclic group. -/
lemma cyclic_of_mem (P : Odd3 a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h : a * b ∈ Subgroup.zpowers (a * b * a * c)) : IsCyclic χ.ker := by
  set T := Subgroup.zpowers (a * b * a * c) with hT
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left P.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left P.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left P.c2
  have hac : a * c ∈ T := by
    have := T.mul_mem (T.inv_mem h) (Subgroup.mem_zpowers (a * b * a * c))
    rwa [mul_assoc (a * b), inv_mul_cancel_left] at this
  have haa : ∀ x : G, a * (a * x) = x := fun x => by rw [← mul_assoc, P.a2, one_mul]
  -- `a s` is in `T` for each letter `s`
  have hs : ∀ s ∈ ({a, b, c} : Set G), a * s ∈ T ∧ s * a ∈ T := by
    have inv : ∀ s, s⁻¹ = s → a * s ∈ T → s * a ∈ T := fun s i h => by
      have := T.inv_mem h; rwa [mul_inv_rev, i, ia] at this
    rintro s (rfl | rfl | hs)
    · rw [P.a2]; exact ⟨T.one_mem, T.one_mem⟩
    · exact ⟨h, inv _ ib h⟩
    · rw [show s = c from hs]; exact ⟨hac, inv _ ic hac⟩
  have key : ∀ g : G, (χ g = 1 ∧ g ∈ T) ∨ (χ g = -1 ∧ g * a ∈ T) := by
    intro g
    have hg : g ∈ Subgroup.closure {a, b, c} := by rw [hgen]; trivial
    have step : ∀ g, ((χ g = 1 ∧ g ∈ T) ∨ (χ g = -1 ∧ g * a ∈ T)) → ∀ s ∈ ({a, b, c} : Set G),
        (χ (g * s) = 1 ∧ g * s ∈ T) ∨ (χ (g * s) = -1 ∧ g * s * a ∈ T) := by
      intro g h s hs'
      have hx : χ s = -1 := by
        rcases hs' with rfl | rfl | hs'
        · exact P.xa
        · exact P.xb
        · rw [show s = c from hs']; exact P.xc
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr ⟨by rw [map_mul, h1, hx, one_mul], ?_⟩
        rw [mul_assoc]; exact T.mul_mem h2 (hs s hs').2
      · refine Or.inl ⟨by rw [map_mul, h1, hx]; decide, ?_⟩
        have := T.mul_mem h2 (hs s hs').1
        rwa [mul_assoc, haa] at this
    induction hg using Subgroup.closure_induction_right with
    | one => exact Or.inl ⟨map_one χ, T.one_mem⟩
    | mul_right g _ s hs' h => exact step g h s hs'
    | mul_inv_cancel g _ s hs' h =>
      have : s⁻¹ = s := by
        rcases hs' with rfl | rfl | hs'
        exacts [ia, ib, by rw [show s = c from hs']; exact ic]
      rw [this]; exact step g h s hs'
  have hk : χ.ker ≤ T := fun g hg => by
    rcases key g with h | h
    · exact h.2
    · rw [MonoidHom.mem_ker.1 hg] at h; exact absurd h.1 (by decide)
  exact Subgroup.isCyclic_of_le hk

variable [Fintype G] [DecidableEq G]

/-- **Corollary 2, the loop.** If the even elements do not form a cyclic group, there is a loop with
an even number of steps, namely `(abac)ᵏ` with `k = |abac|`: it has `2k` steps, starts at 1, and
takes a `b`-edge and a `c`-edge in turn. -/
theorem even_loop_exists (P : Odd3 a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hG : ¬ IsCyclic χ.ker) : ∃ π : Perm G, IsLoops a b c χ π ∧ π.IsCycle ∧
      π.support.card = 2 * orderOf (a * b * a * c) ∧
      ∀ i : ℕ, π ((a * b * a * c) ^ i) = (a * b * a * c) ^ i * a * b ∧
        π ((a * b * a * c) ^ i * a * b) = (a * b * a * c) ^ i * a * b * a * c := by
  set t := a * b * a * c with ht
  set k := orderOf t with hk
  have hk0 : 0 < k := orderOf_pos t
  have hne : a * b ∉ Subgroup.zpowers t := fun h => hG (cyclic_of_mem P hgen h)
  let f : Fin (2 * k) → G := fun i => if i.1 % 2 = 0 then t ^ (i.1 / 2) else t ^ (i.1 / 2) * (a * b)
  have finj : Function.Injective f := by
    have h1 : ∀ i j : ℕ, t ^ i ≠ t ^ j * (a * b) := fun i j h => hne <| by
      have : a * b = (t ^ j)⁻¹ * t ^ i := by rw [h, inv_mul_cancel_left]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers t) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers t) _)
    have h2 : ∀ i j : ℕ, i < k → j < k → t ^ i = t ^ j → i = j := fun i j hi hj h =>
      pow_injOn_Iio_orderOf hi hj h
    rintro ⟨i, hi⟩ ⟨j, hj⟩ h
    simp only [f] at h
    apply Fin.ext
    show i = j
    split_ifs at h with h3 h4 h4
    · have := h2 _ _ (by omega) (by omega) h; omega
    · exact absurd h (h1 _ _)
    · exact absurd h.symm (h1 _ _)
    · have := h2 _ _ (by omega) (by omega) (mul_right_cancel h); omega
  let e : Fin (2 * k) ↪ G := ⟨f, finj⟩
  have h2k : 2 ≤ 2 * k := by omega
  let π : Perm G := (finRotate (2 * k)).viaFintypeEmbedding e
  have cyc : (finRotate (2 * k)).IsCycle := isCycle_finRotate_of_le h2k
  have hπ : π.IsCycle := cyc.extendDomain _
  have hcard : π.support.card = 2 * k := by
    have h1 : π.support.card = (finRotate (2 * k)).support.card :=
      Perm.card_support_extend_domain _
    rw [h1, support_finRotate_of_le h2k]; simp
  -- the value on the elements of the loop
  have val : ∀ i : ℕ, π (if i % 2 = 0 then t ^ (i / 2) else t ^ (i / 2) * (a * b))
      = if (i + 1) % 2 = 0 then t ^ ((i + 1) / 2) else t ^ ((i + 1) / 2) * (a * b) := by
    have hred : ∀ i : ℕ, (if i % 2 = 0 then t ^ (i / 2) else t ^ (i / 2) * (a * b))
        = f ⟨i % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      intro i
      have h1 : i % (2 * k) % 2 = i % 2 := Nat.mod_mul_right_mod i 2 k
      have h2 : i % (2 * k) / 2 = i / 2 % k := Nat.mod_mul_right_div_self i 2 k
      have h3 : t ^ (i / 2 % k) = t ^ (i / 2) := pow_mod_orderOf _ _
      simp only [f]
      rw [h1, h2, h3]
    intro i
    rw [hred, hred]
    have h1 : π (e ⟨i % (2 * k), Nat.mod_lt _ (by omega)⟩)
        = e (finRotate (2 * k) ⟨i % (2 * k), Nat.mod_lt _ (by omega)⟩) :=
      Perm.viaFintypeEmbedding_apply_image _ _ _
    refine h1.trans ?_
    show f _ = f _
    congr 1
    obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
    have h3 : ∀ (n : ℕ) (hn : n = m + 1) (j : Fin n),
        ((finRotate n) j).1 = (j.1 + 1) % n := by
      rintro n rfl j
      by_cases hj : j.1 < m
      · rw [coe_finRotate_of_ne_last (fun h => by rw [h] at hj; exact lt_irrefl _ hj),
          Nat.mod_eq_of_lt (by omega)]
      · have : j = Fin.last m := Fin.ext (by have := j.2; simp; omega)
        rw [this, finRotate_last]; simp
    apply Fin.ext
    rw [h3 _ hm]
    show (i % (2 * k) + 1) % (2 * k) = (i + 1) % (2 * k)
    rw [Nat.mod_add_mod]
  have val0 : ∀ i : ℕ, π (t ^ i) = t ^ i * (a * b) := fun i => by
    have := val (2 * i)
    have a1 : (2 * i + 1) % 2 = 1 := by omega
    have a2 : (2 * i + 1) / 2 = i := by omega
    simpa [a1, a2] using this
  have val1 : ∀ i : ℕ, π (t ^ i * (a * b)) = t ^ (i + 1) := fun i => by
    have := val (2 * i + 1)
    have a1 : (2 * i + 1) % 2 = 1 := by omega
    have a2 : (2 * i + 1) / 2 = i := by omega
    have a3 : (2 * i + 1 + 1) % 2 = 0 := by omega
    have a4 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
    simpa [a1, a2, a3, a4] using this
  have xt : χ t = 1 := by simp [ht, P.xa, P.xb, P.xc]
  have next : ∀ i : ℕ, t ^ (i + 1) = t ^ i * (a * b) * a * c := fun i => by
    rw [pow_succ, ht]; simp only [mul_assoc]
  refine ⟨π, ?_, hπ, hcard, fun i => ⟨by rw [val0, ← mul_assoc], ?_⟩⟩
  · intro g hg
    have hr : g ∈ Set.range e := by
      by_contra h
      exact hg (Perm.viaFintypeEmbedding_apply_notMem_range _ _ h)
    obtain ⟨⟨i, hi⟩, rfl⟩ := hr
    show χ (f _) = 1 ∧ (π (f _) = f _ * a * b ∨ π (f _) = f _ * a * c)
    simp only [f]
    split_ifs with h
    · exact ⟨by rw [map_pow, xt, one_pow], Or.inl (by rw [val0, ← mul_assoc])⟩
    · refine ⟨by simp [xt, P.xa, P.xb], Or.inr (by rw [val1, next])⟩
  · rw [show t ^ i * a * b = t ^ i * (a * b) by rw [mul_assoc], val1, next]

/-- **Corollary 2, the form.** If the even elements do not form a cyclic group, the form is not
zero. -/
theorem q_ne_zero (P : Odd3 a b c χ) (O : OddOrders a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hG : ¬ IsCyclic χ.ker) : ∃ x, q P O x = 1 := by
  obtain ⟨π, h1, h2, h3, -⟩ := even_loop_exists P hgen hG
  refine ⟨cls (h1.isZ P), ?_⟩
  rw [q_loops P O h1, parity_isCycle h2, h3, Nat.cast_mul]
  have : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [this, zero_mul, zero_add]

omit [DecidableEq G] in
/-- **Corollary 2, the count.** The dimension of the homology is even, `2 g`, where `g` is the genus
of the surface, and the number `N` of classes with value 1 is `2^(g-1) (2^g - 1)` or
`2^(g-1) (2^g + 1)`. -/
theorem count_classes (P : Odd3 a b c χ) (O : OddOrders a b c) :
    ∃ g, Module.finrank (ZMod 2) (H1 a b c) = 2 * g ∧
      (2 * Nat.card {x : H1 a b c // q P O x = 1} = 2 ^ g * (2 ^ g - 1) ∨
       2 * Nat.card {x : H1 a b c // q P O x = 1} = 2 ^ g * (2 ^ g + 1)) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Finite (H1 a b c) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  haveI : Fintype (H1 a b c) := Fintype.ofFinite _
  have hc : Fintype.card (H1 a b c) = 2 ^ Module.finrank (ZMod 2) (H1 a b c) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  obtain ⟨g, h1, h2⟩ := arf_count (q := q P O) (B := inter P) (q_add P O) (inter_add_left P)
    (fun y h => inter_nondeg P y fun x => by rw [inter_symm]; exact h x) hc
  refine ⟨g, h1, ?_⟩
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]

end ShortestLoop
