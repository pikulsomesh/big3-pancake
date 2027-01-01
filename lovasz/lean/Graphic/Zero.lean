import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Setoid.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! Vectors with sum zero on the classes of an equivalence relation, and alternating cycles. -/

open Module

set_option linter.unusedSectionVars false

namespace Graphic

universe u
variable {𝕜 : Type*} [Field 𝕜] {V : Type u} [Fintype V] [DecidableEq V]

/-- The vector `e_x - e_y`. -/
def edF (𝕜 : Type*) [Field 𝕜] (x y : V) : V → 𝕜 := Pi.single x 1 - Pi.single y 1

local notation "ed" => edF 𝕜

lemma ed_self (x : V) : ed x x = 0 := sub_self _
lemma ed_add (x y z : V) : ed x y + ed y z = ed x z := sub_add_sub_cancel _ _ _
lemma ed_neg (x y : V) : - ed x y = ed y x := neg_sub _ _

lemma ed_ne {x y : V} (h : x ≠ y) : ed x y ≠ 0 := fun h0 => by
  have := congrFun h0 x
  simp [edF, h] at this

/-- The span of the vectors `e_x - e_y` with `x`, `y` in one class. -/
def ZF (𝕜 : Type*) [Field 𝕜] (r : Setoid V) : Submodule 𝕜 (V → 𝕜) :=
  Submodule.span 𝕜 {m | ∃ x y, r x y ∧ m = edF 𝕜 x y}

local notation "Z" => ZF 𝕜

lemma ed_mem {r : Setoid V} {x y : V} (h : r x y) : ed x y ∈ Z r :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

lemma Z_mono {r s : Setoid V} (h : r ≤ s) : Z r ≤ Z s :=
  Submodule.span_le.2 (by rintro _ ⟨x, y, hxy, rfl⟩; exact ed_mem (h hxy))

/-- Vectors `e_x - e_y` in a subspace define an equivalence relation. -/
def ofSub (K : Submodule 𝕜 (V → 𝕜)) : Setoid V where
  r x y := ed x y ∈ K
  iseqv := ⟨fun x => by rw [ed_self]; exact K.zero_mem,
    fun {x y} h => by rw [← ed_neg]; exact K.neg_mem h,
    fun {x y z} h h' => by rw [← ed_add x y z]; exact K.add_mem h h'⟩

lemma le_ofSub {r : Setoid V} {K : Submodule 𝕜 (V → 𝕜)} : r ≤ ofSub K ↔ Z r ≤ K :=
  ⟨fun h => Submodule.span_le.2 (by rintro _ ⟨x, y, hxy, rfl⟩; exact h hxy),
    fun h _ _ hxy => h (ed_mem hxy)⟩

lemma Z_bot : Z (⊥ : Setoid V) = ⊥ := by
  rw [eq_bot_iff]
  exact Submodule.span_le.2 (by
    rintro _ ⟨x, y, hxy, rfl⟩
    have hxy : x = y := hxy
    rw [hxy, ed_self]; exact Submodule.zero_mem _)

lemma Z_sup (r s : Setoid V) : Z (r ⊔ s) = Z r ⊔ Z s :=
  le_antisymm (le_ofSub.1 (sup_le (le_ofSub.2 le_sup_left) (le_ofSub.2 le_sup_right)))
    (sup_le (Z_mono le_sup_left) (Z_mono le_sup_right))

lemma Z_finsup {ι : Type*} (s : Finset ι) (σ : ι → Setoid V) :
    Z (s.sup σ) = s.sup fun i => Z (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, Z_bot]
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, Z_sup, ih]

lemma sum_class {r : Setoid V} {m : V → 𝕜} (hm : m ∈ Z r) (A : V → Prop) [DecidablePred A]
    (hA : ∀ x y, r x y → (A x ↔ A y)) : ∑ x, (if A x then m x else 0) = 0 := by
  induction hm using Submodule.span_induction with
  | mem m h =>
    obtain ⟨x, y, hxy, rfl⟩ := h
    have h1 : ∀ z, (if A z then ed x y z else 0) =
        (if z = x then (if A x then (1 : 𝕜) else 0) else 0) -
          if z = y then (if A x then (1 : 𝕜) else 0) else 0 := by
      intro z
      simp only [edF, Pi.sub_apply, Pi.single_apply]
      by_cases h1 : z = x <;> by_cases h2 : z = y
      · subst h1; subst h2; simp
      · subst h1; simp [h2]
      · subst h2; simp only [h1, hA x z hxy]; by_cases h2 : A z <;> simp [h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_sub_distrib]
    simp
  | zero => simp
  | add m n _ _ h1 h2 =>
    have h3 : ∑ x, (if A x then (m + n) x else 0) =
        ∑ x, (if A x then m x else 0) + ∑ x, (if A x then n x else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by by_cases h : A z <;> simp [h]
    rw [h3, h1, h2, add_zero]
  | smul c m _ h =>
    have h3 : ∑ x, (if A x then (c • m) x else 0) = c * ∑ x, (if A x then m x else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by by_cases h : A z <;> simp [h]
    rw [h3, h, mul_zero]

/-- A vector does not vanish at only one point of a class. -/
lemma partner {r : Setoid V} {m : V → 𝕜} (hm : m ∈ Z r) {x : V} (hx : m x ≠ 0) :
    ∃ y, y ≠ x ∧ r x y ∧ m y ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have h1 := sum_class hm (fun y => r x y)
    fun y z hyz => ⟨fun h => r.trans h hyz, fun h => r.trans h (r.symm hyz)⟩
  rw [Finset.sum_eq_single x] at h1
  · rw [ite_eq_left (r.refl x)] at h1; exact hx h1
  · intro y _ hy
    by_cases hr : r x y
    · rw [ite_eq_left hr]; exact h y hy hr
    · rw [ite_eq_right hr]
  · simp

open Classical in
/-- Restriction to the class of `z`. -/
noncomputable def resF (𝕜 : Type*) [Field 𝕜] (s : Setoid V) (z : V) :
    (V → 𝕜) →ₗ[𝕜] (V → 𝕜) where
  toFun m x := if s z x then m x else 0
  map_add' m n := by funext x; by_cases h : s z x <;> simp [h]
  map_smul' c m := by funext x; by_cases h : s z x <;> simp [h]

local notation "res" => resF 𝕜

lemma res_in {s : Setoid V} {z x : V} (h : s z x) (m : V → 𝕜) : res s z m x = m x := ite_eq_left h
lemma res_out {s : Setoid V} {z x : V} (h : ¬ s z x) (m : V → 𝕜) : res s z m x = 0 := ite_eq_right h

lemma res_ed_in {s : Setoid V} {z x y : V} (hx : s z x) (hy : s z y) :
    res s z (ed x y) = ed x y := by
  funext w
  by_cases h : s z w
  · rw [res_in h]
  · rw [res_out h]
    have h1 : w ≠ x := fun e => h (e ▸ hx)
    have h2 : w ≠ y := fun e => h (e ▸ hy)
    simp [edF, h1, h2]

lemma res_ed_out {s : Setoid V} {z x y : V} (hx : ¬ s z x) (hy : ¬ s z y) :
    res s z (ed x y) = 0 := by
  funext w
  by_cases h : s z w
  · rw [res_in h]
    have h1 : w ≠ x := fun e => hx (e ▸ h)
    have h2 : w ≠ y := fun e => hy (e ▸ h)
    simp [edF, h1, h2]
  · rw [res_out h]; rfl

lemma res_mem {r s : Setoid V} (h : r ≤ s) (z : V) {m : V → 𝕜} (hm : m ∈ Z r) :
    res s z m ∈ Z r := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨x, y, hxy, rfl⟩ := hm
    by_cases hx : s z x
    · rw [res_ed_in hx (s.trans hx (h hxy))]; exact ed_mem hxy
    · rw [res_ed_out hx fun hy => hx (s.trans hy (s.symm (h hxy)))]; exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add m n _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul c m _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- A set that meets every class of `r` and of `s` in no point or in two carries an alternating
cycle, which meets some class of `s` in exactly two points. -/
lemma cycle (r s : Setoid V) {X : Finset V} (hX : X.Nonempty)
    (hr : ∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ r x y) (hs : ∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ s x y) :
    ∃ m ∈ Z r ⊓ Z s, (∀ x ∉ X, m x = 0) ∧ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ s x y ∧ res s x m = ed x y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hX
  choose! R hR1 hR2 hR3 using hr
  choose! S hS1 hS2 hS3 using hs
  let A : ℕ → V := fun n => (fun x => S (R x))^[n] x₀
  have hA : ∀ n, A n ∈ X := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih => simp only [A, Function.iterate_succ_apply']; exact hS1 _ (hR1 _ ih)
  let B : ℕ → V := fun n => R (A n)
  have hB : ∀ n, B n ∈ X := fun n => hR1 _ (hA n)
  have hAB : ∀ n, r (A n) (B n) := fun n => hR3 _ (hA n)
  have nAB : ∀ n, B n ≠ A n := fun n => hR2 _ (hA n)
  have eA : ∀ n, A (n + 1) = S (B n) := fun n => by simp only [A, B, Function.iterate_succ_apply']
  have hBA : ∀ n, s (B n) (A (n + 1)) := fun n => by rw [eA]; exact hS3 _ (hB n)
  have nBA : ∀ n, A (n + 1) ≠ B n := fun n => by rw [eA]; exact hS2 _ (hB n)
  have supp : ∀ {x y : V}, x ∈ X → y ∈ X → ∀ w ∉ X, ed x y w = 0 := by
    intro x y hx hy w hw
    have h1 : w ≠ x := fun e => hw (e ▸ hx)
    have h2 : w ≠ y := fun e => hw (e ▸ hy)
    simp [edF, h1, h2]
  -- a repetition at the smallest distance
  have hex : ∃ d, ∃ i, s (B i) (B (i + d + 1)) ∨ r (A i) (A (i + d + 1)) := by
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite B
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact ⟨d, i, Or.inl (by rw [← hij])⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact ⟨d, j, Or.inl (by rw [hij])⟩
  let d := Nat.find hex
  obtain ⟨i, hi⟩ : ∃ i, s (B i) (B (i + d + 1)) ∨ r (A i) (A (i + d + 1)) := Nat.find_spec hex
  have hmin : ∀ e < d, ∀ k, ¬ s (B k) (B (k + e + 1)) ∧ ¬ r (A k) (A (k + e + 1)) := by
    intro e he k
    have := Nat.find_min hex he
    push Not at this
    exact this k
  have hsum : ∀ (n k : ℕ), ∑ l ∈ Finset.range n, ed (A (k + l + 1)) (B (k + l)) + ed (A k) (B (k + n))
      = ∑ l ∈ Finset.range (n + 1), ed (A (k + l)) (B (k + l)) := by
    intro n k
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1), ← ih, Finset.sum_range_succ]
      simp only [edF, add_assoc]; abel
  rcases hi with hi | hi
  · -- two equal classes of `s`
    have e0 := hsum d (i + 1)
    refine ⟨∑ l ∈ Finset.range (d + 1), ed (A (i + 1 + l)) (B (i + 1 + l)), ⟨?_, ?_⟩, ?_,
      A (i + 1), hA _, B (i + 1 + d), hB _, ?_, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun l _ => ed_mem (hAB _)
    · rw [← e0]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => ed_mem (s.symm (hBA _))) (ed_mem ?_)
      rw [show i + 1 + d = i + d + 1 by ring]
      exact s.trans (s.symm (hBA i)) hi
    · intro w hw
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun l _ => supp (hA _) (hB _) w hw
    · rcases Nat.eq_zero_or_pos d with h | h
      · rw [h]; exact (nAB _).symm
      · intro e
        obtain ⟨e', he'⟩ : ∃ e', d = e' + 1 := ⟨d - 1, by omega⟩
        refine (hmin e' (by omega) (i + 1)).2 ?_
        rw [show i + 1 + e' + 1 = i + 1 + d by omega, e]
        exact r.symm (hAB _)
    · rw [show i + 1 + d = i + d + 1 by ring]
      exact s.trans (s.symm (hBA i)) hi
    · rw [← e0, map_add, map_sum, Finset.sum_eq_zero, zero_add, res_ed_in (s.refl _)]
      · rw [show i + 1 + d = i + d + 1 by ring]
        exact s.trans (s.symm (hBA i)) hi
      · intro l hl
        rw [Finset.mem_range] at hl
        have h1 : ¬ s (A (i + 1)) (B (i + 1 + l)) := fun h => (hmin l hl i).1 (by
          rw [show i + l + 1 = i + 1 + l by ring]; exact s.trans (hBA i) h)
        exact res_ed_out (fun h => h1 (s.trans h (s.symm (hBA _)))) h1
  · -- two equal classes of `r`
    refine ⟨∑ l ∈ Finset.range (d + 1), ed (A (i + l + 1)) (B (i + l)), ⟨?_, ?_⟩, ?_,
      A (i + 1), hA _, B i, hB _, nBA _, s.symm (hBA _), ?_⟩
    · have e1 := hsum (d + 1) i
      rw [Finset.sum_range_succ _ (d + 1), ← eq_sub_iff_add_eq] at e1
      rw [e1, Finset.sum_range_succ']
      have e2 : ∀ m : V → 𝕜, m + ed (A (i + 0)) (B (i + 0)) + ed (A (i + (d + 1))) (B (i + (d + 1)))
          - ed (A i) (B (i + (d + 1))) = m + ed (A (i + (d + 1))) (B i) := by
        intro m; simp only [edF, add_zero]; abel
      rw [e2]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => ed_mem (hAB _)) (ed_mem ?_)
      exact r.trans (r.symm hi) (hAB i)
    · exact Submodule.sum_mem _ fun l _ => ed_mem (s.symm (hBA _))
    · intro w hw
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun l _ => supp (hA _) (hB _) w hw
    · rw [map_sum, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add,
        show i + 0 + 1 = i + 1 from rfl, show i + 0 = i from rfl,
        res_ed_in (s.refl _) (s.symm (hBA _))]
      · intro l hl
        rw [Finset.mem_range] at hl
        have h1 : ¬ s (A (i + 1)) (B (i + (l + 1))) := fun h => (hmin l hl i).1
          (s.trans (hBA i) h)
        exact res_ed_out (fun h => h1 (s.trans h (s.symm (hBA _)))) h1

/-- The cycle inside a nonzero intersection. -/
lemma cycle' {r s : Setoid V} (h : Z r ⊓ Z s ≠ ⊥) :
    ∃ m ∈ Z r ⊓ Z s, ∃ x y, x ≠ y ∧ s x y ∧ res s x m = ed x y := by
  classical
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hm0
  obtain ⟨m', h1, -, x, -, y, -, h2⟩ := cycle (𝕜 := 𝕜) r s (X := Finset.univ.filter fun x => m x ≠ 0)
    ⟨x, by simpa using hx⟩ (fun x hx => by
      obtain ⟨y, h1, h2, h3⟩ := partner hm.1 (by simpa using hx)
      exact ⟨y, by simpa using h3, h1, h2⟩) (fun x hx => by
      obtain ⟨y, h1, h2, h3⟩ := partner hm.2 (by simpa using hx)
      exact ⟨y, by simpa using h3, h1, h2⟩)
  exact ⟨m', h1, x, y, h2⟩

/-- A nonzero intersection does not lie in a subspace that is closed under restriction and
contains no `e_x - e_y`. -/
lemma not_le {r s : Setoid V} {N : Submodule 𝕜 (V → 𝕜)} (h : Z r ⊓ Z s ≠ ⊥)
    (hres : ∀ z, ∀ m ∈ N, res s z m ∈ N) (hN : ∀ x y, x ≠ y → ed x y ∉ N) : ¬ Z r ⊓ Z s ≤ N := by
  intro hle
  obtain ⟨m, hm, x, y, hxy, -, he⟩ := cycle' h
  exact hN x y hxy (he ▸ hres x m (hle hm))

end Graphic
