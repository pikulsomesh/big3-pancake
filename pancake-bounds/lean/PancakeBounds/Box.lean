import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Fin

/-!
# Dense sets of tuples contain many grids

Part of Lemma 13 of Qin, Sun and Wang (arXiv 2612.29200). `A` is a set of `r`-tuples with entries in
`Fin k`. A grid takes `b` values, perhaps with repeats, in every coordinate. If `A` has density `δ`, at least
the share `δ ^ (b ^ r)` of all grids lies in `A`. The averaging argument is the paper's.
-/

namespace Pancake.Box
open Finset

variable {k : ℕ}

/-- the grids with all their points in `A` -/
def grids (r b : ℕ) (A : Finset (Fin r → Fin k)) : Finset (Fin r → Fin b → Fin k) :=
  {g | ∀ c : Fin r → Fin b, (fun i => g i (c i)) ∈ A}

theorem power_mean {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) (m : ℕ) (N : ℚ)
    (hN : 0 < N) (hs : (s.card : ℚ) = N) (hm : 0 < m) :
    N * ((∑ i ∈ s, f i) / N) ^ m ≤ ∑ i ∈ s, f i ^ m := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have := pow_sum_div_card_le_sum_pow (s := s) (f := f) hf m
  rw [hs] at this
  refine le_trans (le_of_eq ?_) this
  rw [div_pow, pow_succ N m]; field_simp

/-- the tuples that extend all the first entries `x i` to points of `A` -/
def sect {r b : ℕ} (A : Finset (Fin (r + 1) → Fin k)) (x : Fin b → Fin k) : Finset (Fin r → Fin k) :=
  {y | ∀ i, (Fin.cons (x i) y : Fin (r + 1) → Fin k) ∈ A}

theorem grids_succ (r b : ℕ) (A : Finset (Fin (r + 1) → Fin k)) :
    (grids (r + 1) b A).card = ∑ x : Fin b → Fin k, (grids r b (sect A x)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun g _ => ⟨g 0, Fin.tail g⟩) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [grids, mem_filter, mem_univ, true_and, mem_sigma, sect] at hg ⊢
    intro c i
    have := hg (Fin.cons i c)
    convert this using 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.tail]
  · rintro ⟨x, g⟩ hg
    simp only [grids, mem_filter, mem_univ, true_and, mem_sigma, sect] at hg ⊢
    intro c
    have := hg (Fin.tail c) (c 0)
    convert this using 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.tail]
  · intro g _; simp
  · intro p _; simp

theorem sum_sect (r b : ℕ) (A : Finset (Fin (r + 1) → Fin k)) :
    ∑ x : Fin b → Fin k, (sect A x).card =
      ∑ y : Fin r → Fin k, ({a : Fin k | (Fin.cons a y : Fin (r + 1) → Fin k) ∈ A} : Finset _).card ^ b := by
  have h : ∀ y : Fin r → Fin k,
      ({a : Fin k | (Fin.cons a y : Fin (r + 1) → Fin k) ∈ A} : Finset _).card ^ b =
        ({x : Fin b → Fin k | ∀ i, (Fin.cons (x i) y : Fin (r + 1) → Fin k) ∈ A} : Finset _).card := by
    intro y
    rw [← Fintype.card_piFinset_const]
    congr 1
    ext x; simp [Fintype.mem_piFinset]
  rw [Finset.sum_congr rfl fun y _ => h y]
  simp only [sect, Finset.card_filter]
  exact Finset.sum_comm

theorem sum_fib (r : ℕ) (A : Finset (Fin (r + 1) → Fin k)) :
    ∑ y : Fin r → Fin k, ({a : Fin k | (Fin.cons a y : Fin (r + 1) → Fin k) ∈ A} : Finset _).card =
      A.card := by
  have h := sum_sect r 1 A
  simp only [pow_one] at h
  rw [← h, ← Finset.card_sigma]
  refine Finset.card_bij' (fun p _ => Fin.cons (p.1 0) p.2) (fun g _ => ⟨fun _ => g 0, Fin.tail g⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_sigma, mem_univ, true_and, sect, mem_filter] at h
    exact h 0
  · intro g hg
    simp only [mem_sigma, mem_univ, true_and, sect, mem_filter]
    intro _; simpa using hg
  · rintro ⟨x, y⟩ _
    have : (fun _ => x 0) = x := by funext i; rw [Subsingleton.elim i 0]
    simp [this]
  · intro g _; simp

/-- **Dense sets contain many grids.** -/
theorem grids_card (hk : 0 < k) {b : ℕ} (hb : 0 < b) : ∀ (r : ℕ) (A : Finset (Fin r → Fin k)),
    (k : ℚ) ^ (r * b) * ((A.card : ℚ) / (k : ℚ) ^ r) ^ (b ^ r) ≤ (grids r b A).card
  | 0, A => by
    by_cases h : A = ∅
    · subst h; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h
      have h1 : A.card = 1 := le_antisymm
        ((Finset.card_le_univ A).trans (by simp)) (Finset.card_pos.2 ⟨a, ha⟩)
      have h2 : 0 < (grids 0 b A).card := by
        refine Finset.card_pos.2 ⟨fun i => i.elim0, ?_⟩
        simp only [grids, mem_filter, mem_univ, true_and]
        intro c
        convert ha using 1
      have h3 : (1 : ℚ) ≤ (grids 0 b A).card := by exact_mod_cast h2
      simpa [h1] using h3
  | r + 1, A => by
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have ih := fun x : Fin b → Fin k => grids_card hk hb r (sect A x)
    have hbr : 0 < b ^ r := pow_pos hb r
    -- first average over the first entries
    have h1 := power_mean (univ : Finset (Fin b → Fin k)) (fun x => ((sect A x).card : ℚ) / (k : ℚ) ^ r)
      (fun _ _ => by positivity) (b ^ r) ((k : ℚ) ^ b) (by positivity) (by simp) hbr
    -- then over the rest
    have h2 := power_mean (univ : Finset (Fin r → Fin k)) (fun y =>
      ((({a : Fin k | (Fin.cons a y : Fin (r + 1) → Fin k) ∈ A} : Finset _).card : ℕ) : ℚ))
      (fun _ _ => by positivity) b ((k : ℚ) ^ r) (by positivity) (by simp) hb
    have e1 : (∑ y : Fin r → Fin k,
        ((({a : Fin k | (Fin.cons a y : Fin (r + 1) → Fin k) ∈ A} : Finset _).card : ℕ) : ℚ)) = A.card := by
      exact_mod_cast sum_fib r A
    have e2 : (∑ y : Fin r → Fin k,
        ((({a : Fin k | (Fin.cons a y : Fin (r + 1) → Fin k) ∈ A} : Finset _).card : ℕ) : ℚ) ^ b) =
        ∑ x : Fin b → Fin k, ((sect A x).card : ℚ) := by
      exact_mod_cast (sum_sect r b A).symm
    rw [e1, e2] at h2
    have h3 : ((A.card : ℚ) / (k : ℚ) ^ (r + 1)) ^ b ≤
        (∑ x : Fin b → Fin k, ((sect A x).card : ℚ) / (k : ℚ) ^ r) / (k : ℚ) ^ b := by
      rw [← Finset.sum_div, div_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h2
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, show (r + 1) * b = r * b + b by ring, pow_add]
      field_simp
    calc (k : ℚ) ^ ((r + 1) * b) * ((A.card : ℚ) / (k : ℚ) ^ (r + 1)) ^ (b ^ (r + 1))
        = (k : ℚ) ^ (r * b) * ((k : ℚ) ^ b * (((A.card : ℚ) / (k : ℚ) ^ (r + 1)) ^ b) ^ (b ^ r)) := by
          rw [← pow_mul, ← pow_succ', ← mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ (k : ℚ) ^ (r * b) * ((k : ℚ) ^ b *
            ((∑ x : Fin b → Fin k, ((sect A x).card : ℚ) / (k : ℚ) ^ r) / (k : ℚ) ^ b) ^ (b ^ r)) := by
          gcongr
      _ ≤ (k : ℚ) ^ (r * b) * ∑ x : Fin b → Fin k, (((sect A x).card : ℚ) / (k : ℚ) ^ r) ^ (b ^ r) := by
          gcongr
      _ = ∑ x : Fin b → Fin k, (k : ℚ) ^ (r * b) * (((sect A x).card : ℚ) / (k : ℚ) ^ r) ^ (b ^ r) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ x : Fin b → Fin k, ((grids r b (sect A x)).card : ℚ) := Finset.sum_le_sum fun x _ => ih x
      _ = (grids (r + 1) b A).card := by rw [grids_succ]; push_cast; rfl

/-- grids with a repeated value in some coordinate are rare -/
theorem repeats_card (r b : ℕ) :
    k * ({g : Fin r → Fin b → Fin k | ∃ i, ¬ Function.Injective (g i)} : Finset _).card ≤
      r * b ^ 2 * k ^ (r * b) := by
  classical
  have h1 : ({g : Fin r → Fin b → Fin k | ∃ i, ¬ Function.Injective (g i)} : Finset _) ⊆
      (univ : Finset (Fin r × Fin b × Fin b)).biUnion fun t =>
        if t.2.1 = t.2.2 then ∅ else ({g | g t.1 t.2.1 = g t.1 t.2.2} : Finset (Fin r → Fin b → Fin k)) := by
    intro g hg
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hg
    obtain ⟨i, u, v, h, hne⟩ := hg
    exact Finset.mem_biUnion.2 ⟨(i, u, v), mem_univ _, by simp [hne, h]⟩
  have h2 : ∀ t : Fin r × Fin b × Fin b, k * (if t.2.1 = t.2.2 then ∅ else
      ({g | g t.1 t.2.1 = g t.1 t.2.2} : Finset (Fin r → Fin b → Fin k))).card ≤ k ^ (r * b) := by
    rintro ⟨i, u, v⟩
    split_ifs with h
    · simp
    · -- change the value at `(i, u)` freely
      have : (univ : Finset (Fin k)).card * ({g | g i u = g i v} : Finset (Fin r → Fin b → Fin k)).card ≤
          (univ : Finset (Fin r → Fin b → Fin k)).card := by
        rw [← Finset.card_product]
        refine Finset.card_le_card_of_injOn
          (fun p => Function.update p.2 i (Function.update (p.2 i) u p.1)) (fun _ _ => mem_univ _) ?_
        rintro ⟨a, g⟩ hg ⟨a', g'⟩ hg' e
        simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, true_and, mem_filter] at hg hg'
        have h3 : ∀ j w, ¬ (j = i ∧ w = u) → g j w = g' j w := by
          intro j w hn
          have := congrFun (congrFun e j) w
          by_cases hj : j = i
          · subst hj
            have hw : w ≠ u := fun hw => hn ⟨rfl, hw⟩
            simpa [hw] using this
          · simpa [hj] using this
        have h4 : a = a' := by
          have := congrFun (congrFun e i) u
          simpa using this
        have h5 : g = g' := by
          funext j w
          by_cases hn : j = i ∧ w = u
          · obtain ⟨rfl, rfl⟩ := hn
            rw [hg, hg']; exact h3 _ _ fun hh => h hh.2.symm
          · exact h3 j w hn
        rw [h4, h5]
      simpa [← pow_mul, mul_comm b r] using this
  calc _ ≤ k * ∑ t : Fin r × Fin b × Fin b, (if t.2.1 = t.2.2 then ∅ else
        ({g | g t.1 t.2.1 = g t.1 t.2.2} : Finset (Fin r → Fin b → Fin k))).card :=
        Nat.mul_le_mul_left _ ((Finset.card_le_card h1).trans Finset.card_biUnion_le)
    _ ≤ ∑ t : Fin r × Fin b × Fin b, k ^ (r * b) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => h2 t
    _ = r * b ^ 2 * k ^ (r * b) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]; ring

/-- **Sets without a full box are sparse.** If no grid with `b` different values in every coordinate lies
in `A`, the density `δ` of `A` satisfies `k * δ ^ (b ^ r) ≤ r * b ^ 2`. -/
theorem sparse (hk : 0 < k) {r b : ℕ} (hb : 0 < b) (A : Finset (Fin r → Fin k))
    (h : ∀ g ∈ grids r b A, ∃ i, ¬ Function.Injective (g i)) :
    (k : ℚ) * ((A.card : ℚ) / (k : ℚ) ^ r) ^ (b ^ r) ≤ r * b ^ 2 := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have h1 := grids_card hk hb r A
  have h2 : (grids r b A).card ≤ ({g : Fin r → Fin b → Fin k | ∃ i, ¬ Function.Injective (g i)} :
      Finset _).card := Finset.card_le_card fun g hg => by simpa using h g hg
  have h3 : (k : ℚ) * ({g : Fin r → Fin b → Fin k | ∃ i, ¬ Function.Injective (g i)} : Finset _).card ≤
      r * b ^ 2 * (k : ℚ) ^ (r * b) := by exact_mod_cast repeats_card r b
  have h4 : (k : ℚ) * (grids r b A).card ≤ r * b ^ 2 * (k : ℚ) ^ (r * b) :=
    le_trans (by gcongr) h3
  have h5 : (k : ℚ) ^ (r * b) * (k * ((A.card : ℚ) / (k : ℚ) ^ r) ^ (b ^ r)) ≤
      (k : ℚ) ^ (r * b) * (r * b ^ 2) := by
    calc _ = (k : ℚ) * ((k : ℚ) ^ (r * b) * ((A.card : ℚ) / (k : ℚ) ^ r) ^ (b ^ r)) := by ring
      _ ≤ (k : ℚ) * (grids r b A).card := by gcongr
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left h5 (by positivity)

end Pancake.Box
