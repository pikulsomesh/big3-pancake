import Parallel.Core
import Parallel.Window

/-! The general step inside a free window: some strands on different lines, no switched point on them for `L` steps.
Switching cosets of `⟨x⟩` inside the window permutes the strands, and the result is read off from the order in which
the old cycle visits the strands. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C] {x r : C} {S U : Set C}

/-- `S` is switched, and the lines in `U` form one cycle. -/
structure One (x r : C) (S U : Set C) : Prop where
  inv : Inv x S
  line : ∀ g, g * r ∈ U ↔ g ∈ U
  sub : S ⊆ U
  one : ∀ u ∈ U, ∀ v ∈ U, (sw x r S inv).SameCycle u v

namespace One
variable (G : One x r S U)
include G

lemma line_zpow (g : C) (k : ℤ) : g * r ^ k ∈ U ↔ g ∈ U := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, ← mul_assoc, G.line, ih]
  | pred i ih => rw [← ih, ← G.line, mul_assoc, ← zpow_add_one]; simp

lemma line_pow (g : C) (k : ℕ) : g * r ^ k ∈ U ↔ g ∈ U := by
  have := G.line_zpow g k; simpa using this

lemma maps {g : C} (h : g ∈ U) : sw x r S G.inv g ∈ U := by
  by_cases hs : g ∈ S
  · rw [sw_mem G.inv hs, G.line]; exact G.sub ((G.inv g).2 hs)
  · rw [sw_not G.inv hs, G.line]; exact h

lemma maps_pow {g : C} (h : g ∈ U) (k : ℕ) : (sw x r S G.inv ^ k) g ∈ U := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact G.maps ih

lemma runs {g : C} (h : g ∉ U) (n : ℕ) : (sw x r S G.inv ^ n) g = g * r ^ n :=
  run G.inv (d := n) (fun k _ hs => h ((G.line_pow g k).1 (G.sub hs))) n le_rfl

/-- **The step in a free window.** The strands `p i`, `p i * r`, …, lie on different lines and meet no switched
point before the time `L`. Let `τ i` be the strand that the cycle enters next after the strand `i`. If the strands are
permuted by `w k` at the time `k`, where `w k` comes from switching cosets of `⟨x⟩`, and `τ` after all these moves
runs through all strands, then all lines of the strands are on one cycle with the old ones. -/
theorem step [Finite C] {ι : Type*} [Finite ι] (p : ι → C) {L : ℕ}
    (hL : 0 < L) (hLr : L < orderOf r) (sep : ∀ i j (k : ℤ), p i * r ^ k = p j → i = j)
    (free : ∀ i, ∀ k < L, p i * r ^ k ∉ S) (old : ∃ i, p i ∈ U) :
    ∃ τ : ι → ι, (∀ i, p i ∉ U → τ i = i) ∧ (∀ i, p i ∈ U → p (τ i) ∈ U) ∧
      (∀ i j, p i ∈ U → p j ∈ U → ∃ m, τ^[m] i = j) ∧
      ∀ (w : ℕ → ι → ι) (mv : ι → ℕ → Prop), (∀ k, Function.Surjective (w k)) →
        (∀ i k, mv i k → p i * r ^ k * x = p (w k i) * r ^ k ∧ mv (w k i) k) →
        (∀ i k, ¬ mv i k → w k i = i) →
        (∃ i0, ∀ j, ∃ m, (fun i => τ (moves w L i))^[m] i0 = j) →
        ∃ S' U', One x r S' U' ∧ U ⊆ U' ∧ (∀ i, p i ∈ U') ∧
          ∀ y ∈ S', y ∈ S ∨ ∃ i, ∃ k < L, y = p i * r ^ k := by
  classical
  set f := sw x r S G.inv with hf
  have inj : ∀ i j k l, k ≤ L → l < L → p i * r ^ k = p j * r ^ l → i = j ∧ k = l := by
    intro i j k l hk hl h
    have h1 : i = j := by
      apply sep i j ((k : ℤ) - l)
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc, h, mul_inv_cancel_right]
    subst h1
    exact ⟨rfl, pow_injOn_Iio_orderOf (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
      (mul_left_cancel h)⟩
  have H : Win f (fun i k => p i * r ^ k) L := by
    refine ⟨hL, inj, fun i k hk => ?_⟩
    rw [hf, sw_not G.inv (free i k hk), mul_assoc, ← pow_succ]
  obtain ⟨τ, h1, h2, h3⟩ := H.cycle
  simp only [pow_zero, mul_one] at h1 h2
  refine ⟨τ, ?_, ?_, fun i j hi hj => h2 i j (G.one _ hi _ hj), ?_⟩
  · intro i hi
    obtain ⟨n, hn⟩ := (h1 i).exists_nat_pow_eq
    rw [hf, G.runs hi] at hn
    exact (sep i (τ i) n (by rw [zpow_natCast]; exact hn)).symm
  · intro i hi
    obtain ⟨n, hn⟩ := (h1 i).exists_nat_pow_eq
    rw [← hn]; exact G.maps_pow hi n
  · rintro w mv hw hm1 hm2 ⟨i0, htr⟩
    set Q : Set C := {y | ∃ i, ∃ k < L, mv i k ∧ y = p i * r ^ k} with hQ
    set N : Set C := {y | ∃ i, ∃ k : ℤ, y = p i * r ^ k} with hN
    have hQx : ∀ g, g * x ∈ Q ↔ g ∈ Q := by
      intro g
      constructor
      · rintro ⟨j, k, hk, hj, h⟩
        obtain ⟨i, rfl⟩ := hw k j
        have hi : mv i k := by
          by_contra hi; rw [hm2 i k hi] at hj; exact hi hj
        refine ⟨i, k, hk, hi, ?_⟩
        rw [← (hm1 i k hi).1] at h; exact mul_right_cancel h
      · rintro ⟨i, k, hk, hi, rfl⟩
        exact ⟨w k i, k, hk, (hm1 i k hi).2, (hm1 i k hi).1⟩
    have hinv : Inv x (S ∪ Q) := fun g => by simp only [Set.mem_union, G.inv g, hQx]
    have hQN : Q ⊆ N := by
      rintro _ ⟨i, k, -, -, rfl⟩; exact ⟨i, k, by rw [zpow_natCast]⟩
    have hpN : ∀ i, p i ∈ N := fun i => ⟨i, 0, by simp⟩
    have key : ∀ y ∈ U ∪ N, (sw x r (S ∪ Q) hinv).SameCycle (p i0 * r ^ 0) y := by
      intro y hy
      refine h3 (sw x r (S ∪ Q) hinv) w hw ?_ ?_ i0 htr y ?_
      · intro i k hk
        by_cases h : mv i k
        · rw [sw_mem hinv (Or.inr ⟨i, k, hk, h, rfl⟩), (hm1 i k h).1, mul_assoc, ← pow_succ]
        · have h4 : p i * r ^ k ∉ S ∪ Q := by
            rintro (h4 | ⟨j, l, hl, h4, h5⟩)
            · exact free i k hk h4
            · obtain ⟨rfl, rfl⟩ := inj i j k l hk.le hl h5
              exact h h4
          rw [sw_not hinv h4, hm2 i k h, mul_assoc, ← pow_succ]
      · intro y hy
        by_cases h : y ∈ S
        · rw [sw_mem hinv (Or.inl h), hf, sw_mem G.inv h]
        · have h4 : y ∉ S ∪ Q := by
            rintro (h4 | ⟨j, l, hl, -, h5⟩)
            · exact h h4
            · exact hy j l hl h5
          rw [sw_not hinv h4, hf, sw_not G.inv h]
      · simp only [pow_zero, mul_one]
        rcases hy with hy | ⟨i, k, rfl⟩
        · obtain ⟨i, hi⟩ := old
          exact ⟨i, G.one _ hi _ hy⟩
        · refine ⟨i, ?_⟩
          by_cases hi : p i ∈ U
          · exact G.one _ hi _ ((G.line_zpow _ _).2 hi)
          · obtain ⟨j, hj⟩ : ∃ j : ℕ, r ^ k = r ^ j := by
              have h4 := (isOfFinOrder_of_finite r).mem_powers_iff_mem_zpowers.2
                (Subgroup.mem_zpowers_iff.2 ⟨k, rfl⟩)
              obtain ⟨j, hj⟩ := Submonoid.mem_powers_iff _ _ |>.1 h4
              exact ⟨j, hj.symm⟩
            rw [hj, ← G.runs hi, hf]
            exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)
    refine ⟨S ∪ Q, U ∪ N, ⟨hinv, fun g => ?_, Set.union_subset_union G.sub hQN, fun u hu v hv =>
      (key u hu).symm.trans (key v hv)⟩, Set.subset_union_left, fun i => Or.inr (hpN i), ?_⟩
    · simp only [Set.mem_union, G.line g]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨i, k, h⟩
        exact ⟨i, k - 1, by rw [zpow_sub_one, ← mul_assoc, ← h, mul_inv_cancel_right]⟩
      · rintro ⟨i, k, rfl⟩
        exact ⟨i, k + 1, by rw [zpow_add_one, mul_assoc]⟩
    · rintro y (hy | ⟨i, k, hk, -, h⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨i, k, hk, h⟩

end One

section Moves
variable {ι : Type*} {w : ℕ → ι → ι}

lemma moves_idle {a m : ℕ} (h : ∀ k, a ≤ k → k < a + m → w k = id) : moves w (a + m) = moves w a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc]
    show w (a + m) ∘ moves w (a + m) = _
    rw [h (a + m) (by omega) (by omega), ih fun k h1 h2 => h k h1 (by omega)]; rfl

/-- A stretch of length `e` with one move, at its beginning. -/
lemma moves_one {a e : ℕ} (he : 0 < e) (h : ∀ k, a < k → k < a + e → w k = id) :
    moves w (a + e) = w a ∘ moves w a := by
  have h1 := moves_idle (w := w) (a := a + 1) (m := e - 1) fun k h1 h2 => h k (by omega) (by omega)
  rw [show a + 1 + (e - 1) = a + e by omega] at h1
  rw [h1]; rfl

/-- A stretch of length `e` with two moves, at its beginning. -/
lemma moves_two {a e : ℕ} (he : 1 < e) (h : ∀ k, a + 1 < k → k < a + e → w k = id) :
    moves w (a + e) = w (a + 1) ∘ w a ∘ moves w a := by
  have h1 := moves_idle (w := w) (a := a + 2) (m := e - 2) fun k h1 h2 => h k (by omega) (by omega)
  rw [show a + 2 + (e - 2) = a + e by omega] at h1
  rw [h1]; rfl

end Moves

/-- An orbit in a finite set is short. -/
lemma short {ι : Type*} [Fintype ι] (τ : ι → ι) {i j : ι} (h : ∃ m, τ^[m] i = j) :
    j ∈ List.iterate τ i (Fintype.card ι) := by
  classical
  rw [List.mem_iterate]
  have hm := Nat.find_spec h
  refine ⟨Nat.find h, ?_, hm.symm⟩
  by_contra hlt
  push Not at hlt
  have hinj : Function.Injective (fun k : Fin (Nat.find h + 1) => τ^[(k : ℕ)] i) := by
    have main : ∀ a b : ℕ, a < b → b ≤ Nat.find h → τ^[a] i ≠ τ^[b] i := by
      intro a b hab hb heq
      refine Nat.find_min h (show Nat.find h - b + a < Nat.find h by omega) ?_
      rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply, Nat.sub_add_cancel hb]
      exact hm
    intro a b hab
    have ha := a.2
    have hb := b.2
    rcases lt_trichotomy (a : ℕ) b with h1 | h1 | h1
    · exact absurd hab (main a b h1 (by omega))
    · exact Fin.ext h1
    · exact absurd hab.symm (main b a h1 (by omega))
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at this
  omega

end Parallel
