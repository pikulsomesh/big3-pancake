import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Combinatorics.Hall.Finite

/-!
# Choosing tile ends (Lemma 11 of Qin, Sun and Wang, arXiv 2612.29200)

`n` gaps lie in a row. A signed permutation puts gap `j` at rank `π j` and turns it over unless
`ε j`. Give gap `j` the width `w j`, measured in tiles. Every tile has two ends, so gap `j` has the ends
`(j, m)` with `m < 2 * w j`. The signed permutation moves the ends; `mv` is the resulting permutation
of the ends. `exists_ends`: the widths can be chosen so that at each boundary between neighbouring
gaps one of the two ends there can be selected, and all selected ends lie on different orbits.

The statement is from the paper. The proof uses the same step, adding tiles so that the number of
orbits grows, but finds the place to add them by linear algebra instead of a cycle in a graph.
-/

namespace Pancake.Tiles
open Finset Equiv

variable {n : ℕ}

abbrev Lab (w : Fin n → ℕ) := Σ j, Fin (2 * w j)

/-- the position of an end after the signed permutation -/
def pos (π : Perm (Fin n)) (ε : Fin n → Bool) (w : Fin n → ℕ) (l : Lab w) : ℕ :=
  (∑ i with π i < π l.1, 2 * w i) + if ε l.1 then l.2.1 else 2 * w l.1 - 1 - l.2.1

variable (π : Perm (Fin n)) (ε : Fin n → Bool) (w : Fin n → ℕ)

theorem inner_lt (l : Lab w) : (if ε l.1 then l.2.1 else 2 * w l.1 - 1 - l.2.1) < 2 * w l.1 := by
  have := l.2.2; split_ifs <;> omega

theorem before_add {i j : Fin n} (h : π i < π j) :
    (∑ k with π k < π i, 2 * w k) + 2 * w i ≤ ∑ k with π k < π j, 2 * w k := by
  rw [add_comm, ← Finset.sum_insert (s := {k | π k < π i}) (f := fun k => 2 * w k) (by simp)]
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hk
  · exact h
  · exact hk.trans h

theorem pos_lt (l : Lab w) : pos π ε w l < ∑ i, 2 * w i := by
  have h1 := inner_lt ε w l
  have : (∑ k with π k < π l.1, 2 * w k) + 2 * w l.1 ≤ ∑ i, 2 * w i := by
    rw [add_comm, ← Finset.sum_insert (s := {k | π k < π l.1}) (f := fun k => 2 * w k) (by simp)]
    exact Finset.sum_le_sum_of_subset (subset_univ _)
  unfold pos; omega

theorem pos_lt_of_rank {l l' : Lab w} (h : π l'.1 < π l.1) : pos π ε w l' < pos π ε w l := by
  have h1 := inner_lt ε w l'
  have h2 := before_add π w h
  unfold pos; omega

theorem pos_inj : Function.Injective (pos π ε w) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  rcases lt_trichotomy (π i) (π j) with g | g | g
  · exact absurd h (pos_lt_of_rank π ε w (l' := ⟨i, a⟩) (l := ⟨j, b⟩) g).ne
  · obtain rfl := π.injective g
    have := a.2; have := b.2
    simp only [pos, Nat.add_left_cancel_iff] at h
    congr 1; apply Fin.ext
    split_ifs at h <;> omega
  · exact absurd h (pos_lt_of_rank π ε w (l' := ⟨j, b⟩) (l := ⟨i, a⟩) g).ne'

noncomputable def posE : Lab w ≃ Fin (∑ i, 2 * w i) :=
  Equiv.ofBijective (fun l => ⟨pos π ε w l, pos_lt π ε w l⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b h => pos_inj π ε w (by simpa using h), by simp⟩

/-- where the ends go: `mv l` is the end that was where `l` is afterwards -/
noncomputable def mv : Perm (Lab w) := (posE π ε w).trans (posE 1 (fun _ => true) w).symm

theorem pos_mv (l : Lab w) : pos 1 (fun _ => true) w (mv π ε w l) = pos π ε w l := by
  have : posE 1 (fun _ => true) w (mv π ε w l) = posE π ε w l := by simp [mv]
  simpa [posE] using congrArg Fin.val this

/-! ### Adding tiles -/

/-- `z` is before the place next to the end at position `y`, seen from its outer side -/
def Bef (z y : ℕ) : Prop := z < y ∨ (z = y ∧ y % 2 = 0)
instance (z y) : Decidable (Bef z y) := by unfold Bef; infer_instance

variable {w} (χ : Lab w → ℕ)
/-- add `χ l` tiles next to the end `l`, on the outer side, in the same gap -/
def wid (j : Fin n) : ℕ := w j + ∑ m : Fin (2 * w j), χ ⟨j, m⟩

def shift (l : Lab w) : ℕ := l.2.1 + 2 * ∑ m : Fin (2 * w l.1) with Bef m.1 l.2.1, χ ⟨l.1, m⟩

theorem shift_lt (l : Lab w) : shift χ l < 2 * wid χ l.1 := by
  have : ∑ m : Fin (2 * w l.1) with Bef m.1 l.2.1, χ ⟨l.1, m⟩ ≤ ∑ m : Fin (2 * w l.1), χ ⟨l.1, m⟩ :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  have := l.2.2
  unfold shift wid; omega

/-- the old ends among the new ones -/
def old (l : Lab w) : Lab (wid χ) := ⟨l.1, ⟨shift χ l, shift_lt χ l⟩⟩

theorem sum_even (s : Finset (Fin n)) : (∑ i ∈ s, 2 * w i) % 2 = 0 := by
  rw [← Finset.mul_sum]; omega

theorem pos_old (l : Lab w) : pos π ε (wid χ) (old χ l) =
    pos π ε w l + 2 * ∑ l' with Bef (pos π ε w l') (pos π ε w l), χ l' := by
  obtain ⟨j, m⟩ := l
  have hm := m.2
  -- split the sum by gaps
  have split : (∑ l' : Lab w with Bef (pos π ε w l') (pos π ε w ⟨j, m⟩), χ l') =
      (∑ i with π i < π j, ∑ k : Fin (2 * w i), χ ⟨i, k⟩) +
        ∑ k : Fin (2 * w j) with Bef (pos π ε w ⟨j, k⟩) (pos π ε w ⟨j, m⟩), χ ⟨j, k⟩ := by
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter,
      ← Finset.add_sum_erase _ _ (mem_univ j), add_comm]
    congr 1
    · rw [← Finset.add_sum_erase (a := j) univ (fun i => if π i < π j then _ else 0) (mem_univ j)]
      simp only [lt_self_iff_false, ite_false, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      have hne : π i ≠ π j := fun h => (mem_erase.1 hi).1 (π.injective h)
      split_ifs with h
      · refine Finset.sum_congr rfl fun k _ => ite_eq_left (Or.inl ?_)
        exact pos_lt_of_rank π ε w (l' := ⟨i, k⟩) (l := ⟨j, m⟩) h
      · refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
        have := pos_lt_of_rank π ε w (l' := ⟨j, m⟩) (l := ⟨i, k⟩) (lt_of_le_of_ne (not_lt.1 h) hne.symm)
        unfold Bef; omega
    · rw [Finset.sum_filter]
  rw [split]
  have e := sum_even (w := w) ({i | π i < π j} : Finset (Fin n))
  have hs : (∑ i with π i < π j, 2 * wid χ i) = (∑ i with π i < π j, 2 * w i) +
      2 * ∑ i with π i < π j, ∑ k : Fin (2 * w i), χ ⟨i, k⟩ := by
    simp only [wid, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : pos π ε (wid χ) (old χ ⟨j, m⟩) = (∑ i with π i < π j, 2 * wid χ i) +
    if ε j then shift χ ⟨j, m⟩ else 2 * wid χ j - 1 - shift χ ⟨j, m⟩ := rfl
  have h2 : ∀ k, pos π ε w ⟨j, k⟩ = (∑ i with π i < π j, 2 * w i) +
    if ε j then k.1 else 2 * w j - 1 - k.1 := fun k => rfl
  rw [h1, hs, h2 m]
  cases hε : ε j
  · -- turned over
    have part : (∑ k : Fin (2 * w j) with Bef k.1 m.1, χ ⟨j, k⟩) +
        (∑ k : Fin (2 * w j) with Bef (pos π ε w ⟨j, k⟩) (pos π ε w ⟨j, m⟩), χ ⟨j, k⟩) =
        ∑ k : Fin (2 * w j), χ ⟨j, k⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun k : Fin (2 * w j) => Bef k.1 m.1)]
      congr 1
      apply Finset.sum_congr _ fun _ _ => rfl
      ext k
      have hk := k.2
      simp only [mem_filter, mem_univ, true_and]
      simp only [h2, hε, Bef, Bool.false_eq_true, ite_false]
      omega
    simp only [h2, hε, Bool.false_eq_true, ite_false] at part ⊢
    simp only [shift, wid]
    omega
  · have part : (∑ k : Fin (2 * w j) with Bef (pos π ε w ⟨j, k⟩) (pos π ε w ⟨j, m⟩), χ ⟨j, k⟩) =
        ∑ k : Fin (2 * w j) with Bef k.1 m.1, χ ⟨j, k⟩ := by
      apply Finset.sum_congr _ fun _ _ => rfl
      ext k
      simp only [mem_filter, mem_univ, true_and]
      simp only [h2, hε, Bef, ite_true]
      omega
    simp only [h2, hε, ite_true] at part ⊢
    simp only [shift]
    omega

/-- If moving the marks along does not change how many there are before any place, the old ends move as
before. -/
theorem mv_old (h : ∀ z, ∑ l with Bef (pos 1 (fun _ => true) w l) z, χ ((mv π ε w).symm l) =
    ∑ l with Bef (pos 1 (fun _ => true) w l) z, χ l) (l : Lab w) :
    mv π ε (wid χ) (old χ l) = old χ (mv π ε w l) := by
  apply pos_inj 1 (fun _ => true)
  rw [pos_mv, pos_old, pos_old, pos_mv, ← h]
  congr 2
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp (mv π ε w)
    (fun l' => if Bef (pos 1 (fun _ => true) w l') (pos π ε w l) then χ ((mv π ε w).symm l') else 0)]
  simp only [pos_mv, Equiv.symm_apply_apply]

theorem old_inj : Function.Injective (old χ) := by
  intro a b h
  have h1 := pos_old 1 (fun _ => true) χ a
  have h2 := pos_old 1 (fun _ => true) χ b
  rw [h] at h1
  apply pos_inj 1 (fun _ => true) w
  by_contra hne
  have mono : ∀ x y : ℕ, x < y → (∑ l' with Bef (pos 1 (fun _ => true) w l') x, χ l') ≤
      ∑ l' with Bef (pos 1 (fun _ => true) w l') y, χ l' := by
    intro x y hxy
    apply Finset.sum_le_sum_of_subset
    intro l'; simp only [mem_filter, mem_univ, true_and]; unfold Bef; omega
  rcases lt_or_gt_of_ne hne with g | g <;> have := mono _ _ g <;> omega

/-! ### Orbits and boundaries -/

variable {r : ℕ} {w : Fin (r + 1) → ℕ} (hw : ∀ j, 0 < w j)

/-- the two ends at the boundary between the gaps `b` and `b + 1`: the last end of gap `b` (`false`) and
the first end of gap `b + 1` (`true`) -/
def bd (p : Fin r × Bool) : Lab w :=
  if p.2 then ⟨p.1.succ, ⟨0, by have := hw p.1.succ; omega⟩⟩
  else ⟨p.1.castSucc, ⟨2 * w p.1.castSucc - 1, by have := hw p.1.castSucc; omega⟩⟩

theorem bd_inj : Function.Injective (bd hw) := by
  rintro ⟨b, s⟩ ⟨b', s'⟩ h
  have h1 := congrArg (fun l : Lab w => l.1) h
  have h2 := congrArg (fun l : Lab w => l.2.1) h
  have := hw b.castSucc; have := hw b'.castSucc
  cases s <;> cases s' <;> simp [bd] at h1 h2 ⊢
  · exact h1
  · omega
  · omega
  · exact h1

theorem pos_bd (b : Fin r) : pos 1 (fun _ => true) w (bd hw (b, true)) % 2 = 0 ∧
    pos 1 (fun _ => true) w (bd hw (b, true)) = pos 1 (fun _ => true) w (bd hw (b, false)) + 1 := by
  have h0 := hw b.castSucc
  have e := sum_even (w := w) ({i | i < b.succ} : Finset (Fin (r + 1)))
  have h : (∑ i with i < b.succ, 2 * w i) = 2 * w b.castSucc + ∑ i with i < b.castSucc, 2 * w i := by
    rw [← Finset.sum_insert (s := {k | k < b.castSucc}) (f := fun k => 2 * w k) (by simp)]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  have h1 : pos 1 (fun _ => true) w (bd hw (b, true)) = ∑ i with i < b.succ, 2 * w i := by
    simp [pos, bd]
  have h2 : pos 1 (fun _ => true) w (bd hw (b, false)) =
      (∑ i with i < b.castSucc, 2 * w i) + (2 * w b.castSucc - 1) := by
    simp [pos, bd]
  omega

/-- `D b` enters at the first end after boundary `b` and leaves at the last end before it -/
def src (D : Fin r → ℤ) (l : Lab w) : ℤ :=
  ∑ b, D b * ((if l = bd hw (b, true) then 1 else 0) - (if l = bd hw (b, false) then 1 else 0))

theorem src_bd (D : Fin r → ℤ) (b : Fin r) (s : Bool) :
    src hw D (bd hw (b, s)) = if s then D b else - D b := by
  unfold src
  rw [Finset.sum_eq_single b]
  · cases s <;> simp [(bd_inj hw).eq_iff]
  · intro b' _ hb
    simp [(bd_inj hw).eq_iff, hb.symm]
  · simp

theorem src_zero (D : Fin r → ℤ) {l : Lab w} (h : ∀ p, l = bd hw p → D p.1 = 0) :
    src hw D l = 0 := by
  unfold src
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h1 : l = bd hw (b, true)
  · rw [h _ h1, zero_mul]
  by_cases h2 : l = bd hw (b, false)
  · rw [h _ h2, zero_mul]
  simp [h1, h2]

theorem src_before (D : Fin r → ℤ) (z : ℕ) :
    ∑ l with Bef (pos 1 (fun _ => true) w l) z, src hw D l = 0 := by
  unfold src
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have ⟨h1, h2⟩ := pos_bd hw b
  have : Bef (pos 1 (fun _ => true) w (bd hw (b, true))) z ↔
      Bef (pos 1 (fun _ => true) w (bd hw (b, false))) z := by unfold Bef; omega
  simp only [mem_filter, mem_univ, true_and, this, sub_self, mul_zero]

theorem shift_sum (f : ℕ → ℤ) (L : ℕ) :
    ∑ m ∈ range L, (m : ℤ) * f (m + 2) - ∑ m ∈ range L, (m : ℤ) * f (m + 1) =
      L * f (L + 1) - ∑ m ∈ range L, f (m + 2) := by
  induction L with
  | zero => simp
  | succ L ih => simp only [Finset.sum_range_succ]; push_cast; linarith

/-- If a source sums to zero along every orbit, it comes from marks, and every orbit has an end
without mark. -/
theorem exists_marks {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (d : α → ℤ)
    (h : ∀ x, ∑ m ∈ range (orderOf σ), d ((σ ^ m) x) = 0) :
    ∃ χ : α → ℕ, (∀ x, (χ (σ x) : ℤ) - χ x = orderOf σ * d (σ x)) ∧
      ∀ x, ∃ y, σ.SameCycle x y ∧ χ y = 0 := by
  classical
  let ψ : α → ℤ := fun x => ∑ m ∈ range (orderOf σ), (m : ℤ) * d ((σ ^ (m + 1)) x)
  have hψ : ∀ x, ψ (σ x) - ψ x = orderOf σ * d (σ x) := by
    intro x
    have h1 := shift_sum (fun m => d ((σ ^ m) x)) (orderOf σ)
    have h2 : ∀ m, (σ ^ (m + 1)) (σ x) = (σ ^ (m + 2)) x := fun m => by
      rw [← Perm.mul_apply, ← pow_succ]
    have h3 : ∑ m ∈ range (orderOf σ), d ((σ ^ (m + 2)) x) = 0 := by
      rw [← h ((σ ^ 2) x)]
      exact Finset.sum_congr rfl fun m _ => by rw [← Perm.mul_apply, ← pow_add]
    have h4 : (σ ^ (orderOf σ + 1)) x = σ x := by rw [pow_succ, pow_orderOf_eq_one, one_mul]
    simp only [ψ, h2]
    rw [h1, h3, h4, sub_zero]
  let C : α → Finset α := fun x => {y | σ.SameCycle x y}
  have hC : ∀ x, (C x).Nonempty := fun x => ⟨x, by simp [C, Perm.SameCycle.refl]⟩
  let mn : α → ℤ := fun x => (C x).inf' (hC x) ψ
  have hmn : ∀ x y, σ.SameCycle x y → mn x = mn y := by
    intro x y hxy
    have : C x = C y := by
      ext z; simp only [C, mem_filter, mem_univ, true_and]
      exact ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩
    simp only [mn, this]
  have le : ∀ x, mn x ≤ ψ x := fun x => Finset.inf'_le _ (by simp [C, Perm.SameCycle.refl])
  refine ⟨fun x => (ψ x - mn x).toNat, fun x => ?_, fun x => ?_⟩
  · have h1 := le x; have h2 := le (σ x)
    have h3 := hmn x (σ x) (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl σ x))
    have h4 := hψ x
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), ← h4]; omega
  · obtain ⟨y, h1, h2⟩ := Finset.exists_mem_eq_inf' (hC x) ψ
    simp only [C, mem_filter, mem_univ, true_and] at h1
    refine ⟨y, h1, ?_⟩
    have : mn y = ψ y := by rw [← hmn x y h1]; exact h2
    simp [this]

include hw in
theorem wid_pos (χ : Lab w → ℕ) (j) : 0 < wid χ j := by have := hw j; unfold wid; omega

theorem old_bd (χ : Lab w → ℕ) (p : Fin r × Bool) (h : χ (bd hw p) = 0) :
    old χ (bd hw p) = bd (wid_pos hw χ) p := by
  obtain ⟨b, s⟩ := p
  cases s
  · have h0 := hw b.castSucc
    have : ∑ m : Fin (2 * w b.castSucc) with Bef m.1 (2 * w b.castSucc - 1), χ ⟨b.castSucc, m⟩ =
        ∑ m : Fin (2 * w b.castSucc), χ ⟨b.castSucc, m⟩ := by
      apply Finset.sum_subset (subset_univ _)
      intro m _ hm
      have : m = ⟨2 * w b.castSucc - 1, by omega⟩ := by
        have := m.2
        simp only [mem_filter, mem_univ, true_and] at hm
        unfold Bef at hm
        apply Fin.ext; simp only; omega
      rw [this]; exact h
    have e : shift χ ⟨b.castSucc, ⟨2 * w b.castSucc - 1, by omega⟩⟩ = 2 * wid χ b.castSucc - 1 := by
      simp only [shift, this, wid]; omega
    show (⟨b.castSucc, _⟩ : Lab (wid χ)) = ⟨b.castSucc, _⟩
    congr 1; exact Fin.ext e
  · have : ∑ m : Fin (2 * w b.succ) with Bef m.1 0, χ ⟨b.succ, m⟩ = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have : m = ⟨0, by have := hw b.succ; omega⟩ := by
        simp only [mem_filter, mem_univ, true_and] at hm
        unfold Bef at hm
        apply Fin.ext; simp only; omega
      rw [this]; exact h
    have e : shift χ ⟨b.succ, ⟨0, by have := hw b.succ; omega⟩⟩ = 0 := by
      simp only [shift, this]
    show (⟨b.succ, _⟩ : Lab (wid χ)) = ⟨b.succ, _⟩
    congr 1; exact Fin.ext e

theorem old_ne_bd (χ : Lab w → ℕ) (p : Fin r × Bool) (h : 0 < χ (bd hw p)) (l : Lab w) :
    old χ l ≠ bd (wid_pos hw χ) p := by
  intro e
  obtain ⟨b, s⟩ := p
  obtain ⟨j, m⟩ := l
  cases s
  · have hj : j = b.castSucc := congrArg (fun l => l.1) e
    subst hj
    have e2 : shift χ ⟨b.castSucc, m⟩ = 2 * wid χ b.castSucc - 1 := congrArg (fun l => l.2.1) e
    have h0 := hw b.castSucc
    have hm := m.2
    let t : Fin (2 * w b.castSucc) := ⟨2 * w b.castSucc - 1, by omega⟩
    have h1 : (∑ k : Fin (2 * w b.castSucc) with Bef k.1 m.1, χ ⟨b.castSucc, k⟩) + χ ⟨b.castSucc, t⟩ ≤
        ∑ k : Fin (2 * w b.castSucc), χ ⟨b.castSucc, k⟩ := by
      rw [add_comm, ← Finset.sum_insert (f := fun k => χ ⟨b.castSucc, k⟩)]
      · exact Finset.sum_le_sum_of_subset (subset_univ _)
      · simp only [mem_filter, mem_univ, true_and, t]; unfold Bef; omega
    have h2 : 0 < χ ⟨b.castSucc, t⟩ := h
    simp only [shift, wid] at e2
    omega
  · have hj : j = b.succ := congrArg (fun l => l.1) e
    subst hj
    have e2 : shift χ ⟨b.succ, m⟩ = 0 := congrArg (fun l => l.2.1) e
    simp only [shift] at e2
    have hm : m.1 = 0 := by omega
    have h1 : χ ⟨b.succ, m⟩ ≤ ∑ k : Fin (2 * w b.succ) with Bef k.1 m.1, χ ⟨b.succ, k⟩ :=
      Finset.single_le_sum (f := fun k : Fin (2 * w b.succ) => χ ⟨b.succ, k⟩) (fun _ _ => Nat.zero_le _)
        (by simp only [mem_filter, mem_univ, true_and]; unfold Bef; omega)
    have h2 : m = ⟨0, by have := hw b.succ; omega⟩ := Fin.ext hm
    have h3 : 0 < χ ⟨b.succ, m⟩ := by rw [h2]; exact h
    omega

/-! ### More tiles give more orbits -/

variable (π : Perm (Fin (r + 1))) (ε : Fin (r + 1) → Bool)

abbrev Orb (w : Fin (r + 1) → ℕ) := Quotient (Perm.SameCycle.setoid (mv π ε w))

/-- the orbits that meet a boundary -/
noncomputable def rep : Finset (Orb π ε w) := by
  classical exact univ.image fun p => (⟦bd hw p⟧ : Orb π ε w)

theorem mem_rep (q : Orb π ε w) : q ∈ rep hw π ε ↔ ∃ p, (⟦bd hw p⟧ : Orb π ε w) = q := by
  classical simp [rep]

theorem rep_card_le : (rep hw π ε).card ≤ 2 * r := by
  classical
  have := Finset.card_image_le (s := (univ : Finset (Fin r × Bool)))
    (f := fun p => (⟦bd hw p⟧ : Orb π ε w))
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  unfold rep
  calc _ ≤ r * 2 := by convert this
    _ = 2 * r := mul_comm _ _

theorem pow_old {χ : Lab w → ℕ} (h : ∀ l, mv π ε (wid χ) (old χ l) = old χ (mv π ε w l)) (k : ℕ)
    (l : Lab w) : (mv π ε (wid χ) ^ k) (old χ l) = old χ ((mv π ε w ^ k) l) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, h]

/-- the sum of the source along an orbit -/
noncomputable def flow (D : Fin r → ℤ) (x : Lab w) : ℤ :=
  ∑ m ∈ range (orderOf (mv π ε w)), src hw D ((mv π ε w ^ m) x)

theorem more_orbits (D : Fin r → ℤ) (hD : D ≠ 0) (hf : ∀ x, flow hw π ε D x = 0) :
    ∃ (w' : Fin (r + 1) → ℕ) (hw' : ∀ j, 0 < w' j), (rep hw π ε).card < (rep hw' π ε).card := by
  classical
  obtain ⟨χ, h1, h2⟩ := exists_marks (mv π ε w) (src hw D) hf
  have hmv : ∀ l, mv π ε (wid χ) (old χ l) = old χ (mv π ε w l) := by
    apply mv_old
    intro z
    have h3 := src_before hw D z
    have h4 : ∀ l, (orderOf (mv π ε w) : ℤ) * src hw D l = χ l - χ ((mv π ε w).symm l) := fun l => by
      have := h1 ((mv π ε w).symm l); rw [Equiv.apply_symm_apply] at this; exact this.symm
    have h5 := congrArg ((orderOf (mv π ε w) : ℤ) * ·) h3
    simp only [Finset.mul_sum, h4, Finset.sum_sub_distrib, mul_zero] at h5
    exact_mod_cast (sub_eq_zero.1 h5).symm
  have hsame : ∀ x y, (mv π ε w).SameCycle x y ↔ (mv π ε (wid χ)).SameCycle (old χ x) (old χ y) := by
    intro x y
    constructor
    · intro h
      obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
      exact ⟨k, by rw [zpow_natCast, pow_old π ε hmv, hk]⟩
    · intro h
      obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
      rw [pow_old π ε hmv] at hk
      exact ⟨k, by rw [zpow_natCast]; exact old_inj χ hk⟩
  let g : Orb π ε w → Orb π ε (wid χ) := Quotient.map (old χ) fun x y h => (hsame x y).1 h
  have hg : Function.Injective g := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((hsame x y).2 (Quotient.exact h))
  refine ⟨wid χ, wid_pos hw χ, ?_⟩
  -- a boundary where tiles were added
  obtain ⟨p, hp⟩ : ∃ p, 0 < χ (bd hw p) := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hD
    have ho : (0 : ℤ) < orderOf (mv π ε w) := by exact_mod_cast orderOf_pos _
    have key : ∀ s, 0 < src hw D (bd hw (b, s)) → 0 < χ (bd hw (b, s)) := by
      intro s hs
      have := h1 ((mv π ε w).symm (bd hw (b, s)))
      rw [Equiv.apply_symm_apply] at this
      have := mul_pos ho hs
      omega
    rcases lt_or_gt_of_ne hb with h | h
    · exact ⟨_, key false (by rw [src_bd]; simpa using h)⟩
    · exact ⟨_, key true (by rw [src_bd]; simpa using h)⟩
  -- every old orbit still meets a boundary
  have hsub : (rep hw π ε).image g ⊆ rep (wid_pos hw χ) π ε := by
    intro q hq
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨p, rfl⟩ := (mem_rep hw π ε q).1 hq'
    suffices H : ∃ p', (mv π ε w).SameCycle (bd hw p) (bd hw p') ∧ χ (bd hw p') = 0 by
      obtain ⟨p', h3, h4⟩ := H
      refine (mem_rep _ π ε _).2 ⟨p', ?_⟩
      rw [← old_bd hw χ p' h4]
      exact Quotient.sound ((hsame _ _).1 h3.symm)
    obtain ⟨y, h3, h4⟩ := h2 (bd hw p)
    obtain ⟨k, _, hk⟩ := h3.exists_pow_eq'
    have hex : ∃ k, χ ((mv π ε w ^ k) (bd hw p)) = 0 := ⟨k, by rw [hk, h4]⟩
    have hmin := Nat.find_spec hex
    rcases hn : Nat.find hex with _ | n
    · rw [hn] at hmin
      exact ⟨p, Perm.SameCycle.refl _ _, by simpa using hmin⟩
    · rw [hn] at hmin
      have h5 := Nat.find_min hex (m := n) (by omega)
      have h6 := h1 ((mv π ε w ^ n) (bd hw p))
      rw [← Perm.mul_apply, ← pow_succ'] at h6
      by_contra hno
      have : src hw D ((mv π ε w ^ (n + 1)) (bd hw p)) = 0 := by
        refine src_zero hw D fun p' hp' => ?_
        exact absurd ⟨p', ⟨(n + 1 : ℕ), by rw [zpow_natCast, hp']⟩, by rw [← hp', hmin]⟩ hno
      rw [this, hmin] at h6
      simp at h6
      exact h5 h6
  have hnew : (⟦bd (wid_pos hw χ) p⟧ : Orb π ε (wid χ)) ∉ (rep hw π ε).image g := by
    intro h
    obtain ⟨⟨x⟩, _, h⟩ := Finset.mem_image.1 h
    have h : (mv π ε (wid χ)).SameCycle (old χ x) (bd (wid_pos hw χ) p) := Quotient.exact h
    obtain ⟨k, _, hk⟩ := h.exists_pow_eq'
    rw [pow_old π ε hmv] at hk
    exact old_ne_bd hw χ p hp _ hk
  calc (rep hw π ε).card = ((rep hw π ε).image g).card := (Finset.card_image_of_injective _ hg).symm
    _ < _ := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2
        ⟨_, (mem_rep _ π ε _).2 ⟨p, rfl⟩, hnew⟩)

theorem exists_max : ∃ (w : Fin (r + 1) → ℕ) (hw : ∀ j, 0 < w j),
    ∀ D : Fin r → ℤ, (∀ x, flow hw π ε D x = 0) → D = 0 := by
  by_contra hno
  push Not at hno
  have : ∀ k, ∃ (w : Fin (r + 1) → ℕ) (hw : ∀ j, 0 < w j), k ≤ (rep hw π ε).card := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => 1, fun _ => one_pos, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨w, hw, h⟩ := ih
      obtain ⟨D, h1, h2⟩ := hno w hw
      obtain ⟨w', hw', h3⟩ := more_orbits hw π ε D h2 h1
      exact ⟨w', hw', by omega⟩
  obtain ⟨w, hw, h⟩ := this (2 * r + 1)
  have := rep_card_le hw π ε
  omega

/-! ### Selecting the ends -/

theorem flow_apply (D : Fin r → ℤ) (x : Lab w) : flow hw π ε D (mv π ε w x) = flow hw π ε D x := by
  unfold flow
  have h : ∀ m, (mv π ε w ^ m) (mv π ε w x) = (mv π ε w ^ (m + 1)) x := fun m => by
    rw [pow_succ, Perm.mul_apply]
  simp only [h]
  have h1 := Finset.sum_range_succ (fun m => src hw D ((mv π ε w ^ m) x)) (orderOf (mv π ε w))
  have h2 := Finset.sum_range_succ' (fun m => src hw D ((mv π ε w ^ m) x)) (orderOf (mv π ε w))
  rw [pow_orderOf_eq_one] at h1
  rw [h1] at h2
  simp only [pow_zero] at h2
  linarith

theorem flow_same (D : Fin r → ℤ) {x y : Lab w} (h : (mv π ε w).SameCycle x y) :
    flow hw π ε D x = flow hw π ε D y := by
  obtain ⟨k, hk, rfl⟩ := h.exists_pow_eq'
  clear h hk
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, flow_apply, ih]

/-- **Lemma 11.** For every signed permutation of `r + 1` gaps there are positive widths and a choice of
one end at each of the `r` boundaries, such that the chosen ends lie on different orbits. -/
theorem exists_ends : ∃ (w : Fin (r + 1) → ℕ) (hw : ∀ j, 0 < w j) (s : Fin r → Bool),
    ∀ b b', (mv π ε w).SameCycle (bd hw (b, s b)) (bd hw (b', s b')) → b = b' := by
  classical
  obtain ⟨w, hw, hmax⟩ := exists_max π ε
  let t : Fin r → Finset (Orb π ε w) := fun b => univ.image fun s => (⟦bd hw (b, s)⟧ : Orb π ε w)
  have hall : ∀ S : Finset (Fin r), S.card ≤ (S.biUnion t).card := by
    intro S
    let ext : (S → ℤ) → Fin r → ℤ := fun D b => if h : b ∈ S then D ⟨b, h⟩ else 0
    let F : (S → ℤ) →ₗ[ℤ] (S.biUnion t → ℤ) :=
      { toFun := fun D q => flow hw π ε (ext D) q.1.out
        map_add' := by
          intro D E; funext q
          simp only [flow, src, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [ext]; split_ifs <;> simp; ring
        map_smul' := by
          intro c D; funext q
          simp only [flow, src, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [ext]; split_ifs <;> simp }
    have hF : Function.Injective F := by
      rw [injective_iff_map_eq_zero]
      intro D hD
      have : ext D = 0 := by
        apply hmax
        intro x
        by_cases hx : (⟦x⟧ : Orb π ε w) ∈ S.biUnion t
        · have h1 := congrFun hD ⟨⟦x⟧, hx⟩
          have h2 : (mv π ε w).SameCycle (⟦x⟧ : Orb π ε w).out x :=
            Quotient.exact (Quotient.out_eq (⟦x⟧ : Orb π ε w))
          rw [← flow_same hw π ε _ h2]; exact h1
        · refine Finset.sum_eq_zero fun m _ => src_zero hw _ fun p hp => ?_
          simp only [ext]
          split_ifs with hS
          · refine absurd (Finset.mem_biUnion.2 ⟨p.1, hS, Finset.mem_image.2 ⟨p.2, mem_univ _, ?_⟩⟩) hx
            apply Quotient.sound
            show (mv π ε w).SameCycle (bd hw p) x
            exact Perm.SameCycle.symm ⟨m, by rw [zpow_natCast, hp]⟩
          · rfl
      funext b
      have := congrFun this b.1
      simpa [ext, b.2] using this
    have := LinearMap.finrank_le_finrank_of_injective hF
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe] at this
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  have : ∀ b, ∃ s, (⟦bd hw (b, s)⟧ : Orb π ε w) = f b := fun b => by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.1 (hft b)
    exact ⟨s, hs⟩
  choose s hs using this
  refine ⟨w, hw, s, fun b b' h => hf ?_⟩
  rw [← hs, ← hs]
  exact Quotient.sound h

end Pancake.Tiles
