import PancakeBounds.Average
import PancakeBounds.FourThirdsProof
import PancakeBounds.Lower
import Mathlib.Analysis.Subadditive

/-!
# The flip rate of repeated stacks

`cost n s` is the least number of prefix flips that sort the stack `s` of `n` pancakes (defined in `Average.lean`).

* `rate_tendsto`: put `k` copies of `s` on top of each other, each with bigger pancakes than the one above it. The least number of flips for them,
  divided by `k`, converges as `k` grows. The limit is `rate n s`.
* `best_tendsto`: let `best n` be the largest rate of a stack of `n` pancakes. Then `best n / n` converges to its supremum `Lstar`.
* `Lstar_le_liminf`, `le_Lstar`, `Lstar_le`: `Lstar` is at most the limit inferior of `P n / n`, and `13 / 12 ≤ Lstar ≤ 4 / 3`.

**This does not show that `P n / n` converges.** `Lstar` may be smaller than the limit inferior of `P n / n`, because the worst stacks need not
look like copies of one small stack. `P_tendsto_iff` says exactly when `P n / n` converges to `Lstar`.

The bounds `13 / 12` and `4 / 3` are theorems of other people: Shapko, and Qin, Sun and Wang (`Lower.lean`, `FourThirdsProof.lean`).
-/

namespace Pancake.Rate
open Pancake.FT.Scat (cost allStacks mem_allStacks)
open Filter Topology

/-! ### The least number of flips of one stack -/

theorem cost_le {n m : ℕ} {s : List ℕ} (h : SortsIn n m s) : cost n s ≤ m := Nat.sInf_le h

theorem cost_spec {n : ℕ} {s : List ℕ} (h : s.Perm (List.range n)) : SortsIn n (cost n s) s :=
  Nat.sInf_mem (s := {m | SortsIn n m s}) ⟨_, sortsIn_two_mul n s h⟩

theorem cost_le_P {n : ℕ} {s : List ℕ} (h : s.Perm (List.range n)) : cost n s ≤ P n := cost_le (sortsIn_P n s h)

theorem cost_range (n : ℕ) : cost n (List.range n) = 0 := Nat.le_zero.1 (cost_le ⟨[], le_rfl, rfl⟩)

/-- flips of the upper part do not touch the lower part -/
theorem reach_on {α : Type*} {m : ℕ} {s t : List α} (h : Reach m s t) (b : List α) : Reach m (s ++ b) (t ++ b) := by
  obtain ⟨ks, hk, rfl⟩ := h
  induction ks generalizing s m with
  | nil => exact (Reach.refl _).mono (Nat.zero_le _)
  | cons k ks ih =>
    have h1 := Reach.one (s.take k) (s.drop k ++ b)
    rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop] at h1
    exact (h1.trans (ih le_rfl)).mono (by simp at hk; omega)

theorem reach_map {α β : Type*} (f : α → β) {m : ℕ} {s t : List α} (h : Reach m s t) : Reach m (s.map f) (t.map f) := by
  obtain ⟨ks, hk, rfl⟩ := h
  exact ⟨ks, hk, flips_map f ks s⟩

/-- **Leaving pancakes out never raises the cost.** If `t` contains `s`, renumbered by an increasing `e`, then `s` needs no more flips. -/
theorem cost_sub {n N : ℕ} {s t : List ℕ} (hs : s.Perm (List.range n)) (ht : t.Perm (List.range N)) {e : ℕ → ℕ}
    (he : StrictMono e) (h : (s.map e).Sublist t) : cost n s ≤ cost N t := by
  obtain ⟨ks, h1, h2⟩ := cost_spec ht
  obtain ⟨js, h3, h4⟩ := filter_flips (fun x => decide (x ∈ s.map e)) ks t
  have ht' : t.Nodup := ht.nodup_iff.2 List.nodup_range
  have e1 : t.filter (fun x => decide (x ∈ s.map e)) = s.map e := by
    have h5 := h.filter fun x => decide (x ∈ s.map e)
    rw [List.filter_eq_self.2 (by simp)] at h5
    refine (h5.eq_of_length_le ?_).symm
    exact (List.subperm_of_subset (ht'.filter _) fun x hx => by simpa using (List.mem_filter.1 hx).2).length_le
  have e2 : (List.range N).filter (fun x => decide (x ∈ s.map e)) = (List.range n).map e := by
    have p1 : ((List.range n).map e).Pairwise (· < ·) := List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => he h)
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h h'.asymm) (List.pairwise_lt_range.filter _) p1 ?_
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (p1.imp fun h => h.ne)).2 fun x => ?_
    rw [List.mem_filter, decide_eq_true_eq, (hs.map e).mem_iff, and_iff_right_iff_imp, ← (hs.map e).mem_iff, ← ht.mem_iff]
    exact fun h' => h.subset h'
  rw [h2, e1, e2, flips_map] at h4
  exact (cost_le ⟨js, le_rfl, (List.map_injective_iff.2 he.injective h4).symm⟩).trans (h3.trans_le h1)

/-! ### One stack on top of another -/

/-- The stack `A` of `m` pancakes on top of `B`; the pancakes of `B` are renumbered so that they are bigger than all of `A`. -/
def atop (m : ℕ) (A B : List ℕ) : List ℕ := A ++ B.map (m + ·)

theorem atop_range (m n : ℕ) : atop m (List.range m) (List.range n) = List.range (m + n) := List.range_add.symm

theorem atop_perm {m n : ℕ} {A B : List ℕ} (hA : A.Perm (List.range m)) (hB : B.Perm (List.range n)) :
    (atop m A B).Perm (List.range (m + n)) := by
  rw [← atop_range]; exact hA.append (hB.map _)

/-- **Sorting one stack on top of another** takes at most four flips more than sorting both by themselves. -/
theorem cost_atop {m n : ℕ} {A B : List ℕ} (hA : A.Perm (List.range m)) (hB : B.Perm (List.range n)) :
    cost (m + n) (atop m A B) ≤ cost m A + cost n B + 4 := by
  refine cost_le (sortsIn_iff.2 ?_)
  rw [← atop_range, atop, atop]
  set R := List.range m
  set B' := B.map (m + ·)
  set S := (List.range n).map (m + ·)
  have h1 : Reach (cost m A) (A ++ B') (R ++ B') := reach_on (cost_spec hA) _
  have h2 : Reach 1 (R ++ B') (B'.reverse ++ R.reverse) := by simpa using Reach.one (R ++ B') []
  have h3 : Reach 1 (B'.reverse ++ R.reverse) (B' ++ R.reverse) := by simpa using Reach.one B'.reverse R.reverse
  have h4 : Reach (cost n B) (B' ++ R.reverse) (S ++ R.reverse) := reach_on (reach_map _ (cost_spec hB)) _
  have h5 : Reach 1 (S ++ R.reverse) (S.reverse ++ R.reverse) := Reach.one _ _
  have h6 : Reach 1 (S.reverse ++ R.reverse) (R ++ S) := by simpa using Reach.one (S.reverse ++ R.reverse) []
  exact (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).mono (by omega)

/-! ### Copies of one stack -/

/-- `k` copies of the stack `s` of `n` pancakes, each on top of the next one: `s`, then `s` with all numbers raised by `n`, then by `2 n`, and so on. -/
def copies (n : ℕ) (s : List ℕ) (k : ℕ) : List ℕ := (List.range k).flatMap fun i => s.map (i * n + ·)

theorem copies_zero (n : ℕ) (s : List ℕ) : copies n s 0 = [] := rfl

theorem copies_one (n : ℕ) (s : List ℕ) : copies n s 1 = s := by simp [copies]

theorem copies_add (n : ℕ) (s : List ℕ) (j k : ℕ) : copies n s (j + k) = atop (j * n) (copies n s j) (copies n s k) := by
  rw [copies, List.range_add, List.flatMap_append, atop]
  congr 1
  rw [List.flatMap_map, copies, List.map_flatMap]
  congr 1; funext i
  rw [List.map_map]
  congr 1; funext x
  simp; ring

theorem copies_succ (n : ℕ) (s : List ℕ) (k : ℕ) : copies n s (k + 1) = atop (k * n) (copies n s k) s := by rw [copies_add, copies_one]

theorem copies_perm {n : ℕ} {s : List ℕ} (hs : s.Perm (List.range n)) (k : ℕ) : (copies n s k).Perm (List.range (k * n)) := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies_succ, add_one_mul]; exact atop_perm ih hs

/-- copies of copies are copies -/
theorem copies_copies (n : ℕ) (s : List ℕ) (m k : ℕ) : copies (m * n) (copies n s m) k = copies n s (k * m) := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies_succ, ih, add_one_mul, copies_add, mul_assoc]

/-- the cost of `k` copies of `s` -/
noncomputable def cc (n : ℕ) (s : List ℕ) (k : ℕ) : ℝ := cost (k * n) (copies n s k)

section rate
variable {n : ℕ} {s : List ℕ}

theorem cc_nonneg (k : ℕ) : 0 ≤ cc n s k := Nat.cast_nonneg _

theorem cc_subadditive (hs : s.Perm (List.range n)) : Subadditive fun k => cc n s k + 4 := fun j k => by
  have := cost_atop (copies_perm hs j) (copies_perm hs k)
  rw [← copies_add, ← add_mul] at this
  have h : cc n s (j + k) ≤ cc n s j + cc n s k + 4 := by unfold cc; exact_mod_cast this
  linarith

theorem bdd : BddBelow (Set.range fun k : ℕ => (cc n s k + 4) / k) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; have := cc_nonneg (n := n) (s := s) k; positivity⟩

/-- **The flip rate of repeated copies of `s`**: the limit of (cost of `k` copies) / `k`. That the limit exists is `rate_tendsto`. -/
noncomputable def rate (n : ℕ) (s : List ℕ) : ℝ := limUnder atTop fun k : ℕ => (cost (k * n) (copies n s k) : ℝ) / k

theorem tendsto_lim (hs : s.Perm (List.range n)) : Tendsto (fun k : ℕ => cc n s k / k) atTop (𝓝 (cc_subadditive hs).lim) := by
  have h1 := (cc_subadditive hs).tendsto_lim bdd
  have h2 := h1.sub (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  rw [sub_zero] at h2
  exact h2.congr fun k => by ring

theorem rate_eq (hs : s.Perm (List.range n)) : rate n s = (cc_subadditive hs).lim := (tendsto_lim hs).limUnder_eq

/-- **The rate exists.** -/
theorem rate_tendsto (hs : s.Perm (List.range n)) :
    Tendsto (fun k : ℕ => (cost (k * n) (copies n s k) : ℝ) / k) atTop (𝓝 (rate n s)) := rate_eq hs ▸ tendsto_lim hs

/-- `k` copies need at least `k` times the rate, minus four flips. -/
theorem rate_mul_le (hs : s.Perm (List.range n)) (k : ℕ) : k * rate n s ≤ cost (k * n) (copies n s k) + 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; positivity
  · have := (cc_subadditive hs).lim_le_div bdd hk.ne'
    rw [← rate_eq hs, le_div_iff₀ (by exact_mod_cast hk)] at this
    rw [mul_comm]; exact this

theorem rate_nonneg (hs : s.Perm (List.range n)) : 0 ≤ rate n s :=
  ge_of_tendsto' (rate_tendsto hs) fun _ => by positivity

/-- lower bounds for the rate, from all numbers of copies -/
theorem le_rate (hs : s.Perm (List.range n)) {a C : ℝ} (h : ∀ k : ℕ, k * a ≤ cost (k * n) (copies n s k) + C) : a ≤ rate n s := by
  have h1 := (rate_tendsto hs).add (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← add_div, le_div_iff₀ hk', mul_comm]; exact h k

/-- upper bounds for the rate, from all numbers of copies -/
theorem rate_le (hs : s.Perm (List.range n)) {a C : ℝ} (h : ∀ k : ℕ, cost (k * n) (copies n s k) ≤ k * a + C) : rate n s ≤ a := by
  have h1 := (rate_tendsto hs).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [sub_zero] at h1
  refine le_of_tendsto h1 ((eventually_gt_atTop 0).mono fun k hk => ?_)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← sub_div, div_le_iff₀ hk', mul_comm a]; linarith [h k]

/-- the rate of `m` copies is `m` times the rate -/
theorem rate_copies (hs : s.Perm (List.range n)) (m : ℕ) : rate (m * n) (copies n s m) = m * rate n s := by
  have hm := copies_perm hs m
  refine le_antisymm ?_ (le_rate hm (C := 4) fun k => ?_)
  · rcases Nat.eq_zero_or_pos m with rfl | h0
    · refine rate_le hm (C := 0) fun k => ?_
      have : copies (0 * n) (copies n s 0) k = List.range (k * (0 * n)) := by
        rw [copies_copies]; simp [copies_zero]
      rw [this, cost_range]; simp
    · have h1 := rate_tendsto hm
      have h2 := ((rate_tendsto hs).comp (tendsto_id.atTop_mul_const' h0)).const_mul (m : ℝ)
      refine (tendsto_nhds_unique h1 (h2.congr fun k => ?_)).le
      have h0' : (m : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      simp only [Function.comp, id]
      rw [copies_copies, ← mul_assoc k m n]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        push_cast; field_simp
  · rw [copies_copies, ← mul_assoc k m n, ← mul_assoc, ← Nat.cast_mul]
    exact rate_mul_le hs (k * m)

end rate

/-- **Leaving pancakes out never raises the rate.** -/
theorem rate_sub {n N : ℕ} {s t : List ℕ} (hs : s.Perm (List.range n)) (ht : t.Perm (List.range N)) {e : ℕ → ℕ}
    (he : StrictMono e) (h : (s.map e).Sublist t) : rate n s ≤ rate N t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (rate_le hs (a := 0) (C := 0) fun k => ?_).trans (rate_nonneg ht)
    have : copies 0 s k = List.range (k * 0) := by simpa using (copies_perm hs k)
    rw [this, cost_range]; simp
  have hlt : ∀ y < n, e y < N := fun y hy => List.mem_range.1 <| ht.subset <| h.subset <|
    List.mem_map_of_mem <| hs.symm.subset <| List.mem_range.2 hy
  set f : ℕ → ℕ := fun x => x / n * N + e (x % n) with hf
  have hm : StrictMono f := fun x y hxy => by
    have h1 := hlt _ (Nat.mod_lt x hn)
    rcases (Nat.div_le_div_right (c := n) hxy.le).eq_or_lt with h2 | h2
    · have h3 : x % n < y % n := by have := Nat.div_add_mod x n; have := Nat.div_add_mod y n; rw [h2] at *; omega
      have := he h3
      simp only [hf, h2]; omega
    · have h3 := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h2)
      rw [Nat.succ_mul] at h3
      simp only [hf]; omega
  refine le_of_tendsto_of_tendsto' (rate_tendsto hs) (rate_tendsto ht) fun k => ?_
  gcongr
  refine cost_sub (copies_perm hs k) (copies_perm ht k) hm ?_
  induction k with
  | zero => simp [copies_zero]
  | succ k ih =>
    rw [copies_succ, copies_succ, atop, atop, List.map_append]
    refine ih.append ?_
    have : (s.map (k * n + ·)).map f = (s.map e).map (k * N + ·) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun y hy => ?_
      have hy := List.mem_range.1 (hs.subset hy)
      simp only [Function.comp, hf]
      rw [Nat.mul_comm k n, Nat.mul_add_div hn, Nat.div_eq_of_lt hy, Nat.mul_add_mod, Nat.mod_eq_of_lt hy, add_zero]
    rw [this]; exact h.map _

/-! ### The best rate for `n` pancakes -/

/-- the largest rate of a stack of `n` pancakes -/
noncomputable def best (n : ℕ) : ℝ := sSup (rate n '' {s | s.Perm (List.range n)})

theorem rates_finite (n : ℕ) : (rate n '' {s | s.Perm (List.range n)}).Finite :=
  ((allStacks n).finite_toSet.subset fun _ hs => mem_allStacks.2 hs).image _

/-- the largest rate is the rate of some stack -/
theorem exists_best (n : ℕ) : ∃ s : List ℕ, s.Perm (List.range n) ∧ rate n s = best n :=
  Set.Nonempty.csSup_mem (s := rate n '' {s | s.Perm (List.range n)}) ⟨_, _, List.Perm.refl _, rfl⟩ (rates_finite n)

theorem rate_le_best {n : ℕ} {s : List ℕ} (hs : s.Perm (List.range n)) : rate n s ≤ best n :=
  le_csSup (rates_finite n).bddAbove ⟨s, hs, rfl⟩

theorem best_nonneg (n : ℕ) : 0 ≤ best n := (rate_nonneg (List.Perm.refl _)).trans (rate_le_best (List.Perm.refl _))

theorem mul_best_le (m n : ℕ) : m * best n ≤ best (m * n) := by
  obtain ⟨s, hs, e⟩ := exists_best n
  rw [← e, ← rate_copies hs]; exact rate_le_best (copies_perm hs m)

theorem best_mono : Monotone best := monotone_nat_of_le_succ fun n => by
  obtain ⟨s, hs, e⟩ := exists_best n
  have h : (s ++ [n]).Perm (List.range (n + 1)) := by rw [List.range_succ]; exact hs.append_right _
  rw [← e]
  exact (rate_sub hs h strictMono_id (by simp)).trans (rate_le_best h)

/-- the rate is at most `4/3` per pancake, by the theorem of Qin, Sun and Wang -/
theorem rate_le_four_thirds {n : ℕ} {s : List ℕ} (hs : s.Perm (List.range n)) : rate n s ≤ 4 / 3 * n := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, h1, h2⟩ := exists_rat_btwn (show (0 : ℝ) < ε / (n + 1) by positivity)
  obtain ⟨C, hC⟩ := four_thirds δ (by exact_mod_cast h1)
  have h3 : rate n s ≤ (4 / 3 + δ) * n := rate_le hs (C := C) fun k => by
    have h4 : ((P (k * n) : ℚ) : ℝ) ≤ (((4 / 3 + δ) * ((k * n : ℕ) : ℚ) + C : ℚ) : ℝ) := by exact_mod_cast hC (k * n)
    have h5 : (cost (k * n) (copies n s k) : ℝ) ≤ P (k * n) := by exact_mod_cast cost_le_P (copies_perm hs k)
    push_cast at h4; linarith
  rw [lt_div_iff₀ (by positivity)] at h2
  linarith

theorem best_le (n : ℕ) : best n ≤ 4 / 3 * n := by
  obtain ⟨s, hs, e⟩ := exists_best n
  rw [← e]; exact rate_le_four_thirds hs

/-! ### The best rate per pancake converges -/

/-- `L*`: the supremum of the rates per pancake, over all stacks of all sizes. It is not shown that some stack reaches it. -/
noncomputable def Lstar : ℝ := ⨆ n : ℕ, best n / n

theorem best_div_le (n : ℕ) : best n / n ≤ 4 / 3 := div_le_of_le_mul₀ (by positivity) (by positivity) (best_le n)

theorem bdd_best : BddAbove (Set.range fun n : ℕ => best n / n) := ⟨4 / 3, by rintro _ ⟨n, rfl⟩; exact best_div_le n⟩

theorem best_le_Lstar (n : ℕ) : best n ≤ Lstar * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := best_le 0; simpa using this
  · exact (div_le_iff₀ (by exact_mod_cast hn)).1 (le_ciSup bdd_best n)

/-- the rate of `⌊N / n⌋` copies of the best stack of `n` pancakes is almost `N` times its rate per pancake -/
theorem copies_lower (n N : ℕ) : N * (best n / n) - best n ≤ ((N / n : ℕ) : ℝ) * best n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using best_nonneg 0
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (N : ℝ) ≤ n * (((N / n : ℕ) : ℝ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ N hn).le
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg (best_nonneg n) hn'.le)
    have h3 : (n : ℝ) * (((N / n : ℕ) : ℝ) + 1) * (best n / n) = ((N / n : ℕ) : ℝ) * best n + best n := by field_simp
    linarith

/-- a sequence that grows at least like `N b` is more than `a N` in the end, for every `a < b` -/
theorem ev_lt {u : ℕ → ℝ} {a b C : ℝ} (h : ∀ N : ℕ, N * b - C ≤ u N) (hab : a < b) : ∀ᶠ N : ℕ in atTop, a < u N / N := by
  have h1 : Tendsto (fun N : ℕ => b - C / N) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [h1.eventually_const_lt hab, eventually_gt_atTop 0] with N h2 h3
  have h3' : (0 : ℝ) < N := by exact_mod_cast h3
  refine h2.trans_le ?_
  rw [le_div_iff₀ h3', sub_mul, div_mul_cancel₀ _ h3'.ne']; linarith [h N]

/-- **The best rate per pancake converges, to its supremum.** -/
theorem best_tendsto : Tendsto (fun n : ℕ => best n / n) atTop (𝓝 Lstar) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (le_ciSup bdd_best n).trans_lt ha⟩
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup ha
  exact ev_lt (fun N => (copies_lower n N).trans ((mul_best_le _ n).trans (best_mono (Nat.div_mul_le_self N n)))) hn

/-- copies of the best stack of `n` pancakes bound `P N` from below, for every `N` -/
theorem le_P_of_best (n N : ℕ) : N * (best n / n) - (best n + 4) ≤ P N := by
  obtain ⟨s, hs, e⟩ := exists_best n
  have h1 := copies_lower n N
  have h2 := rate_mul_le hs (N / n)
  have h3 : (cost (N / n * n) (copies n s (N / n)) : ℝ) ≤ P N := by
    exact_mod_cast (cost_le_P (copies_perm hs _)).trans (P_mono (Nat.div_mul_le_self N n))
  rw [e] at h2; linarith

theorem P_div_le (n : ℕ) : (P n : ℝ) / n ≤ 2 :=
  div_le_of_le_mul₀ (by positivity) (by positivity) (by exact_mod_cast P_le (sortsIn_two_mul n))

/-- **`L*` is at most the limit inferior of `P n / n`.** Equality is not claimed. -/
theorem Lstar_le_liminf : Lstar ≤ liminf (fun n : ℕ => (P n : ℝ) / n) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup ha
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le _ P_div_le) ((ev_lt (le_P_of_best n) hn).mono fun _ h => h.le)

theorem Lstar_le : Lstar ≤ 4 / 3 := ciSup_le best_div_le

/-! ### Shapko's block -/

/-- Shapko's block `1 9 3 6 12 4 7 10 2 8 11 5`, with the pancakes numbered from `0` -/
def shapko : List ℕ := [0, 8, 2, 5, 11, 3, 6, 9, 1, 7, 10, 4]

theorem shapko_perm : shapko.Perm (List.range 12) := by decide +kernel

theorem tl_eq (m a : ℕ) : (Lower.tl a m).dropLast.map (fun x => (x - 1).toNat) = (copies 12 shapko m).map (a + ·) ++ [a + m * 12] := by
  induction m generalizing a with
  | zero => simp [Lower.tl, copies_zero]
  | succ m ih =>
    have h1 : Lower.tl ((a : ℤ) + 12) m ≠ [] := by
      obtain ⟨r, h, -⟩ := Lower.tl_head m ((a : ℤ) + 12); rw [h]; simp
    have h2 : copies 12 shapko (m + 1) = atop 12 shapko (copies 12 shapko m) := by
      rw [add_comm m 1, copies_add, copies_one, one_mul]
    have h3 := ih (a + 12)
    push_cast at h3
    rw [Lower.tl, List.dropLast_append_of_ne_nil h1, List.map_append, h3, h2, atop, List.map_append, List.append_assoc]
    congr 1
    · simp [Lower.blk, Lower.shape, shapko]; omega
    · rw [List.map_map]
      congr 1
      · refine List.map_congr_left fun x _ => ?_
        simp; ring
      · congr 1; ring

/-- Shapko's bad stack is one pancake, then copies of his block, then one pancake. -/
theorem bad_eq (m : ℕ) : bad m = atop 1 [0] (atop (m * 12) (copies 12 shapko m) [0]) := by
  have h1 : Lower.tl 1 m ≠ [] := by
    obtain ⟨r, h, -⟩ := Lower.tl_head m 1; rw [h]; simp
  have h2 := tl_eq m 1
  rw [Nat.cast_one] at h2
  rw [bad, Lower.start, List.dropLast_cons_of_ne_nil h1, List.map_cons, h2, atop, atop]
  simp

/-- **Shapko**: every copy of his block costs at least 13 flips. -/
theorem shapko_lower : 13 ≤ rate 12 shapko := by
  refine le_rate shapko_perm (C := 8) fun m => ?_
  have h1 := cost_atop (A := [0]) (m := 1) (.refl _) (atop_perm (copies_perm shapko_perm m) (B := [0]) (n := 1) (.refl _))
  have h2 := cost_atop (copies_perm shapko_perm m) (B := [0]) (n := 1) (.refl _)
  have h3 : cost 1 [0] = 0 := cost_range 1
  obtain ⟨ks, h4, h5⟩ := cost_spec (bad_perm m)
  have h6 := bad_needs m ks h5
  rw [← bad_eq, show 1 + (m * 12 + 1) = 12 * m + 2 by ring] at h1
  have : m * 13 ≤ cost (m * 12) (copies 12 shapko m) + 8 := by omega
  exact_mod_cast this

/-- thirteen flips sort a block that lies under a sorted part `X` -/
theorem block_flips {α : Type*} (X Y : List α) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : α) :
    Reach 13 (X ++ ([p0, p8, p2, p5, p11, p3, p6, p9, p1, p7, p10, p4] ++ Y)) (X ++ ([p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] ++ Y)) := by
  have h1 := Reach.one (X ++ [p0, p8, p2, p5]) ([p11, p3, p6, p9, p1, p7, p10, p4] ++ Y)
  have h2 := Reach.one ([p5, p2, p8, p0] ++ X.reverse ++ [p11, p3, p6, p9, p1, p7, p10]) ([p4] ++ Y)
  have h3 := Reach.one [p10, p7, p1] ([p9, p6, p3, p11] ++ X ++ [p0, p8, p2, p5, p4] ++ Y)
  have h4 := Reach.one ([p1, p7, p10, p9, p6, p3, p11] ++ X ++ [p0, p8]) ([p2, p5, p4] ++ Y)
  have h5 := Reach.one ([p8, p0] ++ X.reverse ++ [p11, p3, p6]) ([p9, p10, p7, p1, p2, p5, p4] ++ Y)
  have h6 := Reach.one ([p6, p3, p11] ++ X ++ [p0, p8, p9, p10, p7, p1, p2]) ([p5, p4] ++ Y)
  have h7 := Reach.one ([p2, p1, p7, p10, p9, p8, p0] ++ X.reverse ++ [p11]) ([p3, p6, p5, p4] ++ Y)
  have h8 := Reach.one ([p11] ++ X ++ [p0, p8, p9, p10, p7, p1, p2, p3, p6, p5, p4]) Y
  have h9 := Reach.one [p4, p5, p6] ([p3, p2, p1, p7, p10, p9, p8, p0] ++ X.reverse ++ [p11] ++ Y)
  have h10 := Reach.one ([p6, p5, p4, p3, p2, p1]) ([p7, p10, p9, p8, p0] ++ X.reverse ++ [p11] ++ Y)
  have h11 := Reach.one ([p1, p2, p3, p4, p5, p6, p7, p10, p9, p8]) ([p0] ++ X.reverse ++ [p11] ++ Y)
  have h12 := Reach.one [p8, p9, p10] ([p7, p6, p5, p4, p3, p2, p1, p0] ++ X.reverse ++ [p11] ++ Y)
  have h13 := Reach.one ([p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ X.reverse) ([p11] ++ Y)
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  exact h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <| h6.trans <| h7.trans <| h8.trans <| h9.trans <| h10.trans <| h11.trans <| h12.trans h13

/-- `m` copies of the block cost at most `13 m` flips. -/
theorem shapko_upper (m : ℕ) : cost (m * 12) (copies 12 shapko m) ≤ 13 * m := by
  refine cost_le (sortsIn_iff.2 ?_)
  induction m with
  | zero => simpa [copies_zero] using Reach.refl []
  | succ m ih =>
    rw [copies_succ, atop, add_one_mul, ← atop_range, atop]
    have h1 := reach_on ih (shapko.map (m * 12 + ·))
    have h2 := block_flips (List.range (m * 12)) [] (m * 12 + 0) (m * 12 + 1) (m * 12 + 2) (m * 12 + 3) (m * 12 + 4) (m * 12 + 5) (m * 12 + 6)
      (m * 12 + 7) (m * 12 + 8) (m * 12 + 9) (m * 12 + 10) (m * 12 + 11)
    rw [List.append_nil, List.append_nil] at h2
    exact (h1.trans h2).mono (by omega)

/-- The rate of Shapko's block is exactly 13. So copies of this block alone do not give more than `13 / 12`. -/
theorem shapko_rate : rate 12 shapko = 13 :=
  le_antisymm (rate_le shapko_perm (C := 0) fun m => by rw [add_zero]; exact_mod_cast (shapko_upper m).trans_eq (mul_comm 13 m)) shapko_lower

theorem le_Lstar : 13 / 12 ≤ Lstar := by
  have h1 := best_le_Lstar 12
  have h2 := shapko_lower.trans (rate_le_best shapko_perm)
  push_cast at h1; linarith

/-- **Summary.** The largest rate of repeated copies of a stack of `n` pancakes, divided by `n`, converges to its supremum `L`.
`L` is at most the limit inferior of `P n / n`, and it is between `13 / 12` and `4 / 3`. This does not say that `P n / n` converges. -/
theorem copy_rate : ∃ L : ℝ, Tendsto (fun n : ℕ => best n / n) atTop (𝓝 L) ∧ IsLUB (Set.range fun n : ℕ => best n / n) L ∧
    L ≤ liminf (fun n : ℕ => (P n : ℝ) / n) atTop ∧ 13 / 12 ≤ L ∧ L ≤ 4 / 3 :=
  ⟨Lstar, best_tendsto, isLUB_ciSup bdd_best, Lstar_le_liminf, le_Lstar, Lstar_le⟩

/-! ### When does `P n / n` converge to `L*`? -/

/-- `P n / n` converges **to `L*`** exactly when the rates per pancake come arbitrarily close to the limit superior of `P n / n`. This is `limsup ≤ L*`,
said with stacks; neither side is proved here. `P n / n` could also converge to a number above `L*`, and then the condition fails. -/
theorem P_tendsto_iff : Tendsto (fun n : ℕ => (P n : ℝ) / n) atTop (𝓝 Lstar) ↔ ∀ ε : ℝ, 0 < ε → ∃ n > 0, ∃ s : List ℕ, s.Perm (List.range n) ∧
    (limsup (fun n : ℕ => (P n : ℝ) / n) atTop - ε) * n ≤ rate n s := by
  constructor
  · intro h ε hε
    rw [h.limsup_eq]
    obtain ⟨n, h1, hn⟩ := ((best_tendsto.eventually_const_lt (show Lstar - ε < Lstar by linarith)).and (eventually_gt_atTop 0)).exists
    obtain ⟨s, hs, e⟩ := exists_best n
    rw [lt_div_iff₀ (by exact_mod_cast hn), ← e] at h1
    exact ⟨n, hn, s, hs, h1.le⟩
  · intro h
    refine tendsto_of_le_liminf_of_limsup_le Lstar_le_liminf (le_of_forall_pos_le_add fun ε hε => ?_) (isBoundedUnder_of ⟨2, P_div_le⟩)
      (isBoundedUnder_of ⟨0, fun n => by positivity⟩)
    obtain ⟨n, hn, s, hs, h1⟩ := h ε hε
    have h2 := (h1.trans (rate_le_best hs)).trans (best_le_Lstar n)
    linarith [le_of_mul_le_mul_right h2 (by exact_mod_cast hn)]

/-- It is enough that some nearly worst stacks save almost nothing by being repeated: for every `ε` there is a stack `s` of `n` pancakes that costs at
least `(limsup - ε) n`, and whose copies cost at least `cost s - ε n` each in the long run. -/
theorem P_tendsto_of_worst (h : ∀ ε : ℝ, 0 < ε → ∃ n > 0, ∃ s : List ℕ, s.Perm (List.range n) ∧
    (limsup (fun n : ℕ => (P n : ℝ) / n) atTop - ε) * n ≤ cost n s ∧ (cost n s : ℝ) - ε * n ≤ rate n s) :
    Tendsto (fun n : ℕ => (P n : ℝ) / n) atTop (𝓝 Lstar) := by
  refine P_tendsto_iff.2 fun ε hε => ?_
  obtain ⟨n, hn, s, hs, h1, h2⟩ := h (ε / 2) (by linarith)
  exact ⟨n, hn, s, hs, by linarith⟩

end Pancake.Rate
