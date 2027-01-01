import PancakeBounds.Sparse
import PancakeBounds.SparseCount
import PancakeBounds.Burnt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The average number of flips is `n + o(n)`

`average`: the mean number of prefix flips that sort a stack of `n` pancakes, over all `n!` stacks, divided by `n`, goes to `1`.
`average_burnt`: the same for burnt pancakes, over all `2 ^ n n!` stacks.

The upper bound is `sparse` together with `unc_sum`. The lower bound is well known: a flip breaks at most one link, and a random stack has few neighbours that are
also neighbours in the sorted stack.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset

variable {α : Type}

/-! ### A flip breaks at most one link -/

theorem one_link (A B : Stack α) : (links (A ++ B) \ links (rv A ++ B)).ncard ≤ 1 := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A, x, rfl⟩
  · simp [rv]
  · rw [List.concat_eq_append]
    cases B with
    | nil =>
      have : links (A ++ [x] ++ []) \ links (rv (A ++ [x]) ++ []) = ∅ := by
        rw [List.append_nil, List.append_nil, Set.sdiff_eq_empty]
        exact fun l h => links_rv_sub h
      rw [this]; simp
    | cons y B =>
      refine (Set.ncard_le_ncard (t := {s(y, lower x)}) ?_ (Set.toFinite _)).trans (Set.ncard_singleton _).le
      rintro l ⟨h1, h2⟩
      by_contra h3
      refine h2 ?_
      have := links_turn A B x y (by simpa using h1) h3
      simpa using this

theorem lost_links {k : ℕ} {T T' : Stack α} (h : SReach k T T') : (links T \ links T').ncard ≤ k := by
  induction h with
  | refl T => simp
  | @step k T' A B h ih =>
    have h1 : links (A ++ B) \ links T' ⊆ (links (A ++ B) \ links (rv A ++ B)) ∪ (links (rv A ++ B) \ links T') := by
      rintro l ⟨h2, h3⟩
      by_cases h4 : l ∈ links (rv A ++ B)
      · exact .inr ⟨h4, h3⟩
      · exact .inl ⟨h2, h4⟩
    have f1 := (links_finite (A ++ B)).subset (Set.sdiff_subset (t := links (rv A ++ B)))
    have f2 := (links_finite (rv A ++ B)).subset (Set.sdiff_subset (t := links T'))
    have h2 := (Set.ncard_le_ncard h1 (f1.union f2)).trans (Set.ncard_union_le _ _)
    have h3 := one_link A B
    omega

/-- a common link of two stacks gives a closed walk of two steps -/
theorem common_le [Fintype α] {T T' : Stack α} (hT : Full T) (hT' : Full T') :
    (links T ∩ links T').ncard ≤ (Unc 2 (T.map Prod.fst) (T'.map Prod.fst)).ncard := by
  refine card_rel (Set.toFinite _) (fun l a => ∃ e f : End α, l = s(e, f) ∧ Fit Set.univ T e f ∧ e.1 = a) ?_ ?_
  · rintro l ⟨h1, h2⟩
    have key : ∀ e f : End α, l = s(e, f) → Fit Set.univ T e f → ∃ a ∈ Unc 2 (T.map Prod.fst) (T'.map Prod.fst),
        ∃ e f : End α, l = s(e, f) ∧ Fit Set.univ T e f ∧ e.1 = a := by
      rintro e f rfl h3
      refine ⟨e.1, ?_, e, f, rfl, h3, rfl⟩
      rw [Sym2.eq_swap] at h2
      obtain ⟨d, h4⟩ := step_link (u := false) hT hT' h2
      exact ⟨[(true, true), (false, d)], by simp, by simp, by simp [NB], walk_wk.1 ⟨f.1, h3.1, e.1, h4, rfl⟩⟩
    induction l with
    | h e f =>
      rcases (mem_links_iff hT).1 h1 with h | h
      · exact key e f rfl h
      · exact key f e Sym2.eq_swap h
  · rintro l l' a - - ⟨e, f, rfl, h1, rfl⟩ ⟨e', f', rfl, h2, h3⟩
    obtain rfl : e = e' := by
      have := entry_unique hT (h1.2.1 trivial) (h2.2.1 trivial) h3.symm
      have := congrArg lower this
      rwa [lower_lower_end, lower_lower_end] at this
    obtain rfl : f = f' := entry_unique hT (h1.2.2 trivial) (h2.2.2 trivial) (h1.1.right hT h2.1)
    rfl

/-- **The lower bound** -/
theorem reach_ge [Fintype α] {k : ℕ} {T T' : Stack α} (h : SReach k T T') (hT : Full T) (hT' : Full T') :
    Fintype.card α ≤ k + (Unc 2 (T.map Prod.fst) (T'.map Prod.fst)).ncard + 1 := by
  classical
  have h1 := links_low hT
  have h2 := lost_links h
  have h3 := common_le hT hT'
  have h4 : (links T).ncard ≤ (links T \ links T').ncard + (links T ∩ links T').ncard := by
    rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun l h h' => h.2 h'.2) (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_inter]
  omega

/-- flips of a stack without signs are flips of a stack with signs -/
theorem lift_flips (ks : List ℕ) : ∀ T : Stack α, ∃ T', SReach ks.length T T' ∧ T'.map Prod.fst = flips ks (T.map Prod.fst) := by
  induction ks with
  | nil => intro T; exact ⟨T, .refl T, rfl⟩
  | cons k ks ih =>
    intro T
    obtain ⟨T', h1, h2⟩ := ih (rv (T.take k) ++ T.drop k)
    refine ⟨T', ?_, ?_⟩
    · have := SReach.step (T.take k) (T.drop k) h1
      rwa [List.take_append_drop] at this
    · rw [h2, flips]
      congr 1
      rw [List.map_append, rv_map_fst, flip, List.map_take, List.map_drop]

/-! ### Stacks and their cost -/

/-- all stacks of the pancakes `0, …, n - 1` -/
def allStacks (n : ℕ) : Finset (List ℕ) := (List.range n).permutations.toFinset

theorem mem_allStacks {n : ℕ} {s : List ℕ} : s ∈ allStacks n ↔ s.Perm (List.range n) := by simp [allStacks, List.mem_permutations]

theorem card_allStacks (n : ℕ) : (allStacks n).card = n.factorial := by
  rw [allStacks, List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range), List.length_permutations, List.length_range]

/-- the least number of flips that sort the stack `s` -/
noncomputable def cost (n : ℕ) (s : List ℕ) : ℕ := sInf {m | SortsIn n m s}

/-- the average number of flips for a stack of `n` pancakes -/
noncomputable def avg (n : ℕ) : ℝ := (∑ s ∈ allStacks n, (cost n s : ℝ)) / (allStacks n).card

/-- all orders of `Fin n` -/
def orders (n : ℕ) : Finset (List (Fin n)) := (List.finRange n).permutations.toFinset

theorem mem_orders {n : ℕ} {p : List (Fin n)} : p ∈ orders n ↔ p.Perm (List.finRange n) := by simp [orders, List.mem_permutations]

theorem card_orders (n : ℕ) : (orders n).card = n.factorial := by
  rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ (List.nodup_finRange n)), List.length_permutations, List.length_finRange]

/-- the stack with the order `p` and the sides `g` -/
def sided {n : ℕ} (p : List (Fin n)) (g : Fin n → Bool) : Stack (Fin n) := p.map fun a => (a, g a)

/-- all burnt stacks of `n` pancakes -/
noncomputable def burntStacks (n : ℕ) : Finset (Stack (Fin n)) :=
  (orders n ×ˢ (univ : Finset (Fin n → Bool))).image fun x => sided x.1 x.2

/-- the least number of flips that bring the burnt stack `T` in order, all burnt sides down -/
noncomputable def burntCost (n : ℕ) (T : Stack (Fin n)) : ℕ := sInf {k | SReach k T (sorted n)}

/-- the average number of flips for a stack of `n` burnt pancakes -/
noncomputable def burntAvg (n : ℕ) : ℝ := (∑ T ∈ burntStacks n, (burntCost n T : ℝ)) / (burntStacks n).card

section
variable {n : ℕ}

theorem sided_fst (p : List (Fin n)) (g : Fin n → Bool) : (sided p g).map Prod.fst = p := by simp [sided, Function.comp_def]

theorem sided_full {p : List (Fin n)} (hp : p ∈ orders n) (g : Fin n → Bool) : Full (sided p g) := by
  have h := mem_orders.1 hp
  refine ⟨by rw [sided_fst]; exact h.nodup_iff.2 (List.nodup_finRange n), fun a => by rw [sided_fst]; exact h.mem_iff.2 (List.mem_finRange a)⟩

theorem mem_burntStacks {T : Stack (Fin n)} : T ∈ burntStacks n ↔ Full T := by
  simp only [burntStacks, mem_image, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨p, g, h, rfl⟩; exact sided_full h g
  · intro h
    refine ⟨T.map Prod.fst, fun a => decide ((a, true) ∈ T), ?_, ?_⟩
    · exact mem_orders.2 ((List.perm_ext_iff_of_nodup h.1 (List.nodup_finRange n)).2 fun a => ⟨fun _ => List.mem_finRange a, fun _ => h.2 a⟩)
    · rw [sided, List.map_map]
      conv_rhs => rw [← List.map_id T]
      refine List.map_congr_left fun x hx => ?_
      rcases x with ⟨a, b⟩
      refine Prod.ext rfl ?_
      cases b with
      | true => simpa using hx
      | false =>
        simp only [Function.comp, decide_eq_false_iff_not, id]
        intro h'
        have := entry_unique h hx h' rfl
        simp at this

theorem sided_inj {x y : List (Fin n) × (Fin n → Bool)} (hx : x.1 ∈ orders n) (h : sided x.1 x.2 = sided y.1 y.2) : x = y := by
  have h1 : x.1 = y.1 := by rw [← sided_fst x.1 x.2, h, sided_fst]
  refine Prod.ext h1 (funext fun a => ?_)
  rw [sided, sided, ← h1] at h
  have := (List.map_inj_left.1 h) a ((mem_orders.1 hx).mem_iff.2 (List.mem_finRange a))
  exact congrArg Prod.snd this

theorem sum_burnt (F : Stack (Fin n) → ℚ) : ∑ T ∈ burntStacks n, F T = ∑ g : Fin n → Bool, ∑ p ∈ orders n, F (sided p g) := by
  rw [burntStacks, sum_image fun x hx y _ h => sided_inj (mem_product.1 hx).1 h, sum_product, sum_comm]

theorem card_burntStacks (n : ℕ) : (burntStacks n).card = 2 ^ n * n.factorial := by
  have := sum_burnt (n := n) fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, card_orders] at this
  exact_mod_cast this

theorem unc_orders (R : ℕ) : (∑ p ∈ orders n, ((Unc R p (List.finRange n)).ncard : ℚ)) ≤ (Frm R).card * n.factorial := by
  have := unc_sum R (List.nodup_finRange n) (fun a => List.mem_finRange a) (List.nodup_finRange n)
  rw [List.length_finRange] at this
  exact_mod_cast this

theorem sorted_fst (n : ℕ) : (sorted n).map Prod.fst = List.finRange n := by simp [sorted, Function.comp_def]
end

/-- **Mean costs, upper bound**, for burnt pancakes with any fixed sides -/
theorem upper (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, ∀ (n : ℕ) (g : Fin n → Bool),
    ∃ k : List (Fin n) → ℕ, (∀ p ∈ orders n, SReach (k p) (sided p g) (sorted n)) ∧ ∑ p ∈ orders n, (k p : ℚ) ≤ ((1 + ε) * n + C) * n.factorial := by
  classical
  obtain ⟨R, C, hC, main⟩ := sparse ε hε
  refine ⟨C + C * (Frm R).card, fun n g => ?_⟩
  have h1 : ∀ p : List (Fin n), ∃ k : ℕ, p ∈ orders n → SReach k (sided p g) (sorted n) ∧
      (k : ℚ) ≤ (1 + ε) * n + C * (Unc R p (List.finRange n)).ncard + C := by
    intro p
    by_cases hp : p ∈ orders n
    · obtain ⟨k, h1, h2⟩ := main (Fin n) (sided p g) (sorted n) (sided_full hp g) (Pancake.FT.sorted_full n)
      refine ⟨k, fun _ => ⟨h1, ?_⟩⟩
      have h3 : {a | ¬ Clear (sided p g) (sorted n) R a} = Unc R p (List.finRange n) := by
        ext a
        rw [Set.mem_ofPred_eq, not_clear, sided_fst, sorted_fst]
      rwa [h3, Fintype.card_fin] at h2
    · exact ⟨0, fun h => absurd h hp⟩
  choose k hk using h1
  refine ⟨k, fun p hp => (hk p hp).1, ?_⟩
  calc _ ≤ ∑ p ∈ orders n, ((1 + ε) * n + C * (Unc R p (List.finRange n)).ncard + C) := sum_le_sum fun p hp => (hk p hp).2
    _ = ((1 + ε) * n + C) * n.factorial + C * ∑ p ∈ orders n, ((Unc R p (List.finRange n)).ncard : ℚ) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_orders, mul_sum]; simp only [nsmul_eq_mul]; ring
    _ ≤ ((1 + ε) * n + C) * n.factorial + C * ((Frm R).card * n.factorial) := by
        have := mul_le_mul_of_nonneg_left (unc_orders (n := n) R) hC
        linarith
    _ = _ := by ring

/-- the lower bound in the mean -/
theorem lower {n : ℕ} (g : Fin n → Bool) (k : List (Fin n) → ℕ) (h : ∀ p ∈ orders n, ∃ T', Full T' ∧
    T'.map Prod.fst = List.finRange n ∧ ∃ k' ≤ k p, SReach k' (sided p g) T') :
    ((n : ℚ) - ((Frm 2).card + 1)) * n.factorial ≤ ∑ p ∈ orders n, (k p : ℚ) := by
  have h1 : ∀ p ∈ orders n, (n : ℚ) ≤ k p + (Unc 2 p (List.finRange n)).ncard + 1 := by
    intro p hp
    obtain ⟨T', h1, h2, k', h3, h4⟩ := h p hp
    have := reach_ge h4 (sided_full hp g) h1
    rw [Fintype.card_fin, sided_fst, h2] at this
    exact_mod_cast this.trans (by omega)
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_orders, nsmul_eq_mul, nsmul_eq_mul] at h2
  have h3 := unc_orders (n := n) 2
  linarith

open Filter Topology in
theorem lim_one {A : ℕ → ℚ} {c : ℚ} (h1 : ∀ n : ℕ, (n : ℚ) - c ≤ A n) (h2 : ∀ ε : ℚ, 0 < ε → ∃ C : ℚ, ∀ n : ℕ, A n ≤ (1 + ε) * n + C) :
    Tendsto (fun n : ℕ => ((A n : ℚ) : ℝ) / n) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ε, e1, e2⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
  have e0 : 0 < ε := by exact_mod_cast e1
  obtain ⟨C, hC⟩ := h2 ε e0
  obtain ⟨N, hN⟩ := exists_nat_gt (((|C| + |c| + 1) / ε : ℚ))
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (|C| + |c| + 1) / ε < n := hN.trans_le (by exact_mod_cast hn)
  rw [div_lt_iff₀ e0] at hn'
  have n0 : (0 : ℚ) < n := by
    by_contra h
    have : (n : ℚ) * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) e0.le
    have := abs_nonneg C; have := abs_nonneg c
    linarith
  have a1 : A n < (1 + 2 * ε) * n := by have := hC n; have := le_abs_self C; have := abs_nonneg c; nlinarith
  have a2 : (1 - ε) * n < A n := by have := h1 n; have := le_abs_self c; have := abs_nonneg C; nlinarith
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have b1 : ((A n : ℚ) : ℝ) < (1 + 2 * ε) * n := by exact_mod_cast a1
  have b2 : (1 - (ε : ℝ)) * n < ((A n : ℚ) : ℝ) := by exact_mod_cast a2
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ n0']; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ n0']; nlinarith

open Filter Topology in
/-- **The average for burnt pancakes.** The mean number of flips over all `2 ^ n n!` burnt stacks of `n` pancakes is `n + o(n)`. -/
theorem average_burnt : Tendsto (fun n : ℕ => burntAvg n / n) atTop (𝓝 1) := by
  set A : ℕ → ℚ := fun n => (∑ T ∈ burntStacks n, (burntCost n T : ℚ)) / (burntStacks n).card with hA
  have e : ∀ n, burntAvg n = ((A n : ℚ) : ℝ) := fun n => by simp only [burntAvg, hA]; push_cast; rfl
  have hc : ∀ n : ℕ, (0 : ℚ) < (burntStacks n).card := fun n => by rw [card_burntStacks]; positivity
  simp only [e]
  refine lim_one (c := (Frm 2).card + 1) (fun n => ?_) fun ε hε => ?_
  · rw [hA, le_div_iff₀ (hc n), sum_burnt, card_burntStacks]
    have h1 : ∀ g ∈ (univ : Finset (Fin n → Bool)), ((n : ℚ) - ((Frm 2).card + 1)) * n.factorial ≤ ∑ p ∈ orders n, (burntCost n (sided p g) : ℚ) := by
      intro g _
      refine lower g (fun p => burntCost n (sided p g)) fun p hp => ⟨sorted n, Pancake.FT.sorted_full n, sorted_fst n, _, le_rfl, ?_⟩
      obtain ⟨C, hC⟩ := upper 1 one_pos
      obtain ⟨k, hk, -⟩ := hC n g
      exact Nat.sInf_mem (s := {k | SReach k (sided p g) (sorted n)}) ⟨_, hk p hp⟩
    have h2 := sum_le_sum h1
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h2
    refine le_trans (le_of_eq ?_) h2
    push_cast; ring
  · obtain ⟨C, hC⟩ := upper ε hε
    refine ⟨C, fun n => ?_⟩
    rw [hA, div_le_iff₀ (hc n), sum_burnt, card_burntStacks]
    have h1 : ∀ g ∈ (univ : Finset (Fin n → Bool)), ∑ p ∈ orders n, (burntCost n (sided p g) : ℚ) ≤ ((1 + ε) * n + C) * n.factorial := by
      intro g _
      obtain ⟨k, hk, h⟩ := hC n g
      refine le_trans (sum_le_sum fun p hp => ?_) h
      exact_mod_cast Nat.sInf_le (hk p hp)
    have h2 := sum_le_sum h1
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h2
    refine h2.trans (le_of_eq ?_)
    push_cast; ring

theorem map_val_inj {n : ℕ} {p p' : List (Fin n)} (h : p.map Fin.val = p'.map Fin.val) : p = p' :=
  List.map_injective_iff.2 Fin.val_injective h

theorem range_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := List.map_coe_finRange_eq_range

theorem allStacks_eq (n : ℕ) : allStacks n = (orders n).image (List.map Fin.val) := by
  ext s
  rw [mem_allStacks, mem_image]
  constructor
  · intro h
    refine ⟨s.attach.map fun x => ⟨x.1, by simpa using h.mem_iff.1 x.2⟩, mem_orders.2 ?_, by simp [Function.comp_def]⟩
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).2 fun a => ⟨fun _ => List.mem_finRange a, fun _ => ?_⟩
    · refine List.Nodup.of_map Fin.val ?_
      simpa [Function.comp_def] using h.nodup_iff.2 List.nodup_range
    · rw [List.mem_map]
      exact ⟨⟨a.1, h.mem_iff.2 (by simp)⟩, List.mem_attach _ _, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rw [← range_val]; exact (mem_orders.1 hp).map _

open Filter Topology in
/-- **The average for ordinary pancakes.** The mean number of flips over all `n!` stacks of `n` pancakes is `n + o(n)`. -/
theorem average : Tendsto (fun n : ℕ => avg n / n) atTop (𝓝 1) := by
  set A : ℕ → ℚ := fun n => (∑ p ∈ orders n, (cost n (p.map Fin.val) : ℚ)) / n.factorial with hA
  have e : ∀ n, avg n = ((A n : ℚ) : ℝ) := fun n => by
    simp only [avg, hA, card_allStacks]
    rw [allStacks_eq, sum_image fun p _ p' _ h => map_val_inj h]; push_cast; rfl
  have hc : ∀ n : ℕ, (0 : ℚ) < n.factorial := fun n => by positivity
  simp only [e]
  refine lim_one (c := (Frm 2).card + 1) (fun n => ?_) fun ε hε => ?_
  · rw [hA, le_div_iff₀ (hc n)]
    refine lower (fun _ => true) (fun p => cost n (p.map Fin.val)) fun p hp => ?_
    have h1 : (p.map Fin.val).Perm (List.range n) := by rw [← range_val]; exact (mem_orders.1 hp).map _
    obtain ⟨ks, h2, h3⟩ : SortsIn n (cost n (p.map Fin.val)) (p.map Fin.val) :=
      Nat.sInf_mem (s := {m | SortsIn n m (p.map Fin.val)}) ⟨_, sortsIn_two_mul n _ h1⟩
    rw [flips_map, ← range_val] at h3
    obtain ⟨T', h4, h5⟩ := lift_flips ks (sided p fun _ => true)
    rw [sided_fst, map_val_inj h3] at h5
    exact ⟨T', ⟨by rw [h5]; exact List.nodup_finRange n, fun a => by rw [h5]; exact List.mem_finRange a⟩, h5, _, h2, h4⟩
  · obtain ⟨C, hC⟩ := upper ε hε
    refine ⟨C, fun n => ?_⟩
    rw [hA, div_le_iff₀ (hc n)]
    obtain ⟨k, hk, h⟩ := hC n fun _ => true
    refine le_trans (sum_le_sum fun p hp => ?_) h
    have h1 : SortsIn n (k p) (p.map Fin.val) := by
      obtain ⟨ks, h1, h2⟩ := (hk p hp).reach
      rw [sided_fst, sorted_fst] at h2
      exact ⟨ks, h1, by rw [flips_map, h2, range_val]⟩
    exact_mod_cast Nat.sInf_le h1

/-- **Almost all stacks.** The share of the stacks that need more than `(1 + ε) n + C` flips is at most `C / n`. -/
theorem almost_all (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, ∀ n : ℕ,
    (((allStacks n).filter fun s => (1 + ε) * n + C < cost n s).card : ℚ) * n ≤ C * n.factorial := by
  classical
  obtain ⟨R, C, hC, main⟩ := sparse (ε / 2) (by linarith)
  set D : ℚ := C * (Frm R).card / (ε / 2) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨C + D, fun n => ?_⟩
  set bad := (allStacks n).filter fun s => (1 + ε) * n + (C + D) < cost n s with hbad
  have h1 : bad ⊆ ((orders n).filter fun p => ε / 2 * n ≤ C * (Unc R p (List.finRange n)).ncard).image (List.map Fin.val) := by
    intro s hs
    obtain ⟨h2, h3⟩ := mem_filter.1 hs
    rw [allStacks_eq] at h2
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h2
    refine mem_image.2 ⟨p, mem_filter.2 ⟨hp, ?_⟩, rfl⟩
    obtain ⟨k, h4, h5⟩ := main (Fin n) (sided p fun _ => true) (sorted n) (sided_full hp _) (Pancake.FT.sorted_full n)
    have h6 : {a | ¬ Clear (sided p fun _ => true) (sorted n) R a} = Unc R p (List.finRange n) := by
      ext a
      rw [Set.mem_ofPred_eq, not_clear, sided_fst, sorted_fst]
    rw [h6, Fintype.card_fin] at h5
    have h7 : SortsIn n k (p.map Fin.val) := by
      obtain ⟨ks, h1, h2⟩ := h4.reach
      rw [sided_fst, sorted_fst] at h2
      exact ⟨ks, h1, by rw [flips_map, h2, range_val]⟩
    have h8 : (cost n (p.map Fin.val) : ℚ) ≤ k := by exact_mod_cast Nat.sInf_le h7
    linarith
  have h2 : (bad.card : ℚ) * (ε / 2 * n) ≤ C * ((Frm R).card * n.factorial) := by
    have a1 : (bad.card : ℚ) ≤ ((orders n).filter fun p => ε / 2 * n ≤ C * (Unc R p (List.finRange n)).ncard).card := by
      exact_mod_cast (card_le_card h1).trans card_image_le
    have a2 : (((orders n).filter fun p => ε / 2 * n ≤ C * (Unc R p (List.finRange n)).ncard).card : ℚ) * (ε / 2 * n) ≤
        ∑ p ∈ orders n, C * ((Unc R p (List.finRange n)).ncard : ℚ) := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun p hp => (mem_filter.1 hp).2).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    rw [← mul_sum] at a2
    have a3 := mul_le_mul_of_nonneg_left (unc_orders (n := n) R) hC
    have a4 := mul_le_mul_of_nonneg_right a1 (show (0 : ℚ) ≤ ε / 2 * n by positivity)
    linarith
  have h3 : (bad.card : ℚ) * n ≤ D * n.factorial := by
    rw [hD, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  have h4 : 0 ≤ C * n.factorial := by positivity
  linarith

end Pancake.FT.Scat
