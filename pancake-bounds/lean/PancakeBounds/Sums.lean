import PancakeBounds.BlankMain
import PancakeBounds.CopyRate
import PancakeBounds.SumsCount

/-!
# Stacks on top of each other

`breaks s` is the number of neighbours in `s` that are not consecutive numbers. One flip separates at most one pair of neighbours, so at least `breaks s`
flips are necessary, and `cost - breaks` counts the wasted flips.

* `pile_cost`: put stacks on top of each other, each with bigger pancakes than those above. This pile wastes at least a third of what its parts waste on
  their own, up to `ε` for each pancake and a constant for each part.
* `atop_cost`: a sharper bound for the upper one of two stacks.
* `P_add`, `liminf_ge`: what this says about `P (m + n)` and about the rate `Lstar` of repeated stacks. `P₀ n` is the largest cost of a stack of `n`
  pancakes without neighbours that are consecutive numbers.

Proof: take a shortest way to sort the pile. For each part, the pancakes of the other parts are blanks. By `free_blanks` the part costs at most the number of
flips with a pancake of this part on top before or after. `SumsCount.lean` counts these flips.
-/

namespace Pancake.Sums
open Pancake.Rate
open Pancake.FT.Scat (cost)
open Filter Topology

/-- number of neighbours in `s` that are not consecutive numbers -/
def breaks (s : List ℕ) : ℕ := ((s.zip s.tail).filter fun p => !(p.1 + 1 == p.2 || p.2 + 1 == p.1)).length

/-- the stacks of the list `l` on top of each other, the pancakes of each one bigger than those above -/
def pile : List (List ℕ) → List ℕ
  | [] => []
  | s :: l => atop s.length s (pile l)

/-! ### The parts of a pile -/

theorem pile_length (s : List ℕ) (l : List (List ℕ)) : (pile (s :: l)).length = s.length + (pile l).length := by simp [pile, atop]

theorem pile_perm : ∀ {l : List (List ℕ)}, (∀ s ∈ l, s.Perm (List.range s.length)) → (pile l).Perm (List.range (pile l).length)
  | [], _ => .refl _
  | s :: l, h => by
    rw [pile_length]
    exact atop_perm (h s (by simp)) (pile_perm fun t ht => h t (by simp [ht]))

/-- the number of the part of the pile of `l` with pancake `x` -/
def part : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | s :: l, x => if x < s.length then 0 else part l (x - s.length) + 1

/-- the smallest pancake of part `i` -/
def off : List (List ℕ) → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | s :: l, i + 1 => s.length + off l i

theorem part_add (s : List ℕ) (l : List (List ℕ)) (x : ℕ) : part (s :: l) (s.length + x) = part l x + 1 := by simp [part]

theorem part_mono : ∀ l : List (List ℕ), Monotone (part l)
  | [] => fun _ _ _ => le_rfl
  | s :: l => fun x y h => by
    have := part_mono l (Nat.sub_le_sub_right h s.length)
    unfold part; split_ifs <;> omega

/-- a pancake below the pile has a part of its own -/
theorem part_end : ∀ (l : List (List ℕ)), part l (pile l).length = l.length
  | [] => rfl
  | s :: l => by rw [pile_length, part_add, part_end l, List.length_cons]

/-- the same stacks, sorted -/
def srt (l : List (List ℕ)) : List (List ℕ) := l.map fun s => List.range s.length

theorem pile_srt : ∀ l : List (List ℕ), pile (srt l) = List.range (pile l).length
  | [] => rfl
  | s :: l => by
    have := pile_srt l
    unfold srt at this ⊢
    rw [List.map_cons, pile, this, List.length_range, atop_range, pile_length]

theorem part_srt : ∀ (l : List (List ℕ)), part (srt l) = part l
  | [] => rfl
  | s :: l => by
    have := part_srt l
    unfold srt at this ⊢
    funext x
    rw [List.map_cons, part, this, List.length_range, part]

theorem off_srt : ∀ (l : List (List ℕ)), off (srt l) = off l
  | [] => rfl
  | s :: l => by
    have := off_srt l
    unfold srt at this ⊢
    funext i
    cases i with
    | zero => rfl
    | succ i => rw [List.map_cons, off, this, List.length_range, off]

/-- part `i` lies in one piece of the pile -/
theorem pile_split : ∀ {l : List (List ℕ)}, (∀ s ∈ l, ∀ x ∈ s, x < s.length) → ∀ {i : ℕ} (hi : i < l.length), ∃ U V : List ℕ,
    pile l = U ++ l[i].map (off l i + ·) ++ V ∧ (∀ x ∈ U, part l x ≠ i) ∧ (∀ x ∈ l[i].map (off l i + ·), part l x = i) ∧ ∀ x ∈ V, part l x ≠ i
  | [], _, i, hi => absurd hi (by simp)
  | s :: l, h, 0, _ => by
    refine ⟨[], (pile l).map (s.length + ·), by simp [pile, atop, off], by simp, fun x hx => ?_, fun x hx => ?_⟩
    · have : x ∈ s := by simpa [off] using hx
      simp [part, h s (by simp) x this]
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      rw [part_add]; omega
  | s :: l, h, i + 1, hi => by
    have hi' : i < l.length := by simpa using hi
    obtain ⟨U, V, h1, h2, h3, h4⟩ := pile_split (fun t ht => h t (by simp [ht])) hi'
    have e : ((s :: l)[i + 1]).map (off (s :: l) (i + 1) + ·) = (l[i].map (off l i + ·)).map (s.length + ·) := by
      simp [off, Function.comp_def, add_assoc]
    refine ⟨s ++ U.map (s.length + ·), V.map (s.length + ·), ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [e, pile, atop, h1]; simp
    · rcases List.mem_append.1 hx with hx | hx
      · simp [part, h s (by simp) x hx]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := h2 y hy
        rw [part_add]; omega
    · rw [e] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [part_add, h3 y hy]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := h4 y hy
      rw [part_add]; omega

/-! ### One part of a shortest sequence of flips -/

open Pancake.FT Pancake.Blank

/-- a shortest way to sort `s`, as flips of signed pancakes -/
theorem exists_sort {n : ℕ} {s : List ℕ} (h : s.Perm (List.range n)) :
    ∃ F ≤ cost n s, ∃ T : ℕ → Stack ℕ, Flips F T ∧ ltr (T 0) = s ∧ ltr (T F) = List.range n := by
  obtain ⟨ks, h1, h2⟩ := cost_spec h
  obtain ⟨T', h3, h4⟩ := Pancake.FT.Scat.lift_flips ks (s.map (·, true))
  obtain ⟨S, h5, h6, h7⟩ := exists_seq h3
  have e : (s.map (·, true)).map Prod.fst = s := by simp [Function.comp_def]
  refine ⟨ks.length, h1, S, h7, by rw [h5]; exact e, ?_⟩
  rw [h6, ltr, h4, e, h2]

/-- turning signed pancakes takes at least as long as turning them without signs -/
theorem cost_le_dist {n o : ℕ} {s : List ℕ} {T T' : Stack ℕ} (hs : s.Perm (List.range n)) (h : ltr T = s.map (o + ·))
    (h' : ltr T' = (List.range n).map (o + ·)) : cost n s ≤ Pancake.Blank.dist T T' := by
  obtain ⟨m, _, h1⟩ := ssort T' T (by rw [show T.map Prod.fst = _ from h, show T'.map Prod.fst = _ from h']; exact hs.map _)
  have h2 : SReach (Pancake.Blank.dist T T') T T' := Nat.sInf_mem (s := {m | SReach m T T'}) ⟨m, h1⟩
  obtain ⟨ks, h3, h4⟩ := h2.reach
  rw [show T.map Prod.fst = _ from h, show T'.map Prod.fst = _ from h', flips_map] at h4
  exact cost_le ⟨ks, h3, List.map_injective_iff.2 (add_right_injective o) h4⟩

/-- the pancakes of part `i` -/
def blk (l : List (List ℕ)) (i : ℕ) : Finset ℕ := (Finset.range (pile l).length).filter fun x => part l x = i

theorem mem_blk {l : List (List ℕ)} {i x : ℕ} : x ∈ blk l i ↔ x < (pile l).length ∧ part l x = i := by simp [blk]

theorem card_blk (l : List (List ℕ)) : ∑ i ∈ Finset.range l.length, (blk l i).card ≤ (pile l).length := by
  unfold blk
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem lt_of_perm {l : List (List ℕ)} (hl : ∀ s ∈ l, s.Perm (List.range s.length)) : ∀ s ∈ l, ∀ x ∈ s, x < s.length :=
  fun s hs _ hx => List.mem_range.1 ((hl s hs).subset hx)

/-- part `i` in a stack with the pile of `l` above one pancake -/
theorem part_block {l : List (List ℕ)} (hl : ∀ s ∈ l, s.Perm (List.range s.length)) {i : ℕ} (hi : i < l.length) {T : Stack ℕ}
    (h : ltr T = pile l ++ [(pile l).length]) :
    ltr (res (blk l i) T) = l[i].map (off l i + ·) ∧ blocks (blk l i) T ≤ 1 := by
  obtain ⟨U, V, h1, h2, h3, h4⟩ := pile_split (lt_of_perm hl) hi
  refine one_block (U := U) (V := V ++ [(pile l).length]) ?_ (fun a ha h5 => h2 a ha (mem_blk.1 h5).2) (fun a ha => mem_blk.2 ⟨?_, h3 a ha⟩) fun a ha h5 => ?_
  · rw [show T.map Prod.fst = _ from h, ← List.append_assoc, ← h1]
  · exact List.mem_range.1 ((pile_perm hl).subset (by rw [h1]; simp only [List.mem_append]; exact .inl (.inr ha)))
  · have h6 := mem_blk.1 h5
    rcases List.mem_append.1 ha with ha | ha
    · exact h4 a ha h6.2
    · rw [List.mem_singleton.1 ha] at h6; exact lt_irrefl _ h6.1

/-- **The cost of one part** is at most the number of flips that are priced for it, by the theorem on free blanks. -/
theorem part_cost {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, 0 ≤ C ∧ ∀ l : List (List ℕ), (∀ s ∈ l, s.Perm (List.range s.length)) →
    ∀ (F : ℕ) (T : ℕ → Stack ℕ), Flips F T → ltr (T 0) = pile l → ltr (T F) = List.range (pile l).length → ∀ (i : ℕ) (hi : i < l.length),
    (cost l[i].length l[i] : ℚ) ≤ price (blk l i) (fun j => T j ++ [((pile l).length, true)]) F + ε * (blk l i).card + C := by
  obtain ⟨C₀, h⟩ := free_blanks hε
  refine ⟨3 * max C₀ 0, by positivity, fun l hl F T hT h0 h1 i hi => ?_⟩
  have e0 : ltr (T 0 ++ [((pile l).length, true)]) = pile l ++ [(pile l).length] := by rw [ltr, List.map_append]; exact congrArg (· ++ _) h0
  have e1 : ltr (T F ++ [((pile l).length, true)]) = pile (srt l) ++ [(pile (srt l)).length] := by
    rw [ltr, List.map_append, pile_srt, List.length_range]; exact congrArg (· ++ _) h1
  have hl' : ∀ s ∈ srt l, s.Perm (List.range s.length) := fun s hs => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hs
    rw [List.length_range]
  have hb : blk (srt l) i = blk l i := by rw [blk, pile_srt, part_srt, List.length_range, blk]
  obtain ⟨a1, a2⟩ := part_block hl hi e0
  obtain ⟨b1, b2⟩ := part_block hl' (i := i) (by simpa [srt] using hi) e1
  rw [hb] at b1 b2
  have b3 : (srt l)[i]'(by simpa [srt] using hi) = List.range l[i].length := by simp [srt]
  rw [b3, off_srt] at b1
  have hp := pile_perm hl
  have h2 := h ℕ (blk l i) F (fun j => T j ++ [((pile l).length, true)]) ?_ ?_ (flips_below hT _)
  · have h3 : (cost l[i].length l[i] : ℚ) ≤ Pancake.Blank.dist (res (blk l i) (T 0 ++ [((pile l).length, true)]))
        (res (blk l i) (T F ++ [((pile l).length, true)])) := by exact_mod_cast cost_le_dist (hl _ (List.getElem_mem hi)) a1 b1
    have h4 : ((blocks (blk l i) (T 0 ++ [((pile l).length, true)]) + blocks (blk l i) (T F ++ [((pile l).length, true)]) + 1 : ℕ) : ℚ) ≤ 3 := by
      exact_mod_cast (by omega : blocks (blk l i) (T 0 ++ [((pile l).length, true)]) + blocks (blk l i) (T F ++ [((pile l).length, true)]) + 1 ≤ 3)
    have h5 := mul_le_mul_of_nonneg_left h4 (le_max_right C₀ 0)
    have h6 := mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (Nat.cast_nonneg (α := ℚ) (blocks (blk l i) (T 0 ++ [((pile l).length, true)]) + blocks (blk l i) (T F ++ [((pile l).length, true)]) + 1))
    linarith
  · rw [show (T 0 ++ [((pile l).length, true)]).map Prod.fst = _ from e0]
    have h3 := hp.append_right [(pile l).length]
    rw [← List.range_succ] at h3
    exact h3.nodup_iff.2 List.nodup_range
  · intro x hx
    rw [show (T 0 ++ [((pile l).length, true)]).map Prod.fst = _ from e0]
    exact List.mem_append_left _ (hp.mem_iff.2 (List.mem_range.2 (mem_blk.1 hx).1))

theorem breaks_eq : ∀ s : List ℕ, breaks s = nb (fun u v => if u + 1 = v ∨ v + 1 = u then 0 else 1) s
  | [] => rfl
  | [x] => rfl
  | x :: y :: s => by
    have h1 := breaks_eq (y :: s)
    have h2 : breaks (x :: y :: s) = (if x + 1 = y ∨ y + 1 = x then 0 else 1) + breaks (y :: s) := by
      unfold breaks
      rw [List.tail_cons, List.zip_cons_cons, List.filter_cons]
      by_cases h : x + 1 = y ∨ y + 1 = x
      · rcases h with h | h <;> simp [h]
      · rw [not_or] at h
        simp [h.1, h.2, add_comm]
    rw [h2, h1, nb_cons]

/-- the broken neighbours of part `i` -/
theorem breaks_le {l : List (List ℕ)} (hl : ∀ s ∈ l, s.Perm (List.range s.length)) {i : ℕ} (hi : i < l.length) (Z : List ℕ) :
    breaks l[i] ≤ nb (bad (part l) i) (pile l ++ Z) := by
  obtain ⟨U, V, h1, -, h3, -⟩ := pile_split (lt_of_perm hl) hi
  have h4 : breaks l[i] = nb (bad (part l) i) (l[i].map (off l i + ·)) := by
    rw [breaks_eq, nb_map]
    refine nb_congr _ fun u hu v hv => ?_
    have a1 := h3 _ (List.mem_map_of_mem hu)
    have a2 := h3 _ (List.mem_map_of_mem hv)
    simp only [bad, a1, a2, true_and]
    split_ifs <;> omega
  rw [h4, h1]
  exact ((nb_right _ _ U).trans (nb_left _ V _)).trans (nb_left _ Z _)

/-! ### Sums of stacks -/

theorem ltr_below (T : Stack ℕ) (z : ℕ × Bool) : ltr (T ++ [z]) = ltr T ++ [z.1] := by simp [ltr]

/-- the borders between the parts of a sorted pile -/
theorem cross_end (l : List (List ℕ)) : nb (cross (part l)) (List.range (pile l).length ++ [(pile l).length]) ≤ l.length := by
  have h := cross_range (part_mono l) (pile l).length
  rw [part_end, List.range_succ] at h
  omega

theorem bad_end (l : List (List ℕ)) (i : ℕ) : nb (bad (part l) i) (List.range (pile l).length ++ [(pile l).length]) = 0 := by
  rw [← List.range_succ]; exact bad_range _ _ _

/-- **Sums of stacks.** `cost - breaks` counts the wasted flips. A pile wastes at least a third of what its parts waste on their own. -/
theorem pile_cost {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ l : List (List ℕ), (∀ s ∈ l, s.Perm (List.range s.length)) →
    (l.map fun s => (cost s.length s : ℚ) + 2 * breaks s).sum ≤ 3 * cost (pile l).length (pile l) + ε * (pile l).length + C * l.length := by
  obtain ⟨C, _, h⟩ := part_cost hε
  refine ⟨C + 1, fun l hl => ?_⟩
  obtain ⟨F, hF, T, hT, h0, h1⟩ := exists_sort (pile_perm hl)
  have a := h l hl F T hT h0 h1
  set z : ℕ × Bool := ((pile l).length, true) with hz
  have b := count_many hT z (part l) l.length (blk l) (fun i _ y hy => (mem_blk.1 hy).2) fun i _ => by rw [ltr_below, h1]; exact bad_end l i
  have c := cross_end l
  have d := card_blk l
  rw [ltr_below, ltr_below, h0, h1] at b
  have e : (l.map fun s => (cost s.length s : ℚ) + 2 * breaks s).sum ≤ ∑ i ∈ Finset.range l.length,
      ((price (blk l i) (fun j => T j ++ [z]) F + ε * (blk l i).card + C : ℚ) + 2 * nb (bad (part l) i) (pile l ++ [(pile l).length])) := by
    rw [← Fin.sum_univ_fun_getElem, Finset.sum_range]
    refine Finset.sum_le_sum fun i _ => add_le_add (a i i.2) ?_
    have := breaks_le hl i.2 [(pile l).length]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by norm_num)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at e
  have f : (∑ i ∈ Finset.range l.length, (price (blk l i) (fun j => T j ++ [z]) F : ℚ)) +
      2 * ∑ i ∈ Finset.range l.length, (nb (bad (part l) i) (pile l ++ [(pile l).length]) : ℚ) ≤ 3 * cost (pile l).length (pile l) + l.length := by
    exact_mod_cast (by simp only [hz] at b ⊢; omega : ∑ i ∈ Finset.range l.length, price (blk l i) (fun j => T j ++ [z]) F +
      2 * ∑ i ∈ Finset.range l.length, nb (bad (part l) i) (pile l ++ [(pile l).length]) ≤ 3 * cost (pile l).length (pile l) + l.length)
  have g : ε * ∑ i ∈ Finset.range l.length, ((blk l i).card : ℚ) ≤ ε * (pile l).length :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast d) hε.le
  linarith

/-- **Two stacks.** -/
theorem atop_cost {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ (m n : ℕ) (s t : List ℕ), s.Perm (List.range m) → t.Perm (List.range n) →
    (cost m s : ℚ) + breaks s + 2 * breaks t ≤ 2 * cost (m + n) (atop m s t) + ε * (m + n) + C := by
  obtain ⟨C, _, h⟩ := part_cost hε
  refine ⟨C + 2, fun m n s t hs ht => ?_⟩
  obtain rfl : s.length = m := by simpa using hs.length_eq
  obtain rfl : t.length = n := by simpa using ht.length_eq
  have hl : ∀ u ∈ [s, t], u.Perm (List.range u.length) := fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hs
    · rw [List.mem_singleton.1 hu]; exact ht
  have e1 : pile [s, t] = atop s.length s t := by simp [pile, atop]
  have e2 : (atop s.length s t).length = s.length + t.length := by simp [atop]
  obtain ⟨F, hF, T, hT, h0, h1⟩ := exists_sort (pile_perm hl)
  have a := h [s, t] hl F T hT h0 h1 0 (by simp)
  have b := count_two hT ((pile [s, t]).length, true) (part [s, t]) (blk [s, t] 0) (fun y hy => (mem_blk.1 hy).2)
    fun i _ => by rw [ltr_below, h1]; exact bad_end _ i
  have c := cross_end [s, t]
  have d1 := breaks_le hl (i := 0) (by simp) [(pile [s, t]).length]
  have d2 := breaks_le hl (i := 1) (by simp) [(pile [s, t]).length]
  have d3 : (blk [s, t] 0).card ≤ (pile [s, t]).length := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  rw [ltr_below, ltr_below, h0, h1] at b
  dsimp only at b
  rw [e1] at hF a b c d1 d2 d3
  rw [e2] at hF a b c d1 d2 d3
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons, List.length_nil] at a c d1 d2
  have f : price (blk [s, t] 0) (fun j => T j ++ [(s.length + t.length, true)]) F + breaks s + 2 * breaks t ≤
      2 * cost (s.length + t.length) (atop s.length s t) + 2 := by omega
  have f' : (price (blk [s, t] 0) (fun j => T j ++ [(s.length + t.length, true)]) F : ℚ) + breaks s + 2 * breaks t ≤
      2 * cost (s.length + t.length) (atop s.length s t) + 2 := by exact_mod_cast f
  have g : ε * ((blk [s, t] 0).card : ℚ) ≤ ε * (s.length + t.length) := mul_le_mul_of_nonneg_left (by exact_mod_cast d3) hε.le
  linarith

/-! ### Stacks without consecutive neighbours -/

/-- the most flips for a stack of `n` pancakes without neighbours that are consecutive numbers -/
noncomputable def P₀ (n : ℕ) : ℕ := sSup (cost n '' {s | s.Perm (List.range n) ∧ breaks s + 1 = n})

/-- some stack needs `P₀ n` flips, or there is no stack of this kind -/
theorem exists_P₀ (n : ℕ) : (∃ s : List ℕ, s.Perm (List.range n) ∧ breaks s + 1 = n ∧ cost n s = P₀ n) ∨ P₀ n = 0 := by
  rcases Set.eq_empty_or_nonempty {s : List ℕ | s.Perm (List.range n) ∧ breaks s + 1 = n} with h | h
  · right; rw [P₀, h]; simp
  · obtain ⟨s, ⟨h1, h2⟩, h3⟩ := Nat.sSup_mem (h.image (cost n)) ⟨P n, by rintro _ ⟨s, hs, rfl⟩; exact cost_le_P hs.1⟩
    exact .inl ⟨s, h1, h2, h3⟩

theorem breaks_con : ∀ s : List ℕ, s.length ≤ breaks s + con s + 1
  | [] => by simp
  | [x] => by simp
  | x :: y :: s => by
    have h := breaks_con (y :: s)
    rw [breaks_eq] at h ⊢
    rw [List.length_cons, nb_cons, con]
    split_ifs <;> omega

theorem con_zig_zero (c k : ℕ) : con (zig c k) = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    have e : zig c (k + 1) = zig c k ++ [2 * k + c] := by simp [zig, List.range_succ]
    rw [e]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [con_zig c k hk [] _ (by omega) (by omega)]; rfl

/-- first the even numbers, then the odd numbers -/
theorem exists_breaks (n : ℕ) : ∃ t : List ℕ, t.Perm (List.range n) ∧ n ≤ breaks t + 2 := by
  have hp : (zig 0 ((n + 1) / 2) ++ zig 1 (n / 2)).Perm (List.range n) := by
    refine zig_perm _ _ 0 1 n rfl fun x => ⟨fun h => ?_, by rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> omega⟩
    rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
    · exact .inl ⟨j, by omega, rfl⟩
    · exact .inr ⟨j, by omega, rfl⟩
  refine ⟨_, hp, ?_⟩
  have h1 := breaks_con (zig 0 ((n + 1) / 2) ++ zig 1 (n / 2))
  have h2 := (con_append (zig 0 ((n + 1) / 2)) (zig 1 (n / 2))).2
  rw [con_zig_zero, con_zig_zero] at h2
  rw [hp.length_eq, List.length_range] at h1
  omega

/-- **Two sizes.** -/
theorem P_add {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ m n : ℕ, (P₀ m : ℚ) + m + 2 * n ≤ 2 * P (m + n) + ε * (m + n) + C := by
  obtain ⟨C, h⟩ := atop_cost hε
  refine ⟨max C 0 + 6, fun m n => ?_⟩
  have hC := le_max_left C 0
  have hC' := le_max_right C 0
  rcases exists_P₀ m with ⟨s, hs, h1, h2⟩ | h1
  · obtain ⟨t, ht, h3⟩ := exists_breaks n
    have h4 := h m n s t hs ht
    have h5 : (cost (m + n) (atop m s t) : ℚ) ≤ P (m + n) := by exact_mod_cast cost_le_P (atop_perm hs ht)
    have h6 : (n : ℚ) ≤ breaks t + 2 := by exact_mod_cast h3
    have h7 : (breaks s : ℚ) + 1 = m := by exact_mod_cast h1
    rw [h2] at h4
    linarith
  · have h2 : m + n ≤ P (m + n) + 3 := by
      by_cases h3 : 4 ≤ m + n
      · exact (le_P_self _ h3).trans (Nat.le_add_right _ _)
      · omega
    have h3 : (m : ℚ) + n ≤ P (m + n) + 3 := by exact_mod_cast h2
    have h4 : 0 ≤ ε * (m + n) := by positivity
    have h5 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    rw [h1, Nat.cast_zero]
    linarith

/-! ### The rate -/

/-- equal stacks on top of each other -/
theorem pile_replicate (s : List ℕ) (k : ℕ) : pile (List.replicate k s) = copies s.length s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, pile, ih, add_comm k 1, copies_add, copies_one, one_mul]

/-- `k` copies of a stack waste at least a third of `k` times its waste. So the rate of every stack is bounded below. -/
theorem rate_ge {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ (n : ℕ) (s : List ℕ), s.Perm (List.range n) →
    (cost n s : ℝ) + 2 * breaks s - ε * n - C ≤ 3 * rate n s := by
  obtain ⟨C, h⟩ := pile_cost hε
  refine ⟨C, fun n s hs => ?_⟩
  obtain rfl : s.length = n := by simpa using hs.length_eq
  have h1 : ((cost s.length s : ℝ) + 2 * breaks s - ε * s.length - C) / 3 ≤ rate s.length s := le_rate hs (C := 0) fun k => by
    have h2 := h (List.replicate k s) fun t ht => by rw [List.eq_of_mem_replicate ht]; exact hs
    have h3 : (copies s.length s k).length = k * s.length := by simpa using (copies_perm hs k).length_eq
    rw [List.map_replicate, List.sum_replicate, pile_replicate, h3, List.length_replicate, nsmul_eq_mul] at h2
    have h4 : (k : ℝ) * ((cost s.length s : ℝ) + 2 * breaks s) ≤
        3 * cost (k * s.length) (copies s.length s k) + ε * (k * s.length) + C * k := by exact_mod_cast h2
    linarith
  linarith

/-- **The rate.** -/
theorem liminf_ge : 1 + (limsup (fun n : ℕ => (P₀ n : ℝ) / n) atTop - 1) / 3 ≤ Lstar := by
  suffices h : limsup (fun n : ℕ => (P₀ n : ℝ) / n) atTop ≤ 3 * Lstar - 2 by linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, h1, h2⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
  obtain ⟨C, hC⟩ := rate_ge (ε := ε) (by exact_mod_cast h1)
  have h3 : Tendsto (fun n : ℕ => ((max C 0 + 2 : ℚ) : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) fun n => by positivity) ?_
  filter_upwards [h3.eventually_lt_const (show (0 : ℝ) < δ / 2 by positivity), eventually_gt_atTop 0] with n h4 h5
  have h5' : (0 : ℝ) < n := by exact_mod_cast h5
  rw [div_lt_iff₀ h5'] at h4
  rw [div_le_iff₀ h5']
  push_cast at h4
  have h6 := le_max_left (C : ℝ) 0
  have h7 := le_max_right (C : ℝ) 0
  have h8 : (ε : ℝ) * n ≤ δ / 2 * n := mul_le_mul_of_nonneg_right h2.le h5'.le
  rcases exists_P₀ n with ⟨s, hs, h9, h10⟩ | h9
  · have h11 := hC n s hs
    have h12 := (rate_le_best hs).trans (best_le_Lstar n)
    have h13 : (breaks s : ℝ) + 1 = n := by exact_mod_cast h9
    rw [h10] at h11
    linarith
  · have h10 := mul_le_mul_of_nonneg_right le_Lstar h5'.le
    rw [h9, Nat.cast_zero]
    nlinarith

end Pancake.Sums
