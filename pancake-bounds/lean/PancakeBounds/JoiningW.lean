import PancakeBounds.JoinWindow
import PancakeBounds.JoinWinClock

/-!
# Joining two plans, the rows of the first one chosen while it runs

`joining_windows` is `batching_joiningS` for a first plan whose rows are made for given windows (`Windowed`). For every choice of
windows there may be another plan and another target stack `Q`; only the ends that stay free (`U`), the operation of every
free end (`own`), and the signs on the side of the target (`sgn`) must always be the same.
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α : Type}

/-- the first and the last end of a row are free -/
theorem end_free {G F E : Links α} {ops : List (List (Row α))} (hG : ∃ T, Full T ∧ Realizes T G)
    (h : IsPlan G F E ops) {r : Row α} (hr : r ∈ ops.flatten) {v : Visit α} (hv : v ∈ r) {e : End α}
    (hside : (e = v.1 ∧ r.head? = some v) ∨ (e = v.2 ∧ r.getLast? = some v)) : ¬ ∃ f, s(e, f) ∈ E ∪ F := by
  classical
  have hM := Matching.of_real hG
  have hS := plan_sep h
  have hne : ∀ r ∈ ops.flatten, ∀ v ∈ r, v.1 ≠ v.2 := fun r hr v hv =>
    cut_ne hG (hS.sub r hr (cut_mem hv))
  have hev : IsEnd e v := hside.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  rintro ⟨f, hf⟩
  rcases hf with hf | hf
  · obtain ⟨r', hr', h1⟩ := (h.contacts _).1 hf
    obtain ⟨A, u, u', C, h2, h3⟩ := contacts_iff.1 h1
    have hn : r'.Nodup := List.Nodup.of_map _ (hS.nd r' hr')
    have mu : u ∈ r' := by rw [h2]; simp
    have mu' : u' ∈ r' := by rw [h2]; simp
    rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩
    · obtain ⟨rfl, rfl⟩ := hS.ends hM hr hr' hv mu hev (Or.inr h4)
      rcases hside with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact hne r hr v hv (h5.symm.trans h4)
      · obtain ⟨V, hV⟩ : ∃ V, r = V ++ [v] := by
          rcases List.eq_nil_or_concat r with rfl | ⟨r₁, w, h⟩
          · simp at h5
          · rw [h] at h5; simp at h5; exact ⟨r₁, by rw [h, h5]; simp⟩
        have := (nodup_split (h2 ▸ hn) (h2.symm.trans hV)).2
        simp at this
    · obtain ⟨rfl, rfl⟩ := hS.ends hM hr hr' hv mu' hev (Or.inl h4)
      rcases hside with ⟨-, h5⟩ | ⟨h5, -⟩
      · obtain ⟨V, hV⟩ : ∃ V, r = v :: V := by
          cases r with
          | nil => simp at h5
          | cons w V => simp at h5; exact ⟨V, by rw [h5]⟩
        have h6 : (A ++ [u]) ++ v :: C = [] ++ v :: V := by
          rw [List.nil_append, ← hV, h2]; simp
        have := (nodup_split (by rw [h2] at hn; simpa using hn) h6).1
        simp at this
      · exact hne r hr v hv (h4.symm.trans h5)
  · obtain ⟨f', h1, -⟩ := isEnd_link hev
    have h2 := (h.all (cut v)).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩
    rw [h1] at h2
    rw [← hM e f f' (h.keep hf) h2.1] at h2
    exact h2.2 hf

section ends
variable {G F E : Links α} {ops : List (List (Row α))} {Ain Aout : Finset (End α)} {op k : End α → ℕ}

theorem Ends.mem_in (hE : Ends G F E ops Ain Aout op k) (hG : ∃ T, Full T ∧ Realizes T G) (h : IsPlan G F E ops)
    {r : Row α} (hr : r ∈ ops.flatten) {v : Visit α} (hv : r.head? = some v) : v.1 ∈ Ain := by
  have hS := plan_sep h
  have hM := Matching.of_real hG
  have hvr := List.mem_of_head? hv
  have h1 := end_free hG h hr hvr (Or.inl ⟨rfl, hv⟩)
  by_contra h2
  have h3 : v.1 ∈ Aout := by
    by_contra h3
    rcases hE.other _ h2 h3 with h4 | h4
    · exact h1 h4
    · exact h4 ⟨v.2, hS.sub r hr (cut_mem hvr)⟩
  obtain ⟨i, r', h4, -, -, h5⟩ := hE.row _ (Or.inr h3)
  obtain ⟨v', h6, h7⟩ := h5 h3
  have h8 : r' ∈ ops.flatten := mem_ops.2 ⟨_, _, h4⟩
  obtain ⟨rfl, rfl⟩ := hS.ends hM hr h8 hvr (List.mem_of_getLast? h6) (e := v.1) (Or.inl rfl) (Or.inr h7)
  exact cut_ne hG (hS.sub r hr (cut_mem hvr)) h7

theorem Ends.mem_out (hE : Ends G F E ops Ain Aout op k) (hG : ∃ T, Full T ∧ Realizes T G) (h : IsPlan G F E ops)
    {r : Row α} (hr : r ∈ ops.flatten) {v : Visit α} (hv : r.getLast? = some v) : v.2 ∈ Aout := by
  have hS := plan_sep h
  have hM := Matching.of_real hG
  have hvr := List.mem_of_getLast? hv
  have h1 := end_free hG h hr hvr (Or.inr ⟨rfl, hv⟩)
  by_contra h2
  have h3 : v.2 ∈ Ain := by
    by_contra h3
    rcases hE.other _ h3 h2 with h4 | h4
    · exact h1 h4
    · exact h4 ⟨v.1, by rw [Sym2.eq_swap]; exact hS.sub r hr (cut_mem hvr)⟩
  obtain ⟨i, r', h4, -, h5, -⟩ := hE.row _ (Or.inl h3)
  obtain ⟨v', h6, h7⟩ := h5 h3
  have h8 : r' ∈ ops.flatten := mem_ops.2 ⟨_, _, h4⟩
  obtain ⟨rfl, rfl⟩ := hS.ends hM hr h8 hvr (List.mem_of_head? h6) (e := v.2) (Or.inr rfl) (Or.inl h7)
  exact cut_ne hG (hS.sub r hr (cut_mem hvr)) h7.symm

/-- every row has one input and one output, also in a part of the operations -/
theorem Ends.balance (hE : Ends G F E ops Ain Aout op k) (hG : ∃ T, Full T ∧ Realizes T G) (h : IsPlan G F E ops)
    (own : End α → ℕ) (hown : ∀ r ∈ ops.flatten, ∀ v v', r.head? = some v → r.getLast? = some v' → own v.1 = own v'.2)
    (p : ℕ → Prop) [DecidablePred p] :
    (Ain.filter fun e => p (own e)).card = (Aout.filter fun e => p (own e)).card := by
  classical
  have hS := plan_sep h
  have hM := Matching.of_real hG
  rcases isEmpty_or_nonempty (Visit α) with hemp | hnon
  · rw [eq_empty_of_forall_notMem (s := Ain) fun e _ => hemp.false (e, e),
      eq_empty_of_forall_notMem (s := Aout) fun e _ => hemp.false (e, e)]
  have hhead : ∀ r ∈ ops.flatten, ∃ v, r.head? = some v := fun r hr =>
    ⟨_, List.head?_eq_some_head (h.nonempty r hr)⟩
  have hlast : ∀ r ∈ ops.flatten, ∃ v, r.getLast? = some v := fun r hr =>
    ⟨_, List.getLast?_eq_some_getLast (h.nonempty r hr)⟩
  choose! hd hd1 using hhead
  choose! la la1 using hlast
  have e1 : (Ain.filter fun e => p (own e)) =
      (ops.flatten.toFinset.filter fun r => p (own (hd r).1)).image fun r => (hd r).1 := by
    ext e
    simp only [mem_filter, mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨he, hp⟩
      obtain ⟨i, r, h1, -, h2, -⟩ := hE.row e (Or.inl he)
      obtain ⟨v, h3, h4⟩ := h2 he
      have hr : r ∈ ops.flatten := mem_ops.2 ⟨_, _, h1⟩
      have h5 : hd r = v := Option.some_inj.1 ((hd1 r hr).symm.trans h3)
      exact ⟨r, ⟨hr, by rw [h5, ← h4]; exact hp⟩, by rw [h5, h4]⟩
    · rintro ⟨r, ⟨hr, hp⟩, rfl⟩
      exact ⟨hE.mem_in hG h hr (hd1 r hr), hp⟩
  have e2 : (Aout.filter fun e => p (own e)) =
      (ops.flatten.toFinset.filter fun r => p (own (hd r).1)).image fun r => (la r).2 := by
    ext e
    simp only [mem_filter, mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨he, hp⟩
      obtain ⟨i, r, h1, -, -, h2⟩ := hE.row e (Or.inr he)
      obtain ⟨v, h3, h4⟩ := h2 he
      have hr : r ∈ ops.flatten := mem_ops.2 ⟨_, _, h1⟩
      have h5 : la r = v := Option.some_inj.1 ((la1 r hr).symm.trans h3)
      exact ⟨r, ⟨hr, by rw [hown r hr _ _ (hd1 r hr) (la1 r hr), h5, ← h4]; exact hp⟩, by rw [h5, h4]⟩
    · rintro ⟨r, ⟨hr, hp⟩, rfl⟩
      exact ⟨hE.mem_out hG h hr (la1 r hr), by rw [← hown r hr _ _ (hd1 r hr) (la1 r hr)]; exact hp⟩
  have hR : ∀ {r}, r ∈ ops.flatten.toFinset.filter (fun r => p (own (hd r).1)) → r ∈ ops.flatten := fun hr =>
    List.mem_toFinset.1 (mem_filter.1 hr).1
  rw [e1, e2, card_image_of_injOn, card_image_of_injOn]
  · intro r hr r' hr' h1
    have hr := hR hr; have hr' := hR hr'
    exact (hS.ends hM hr hr' (List.mem_of_getLast? (la1 r hr)) (List.mem_of_getLast? (la1 r' hr')) (e := (la r).2)
      (Or.inr rfl) (Or.inr h1)).1
  · intro r hr r' hr' h1
    have hr := hR hr; have hr' := hR hr'
    exact (hS.ends hM hr hr' (List.mem_of_head? (hd1 r hr)) (List.mem_of_head? (hd1 r' hr')) (e := (hd r).1)
      (Or.inl rfl) (Or.inl h1)).1
end ends

/-- what the first plan, the second plan and the target stack must satisfy for given windows -/
structure WinData [Fintype α] (GP F : Links α) (B D L N : ℕ) (own : End α → ℕ) (sgn : End α → Bool) (U : Finset (End α))
    (w : ℕ → ℕ) (kept : Set ℕ) (Q : Stack α) (GQ E : Links α) (opsP opsQ : List (List (Row α))) : Prop where
  full : Full Q
  sub : GQ ⊆ links Q
  loss : (links Q \ GQ).ncard ≤ L
  disj : Disjoint E F
  planP : IsPlan GP F E opsP
  len : opsP.length = N
  win : Windowed GP opsP B w kept
  planQ : IsPlan GQ E F opsQ
  flex : Flexible GQ opsQ B D
  free : ∀ e, e ∈ U ↔ (∃ f, s(e, f) ∈ GP) ∧ (∃ f, s(e, f) ∈ GQ) ∧ ¬ ∃ f, s(e, f) ∈ E ∪ F
  own : ∀ (i : Fin opsP.length), ∀ r ∈ opsP[i], ∀ v, (r.head? = some v → own v.1 = i) ∧ (r.getLast? = some v → own v.2 = i)
  sgn : ∀ r ∈ opsQ.flatten, ∀ v, (r.head? = some v → sgn v.1 = false) ∧ (r.getLast? = some v → sgn v.2 = true)

/-- the signs of a part of the free ends nearly cancel if those of all free ends cancel in every part -/
theorem part_sum [DecidableEq α] {Ain Aout U : Finset (End α)} (hd : Disjoint Ain Aout) (hU : U ⊆ Ain ∪ Aout) {κ : Type} [Fintype κ]
    [DecidableEq κ] (lab : End α → κ)
    (hb : ∀ a, (Ain.filter fun e => lab e = a).card = (Aout.filter fun e => lab e = a).card) {w : ℕ}
    (hw : ((Ain ∪ Aout) \ U).card ≤ w) :
    ∑ a, |∑ e ∈ U.filter (fun e => lab e = a), sig (decide (e ∈ Aout))| ≤ w := by
  have h1 : ∀ a, |∑ e ∈ U.filter (fun e => lab e = a), sig (decide (e ∈ Aout))| ≤
      (((Ain ∪ Aout) \ U).filter fun e => lab e = a).card := by
    intro a
    have a0 : Disjoint (Ain.filter fun e => lab e = a) (Aout.filter fun e => lab e = a) :=
      disjoint_filter_filter hd
    have a1 : U.filter (fun e => lab e = a) ⊆ (Ain.filter fun e => lab e = a) ∪ (Aout.filter fun e => lab e = a) := by
      rw [← filter_union]; exact filter_subset_filter _ hU
    have a2 := sig_sum a0 (hb a) a1 (w := (((Ain ∪ Aout) \ U).filter fun e => lab e = a).card) (by
      refine card_le_card fun e he => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.1 he
      rw [← filter_union] at h1
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨h3, fun h => h2 (mem_filter.2 ⟨h, h4⟩)⟩, h4⟩)
    refine le_trans (le_of_eq ?_) a2
    congr 1
    refine sum_congr rfl fun e he => ?_
    have h4 := (mem_filter.1 he).2
    congr 1
    simp [h4]
  refine (sum_le_sum fun a _ => h1 a).trans ?_
  have h2 := card_eq_sum_card_fiberwise (s := (Ain ∪ Aout) \ U) (f := lab) (t := univ) (fun _ _ => mem_univ _)
  rw [← Nat.cast_sum, ← h2]
  exact_mod_cast hw

/-- the facts about the free ends that do not depend on the windows -/
theorem WinData.ends [Fintype α] [DecidableEq α] {P : Stack α} {GP F : Links α} {B D L N : ℕ} {own : End α → ℕ} {sgn : End α → Bool}
    {U : Finset (End α)} {w : ℕ → ℕ} {kept : Set ℕ} {Q : Stack α} {GQ E : Links α} {opsP opsQ : List (List (Row α))}
    (hP : Full P) (hLP : (links P \ GP).ncard ≤ L)
    (d : WinData GP F B D L N own sgn U w kept Q GQ E opsP opsQ) {Pin Pout Qin Qout : Finset (End α)} {pop pk qop qk : End α → ℕ}
    (hEP : Ends GP F E opsP Pin Pout pop pk) (hEQ : Ends GQ E F opsQ Qin Qout qop qk) :
    (∀ e ∈ U, e ∈ Pin ∨ e ∈ Pout) ∧ (∀ e ∈ U, e ∈ Qin ∨ e ∈ Qout) ∧ ((Pin ∪ Pout) \ U).card ≤ 2 * L + 2 ∧
      ((Qin ∪ Qout) \ U).card ≤ 2 * L + 2 ∧ (∀ e, e ∈ Pin ∨ e ∈ Pout → pop e = own e ∧ own e < N) ∧
      (∀ e, e ∈ Qin ∨ e ∈ Qout → decide (e ∈ Qout) = sgn e) := by
  classical
  have h1 : ∀ e ∈ U, e ∈ Pin ∨ e ∈ Pout := by
    intro e he
    obtain ⟨a1, a2, a3⟩ := (d.free e).1 he
    by_contra hcon
    push Not at hcon
    exact (hEP.other e hcon.1 hcon.2).elim a3 fun h => h a1
  have h2 : ∀ e ∈ U, e ∈ Qin ∨ e ∈ Qout := by
    intro e he
    obtain ⟨a1, a2, a3⟩ := (d.free e).1 he
    by_contra hcon
    push Not at hcon
    exact (hEQ.other e hcon.1 hcon.2).elim (fun ⟨f, hf⟩ => a3 ⟨f, hf.symm⟩) fun h => h a2
  have uP : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP).card ≤ 2 * L + 2 := by
    convert unlinked_card hP hLP
  have uQ : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ).card ≤ 2 * L + 2 := by
    convert unlinked_card d.full d.loss
  -- a free end of one plan has a link there
  have lP : ∀ e, e ∈ Pin ∨ e ∈ Pout → ∃ f, s(e, f) ∈ GP := by
    intro e he
    obtain ⟨i, r, a1, -, a2, a3⟩ := hEP.row e he
    have hr : r ∈ opsP.flatten := mem_ops.2 ⟨_, _, a1⟩
    rcases he with he | he
    · obtain ⟨v, b1, rfl⟩ := a2 he
      exact ⟨v.2, (plan_sep d.planP).sub r hr (cut_mem (List.mem_of_head? b1))⟩
    · obtain ⟨v, b1, rfl⟩ := a3 he
      exact ⟨v.1, by rw [Sym2.eq_swap]; exact (plan_sep d.planP).sub r hr (cut_mem (List.mem_of_getLast? b1))⟩
  have lQ : ∀ e, e ∈ Qin ∨ e ∈ Qout → ∃ f, s(e, f) ∈ GQ := by
    intro e he
    obtain ⟨i, r, a1, -, a2, a3⟩ := hEQ.row e he
    have hr : r ∈ opsQ.flatten := mem_ops.2 ⟨_, _, a1⟩
    rcases he with he | he
    · obtain ⟨v, b1, rfl⟩ := a2 he
      exact ⟨v.2, (plan_sep d.planQ).sub r hr (cut_mem (List.mem_of_head? b1))⟩
    · obtain ⟨v, b1, rfl⟩ := a3 he
      exact ⟨v.1, by rw [Sym2.eq_swap]; exact (plan_sep d.planQ).sub r hr (cut_mem (List.mem_of_getLast? b1))⟩
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · refine (card_le_card fun e he => ?_).trans uQ
    obtain ⟨a1, a2⟩ := mem_sdiff.1 he
    have a1 := mem_union.1 a1
    exact mem_filter.2 ⟨mem_univ _, fun h => a2 ((d.free e).2 ⟨lP e a1, h, hEP.free e a1⟩)⟩
  · refine (card_le_card fun e he => ?_).trans uP
    obtain ⟨a1, a2⟩ := mem_sdiff.1 he
    have a1 := mem_union.1 a1
    exact mem_filter.2 ⟨mem_univ _, fun h => a2 ((d.free e).2 ⟨h, lQ e a1, fun ⟨f, hf⟩ => hEQ.free e a1 ⟨f, hf.symm⟩⟩)⟩
  · intro e he
    obtain ⟨i, r, a1, a0, a2, a3⟩ := hEP.row e he
    have h3 : own e = i := by
      rcases he with he | he
      · obtain ⟨v, b1, rfl⟩ := a2 he; exact (d.own i r a1.mem v).1 b1
      · obtain ⟨v, b1, rfl⟩ := a3 he; exact (d.own i r a1.mem v).2 b1
    exact ⟨a0.trans h3.symm, by rw [h3, ← d.len]; exact i.2⟩
  · intro e he
    obtain ⟨i, r, a1, a0, a2, a3⟩ := hEQ.row e he
    have hr : r ∈ opsQ.flatten := mem_ops.2 ⟨_, _, a1⟩
    by_cases h3 : e ∈ Qout
    · obtain ⟨v, b1, rfl⟩ := a3 h3
      rw [(d.sgn r hr v).2 b1]; simp [h3]
    · obtain ⟨v, b1, rfl⟩ := a2 (he.resolve_right h3)
      rw [(d.sgn r hr v).1 b1]; simp [h3]

set_option maxHeartbeats 4000000 in
/-- **Joining with windows.** `K` is the relation "neighbour" between the `N` operations of the first plan. If for all windows, in
which the operations in `kept` have no neighbour in their own window, there are plans as in `WinData`, then for some choice of
windows the joined plan is as short as in `batching_joiningS`. -/
theorem joining_windows (hBat : Batching) : ∃ c : ℚ, 0 ≤ c ∧ ∀ (B D : ℕ) (ε : ℚ), 0 < ε → ∃ n₀ : ℕ,
    ∀ (α : Type) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α → ∀ (P : Stack α) (GP F : Links α) (N L : ℕ)
      (K : ℕ → ℕ → Prop) (own : End α → ℕ) (sgn : End α → Bool) (U : Finset (End α)) (Ok : Stack α → Links α → Prop),
      Full P → GP ⊆ links P → (links P \ GP).ncard ≤ L → (∀ i j, K i j → K j i) →
      (∀ i, ∀ S : Finset ℕ, (∀ j ∈ S, j < N ∧ K i j) → S.card ≤ D) → N ≤ Fintype.card α →
      (∀ (w : ℕ → ℕ) (kept : Set ℕ), (∀ i ∈ kept, i < N) → (∀ i ∈ kept, ∀ j ∈ kept, i ≠ j → K i j → w i ≠ w j) →
        ∃ (Q : Stack α) (GQ E : Links α) (opsP opsQ : List (List (Row α))), Ok Q E ∧
          WinData GP F B D L N own sgn U w kept Q GQ E opsP opsQ) →
      ∃ (m : ℕ) (Q : Stack α) (E : Links α), Ok Q E ∧ SReach m P Q ∧
        (m : ℚ) ≤ 2 * Fintype.card α - E.ncard - F.ncard + c * (L + 1) + ε * Fintype.card α := by
  classical
  refine ⟨60, by norm_num, ?_⟩
  intro B₀ D ε hε
  set B := B₀ + 1 with hB
  set ε₁ : ℚ := ε / 60 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨g, hg0, hside⟩ := side_eps hBat B (by omega) ε₁ hε₁0
  obtain ⟨t, n₄, hwin⟩ := windows B D ε₁ hε₁0
  obtain ⟨j, n₁, hclk⟩ := two_clocks_lab B D t ε₁ hε₁0
  obtain ⟨n₂, hn₂⟩ := hside ((t + 1) * (j + 1 + B))
  obtain ⟨n₅, hn₅⟩ := hside (j + 1)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (((t + 1) * ((j + 1) * ((j + 1) * 2)) * (4 * 7 ^ g) : ℚ) / ε₁)
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ n₅))), ?_⟩
  intro α _ _ hα P GP F N L K own sgn U Ok hP hGP hLP hKs hKD hNα hyp
  simp only [max_le_iff] at hα
  obtain ⟨hα1, hα2, hα3, hα4, hα5⟩ := hα
  have hα3 : (n₃ : ℚ) ≤ Fintype.card α := by exact_mod_cast hα3
  have up : ∀ {G : Links α} {ops}, Flexible G ops B₀ D → Flexible G ops B D := fun h =>
    ⟨fun o ho => (h.size o ho).trans (by omega), h.order, h.conflict⟩
  have hGr : ∃ T, Full T ∧ Realizes T GP := ⟨P, hP, hGP⟩
  -- the free ends: any choice of windows tells us enough
  obtain ⟨Q₀, GQ₀, E₁, opsP₀, opsQ₀, -, d₀⟩ := hyp (fun _ => 0) ∅ (by simp) (by simp)
  obtain ⟨Pin₀, Pout₀, pop₀, pk₀, hEP₀⟩ := plan_ends hGr d₀.planP
  obtain ⟨Qin₀, Qout₀, qop₀, qk₀, hEQ₀⟩ := plan_ends ⟨Q₀, d₀.full, d₀.sub⟩ d₀.planQ
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := d₀.ends hP hLP hEP₀ hEQ₀
  have hUown : ∀ e ∈ U, own e < N := fun e he => (u5 e (u1 e he)).2
  have hUfib : ∀ i, (U.filter fun e => own e = i).card ≤ 2 * B := by
    intro i
    have h1 := hEP₀.fiber (B := B) (fun o ho => (d₀.win.size o ho).trans (by omega)) U u1 i
    refine le_trans (le_of_eq ?_) h1
    congr 1
    exact filter_congr fun e he => by rw [(u5 e (u1 e he)).1]
  have hUsgn : |∑ e ∈ U, sig (sgn e)| ≤ ((2 * L + 2 : ℕ) : ℚ) := by
    have h1 := sig_sum hEQ₀.disj hEQ₀.same (fun e he => mem_union.2 (u2 e he)) u4
    rwa [sum_congr rfl fun e he => by rw [u6 e (u2 e he)]] at h1
  -- the windows
  obtain ⟨w, lost, w1, w2, w3, w4⟩ := hwin (Fintype.card α) hα4 U own K N sgn hKs
    (fun i => hKD i _ fun j hj => ⟨mem_range.1 (mem_filter.1 hj).1, (mem_filter.1 hj).2⟩) hNα hUown hUfib
  let kept : Set ℕ := {i | i < N ∧ i ∉ lost}
  obtain ⟨Q, GQ, E, opsP, opsQ, hOk, d⟩ := hyp (fun i => (w i).val) kept (fun i hi => hi.1)
    (fun i hi j hj hij hk he => w3 i hi.1 hi.2 j hj.1 (Ne.symm hij) hk (ZMod.val_injective _ he))
  have hQ := d.full
  have hGQ := d.sub
  have hLQ := d.loss
  have hEF := d.disj
  have hpP := d.planP
  have hpQ := d.planQ
  have hwP : Windowed GP opsP B (fun i => (w i).val) kept :=
    ⟨fun o ho => (d.win.size o ho).trans (by omega), d.win.works, d.win.apart⟩
  obtain ⟨Pin, Pout, pop, pk, hEP⟩ := plan_ends hGr hpP
  obtain ⟨Qin, Qout, qop, qk, KQ, IQ, hEQ, hKQ, hDQ, hIQ, hopQ, hSQ⟩ := side_data hQ hGQ hpQ (up d.flex)
  obtain ⟨hE₀P, hE₀Q, wP, wQ, hpop, hsQ⟩ := d.ends hP hLP hEP hEQ
  -- the sums of the signs in the windows
  have hownrow : ∀ r ∈ opsP.flatten, ∀ v v', r.head? = some v → r.getLast? = some v' → own v.1 = own v'.2 := by
    intro r hr v v' hv hv'
    obtain ⟨i, k, h1⟩ := mem_ops.1 hr
    rw [(d.own i r h1.mem v).1 hv, (d.own i r h1.mem v').2 hv']
  have sumPw := part_sum hEP.disj (fun e he => mem_union.2 (hE₀P e he)) (fun e => w (own e))
    (fun a => hEP.balance hGr hpP own hownrow fun i => w i = a) wP
  have sumQw : ∑ a, |∑ e ∈ U.filter (fun e => w (own e) = a), sig (decide (e ∈ Qout))| ≤
      ε₁ * Fintype.card α + ((2 * L + 2 : ℕ) : ℚ) := by
    refine le_trans (le_of_eq ?_) (w4.trans (add_le_add_right hUsgn _))
    refine sum_congr rfl fun a _ => ?_
    congr 1
    exact sum_congr rfl fun e he => by rw [hsQ e (hE₀Q e (mem_filter.1 he).1)]
  let Wa : ZMod (t + 1) → ℚ := fun a => |∑ e ∈ U.filter (fun e => w (own e) = a), sig (decide (e ∈ Pout))| +
    |∑ e ∈ U.filter (fun e => w (own e) = a), sig (decide (e ∈ Qout))|
  have sumW : ∑ a, Wa a ≤ ε₁ * Fintype.card α + 2 * ((2 * L + 2 : ℕ) : ℚ) := by
    simp only [Wa, sum_add_distrib]; linarith
  obtain ⟨tP, tQ, c1, c2, c3⟩ := hclk (Fintype.card α) hα1 U (fun e => w (own e)) own pk qop qk (fun _ _ => False) KQ
    (range N) IQ (fun e => decide (e ∈ Pout)) (fun e => decide (e ∈ Qout)) Wa (fun _ _ h => h) hKQ
    (fun i => by simp) (fun i => hDQ i _ (filter_subset _ _) fun j hj => (mem_filter' hj).2)
    (by rw [card_range]; exact hNα) hIQ (fun e he => mem_range.2 (hUown e he))
    (fun e he => hopQ e (hE₀Q e he)) hUfib (hEQ.fiber (up d.flex).size U hE₀Q)
    (fun a => le_add_of_nonneg_right (abs_nonneg _)) (fun a => le_add_of_nonneg_left (abs_nonneg _))
  set bP := badOps B (fun _ _ => False) (range N) tP with hbP
  -- the first plan on the clock
  obtain ⟨RP, clP, sP, rP, eP, lP1, lP2⟩ := win_sched (M := j + 1 + B) (T := t + 1) (N := N) hGr hpP hwP d.len.le
    (fun i => (tP i).val) (fun i _ => by have := ZMod.val_lt (tP i); omega) (fun i _ => ZMod.val_lt _) lost
    (fun i hi hik => by_contra fun h => hik ⟨hi, h⟩)
  obtain ⟨RQ, clQ, sQ, rQ, eQ, lQ1, lQ2⟩ := hSQ j tQ
  set bQ := badOps B KQ IQ tQ

  -- the joins
  set Z : Finset (End α) := U.filter fun e => own e ∈ kept ∧ own e ∉ bP ∧ qop e ∉ bQ with hZ
  let cell : End α → ZMod (t + 1) × ZMod (j + 1) × ZMod (j + 1) × Bool := fun e =>
    (w (own e), tP (own e) + pk e, tQ (qop e) + qk e, decide (e ∈ Pout) == decide (e ∈ Qout))
  let sg : End α → Bool := fun e => decide (e ∈ Pout)
  set Λ : Links α := links P ∪ links Q with hΛ
  have hdegΛ : ∀ a, {b | Adj Λ a b}.ncard ≤ 4 :=
    adj_union_card (d := 2) (d' := 2) (adj_card hP.matching) (adj_card hQ.matching)
  obtain ⟨J, j1, j2, j3, j4⟩ := exists_joins Λ 4 g hdegΛ Z cell sg
    (fun c => (((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card).natAbs) (fun c => by rw [Int.natCast_natAbs])
  have hdeg : ∀ a, {x | Adj (Λ ∪ J) a x}.ncard ≤ 6 := adj_union_card hdegΛ (adj_card j2)
  have hEΛ : ∀ l ∈ E, l ∈ Λ := fun l hl => Or.inr (hGQ (hpQ.keep hl))
  have hFΛ : ∀ l ∈ F, l ∈ Λ := fun l hl => Or.inl (hGP (hpP.keep hl))
  have mZ : ∀ {e}, e ∈ Z → e ∈ U ∧ own e ∈ kept ∧ own e ∉ bP ∧ qop e ∉ bQ := fun h => mem_filter.1 h
  have nout : ∀ {Ai Ao : Finset (End α)} {e}, (e ∈ Ai ∨ e ∈ Ao) → e ∉ Ao → e ∈ Ai := fun h h' =>
    h.resolve_right h'
  -- the tick of a free end that is joined
  have tick : ∀ e ∈ Z, ∃ r ∈ RP, clP r = (cell e).1.val * (j + 1 + B) + (cell e).2.1.val ∧
      (e ∈ Pin → ∃ v, r.head? = some v ∧ e = v.1) ∧ (e ∈ Pout → ∃ v, r.getLast? = some v ∧ e = v.2) := by
    intro e he
    obtain ⟨e0, ek, eb, -⟩ := mZ he
    obtain ⟨i, r, a1, a2, a3, a4⟩ := hEP.row e (hE₀P e e0)
    have hi : own e = i := ((hpop e (hE₀P e e0)).1).symm.trans a2
    obtain ⟨b1, b2⟩ := eP i (by rw [← hi]; exact ek) _ r a1
    refine ⟨r, b1, ?_, a3, a4⟩
    have h1 : (tP (own e)).val + B ≤ j + 1 := by
      by_contra hcon
      exact eb (badOps_mem.2 ⟨mem_range.2 ek.1, Or.inl (by omega)⟩)
    have h2 := a1.lt
    have h3 : opsP[i].length ≤ B :=
      (length_le_flatten fun r hr => hpP.nonempty r (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩)).trans
        (hwP.size _ (List.getElem_mem i.2))
    have h4 : (tP (own e) + (pk e : ZMod (j + 1))).val = (tP (own e)).val + pk e := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    change clP r = (w (own e)).val * (j + 1 + B) + (tP (own e) + (pk e : ZMod (j + 1))).val
    rw [b2, h4, hi]; ring
  have hJP : ∀ l ∈ J, ∃ r r', Follow RP clP J r r' ∧ OutIn r r' l := by
    intro l hl
    obtain ⟨e, f, rfl, he, hf, hc, hse, hsf⟩ := j1 l hl
    obtain ⟨r, hr, a1, -, a2⟩ := tick e he
    obtain ⟨r', hr', b1, b2, -⟩ := tick f hf
    obtain ⟨v, hv, rfl⟩ := a2 (by simpa [sg] using hse)
    obtain ⟨v', hv', rfl⟩ := b2 (nout (hE₀P _ (mZ hf).1) (by simpa [sg] using hsf))
    have ho : OutIn r r' s(v.2, v'.1) := ⟨v, v', hv, hv', rfl⟩
    exact ⟨r, r', ⟨hr, hr', by rw [a1, b1, hc], _, hl, ho⟩, ho⟩
  have hJQ : ∀ l ∈ J, ∃ r r', Follow RQ clQ J r r' ∧ OutIn r r' l := by
    intro l hl
    obtain ⟨e, f, rfl, he, hf, hc, hse, hsf⟩ := j1 l hl
    -- one of the two is an output of the second plan
    have hopp : (e ∈ Qout ∧ f ∉ Qout) ∨ (f ∈ Qout ∧ e ∉ Qout) := by
      have h1 := congrArg (fun x => x.2.2.2) hc
      simp only [cell] at h1
      simp only [sg] at hse hsf
      rw [hse, hsf] at h1
      by_cases h2 : e ∈ Qout <;> by_cases h3 : f ∈ Qout
      · simp [h2, h3] at h1
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h3, h2⟩
      · simp [h2, h3] at h1
    have key : ∀ e f : End α, e ∈ Z → f ∈ Z → s(e, f) ∈ J → cell e = cell f → e ∈ Qout → f ∉ Qout →
        ∃ r r', Follow RQ clQ J r r' ∧ OutIn r r' s(e, f) := by
      intro e f he hf hl hc h1 h2
      obtain ⟨e0, -, -, eb⟩ := mZ he
      obtain ⟨f0, -, -, fb⟩ := mZ hf
      obtain ⟨r, hr, a1, -, a2⟩ := eQ e (hE₀Q e e0) eb
      obtain ⟨r', hr', b1, b2, -⟩ := eQ f (hE₀Q f f0) fb
      obtain ⟨v, hv, rfl⟩ := a2 h1
      obtain ⟨v', hv', rfl⟩ := b2 (nout (hE₀Q _ f0) h2)
      have ho : OutIn r r' s(v.2, v'.1) := ⟨v, v', hv, hv', rfl⟩
      refine ⟨r, r', ⟨hr, hr', ?_, _, hl, ho⟩, ho⟩
      rw [a1, b1]; exact congrArg ZMod.val (congrArg (fun x => x.2.2.1) hc)
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key e f he hf hl hc h1 h2
    · rw [Sym2.eq_swap] at hl ⊢
      exact key f e hf he hl hc.symm h1 h2
  -- the two sides
  have hFP : ∀ r ∈ RP, ∀ l ∈ F, l ∉ cuts r := by
    rintro r hr l hl ⟨v, hv, rfl⟩
    exact ((hpP.all _).2 ⟨v, List.mem_flatten.2 ⟨r, rP r hr, hv⟩, rfl⟩).2 hl
  have hEQ' : ∀ r ∈ RQ, ∀ l ∈ E, l ∉ cuts r := by
    rintro r hr l hl ⟨v, hv, rfl⟩
    exact ((hpQ.all _).2 ⟨v, List.mem_flatten.2 ⟨r, rQ r hr, hv⟩, rfl⟩).2 hl
  have sumP := sum_length sP.sep hpP.keep hFP
  have sumQ := sum_length sQ.sep hpQ.keep hEQ'
  have gP := (Set.ncard_le_ncard hGP (Set.toFinite _)).trans (links_card hP)
  have gQ := (Set.ncard_le_ncard hGQ (Set.toFinite _)).trans (links_card hQ)
  have cP := card_le_sum_length sP.ne
  have cQ := card_le_sum_length sQ.ne
  obtain ⟨T₀, T₁, mP, p1, p2, p3, p4, p5, p6⟩ := hn₂ α hα2 GP F Λ J RP clP sP hpP.keep hFP
    (fun l hl => Or.inl (hGP hl)) (fun r hr l hl => hEΛ l ((hpP.contacts l).2 ⟨r, rP r hr, hl⟩)) j2 j3 hdeg hJP
    (by omega)
  obtain ⟨S₀, S₁, mQ, q1, q2, q3, q4, q5, q6⟩ := hn₅ α hα5 GQ E Λ J RQ clQ sQ hpQ.keep hEQ'
    (fun l hl => Or.inr (hGQ hl)) (fun r hr l hl => hFΛ l ((hpQ.contacts l).2 ⟨r, rQ r hr, hl⟩)) j2 j3 hdeg hJQ
    (by omega)
  obtain ⟨m₁, d1, d2⟩ := near_sort p1 hP
  obtain ⟨m₂, d3, d4⟩ := near_sort p2 q2
  obtain ⟨m₃, d5, d6⟩ := near_sort q1 hQ
  have total := (((d1.symm'.trans' p3).trans' d3).trans' q3.symm').trans' d5
  refine ⟨_, Q, E, hOk, total, ?_⟩
  set N₁ := Fintype.card α with hN₁
  have fin : ∀ A : Links α, A.Finite := fun A => Set.toFinite A
  have ncu : ∀ A A' : Links α, (A ∪ A').ncard ≤ A.ncard + A'.ncard := Set.ncard_union_le
  -- the start stacks
  have start : ∀ (T T₀ : Stack α) (G F' : Links α) (R : Finset (Row α)) (b : ℕ), (links T \ G).ncard ≤ L →
      (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})).ncard ≤ b →
      (links T \ links T₀).ncard ≤ L + b + ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀).ncard := by
    intro T T₀ G F' R b h1 h2
    have h3 : links T \ links T₀ ⊆ (links T \ G) ∪ (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})) ∪
        ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀) := by
      intro l ⟨a1, a2⟩
      by_cases a3 : l ∈ G
      · by_cases a4 : l ∈ F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}
        · exact Or.inr ⟨a4, a2⟩
        · exact Or.inl (Or.inr ⟨a3, a4⟩)
      · exact Or.inl (Or.inl ⟨a1, a3⟩)
    have h4 := Set.ncard_le_ncard h3 (fin _)
    have h5 := ncu ((links T \ G) ∪ (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})))
      ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀)
    have h6 := ncu (links T \ G) (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}))
    omega
  have x1 := start P T₀ GP F RP _ hLP lP1
  have x2 := start Q S₀ GQ E RQ _ hLQ lQ1
  -- the two results share nearly all of `E ∪ F ∪ J`
  set A : Links α := E ∪ F ∪ J with hA
  have hAc : A.ncard = E.ncard + F.ncard + J.ncard := by
    rw [hA, Set.ncard_union_eq _ (fin _) (fin _), Set.ncard_union_eq hEF (fin _) (fin _)]
    rw [Set.disjoint_left]
    intro l hl hlJ
    have hlΛ : l ∈ Λ := hl.elim (hEΛ l) (hFΛ l)
    -- a join is not a link of either stack
    induction l with
    | h e f => exact j3 e f hlJ (((Near.refl 0 _).step (Adj.of_mem (Or.inl hlΛ))).le hg0)
  have y1 : (A \ links T₁).ncard ≤ ((F ∪ {l | ∃ r ∈ RP, l ∈ contacts r} ∪ J) \ links T₁).ncard +
      B * lost.card := by
    have h3 : A \ links T₁ ⊆ ((F ∪ {l | ∃ r ∈ RP, l ∈ contacts r} ∪ J) \ links T₁) ∪
        (E \ {l | ∃ r ∈ RP, l ∈ contacts r}) := by
      rintro l ⟨(a1 | a1) | a1, a2⟩
      · by_cases a3 : l ∈ {l | ∃ r ∈ RP, l ∈ contacts r}
        · exact Or.inl ⟨Or.inl (Or.inr a3), a2⟩
        · exact Or.inr ⟨a1, a3⟩
      · exact Or.inl ⟨Or.inl (Or.inl a1), a2⟩
      · exact Or.inl ⟨Or.inr a1, a2⟩
    have := (Set.ncard_le_ncard h3 (fin _)).trans (ncu _ _)
    omega
  have y2 : (A \ links S₁).ncard ≤ ((E ∪ {l | ∃ r ∈ RQ, l ∈ contacts r} ∪ J) \ links S₁).ncard +
      B * bQ.card := by
    have h3 : A \ links S₁ ⊆ ((E ∪ {l | ∃ r ∈ RQ, l ∈ contacts r} ∪ J) \ links S₁) ∪
        (F \ {l | ∃ r ∈ RQ, l ∈ contacts r}) := by
      rintro l ⟨(a1 | a1) | a1, a2⟩
      · exact Or.inl ⟨Or.inl (Or.inl a1), a2⟩
      · by_cases a3 : l ∈ {l | ∃ r ∈ RQ, l ∈ contacts r}
        · exact Or.inl ⟨Or.inl (Or.inr a3), a2⟩
        · exact Or.inr ⟨a1, a3⟩
      · exact Or.inl ⟨Or.inr a1, a2⟩
    have := (Set.ncard_le_ncard h3 (fin _)).trans (ncu _ _)
    omega
  have y3 : (links S₁ \ links T₁).ncard + A.ncard ≤ N₁ + (A \ links T₁).ncard + (A \ links S₁).ncard := by
    have h1 : A ⊆ (links S₁ ∩ links T₁) ∪ ((A \ links T₁) ∪ (A \ links S₁)) := by
      intro l hl
      by_cases a1 : l ∈ links T₁ <;> by_cases a2 : l ∈ links S₁
      · exact Or.inl ⟨a2, a1⟩
      · exact Or.inr (Or.inr ⟨hl, a2⟩)
      · exact Or.inr (Or.inl ⟨hl, a1⟩)
      · exact Or.inr (Or.inr ⟨hl, a2⟩)
    have h2 := (Set.ncard_le_ncard h1 (fin _)).trans (ncu _ _)
    have h3 := ncu (A \ links T₁) (A \ links S₁)
    have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (links S₁) (links T₁) (fin _)
    have h5 := links_card q2
    omega
  -- how many joins there are
  have z1 : 2 * N₁ ≤ 2 * E.ncard + 2 * F.ncard + (4 * L + 4) + U.card := by
    have h1 : (univ : Finset (End α)) ⊆ (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ) ∪ U := by
      intro e _
      by_contra hcon
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hcon
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hcon
      exact a5 ((d.free e).2 ⟨a3, a4, fun ⟨f, hf⟩ => hf.elim (fun h => a1 ⟨f, h⟩) fun h => a2 ⟨f, h⟩⟩)
    have uP : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP).card ≤ 2 * L + 2 := by
      convert unlinked_card hP hLP
    have uQ : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ).card ≤ 2 * L + 2 := by
      convert unlinked_card hQ hLQ
    have h2 := card_le_card h1
    rw [card_univ, Fintype.card_prod, Fintype.card_bool] at h2
    have h3 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E).card ≤ 2 * E.ncard := by
      convert touched_card E
    have h4 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F).card ≤ 2 * F.ncard := by
      convert touched_card F
    have h5 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ)) U
    have h6 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP))
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ)
    have h7 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F))
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP)
    have h8 := card_union_le (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E)
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F)
    omega
  have hlk : ∀ e ∈ U, own e ∉ kept → own e ∈ lost := fun e he h => by_contra fun h' => h ⟨hUown e he, h'⟩
  have z2 : (U \ Z).card ≤ 2 * (B * lost.card) + 2 * (B * bP.card) + 2 * (B * bQ.card) := by
    have h1 : U \ Z ⊆ (lost.biUnion fun i => U.filter fun e => own e = i) ∪ (bP.biUnion fun i => U.filter fun e => own e = i) ∪
        (bQ.biUnion fun i => U.filter fun e => qop e = i) := by
      intro e he
      obtain ⟨a1, a2⟩ := mem_sdiff.1 he
      by_cases a0 : own e ∈ kept
      · by_cases a3 : own e ∈ bP
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨_, a3, mem_filter.2 ⟨a1, rfl⟩⟩))
        · by_cases a4 : qop e ∈ bQ
          · exact mem_union_right _ (mem_biUnion.2 ⟨_, a4, mem_filter.2 ⟨a1, rfl⟩⟩)
          · exact absurd (mem_filter.2 ⟨a1, a0, a3, a4⟩) a2
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨_, hlk e a1 a0, mem_filter.2 ⟨a1, rfl⟩⟩))
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have h3 := card_biUnion_le_card_mul bP (fun i => U.filter fun e => own e = i) (2 * B) fun i _ => hUfib i
    have h5 := card_biUnion_le_card_mul lost (fun i => U.filter fun e => own e = i) (2 * B) fun i _ => hUfib i
    have h4 := card_biUnion_le_card_mul bQ (fun i => U.filter fun e => qop e = i) (2 * B)
      fun i _ => hEQ.fiber (up d.flex).size U hE₀Q i
    have e1 : bP.card * (2 * B) = 2 * (B * bP.card) := by ring
    have e2 : bQ.card * (2 * B) = 2 * (B * bQ.card) := by ring
    have e3 : lost.card * (2 * B) = 2 * (B * lost.card) := by ring
    omega
  have hZE : Z ⊆ U := filter_subset _ _
  have z3 : Z.card + (U \ Z).card = U.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hZE
  have z4 := cell_sums U Z hZE cell sg
  have z5 : ∑ c, |∑ e ∈ U.filter (fun e => cell e = c), sig (sg e)| ≤ ε₁ * N₁ + 2 * ∑ a, Wa a := c3
  have z6 : (((t + 1) * ((j + 1) * ((j + 1) * 2)) * (4 * 7 ^ g) : ℕ) : ℚ) ≤ ε₁ * N₁ := by
    have := hn₃.le.trans hα3
    rw [div_le_iff₀ hε₁0] at this
    push_cast; linarith
  have hκ : Fintype.card (ZMod (t + 1) × ZMod (j + 1) × ZMod (j + 1) × Bool) * (4 * (4 + 3) ^ g) =
      (t + 1) * ((j + 1) * ((j + 1) * 2)) * (4 * 7 ^ g) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_bool]
  rw [hκ] at j4
  -- everything together
  set errs := ∑ c, (((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card).natAbs
  have hεN : ε₁ * N₁ * 60 = ε * N₁ := by rw [hε₁]; ring
  qify at x1 x2 y1 y2 y3 hAc z1 z2 z3 j4 sumP sumQ gP gQ d2 d4 d6
  push_cast at z4 z5 z6 sumW ⊢
  linarith

end Pancake.FT
