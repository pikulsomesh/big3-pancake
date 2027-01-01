import PancakeBounds.BlankBasic

/-!
# Flips seen in the gaps between blanks

Cut a stack at the letters outside `H`, the blanks. This gives one stretch of letters of `H` on top (`gapTop`) and one below each blank
(`gaps`); some of them can be empty. A flip that turns over a blank cuts one stretch `q ++ r` below a blank: `q` comes to the top, and the
stretch that was on top lands on `r`. The stretches between are turned over as a whole (`gaps_flip`). So the stretches below the blanks can
be seen as slots that keep their names (`shows_step`). `exists_track` does this for a sequence of flips.
-/

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset

variable {α S : Type}

/-! ### The stretches between the blanks -/

open Classical in
/-- the letters of `H` from the top down to the first blank -/
noncomputable def gapTop (H : Finset α) (T : Stack α) : Stack α := T.takeWhile fun x => decide (x.1 ∈ H)

open Classical in
/-- the other stretches of letters of `H`, one below each blank; some can be empty -/
noncomputable def gaps (H : Finset α) : Stack α → List (Stack α)
  | [] => []
  | x :: T => if x.1 ∈ H then gaps H T else gapTop H T :: gaps H T

theorem gapTop_cons_mem {H : Finset α} {x : End α} (h : x.1 ∈ H) (T : Stack α) : gapTop H (x :: T) = x :: gapTop H T := by
  simp [gapTop, h]
theorem gapTop_cons_not {H : Finset α} {x : End α} (h : x.1 ∉ H) (T : Stack α) : gapTop H (x :: T) = [] := by
  simp [gapTop, h]
theorem gaps_cons_mem {H : Finset α} {x : End α} (h : x.1 ∈ H) (T : Stack α) : gaps H (x :: T) = gaps H T := by
  simp [gaps, h]
theorem gaps_cons_not {H : Finset α} {x : End α} (h : x.1 ∉ H) (T : Stack α) : gaps H (x :: T) = gapTop H T :: gaps H T := by
  simp [gaps, h]

theorem lead_gapTop (H : Finset α) (T : Stack α) : lead H T = (gapTop H T).map Prod.fst := rfl

/-- all stretches together are the letters of `H` -/
theorem res_gaps (H : Finset α) (T : Stack α) : res H T = gapTop H T ++ (gaps H T).flatten := by
  induction T with
  | nil => simp [res, gapTop, gaps]
  | cons x T ih =>
    by_cases h : x.1 ∈ H
    · rw [gapTop_cons_mem h, gaps_cons_mem h, List.cons_append, ← ih]
      simp [res, h]
    · rw [gapTop_cons_not h, gaps_cons_not h, List.flatten_cons, List.nil_append, ← ih]
      simp [res, h]

theorem gapTop_nil_iff (H : Finset α) (T : Stack α) : gapTop H T = [] ↔ ∀ a ∈ H, top T ≠ some a := by
  cases T with
  | nil => simp [gapTop, top]
  | cons x T =>
    by_cases h : x.1 ∈ H
    · rw [gapTop_cons_mem h]
      simp only [reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨x.1, h, by simp [top]⟩
    · rw [gapTop_cons_not h]
      simp only [true_iff]
      rintro a ha h1
      simp only [top, List.map_cons, List.head?_cons, Option.some.injEq] at h1
      exact h (h1 ▸ ha)

open Classical in
/-- `blocks` counts the stretches that are not empty -/
theorem blocks_gaps (H : Finset α) : ∀ T : Stack α,
    blocks H T = (if gapTop H T = [] then 0 else 1) + (gaps H T).countP fun g => decide (g ≠ [])
  | [] => by simp [blocks, gapTop, gaps]
  | [x] => by by_cases h : x.1 ∈ H <;> simp [blocks, gapTop, gaps, h]
  | x :: y :: T => by
    rw [blocks, blocks_gaps H (y :: T)]
    by_cases h : x.1 ∈ H
    · rw [gapTop_cons_mem h, gaps_cons_mem h]
      by_cases h' : y.1 ∈ H
      · rw [gapTop_cons_mem h']; simp [h, h']
      · rw [gapTop_cons_not h']; simp [h, h']
    · rw [gapTop_cons_not h, gaps_cons_not h, List.countP_cons]
      by_cases h' : gapTop H (y :: T) = [] <;> simp [h, h', Nat.add_comm]

/-! ### One flip -/

/-- a part without blanks joins the stretch below it -/
theorem gap_append {H : Finset α} {A : Stack α} (h : ∀ x ∈ A, x.1 ∈ H) (B : Stack α) :
    gapTop H (A ++ B) = A ++ gapTop H B ∧ gaps H (A ++ B) = gaps H B := by
  induction A with
  | nil => simp
  | cons x A ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    exact ⟨by rw [List.cons_append, gapTop_cons_mem hx, h1, List.cons_append], by rw [List.cons_append, gaps_cons_mem hx, h2]⟩

theorem gap_rv_mem {H : Finset α} {A : Stack α} (h : ∀ x ∈ A, x.1 ∈ H) : ∀ x ∈ rv A, x.1 ∈ H := by
  intro x hx
  simp only [rv, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

/-- **A flip in the gaps.** If `A` has a blank, the cut lies in a stretch `q ++ r`, with `q` from `A` and `r` from `B`. The flip brings
`q` to the top, and the stretch that was on top lands on `r`. The stretches between are turned over as a whole. -/
theorem gaps_flip (H : Finset α) (A : Stack α) :
    (∀ x ∈ A, x.1 ∈ H) ∨ ∃ (U : List (Stack α)) (q : Stack α), ∀ B : Stack α,
      gapTop H (A ++ B) = gapTop H A ∧ gaps H (A ++ B) = U ++ (q ++ gapTop H B) :: gaps H B ∧
      gapTop H (rv A ++ B) = rv q ∧ gaps H (rv A ++ B) = (U.map rv).reverse ++ (rv (gapTop H A) ++ gapTop H B) :: gaps H B := by
  induction A with
  | nil => exact Or.inl (by simp)
  | cons x A ih =>
    have e : ∀ B : Stack α, rv (x :: A) ++ B = rv A ++ (x.1, !x.2) :: B := fun B => by simp [rv]
    by_cases h : x.1 ∈ H
    · rcases ih with ih | ⟨U, q, ih⟩
      · refine Or.inl fun y hy => ?_
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h
        · exact ih y hy
      · refine Or.inr ⟨U, q, fun B => ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [List.cons_append, gapTop_cons_mem h, gapTop_cons_mem h, (ih B).1]
        · rw [List.cons_append, gaps_cons_mem h, (ih B).2.1]
        · rw [e, (ih _).2.2.1]
        · rw [e, (ih _).2.2.2, gapTop_cons_mem (x := (x.1, !x.2)) h, gaps_cons_mem (x := (x.1, !x.2)) h, gapTop_cons_mem h]
          simp [rv]
    · refine Or.inr ?_
      rcases ih with ih | ⟨U, q, ih⟩
      · refine ⟨[], A, fun B => ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [List.cons_append, gapTop_cons_not h, gapTop_cons_not h]
        · rw [List.cons_append, gaps_cons_not h, (gap_append ih B).1, (gap_append ih B).2, List.nil_append]
        · rw [e, (gap_append (gap_rv_mem ih) _).1, gapTop_cons_not (x := (x.1, !x.2)) h, List.append_nil]
        · rw [e, (gap_append (gap_rv_mem ih) _).2, gaps_cons_not (x := (x.1, !x.2)) h, gapTop_cons_not h]
          simp [rv]
      · refine ⟨gapTop H A :: U, q, fun B => ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [List.cons_append, gapTop_cons_not h, gapTop_cons_not h]
        · rw [List.cons_append, gaps_cons_not h, (ih B).2.1, (ih B).1, List.cons_append]
        · rw [e, (ih _).2.2.1]
        · rw [e, (ih _).2.2.2, gapTop_cons_not (x := (x.1, !x.2)) h, gaps_cons_not (x := (x.1, !x.2)) h, gapTop_cons_not h]
          simp [rv]

/-! ### Slots that keep their names -/

theorem gap_sgn_sgn (b : Bool) (L : Stack α) : sgn b (sgn b L) = L := by cases b <;> simp [sgn, rv_rv]

/-- `p` is the stretch on top of `T`, and the slots with the contents `Y`, in the signed order `W`, are the other stretches -/
def Shows (H : Finset α) (T p : Stack α) (Y : S → Stack α) (W : Stack S) : Prop :=
  Full W ∧ gapTop H T = p ∧ gaps H T = W.map fun x => sgn x.2 (Y x.1)

/-- what the flip `A ++ B ↦ rv A ++ B` does with the stretches: the fields `inner` and `cut` of `Track` for one flip -/
def GapFlip (H : Finset α) (A B p : Stack α) (Y : S → Stack α) (W : Stack S) (p' : Stack α) (Y' : S → Stack α) (W' : Stack S)
    (c : Option S) : Prop :=
  (c = none → ∃ q r, p = q ++ r ∧ p' = rv q ++ r ∧ Y' = Y ∧ W' = W) ∧
  ∀ s, c = some s → ∃ U V b q r, W = U ++ (s, b) :: V ∧ W' = rv U ++ (s, b) :: V ∧
    sgn b (Y s) = q ++ r ∧ sgn b (Y' s) = rv p ++ r ∧ (∀ s' ≠ s, Y' s' = Y s') ∧ p' = rv q ∧
    (∀ x ∈ q ++ r, x.1 ∈ near H A B) ∧ ∀ x ∈ rv p ++ r, x.1 ∈ near H A B

open Classical in
/-- **One flip.** The slots keep their names, and only the slot with the cut changes its contents. -/
theorem shows_step {H : Finset α} {A B p : Stack α} {Y : S → Stack α} {W : Stack S} (h : Shows H (A ++ B) p Y W) :
    ∃ p' Y' W' c, Shows H (rv A ++ B) p' Y' W' ∧ GapFlip H A B p Y W p' Y' W' c := by
  obtain ⟨hW, rfl, h2⟩ := h
  rcases gaps_flip H A with hA | ⟨U', q, hq⟩
  · -- no blank is turned over
    refine ⟨rv A ++ gapTop H B, Y, W, none, ⟨hW, (gap_append (gap_rv_mem hA) B).1, ?_⟩,
      fun _ => ⟨A, gapTop H B, (gap_append hA B).1, rfl, rfl, rfl⟩, by simp⟩
    rw [(gap_append (gap_rv_mem hA) B).2, ← h2, (gap_append hA B).2]
  · -- the cut lies in the slot `s`
    obtain ⟨h3, h4, h5, h6⟩ := hq B
    have h7 : gapTop H (rv A) = rv q := by have := (hq []).2.2.1; rwa [List.append_nil] at this
    rw [h4] at h2
    obtain ⟨U, V', rfl, h8, h9⟩ := List.map_eq_append_iff.1 h2.symm
    obtain ⟨⟨s, b⟩, V, rfl, h10, h11⟩ := List.map_eq_cons_iff.1 h9
    have hn := hW.1
    rw [List.map_append, List.map_cons, List.nodup_append] at hn
    have hU : ∀ x ∈ U, x.1 ≠ s := fun x hx => hn.2.2 _ (List.mem_map_of_mem hx) _ List.mem_cons_self
    have hV : ∀ x ∈ V, x.1 ≠ s := fun x hx e => (List.nodup_cons.1 hn.2.1).1 (List.mem_map.2 ⟨x, hx, e⟩)
    obtain ⟨Y', hs, hY⟩ : ∃ Y' : S → Stack α, Y' s = sgn b (rv (gapTop H A) ++ gapTop H B) ∧ ∀ s' ≠ s, Y' s' = Y s' :=
      ⟨Function.update Y s _, Function.update_self .., fun s' h => Function.update_of_ne h _ _⟩
    refine ⟨rv q, Y', rv U ++ (s, b) :: V, some s, ⟨hW.of_perm ?_, h5, ?_⟩, by simp, fun s' hs' => ?_⟩
    · rw [List.map_append, List.map_append, rv_fst]
      exact (List.reverse_perm _).append_right _
    · have e1 : (rv U).map (fun x => sgn x.2 (Y' x.1)) = (U'.map rv).reverse := by
        rw [rv, List.map_reverse, List.map_map, ← h8, List.map_map]
        refine congrArg _ (List.map_congr_left fun x hx => ?_)
        simp only [Function.comp]
        rw [hY _ (hU x hx), Batch.sgn_not]
      have e2 : V.map (fun x => sgn x.2 (Y' x.1)) = gaps H B := by
        rw [← h11]
        exact List.map_congr_left fun x hx => by rw [hY _ (hV x hx)]
      rw [h6, List.map_append, List.map_cons, e1, e2, hs, gap_sgn_sgn]
    · obtain rfl : s = s' := by simpa using hs'
      have hB : ∀ x ∈ gapTop H B, x.1 ∈ near H A B := fun x hx =>
        List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hx))
      refine ⟨U, V, b, q, gapTop H B, rfl, rfl, h10, by rw [hs, gap_sgn_sgn, h3], hY, rfl, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · refine List.mem_append_right _ (List.mem_append_left _ ?_)
          rw [lead_gapTop, h7, rv_fst]
          exact List.mem_reverse.2 (List.mem_map_of_mem hx)
        · exact hB x hx
      · rcases List.mem_append.1 hx with hx | hx
        · refine List.mem_append_left _ ?_
          rw [h3] at hx
          rw [lead_gapTop, ← List.mem_reverse, ← rv_fst]
          exact List.mem_map_of_mem hx
        · exact hB x hx

/-- number the stretches below the blanks from top to bottom -/
theorem shows_start (H : Finset α) (T : Stack α) :
    ∃ (m : ℕ) (Y : Fin m → Stack α) (W : Stack (Fin m)), Shows H T (gapTop H T) Y W := by
  refine ⟨(gaps H T).length, (gaps H T).get, (List.finRange _).map fun j => (j, true), ⟨?_, ?_⟩, rfl, ?_⟩
  · rw [List.map_map]
    simpa [Function.comp_def] using List.nodup_finRange _
  · simp
  · rw [List.map_map]
    simp [Function.comp_def, sgn]

/-- different slots that are not empty are different stretches -/
theorem shows_few {H : Finset α} {T p : Stack α} {Y : S → Stack α} {W : Stack S} (h : Shows H T p Y W) :
    {s | Y s ≠ []}.ncard ≤ blocks H T := by
  classical
  obtain ⟨hW, -, h2⟩ := h
  have h3 : {s | Y s ≠ []} ⊆ (((W.filter fun x => decide (Y x.1 ≠ [])).map Prod.fst).toFinset : Set S) := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hW.2 s)
    simp only [Finset.mem_coe, List.mem_toFinset]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hx, by simpa using hs⟩)
  have h4 : (gaps H T).countP (fun g => decide (g ≠ [])) = (W.filter fun x => decide (Y x.1 ≠ [])).length := by
    rw [h2, List.countP_map, List.countP_eq_length_filter]
    congr 2
    funext x
    cases hb : x.2 <;> simp [sgn, rv, hb]
  rw [blocks_gaps]
  refine le_trans ?_ (Nat.le_add_left _ _)
  calc {s | Y s ≠ []}.ncard ≤ _ := Set.ncard_le_ncard h3 (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ _ := List.toFinset_card_le _
    _ = _ := by rw [List.length_map, ← h4]

/-! ### A sequence of flips -/

/-- every sequence of flips can be seen in the gaps -/
theorem exists_track {α : Type} (H : Finset α) (F : ℕ) (T A B : ℕ → Stack α) (hT : ((T 0).map Prod.fst).Nodup)
    (hf : ∀ i < F, T i = A i ++ B i ∧ T (i + 1) = rv (A i) ++ B i) :
    ∃ (m : ℕ) (p : ℕ → Stack α) (Y : ℕ → Fin m → Stack α) (W : ℕ → Stack (Fin m)) (c : ℕ → Option (Fin m)),
      Track H F T A B p Y W c := by
  have _ := hT -- not needed: the letters could also repeat
  obtain ⟨m, Y₀, W₀, h₀⟩ := shows_start H (T 0)
  -- one step, as a function of the time and of the state `(p, Y, W)`
  have step : ∀ (i : ℕ) (s : Stack α × (Fin m → Stack α) × Stack (Fin m)),
      ∃ (s' : Stack α × (Fin m → Stack α) × Stack (Fin m)) (c : Option (Fin m)),
        i < F → Shows H (T i) s.1 s.2.1 s.2.2 →
          Shows H (T (i + 1)) s'.1 s'.2.1 s'.2.2 ∧ GapFlip H (A i) (B i) s.1 s.2.1 s.2.2 s'.1 s'.2.1 s'.2.2 c := by
    intro i s
    by_cases h : i < F ∧ Shows H (T i) s.1 s.2.1 s.2.2
    · obtain ⟨h1, h2⟩ := h
      rw [(hf i h1).1] at h2
      obtain ⟨p', Y', W', c, h3⟩ := shows_step h2
      exact ⟨(p', Y', W'), c, fun _ _ => by rw [(hf i h1).2]; exact h3⟩
    · exact ⟨s, none, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose next c hstep using step
  let st : ℕ → Stack α × (Fin m → Stack α) × Stack (Fin m) := fun i => Nat.rec (gapTop H (T 0), Y₀, W₀) next i
  have hst : ∀ i ≤ F, Shows H (T i) (st i).1 (st i).2.1 (st i).2.2 := by
    intro i
    induction i with
    | zero => exact fun _ => h₀
    | succ i ih => exact fun hi => (hstep i (st i) hi (ih (Nat.le_of_succ_le hi))).1
  have hfl := fun i (hi : i < F) => (hstep i (st i) hi (hst i hi.le)).2
  exact ⟨m, fun i => (st i).1, fun i => (st i).2.1, fun i => (st i).2.2, fun i => c i (st i),
    { full := fun i hi => (hst i hi).1
      eq := fun i hi => by rw [res_gaps, (hst i hi).2.1, (hst i hi).2.2, flat, List.flatMap_def]
      rest := fun i hi => by rw [← (hst i hi).2.1]; exact gapTop_nil_iff H (T i)
      few := fun i hi => shows_few (hst i hi)
      inner := fun i hi => (hfl i hi).1
      cut := fun i hi => (hfl i hi).2 }⟩

end Pancake.Blank
