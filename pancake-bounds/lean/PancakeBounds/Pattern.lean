import PancakeBounds.Stage

/-!
# The pattern of a row that works

`exists_type`: a row that works for some order of the pieces has a pattern: the list of its cuts on each
piece that it touches, in the order and with the signs of that stack.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α ι π : Type} [DecidableEq α]

/-- the cuts of `vs` between `x` and the pancake `y` below it -/
def bdl (vis : ι → Visit α) (vs : List ι) (x y : End α) : List (Cut ι) :=
  (vs.filter fun v => vis v = (y, lower x)).map (fun v => (v, true)) ++
    (vs.filter fun v => vis v = (lower x, y)).map fun v => (v, false)

/-- the cuts of `vs` in a stack, from top to bottom -/
def cl (vis : ι → Visit α) (vs : List ι) : Stack α → List (Cut ι)
  | [] => []
  | [_] => []
  | x :: y :: S => bdl vis vs x y ++ cl vis vs (y :: S)

theorem cl_append (vis : ι → Visit α) (vs : List ι) (x y : End α) (B : Stack α) : ∀ A : Stack α,
    cl vis vs (A ++ x :: y :: B) = cl vis vs (A ++ [x]) ++ (bdl vis vs x y ++ cl vis vs (y :: B))
  | [] => by simp [cl]
  | [a] => by simp [cl]
  | a :: b :: A => by
    have := cl_append vis vs x y B (b :: A)
    simp only [List.cons_append, cl] at this ⊢
    rw [this]; simp

theorem bdl_nil {vis : ι → Visit α} {vs : List ι} {x y : End α} (h : ∀ v ∈ vs, cut (vis v) ≠ s(lower x, y)) :
    bdl vis vs x y = [] := by
  have h1 : (vs.filter fun v => vis v = (y, lower x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv h1
    have h1 : vis v = (y, lower x) := by simpa using h1
    exact h v hv (by rw [cut, h1]; exact Sym2.eq_swap)
  have h2 : (vs.filter fun v => vis v = (lower x, y)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv h1
    have h1 : vis v = (lower x, y) := by simpa using h1
    exact h v hv (by rw [cut, h1])
  rw [bdl, h1, h2]; rfl

theorem filter_short {vis : ι → Visit α} {vs : List ι} (h : (vs.map fun v => cut (vis v)).Nodup) (u : Visit α) :
    (vs.filter fun v => vis v = u).reverse = vs.filter fun v => vis v = u := by
  have h1 : (vs.filter fun v => vis v = u).Nodup := (h.of_map _).filter _
  have h2 : ∀ a ∈ vs.filter (fun v => vis v = u), ∀ b ∈ vs.filter (fun v => vis v = u), a = b := by
    intro a ha b hb
    have ha' := List.mem_filter.1 ha
    have hb' := List.mem_filter.1 hb
    refine List.inj_on_of_nodup_map h ha'.1 hb'.1 ?_
    have e1 : vis a = u := by simpa using ha'.2
    have e2 : vis b = u := by simpa using hb'.2
    simp only [e1, e2]
  generalize vs.filter (fun v => vis v = u) = L at h1 h2
  match L with
  | [] => rfl
  | [_] => rfl
  | a :: b :: L =>
    exact absurd (h2 a (by simp) b (by simp)) fun e => by simp [e] at h1

theorem bdl_rv {vis : ι → Visit α} {vs : List ι} (h : (vs.map fun v => cut (vis v)).Nodup) (x y : End α) :
    bdl vis vs (y.1, !y.2) (x.1, !x.2) = rv (bdl vis vs x y) := by
  simp only [bdl, rv, List.map_append, List.map_map, List.reverse_append]
  rw [← List.map_reverse, ← List.map_reverse, filter_short h, filter_short h]
  simp [lower, Function.comp_def]
  congr!

theorem cl_rv {vis : ι → Visit α} {vs : List ι} (h : (vs.map fun v => cut (vis v)).Nodup) : ∀ T : Stack α,
    cl vis vs (rv T) = rv (cl vis vs T)
  | [] => rfl
  | [_] => rfl
  | x :: y :: S => by
    have e : rv (x :: y :: S) = rv S ++ (y.1, !y.2) :: (x.1, !x.2) :: [] := by simp [rv]
    have e2 : rv S ++ [(y.1, !y.2)] = rv (y :: S) := by simp [rv]
    rw [e, cl_append, e2, cl_rv h (y :: S), bdl_rv h, cl, cl, rv_append]; simp

theorem cl_CL {vis : ι → Visit α} {vs : List ι} (h : (vs.map fun v => cut (vis v)).Nodup) :
    ∀ T : Stack α, (T.map Prod.fst).Nodup → CL vis T (cl vis vs T)
  | [], _ => .nil _
  | [_], _ => .nil _
  | x :: y :: S, hT => by
    have hT' : ((y :: S).map Prod.fst).Nodup := by rw [List.map_cons, List.nodup_cons] at hT; exact hT.2
    have ih := cl_CL h (y :: S) hT'
    by_cases hb : ∀ v ∈ vs, cut (vis v) ≠ s(lower x, y)
    · rw [cl, bdl_nil hb]; exact ih.over [x]
    · push Not at hb
      obtain ⟨v, hv, h1⟩ := hb
      -- exactly one visit is at this place
      have huniq : ∀ w ∈ vs, cut (vis w) = s(lower x, y) → w = v := fun w hw h2 =>
        List.inj_on_of_nodup_map h hw hv (h2.trans h1.symm)
      have hne : lower x ≠ y := by
        intro e
        have : x.1 = y.1 := congrArg (·.1) e
        simp [this] at hT
      have hfil : ∀ u : Visit α, cut u = s(lower x, y) → vis v = u → vs.filter (fun w => vis w = u) = [v] := by
        intro u hu e
        have h2 : v ∈ vs.filter (fun w => vis w = u) := List.mem_filter.2 ⟨hv, by simpa using e⟩
        have h3 : (vs.filter fun w => vis w = u).Nodup := (h.of_map _).filter _
        have h4 : ∀ w ∈ vs.filter (fun w => vis w = u), w = v := fun w hw => by
          have hw := List.mem_filter.1 hw
          exact huniq w hw.1 (by rw [show vis w = u by simpa using hw.2]; exact hu)
        generalize vs.filter (fun w => vis w = u) = L at h2 h3 h4
        match L with
        | [] => simp at h2
        | [a] => rw [h4 a (by simp)]
        | a :: b :: L =>
          exact absurd ((h4 a (by simp)).trans (h4 b (by simp)).symm) fun e => by simp [e] at h3
      have hnil : ∀ u : Visit α, vis v ≠ u → cut u = s(lower x, y) → vs.filter (fun w => vis w = u) = [] := by
        intro u hu hcu
        rw [List.filter_eq_nil_iff]
        intro w hw h2
        have h2 : vis w = u := by simpa using h2
        exact hu (by rw [← huniq w hw (by rw [h2]; exact hcu)]; exact h2)
      have hc1 : cut (y, lower x) = s(lower x, y) := Sym2.eq_swap
      have hc2 : cut (lower x, y) = s(lower x, y) := rfl
      rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have h4 : vis v = (lower x, y) := Prod.ext h2 h3
        have h5 : bdl vis vs x y = [(v, false)] := by
          rw [bdl, hfil _ hc2 h4, hnil (y, lower x) (by rw [h4]; intro e; exact hne (congrArg Prod.fst e)) hc1]; rfl
        rw [cl, h5]
        exact CL.cut (A := []) (L := []) (v, false) (.nil _) ih (by simpa [Bd] using h4)
      · have h4 : vis v = (y, lower x) := Prod.ext h2 h3
        have h5 : bdl vis vs x y = [(v, true)] := by
          rw [bdl, hfil _ hc1 h4, hnil (lower x, y) (by rw [h4]; intro e; exact hne (congrArg Prod.fst e).symm) hc2]; rfl
        rw [cl, h5]
        exact CL.cut (A := []) (L := []) (v, true) (.nil _) ih (by simpa [Bd] using h4)

/-- a visit whose cut is not there does not matter -/
theorem cl_cons {vis : ι → Visit α} {vs : List ι} {v : ι} : ∀ {T : Stack α}, cut (vis v) ∉ links T →
    cl vis (v :: vs) T = cl vis vs T
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: S, h => by
    have h1 : cut (vis v) ≠ s(lower x, y) := fun e => h (mem_lk.1 (by rw [lk, e]; simp))
    have h2 : cut (vis v) ∉ links (y :: S) := fun e => h (b_links_append_right [x] e)
    rw [cl, cl, cl_cons h2]
    congr 1
    have h3 : vis v ≠ (y, lower x) := fun e => h1 (by rw [cut, e]; exact Sym2.eq_swap)
    have h4 : vis v ≠ (lower x, y) := fun e => h1 (by rw [cut, e])
    simp [bdl, h3, h4]

/-- **The list of the cuts runs, when the visits run.** -/
theorem run_cl {vis : ι → Visit α} : ∀ {vs : List ι} {T T' : Stack α}, RunS (vs.map vis) T T' →
    (T.map Prod.fst).Nodup → (vs.map fun v => cut (vis v)).Nodup → (∀ v ∈ vs, cut (vis v) ∈ links T) →
      Run vs (cl vis vs T)
  | [], T, _, _, _, _, _ => by
    have : ∀ T : Stack α, cl vis [] T = [] := by
      intro T
      induction T with
      | nil => rfl
      | cons x T ih =>
        cases T with
        | nil => rfl
        | cons y S => rw [cl, ih]; simp [bdl]
    rw [this]; exact .nil
  | v :: vs, T, T', h, hT, hn, hc => by
    rw [List.map_cons] at h
    generalize hv : vis v = u at h
    cases h with
    | cons A B x y h =>
      rw [List.map_cons, List.nodup_cons] at hn
      have hT1 : ((rv (A ++ [x]) ++ y :: B).map Prod.fst).Nodup := nodup_turn (by simpa using hT)
      have hne : ∀ w ∈ vs, cut (vis w) ≠ cut (vis v) := fun w hw e => hn.1 (List.mem_map.2 ⟨w, hw, e⟩)
      have hcv : cut (vis v) = s(y, lower x) := by rw [hv]; rfl
      have hc1 : ∀ w ∈ vs, cut (vis w) ∈ links (rv (A ++ [x]) ++ y :: B) := fun w hw =>
        links_turn A B x y (hc w (List.mem_cons_of_mem _ hw)) (by rw [← hcv]; exact hne w hw)
      have ih := run_cl h hT1 hn.2 hc1
      have hyx : lower x ≠ y := by
        intro e
        have e : x.1 = y.1 := congrArg (·.1) e
        rw [List.map_append, List.nodup_append'] at hT
        simp [e] at hT
      -- the cut is in neither part
      have hTa : ((A ++ [x]).map Prod.fst ++ (y :: B).map Prod.fst).Nodup := by simpa using hT
      rw [List.nodup_append'] at hTa
      have hends : ∀ {l : Sym2 (End α)} {S : Stack α}, l ∈ links S → ∀ e ∈ l, e.1 ∈ S.map Prod.fst := by
        rintro l S ⟨e, f, rfl, A, u, v, B, rfl, h⟩ e' he
        rcases Sym2.mem_iff.1 he with rfl | rfl <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lower, upper]
      have h1 : cut (vis v) ∉ links (A ++ [x]) := fun h1 =>
        hTa.2.2 (hends h1 y (by rw [hcv]; simp)) (by simp)
      have h2 : cut (vis v) ∉ links (y :: B) := fun h1 =>
        hTa.2.2 (show x.1 ∈ (A ++ [x]).map Prod.fst by simp) (hends h1 (lower x) (by rw [hcv]; simp))
      have h3 : bdl vis (v :: vs) x y = [(v, true)] := by
        have h4 : vs.filter (fun w => vis w = (y, lower x)) = [] := by
          rw [List.filter_eq_nil_iff]; intro w hw e
          exact hne w hw (by rw [show vis w = (y, lower x) by simpa using e, hv])
        have h5 : vs.filter (fun w => vis w = (lower x, y)) = [] := by
          rw [List.filter_eq_nil_iff]; intro w hw e
          exact hne w hw (by rw [show vis w = (lower x, y) by simpa using e, hv]; exact Sym2.eq_swap)
        have h6 : vis v ≠ (lower x, y) := by rw [hv]; intro e; exact hyx (congrArg Prod.fst e).symm
        rw [bdl, List.filter_cons_of_pos (by simpa using hv), List.filter_cons_of_neg (by simpa using h6), h4, h5]; rfl
      rw [cl_append, h3, cl_cons h1, cl_cons h2]
      refine Run.cons _ _ ?_
      rw [← cl_rv hn.2]
      -- the new contact is not a cut of a later visit
      obtain ⟨a, A2, hA⟩ : ∃ a A2, A ++ [x] = a :: A2 := by
        cases A with
        | nil => exact ⟨x, [], rfl⟩
        | cons a A => exact ⟨a, A ++ [x], rfl⟩
      have e1 : rv (A ++ [x]) = rv A2 ++ [(a.1, !a.2)] := by rw [hA]; simp [rv]
      have h7 : bdl vis vs (a.1, !a.2) y = [] := by
        refine bdl_nil fun w hw e => ?_
        have e2 : s(y, a) ∈ links (A ++ x :: y :: B) := by
          have := hc w (List.mem_cons_of_mem _ hw)
          rw [e] at this
          rw [Sym2.eq_swap]; simpa [lower] using this
        have e3 : s(y, lower x) ∈ links (A ++ x :: y :: B) := by
          have := hc v List.mem_cons_self
          rwa [hcv] at this
        have e4 := links_unique hT e2 e3
        have e5 : a.1 = x.1 := congrArg (·.1) e4
        cases A with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hA
          rw [← hA.1] at e4
          exact absurd (congrArg (·.2) e4) (by simp [lower])
        | cons a' A =>
          simp only [List.cons_append, List.cons.injEq] at hA
          rw [hA.1] at hT
          simp [e5] at hT
      have e6 : rv (A ++ [x]) ++ y :: B = rv A2 ++ (a.1, !a.2) :: y :: B := by rw [e1]; simp
      rw [e6, cl_append, h7, ← e1] at ih
      simpa using ih

theorem cl_join {vis : ι → Visit α} {vs : List ι} {S S' : Stack α}
    (h : ∀ x ∈ S.getLast?, ∀ v ∈ vs, lower x ∉ cut (vis v)) : cl vis vs (S ++ S') = cl vis vs S ++ cl vis vs S' := by
  rcases List.eq_nil_or_concat S with rfl | ⟨S, x, rfl⟩
  · rfl
  · cases S' with
    | nil => simp [cl]
    | cons y S' =>
      rw [List.concat_eq_append, List.append_assoc, List.singleton_append, cl_append,
        bdl_nil fun v hv e => h x (by simp) v hv (by rw [e]; simp)]
      rfl

theorem cl_ne {vis : ι → Visit α} {vs : List ι} {v : ι} (hv : v ∈ vs) : ∀ {S : Stack α}, cut (vis v) ∈ links S →
    cl vis vs S ≠ []
  | [], h => by have := mem_lk.2 h; simp [lk] at this
  | [_], h => absurd h links_single
  | x :: y :: S, h => by
    rw [cl]
    rcases List.mem_cons.1 (show cut (vis v) ∈ s(lower x, y) :: lk (y :: S) from mem_lk.2 h) with h | h
    · intro e
      have e := (List.append_eq_nil_iff.1 e).1
      have e := List.append_eq_nil_iff.1 e
      rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · have := List.map_eq_nil_iff.1 e.2
        rw [List.filter_eq_nil_iff] at this
        exact this v hv (by simpa using Prod.ext h2 h3)
      · have := List.map_eq_nil_iff.1 e.1
        rw [List.filter_eq_nil_iff] at this
        exact this v hv (by simpa using Prod.ext h2 h3)
    · intro e
      exact cl_ne hv (mem_lk.1 h) (List.append_eq_nil_iff.1 e).2

omit [DecidableEq α] in
/-- **The pattern of a row that works.** -/
theorem exists_type {G : Links α} {R : Row α} (hw : Works G R) (hR : R ≠ []) (hn : (R.map cut).Nodup) :
    ∃ (r : ℕ) (β : Fin r → List (Cut (Fin R.length))) (D : List (Stack α)), 0 < r ∧ (∀ b, β b ≠ []) ∧
      Run (List.finRange R.length) ((List.finRange r).flatMap β) ∧ OfType β R D ∧ (∀ C ∈ D, IsPiece G C) ∧
      (∀ v ∈ R, ∀ e ∈ cut v, ∃ C ∈ D, e.1 ∈ C.map Prod.fst) ∧
      ∀ C ∈ D, ∃ v ∈ R, v.1.1 ∈ C.map Prod.fst := by
  classical
  obtain ⟨hc, T, T', hT, hTG, hrun⟩ := hw
  obtain ⟨m, B, hB, hTB⟩ := exists_pieceSplit hT hTG
  let vis : Fin R.length → Visit α := fun i => R[i]
  let vs := List.finRange R.length
  have hRv : R = vs.map vis := (List.ext_getElem (by simp [vs]) (by simp [vs, vis]))
  have hvR : ∀ v, vis v ∈ R := fun v => List.getElem_mem v.2
  have hvG : ∀ v, cut (vis v) ∈ G := fun v => hc ⟨_, hvR v, rfl⟩
  have hn' : (vs.map fun v => cut (vis v)).Nodup := by
    have : (vs.map fun v => cut (vis v)) = R.map cut := by
      have := congrArg (List.map cut) hRv
      rw [List.map_map] at this; exact this.symm
    rw [this]; exact hn
  have h1 : Run vs (cl vis vs T) := run_cl (by rw [← hRv]; exact hrun) hT.1 hn' fun v _ => hTG (hvG v)
  have h2 : ∀ I : List (Fin m), cl vis vs (flat B (I.map fun i => (i, true))) = I.flatMap fun i => cl vis vs (B i) := by
    intro I
    induction I with
    | nil => rfl
    | cons i I ih =>
      rw [List.map_cons, flat_cons, List.flatMap_cons, ← ih]
      exact cl_join fun x hx v _ => hB.bot i x hx _ (hvG v)
  rw [hTB, h2] at h1
  let I := (List.finRange m).filter fun i => cl vis vs (B i) ≠ []
  have h3 : (List.finRange m).flatMap (fun i => cl vis vs (B i)) = I.flatMap fun i => cl vis vs (B i) := by
    simp only [I]
    generalize List.finRange m = J
    induction J with
    | nil => rfl
    | cons i J ih =>
      by_cases hi : cl vis vs (B i) = []
      · rw [List.filter_cons_of_neg (by simpa using hi), List.flatMap_cons, hi, ih]; rfl
      · rw [List.filter_cons_of_pos (by simpa using hi), List.flatMap_cons, List.flatMap_cons, ih]
  have h4 : I.flatMap (fun i => cl vis vs (B i)) = (List.finRange I.length).flatMap fun b => cl vis vs (B I[b]) := by
    conv_lhs => rw [show I = (List.finRange I.length).map fun b => I[b] from List.ext_getElem (by simp) (by simp)]
    rw [List.flatMap_map]
  rw [h3, h4] at h1
  have hI : ∀ b : Fin I.length, cl vis vs (B I[b]) ≠ [] := fun b => by
    simpa using (List.mem_filter.1 (List.getElem_mem b.2 : I[b] ∈ I)).2
  refine ⟨I.length, fun b => cl vis vs (B I[b]), List.ofFn fun b : Fin I.length => B I[b], ?_, hI, h1,
    ⟨vis, fun b => B I[b], hRv, fun b => List.mem_ofFn.2 ⟨b, rfl⟩, fun b => cl_CL hn' _ (hB.nodup _), ?_⟩, ?_, ?_, ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    have h5 := (Batch.run_perm h1).length_eq
    have h6 : List.finRange I.length = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    rw [h6] at h5
    simp only [List.flatMap_nil, List.map_nil, List.length_nil] at h5
    exact hR (List.eq_nil_of_length_eq_zero (by simpa [vs] using h5.symm))
  · intro b b' hb a h5 h6
    have h7 := hB.disj _ _ a h5 h6
    have hnd : I.Nodup := (List.nodup_finRange m).filter _
    exact hb (Fin.ext ((hnd.getElem_inj_iff (hi := b.2) (hj := b'.2)).1 h7))
  · intro C hC
    obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hC
    exact hB.isPiece _
  · intro v hv e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨p, hp⟩ := hB.inside _ (hvG ⟨i, hi⟩)
    have h5 : p ∈ I := List.mem_filter.2 ⟨List.mem_finRange p, by
      simpa using cl_ne (vis := vis) (vs := vs) (List.mem_finRange ⟨i, hi⟩) hp⟩
    obtain ⟨b, hb, h6⟩ := List.getElem_of_mem h5
    refine ⟨B p, List.mem_ofFn.2 ⟨⟨b, hb⟩, by simp [h6]⟩, ?_⟩
    obtain ⟨e1, f1, h7, A, x, y, S, h8, h9⟩ := hp
    have he : e ∈ s(e1, f1) := by rw [← h7]; exact he
    rw [h8]
    rcases Sym2.mem_iff.1 he with rfl | rfl <;> rcases h9 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lower, upper]
  · intro C hC
    obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hC
    obtain ⟨c, L, h5⟩ := List.exists_cons_of_ne_nil (hI b)
    have h6 : CL vis (B I[b]) (cl vis vs (B I[b])) := cl_CL hn' _ (hB.nodup _)
    obtain ⟨A, x, y, S, h7, -, -, h8⟩ := h6.split [] c L (by rw [h5]; rfl)
    refine ⟨vis c.1, hvR _, ?_⟩
    rw [h7]
    unfold Bd at h8
    split_ifs at h8 <;> rw [h8] <;> simp [lower]

end Pancake.FT
