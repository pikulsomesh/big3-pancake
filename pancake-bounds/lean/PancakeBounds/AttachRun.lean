import PancakeBounds.ScatterSched

/-!
# A recorded sequential run can be carried out in classes

`ops i` are the rows that agent `i` has run in ONE sequential run (order `bef`), whatever rule decided them: attached cuts, given-up contacts,
split rows. Nothing is assumed about other orders. The agents are put into slots `f`; inside its slot an agent may start at any time `s i`.
`X` are extra broken links. Agents that share no piece of the broken stack at the start of their slot with another agent of the slot are `good`.
`lockstep`: the good agents can be carried out in classes on the broken links. (Adapted from `Restart.Ops.classes`, which needs every order.)
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart

variable {α : Type}

/-- a recorded run -/
structure Rec (G : Links α) (ops : List (List (Row α))) (B : ℕ) (bef : Fin ops.length → Fin ops.length → Prop) : Prop where
  real : ∃ T, Full T ∧ Realizes T G
  once : (ops.flatten.flatten.map cut).Nodup
  sub : ∀ v ∈ ops.flatten.flatten, cut v ∈ G
  len : ∀ i : Fin ops.length, ops[i].length ≤ B
  /-- every row works in the state in which it was run -/
  seq : ∀ i k r, RowAt ops i k r → Works (st G (rowsOf ops {j | bef j i} ∪ {r' | ∃ k' < k, RowAt ops i k' r'})) r

variable {G : Links α} {ops : List (List (Row α))} {B : ℕ} {bef : Fin ops.length → Fin ops.length → Prop}

theorem Rec.cut_in (O : Rec G ops B bef) {i : Fin ops.length} {r : Row α} (h : r ∈ ops[i]) {v : Visit α} (hv : v ∈ r) : cut v ∈ G :=
  O.sub v (List.mem_flatten.2 ⟨r, List.mem_flatten.2 ⟨_, List.getElem_mem i.2, h⟩, hv⟩)

theorem Rec.nd (O : Rec G ops B bef) {i : Fin ops.length} {r : Row α} (h : r ∈ ops[i]) : (r.map cut).Nodup :=
  List.Nodup.sublist ((List.sublist_flatten_of_mem (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, h⟩)).map _) O.once

/-- the state at the beginning of the slot of `i`, with the links `X` broken -/
def S0 (G : Links α) (ops : List (List (Row α))) (X : Links α) {m : ℕ} (f : Fin ops.length → Fin m) (i : Fin ops.length) : Links α :=
  st G (rowsOf ops {k | f k < f i}) \ X

open Classical in
/-- the rows that run at time `t` -/
noncomputable def tk (ops : List (List (Row α))) (s : Fin ops.length → ℕ) (good : Set (Fin ops.length)) (t : ℕ) : List (Row α) :=
  (List.finRange ops.length).filterMap fun i => if i ∈ good ∧ s i ≤ t then ops[i][t - s i]? else none

theorem mem_tk {s : Fin ops.length → ℕ} {good : Set (Fin ops.length)} {t : ℕ} {r : Row α} :
    r ∈ tk ops s good t ↔ ∃ i ∈ good, s i ≤ t ∧ RowAt ops i (t - s i) r := by
  simp only [tk, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, h⟩
    split_ifs at h with h1
    exact ⟨i, h1.1, h1.2, h⟩
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, by rw [ite_eq_left ⟨h1, h2⟩]; exact h3⟩

theorem lockstep (O : Rec G ops B bef) {X : Links α} {m : ℕ} {f : Fin ops.length → Fin m} {s : Fin ops.length → ℕ}
    {good : Set (Fin ops.length)} (hb1 : ∀ i j, f j < f i → bef j i) (hb2 : ∀ i j, bef j i → f j ≤ f i) (hb3 : ∀ i, ¬ bef i i)
    (hs : ∀ i j, f j < f i → s j + B ≤ s i)
    (hcut : ∀ i ∈ good, ∀ r ∈ ops[i], (∀ l ∈ cuts r, l ∉ X) ∧ ∀ l ∈ contacts r, l ∉ X)
    (hap : ∀ i ∈ good, ∀ i', i' ≠ i → f i' = f i →
      ¬ ∃ v ∈ ops[i].flatten, ∃ v' ∈ ops[i'].flatten, SamePiece (S0 G ops X f i) v.1.1 v'.1.1)
    {G' : Links α} (h1 : G' ⊆ G) (h2 : ∀ l ∈ G', l ∉ X)
    (h3 : ∀ i ∉ good, ∀ r ∈ ops[i], ∀ l ∈ cuts r, l ∉ G') (h4 : ∀ i ∈ good, ∀ r ∈ ops[i], cuts r ⊆ G') (N : ℕ) :
    Classes G' ((List.range' 0 N).map (tk ops s good)) := by
  classical
  have hM : Matching G := .of_real O.real
  have hreal : ∃ T, Full T ∧ Realizes T G' := by
    obtain ⟨T, a, b⟩ := O.real; exact ⟨T, a, h1.trans b⟩
  have h0 : st G' {r | ∃ t' < 0, r ∈ tk ops s good t'} = G' := by
    rw [show {r | ∃ t' < 0, r ∈ tk ops s good t'} = ∅ by ext; simp]; exact st_empty G'
  -- agents that are active at the same time are in the same slot
  have slot : ∀ i j t k k', s i ≤ t → k = t - s i → k < B → s j ≤ t → k' = t - s j → k' < B → f i = f j := by
    intro i j t k k' a1 a2 a3 b1 b2 b3
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · have := hs _ _ h; omega
    · exact h
    · have := hs _ _ h; omega
  have rl : ∀ {i k r}, RowAt ops i k r → k < B := fun {i k r} h => h.lt.trans_le (O.len i)
  have main := classes_build (hM.mono h1) (tk ops s good) (fun t r hr => by
      obtain ⟨i, a, -, b⟩ := mem_tk.1 hr; exact h4 i a r b.mem) (fun t => ?_) hreal ?_ N 0 (by rwa [h0])
  · rwa [h0] at main
  · -- the cuts of one tick are different
    rw [List.Nodup, List.pairwise_map, List.pairwise_flatten]
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨i, -, -, b⟩ := mem_tk.1 hr
      have := O.nd b.mem
      rwa [List.Nodup, List.pairwise_map] at this
    · unfold tk
      rw [List.pairwise_filterMap]
      refine (List.nodup_finRange ops.length).imp ?_
      intro i j hij r hr r' hr'
      split_ifs at hr with a1
      split_ifs at hr' with a2
      intro v hv v' hv' e
      exact hij (rowAt_unique O.once (show RowAt ops i _ r from hr) (show RowAt ops j _ r' from hr') hv hv' e).1
  · intro t ht
    set D := {r | ∃ t' < t, r ∈ tk ops s good t'} with hD
    have hDm : ∀ r, r ∈ D ↔ ∃ i ∈ good, ∃ k, RowAt ops i k r ∧ s i + k < t := by
      intro r
      constructor
      · rintro ⟨t', a1, a2⟩
        obtain ⟨i, b1, b2, b3⟩ := mem_tk.1 a2
        exact ⟨i, b1, _, b3, by omega⟩
      · rintro ⟨i, b1, k, b2, b3⟩
        exact ⟨_, b3, mem_tk.2 ⟨i, b1, by omega, by rwa [Nat.add_sub_cancel_left]⟩⟩
    have key : ∀ i ∈ good, s i ≤ t → ∀ r, RowAt ops i (t - s i) r →
        ∀ e e' : End α, s(e, e') ∈ st G' D → (∃ v ∈ ops[i].flatten, SamePiece (S0 G ops X f i) v.1.1 e.1) →
          s(e, e') ∈ st G (rowsOf ops {j | bef j i} ∪ {r | ∃ k' < t - s i, RowAt ops i k' r}) ∧
          ∃ v ∈ ops[i].flatten, SamePiece (S0 G ops X f i) v.1.1 e'.1 := by
      intro i hi hsi r hr e e' hl ⟨v, hv, hsv⟩
      have htB := rl hr
      -- cuts of an agent of this slot are still there at the start of the slot
      have there : ∀ j, f j = f i → ∀ u ∈ ops[j].flatten, cut u ∉ X → cut u ∈ S0 G ops X f i := by
        intro j hfj u hu huX
        obtain ⟨r₁, a1, a2⟩ := List.mem_flatten.1 hu
        refine ⟨.inl ⟨O.cut_in a1 a2, ?_⟩, huX⟩
        rintro r₂ ⟨j', a3, a4⟩ ⟨u', a5, a6⟩
        obtain ⟨k₁, b1⟩ := exists_rowAt a1
        obtain ⟨k₂, b2⟩ := exists_rowAt a4
        obtain rfl := (rowAt_unique O.once b1 b2 a2 a5 a6).1
        exact absurd hfj (ne_of_lt a3)
      have pe : ∀ j, f j = f i → ∀ {u : Visit α} {x : End α}, u ∈ ops[j].flatten → cut u ∉ X → (x = u.1 ∨ x = u.2) →
          SamePiece (S0 G ops X f i) u.1.1 x.1 := by
        rintro j hfj u x hu huX (rfl | rfl)
        · exact .refl' _
        · exact .link (there j hfj u hu huX)
      rcases hl with ⟨a1, a2⟩ | ⟨r', a1, a2⟩
      · -- a link that is not cut yet
        have early : ∀ r' ∈ rowsOf ops {k | f k < f i}, s(e, e') ∉ cuts r' := by
          rintro r' ⟨j, b1, b2⟩ b3
          by_cases hj : j ∈ good
          · obtain ⟨k, hk⟩ := exists_rowAt b2
            have := hs _ _ b1; have := rl hk
            exact a2 r' ((hDm r').2 ⟨j, hj, k, hk, by omega⟩) b3
          · exact h3 j hj r' b2 _ b3 a1
        have hl0 : s(e, e') ∈ S0 G ops X f i := ⟨.inl ⟨h1 a1, early⟩, h2 _ a1⟩
        refine ⟨.inl ⟨h1 a1, ?_⟩, v, hv, hsv.trans' (.link hl0)⟩
        rintro r' (⟨j, b1, b2⟩ | ⟨k', b1, b2⟩)
        · rcases lt_or_eq_of_le (hb2 _ _ b1) with h | h
          · exact early r' ⟨j, h, b2⟩
          · -- an earlier agent of the same slot would share the piece
            rintro ⟨u, c1, c2⟩
            have hji : j ≠ i := by rintro rfl; exact hb3 _ b1
            have d1 : u ∈ ops[j].flatten := List.mem_flatten.2 ⟨r', b2, c1⟩
            have d2 : e = u.1 ∨ e = u.2 := by
              have c2 : s(e, e') = s(u.1, u.2) := c2
              rcases Sym2.eq_iff.1 c2 with ⟨h, -⟩ | ⟨h, -⟩
              exacts [.inl h, .inr h]
            have d3 : cut u ∉ X := by rw [← c2]; exact h2 _ a1
            exact hap i hi j hji h ⟨v, hv, u, d1, hsv.trans' (pe j h d1 d3 d2).symm'⟩
        · exact a2 r' ((hDm r').2 ⟨i, hi, k', b2, by omega⟩)
      · -- a contact
        obtain ⟨j, hj, k, hk, b1⟩ := (hDm r').1 a1
        have hkB := rl hk
        have hle : f j ≤ f i := by
          by_contra hcon
          have := hs _ _ (lt_of_not_ge hcon); omega
        rcases lt_or_eq_of_le hle with hlt | hfj
        · have b2 : r' ∈ rowsOf ops {k | f k < f i} := ⟨j, hlt, hk.mem⟩
          exact ⟨.inr ⟨r', .inl ⟨j, hb1 _ _ hlt, hk.mem⟩, a2⟩, v, hv,
            hsv.trans' (.link (show _ ∈ S0 G ops X f i from ⟨.inr ⟨r', b2, a2⟩, (hcut j hj r' hk.mem).2 _ a2⟩))⟩
        · obtain ⟨⟨u, c1, c2⟩, u', c3, c4⟩ := contact_ends a2
          have d1 : u ∈ ops[j].flatten := List.mem_flatten.2 ⟨r', hk.mem, c1⟩
          have d2 : u' ∈ ops[j].flatten := List.mem_flatten.2 ⟨r', hk.mem, c3⟩
          have x1 : cut u ∉ X := (hcut j hj r' hk.mem).1 _ (cut_mem c1)
          have x2 : cut u' ∉ X := (hcut j hj r' hk.mem).1 _ (cut_mem c3)
          by_cases hij : j = i
          · subst hij
            exact ⟨.inr ⟨r', .inr ⟨k, by omega, hk⟩, a2⟩, u', d2, pe j rfl d2 x2 c4⟩
          · exact absurd ⟨v, hv, u, d1, hsv.trans' (pe j hfj d1 x1 c2).symm'⟩ (hap i hi j hij hfj)
    constructor
    · intro r hr
      obtain ⟨i, hi, hsi, hk⟩ := mem_tk.1 hr
      have hcY : cuts r ⊆ st G' D := by
        rintro _ ⟨v, hv, rfl⟩
        refine .inl ⟨h4 i hi r hk.mem (cut_mem hv), ?_⟩
        rintro r' a1 ⟨v', a2, a3⟩
        obtain ⟨j, -, k, a4, a5⟩ := (hDm r').1 a1
        obtain ⟨rfl, rfl⟩ := rowAt_unique O.once hk a4 hv a2 a3
        omega
      have hv0 : ∀ v ∈ r, v ∈ ops[i].flatten := fun v hv => List.mem_flatten.2 ⟨r, hk.mem, hv⟩
      refine works_local (fun a => ∃ v ∈ ops[i].flatten, SamePiece (S0 G ops X f i) v.1.1 a) (fun v hv => ?_) ht hcY
        (key i hi hsi r hk) (O.seq i _ r hk)
      have b1 : ∃ u ∈ ops[i].flatten, SamePiece (S0 G ops X f i) u.1.1 v.1.1 := ⟨v, hv0 v hv, .refl' _⟩
      exact ⟨b1, (key i hi hsi r hk v.1 v.2 (hcY (cut_mem hv)) b1).2⟩
    · unfold tk
      rw [List.pairwise_filterMap]
      refine (List.nodup_finRange ops.length).imp ?_
      intro i j hij r hr r' hr'
      split_ifs at hr with a1
      split_ifs at hr' with a2
      rintro ⟨v, hv, v', hv', hsm⟩
      have hr0 : RowAt ops i (t - s i) r := hr
      have hr0' : RowAt ops j (t - s j) r' := hr'
      have hv0 : v ∈ ops[i].flatten := List.mem_flatten.2 ⟨r, hr0.mem, hv⟩
      have hv0' : v' ∈ ops[j].flatten := List.mem_flatten.2 ⟨r', hr0'.mem, hv'⟩
      obtain ⟨u, b1, b2⟩ := (hsm.closed (fun a => ∃ v ∈ ops[i].flatten, SamePiece (S0 G ops X f i) v.1.1 a)
          fun e e' h h' => (key i a1.1 a1.2 r hr0 e e' h h').2).1 ⟨v, hv0, .refl' _⟩
      exact hap i a1.1 j (Ne.symm hij) (slot j i t _ _ a2.2 rfl (rl hr0') a1.2 rfl (rl hr0)) ⟨u, b1, v', hv0', b2⟩

/-- **Attaching a cut.** `r'` (for example one cut `c(w)`) can be run directly behind `r` as one row if they have no cut on a common piece. -/
theorem attach_behind {X : Links α} {r : Row α} {v : Visit α} (hX : ∃ T, Full T ∧ Realizes T X) (h : Works X r) (hv : cut v ∈ X)
    (hm : ¬ Meet X r [v]) : Works X (r ++ [v]) :=
  works_append h (Scat.works_single hX hv) hm (by simp)
theorem attach_before {X : Links α} {r : Row α} {v : Visit α} (hX : ∃ T, Full T ∧ Realizes T X) (h : Works X r) (hn : (r.map cut).Nodup)
    (hv : cut v ∈ X) (hm : ¬ Meet X [v] r) : Works X (v :: r) :=
  works_append (Scat.works_single hX hv) h hm hn



end Pancake.FT.Att
