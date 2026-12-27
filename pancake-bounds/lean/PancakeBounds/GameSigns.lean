import PancakeBounds.BurntPhase

/-!
# Letters without signs

For ordinary pancakes the signs of the second stack are free. A set `S` of pancakes has fixed signs (a pancake of `S`
stands for some pancakes that are neighbours in both stacks and move together); all others may be turned over.

* `Fit S Q e f`: the link `s(e, f)` can be a link of `Q` after turning over some pancakes outside `S`.
* `read_signs`: links that fit one by one, and that occur together in some stack, fit together.
* `glue_free`: a link of `P` that fits can be glued.
-/

namespace Pancake.FT.Game
open Pancake.Rows

variable {α : Type}

/-- `b` comes directly below `a` in the stack `T` -/
def Below (T : Stack α) (a b : α) : Prop := ∃ A B, T.map Prod.fst = A ++ a :: b :: B

/-- The ends `e`, `f` touch, `e` above, after some pancakes of `Q` outside `S` have been turned over. -/
def Fit (S : Set α) (Q : Stack α) (e f : End α) : Prop :=
  Below Q e.1 f.1 ∧ (e.1 ∈ S → lower e ∈ Q) ∧ (f.1 ∈ S → f ∈ Q)

/-- `Q'` is `Q` with some pancakes outside `S` turned over -/
def Turned (S : Set α) (Q Q' : Stack α) : Prop :=
  List.Forall₂ (fun x y : End α => x.1 = y.1 ∧ (x.1 ∈ S → x = y)) Q Q'

theorem Turned.map_fst {S : Set α} {Q Q' : Stack α} (h : Turned S Q Q') : Q'.map Prod.fst = Q.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.1]

theorem Turned.full {S : Set α} {Q Q' : Stack α} (h : Turned S Q Q') (hQ : Full Q) : Full Q' := by
  unfold Full; rw [h.map_fst]; exact hQ

theorem Turned.trans {S : Set α} {Q Q' Q'' : Stack α} (h : Turned S Q Q') (h' : Turned S Q' Q'') :
    Turned S Q Q'' := by
  unfold Turned at *
  induction h generalizing Q'' with
  | nil => exact h'
  | cons h _ ih =>
    cases h' with
    | cons h1 h2 => exact .cons ⟨h.1.trans h1.1, fun hs => (h.2 hs).trans (h1.2 (h.1 ▸ hs))⟩ (ih h2)

theorem turned_map {S : Set α} (g : End α → End α) : ∀ (Q : Stack α),
    (∀ x ∈ Q, (g x).1 = x.1 ∧ (x.1 ∈ S → g x = x)) → Turned S Q (Q.map g)
  | [], _ => .nil
  | x :: Q, h => .cons ⟨(h x List.mem_cons_self).1.symm, fun hs => ((h x List.mem_cons_self).2 hs).symm⟩
      (turned_map g Q fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem entry_unique {T : Stack α} (hT : Full T) {x y : End α} (hx : x ∈ T) (hy : y ∈ T) (h : x.1 = y.1) : x = y :=
  List.inj_on_of_nodup_map hT.1 hx hy h

theorem exists_entry {T : Stack α} (hT : Full T) (a : α) : ∃ x ∈ T, x.1 = a := by
  obtain ⟨x, hx, h⟩ := List.mem_map.1 (hT.2 a); exact ⟨x, hx, h⟩

/-- links and the order of the pancakes -/
theorem mem_links_iff {T : Stack α} (hT : Full T) {e f : End α} :
    s(e, f) ∈ links T ↔ Fit Set.univ T e f ∨ Fit Set.univ T f e := by
  constructor
  · intro h
    obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
    have key : Fit Set.univ T (lower x) y :=
      ⟨⟨A.map Prod.fst, B.map Prod.fst, by rw [h1]; simp [lower]⟩, fun _ => by rw [lower_lower_end, h1]; simp,
        fun _ => by rw [h1]; simp⟩
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl key
    · exact .inr key
  · have key : ∀ {e f : End α}, Fit Set.univ T e f → s(e, f) ∈ links T := by
      rintro e f ⟨⟨A, B, h⟩, h1, h2⟩
      obtain ⟨A', L, rfl, -, h3⟩ := List.map_eq_append_iff.1 h
      obtain ⟨x, L, rfl, hx, h3⟩ := List.map_eq_cons_iff.1 h3
      obtain ⟨y, B', rfl, hy, -⟩ := List.map_eq_cons_iff.1 h3
      have e1 : x = lower e := entry_unique hT (by simp) (h1 trivial) hx
      have e2 : y = f := entry_unique hT (by simp) (h2 trivial) hy
      exact links_iff.2 ⟨A', x, y, B', rfl, by rw [e1, e2, lower_lower_end]⟩
    rintro (h | h)
    · exact key h
    · rw [Sym2.eq_swap]; exact key h

theorem Fit.mono {S S' : Set α} {Q : Stack α} {e f : End α} (h : Fit S Q e f) (hS : S' ⊆ S) : Fit S' Q e f :=
  ⟨h.1, fun h' => h.2.1 (hS h'), fun h' => h.2.2 (hS h')⟩

theorem split_unique {β : Type} {L A B A' B' : List β} {a : β} (hL : L.Nodup) (h : L = A ++ a :: B)
    (h' : L = A' ++ a :: B') : A = A' ∧ B = B' := by
  subst h
  rw [List.nodup_append, List.nodup_cons] at hL
  rcases List.append_eq_append_iff.1 h' with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
  · cases M with
    | nil => simp at h1 h2; exact ⟨h1.symm, h2⟩
    | cons m M =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd (by rw [h2.2]; simp) hL.2.1.1
  · cases M with
    | nil => simp at h1 h2; exact ⟨h1, h2.symm⟩
    | cons m M =>
      simp only [List.cons_append, List.cons.injEq] at h2
      exact absurd rfl (hL.2.2 a (by rw [h1, ← h2.1]; simp) a (by simp))

theorem Below.right {T : Stack α} (hT : Full T) {a b c : α} (h : Below T a b) (h' : Below T a c) : b = c := by
  obtain ⟨A, B, h⟩ := h
  obtain ⟨A', B', h'⟩ := h'
  exact (List.cons.inj (split_unique hT.1 h h').2).1

theorem Below.left {T : Stack α} (hT : Full T) {a b c : α} (h : Below T a c) (h' : Below T b c) : a = b := by
  obtain ⟨A, B, h⟩ := h
  obtain ⟨A', B', h'⟩ := h'
  have := (split_unique (A := A ++ [a]) (A' := A' ++ [b]) hT.1 (by simpa using h) (by simpa using h')).1
  simpa using (List.append_inj' this rfl).2

/-- the pancake above and the pancake below are different -/
theorem Below.ne {T : Stack α} (hT : Full T) {a b c : α} (h : Below T a b) (h' : Below T b c) : a ≠ c := by
  obtain ⟨A, B, h⟩ := h
  obtain ⟨A', B', h'⟩ := h'
  have := (split_unique (A := A ++ [a]) hT.1 (by simpa using h) h').2
  have hn := hT.1
  rw [h, this, List.nodup_append, List.nodup_cons] at hn
  rintro rfl
  exact hn.2.1.1 (by simp)

/-- two pancakes have at most one link in a stack -/
theorem no_ring {T : Stack α} (hT : Full T) {e f e' f' : End α} (h : s(e, f) ∈ links T) (h' : s(e', f') ∈ links T)
    (he : e.1 = e'.1) (hf : f.1 = f'.1) : e = e' := by
  have low : ∀ {x y : End α}, lower x = lower y → x = y := fun {x y} h => by
    rw [← lower_lower_end x, h, lower_lower_end]
  rcases (mem_links_iff hT).1 h with h | h <;> rcases (mem_links_iff hT).1 h' with h' | h'
  · exact low (entry_unique hT (h.2.1 trivial) (h'.2.1 trivial) he)
  · exact absurd (by rw [he]) (Below.ne hT h.1 (by rw [hf]; exact h'.1))
  · exact absurd (by rw [hf]) (Below.ne hT h.1 (by rw [he]; exact h'.1))
  · exact entry_unique hT (h.2.2 trivial) (h'.2.2 trivial) he

/-- **The signs are read off afterwards.** If links occur together in some stack, and each of them fits, then `Q`
can be turned so that all of them are links of it. -/
theorem read_signs {S : Set α} {T Q : Stack α} (hT : Full T) (hQ : Full Q) {E : Links α} (hE : E ⊆ links T)
    (h : ∀ l ∈ E, ∃ e f, l = s(e, f) ∧ Fit S Q e f) : ∃ Q', Turned S Q Q' ∧ E ⊆ links Q' := by
  classical
  -- the ends that must lie on top
  let up : End α → Prop := fun x => (∃ f, s(f, x) ∈ E ∧ Fit S Q f x) ∨ ∃ f, s(lower x, f) ∈ E ∧ Fit S Q (lower x) f
  have hM := hT.matching
  have excl : ∀ x, up x → up (lower x) → False := by
    have a1 : ∀ x f f', s(f, x) ∈ E → Fit S Q f x → s(f', lower x) ∈ E → Fit S Q f' (lower x) → False := by
      intro x f f' h1 h2 h3 h4
      have e := Below.left hQ h2.1 (show Below Q f'.1 x.1 from h4.1)
      rw [Sym2.eq_swap] at h1 h3
      have := no_ring hT (hE h1) (hE h3) rfl e
      simpa [lower] using congrArg Prod.snd this
    have a2 : ∀ x f f', s(x, f) ∈ E → Fit S Q x f → s(lower x, f') ∈ E → Fit S Q (lower x) f' → False := by
      intro x f f' h1 h2 h3 h4
      have e := Below.right hQ h2.1 (show Below Q x.1 f'.1 from h4.1)
      have := no_ring hT (hE h1) (hE h3) rfl e
      simpa [lower] using congrArg Prod.snd this
    have a3 : ∀ x f f', s(f, x) ∈ E → Fit S Q f x → s(x, f') ∈ E → Fit S Q x f' → False := by
      intro x f f' h1 h2 h3 h4
      rw [Sym2.eq_swap] at h1
      exact Below.ne hQ h2.1 h4.1 (congrArg Prod.fst (hM _ _ _ (hE h1) (hE h3)))
    rintro x (⟨f, h1, h2⟩ | ⟨f, h1, h2⟩) (⟨f', h3, h4⟩ | ⟨f', h3, h4⟩)
    · exact a1 x f f' h1 h2 h3 h4
    · rw [lower_lower_end] at h3 h4; exact a3 x f f' h1 h2 h3 h4
    · exact a3 _ f' f h3 h4 h1 h2
    · exact a2 _ f f' h1 h2 h3 h4
  let g : End α → End α := fun x => if x.1 ∈ S then x else if up (x.1, true) then (x.1, true) else (x.1, false)
  have g1 : ∀ x, (g x).1 = x.1 := by intro x; simp only [g]; split_ifs <;> rfl
  have hg : Turned S Q (Q.map g) := turned_map g Q fun x _ => ⟨g1 x, fun hs => ite_eq_left hs⟩
  have hF := hg.full hQ
  have top : ∀ x, up x → (x.1 ∈ S → x ∈ Q) → x ∈ Q.map g := by
    intro x hx hs
    obtain ⟨y, hy, h1⟩ := exists_entry hQ x.1
    refine List.mem_map.2 ⟨y, hy, ?_⟩
    by_cases hS : x.1 ∈ S
    · simp only [g, h1, ite_eq_left hS]; exact entry_unique hQ hy (hs hS) h1
    · simp only [g, h1, ite_eq_right hS]
      obtain ⟨a, _ | _⟩ := x
      · exact ite_eq_right fun h => excl _ hx h
      · exact ite_eq_left hx
  refine ⟨Q.map g, hg, fun l hl => ?_⟩
  obtain ⟨e, f, rfl, h1⟩ := h l hl
  refine (mem_links_iff hF).2 (.inl ⟨?_, fun _ => ?_, fun _ => ?_⟩)
  · unfold Below; rw [hg.map_fst]; exact h1.1
  · exact top _ (.inr ⟨f, by rwa [lower_lower_end], by rwa [lower_lower_end]⟩) h1.2.1
  · exact top _ (.inl ⟨e, hl, h1⟩) h1.2.2

/-- one link that fits -/
theorem read_one {S : Set α} {Q : Stack α} (hQ : Full Q) {e f : End α} (h : Fit S Q e f) :
    ∃ Q', Turned S Q Q' ∧ s(e, f) ∈ links Q' := by
  classical
  let g : End α → End α := fun x => if x.1 = e.1 then lower e else if x.1 = f.1 then f else x
  have hne : e.1 ≠ f.1 := by
    obtain ⟨A, B, h1⟩ := h.1
    have := hQ.1
    rw [h1, List.nodup_append, List.nodup_cons] at this
    exact fun e => this.2.1.1 (by simp [e])
  have hg : Turned S Q (Q.map g) := turned_map g Q fun x hx => by
    simp only [g]
    split_ifs with h1 h2
    · exact ⟨h1.symm, fun hs => entry_unique hQ (h.2.1 (h1 ▸ hs)) hx h1.symm⟩
    · exact ⟨h2.symm, fun hs => entry_unique hQ (h.2.2 (h2 ▸ hs)) hx h2.symm⟩
    · exact ⟨rfl, fun _ => rfl⟩
  refine ⟨_, hg, (mem_links_iff (hg.full hQ)).2 (.inl ⟨?_, fun _ => ?_, fun _ => ?_⟩)⟩
  · unfold Below; rw [hg.map_fst]; exact h.1
  · obtain ⟨y, hy, h1⟩ := exists_entry hQ e.1
    exact List.mem_map.2 ⟨y, hy, ite_eq_left h1⟩
  · obtain ⟨y, hy, h1⟩ := exists_entry hQ f.1
    exact List.mem_map.2 ⟨y, hy, by simp only [g]; rw [ite_eq_right (by rw [h1]; exact hne.symm), ite_eq_left h1]⟩

/-! ### Gluing -/

open Burnt in
/-- `Burnt.glue`, with the map that takes a glued stack back -/
theorem glue_map [DecidableEq α] {P Q : Stack α} (hP : Full P) (hQ : Full Q) {l : Sym2 (End α)}
    (h : l ∈ links P) (h' : l ∈ links Q) : ∃ (x : End α) (c : α) (Y : {a // a ≠ c} → Stack α)
      (P' Q' : Stack {a // a ≠ c}), (∀ i, i.1 ≠ x.1 → Y i = [(i.1, true)]) ∧ Full P' ∧ Full Q' ∧
      flat Y P' = P ∧ flat Y Q' = Q := by
  obtain ⟨A, x, y, B, h1, rfl⟩ := links_iff.1 h
  obtain ⟨A', x', y', B', h2, h3⟩ := links_iff.1 h'
  have hc : x.1 ≠ y.1 := (link_ne hP h : (lower x).1 ≠ y.1)
  let Y : {a // a ≠ y.1} → Stack α := fun i => if i.1 = x.1 then sgn x.2 [x, y] else [(i.1, true)]
  have hY : ∀ i, i.1 ≠ x.1 → Y i = [(i.1, true)] := fun i hi => ite_eq_right hi
  have hYx : Y ⟨x.1, hc⟩ = sgn x.2 [x, y] := ite_eq_left rfl
  have ss : ∀ b (L : Stack α), sgn b (sgn b L) = L := by
    intro b L; cases b <;> simp [sgn, rv_rv]
  have sn : ∀ b (L : Stack α), sgn (!b) (sgn b L) = rv L := by
    intro b L; cases b <;> simp [sgn]
  obtain ⟨W, w1, w2⟩ := lift_stack hP hc Y hY A B x.2 (by rw [hYx, ss, h1]; simp) (by rw [hYx, ss]; exact .refl _)
  obtain ⟨W', w1', w2'⟩ : ∃ W : Stack {a // a ≠ y.1}, Full W ∧ flat Y W = Q := by
    rcases Sym2.eq_iff.1 h3 with ⟨h4, rfl⟩ | ⟨h4, h5⟩
    · have h4 : x = x' := by rw [← lower_lower_end x, h4, lower_lower_end]
      subst h4
      exact lift_stack hQ hc Y hY A' B' x.2 (by rw [hYx, ss, h2]; simp) (by rw [hYx, ss]; exact .refl _)
    · have e : rv [x, y] = [x', y'] := by
        rw [← h4, h5]; simp [rv, lower]
      refine lift_stack hQ hc Y hY A' B' (!x.2) (by rw [hYx, sn, e, h2]; simp) ?_
      rw [hYx, sn, rv_fst]; exact List.reverse_perm _
  exact ⟨x, y.1, Y, W, W', hY, w1, w1', w2, w2'⟩

theorem turned_flat {κ : Type} {S : Set α} {S' : Set κ} (Y : κ → Stack α)
    (h : ∀ i, i ∉ S' → ∃ a, a ∉ S ∧ Y i = [(a, true)]) {W W' : Stack κ} (hW : Turned S' W W') :
    Turned S (flat Y W) (flat Y W') := by
  have refl : ∀ L : Stack α, Turned S L L := fun L => List.forall₂_same.2 fun _ _ => ⟨rfl, fun _ => rfl⟩
  induction hW with
  | nil => exact .nil
  | @cons x y W W' h1 _ ih =>
    refine List.rel_append (R := fun x y : End α => x.1 = y.1 ∧ (x.1 ∈ S → x = y)) ?_ ih
    by_cases hs : x.1 ∈ S'
    · rw [h1.2 hs]; exact refl _
    · obtain ⟨a, ha, hY⟩ := h _ hs
      show Turned S (sgn x.2 (Y x.1)) (sgn y.2 (Y y.1))
      rw [← h1.1, hY]
      cases x.2 <;> cases y.2 <;>
        exact .cons ⟨by simp, fun h => (ha (by simpa using h)).elim⟩ .nil

/-- **Gluing without signs.** If a link of `P` fits, the two pancakes can be glued to one pancake with a sign. The
number of pancakes plus the number of those with a sign does not grow. -/
theorem glue_free [Fintype α] [DecidableEq α] {S : Set α} {P Q : Stack α} (hP : Full P) (hQ : Full Q)
    {e f : End α} (h : s(e, f) ∈ links P) (h' : Fit S Q e f) :
    ∃ (c : α) (S' : Set {a // a ≠ c}) (P' Q' : Stack {a // a ≠ c}), Full P' ∧ Full Q' ∧
      S'.ncard ≤ S.ncard + 1 ∧ ∀ m R, Turned S' Q' R → SReach m P' R →
        ∃ R', Turned S Q R' ∧ SReach m P R' := by
  obtain ⟨Q₁, q1, q2⟩ := read_one hQ h'
  obtain ⟨x, c, Y, P', Q', hY, p1, p2, p3, p4⟩ := glue_map hP (q1.full hQ) h q2
  refine ⟨c, {i | i.1 ∈ S ∨ i.1 = x.1}, P', Q', p1, p2, ?_, fun m R hR hm => ⟨flat Y R, ?_, ?_⟩⟩
  · have : (Subtype.val '' {i : {a // a ≠ c} | i.1 ∈ S ∨ i.1 = x.1}) ⊆ insert x.1 S := by
      rintro _ ⟨i, hi, rfl⟩; exact hi.symm
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.ncard_le_ncard this (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  · refine q1.trans ?_
    rw [← p4]
    exact turned_flat Y (fun i hi => ⟨i.1, fun h => hi (.inl h), hY i fun h => hi (.inr h)⟩) hR
  · rw [← p3]; exact Burnt.reach_flat Y hm

end Pancake.FT.Game
