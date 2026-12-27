import PancakeBounds.PlanBasic

/-!
# When a row works

`works_of_arrangement`: a row works as soon as its cuts can be put in an order in which the run is right and
the pieces that join two cuts lie between these cuts. `works_direction`: a row whose cuts are joined by at
most one piece works in one of its two directions. `workAll_of` treats a list of rows.
-/

namespace Pancake.FT
open Pancake.Rows
variable {α : Type}

/-! ### Free ends of a piece -/

/-- from the end at which a pancake is left to the end at which the next one is left -/
def Next (H : Links α) (e e' : End α) : Prop := ∃ f, s(e, f) ∈ H ∧ e' = lower f

theorem lower_lower_end (e : End α) : lower (lower e) = e := by simp [lower]
theorem fst_eq {β : Type} {x y : β × Bool} {b d : Bool} (h : (x.1, b) = (y.1, d)) : x.1 = y.1 :=
  (Prod.mk.inj h).1
theorem lower_ne (e : End α) : lower e ≠ e := fun h => by
  have := congrArg Prod.snd h; simp [lower] at this
theorem eq_or_lower_end {e f : End α} (h : e.1 = f.1) : e = f ∨ e = lower f := by
  obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := f
  simp only at h; subst h
  cases b <;> cases b' <;> simp [lower]

/-- a free end of the piece of the free end `s`, other than `s`, is reached by walking from `s` -/
theorem walk {H : Links α} (hH : IsMatching H) {s t : End α} (hs : Free H s) (ht : Free H t) (h1 : s ≠ t)
    (h : SamePiece H s.1 t.1) : Relation.ReflTransGen (Next H) (lower s) t := by
  have back : ∀ e, Relation.ReflTransGen (Next H) (lower s) e → ∀ g, s(lower e, g) ∈ H →
      Relation.ReflTransGen (Next H) (lower s) g := by
    intro e he g hg
    rcases Relation.ReflTransGen.cases_tail he with rfl | ⟨e', he', f, hf, rfl⟩
    · rw [lower_lower_end] at hg; exact absurd hg (hs g)
    · rw [lower_lower_end] at hg
      rwa [hH.1 f g e' hg (by rwa [Sym2.eq_swap])]
  have step : ∀ e f : End α, s(e, f) ∈ H → (∃ x, Relation.ReflTransGen (Next H) (lower s) x ∧ x.1 = e.1) →
      ∃ x, Relation.ReflTransGen (Next H) (lower s) x ∧ x.1 = f.1 := by
    rintro e f hef ⟨x, hx, hxe⟩
    rcases eq_or_lower_end hxe with rfl | rfl
    · exact ⟨lower f, hx.tail ⟨f, hef, rfl⟩, rfl⟩
    · exact ⟨f, back _ hx f (by rwa [lower_lower_end]), rfl⟩
  have h2 := SamePiece.const (fun a => ∃ x, Relation.ReflTransGen (Next H) (lower s) x ∧ x.1 = a)
    (fun e f hef => propext ⟨step e f hef, step f e (by rwa [Sym2.eq_swap])⟩) h
  obtain ⟨x, hx, hxt⟩ := h2.mp ⟨lower s, .refl, rfl⟩
  rcases eq_or_lower_end hxt with rfl | rfl
  · exact hx
  · rcases Relation.ReflTransGen.cases_tail hx with h3 | ⟨e', -, f, hf, h3⟩
    · exact absurd (by rw [← lower_lower_end s, ← h3, lower_lower_end]) h1
    · rw [← lower_lower_end t, h3, lower_lower_end] at ht
      exact absurd (by rwa [Sym2.eq_swap]) (ht e')

theorem free_unique {H : Links α} (hH : IsMatching H) {s t t' : End α} (hs : Free H s) (ht : Free H t)
    (ht' : Free H t') (h1 : s ≠ t) (h2 : s ≠ t') (h : SamePiece H s.1 t.1) (h' : SamePiece H s.1 t'.1) :
    t = t' := by
  have U : Relator.RightUnique (Next H) := by
    rintro a b c ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    rw [hH.1 a f g hf hg]
  have stop : ∀ {t t' : End α}, Free H t → Relation.ReflTransGen (Next H) t t' → t = t' := by
    intro t t' ht h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨_, ⟨f, hf, _⟩, _⟩
    · exact h
    · exact absurd hf (ht f)
  rcases Relation.ReflTransGen.total_of_right_unique U (walk hH hs ht h1 h) (walk hH hs ht' h2 h') with g | g
  · exact stop ht g
  · exact (stop ht' g).symm

/-! ### Links of parts of a stack -/

theorem facing_of_link {T : Stack α} {e f : End α} (h : s(e, f) ∈ links T) : Facing T e f := by
  obtain ⟨a, b, h1, h2⟩ := h
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact h2.symm

theorem links_left {A : Stack α} (B : Stack α) {l} (h : l ∈ links A) : l ∈ links (A ++ B) := by
  obtain ⟨e, f, rfl, U, a, b, V, rfl, h2⟩ := h
  exact ⟨e, f, rfl, U, a, b, V ++ B, by simp, h2⟩
theorem links_right (A : Stack α) {B : Stack α} {l} (h : l ∈ links B) : l ∈ links (A ++ B) := by
  obtain ⟨e, f, rfl, U, a, b, V, rfl, h2⟩ := h
  exact ⟨e, f, rfl, A ++ U, a, b, V, by simp, h2⟩

theorem links_turned {A : Stack α} {l} (h : l ∈ links A) : l ∈ links (rv A) := by
  obtain ⟨e, f, rfl, U, a, b, V, rfl, h2⟩ := h
  refine ⟨e, f, rfl, rv V, lower b, lower a, rv U, by simp [rv, lower], ?_⟩
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨by simp [lower, upper], rfl⟩
  · exact Or.inl ⟨by simp [lower, upper], rfl⟩

theorem links_split {A B : Stack α} {l} (h : l ∈ links (A ++ B)) :
    l ∈ links A ∨ l ∈ links B ∨ ∃ A' x y B', A = A' ++ [x] ∧ B = y :: B' ∧ l = s(lower x, y) := by
  obtain ⟨e, f, rfl, U, a, b, V, h1, h2⟩ := h
  rcases List.append_eq_append_iff.1 h1 with ⟨M, rfl, h4⟩ | ⟨M, rfl, h4⟩
  · exact Or.inr (Or.inl ⟨e, f, rfl, M, a, b, V, h4, h2⟩)
  · rcases M with _ | ⟨m, _ | ⟨m', M⟩⟩
    · exact Or.inr (Or.inl ⟨e, f, rfl, [], a, b, V, by simpa using h4.symm, h2⟩)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine Or.inr (Or.inr ⟨U, a, b, V, rfl, rfl, ?_⟩)
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · simp only [List.cons_append, List.cons.injEq] at h4
      obtain ⟨rfl, rfl, rfl⟩ := h4
      exact Or.inl ⟨e, f, rfl, U, a, b, M, rfl, h2⟩

theorem links_mem_stack {T : Stack α} {e f : End α} (h : s(e, f) ∈ links T) : e.1 ∈ T.map Prod.fst := by
  obtain ⟨A, x, y, B, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := facing_of_link h <;> simp [lower, upper]

theorem links_ne {T : Stack α} (hT : (T.map Prod.fst).Nodup) (e : End α) : s(e, e) ∉ links T := by
  intro h
  obtain ⟨A, x, y, B, rfl, h0⟩ := facing_of_link h
  have h1 : x.1 = y.1 := by
    rcases h0 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact fst_eq (h.trans h'.symm)
  simp [h1, List.nodup_append] at hT

/-- the top end of a stack touches nothing -/
theorem head_free {p : End α} {X : Stack α} (hT : ((p :: X).map Prod.fst).Nodup) (f : End α) :
    s(p, f) ∉ links (p :: X) := by
  intro h
  rw [List.map_cons, List.nodup_cons] at hT
  obtain ⟨A, x, y, B, h1, h0⟩ := facing_of_link h
  cases A with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases h0 with ⟨h, -⟩ | ⟨-, h⟩
    · exact lower_ne _ h
    · exact hT.1 (by simp [← h, upper])
  | cons a A =>
    simp only [List.cons_append, List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    apply hT.1
    rcases h0 with ⟨h, -⟩ | ⟨-, h⟩ <;> simp [← h, lower, upper]

theorem map_rv (A : Stack α) : ((rv A).map Prod.fst).Perm (A.map Prod.fst) := by
  have e : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
    simp [rv, List.map_reverse, Function.comp_def]
  rw [e]; exact List.reverse_perm _

theorem matching_of_realizes {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G) :
    IsMatching G :=
  ⟨fun _ _ _ h h' => links_unique hT.1 (hG h) (hG h'), fun e h => links_ne hT.1 e (hG h)⟩

/-! ### Taking a block out of a stack -/

/-- go up from the part `X` of one piece as long as there are links -/
theorem climb {H : Links α} (a : α) (P : Stack α) : ∀ (q : End α) (X : Stack α),
    (∀ p ∈ q :: X, SamePiece H a p.1) →
    ∃ P' Z, P = P' ++ Z ∧ (∀ p ∈ Z ++ q :: X, SamePiece H a p.1) ∧
      ∀ l ∈ H, l ∈ links (P ++ q :: X) → l ∈ links P' ∨ l ∈ links (Z ++ q :: X) := by
  induction P using List.reverseRecOn with
  | nil => exact fun q X h => ⟨[], [], rfl, h, fun l _ hl => Or.inr hl⟩
  | append_singleton P p ih =>
    intro q X h
    by_cases hp : s(lower p, q) ∈ H
    · obtain ⟨P', Z, rfl, h2, h3⟩ := ih p (q :: X) (by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact (h q (by simp)).trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, _, hp⟩))
        · exact h z hz)
      exact ⟨P', Z ++ [p], by simp, by simpa using h2, by simpa using h3⟩
    · refine ⟨P ++ [p], [], by simp, h, fun l hl hl' => ?_⟩
      rcases links_split hl' with h1 | h1 | ⟨A', x, y, B', h1, h2, rfl⟩
      · exact Or.inl h1
      · exact Or.inr h1
      · have h3 : p = x := by simpa using (List.append_inj' h1 rfl).2
        simp only [List.cons.injEq] at h2
        rw [h3, h2.1] at hp; exact absurd hl hp

/-- the block with the free end `s` can be taken out, with `s` at its lower end -/
theorem extract {H : Links α} {U : Stack α} {s : End α} (hs : Free H s) (hm : s.1 ∈ U.map Prod.fst) :
    ∃ U' X x, lower x = s ∧ ((U' ++ (X ++ [x])).map Prod.fst).Perm (U.map Prod.fst) ∧
      (∀ l ∈ H, l ∈ links U → l ∈ links U' ∨ l ∈ links (X ++ [x])) ∧
      ∀ p ∈ X ++ [x], SamePiece H s.1 p.1 := by
  obtain ⟨P, x, Q, hx, h1, h2⟩ : ∃ P x Q, lower x = s ∧
      ((P ++ x :: Q).map Prod.fst).Perm (U.map Prod.fst) ∧ ∀ l ∈ links U, l ∈ links (P ++ x :: Q) := by
    obtain ⟨x, hx, hxs⟩ := List.mem_map.1 hm
    obtain ⟨P, Q, rfl⟩ := List.append_of_mem hx
    rcases eq_or_lower_end hxs with rfl | rfl
    · have e : rv (P ++ x :: Q) = rv Q ++ lower x :: rv P := by simp [rv, lower]
      refine ⟨rv Q, lower x, rv P, lower_lower_end _, ?_, fun l hl => ?_⟩
      · rw [← e]; exact map_rv _
      · rw [← e]; exact links_turned hl
    · exact ⟨P, _, Q, lower_lower_end _, .refl _, fun _ h => h⟩
  obtain ⟨P', Z, rfl, h3, h4⟩ := climb (H := H) s.1 P x [] (by
    intro p hp
    rw [List.mem_singleton.1 hp, ← hx]; exact .refl _)
  refine ⟨P' ++ Q, Z, x, hx, .trans ?_ h1, fun l hl hl' => ?_, h3⟩
  · have : ((P' ++ Q) ++ (Z ++ [x])).Perm ((P' ++ Z) ++ x :: Q) := by
      have e : (P' ++ Z) ++ x :: Q = P' ++ ((Z ++ [x]) ++ Q) := by simp
      rw [e, List.append_assoc]
      exact List.perm_append_comm.append_left _
    exact this.map _
  · have h5 := h2 l hl'
    have e : (P' ++ Z) ++ x :: Q = ((P' ++ Z) ++ [x]) ++ Q := by simp
    rw [e] at h5
    rcases links_split h5 with h6 | h6 | ⟨A', x', y, B', h6, -, rfl⟩
    · exact (h4 l hl h6).imp_left (links_left Q)
    · exact Or.inl (links_right P' h6)
    · have : x = x' := by simpa using (List.append_inj' h6 rfl).2
      rw [← this, hx] at hl; exact absurd hl (hs y)

/-! ### The touching pairs of a stack, and runs -/

/-- the pairs of ends that touch, from the top -/
def adj : Stack α → List (End α × End α)
  | [] => []
  | [_] => []
  | x :: y :: B => (lower x, y) :: adj (y :: B)

theorem adj_append (A : Stack α) (x y : End α) (B : Stack α) :
    adj (A ++ x :: y :: B) = adj (A ++ [x]) ++ (lower x, y) :: adj (y :: B) := by
  induction A with
  | nil => rfl
  | cons a A ih => cases A with
    | nil => rfl
    | cons b A => simpa [adj] using ih

theorem adj_rv (A : Stack α) : adj (rv A) = ((adj A).map Prod.swap).reverse := by
  induction A with
  | nil => rfl
  | cons x A ih => cases A with
    | nil => rfl
    | cons y A =>
      have e : rv (x :: y :: A) = rv A ++ lower y :: lower x :: [] := by simp [rv, lower]
      have e' : rv (y :: A) = rv A ++ [lower y] := by simp [rv, lower]
      rw [e, adj_append, ← e', ih]
      simp [adj, lower]

theorem adj_split {T : Stack α} {P Q : List (End α × End α)} {e f : End α}
    (h : adj T = P ++ (e, f) :: Q) :
    ∃ A x B, T = A ++ x :: f :: B ∧ lower x = e ∧ adj (A ++ [x]) = P ∧ adj (f :: B) = Q := by
  induction P generalizing T with
  | nil =>
    match T, h with
    | x :: y :: B, h =>
      simp only [adj, List.nil_append, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, rfl⟩, h2⟩ := h
      exact ⟨[], x, B, rfl, h1, rfl, h2⟩
  | cons p P ih =>
    match T, h with
    | z :: y :: B, h =>
      simp only [adj, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨A, x, B', h3, h4, h5, h6⟩ := ih h2
      refine ⟨z :: A, x, B', by rw [h3]; rfl, h4, ?_, h6⟩
      cases A with
      | nil => simp at h3; simp [adj, ← h5, ← h1, h3.1]
      | cons a A => simp at h3; simp [adj, ← h5, ← h1, h3.1]

variable {ι : Type}

/-- the ends at a cut, the upper one first, if `φ` names the ends of the cuts -/
def pair (φ : Slot ι → End α) (x : Cut ι) : End α × End α := (φ (upper x), φ (lower x))
def row (φ : Slot ι → End α) (vs : List ι) : Row α := vs.map fun t => (φ (t, false), φ (t, true))

theorem pair_rv (φ : Slot ι → End α) (A : List (Cut ι)) :
    (rv A).map (pair φ) = ((A.map (pair φ)).map Prod.swap).reverse := by
  simp [rv, List.map_reverse, Function.comp_def, pair, upper, lower]

/-- a run on the order of the cuts is a run on every stack that has the cuts in this order -/
theorem run_lift (φ : Slot ι → End α) {vs : List ι} {L : List (Cut ι)} (h : Run vs L) :
    ∀ T : Stack α, (L.map (pair φ)).Sublist (adj T) → ∃ T', RunS (row φ vs) T T' := by
  induction h with
  | nil => exact fun T _ => ⟨T, .nil T⟩
  | @cons t vs A B _ ih =>
    intro T hT
    rw [List.map_append, List.map_cons, List.append_sublist_iff] at hT
    obtain ⟨P, Q, h1, h2, h3⟩ := hT
    obtain ⟨Q1, Q2, rfl, h4, h5⟩ := List.cons_sublist_iff.1 h3
    obtain ⟨Q3, Q4, rfl⟩ := List.append_of_mem h4
    have h6 : adj T = (P ++ Q3) ++ (φ (t, true), φ (t, false)) :: (Q4 ++ Q2) := by
      rw [h1]; simp [pair, upper, lower]
    obtain ⟨A', x, B', rfl, h7, h8, h9⟩ := adj_split h6
    obtain ⟨T', h10⟩ := ih (rv (A' ++ [x]) ++ φ (t, false) :: B') (by
      have e : rv (A' ++ [x]) = lower x :: rv A' := by simp [rv, lower]
      have h11 : (adj (rv (A' ++ [x])) ++ adj (φ (t, false) :: B')).Sublist
          (adj (rv (A' ++ [x]) ++ φ (t, false) :: B')) := by
        rcases List.eq_nil_or_concat (rv (A' ++ [x])) with h | ⟨C, c, h⟩
        · rw [e] at h; simp at h
        · rw [h, List.concat_eq_append]
          have := adj_append C c (φ (t, false)) B'
          rw [List.append_assoc, List.singleton_append, this]
          exact (List.sublist_cons_self _ _).append_left _
      refine .trans ?_ h11
      rw [List.map_append, pair_rv, adj_rv, h8, h9]
      exact (((h2.trans (List.sublist_append_left _ _)).map _).reverse).append
        (h5.trans (List.sublist_append_right _ _)))
    refine ⟨T', ?_⟩
    have := RunS.cons A' B' x _ h10
    rwa [h7] at this

theorem run_perm {vs : List ι} {L : List (Cut ι)} (h : Run vs L) : (L.map Prod.fst).Perm vs := by
  induction h with
  | nil => exact .refl _
  | @cons t vs A B _ ih =>
    rw [List.map_append, List.map_cons]
    refine List.perm_middle.trans (.cons t (.trans ?_ ih))
    rw [List.map_append]
    have e : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
      simp [rv, List.map_reverse, Function.comp_def]
    rw [e]
    exact (List.reverse_perm _).symm.append_right _

/-! ### Building the stack -/

theorem split_unique {β : Type} {A A' B B' : List (Cut β)} {c c' : Cut β}
    (hn : ((A ++ c :: B).map Prod.fst).Nodup) (h : A ++ c :: B = A' ++ c' :: B') (hc : c'.1 = c.1) :
    A = A' ∧ c = c' ∧ B = B' := by
  rw [List.map_append, List.map_cons, List.nodup_append] at hn
  obtain ⟨-, h2, h3⟩ := hn
  rw [List.nodup_cons] at h2
  rcases List.append_eq_append_iff.1 h with ⟨M, rfl, h4⟩ | ⟨M, rfl, h4⟩
  · cases M with
    | nil => simp at h4; simp [h4]
    | cons m M =>
      simp only [List.cons_append, List.cons.injEq] at h4
      exact absurd (by rw [h4.2, ← hc]; simp) h2.1
  · cases M with
    | nil => simp at h4; simp [h4]
    | cons m M =>
      simp only [List.cons_append, List.cons.injEq] at h4
      exact absurd hc (h3 _ (by rw [h4.1]; simp) _ (by simp))

/-- the slot above a cut can only face the slot below the cut above it, and the slot below it faces nothing
above -/
theorem facing_above {L1 L2 : List (Cut ι)} {c : Cut ι} (hn : ((L1 ++ c :: L2).map Prod.fst).Nodup)
    {z : Slot ι} (hz : z.1 ∈ L1.map Prod.fst) :
    ¬ Facing (L1 ++ c :: L2) (lower c) z ∧
      (Facing (L1 ++ c :: L2) (upper c) z → ∃ M c', L1 = M ++ [c'] ∧ z = lower c') := by
  constructor
  · rintro ⟨A, x, y, B, h1, ⟨h2, rfl⟩ | ⟨rfl, h2⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := split_unique hn h1 (fst_eq h2)
      simp only [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ hz _ (by simp [upper]) rfl
    · obtain ⟨-, rfl, -⟩ := split_unique (A' := A ++ [x]) hn (h1.trans (by simp : _ = (A ++ [x]) ++ y :: B)) (fst_eq h2)
      have := congrArg Prod.snd h2; simp [upper, lower] at this
  · rintro ⟨A, x, y, B, h1, ⟨h2, rfl⟩ | ⟨rfl, h2⟩⟩
    · obtain ⟨-, rfl, -⟩ := split_unique hn h1 (fst_eq h2)
      have := congrArg Prod.snd h2; simp [upper, lower] at this
    · obtain ⟨rfl, -, -⟩ := split_unique (A' := A ++ [x]) hn (h1.trans (by simp : _ = (A ++ [x]) ++ y :: B)) (fst_eq h2)
      exact ⟨A, x, rfl, rfl⟩

/-- The pieces of `H` can be put in an order in which the cuts lie as in `L`. The lower part `V` is built from
below; `U` holds the pieces that are not used yet. -/
theorem build {H : Links α} (hM : IsMatching H) {T : Stack α} (hT : (T.map Prod.fst).Nodup)
    (hH : Realizes T H) (φ : Slot ι → End α) (hi : Function.Injective φ) (hfr : ∀ z, Free H (φ z))
    (hm : ∀ z, (φ z).1 ∈ T.map Prod.fst)
    (hself : ∀ c : Cut ι, ¬ SamePiece H (φ (lower c)).1 (φ (upper c)).1)
    (L : List (Cut ι)) (hn : (L.map Prod.fst).Nodup)
    (hf : ∀ x y : Slot ι, x.1 ≠ y.1 → SamePiece H (φ x).1 (φ y).1 → Facing L x y) (L2 : List (Cut ι)) :
    ∀ L1, L = L1 ++ L2 → ∃ U V : Stack α, ((U ++ V).map Prod.fst).Perm (T.map Prod.fst) ∧
      (∀ l ∈ H, l ∈ links U ∨ l ∈ links V) ∧ (L2.map (pair φ)).Sublist (adj V) ∧
      ∀ z : Slot ι, z.1 ∈ L1.map Prod.fst → (φ z).1 ∈ U.map Prod.fst ∨
        ∃ M c V', L1 = M ++ [c] ∧ z = lower c ∧ V = φ z :: V' := by
  induction L2 with
  | nil =>
    exact fun L1 _ => ⟨T, [], by simp, fun l hl => Or.inl (hH hl), by simp, fun z _ => Or.inl (hm z)⟩
  | cons c L2 ih =>
    intro L1 hL
    subst hL
    obtain ⟨U, V, a1, a2, a3, a4⟩ := ih (L1 ++ [c]) (by simp)
    have hcL : c.1 ∉ L1.map Prod.fst := by
      intro h
      simp only [List.map_append, List.nodup_append] at hn
      exact hn.2.2 _ h _ (by simp) rfl
    -- first the lower slot of `c` is brought to the top of `V`
    obtain ⟨U1, V1, b1, b2, b3, b4⟩ : ∃ U1 V1 : Stack α,
        ((U1 ++ φ (lower c) :: V1).map Prod.fst).Perm (T.map Prod.fst) ∧
        (∀ l ∈ H, l ∈ links U1 ∨ l ∈ links (φ (lower c) :: V1)) ∧
        (L2.map (pair φ)).Sublist (adj (φ (lower c) :: V1)) ∧
        ∀ z : Slot ι, (z = upper c ∨ z.1 ∈ L1.map Prod.fst) → (φ z).1 ∈ U1.map Prod.fst := by
      have a5 : ∀ z : Slot ι, (z = upper c ∨ z.1 ∈ L1.map Prod.fst) → (φ z).1 ∈ U.map Prod.fst := by
        intro z hz
        rcases a4 z (by rcases hz with rfl | hz <;> simp_all [upper]) with h | ⟨M, c', V', h1, rfl, -⟩
        · exact h
        · have : c = c' := by simpa using (List.append_inj' h1 rfl).2
          subst this
          rcases hz with h | h
          · have := congrArg Prod.snd h; simp [upper, lower] at this
          · exact absurd h hcL
      rcases a4 (lower c) (by simp [lower]) with h | ⟨M, c', V', -, -, rfl⟩
      · obtain ⟨U', X, x, c1, c2, c3, c4⟩ := extract (hfr (lower c)) h
        have e : rv (X ++ [x]) = φ (lower c) :: rv X := by rw [← c1]; simp [rv, lower]
        refine ⟨U', rv X ++ V, ?_, fun l hl => ?_, ?_, fun z hz => ?_⟩
        · refine .trans ?_ a1
          rw [← List.cons_append, ← e, ← List.append_assoc, List.map_append, List.map_append,
            List.map_append]
          refine List.Perm.append_right _ (.trans ?_ c2)
          rw [List.map_append]
          exact (map_rv _).append_left _
        · rw [← List.cons_append, ← e]
          rcases a2 l hl with h1 | h1
          · exact (c3 l hl h1).imp id fun h => links_left _ (links_turned h)
          · exact Or.inr (links_right _ h1)
        · refine a3.trans ?_
          rw [← List.cons_append]
          cases V with
          | nil => simp [adj]
          | cons v V =>
            rcases List.eq_nil_or_concat (φ (lower c) :: rv X) with h | ⟨C, d, h⟩
            · simp at h
            · rw [h, List.concat_eq_append, List.append_assoc, List.singleton_append, adj_append]
              exact (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)
        · have h1 := c2.symm.subset (a5 z hz)
          rw [List.map_append, List.mem_append] at h1
          refine h1.resolve_right fun h1 => ?_
          obtain ⟨p, hp, hp'⟩ := List.mem_map.1 h1
          have h2 := c4 p hp
          rw [hp'] at h2
          rcases hz with rfl | hz
          · exact hself c h2
          · refine (facing_above hn hz).1 (hf _ _ ?_ h2)
            rintro h; exact hcL (by rw [show c.1 = z.1 from h]; exact hz)
      · exact ⟨U, V', a1, a2, a3, a5⟩
    -- then the block that ends at the upper slot of `c` is put on it
    obtain ⟨U', X, x, c1, c2, c3, c4⟩ := extract (hfr (upper c)) (b4 _ (Or.inl rfl))
    have hp : ((U' ++ ((X ++ [x]) ++ φ (lower c) :: V1)).map Prod.fst).Perm (T.map Prod.fst) := by
      refine .trans ?_ b1
      rw [← List.append_assoc, List.map_append, List.map_append (l₁ := U1)]
      exact c2.append_right _
    have hl : ∀ l ∈ H, l ∈ links U' ∨ l ∈ links ((X ++ [x]) ++ φ (lower c) :: V1) := by
      intro l hl
      rcases b2 l hl with h | h
      · exact (c3 l hl h).imp id (links_left _)
      · exact Or.inr (links_right _ h)
    refine ⟨U', _, hp, hl, ?_, fun z hz => ?_⟩
    · have e : (X ++ [x]) ++ φ (lower c) :: V1 = X ++ x :: φ (lower c) :: V1 := by simp
      rw [e, adj_append, List.map_cons, c1]
      exact (b3.cons_cons _).trans (List.sublist_append_right _ _)
    · have h1 := c2.symm.subset (b4 z (Or.inr hz))
      rw [List.map_append, List.mem_append] at h1
      refine h1.imp id fun h1 => ?_
      obtain ⟨p, hp1, hp'⟩ := List.mem_map.1 h1
      have h2 := c4 p hp1
      rw [hp'] at h2
      have hzc : (upper c).1 ≠ z.1 := fun h => hcL (by rw [show c.1 = z.1 from h]; exact hz)
      obtain ⟨M, c', rfl, rfl⟩ := (facing_above hn hz).2 (hf _ _ hzc h2)
      -- the top of the block is its other free end
      obtain ⟨t, X', hX⟩ : ∃ t X', X ++ [x] = t :: X' := by cases X <;> simp
      refine ⟨M, c', X' ++ φ (lower c) :: V1, rfl, rfl, ?_⟩
      rw [hX] at hp hl c4 ⊢
      have hN := hp.nodup_iff.2 hT
      have ht : Free H t := by
        intro f h
        rcases hl _ h with h | h
        · have := links_mem_stack h
          rw [List.map_append, List.nodup_append] at hN
          exact hN.2.2 _ this _ (by simp) rfl
        · rw [List.map_append, List.nodup_append] at hN
          exact head_free hN.2.1 f h
      have hne : φ (upper c) ≠ t := by
        intro h
        cases X with
        | nil => simp at hX; exact lower_ne x (c1.trans (h.trans hX.1.symm))
        | cons a X =>
          simp only [List.cons_append, List.cons.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          have : a.1 = x.1 := (congrArg Prod.fst (c1.trans h)).symm
          simp [List.nodup_append, this] at hN
      rw [free_unique hM (hfr (upper c)) ht (hfr _) hne
        (fun h => hzc (congrArg Prod.fst (hi h))) (c4 t (by simp)) h2]
      rfl

theorem slot_link (φ : Slot ι → End α) {vs : List ι} (hv : ∀ i, i ∈ vs) (i : ι) (b : Bool) :
    s(φ (i, b), φ (i, !b)) = cut (φ (i, false), φ (i, true)) ∧
      s(φ (i, b), φ (i, !b)) ∈ cuts (row φ vs) := by
  have h : s(φ (i, b), φ (i, !b)) = cut (φ (i, false), φ (i, true)) := by
    cases b
    · rfl
    · exact Sym2.eq_swap
  exact ⟨h, _, List.mem_map.2 ⟨i, hv i, rfl⟩, h⟩

/-- different slots are different ends -/
theorem slots_injective {G : Links α} (hM : IsMatching G) (φ : Slot ι → End α) {vs : List ι}
    (hv : ∀ i, i ∈ vs) (hc : cuts (row φ vs) ⊆ G) (hn : ((row φ vs).map cut).Nodup) :
    Function.Injective φ := by
  have hcut := fun i b => (slot_link φ hv i b).1
  have hcu := fun i b => (slot_link φ hv i b).2
  rw [row, List.map_map] at hn
  rintro ⟨i, b⟩ ⟨j, d⟩ h
  have h1 := hc (hcu i b)
  have h2 := hc (hcu j d)
  rw [← h] at h2
  have h3 := hM.1 _ _ _ h1 h2
  obtain rfl : i = j := by
    refine List.inj_on_of_nodup_map hn (hv i) (hv j) ?_
    show cut _ = cut _
    rw [← hcut i b, ← hcut j d, h3, h]
  have : b = d := by
    by_contra hbd
    obtain rfl : d = !b := by cases b <;> cases d <;> simp_all
    rw [← h] at h1; exact hM.2 _ h1
  rw [this]

/-- `works_of_arrangement` for a row given by a list of names of its cuts and by the ends `φ` at them -/
theorem works_named {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G) (φ : Slot ι → End α)
    {vs : List ι} (hv : ∀ i, i ∈ vs) (hc : cuts (row φ vs) ⊆ G) (hn : ((row φ vs).map cut).Nodup)
    (L : List (Cut ι)) (hL : Run vs L)
    (hf : ∀ x y : Slot ι, x.1 ≠ y.1 → SamePiece (G \ cuts (row φ vs)) (φ x).1 (φ y).1 → Facing L x y) :
    Works G (row φ vs) := by
  have hM := matching_of_realizes hT hG
  have hcut := fun i b => (slot_link φ hv i b).1
  have hcu := fun i b => (slot_link φ hv i b).2
  have hi := slots_injective hM φ hv hc hn
  rw [row, List.map_map] at hn
  refine ⟨hc, ?_⟩
  have hH : Realizes T (G \ cuts (row φ vs)) := fun l h => hG h.1
  have hfr : ∀ z, Free (G \ cuts (row φ vs)) (φ z) := by
    rintro ⟨i, b⟩ f ⟨h1, h2⟩
    exact h2 (by rw [hM.1 _ _ _ h1 (hc (hcu i b))]; exact hcu i b)
  have hself : ∀ c : Cut ι, ¬ SamePiece (G \ cuts (row φ vs)) (φ (lower c)).1 (φ (upper c)).1 := by
    rintro ⟨i, b⟩ h
    -- the cut separates the stack
    have h1 := hG (hc (hcu i b))
    obtain ⟨A, x, y, B, rfl, h2⟩ := facing_of_link h1
    have h3 : SamePiece (G \ cuts (row φ vs)) x.1 y.1 := by
      rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
      · have := h.symm; rw [upper, lower, ← h2, ← h4] at this; exact this
      · rw [upper, lower, ← h2, ← h4] at h; exact h
    have hxy : s(lower x, y) = s(φ (i, b), φ (i, !b)) := by
      rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
      · rw [← h2, ← h4]; rfl
      · rw [← h2, ← h4]; exact Sym2.eq_swap
    have hN := hT.1
    have e : A ++ x :: y :: B = (A ++ [x]) ++ y :: B := by simp
    rw [e, List.map_append, List.nodup_append] at hN
    have h5 := SamePiece.const (fun a => a ∈ (A ++ [x]).map Prod.fst) (fun e' f hef => by
      have h6 := hH hef
      rw [e] at h6
      have h6' : s(f, e') ∈ links ((A ++ [x]) ++ y :: B) := by rwa [Sym2.eq_swap]
      rcases links_split h6 with h7 | h7 | ⟨A', x', y', B', h7, h8, h9⟩
      · exact propext ⟨fun _ => links_mem_stack (by rwa [Sym2.eq_swap]), fun _ => links_mem_stack h7⟩
      · refine propext ⟨fun h => absurd rfl (hN.2.2 _ h _ (links_mem_stack h7)),
          fun h => absurd rfl (hN.2.2 _ h _ (links_mem_stack (by rwa [Sym2.eq_swap])))⟩
      · have g1 : x = x' := by simpa using (List.append_inj' h7 rfl).2
        simp only [List.cons.injEq] at h8
        rw [h9, ← g1, ← h8.1, hxy] at hef
        exact absurd (hcu i b) hef.2) h3
    have h6 := h5.mp (by simp)
    exact hN.2.2 _ h6 _ (by simp) rfl
  have hnv : vs.Nodup := hn.of_map _
  obtain ⟨U, V, b1, b2, b3, -⟩ := build ⟨fun e f g h h' => hM.1 e f g h.1 h'.1, fun e h => hM.2 e h.1⟩
    hT.1 hH φ hi hfr (fun z => hT.2 _) hself L ((run_perm hL).nodup_iff.2 hnv) hf L [] rfl
  have b4 : (adj V).Sublist (adj (U ++ V)) := by
    cases V with
    | nil => simp [adj]
    | cons v V =>
      rcases List.eq_nil_or_concat U with rfl | ⟨C, d, rfl⟩
      · exact .refl _
      · rw [List.concat_eq_append, List.append_assoc, List.singleton_append, adj_append]
        exact (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)
  obtain ⟨T', hT'⟩ := run_lift φ hL (U ++ V) (b3.trans b4)
  refine ⟨U ++ V, T', ⟨b1.nodup_iff.2 hT.1, fun a => b1.symm.subset (hT.2 a)⟩, fun l hl => ?_, hT'⟩
  by_cases hlc : l ∈ cuts (row φ vs)
  · obtain ⟨v, hv', rfl⟩ := hlc
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv'
    obtain ⟨⟨j, b⟩, hj, hji⟩ := List.mem_map.1 ((run_perm hL).symm.subset (hv i))
    simp only at hji; subst hji
    obtain ⟨P, Q, h⟩ := List.append_of_mem ((b3.trans b4).subset (List.mem_map_of_mem hj))
    obtain ⟨A, x, B, h1, h2, -⟩ := adj_split (e := φ (upper (j, b))) (f := φ (lower (j, b))) h
    rw [h1, ← hcut j b]
    exact ⟨_, _, rfl, A, x, _, B, rfl, Or.inl ⟨h2, rfl⟩⟩
  · rcases b2 l ⟨hl, hlc⟩ with h | h
    · exact links_left _ h
    · exact links_right _ h

/-- the end of cut `i` named `x`: `true` for the output -/
def slot (r : Row α) (x : Fin r.length × Bool) : End α := if x.2 then (r[x.1]).2 else (r[x.1]).1

theorem row_slot (r : Row α) : row (slot r) (List.finRange r.length) = r := by
  apply List.ext_getElem <;> simp [row, slot]

/-- **A row works if its cuts can be ordered well.** `L` is an order of the cuts for which the run is right,
and two ends of different cuts on one uncut piece face each other in `L`. -/
theorem works_of_arrangement [DecidableEq α] {G : Links α} {r : Row α} {T : Stack α} (hT : Full T)
    (hG : Realizes T G) (hc : cuts r ⊆ G) (hn : (r.map cut).Nodup) (L : List (Cut (Fin r.length)))
    (hL : Run (List.finRange r.length) L)
    (hf : ∀ x y : Fin r.length × Bool, x.1 ≠ y.1 →
      SamePiece (G \ cuts r) (slot r x).1 (slot r y).1 → Facing L x y) : Works G r := by
  have := works_named hT hG (slot r) (vs := List.finRange r.length) (fun i => List.mem_finRange i)
  rw [row_slot] at this
  exact this hc hn L hL hf

/-! ### Directions -/

theorem cuts_back (r : Row α) : cuts (back r) = cuts r := by
  ext l
  simp only [cuts, back, List.mem_reverse, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, Sym2.eq_swap⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, Sym2.eq_swap⟩

theorem mem_contacts_iff {r : Row α} {l} :
    l ∈ contacts r ↔ ∃ A v v' B, r = A ++ v :: v' :: B ∧ l = s(v.2, v'.1) := by
  constructor
  · intro h
    induction r with
    | nil => simp [contacts] at h
    | cons a r ih => cases r with
      | nil => simp [contacts] at h
      | cons b r =>
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨[], a, b, r, rfl, rfl⟩
        · obtain ⟨A, v, v', B, h1, h2⟩ := ih h
          exact ⟨a :: A, v, v', B, by rw [h1]; rfl, h2⟩
  · rintro ⟨A, v, v', B, rfl, rfl⟩
    induction A with
    | nil => simp [contacts]
    | cons a A ih => cases A with
      | nil => exact List.mem_cons_of_mem _ ih
      | cons b A => exact List.mem_cons_of_mem _ ih

theorem mem_contacts_back (r : Row α) (l) : l ∈ contacts (back r) ↔ l ∈ contacts r := by
  have key : ∀ r : Row α, l ∈ contacts r → l ∈ contacts (back r) := by
    intro r h
    obtain ⟨A, v, v', B, rfl, rfl⟩ := mem_contacts_iff.1 h
    exact mem_contacts_iff.2 ⟨back B, v'.swap, v.swap, back A, by simp [back], Sym2.eq_swap⟩
  refine ⟨fun h => ?_, key r⟩
  have := key _ h
  simpa [back, List.map_reverse, Function.comp_def] using this

/-- **A row with at most one link works in some direction**, unless the row itself is to make this link. -/
theorem works_direction [DecidableEq α] (r : Row α) (hr : r ≠ []) (s t : End α)
    (hc : s(s, t) ∉ contacts r) :
    ∃ r', (r' = r ∨ r' = back r) ∧ ∀ (G : Links α) (T : Stack α), Full T → Realizes T G → cuts r ⊆ G →
      (r.map cut).Nodup → OneLink (G \ cuts r) r s t → Works G r' := by
  have _ := hr
  -- what the hypothesis says about the slots
  have one : ∀ (G : Links α), (r.map cut).Nodup → OneLink (G \ cuts r) r s t →
      ∀ x y : Fin r.length × Bool, x.1 ≠ y.1 → SamePiece (G \ cuts r) (slot r x).1 (slot r y).1 →
        s(slot r x, slot r y) = s(s, t) := by
    intro G hn ho x y hxy h
    refine ho r[x.1] (List.getElem_mem _) r[y.1] (List.getElem_mem _) (fun e => hxy ?_) _ _ ?_ ?_ h
    · exact Fin.ext ((hn.of_map _).getElem_inj_iff.1 e)
    · rw [slot]; split <;> simp
    · rw [slot]; split <;> simp
  by_cases hx : ∃ x y : Fin r.length × Bool, x.1 ≠ y.1 ∧ slot r x = s ∧ slot r y = t
  · obtain ⟨x, y, hxy, rfl, rfl⟩ := hx
    have hcon : ¬ IsContact (List.finRange r.length) x y := by
      rintro ⟨A, u, v, B, h1, h2⟩
      have h3 := row_slot r
      rw [h1, row, List.map_append, List.map_cons, List.map_cons] at h3
      refine hc (mem_contacts_iff.2 ⟨_, _, _, _, h3.symm, ?_⟩)
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    -- the link in an order `L` with `x` and `y` facing
    have fin : ∀ (G : Links α) (T : Stack α), Full T → Realizes T G → cuts r ⊆ G → (r.map cut).Nodup →
        OneLink (G \ cuts r) r (slot r x) (slot r y) → ∀ x' y' : Fin r.length × Bool, x'.1 ≠ y'.1 →
        SamePiece (G \ cuts r) (slot r x').1 (slot r y').1 → (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x) := by
      intro G T hT hG hcu hn ho x' y' h1 h2
      have hi : Function.Injective (slot r) := by
        have := slots_injective (matching_of_realizes hT hG) (slot r) (vs := List.finRange r.length)
          fun i => List.mem_finRange i
        rw [row_slot] at this
        exact this hcu hn
      rcases Sym2.eq_iff.1 (one G hn ho x' y' h1 h2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨hi h3, hi h4⟩
      · exact Or.inr ⟨hi h3, hi h4⟩
    rcases row_works _ x y (List.mem_finRange _) (List.mem_finRange _) hxy hcon with
      ⟨L, h1, h2⟩ | ⟨L, h1, h2⟩
    · refine ⟨r, Or.inl rfl, fun G T hT hG hcu hn ho => works_of_arrangement hT hG hcu hn L h1 ?_⟩
      intro x' y' h3 h4
      rcases fin G T hT hG hcu hn ho x' y' h3 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2
      · exact h2.symm
    · refine ⟨back r, Or.inr rfl, fun G T hT hG hcu hn ho => ?_⟩
      have e : row (fun z => slot r (sw z)) (List.finRange r.length).reverse = back r := by
        conv_rhs => rw [← row_slot r]
        simp [row, back, sw, Function.comp_def]
      have hb : ((back r).map cut).Nodup := by
        have : (back r).map cut = (r.map cut).reverse := by
          simp only [back, List.map_reverse, List.map_map]
          congr 1
          exact List.map_congr_left fun v _ => Sym2.eq_swap
        rw [this]; exact List.nodup_reverse.2 hn
      have := works_named hT hG (fun z => slot r (sw z)) (vs := (List.finRange r.length).reverse)
        (fun i => by simp)
      rw [e, cuts_back] at this
      refine this hcu hb L h1 fun x' y' h3 h4 => ?_
      have sws : ∀ z z' : Fin r.length × Bool, sw z = z' → z = sw z' := by
        rintro z _ rfl; simp [sw]
      rcases fin G T hT hG hcu hn ho (sw x') (sw y') h3 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [sws _ _ h5, sws _ _ h6]; exact h2
      · rw [sws _ _ h5, sws _ _ h6]; exact h2.symm
  · refine ⟨r, Or.inl rfl, fun G T hT hG hcu hn ho =>
      works_of_arrangement hT hG hcu hn _ (run_ups _) fun x y h1 h2 => absurd ?_ hx⟩
    rcases Sym2.eq_iff.1 (one G hn ho x y h1 h2) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨x, y, h1, h3, h4⟩
    · exact ⟨y, x, h1.symm, h4, h3⟩

/-! ### Lists of rows -/

theorem after_append {G : Links α} {rs₁ rs₂ : List (Row α)} {r : Row α}
    (h : Proper G (rs₁ ++ r :: rs₂)) : perform (afterRows G rs₁) r = afterRows G (rs₁ ++ [r]) := by
  have h1 : ∀ r' ∈ rs₁, ∀ l ∈ contacts r', l ∉ cuts r := fun r' hr' l hl hl' =>
    h.new r' (by simp [hr']) l hl (h.sub r (by simp) hl')
  ext l
  simp only [perform, afterRows, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_append,
    List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  constructor
  · rintro ((⟨⟨h2, h3⟩, h4⟩ | ⟨h2, h4⟩) | h2)
    · exact Or.inl ⟨h2, fun h => h.elim h3 h4⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · rintro (⟨h2, h3⟩ | ⟨r', h2, h3⟩ | h2)
    · exact Or.inl (Or.inl ⟨⟨h2, fun h => h3 (Or.inl h)⟩, fun h => h3 (Or.inr h)⟩)
    · exact Or.inl (Or.inr ⟨⟨r', h2, h3⟩, h1 r' h2 l h3⟩)
    · exact Or.inr h2

theorem after_nil (G : Links α) : afterRows G [] = G := by simp [afterRows]

theorem performAll_eq_afterRows {G : Links α} {rs : List (Row α)} (h : Proper G rs) :
    performAll G rs = afterRows G rs := by
  have key : ∀ rs₂ rs₁, rs = rs₁ ++ rs₂ → performAll (afterRows G rs₁) rs₂ = afterRows G rs := by
    intro rs₂
    induction rs₂ with
    | nil => rintro rs₁ rfl; simp [performAll]
    | cons r rs₂ ih =>
      rintro rs₁ rfl
      rw [performAll, List.foldl_cons, after_append h]
      exact ih (rs₁ ++ [r]) (by simp)
  simpa [after_nil] using key rs [] rfl

theorem run_full {r : Row α} {T T' : Stack α} (h : RunS r T T') (hT : Full T) : Full T' := by
  induction h with
  | nil T => exact hT
  | cons A B x y _ ih =>
    refine ih ⟨nodup_turn (by simpa using hT.1), fun a => ?_⟩
    have := hT.2 a
    rw [List.map_append, List.mem_append, (map_rv _).mem_iff]
    simp at this ⊢; tauto

/-- if every row works in the state before it as soon as this state is that of a stack, all rows work -/
theorem workAll_of {G : Links α} {rs : List (Row α)} (h : Proper G rs) {T : Stack α} (hT : Full T)
    (hG : Realizes T G)
    (hw : ∀ rs₁ r rs₂, rs = rs₁ ++ r :: rs₂ → ∀ T', Full T' → Realizes T' (afterRows G rs₁) →
      Works (afterRows G rs₁) r) : WorkAll G rs := by
  have key : ∀ rs₂ rs₁, rs = rs₁ ++ rs₂ → ∀ T', Full T' → Realizes T' (afterRows G rs₁) →
      WorkAll (afterRows G rs₁) rs₂ := by
    intro rs₂
    induction rs₂ with
    | nil => intros; trivial
    | cons r rs₂ ih =>
      rintro rs₁ rfl T' h1 h2
      have hr := hw rs₁ r rs₂ rfl T' h1 h2
      refine ⟨hr, ?_⟩
      obtain ⟨hc, S, S', h3, h4, h5⟩ := hr
      have hn : (r.map cut).Nodup := by
        have := h.nodup
        simp only [List.flatten_append, List.flatten_cons, List.map_append, List.nodup_append] at this
        exact this.2.1.1
      have h6 := run_realizes h5 h3.1 hn hc h4
      rw [after_append h] at h6 ⊢
      exact ih (rs₁ ++ [r]) (by simp) S' (run_full h5 h3) h6
  have := key rs [] rfl T hT
  rw [after_nil] at this
  exact this hG

end Pancake.FT
