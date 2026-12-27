import PancakeBounds.FourThirds
import PancakeBounds.Batch

/-!
# Preparing flips that can be undone, and runs read off from the cuts

* `KReach K c T T'`: flips lead from `T` to `T'`, and before each of them a pancake of `K` is on top. The
  list `c` of these pancakes and `T'` determine `T` (`KReach.recover`).
* `sort`: `c` segments of a list of marked pancakes can be put into any order, with any signs, by at most
  `3 c` such flips. Unmarked pancakes move along.
* `CL.run`: if the visits run on the list of the cuts of `T`, they run on `T`.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α ι κ : Type}

/-! ### Flips with a known pancake on top -/

inductive KReach (K : Set α) : List α → Stack α → Stack α → Prop
  | refl (T) : KReach K [] T T
  | step {c T'} (x : End α) (A B : Stack α) (hx : x.1 ∈ K) (h : KReach K c (rv (x :: A) ++ B) T') :
      KReach K (x.1 :: c) (x :: A ++ B) T'

theorem KReach.sreach {K : Set α} {c : List α} {T T' : Stack α} (h : KReach K c T T') :
    SReach c.length T T' := by
  induction h with
  | refl T => exact .refl T
  | step x A B _ _ ih => exact .step (x :: A) B ih

theorem KReach.trans {K : Set α} {c c' : List α} {T T' T'' : Stack α} (h : KReach K c T T')
    (h' : KReach K c' T' T'') : KReach K (c ++ c') T T'' := by
  induction h with
  | refl T => exact h'
  | step x A B hx _ ih => exact .step x A B hx (ih h')

theorem KReach.mem {K : Set α} {c : List α} {T T' : Stack α} (h : KReach K c T T') : ∀ a ∈ c, a ∈ K := by
  induction h with
  | refl T => simp
  | step x A B hx _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hx
    · exact ih a ha

theorem KReach.mono {K K' : Set α} (hK : K ⊆ K') {c : List α} {T T' : Stack α} (h : KReach K c T T') :
    KReach K' c T T' := by
  induction h with
  | refl T => exact .refl T
  | step x A B hx _ ih => exact .step x A B (hK hx) ih

theorem rv_fst (A : Stack α) : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
  simp [rv, List.map_reverse, Function.comp_def]

theorem KReach.perm {K : Set α} {c : List α} {T T' : Stack α} (h : KReach K c T T') :
    (T'.map Prod.fst).Perm (T.map Prod.fst) := by
  induction h with
  | refl T => exact .refl _
  | step x A B _ _ ih =>
    refine ih.trans ?_
    rw [List.map_append, List.map_append, rv_fst]
    exact (List.reverse_perm _).append_right _

theorem KReach.full_stack {K : Set α} {c : List α} {T T' : Stack α} (h : KReach K c T T') (hT : Full T) :
    Full T' :=
  ⟨h.perm.nodup_iff.2 hT.1, fun a => h.perm.mem_iff.2 (hT.2 a)⟩

variable [DecidableEq α]

/-- turn over everything from the top down to the pancake `t` -/
def undo (t : α) : Stack α → Stack α → Stack α
  | acc, [] => acc
  | acc, x :: S => if x.1 = t then (x.1, !x.2) :: acc ++ S else undo t ((x.1, !x.2) :: acc) S

theorem undo_eq (t : α) (x : End α) (hx : x.1 = t) (B : Stack α) : ∀ (A acc : Stack α), t ∉ A.map Prod.fst →
    undo t acc (A ++ x :: B) = rv (A ++ [x]) ++ acc ++ B
  | [], acc, _ => by simp [undo, hx, rv]
  | a :: A, acc, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, undo, ite_eq_right (Ne.symm h.1), undo_eq t x hx B A _ h.2]
    simp [rv]

/-- **The flips can be undone** when one knows which pancakes were on top. -/
theorem KReach.recover {K : Set α} {c : List α} {T T' : Stack α} (h : KReach K c T T')
    (hT : (T.map Prod.fst).Nodup) : T = c.foldr (fun t S => undo t [] S) T' := by
  induction h with
  | refl T => rfl
  | step x A B hx h ih =>
    have h1 : ((rv (x :: A) ++ B).map Prod.fst).Nodup := by
      have := nodup_turn (A := x :: A) (B := B) (by simpa using hT); exact this
    rw [List.foldr_cons, ← ih h1]
    have e : rv (x :: A) ++ B = rv A ++ (x.1, !x.2) :: B := by simp [rv]
    rw [e, undo_eq x.1 (x.1, !x.2) rfl B (rv A) []]
    · have : rv A ++ [(x.1, !x.2)] = rv (x :: A) := by simp [rv]
      rw [this, rv_rv]; simp
    · rw [rv_fst, List.mem_reverse]
      simp only [List.cons_append, List.map_cons, List.map_append, List.nodup_cons, List.mem_append, not_or] at hT
      exact hT.1.1

/-! ### Sorting segments -/

omit [DecidableEq α] in
theorem SReach.append {m : ℕ} {T T' : Stack α} (h : SReach m T T') (S : Stack α) :
    SReach m (T ++ S) (T' ++ S) := by
  induction h with
  | refl T => exact .refl _
  | step A B _ ih =>
    rw [List.append_assoc]
    refine .step A (B ++ S) ?_
    rwa [← List.append_assoc]

omit [DecidableEq α] in
theorem SReach.trans {m m' : ℕ} {T T' T'' : Stack α} (h : SReach m T T') (h' : SReach m' T' T'') :
    SReach (m + m') T T'' := by
  induction h with
  | refl T => simpa using h'
  | step A B _ ih => rw [Nat.add_right_comm]; exact .step A B (ih h')

omit [DecidableEq α] in
/-- `c` signed pancakes can be sorted with `3 c` flips -/
theorem ssort : ∀ (W' W : Stack κ), (W.map Prod.fst).Perm (W'.map Prod.fst) →
    ∃ m, m ≤ 3 * W'.length ∧ SReach m W W' := by
  intro W'
  induction W' using List.reverseRecOn with
  | nil =>
    intro W h
    have : W = [] := by simpa using h
    subst this; exact ⟨0, by simp, .refl _⟩
  | append_singleton V y ih =>
    intro W h
    have h1 : y.1 ∈ W.map Prod.fst := h.mem_iff.2 (by simp)
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 h1
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    -- bring `x` to the top, give it the sign that it needs, and then to the bottom
    obtain ⟨m1, hm1, h2⟩ : ∃ m1 ≤ 1, SReach m1 ((x.1, !x.2) :: (rv A ++ B)) ((y.1, !y.2) :: (rv A ++ B)) := by
      by_cases hs : x.2 = y.2
      · exact ⟨0, by omega, by rw [← hxy, hs]; exact .refl _⟩
      · refine ⟨1, le_rfl, .step [(x.1, !x.2)] (rv A ++ B) ?_⟩
        have : x.2 = !y.2 := by cases h1 : x.2 <;> cases h2 : y.2 <;> simp_all
        have e : rv [(x.1, !x.2)] ++ (rv A ++ B) = (y.1, !y.2) :: (rv A ++ B) := by simp [rv, this, hxy]
        rw [e]; exact .refl _
    have h3 : SReach 1 (A ++ x :: B) ((x.1, !x.2) :: (rv A ++ B)) := by
      have := SReach.step (A ++ [x]) B (.refl _)
      simpa [rv] using this
    have h4 : SReach 1 ((y.1, !y.2) :: (rv A ++ B)) (rv (rv A ++ B) ++ [y]) := by
      have := SReach.step ((y.1, !y.2) :: (rv A ++ B)) [] (.refl _)
      simpa [rv] using this
    have h5 : ((rv (rv A ++ B)).map Prod.fst).Perm (V.map Prod.fst) := by
      have e1 : ((rv (rv A ++ B)).map Prod.fst).Perm ((A ++ B).map Prod.fst) := by
        rw [rv_fst]
        refine (List.reverse_perm _).trans ?_
        rw [List.map_append, List.map_append, rv_fst]
        exact (List.reverse_perm _).append_right _
      refine e1.trans ?_
      have e2 : ((A ++ x :: B).map Prod.fst).Perm (x.1 :: (A ++ B).map Prod.fst) := by
        simp only [List.map_append, List.map_cons]; exact List.perm_middle
      have e3 : ((V ++ [y]).map Prod.fst).Perm (y.1 :: V.map Prod.fst) := by
        simp only [List.map_append, List.map_cons, List.map_nil]; exact List.perm_append_singleton _ _
      have := e2.symm.trans (h.trans e3)
      rw [hxy] at this
      exact this.cons_inv
    obtain ⟨m, hm, h6⟩ := ih _ h5
    refine ⟨1 + m1 + 1 + m, by simp; omega, ?_⟩
    exact ((h3.trans h2).trans h4).trans (h6.append [y])

/-- the marked pancakes of a stack -/
def marked (K : α → Bool) (T : Stack α) : Stack α := T.filter fun x => K x.1

omit [DecidableEq α] in
theorem marked_rv (K : α → Bool) (T : Stack α) : marked K (rv T) = rv (marked K T) := by
  simp [marked, rv, List.filter_map, Function.comp_def]

/-- the pancakes of the segments `Y`, in the order and with the signs of `W` -/
def flat (Y : κ → Stack α) (W : Stack κ) : Stack α := W.flatMap fun w => sgn w.2 (Y w.1)

omit [DecidableEq α] in
theorem flat_rv (Y : κ → Stack α) (W : Stack κ) : flat Y (rv W) = rv (flat Y W) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    have e : rv (w :: W) = rv W ++ [(w.1, !w.2)] := by simp [rv]
    rw [e, flat, List.flatMap_append]
    change flat Y (rv W) ++ _ = _
    rw [ih, show flat Y (w :: W) = sgn w.2 (Y w.1) ++ flat Y W from rfl, rv_append]
    cases w.2 <;> simp [sgn, rv_rv]

omit [DecidableEq α] in
/-- one flip just below a marked pancake -/
theorem flip_marked (K : α → Bool) {T P Q : Stack α} (h : marked K T = P ++ Q) (hP : P ≠ [])
    (ht : ∀ x ∈ T.head?, K x.1 = true) :
    ∃ (t : α) (T1 : Stack α), KReach {a | K a = true} [t] T T1 ∧ marked K T1 = rv P ++ Q ∧
      ∀ x ∈ T1.head?, K x.1 = true := by
  obtain ⟨P, p, rfl⟩ := List.eq_nil_or_concat P |>.resolve_left hP
  simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at h
  obtain ⟨A, B, rfl, h1, h2⟩ := List.filter_eq_append_iff.1 h
  obtain ⟨A', B', rfl, h3, h4, h5⟩ := List.filter_eq_cons_iff.1 h2
  have e : A ++ (A' ++ p :: B') = (A ++ A' ++ [p]) ++ B' := by simp
  have h6 : marked K (A ++ A' ++ [p]) = P ++ [p] := by
    simp only [marked, List.filter_append, h1]
    rw [List.filter_eq_nil_iff.2 fun x hx => h3 x hx]; simp [h4]
  rw [e] at ht ⊢
  obtain ⟨x, A2, hA2⟩ : ∃ x A2, A ++ A' ++ [p] = x :: A2 := by
    cases hh : A ++ A' ++ [p] with
    | nil => simp at hh
    | cons x A2 => exact ⟨x, A2, rfl⟩
  refine ⟨x.1, rv (A ++ A' ++ [p]) ++ B', ?_, ?_, ?_⟩
  · rw [hA2]
    refine .step x A2 B' (ht x (by rw [hA2]; simp)) (.refl _)
  · have : marked K (rv (A ++ A' ++ [p]) ++ B') = marked K (rv (A ++ A' ++ [p])) ++ marked K B' := by
      simp [marked]
    rw [this, marked_rv, h6, List.concat_eq_append]
    congr 1
  · intro y hy
    have : y = (p.1, !p.2) := by simpa [rv, eq_comm] using hy
    rw [this]; exact h4

omit [DecidableEq α] in
/-- flips of segments are flips of the stack, below marked pancakes -/
theorem lift_flips (K : α → Bool) (Y : κ → Stack α) (hY : ∀ i, Y i ≠ []) {m : ℕ} {W W' : Stack κ}
    (h : SReach m W W') : ∀ {T : Stack α}, marked K T = flat Y W → (∀ x ∈ T.head?, K x.1 = true) →
    ∃ (c : List α) (T' : Stack α), c.length ≤ m ∧ KReach {a | K a = true} c T T' ∧
      marked K T' = flat Y W' ∧ ∀ x ∈ T'.head?, K x.1 = true := by
  induction h with
  | refl W => intro T h1 h2; exact ⟨[], T, by simp, .refl _, h1, h2⟩
  | @step m W' A B _ ih =>
    intro T h1 h2
    by_cases hA : A = []
    · subst hA
      obtain ⟨c, T', h3, h4⟩ := ih (T := T) (by simpa [rv] using h1) h2
      exact ⟨c, T', by omega, h4⟩
    · have h3 : flat Y A ≠ [] := by
        obtain ⟨a, A, rfl⟩ := List.exists_cons_of_ne_nil hA
        intro h
        have := (List.append_eq_nil_iff.1 (show sgn a.2 (Y a.1) ++ flat Y A = [] from h)).1
        cases h5 : a.2 <;> simp [h5, sgn, rv, hY] at this
      have h4 : marked K T = flat Y A ++ flat Y B := by rw [h1]; simp [flat]
      obtain ⟨t, T1, h5, h6, h7⟩ := flip_marked K h4 h3 h2
      obtain ⟨c, T', h8, h9, h10⟩ := ih (T := T1) (by rw [h6, ← flat_rv]; simp [flat]) h7
      exact ⟨[t] ++ c, T', by simp; omega, h5.trans h9, h10⟩

omit [DecidableEq α] in
/-- **Preparing flips.** Segments of marked pancakes are put into a prescribed order with prescribed signs. -/
theorem sort (K : α → Bool) (Y : κ → Stack α) (hY : ∀ i, Y i ≠ []) {W W' : Stack κ}
    (hW : (W.map Prod.fst).Perm (W'.map Prod.fst)) {T : Stack α} (h1 : marked K T = flat Y W)
    (h2 : ∀ x ∈ T.head?, K x.1 = true) :
    ∃ (c : List α) (T' : Stack α), c.length ≤ 3 * W'.length ∧ KReach {a | K a = true} c T T' ∧
      marked K T' = flat Y W' ∧ ∀ x ∈ T'.head?, K x.1 = true := by
  obtain ⟨m, hm, h⟩ := ssort W' W hW
  obtain ⟨c, T', h3, h4⟩ := lift_flips K Y hY h h1 h2
  exact ⟨c, T', h3.trans hm, h4⟩

/-! ### The list of the cuts -/

/-- the cut `c` lies between `x` and the pancake `y` below it -/
def Bd (vis : ι → Visit α) (c : Cut ι) (x y : End α) : Prop :=
  if c.2 then vis c.1 = (y, lower x) else vis c.1 = (lower x, y)

/-- `L` lists cuts of `T` from top to bottom; `(t, true)` has its output above its input -/
inductive CL (vis : ι → Visit α) : Stack α → List (Cut ι) → Prop
  | nil (T) : CL vis T []
  | cut {A B : Stack α} {x y : End α} {L L' : List (Cut ι)} (c : Cut ι) (h : CL vis (A ++ [x]) L)
      (h' : CL vis (y :: B) L') (hc : Bd vis c x y) : CL vis (A ++ x :: y :: B) (L ++ c :: L')

omit [DecidableEq α]

theorem CL.over {vis : ι → Visit α} {T : Stack α} {L : List (Cut ι)} (h : CL vis T L) (S : Stack α) :
    CL vis (S ++ T) L := by
  induction h with
  | nil T => exact .nil _
  | cut c h h' hc ih _ =>
    rw [← List.append_assoc]
    exact .cut c (by rw [List.append_assoc]; exact ih) h' hc

theorem CL.under {vis : ι → Visit α} {T : Stack α} {L : List (Cut ι)} (h : CL vis T L) (S : Stack α) :
    CL vis (T ++ S) L := by
  induction h with
  | nil T => exact .nil _
  | cut c h h' hc _ ih => rw [List.append_assoc]; exact .cut c h ih hc

theorem CL.append {vis : ι → Visit α} {T S : Stack α} {L M : List (Cut ι)} (h : CL vis T L) (h' : CL vis S M) :
    CL vis (T ++ S) (L ++ M) := by
  induction h' with
  | nil S => simpa using h.under S
  | cut c _ h2 hc ih _ =>
    rw [← List.append_assoc, ← List.append_assoc]
    exact .cut c (by rw [List.append_assoc]; exact ih) h2 hc

theorem CL.rv {vis : ι → Visit α} {T : Stack α} {L : List (Cut ι)} (h : CL vis T L) :
    CL vis (rv T) (rv L) := by
  induction h with
  | nil T => exact .nil _
  | @cut A B x y L L' c h h' hc ih ih' =>
    have e1 : Rows.rv (A ++ x :: y :: B) = Rows.rv B ++ (y.1, !y.2) :: (x.1, !x.2) :: Rows.rv A := by
      simp [Rows.rv]
    have e2 : Rows.rv (L ++ c :: L') = Rows.rv L' ++ (c.1, !c.2) :: Rows.rv L := by simp [Rows.rv]
    rw [e1, e2]
    refine .cut _ (by simpa [Rows.rv] using ih') (by simpa [Rows.rv] using ih) ?_
    obtain ⟨t, s⟩ := c
    cases s <;> simpa [Bd, lower] using hc

theorem CL.split {vis : ι → Visit α} {T : Stack α} {K : List (Cut ι)} (h : CL vis T K) :
    ∀ (L : List (Cut ι)) (c : Cut ι) (L' : List (Cut ι)), K = L ++ c :: L' →
    ∃ A x y B, T = A ++ x :: y :: B ∧ CL vis (A ++ [x]) L ∧ CL vis (y :: B) L' ∧ Bd vis c x y := by
  induction h with
  | nil T => intro L c L' h; simp at h
  | @cut A B x y M M' d h h' hd ih ih' =>
    intro L c L' e
    rcases List.append_eq_append_iff.1 e with ⟨N, h1, h2⟩ | ⟨N, h1, h2⟩
    · cases N with
      | nil =>
        simp only [List.append_nil] at h1
        simp only [List.nil_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2; subst h1
        exact ⟨A, x, y, B, rfl, h, h', hd⟩
      | cons n N =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        obtain ⟨A', x', y', B', h3, h4, h5, h6⟩ := ih' N c L' h2
        refine ⟨A ++ x :: A', x', y', B', by rw [h3]; simp, ?_, h5, h6⟩
        subst h1
        cases A' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h3 h4
          have := CL.cut d h h4 (by rw [← h3.1]; exact hd)
          simpa using this
        | cons a A' =>
          simp only [List.cons_append, List.cons.injEq] at h3
          have := CL.cut (A := A) (x := x) (y := a) (B := A' ++ [x']) d h (by simpa using h4) (by rw [← h3.1]; exact hd)
          simpa using this
    · cases N with
      | nil =>
        simp only [List.append_nil] at h1
        simp only [List.nil_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2; subst h1
        exact ⟨A, x, y, B, rfl, h, h', hd⟩
      | cons n N =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        obtain ⟨A', x', y', B', h3, h4, h5, h6⟩ := ih L c N h1
        subst h2
        rcases List.eq_nil_or_concat B' with rfl | ⟨B2, b, rfl⟩
        · have h7 : A = A' ++ [x'] ∧ x = y' := by
            have : A ++ [x] = (A' ++ [x']) ++ [y'] := by rw [h3]; simp
            have := List.append_inj' this rfl
            exact ⟨this.1, by simpa using this.2⟩
          obtain ⟨rfl, rfl⟩ := h7
          refine ⟨A', x', x, y :: B, by simp, h4, ?_, h6⟩
          exact CL.cut (A := []) d h5 h' hd
        · have h7 : A = A' ++ x' :: y' :: B2 ∧ x = b := by
            have : A ++ [x] = (A' ++ x' :: y' :: B2) ++ [b] := by rw [h3]; simp
            have := List.append_inj' this rfl
            exact ⟨this.1, by simpa using this.2⟩
          obtain ⟨rfl, rfl⟩ := h7
          refine ⟨A', x', y', B2 ++ x :: y :: B, by simp, h4, ?_, h6⟩
          exact CL.cut (A := y' :: B2) d (by simpa using h5) h' hd

/-- **Runs of cuts are runs of the stack.** -/
theorem CL.run {vis : ι → Visit α} {vs : List ι} {L : List (Cut ι)} (h : Run vs L) :
    ∀ {T : Stack α}, CL vis T L → ∃ T', RunS (vs.map vis) T T' := by
  induction h with
  | nil => intro T _; exact ⟨T, .nil T⟩
  | @cons t vs A B h ih =>
    intro T hT
    obtain ⟨A', x, y, B', rfl, h1, h2, h3⟩ := hT.split A (t, true) B rfl
    obtain ⟨T', h4⟩ := ih (h1.rv.append h2)
    have h5 : vis t = (y, lower x) := by simpa [Bd] using h3
    refine ⟨T', ?_⟩
    rw [List.map_cons, h5]
    exact .cons A' B' x y h4

/-- in a run a known pancake is on top before every flip: the old top or an output -/
theorem RunS.kreach {K : Set α} {r : Row α} {T T' : Stack α} (h : RunS r T T')
    (hr : ∀ v ∈ r, v.2.1 ∈ K) : (∀ x ∈ T.head?, x.1 ∈ K) →
    ∃ c, c.length = r.length ∧ KReach K c T T' ∧ ∀ x ∈ T'.head?, x.1 ∈ K := by
  induction h with
  | nil T => intro ht; exact ⟨[], rfl, .refl _, ht⟩
  | @cons r T' A B x y h ih =>
    intro ht
    obtain ⟨c, h1, h2, h3⟩ := ih (fun v hv => hr v (List.mem_cons_of_mem _ hv)) (by
      intro z hz
      have : z = (x.1, !x.2) := by simpa [rv, eq_comm] using hz
      rw [this]; exact hr _ List.mem_cons_self)
    obtain ⟨a, A2, hA⟩ : ∃ a A2, A ++ [x] = a :: A2 := by
      cases A with
      | nil => exact ⟨x, [], rfl⟩
      | cons a A => exact ⟨a, A ++ [x], rfl⟩
    have e : A ++ x :: y :: B = a :: A2 ++ y :: B := by rw [← hA]; simp
    refine ⟨a.1 :: c, by simp [h1], ?_, h3⟩
    rw [e]
    refine .step a A2 (y :: B) (ht a (by rw [e]; simp)) ?_
    rw [← hA]; exact h2

end Pancake.FT
