import PancakeBounds.Basic

/-!
# Rows of cuts, and rows with one link

Towards the 4/3 upper bound of Qin, Sun and Wang (arXiv 2612.29200). `row_works` is their Lemma 5
(as we know it from a summary of the paper); the proof is ours. The 4/3 bound itself is NOT proved
in this project.

A *cut* is a place between two pancakes that shall be separated. Its two *slots* are the pancakes
on both sides, one called `in`, the other `out`. A *row* visits cuts one after the other. Visiting
a cut turns over everything above it. This is right if `out` lies above `in`: then the pancake that
was on top lands on `in`, and `out` is the new top. So the next visit puts this `out` on the next
`in`, and `k` flips make `k - 1` prescribed contacts.
-/

namespace Pancake.Rows

variable {ι : Type*}

/-- A cut and whether its `out` slot is above. A list of these, top first, says where the cuts of a
row lie in the stack. -/
abbrev Cut (ι : Type*) := ι × Bool

/-- turn a part of the stack over -/
def rv (A : List (Cut ι)) : List (Cut ι) := (A.map fun x => (x.1, !x.2)).reverse

/-- `Run vs L`: the visits `vs`, in this order, are all right when the cuts lie as in `L` -/
inductive Run : List ι → List (Cut ι) → Prop
  | nil : Run [] []
  | cons {t vs} (A B : List (Cut ι)) (h : Run vs (rv A ++ B)) : Run (t :: vs) (A ++ (t, true) :: B)

/-- slots: a cut, and `true` for `out`, `false` for `in` -/
abbrev Slot (ι : Type*) := ι × Bool
def upper (x : Cut ι) : Slot ι := (x.1, x.2)
def lower (x : Cut ι) : Slot ι := (x.1, !x.2)

/-- the slots `s` and `t` face each other: they are the two ends of one uncut piece -/
def Facing (L : List (Cut ι)) (s t : Slot ι) : Prop :=
  ∃ A x y B, L = A ++ x :: y :: B ∧ ((lower x = s ∧ upper y = t) ∨ (lower x = t ∧ upper y = s))

theorem Facing.symm {L : List (Cut ι)} {s t : Slot ι} (h : Facing L s t) : Facing L t s := by
  obtain ⟨A, x, y, B, h1, h2⟩ := h
  exact ⟨A, x, y, B, h1, h2.symm⟩

/-- the two slots would be joined by the row itself -/
def IsContact (vs : List ι) (s t : Slot ι) : Prop :=
  ∃ A u v B, vs = A ++ u :: v :: B ∧
    ((s = (u, true) ∧ t = (v, false)) ∨ (t = (u, true) ∧ s = (v, false)))

/-- swap `in` and `out` -/
def sw (s : Slot ι) : Slot ι := (s.1, !s.2)

def ups (vs : List ι) : List (Cut ι) := vs.map fun v => (v, true)

theorem rv_rv (A : List (Cut ι)) : rv (rv A) = A := by
  simp [rv, List.map_reverse, Function.comp_def]
theorem rv_append (A B : List (Cut ι)) : rv (A ++ B) = rv B ++ rv A := by simp [rv]

theorem Run.push {vs : List ι} {L : List (Cut ι)} (h : Run vs L) (cs : List ι) :
    Run (cs ++ vs) (ups cs ++ L) := by
  induction cs with
  | nil => exact h
  | cons c cs ih => exact Run.cons [] _ ih

/-- a row without links always works -/
theorem run_ups (vs : List ι) : Run vs (ups vs) := by
  have := Run.nil.push vs
  simpa using this

/-- insert a visit in front, choosing which part `X` it turns over -/
theorem Run.insert {vs : List ι} {X B : List (Cut ι)} (h : Run vs (X ++ B)) (t : ι) :
    Run (t :: vs) (rv X ++ (t, true) :: B) := Run.cons (rv X) B (by rwa [rv_rv])

/-- the link can be respected in the given direction -/
theorem forward (V M W : List ι) (a b : ι) (sa sb : Bool)
    (h : (sa = false ∧ sb = true) ∨ (M ≠ [] ∧ sb = false) ∨ (M = [] ∧ sa = true ∧ sb = true)) :
    ∃ L, Run (V ++ a :: (M ++ b :: W)) L ∧ Facing L (a, sa) (b, sb) := by
  suffices H : ∃ L, Run (a :: (M ++ b :: W)) L ∧ Facing L (a, sa) (b, sb) by
    obtain ⟨L, h1, A, x, y, B, rfl, h3⟩ := H
    exact ⟨_, h1.push V, ups V ++ A, x, y, B, by simp, h3⟩
  have base : Run (M ++ b :: W) (ups M ++ ([(b, true)] ++ ups W)) := (run_ups (b :: W)).push M
  rcases h with ⟨rfl, rfl⟩ | ⟨hM, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨_, base.insert a, rv (ups M), (a, true), (b, true), ups W, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨m, M, rfl⟩ := List.exists_cons_of_ne_nil hM
    have h0 : Run (M ++ b :: W) ((ups M ++ [(b, true)]) ++ ups W) := by
      have := (run_ups (b :: W)).push M
      simpa [ups] using this
    have h1 := h0.insert m
    have e : rv (ups M ++ [(b, true)]) = [(b, false)] ++ rv (ups M) := by simp [rv]
    rw [e, List.append_assoc] at h1
    cases sa
    · exact ⟨_, h1.push [a], [], (a, true), (b, false), _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h1.insert a, [], (b, true), (a, true), _, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · have h1 : Run (b :: W) ([(b, true)] ++ ups W) := run_ups (b :: W)
    exact ⟨_, h1.insert a, [], (b, false), (a, true), _, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem one_link (V M W : List ι) (a b : ι) (sa sb : Bool)
    (h : ¬ (M = [] ∧ sa = true ∧ sb = false)) :
    (∃ L, Run (V ++ a :: (M ++ b :: W)) L ∧ Facing L (a, sa) (b, sb)) ∨
    ∃ L, Run (V ++ a :: (M ++ b :: W)).reverse L ∧ Facing L (a, !sa) (b, !sb) := by
  by_cases hf : (sa = false ∧ sb = true) ∨ (M ≠ [] ∧ sb = false) ∨ (M = [] ∧ sa = true ∧ sb = true)
  · exact Or.inl (forward V M W a b sa sb hf)
  · right
    obtain ⟨L, h1, h2⟩ := forward W.reverse M.reverse V.reverse b a (!sb) (!sa) (by
      by_cases hM : M = [] <;> cases sa <;> cases sb <;> simp_all)
    exact ⟨L, by simpa using h1, h2.symm⟩

/-- **A row with at most one link works in some direction**, unless the link joins two slots that the
row itself is to put together. Turning the direction round means visiting the cuts in the opposite
order with `in` and `out` exchanged; the contacts made are the same. -/
theorem row_works (vs : List ι) (s t : Slot ι) (hs : s.1 ∈ vs) (ht : t.1 ∈ vs) (hne : s.1 ≠ t.1)
    (hc : ¬ IsContact vs s t) :
    (∃ L, Run vs L ∧ Facing L s t) ∨ ∃ L, Run vs.reverse L ∧ Facing L (sw s) (sw t) := by
  -- one of the two cuts is visited first
  have key : ∀ s t : Slot ι, ¬ IsContact vs s t →
      (∃ V M W, vs = V ++ s.1 :: (M ++ t.1 :: W)) →
      (∃ L, Run vs L ∧ Facing L s t) ∨ ∃ L, Run vs.reverse L ∧ Facing L (sw s) (sw t) := by
    rintro ⟨a, sa⟩ ⟨b, sb⟩ hc ⟨V, M, W, rfl⟩
    refine one_link V M W a b sa sb ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact hc ⟨V, a, b, W, rfl, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨V, W, rfl⟩ := List.append_of_mem hs
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨V1, V2, rfl⟩ := List.append_of_mem h
    have hc' : ¬ IsContact (V1 ++ t.1 :: V2 ++ s.1 :: W) t s := by
      rintro ⟨A, u, v, B, h1, h2⟩; exact hc ⟨A, u, v, B, h1, h2.symm⟩
    rcases key t s hc' ⟨V1, V2, W, by simp⟩ with ⟨L, h1, h2⟩ | ⟨L, h1, h2⟩
    · exact Or.inl ⟨L, h1, h2.symm⟩
    · exact Or.inr ⟨L, h1, h2.symm⟩
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hne
    · obtain ⟨W1, W2, rfl⟩ := List.append_of_mem h
      exact key s t hc ⟨V, W1, W2, rfl⟩

/-- the exception is real: if the link is one of the contacts, a row of two cuts works in neither
direction -/
theorem blocked_two : (¬ ∃ L, Run [(0 : ℕ), 1] L ∧ Facing L (0, true) (1, false)) ∧
    ¬ ∃ L, Run [(1 : ℕ), 0] L ∧ Facing L (0, false) (1, true) := by
  have two : ∀ (a b : ℕ) L, Run [a, b] L → L = [(a, true), (b, true)] ∨ L = [(b, false), (a, true)] := by
    intro a b L h
    cases h with
    | cons A B h =>
      generalize hK : rv A ++ B = K at h
      cases h with
      | cons A' B' h =>
        generalize hK' : rv A' ++ B' = K' at h
        cases h
        obtain ⟨h1, rfl⟩ := List.append_eq_nil_iff.1 hK'
        have : A' = [] := by simpa [rv] using h1
        subst this
        rcases List.append_eq_singleton_iff.1 (hK : rv A ++ B = [(b, true)]) with ⟨g1, rfl⟩ | ⟨g1, rfl⟩
        · have : A = [] := by simpa [rv] using g1
          subst this; exact Or.inl rfl
        · right
          have : A = rv [(b, true)] := by rw [← g1, rv_rv]
          rw [this]; rfl
  have face : ∀ (x y : Cut ℕ) s t, Facing [x, y] s t →
      (lower x = s ∧ upper y = t) ∨ (lower x = t ∧ upper y = s) := by
    rintro x y s t ⟨A, x', y', B, h1, h2⟩
    cases A with
    | nil => simp at h1; obtain ⟨rfl, rfl, _⟩ := h1; exact h2
    | cons z A =>
      have := congrArg List.length h1
      simp at this; omega
  constructor
  · rintro ⟨L, h1, h2⟩
    rcases two _ _ _ h1 with rfl | rfl <;> have := face _ _ _ _ h2 <;> simp [lower, upper] at this
  · rintro ⟨L, h1, h2⟩
    rcases two _ _ _ h1 with rfl | rfl <;> have := face _ _ _ _ h2 <;> simp [lower, upper] at this

/-! ### What a run does to a real stack -/

variable {α : Type*}

/-- `x` and `y` lie next to each other in `s` -/
def Touch (s : List α) (x y : α) : Prop :=
  ∃ A B, s = A ++ x :: y :: B ∨ s = A ++ y :: x :: B

theorem Touch.reverse {s : List α} {x y : α} (h : Touch s x y) : Touch s.reverse x y := by
  obtain ⟨A, B, rfl | rfl⟩ := h
  · exact ⟨B.reverse, A.reverse, Or.inr (by simp)⟩
  · exact ⟨B.reverse, A.reverse, Or.inl (by simp)⟩
theorem Touch.left {s : List α} {x y : α} (h : Touch s x y) (t : List α) : Touch (s ++ t) x y := by
  obtain ⟨A, B, rfl | rfl⟩ := h
  · exact ⟨A, B ++ t, Or.inl (by simp)⟩
  · exact ⟨A, B ++ t, Or.inr (by simp)⟩
theorem Touch.right {s : List α} {x y : α} (h : Touch s x y) (t : List α) : Touch (t ++ s) x y := by
  obtain ⟨A, B, rfl | rfl⟩ := h
  · exact ⟨t ++ A, B, Or.inl (by simp)⟩
  · exact ⟨t ++ A, B, Or.inr (by simp)⟩

/-- a stack given by its uncut pieces: the top piece `T`, then each cut with the piece below it -/
def whole (T : List α) (D : List (Cut ι × List α)) : List α := T ++ (D.map Prod.snd).flatten

/-- the pancakes at the cuts are the named ones; `i t` and `o t` are the slots of cut `t` -/
def Valid (i o : ι → α) : List α → List (Cut ι × List α) → Prop
  | T, [] => T ≠ []
  | T, (c, G) :: D => T.getLast? = some (if c.2 then o c.1 else i c.1) ∧
      G.head? = some (if c.2 then i c.1 else o c.1) ∧ Valid i o G D

/-- the contacts made by the visits `vs`, when `x` is on top before -/
def Contacts (i o : ι → α) (s : List α) : α → List ι → Prop
  | _, [] => True
  | x, v :: vs => Touch s x (i v) ∧ Contacts i o s (o v) vs

/-- turn over the pieces `T`, `A`; the last one lands on `K` -/
def turn : List α → List (Cut ι × List α) → List α → List (Cut ι × List α) →
    List α × List (Cut ι × List α)
  | T, [], K, D => (T.reverse ++ K, D)
  | T, (c, F) :: A, K, D => turn F A [] (((c.1, !c.2), T.reverse ++ K) :: D)

theorem turn_whole (T : List α) (A : List (Cut ι × List α)) (K : List α) (D : List (Cut ι × List α)) :
    whole (turn T A K D).1 (turn T A K D).2 =
      (whole T A).reverse ++ (K ++ (D.map Prod.snd).flatten) := by
  induction A generalizing T K D with
  | nil => simp [turn, whole]
  | cons c A ih => rw [turn, ih]; simp [whole]

theorem turn_cuts (T : List α) (A : List (Cut ι × List α)) (K : List α) (D : List (Cut ι × List α)) :
    (turn T A K D).2.map Prod.fst = rv (A.map Prod.fst) ++ D.map Prod.fst := by
  induction A generalizing T K D with
  | nil => simp [turn, rv]
  | cons c A ih => rw [turn, ih]; simp [rv]

/-- pieces are only turned and joined -/
def Inside (T : List α) (D : List (Cut ι × List α)) (x y : α) : Prop :=
  Touch T x y ∨ ∃ G ∈ D.map Prod.snd, Touch G x y

theorem turn_inside (T : List α) (A : List (Cut ι × List α)) (K : List α)
    (D : List (Cut ι × List α)) (x y : α)
    (h : Inside T A x y ∨ Touch (T.reverse ++ K) x y ∨ ∃ G ∈ D.map Prod.snd, Touch G x y) :
    Inside (turn T A K D).1 (turn T A K D).2 x y := by
  induction A generalizing T K D with
  | nil =>
    rcases h with (h | ⟨G, hG, _⟩) | h | h
    · exact Or.inl (h.reverse.left K)
    · simp at hG
    · exact Or.inl h
    · exact Or.inr h
  | cons c A ih =>
    rw [turn]
    apply ih
    rcases h with (h | ⟨G, hG, h⟩) | h | ⟨G, hG, h⟩
    · exact Or.inr (Or.inr ⟨_, by simp, h.reverse.left K⟩)
    · rcases List.mem_cons.1 hG with rfl | hG
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨G, hG, h⟩)
    · exact Or.inr (Or.inr ⟨_, by simp, h⟩)
    · exact Or.inr (Or.inr ⟨G, List.mem_cons_of_mem _ hG, h⟩)

theorem turn_valid (i o : ι → α) (T : List α) (A : List (Cut ι × List α)) (K : List α)
    (D : List (Cut ι × List α)) (hT : T ≠ []) (hA : Valid i o T A)
    (hD : Valid i o (T.reverse ++ K) D) :
    Valid i o (turn T A K D).1 (turn T A K D).2 := by
  induction A generalizing T K D with
  | nil => exact hD
  | cons c A ih =>
    obtain ⟨⟨t, u⟩, F⟩ := c
    obtain ⟨h1, h2, h3⟩ := hA
    have hF : F ≠ [] := by rintro rfl; simp at h2
    rw [turn]
    refine ih F [] _ hF h3 ⟨?_, ?_, hD⟩
    · rw [List.append_nil, List.getLast?_reverse, h2]; cases u <;> rfl
    · rw [List.head?_append_of_ne_nil _ (by simpa using hT), List.head?_reverse, h1]; cases u <;> rfl

/-- the top pancake after turning `T`, `A` is the last one of the last piece -/
theorem turn_head (T : List α) (A : List (Cut ι × List α)) (K : List α) (D : List (Cut ι × List α))
    (hT : T ≠ []) (hA : ∀ G ∈ A.map Prod.snd, G ≠ []) :
    (turn T A K D).1.head? = ((T :: A.map Prod.snd).getLast (by simp)).getLast? := by
  induction A generalizing T K D with
  | nil => simp [turn, List.head?_append_of_ne_nil _ (by simpa using hT : T.reverse ≠ [])]
  | cons c A ih =>
    rw [turn, ih c.2 [] _ (hA _ (by simp)) (fun G hG => hA G (by simp at hG ⊢; right; exact hG))]
    simp

theorem valid_split (i o : ι → α) (T : List α) (A : List (Cut ι × List α)) (t : ι) (G : List α)
    (B : List (Cut ι × List α)) (h : Valid i o T (A ++ ((t, true), G) :: B)) :
    T ≠ [] ∧ Valid i o T A ∧ (∀ F ∈ A.map Prod.snd, F ≠ []) ∧
      ((T :: A.map Prod.snd).getLast (by simp)).getLast? = some (o t) ∧
      G.head? = some (i t) ∧ Valid i o G B := by
  induction A generalizing T with
  | nil =>
    obtain ⟨h1, h2, h3⟩ := h
    have : T ≠ [] := by rintro rfl; simp at h1
    exact ⟨this, this, by simp, by simpa using h1, by simpa using h2, h3⟩
  | cons c A ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ih _ h3
    refine ⟨by rintro rfl; simp at h1, ⟨h1, h2, g2⟩, ?_, ?_, g5, g6⟩
    · intro F hF
      rcases List.mem_cons.1 hF with rfl | hF
      · exact g1
      · exact g3 F hF
    · simpa using g4

/-- replacing the top piece's lower end by more pancakes keeps the cuts valid -/
theorem valid_top (i o : ι → α) (S G : List α) (B : List (Cut ι × List α)) (hG : G ≠ [])
    (h : Valid i o G B) : Valid i o (S ++ G) B := by
  cases B with
  | nil => simp [Valid, hG]
  | cons c B =>
    refine ⟨?_, h.2⟩
    rw [List.getLast?_append, h.1]; rfl

/-- **A run is done by at most one flip per cut and makes all its contacts**, on a stack whose cuts
lie as in `L` (`Valid`). The contacts include the first one, made by the pancake `x` that is on top
before. Pancakes that touch inside a piece still touch at the end. -/
theorem run_real (i o : ι → α) {vs : List ι} {L : List (Cut ι)} (h : Run vs L) :
    ∀ (T : List α) (D : List (Cut ι × List α)) (x : α), D.map Prod.fst = L → Valid i o T D →
      T.head? = some x →
      ∃ s, Reach vs.length (whole T D) s ∧ Contacts i o s x vs ∧ ∀ y z, Inside T D y z → Touch s y z := by
  induction h with
  | nil =>
    intro T D x hD _ _
    have : D = [] := by simpa using hD
    subst this
    refine ⟨T, by simpa [whole] using Reach.refl T, trivial, ?_⟩
    rintro y z (h | ⟨G, hG, _⟩)
    · exact h
    · simp at hG
  | @cons t vs A' B' _ ih =>
    intro T D x hD hV hx
    obtain ⟨A, D', rfl, rfl, h2⟩ := List.map_eq_append_iff.1 hD
    obtain ⟨⟨c, G⟩, B, rfl, h3, rfl⟩ := List.map_eq_cons_iff.1 h2
    simp only at h3
    subst h3
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := valid_split i o T A t G B hV
    have hG : G ≠ [] := by rintro rfl; simp at g5
    obtain ⟨s, r1, r2, r3⟩ := ih (turn T A G B).1 (turn T A G B).2 (o t)
      (turn_cuts T A G B)
      (turn_valid i o T A G B g1 g2 (valid_top i o _ G B hG g6))
      ((turn_head T A G B g1 g3).trans g4)
    rw [turn_whole] at r1
    refine ⟨s, ?_, ⟨?_, r2⟩, ?_⟩
    · have e : whole T (A ++ ((t, true), G) :: B) =
          whole T A ++ (G ++ (B.map Prod.snd).flatten) := by simp [whole]
      rw [e, List.length_cons, add_comm]
      exact (Reach.one _ _).trans r1
    · -- the old top pancake lands on `i t`
      apply r3; apply turn_inside
      refine Or.inr (Or.inl ?_)
      obtain ⟨T', rfl⟩ : ∃ T', T = x :: T' := by
        cases T with
        | nil => simp at hx
        | cons a T' => simp at hx; exact ⟨T', by rw [hx]⟩
      obtain ⟨G', rfl⟩ : ∃ G', G = i t :: G' := by
        cases G with
        | nil => simp at g5
        | cons a G' => simp at g5; exact ⟨G', by rw [g5]⟩
      exact ⟨T'.reverse, G', Or.inl (by simp)⟩
    · rintro y z (h | ⟨F, hF, h⟩)
      · exact r3 y z (turn_inside T A G B y z (Or.inl (Or.inl h)))
      · apply r3; apply turn_inside
        rw [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hF
        rcases hF with hF | rfl | hF
        · exact Or.inl (Or.inr ⟨F, hF, h⟩)
        · exact Or.inr (Or.inl (h.right _))
        · exact Or.inr (Or.inr ⟨F, hF, h⟩)

end Pancake.Rows
