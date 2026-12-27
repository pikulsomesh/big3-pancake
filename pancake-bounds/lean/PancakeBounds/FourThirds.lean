import PancakeBounds.Batch
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Card

/-!
# The 4/3 upper bound of Qin, Sun and Wang: the statements

This file proves no bound. It fixes the definitions and splits the proof of the theorem of Qin, Sun and
Wang (arXiv 2612.29200) into three parts, which are proved in other files; `FourThirdsProof.lean` puts them together:

* `Batching` is their Proposition 9 (Section 6), proved in `BatchingProof.lean`;
* `Joining` is their Lemma 3 (Section 5), proved in `JoiningProof.lean`;
* `FourThirds` is their Theorem 1, derived from `Joining` in `PlanMain.lean` (Sections 3 and 4).

These are definitions of propositions, not theorems and not axioms.

Every pancake `a` has two ends, `(a, false)` and `(a, true)`. A signed stack is a list of ends: the
entry `x` stands for the pancake `x.1` with the end `x` on top, so its lower end is `(x.1, !x.2)`. Turning a
part over is `Rows.rv`, and two ends that touch are `Rows.Facing`.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

abbrev End (α : Type) := α × Bool
abbrev Stack (α : Type) := List (End α)
/-- a set of links between ends -/
abbrev Links (α : Type) := Set (Sym2 (End α))

/-- every pancake occurs exactly once -/
def Full (T : Stack α) : Prop := (T.map Prod.fst).Nodup ∧ ∀ a, a ∈ T.map Prod.fst

/-- all links between neighbouring pancakes of `T` -/
def links (T : Stack α) : Links α := {l | ∃ e f, l = s(e, f) ∧ Facing T e f}

/-- the linked ends touch in `T`. The pieces of `G` then lie in `T` in some signed order. -/
def Realizes (T : Stack α) (G : Links α) : Prop := G ⊆ links T

/-- `m` signed prefix flips lead from `T` to `T'` -/
inductive SReach : ℕ → Stack α → Stack α → Prop
  | refl (T) : SReach 0 T T
  | step {m T'} (A B : Stack α) (h : SReach m (rv A ++ B) T') : SReach (m + 1) (A ++ B) T'

/-! ### Rows and plans -/

/-- A cut that is to be visited: its input end and its output end. -/
abbrev Visit (α : Type) := End α × End α
/-- the visits of a row, in order -/
abbrev Row (α : Type) := List (Visit α)

def cut (v : Visit α) : Sym2 (End α) := s(v.1, v.2)
def cuts (r : Row α) : Links α := {l | ∃ v ∈ r, l = cut v}
/-- a row joins the output of every visit to the input of the next one -/
def contacts : Row α → List (Sym2 (End α))
  | [] => []
  | [_] => []
  | v :: v' :: r => s(v.2, v'.1) :: contacts (v' :: r)

/-- the links after a row -/
def perform (G : Links α) (r : Row α) : Links α := (G \ cuts r) ∪ {l | l ∈ contacts r}
def performAll (G : Links α) (rs : List (Row α)) : Links α := rs.foldl perform G

/-- The visits of `r` lead from `T` to `T'`. A visit needs its output just above its input, and turns over
everything above the cut, so that the output comes to the top. -/
inductive RunS : Row α → Stack α → Stack α → Prop
  | nil (T) : RunS [] T T
  | cons {r T'} (A B : Stack α) (x y : End α) (h : RunS r (rv (A ++ [x]) ++ y :: B) T') :
      RunS ((y, lower x) :: r) (A ++ x :: y :: B) T'

/-- the row works for some signed order of the pieces of `G` -/
def Works (G : Links α) (r : Row α) : Prop :=
  cuts r ⊆ G ∧ ∃ T T', Full T ∧ Realizes T G ∧ RunS r T T'

/-- the rows work one after another, each for an order of its own -/
def WorkAll : Links α → List (Row α) → Prop
  | _, [] => True
  | G, r :: rs => Works G r ∧ WorkAll (perform G r) rs

/-- `a` and `b` lie on one piece of `G` -/
def SamePiece (G : Links α) : α → α → Prop :=
  Relation.EqvGen fun a b => ∃ s t, s((a, s), (b, t)) ∈ G

/-- the rows have cuts on a common piece of `G` -/
def Meet (G : Links α) (r r' : Row α) : Prop :=
  ∃ v ∈ r, ∃ v' ∈ r', SamePiece G v.1.1 v'.1.1

/-! ### Proposition 9 -/

/-- a class: every row works, and the rows use disjoint sets of pieces -/
def IsClass (G : Links α) (c : List (Row α)) : Prop :=
  (∀ r ∈ c, Works G r) ∧ c.Pairwise fun r r' => ¬ Meet G r r'
def Classes : Links α → List (List (Row α)) → Prop
  | _, [] => True
  | G, c :: C => IsClass G c ∧ Classes (performAll G c) C

/-- **Proposition 9 (batching).** A bounded number of classes of rows of bounded size can be carried
out from some signed order of the pieces, with one flip per visit and at most `ε n` more flips. -/
def Batching : Prop :=
  ∀ (M R : ℕ) (ε : ℚ), 0 < ε → ∃ n₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α],
    n₀ ≤ Fintype.card α → ∀ (G : Links α) (C : List (List (Row α))),
      (∃ T, Full T ∧ Realizes T G) → C.length ≤ M →
      (∀ c ∈ C, ∀ r ∈ c, r ≠ [] ∧ r.length ≤ R) →
      -- all cuts of the plan are different links of the initial pieces
      (C.flatten.flatten.map cut).Nodup → (∀ v ∈ C.flatten.flatten, cut v ∈ G) →
      Classes G C →
      ∃ (T T' : Stack α) (m : ℕ), Full T ∧ Realizes T G ∧ Realizes T' (performAll G C.flatten) ∧
        SReach m T T' ∧ (m : ℚ) ≤ C.flatten.flatten.length + ε * Fintype.card α

/-! ### Lemma 3 -/

/-- A plan, given as a list of operations, each a list of rows. It starts from the links `G`, keeps the
links `F`, cuts all the others once, and makes exactly the contacts `E`. -/
structure IsPlan (G F E : Links α) (ops : List (List (Row α))) : Prop where
  keep : F ⊆ G
  once : (ops.flatten.flatten.map cut).Nodup
  all : ∀ l, l ∈ G \ F ↔ ∃ v ∈ ops.flatten.flatten, l = cut v
  contacts : ∀ l, l ∈ E ↔ ∃ r ∈ ops.flatten, l ∈ contacts r
  nonempty : ∀ r ∈ ops.flatten, r ≠ []

/-- `B` bounds the size of the operations. They work in any order, and between whole operations two
unfinished operations with cuts on a common piece are neighbours in a fixed graph of degree at most `D`. -/
structure Flexible (G : Links α) (ops : List (List (Row α))) (B D : ℕ) : Prop where
  size : ∀ o ∈ ops, o.flatten.length ≤ B
  order : ∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll G ops'.flatten
  conflict : ∃ K : Fin ops.length → Fin ops.length → Prop,
    (∀ i, {j | K i j}.ncard ≤ D) ∧
    ∀ (S : List (Fin ops.length)) (i j : Fin ops.length), S.Nodup → i ∉ S → j ∉ S → i ≠ j →
      (∃ r ∈ ops[i], ∃ r' ∈ ops[j], Meet (performAll G (S.map (ops[·])).flatten) r r') → K i j

/-- **Lemma 3 (joining two plans).** `P` and `Q` are signed orders of the same `n` pancakes. The plans start
from all but at most `L` of the links of `P` and of `Q`. The set `F` is kept from `P`, the set `E` from `Q`. The
constant `c` does not depend on anything. -/
def Joining : Prop :=
  ∃ c : ℚ, ∀ (B D : ℕ) (ε : ℚ), 0 < ε → ∃ n₀ : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α],
    n₀ ≤ Fintype.card α → ∀ (P Q : Stack α) (GP GQ E F : Links α) (opsP opsQ : List (List (Row α)))
      (L : ℕ), Full P → Full Q → GP ⊆ links P → GQ ⊆ links Q →
      (links P \ GP).ncard ≤ L → (links Q \ GQ).ncard ≤ L → Disjoint E F →
      IsPlan GP F E opsP → IsPlan GQ E F opsQ → Flexible GP opsP B D → Flexible GQ opsQ B D →
      ∃ m : ℕ, Reach m (P.map Prod.fst) (Q.map Prod.fst) ∧
        (m : ℚ) ≤ 2 * Fintype.card α - E.ncard - F.ncard + c * (L + 1) + ε * Fintype.card α

/-! ### Theorem 1 -/

/-- **Theorem 1.** For every `ε > 0` there is `C` with `P n ≤ (4/3 + ε) n + C` for all `n`. -/
def FourThirds : Prop := ∀ ε : ℚ, 0 < ε → ∃ C : ℚ, ∀ n : ℕ, (P n : ℚ) ≤ (4 / 3 + ε) * n + C

/-! ### Small checks of the definitions -/

theorem SReach.reach {m : ℕ} {T T' : Stack α} (h : SReach m T T') :
    Reach m (T.map Prod.fst) (T'.map Prod.fst) := by
  induction h with
  | refl T => exact Reach.refl _
  | step A B _ ih =>
    have e : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
      simp [rv, List.map_reverse, Function.comp_def]
    rw [List.map_append, e] at ih
    rw [List.map_append]
    have := (Reach.one (A.map Prod.fst) (B.map Prod.fst)).trans ih
    exact this.mono (by omega)

/-- a run costs one flip per visit -/
theorem RunS.sreach {r : Row α} {T T' : Stack α} (h : RunS r T T') : SReach r.length T T' := by
  induction h with
  | nil T => exact .refl T
  | cons A B x y _ ih =>
    have := SReach.step (A ++ [x]) (y :: B) ih
    simpa using this

/-- turning over the part above a place keeps every link except the one at that place -/
theorem links_turn (A B : Stack α) (x y : End α) {l : Sym2 (End α)}
    (h : l ∈ links (A ++ x :: y :: B)) (hl : l ≠ s(y, lower x)) :
    l ∈ links (rv (A ++ [x]) ++ y :: B) := by
  obtain ⟨e, f, rfl, U, a, b, V, h1, h2⟩ := h
  have h3 : s(e, f) = s(lower a, upper b) := by
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  rw [h3] at hl ⊢
  have h1 : (A ++ [x]) ++ (y :: B) = (U ++ [a]) ++ (b :: V) := by simpa using h1
  rcases List.append_eq_append_iff.1 h1 with ⟨M, h4, h5⟩ | ⟨M, h4, h5⟩
  · cases M with
    | nil =>
      simp only [List.append_nil] at h4
      simp only [List.nil_append, List.cons.injEq] at h5
      have := (List.append_inj' h4 rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact absurd (by rw [this, h5.1]; exact Sym2.eq_swap) hl
    | cons m M =>
      -- the link lies below
      simp only [List.cons_append, List.cons.injEq] at h5
      obtain ⟨rfl, h5⟩ := h5
      rcases List.eq_nil_or_concat M with rfl | ⟨M', z, rfl⟩
      · have : a = y := by
          have := (List.append_inj' h4 rfl).2
          simpa using this
        subst this
        exact ⟨_, _, rfl, rv (A ++ [x]), a, b, V, by simp [h5], Or.inl ⟨rfl, rfl⟩⟩
      · have h6 : U ++ [a] = (A ++ [x] ++ y :: M') ++ [z] := by simpa using h4
        have : a = z := by simpa using (List.append_inj' h6 rfl).2
        subst this
        exact ⟨_, _, rfl, rv (A ++ [x]) ++ y :: M', a, b, V, by simp [h5], Or.inl ⟨rfl, rfl⟩⟩
  · cases M with
    | nil =>
      simp only [List.append_nil] at h4
      simp only [List.nil_append, List.cons.injEq] at h5
      have := (List.append_inj' h4 rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact absurd (by rw [← this, ← h5.1]; exact Sym2.eq_swap) hl
    | cons m M =>
      -- the link lies above
      simp only [List.cons_append, List.cons.injEq] at h5
      obtain ⟨rfl, h5⟩ := h5
      refine ⟨_, _, rfl, rv M, (b.1, !b.2), (a.1, !a.2), rv U ++ y :: B, ?_, Or.inr ⟨?_, rfl⟩⟩
      · rw [h4]; simp [rv]
      · simp [lower, upper]

/-- in a stack every end touches at most one other end -/
theorem facing_unique {T : Stack α} (hT : (T.map Prod.fst).Nodup) {e f g : End α}
    (h : Facing T e f) (h' : Facing T e g) : f = g := by
  obtain ⟨A, x, y, B, h1, h2⟩ := h
  obtain ⟨A', x', y', B', h1', h2'⟩ := h'
  rw [List.nodup_iff_injective_getElem] at hT
  have key : ∀ (i j : ℕ) (a b : End α), T[i]? = some a → T[j]? = some b → a.1 = b.1 → i = j := by
    intro i j a b hi hj hab
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    have := hT (a₁ := ⟨i, by rw [List.length_map]; exact li⟩) (a₂ := ⟨j, by rw [List.length_map]; exact lj⟩) (by simpa using hab)
    simpa using this
  have a1 : T[A.length]? = some x := by simp [h1]
  have a2 : T[A.length + 1]? = some y := by simp [h1]
  have b1 : T[A'.length]? = some x' := by simp [h1']
  have b2 : T[A'.length + 1]? = some y' := by simp [h1']
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, h3⟩ <;> rcases h2' with ⟨h4, rfl⟩ | ⟨rfl, h4⟩
  · have := key _ _ _ _ a1 b1 (congrArg Prod.fst h4).symm
    rw [this, b2, Option.some_inj] at a2; rw [a2]
  · have := key _ _ _ _ a1 b2 (congrArg Prod.fst h4).symm
    rw [this, b2, Option.some_inj] at a1
    rw [a1] at h4; simp [upper, lower] at h4
    exact absurd (congrArg Prod.snd h4) (by simp)
  · have := key _ _ _ _ a2 b1 ((congrArg Prod.fst h3).trans (congrArg Prod.fst h4).symm)
    rw [this, b1, Option.some_inj] at a2
    rw [← h3, a2] at h4; simp [upper, lower] at h4
    exact absurd (congrArg Prod.snd h4) (by simp)
  · have := key _ _ _ _ a2 b2 ((congrArg Prod.fst h3).trans (congrArg Prod.fst h4).symm)
    have h5 : A.length = A'.length := by omega
    rw [h5, b1, Option.some_inj] at a1
    rw [a1]

theorem links_unique {T : Stack α} (hT : (T.map Prod.fst).Nodup) {e f g : End α}
    (h : s(e, f) ∈ links T) (h' : s(e, g) ∈ links T) : f = g := by
  have key : ∀ {e f}, s(e, f) ∈ links T → Facing T e f := by
    rintro e f ⟨a, b, h1, h2⟩
    rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exact h2.symm
  exact facing_unique hT (key h) (key h')

theorem nodup_turn {A B : Stack α} (h : ((A ++ B).map Prod.fst).Nodup) :
    ((rv A ++ B).map Prod.fst).Nodup := by
  have e : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
    simp [rv, List.map_reverse, Function.comp_def]
  rw [List.map_append] at h ⊢
  rw [e]
  exact (((List.reverse_perm _).append_right _).nodup_iff).2 h

theorem run_keep {r : Row α} {T T' : Stack α} (h : RunS r T T') (hT : (T.map Prod.fst).Nodup)
    (hr : (r.map cut).Nodup) (hc : cuts r ⊆ links T) : ∀ l ∈ links T, l ∉ cuts r → l ∈ links T' := by
  induction h with
  | nil T => exact fun l h _ => h
  | @cons r T' A B x y h ih =>
    rw [List.map_cons, List.nodup_cons] at hr
    have hT1 : ((rv (A ++ [x]) ++ y :: B).map Prod.fst).Nodup := nodup_turn (by simpa using hT)
    have hc1 : cuts r ⊆ links (rv (A ++ [x]) ++ y :: B) := by
      rintro l ⟨v, hv, rfl⟩
      refine links_turn A B x y (hc ⟨v, List.mem_cons_of_mem _ hv, rfl⟩) fun e => hr.1 ?_
      exact List.mem_map.2 ⟨v, hv, e⟩
    intro l hl hn
    refine ih hT1 hr.2 hc1 l (links_turn A B x y hl fun e => hn ⟨_, List.mem_cons_self, e⟩) ?_
    rintro ⟨v, hv, e⟩
    exact hn ⟨v, List.mem_cons_of_mem _ hv, e⟩

/-- **What a row does.** All links of the stack that the row does not cut are kept, and all contacts of the
row are made. -/
theorem run_links {r : Row α} {T T' : Stack α} (h : RunS r T T') (hT : (T.map Prod.fst).Nodup)
    (hr : (r.map cut).Nodup) (hc : cuts r ⊆ links T) :
    (∀ l ∈ links T, l ∉ cuts r → l ∈ links T') ∧ ∀ l ∈ contacts r, l ∈ links T' := by
  induction h with
  | nil T => exact ⟨fun l h _ => h, by simp [contacts]⟩
  | @cons r T' A B x y h ih =>
    rw [List.map_cons, List.nodup_cons] at hr
    have hT1 : ((rv (A ++ [x]) ++ y :: B).map Prod.fst).Nodup := nodup_turn (by simpa using hT)
    have hc1 : cuts r ⊆ links (rv (A ++ [x]) ++ y :: B) := by
      rintro l ⟨v, hv, rfl⟩
      refine links_turn A B x y (hc ⟨v, List.mem_cons_of_mem _ hv, rfl⟩) fun e => hr.1 ?_
      exact List.mem_map.2 ⟨v, hv, e⟩
    obtain ⟨i1, i2⟩ := ih hT1 hr.2 hc1
    refine ⟨fun l hl hn => ?_, fun l hl => ?_⟩
    · refine i1 l (links_turn A B x y hl fun e => hn ⟨_, List.mem_cons_self, e⟩) ?_
      rintro ⟨v, hv, e⟩
      exact hn ⟨v, List.mem_cons_of_mem _ hv, e⟩
    · cases r with
      | nil => simp [contacts] at hl
      | cons v' r =>
        rcases List.mem_cons.1 hl with rfl | hl
        · -- the contact made by the next visit
          generalize hU : rv (A ++ [x]) ++ y :: B = U at h hT1 hc1 i1
          cases h with
          | cons A' B' x' y' h' =>
            -- after that visit the output of this one touches the next input
            have hr2 := hr.2
            rw [List.map_cons, List.nodup_cons] at hr2
            have hT2 : ((rv (A' ++ [x']) ++ y' :: B').map Prod.fst).Nodup :=
              nodup_turn (by simpa using hT1)
            have hin : s(lower x, y') ∈ links (rv (A' ++ [x']) ++ y' :: B') := by
              have hh : ∃ M, A' ++ [x'] = lower x :: M := by
                have : (A' ++ x' :: y' :: B').head? = some (lower x) := by
                  rw [← hU]; simp [rv, lower]
                cases A' with
                | nil => simp at this; exact ⟨[], by simp [this]⟩
                | cons a A' => simp at this; exact ⟨A' ++ [x'], by simp [this]⟩
              obtain ⟨M, hM⟩ := hh
              rw [hM]
              refine ⟨_, _, rfl, rv M, ((lower x).1, !(lower x).2), y', B', by simp [rv], Or.inl ⟨?_, rfl⟩⟩
              simp [lower]
            have hc2 : cuts r ⊆ links (rv (A' ++ [x']) ++ y' :: B') := by
              rintro l ⟨v, hv, rfl⟩
              refine links_turn A' B' x' y' (hc1 ⟨v, List.mem_cons_of_mem _ hv, rfl⟩) fun e => hr2.1 ?_
              exact List.mem_map.2 ⟨v, hv, e⟩
            refine run_keep h' hT2 hr2.2 hc2 _ hin ?_
            rintro ⟨v, hv, e⟩
            -- a later cut there would be the cut just made
            have h1 : s(lower x, y') ∈ links (A ++ x :: y :: B) := by
              have e : s(lower x, y') = cut v := e
              rw [e]
              exact hc ⟨v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), rfl⟩
            have h2 : s(lower x, y) ∈ links (A ++ x :: y :: B) :=
              ⟨_, _, rfl, A, x, y, B, rfl, Or.inl ⟨rfl, rfl⟩⟩
            obtain rfl := links_unique hT h1 h2
            refine hr.1 (List.mem_map.2 ⟨v, List.mem_cons_of_mem _ hv, ?_⟩)
            exact e.symm.trans Sym2.eq_swap
        · exact i2 l hl

/-- The result of a run realizes the links prescribed for the state after the row. -/
theorem run_realizes {G : Links α} {r : Row α} {T T' : Stack α} (h : RunS r T T')
    (hT : (T.map Prod.fst).Nodup) (hr : (r.map cut).Nodup) (hc : cuts r ⊆ G) (hG : Realizes T G) :
    Realizes T' (perform G r) := by
  obtain ⟨h1, h2⟩ := run_links h hT hr (hc.trans hG)
  rintro l (⟨hl, hn⟩ | hl)
  · exact h1 l (hG hl) hn
  · exact h2 l hl

/-- a check of the definitions: two cuts on one piece, joined at their left ends, right cut first -/
example : Works (α := Fin 3) {s((0, false), (1, true)), s((1, false), (2, true))}
    [((2, true), (1, false)), ((0, false), (1, true))] ∧
    contacts (α := Fin 3) [((2, true), (1, false)), ((0, false), (1, true))] =
      [s((1, false), (0, false))] := by
  refine ⟨⟨?_, [(0, true), (1, true), (2, true)], [(1, true), (0, false), (2, true)], ?_, ?_, ?_⟩, rfl⟩
  · rintro l ⟨v, hv, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · right; exact Sym2.eq_swap
    · left; rfl
  · exact ⟨by decide, by decide⟩
  · rintro l (rfl | rfl)
    · exact ⟨_, _, rfl, [], (0, true), (1, true), [(2, true)], rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, rfl, [(0, true)], (1, true), (2, true), [], rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact RunS.cons [(0, true)] [] (1, true) (2, true)
      (RunS.cons [] [(2, true)] (1, false) (0, false) (RunS.nil _))

end Pancake.FT
