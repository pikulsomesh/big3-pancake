import PancakeBounds.FourThirds

/-!
# Rows on real stacks: cutting out, gluing, and joining

Towards `Batching → Joining` (Lemma 3 of Qin, Sun and Wang, arXiv 2612.29200). This file has the facts
about stacks that are needed there:

* a row that works still works when only the pieces it touches are looked at (`works_local`);
* rows on different pieces can be run one after another as one row (`works_flatten`);
* extra links do no harm if none of them lies between two cuts of the row (`works_extend`);
* two stacks that share all but `k` links are at most `3 k + 3` flips apart (`near_sort`).
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

/-! ### Links of a list -/

theorem links_iff {T : Stack α} {l : Sym2 (End α)} :
    l ∈ links T ↔ ∃ A x y B, T = A ++ x :: y :: B ∧ l = s(lower x, y) := by
  constructor
  · rintro ⟨e, f, rfl, A, x, y, B, h, h2⟩
    refine ⟨A, x, y, B, h, ?_⟩
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rintro ⟨A, x, y, B, h, rfl⟩
    exact ⟨_, _, rfl, A, x, y, B, h, Or.inl ⟨rfl, rfl⟩⟩

theorem links_append_left {A : Stack α} (B : Stack α) {l} (h : l ∈ links A) : l ∈ links (A ++ B) := by
  obtain ⟨U, x, y, V, rfl, rfl⟩ := links_iff.1 h
  exact links_iff.2 ⟨U, x, y, V ++ B, by simp, rfl⟩

theorem links_append_right (A : Stack α) {B : Stack α} {l} (h : l ∈ links B) : l ∈ links (A ++ B) := by
  obtain ⟨U, x, y, V, rfl, rfl⟩ := links_iff.1 h
  exact links_iff.2 ⟨A ++ U, x, y, V, by simp, rfl⟩

theorem lower_lower (x : End α) : lower (lower x) = x := by simp [lower]

theorem links_rv_sub {A : Stack α} {l} (h : l ∈ links A) : l ∈ links (rv A) := by
  obtain ⟨U, x, y, V, rfl, rfl⟩ := links_iff.1 h
  refine links_iff.2 ⟨rv V, lower y, lower x, rv U, by simp [rv, lower], ?_⟩
  rw [lower_lower]; exact Sym2.eq_swap

/-- a link of `A ++ B` is a link of `A`, of `B`, or the one between them -/
theorem links_append {A B : Stack α} {l} (h : l ∈ links (A ++ B)) :
    l ∈ links A ∨ l ∈ links B ∨ ∃ A' x y B', A = A' ++ [x] ∧ B = y :: B' ∧ l = s(lower x, y) := by
  obtain ⟨U, x, y, V, h1, rfl⟩ := links_iff.1 h
  have h1 : A ++ B = (U ++ [x]) ++ (y :: V) := by simpa using h1
  rcases List.append_eq_append_iff.1 h1 with ⟨M, h4, h5⟩ | ⟨M, h4, h5⟩
  · rcases List.eq_nil_or_concat M with rfl | ⟨M', z, rfl⟩
    · right; right
      exact ⟨U, x, y, V, by simpa using h4.symm, by simpa using h5, rfl⟩
    · right; left
      have h6 : U ++ [x] = (A ++ M') ++ [z] := by simpa using h4
      have : x = z := by simpa using (List.append_inj' h6 rfl).2
      subst this
      exact links_iff.2 ⟨M', x, y, V, by simp [h5], rfl⟩
  · cases M with
    | nil =>
      right; right
      exact ⟨U, x, y, V, by simpa using h4, by simpa using h5.symm, rfl⟩
    | cons m M =>
      simp only [List.cons_append, List.cons.injEq] at h5
      obtain ⟨rfl, h5⟩ := h5
      left
      exact links_iff.2 ⟨U, x, y, M, by simp [h4], rfl⟩

theorem links_mem {T : Stack α} {e f : End α} (h : s(e, f) ∈ links T) :
    e.1 ∈ T.map Prod.fst ∧ f.1 ∈ T.map Prod.fst := by
  obtain ⟨A, x, y, B, rfl, h2⟩ := links_iff.1 h
  rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lower]

theorem links_filter (p : α → Bool) {T : Stack α} {e f : End α} (h : s(e, f) ∈ links T)
    (he : p e.1 = true) (hf : p f.1 = true) : s(e, f) ∈ links (T.filter fun x => p x.1) := by
  obtain ⟨A, x, y, B, rfl, h2⟩ := links_iff.1 h
  have : p x.1 = true ∧ p y.1 = true := by
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he, hf⟩
    · exact ⟨hf, he⟩
  refine links_iff.2 ⟨A.filter fun x => p x.1, x, y, B.filter fun x => p x.1, ?_, h2⟩
  simp [List.filter_cons, this.1, this.2]

/-- putting something between `A` and `B` only loses the link there -/
theorem links_insert {A B : Stack α} (W : Stack α) {l} (h : l ∈ links (A ++ B))
    (hb : ∀ A' x y B', A = A' ++ [x] → B = y :: B' → l ≠ s(lower x, y)) : l ∈ links (A ++ (W ++ B)) := by
  rcases links_append h with h | h | ⟨A', x, y, B', h1, h2, h3⟩
  · exact links_append_left _ h
  · exact links_append_right _ (links_append_right _ h)
  · exact absurd h3 (hb _ _ _ _ h1 h2)

theorem rv_filter (p : α → Bool) (A : Stack α) :
    (rv A).filter (fun x => p x.1) = rv (A.filter fun x => p x.1) := by
  simp only [rv, List.filter_reverse, List.filter_map]
  rfl

theorem rv_map_fst (A : Stack α) : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
  simp [rv, List.map_reverse, Function.comp_def]

theorem mem_rv_fst {A : Stack α} {a : α} : a ∈ (rv A).map Prod.fst ↔ a ∈ A.map Prod.fst := by
  rw [rv_map_fst, List.mem_reverse]

/-! ### Runs -/

theorem run_perm' {r : Row α} {T T' : Stack α} (h : RunS r T T') :
    (T'.map Prod.fst).Perm (T.map Prod.fst) := by
  induction h with
  | nil T => exact .refl _
  | cons A B x y _ ih =>
    refine ih.trans ?_
    rw [List.map_append, rv_map_fst]
    have : (A ++ x :: y :: B).map Prod.fst = (A ++ [x]).map Prod.fst ++ (y :: B).map Prod.fst := by simp
    rw [this]
    exact (List.reverse_perm _).append_right _

theorem Full.of_perm {T T' : Stack α} (h : Full T) (p : (T'.map Prod.fst).Perm (T.map Prod.fst)) :
    Full T' := ⟨p.nodup_iff.2 h.1, fun a => p.mem_iff.2 (h.2 a)⟩

theorem RunS.full {r : Row α} {T T' : Stack α} (h : RunS r T T') (hT : Full T) : Full T' :=
  hT.of_perm (run_perm' h)

theorem run_below {r : Row α} {T T' : Stack α} (h : RunS r T T') (Z : Stack α) :
    RunS r (T ++ Z) (T' ++ Z) := by
  induction h with
  | nil T => exact .nil _
  | cons A B x y _ ih =>
    have := RunS.cons A (B ++ Z) x y (by simpa using ih)
    simpa using this

theorem run_append {r r' : Row α} {T T' T'' : Stack α} (h : RunS r T T') (h' : RunS r' T' T'') :
    RunS (r ++ r') T T'' := by
  induction h with
  | nil T => exact h'
  | cons A B x y _ ih => exact RunS.cons A B x y (ih h')

theorem run_filter (p : α → Bool) {r : Row α} {T T' : Stack α} (h : RunS r T T')
    (hp : ∀ v ∈ r, p v.1.1 = true ∧ p v.2.1 = true) :
    RunS r (T.filter fun x => p x.1) (T'.filter fun x => p x.1) := by
  induction h with
  | nil T => exact .nil _
  | cons A B x y _ ih =>
    have h1 := hp _ List.mem_cons_self
    have hy : p y.1 = true := h1.1
    have hx : p x.1 = true := h1.2
    have := ih fun v hv => hp v (List.mem_cons_of_mem _ hv)
    rw [List.filter_append, rv_filter, List.filter_append] at this
    simp only [List.filter_cons, hx, hy, if_true, List.filter_nil] at this
    have := RunS.cons _ _ x y this
    simpa [List.filter_cons, hx, hy] using this

/-- **Inserting.** A row still runs when something is put into the stack at a place it does not cut. -/
theorem run_insert {r : Row α} {T T' : Stack α} (h : RunS r T T') : ∀ (A W B : Stack α), T = A ++ B →
    (T.map Prod.fst).Nodup → (r.map cut).Nodup → cuts r ⊆ links T →
    (∀ A' x y B', A = A' ++ [x] → B = y :: B' → s(lower x, y) ∉ cuts r) →
    ∃ T'', RunS r (A ++ (W ++ B)) T'' := by
  induction h with
  | nil T => intro A W B _ _ _ _ _; exact ⟨_, .nil _⟩
  | @cons r T' A₀ B₀ x y h ih =>
    intro A W B hT hn hr hc hb
    rw [List.map_cons, List.nodup_cons] at hr
    have hn1 : ((rv (A₀ ++ [x]) ++ y :: B₀).map Prod.fst).Nodup := nodup_turn (by simpa using hn)
    have hc1 : cuts r ⊆ links (rv (A₀ ++ [x]) ++ y :: B₀) := by
      rintro l ⟨v, hv, rfl⟩
      refine links_turn A₀ B₀ x y (hc ⟨v, List.mem_cons_of_mem _ hv, rfl⟩) fun e => hr.1 ?_
      exact List.mem_map.2 ⟨v, hv, e⟩
    have hxy : s(lower x, y) ∈ links (A₀ ++ x :: y :: B₀) := links_iff.2 ⟨A₀, x, y, B₀, rfl, rfl⟩
    have hb' : ∀ A' x' y' B', A = A' ++ [x'] → B = y' :: B' → s(lower x', y') ∉ cuts r :=
      fun A' x' y' B' h1 h2 ⟨v, hv, e⟩ => hb A' x' y' B' h1 h2 ⟨v, List.mem_cons_of_mem _ hv, e⟩
    have hT1 : (A₀ ++ [x]) ++ (y :: B₀) = A ++ B := by simpa using hT
    rcases List.append_eq_append_iff.1 hT1 with ⟨M, h4, h5⟩ | ⟨M, h4, h5⟩
    · cases M with
      | nil =>
        exfalso
        exact hb A₀ x y B₀ (by simpa using h4) (by simpa using h5.symm)
          ⟨_, List.mem_cons_self, Sym2.eq_swap⟩
      | cons m M =>
        -- the place lies below the cut
        simp only [List.cons_append, List.cons.injEq] at h5
        obtain ⟨rfl, h5⟩ := h5
        have hlast : ∀ A' x', rv (A₀ ++ [x]) ++ y :: M = A' ++ [x'] → ∃ A'', A = A'' ++ [x'] := by
          intro A' x' e
          rcases List.eq_nil_or_concat M with rfl | ⟨M', z, rfl⟩
          · have := (List.append_inj' e rfl).2
            simp only [List.cons.injEq, and_true] at this
            exact ⟨A₀ ++ [x], by rw [h4, this]⟩
          · have e : (rv (A₀ ++ [x]) ++ y :: M') ++ [z] = A' ++ [x'] := by simpa using e
            have := (List.append_inj' e rfl).2
            simp only [List.cons.injEq, and_true] at this
            exact ⟨A₀ ++ [x] ++ y :: M', by rw [h4, ← this]; simp⟩
        obtain ⟨T'', h6⟩ := ih (rv (A₀ ++ [x]) ++ y :: M) W B (by simp [h5]) hn1 hr.2 hc1 (by
          intro A' x' y' B' e1 e2
          obtain ⟨A'', e3⟩ := hlast A' x' e1
          exact hb' _ _ _ _ e3 e2)
        refine ⟨T'', ?_⟩
        have := RunS.cons A₀ (M ++ (W ++ B)) x y (by simpa using h6)
        rw [h4]; simpa using this
    · -- the place lies above the cut
      rcases List.eq_nil_or_concat M with rfl | ⟨M', z, rfl⟩
      · exfalso
        exact hb A₀ x y B₀ (by simpa using h4.symm) (by simpa using h5)
          ⟨_, List.mem_cons_self, Sym2.eq_swap⟩
      · have h6 : A₀ ++ [x] = (A ++ M') ++ [z] := by simpa using h4
        have hz : x = z := by simpa using (List.append_inj' h6 rfl).2
        have hA : A₀ = A ++ M' := (List.append_inj' h6 rfl).1
        subst hz
        have hT2 : rv (A₀ ++ [x]) ++ y :: B₀ = rv (M' ++ [x]) ++ (rv A ++ y :: B₀) := by
          rw [hA]; simp [rv]
        obtain ⟨T'', h7⟩ := ih (rv (M' ++ [x])) (rv W) (rv A ++ y :: B₀) hT2 hn1 hr.2 hc1 (by
          intro A' x' y' B' e1 e2
          cases hA' : A with
          | nil =>
            subst hA'
            simp only [rv, List.map_nil, List.reverse_nil, List.nil_append, List.cons.injEq] at e2
            obtain ⟨rfl, rfl⟩ := e2
            rintro ⟨v, hv, e⟩
            have h8 : s(lower x', y) ∈ links (A₀ ++ x :: y :: B₀) := by
              rw [e]; exact hc ⟨v, List.mem_cons_of_mem _ hv, rfl⟩
            have h9 := links_unique hn (e := y) (by rw [Sym2.eq_swap]; exact h8)
              (by rw [Sym2.eq_swap]; exact hxy)
            rw [h9] at e
            exact hr.1 (List.mem_map.2 ⟨v, hv, e.symm.trans Sym2.eq_swap⟩)
          | cons a A1 =>
            rcases List.eq_nil_or_concat A with h0 | ⟨A2, a', h0⟩
            · rw [h0] at hA'; cases hA'
            · have e3 : rv A = lower a' :: rv A2 := by rw [h0]; simp [rv, lower]
              rw [e3, List.cons_append, List.cons.injEq] at e2
              have e4 : ∃ M2, M' ++ [x] = lower x' :: M2 := by
                have : rv (rv (M' ++ [x])) = rv (A' ++ [x']) := by rw [e1]
                rw [rv_rv] at this
                exact ⟨rv A', by rw [this]; simp [rv, lower]⟩
              obtain ⟨M2, e4⟩ := e4
              have := hb' A2 a' (lower x') (M2 ++ y :: B₀) (by simpa using h0) (by
                rw [h5, List.concat_eq_append, ← List.cons_append, ← e4])
              rw [← e2.1]
              rwa [Sym2.eq_swap] at this)
        refine ⟨T'', ?_⟩
        have := RunS.cons (A ++ (W ++ M')) B₀ x y (T' := T'') (r := r) (by
          have e : rv (A ++ (W ++ M') ++ [x]) ++ y :: B₀ =
              rv (M' ++ [x]) ++ (rv W ++ (rv A ++ y :: B₀)) := by simp [rv]
          rw [e]; exact h7)
        rw [h5]; simpa using this

/-! ### Pieces -/

theorem SamePiece.refl' {G : Links α} (a : α) : SamePiece G a a := Relation.EqvGen.refl a
theorem SamePiece.symm' {G : Links α} {a b : α} (h : SamePiece G a b) : SamePiece G b a :=
  Relation.EqvGen.symm _ _ h
theorem SamePiece.trans' {G : Links α} {a b c : α} (h : SamePiece G a b) (h' : SamePiece G b c) :
    SamePiece G a c := Relation.EqvGen.trans _ _ _ h h'
theorem SamePiece.link {G : Links α} {e f : End α} (h : s(e, f) ∈ G) : SamePiece G e.1 f.1 :=
  Relation.EqvGen.rel _ _ ⟨e.2, f.2, h⟩

/-- a set closed under links is a union of pieces -/
theorem SamePiece.closed {G : Links α} (V : α → Prop)
    (hV : ∀ e f : End α, s(e, f) ∈ G → V e.1 → V f.1) {a b : α} (h : SamePiece G a b) : V a ↔ V b := by
  induction h with
  | rel a b h =>
    obtain ⟨s, t, h⟩ := h
    exact ⟨hV (a, s) (b, t) h, hV (b, t) (a, s) (by rwa [Sym2.eq_swap])⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

theorem SamePiece.mono {G H : Links α} (h : G ⊆ H) {a b : α} (hab : SamePiece G a b) :
    SamePiece H a b := by
  induction hab with
  | rel a b h' => obtain ⟨s, t, h'⟩ := h'; exact Relation.EqvGen.rel _ _ ⟨s, t, h h'⟩
  | refl a => exact .refl' a
  | symm _ _ _ ih => exact ih.symm'
  | trans _ _ _ _ _ h1 h2 => exact h1.trans' h2

theorem Meet.symm' {G : Links α} {r r' : Row α} (h : Meet G r r') : Meet G r' r := by
  obtain ⟨v, hv, v', hv', h⟩ := h
  exact ⟨v', hv', v, hv, h.symm'⟩

/-- where a prescribed link is missing, no piece passes -/
theorem split_closed {A B : Stack α} {x y : End α} {G : Links α}
    (hG : G ⊆ links (A ++ x :: y :: B)) (hn : ((A ++ x :: y :: B).map Prod.fst).Nodup)
    (hl : s(lower x, y) ∉ G) {a b : α} (h : SamePiece G a b) :
    a ∈ (A ++ [x]).map Prod.fst ↔ b ∈ (A ++ [x]).map Prod.fst := by
  have e0 : A ++ x :: y :: B = (A ++ [x]) ++ y :: B := by simp
  have key : ∀ e f : End α, s(e, f) ∈ G → e.1 ∈ (A ++ [x]).map Prod.fst → f.1 ∈ (A ++ [x]).map Prod.fst := by
    intro e f hef he
    have h1 := hG hef
    rw [e0] at h1 hn
    rcases links_append h1 with h1 | h1 | ⟨A', x', y', B', h1, h2, h3⟩
    · exact (links_mem h1).2
    · rw [List.map_append, List.nodup_append] at hn
      exact absurd rfl (hn.2.2 _ he _ (links_mem h1).1)
    · have := (List.append_inj' h1 rfl).2
      simp only [List.cons.injEq, and_true] at this
      simp only [List.cons.injEq] at h2
      rw [h3, ← this, ← h2.1] at hef
      exact absurd hef hl
  exact h.closed (fun a => a ∈ (A ++ [x]).map Prod.fst) key

theorem full_glue (p : α → Bool) {T T' : Stack α} (h : Full T) (h' : Full T') :
    Full (T.filter (fun x => p x.1) ++ T'.filter fun x => !p x.1) := by
  have e : ∀ (q : α → Bool) (T : Stack α), (T.filter fun x => q x.1).map Prod.fst = (T.map Prod.fst).filter q := by
    intro q T; rw [List.filter_map]; rfl
  refine ⟨?_, fun a => ?_⟩
  · rw [List.map_append, e p, e (fun a => !p a), List.nodup_append]
    refine ⟨h.1.filter _, h'.1.filter _, fun a ha b hb hab => ?_⟩
    subst hab
    have := (List.mem_filter.1 ha).2
    have := (List.mem_filter.1 hb).2
    simp_all
  · rw [List.map_append, e p, e (fun a => !p a), List.mem_append, List.mem_filter, List.mem_filter]
    cases hp : p a
    · exact Or.inr ⟨h'.2 a, by simp⟩
    · exact Or.inl ⟨h.2 a, rfl⟩

/-! ### Rows that work -/

/-- **A row only depends on the pieces it touches.** -/
theorem works_local {X Y : Links α} {r : Row α} (V : α → Prop)
    (hV : ∀ v ∈ r, V v.1.1 ∧ V v.2.1) (hX : ∃ T, Full T ∧ Realizes T X) (hc : cuts r ⊆ X)
    (hl : ∀ e f : End α, s(e, f) ∈ X → V e.1 → s(e, f) ∈ Y ∧ V f.1) (hw : Works Y r) : Works X r := by
  classical
  obtain ⟨-, T, T', hT, hG, hr⟩ := hw
  obtain ⟨S, hS, hR⟩ := hX
  let p : α → Bool := fun a => decide (V a)
  refine ⟨hc, _, _, full_glue p hT hS, ?_, run_below (run_filter p hr fun v hv => ?_) _⟩
  · intro l
    induction l with
    | h e f =>
      intro h
      by_cases he : V e.1
      · obtain ⟨h1, h2⟩ := hl e f h he
        exact links_append_left _ (links_filter p (hG h1) (by simpa [p]) (by simpa [p]))
      · have hf : ¬ V f.1 := fun hf => he (hl f e (by rwa [Sym2.eq_swap]) hf).2
        exact links_append_right _ (links_filter (fun a => !p a) (hR h) (by simpa [p]) (by simpa [p]))
  · simpa [p] using hV v hv

theorem cut_mem {r : Row α} {v : Visit α} (h : v ∈ r) : cut v ∈ cuts r := ⟨v, h, rfl⟩

theorem piece_cut {G : Links α} {r : Row α} (h : cuts r ⊆ G) {v : Visit α} (hv : v ∈ r) :
    SamePiece G v.1.1 v.2.1 := .link (h (cut_mem hv))

theorem works_mono {X Y : Links α} (h : X ⊆ Y) {r : Row α} (hc : cuts r ⊆ X) (hw : Works Y r) :
    Works X r := by
  obtain ⟨-, T, T', h1, h2, h3⟩ := hw
  exact ⟨hc, T, T', h1, h.trans h2, h3⟩

theorem works_append {X : Links α} {r r' : Row α} (h : Works X r) (h' : Works X r')
    (hm : ¬ Meet X r r') (hn : (r'.map cut).Nodup) : Works X (r ++ r') := by
  classical
  obtain ⟨hc, T, T', hT, hG, hr⟩ := h
  obtain ⟨hc', S, S', hS, hG', hr'⟩ := h'
  let p : α → Bool := fun a => decide (∃ v ∈ r, SamePiece X v.1.1 a)
  have hp : ∀ e f : End α, s(e, f) ∈ X → p e.1 = p f.1 := by
    intro e f hef
    have := SamePiece.link hef
    simp only [p, decide_eq_decide]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h.trans' this⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h.trans' this.symm'⟩⟩
  have h1 : ∀ v ∈ r, p v.1.1 = true ∧ p v.2.1 = true := by
    intro v hv
    simp only [p, decide_eq_true_eq]
    exact ⟨⟨v, hv, .refl' _⟩, ⟨v, hv, piece_cut hc hv⟩⟩
  have h2 : ∀ v ∈ r', p v.1.1 = false ∧ p v.2.1 = false := by
    intro v hv
    simp only [p, decide_eq_false_iff_not]
    exact ⟨fun ⟨u, hu, h⟩ => hm ⟨u, hu, v, hv, h⟩,
      fun ⟨u, hu, h⟩ => hm ⟨u, hu, v, hv, h.trans' (piece_cut hc' hv).symm'⟩⟩
  have hF := full_glue p hT hS
  have h3 := run_below (run_filter p hr h1) (S.filter fun x => !p x.1)
  have h4 := run_filter (fun a => !p a) hr' (fun v hv => by simp [h2 v hv])
  have h5 : cuts r' ⊆ links (S.filter fun x => !p x.1) := by
    rintro _ ⟨v, hv, rfl⟩
    exact links_filter (fun a => !p a) (hG' (hc' (cut_mem hv))) (by simp [h2 v hv]) (by simp [h2 v hv])
  have h6 : ((S.filter fun x => !p x.1).map Prod.fst).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) hS.1
  obtain ⟨T'', h7⟩ := run_insert h4 [] (T'.filter fun x => p x.1) _ rfl h6 hn h5
    (by intro A' x y B' h; simp at h)
  refine ⟨?_, _, T'', hF, ?_, run_append h3 (by simpa using h7)⟩
  · rintro _ ⟨v, hv, rfl⟩
    rcases List.mem_append.1 hv with hv | hv
    · exact hc (cut_mem hv)
    · exact hc' (cut_mem hv)
  · intro l
    induction l with
    | h e f =>
      intro h
      have := hp e f h
      cases he : p e.1
      · exact links_append_right _ (links_filter (fun a => !p a) (hG' h) (by simp [he]) (by simp [← this, he]))
      · exact links_append_left _ (links_filter p (hG h) he (by simp [← this, he]))

/-- rows on different pieces can be run one after another, as one row -/
theorem works_flatten {X : Links α} (hX : ∃ T, Full T ∧ Realizes T X) : ∀ {C : List (Row α)},
    (∀ r ∈ C, Works X r) → (C.Pairwise fun r r' => ¬ Meet X r r') → (C.flatten.map cut).Nodup →
    Works X C.flatten := by
  intro C
  induction C with
  | nil =>
    intro _ _ _
    obtain ⟨T, h1, h2⟩ := hX
    exact ⟨by rintro _ ⟨v, hv, -⟩; simp at hv, T, T, h1, h2, .nil T⟩
  | cons r C ih =>
    intro h1 h2 h3
    rw [List.flatten_cons] at h3 ⊢
    rw [List.map_append, List.nodup_append] at h3
    rw [List.pairwise_cons] at h2
    refine works_append (h1 r List.mem_cons_self)
      (ih (fun r' h => h1 r' (List.mem_cons_of_mem _ h)) h2.2 h3.2.1) ?_ h3.2.1
    rintro ⟨v, hv, v', hv', h⟩
    obtain ⟨r', hr', hv'⟩ := List.mem_flatten.1 hv'
    exact h2.1 r' hr' ⟨v, hv, v', hv', h⟩

set_option maxHeartbeats 1600000 in
/-- **One extra link** that ties a piece without cuts to something else. -/
theorem works_tail {X : Links α} {r : Row α} {e f : End α}
    (hX' : ∃ T, Full T ∧ Realizes T (X ∪ {s(e, f)})) (hn : (r.map cut).Nodup)
    (hf : ¬ ∃ v ∈ r, SamePiece X f.1 v.1.1) (hw : Works X r) : Works (X ∪ {s(e, f)}) r := by
  classical
  by_cases hin : s(e, f) ∈ X
  · rwa [Set.union_eq_left.2 (by simpa using hin)]
  obtain ⟨S, hS, hR⟩ := hX'
  obtain ⟨hc, T, T', hT, hG, hr⟩ := hw
  have hefS : s(e, f) ∈ links S := hR (Or.inr rfl)
  have hfree : ∀ g, s(e, g) ∉ X := by
    intro g hg
    have := links_unique hS.1 hefS (hR (Or.inl hg))
    exact hin (this ▸ hg)
  have hfree' : ∀ g, s(f, g) ∉ X := by
    intro g hg
    have := links_unique hS.1 (by rw [Sym2.eq_swap]; exact hefS) (hR (Or.inl hg))
    exact hin (by rw [Sym2.eq_swap]; exact this ▸ hg)
  -- the two ends lie on different pieces
  have hdiff : ¬ SamePiece X f.1 e.1 := by
    intro h
    obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 hefS
    have h3 := split_closed (G := X) (h1 ▸ (Set.subset_union_left.trans hR)) (h1 ▸ hS.1) (h2 ▸ hin) h
    have hn' := h1 ▸ hS.1
    have e0 : (A ++ x :: y :: B) = (A ++ [x]) ++ (y :: B) := by simp
    rw [e0, List.map_append, List.nodup_append] at hn'
    have hy : y.1 ∉ (A ++ [x]).map Prod.fst := fun h => hn'.2.2 _ h _ (by simp) rfl
    have hx : (lower x).1 ∈ (A ++ [x]).map Prod.fst := by simp [lower]
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy (h3.2 hx)
    · exact hy (h3.1 hx)
  let p : α → Bool := fun a => decide (SamePiece X f.1 a)
  have hp : ∀ a b : End α, s(a, b) ∈ X → p a.1 = p b.1 := by
    intro a b hab
    have := SamePiece.link hab
    simp only [p, decide_eq_decide]
    exact ⟨fun h => h.trans' this, fun h => h.trans' this.symm'⟩
  have hpe : p e.1 = false := by simpa [p] using hdiff
  -- the piece of `f`, with `f` on top
  obtain ⟨W, hW1, Q, hW2⟩ : ∃ W, (W = (T.filter fun x => p x.1) ∨ W = rv (T.filter fun x => p x.1)) ∧
      ∃ Q, W = f :: Q := by
    obtain ⟨z, hz, hz1⟩ := List.mem_map.1 (hT.2 f.1)
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hz
    have hzp : p z.1 = true := by simp only [p, decide_eq_true_eq, hz1]; exact .refl' _
    by_cases hz2 : z.2 = f.2
    · have hzf : z = f := Prod.ext hz1 hz2
      subst hzf
      refine ⟨_, Or.inl rfl, Q.filter fun x => p x.1, ?_⟩
      rw [hPQ, List.filter_append, List.filter_cons, if_pos hzp]
      rcases List.eq_nil_or_concat P with rfl | ⟨P', x, rfl⟩
      · simp
      · have hP : P'.concat x ++ z :: Q = P' ++ x :: z :: Q := by simp
        rw [hP] at hPQ
        have : (P'.concat x).filter (fun x => p x.1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha hpa
          simp only [p, decide_eq_true_eq] at hpa
          have h3 := split_closed (G := X) (hPQ ▸ hG) (hPQ ▸ hT.1)
            (by rw [Sym2.eq_swap]; exact hfree' _) hpa
          have hn' := hPQ ▸ hT.1
          have e0 : (P' ++ x :: z :: Q) = (P' ++ [x]) ++ (z :: Q) := by simp
          rw [e0, List.map_append, List.nodup_append] at hn'
          have h4 : z.1 ∈ (P' ++ [x]).map Prod.fst :=
            h3.2 (List.mem_map.2 ⟨a, by simpa using ha, rfl⟩)
          exact hn'.2.2 _ h4 _ (by simp) rfl
        rw [this]; rfl
    · have hzf : lower z = f := by
        refine Prod.ext hz1 ?_
        simp only [lower]
        cases h1 : z.2 <;> cases h2 : f.2 <;> simp_all
      have hzf' : z = lower f := by rw [← hzf, lower_lower]
      refine ⟨_, Or.inr rfl, rv (P.filter fun x => p x.1), ?_⟩
      have : Q.filter (fun x => p x.1) = [] := by
        cases Q with
        | nil => rfl
        | cons y Q =>
          rw [List.filter_eq_nil_iff]
          intro a ha hpa
          simp only [p, decide_eq_true_eq] at hpa
          have h3 := split_closed (G := X) (hPQ ▸ hG) (hPQ ▸ hT.1) (by rw [hzf]; exact hfree' _) hpa
          have hn' := hPQ ▸ hT.1
          have e0 : (P ++ z :: y :: Q) = (P ++ [z]) ++ (y :: Q) := by simp
          rw [e0, List.map_append, List.nodup_append] at hn'
          have h4 : a.1 ∈ (P ++ [z]).map Prod.fst := h3.1 (by simp [hz1])
          exact hn'.2.2 _ h4 _ (List.mem_map.2 ⟨a, ha, rfl⟩) rfl
      rw [hPQ, List.filter_append, List.filter_cons, if_pos hzp, this, rv_append]
      rw [← hzf]; simp [rv, lower]
  have hWl : ∀ {l}, l ∈ links (T.filter fun x => p x.1) → l ∈ links W := by
    intro l hl
    rcases hW1 with h | h
    · rwa [h]
    · rw [h]; exact links_rv_sub hl
  have hWp : (W.map Prod.fst).Perm ((T.filter fun x => p x.1).map Prod.fst) := by
    rcases hW1 with h | h
    · rw [h]
    · rw [h, rv_map_fst]; exact List.reverse_perm _
  -- the rest, with `e` in it
  let N := T.filter fun x => !p x.1
  have hrp : ∀ v ∈ r, p v.1.1 = false ∧ p v.2.1 = false := by
    intro v hv
    have : p v.1.1 = false := by
      simp only [p, decide_eq_false_iff_not]
      exact fun h => hf ⟨v, hv, h⟩
    exact ⟨this, by rw [← hp _ _ (hc (cut_mem hv)), this]⟩
  have hN1 := run_filter (fun a => !p a) hr (fun v hv => by simp [hrp v hv])
  have hNl : ∀ a b : End α, s(a, b) ∈ X → p a.1 = false → s(a, b) ∈ links N := fun a b h h' =>
    links_filter (fun a => !p a) (hG h) (by simp [h']) (by simp [← hp a b h, h'])
  have hN2 : cuts r ⊆ links N := by
    rintro _ ⟨v, hv, rfl⟩
    exact hNl _ _ (hc (cut_mem hv)) (hrp v hv).1
  have hN3 : (N.map Prod.fst).Nodup := List.Nodup.sublist (List.filter_sublist.map _) hT.1
  -- a general way to finish
  have fin : ∀ A B W', N = A ++ B → (∀ {l}, l ∈ links W → l ∈ links W') →
      (W'.map Prod.fst).Perm (W.map Prod.fst) → s(e, f) ∈ links (A ++ (W' ++ B)) →
      (∀ A' x y B', A = A' ++ [x] → B = y :: B' → s(lower x, y) ∉ X) → Works (X ∪ {s(e, f)}) r := by
    intro A B W' hAB hl hperm hnew hb
    obtain ⟨T'', h1⟩ := run_insert hN1 A W' B hAB hN3 hn hN2
      (fun A' x y B' h1 h2 h => hb A' x y B' h1 h2 (hc h))
    refine ⟨hc.trans Set.subset_union_left, _, T'', ?_, ?_, h1⟩
    · refine (full_glue p hT hT).of_perm ?_
      have : (A ++ (W' ++ B)).Perm (W' ++ (A ++ B)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      refine (this.map _).trans ?_
      rw [← hAB, List.map_append, List.map_append]
      exact (hperm.trans hWp).append_right _
    · rintro l (hl' | rfl)
      · induction l with
        | h a b =>
          cases ha : p a.1
          · refine links_insert W' (hAB ▸ hNl a b hl' ha) ?_
            intro A' x y B' h1 h2 h3
            exact hb A' x y B' h1 h2 (h3 ▸ hl')
          · refine links_append_right _ (links_append_left _ (hl (hWl ?_)))
            exact links_filter p (hG hl') ha (by rw [← hp a b hl', ha])
      · exact hnew
  obtain ⟨z, hz, hz1⟩ := List.mem_map.1 (hT.2 e.1)
  have hzN : z ∈ N := List.mem_filter.2 ⟨hz, by simp [hz1, hpe]⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hzN
  by_cases hz2 : z.2 = e.2
  · have hze : z = e := Prod.ext hz1 hz2
    subst hze
    refine fin A (z :: B) (rv W) hAB links_rv_sub (by rw [rv_map_fst]; exact List.reverse_perm _) ?_ ?_
    · refine links_append_right _ (links_iff.2 ⟨rv Q, lower f, z, B, ?_, ?_⟩)
      · rw [hW2]; simp [rv, lower]
      · rw [lower_lower]; exact Sym2.eq_swap
    · intro A' x y B' _ h2
      simp only [List.cons.injEq] at h2
      rw [← h2.1, Sym2.eq_swap]; exact hfree _
  · have hze : lower z = e := by
      refine Prod.ext hz1 ?_
      simp only [lower]
      cases h1 : z.2 <;> cases h2 : e.2 <;> simp_all
    refine fin (A ++ [z]) B W (by simpa using hAB) (fun h => h) (.refl _) ?_ ?_
    · refine links_iff.2 ⟨A, z, f, Q ++ B, by rw [hW2]; simp, by rw [hze]⟩
    · intro A' x y B' h1 _
      have := (List.append_inj' h1 rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [← this, hze]; exact hfree _

theorem links_finite (T : Stack α) : (links T).Finite := by
  classical
  have : links T ⊆ (fun z : End α × End α => s(lower z.1, z.2)) '' ({x | x ∈ T} ×ˢ {x | x ∈ T}) := by
    intro l h
    obtain ⟨A, x, y, B, rfl, rfl⟩ := links_iff.1 h
    exact ⟨(x, y), by simp, rfl⟩
  exact ((T.finite_toSet.prod T.finite_toSet).image _).subset this

/-- **Extra links do no harm** if none of them lies between two cuts of the row. -/
theorem works_extend {H : Links α} (hH : ∃ T, Full T ∧ Realizes T H) {r : Row α}
    (hn : (r.map cut).Nodup) : ∀ (n : ℕ) {X : Links α}, (H \ X).ncard = n → X ⊆ H →
    (∀ e f : End α, s(e, f) ∈ H → s(e, f) ∉ X → ¬ ((∃ v ∈ r, SamePiece (H \ {s(e, f)}) e.1 v.1.1) ∧
      ∃ v ∈ r, SamePiece (H \ {s(e, f)}) f.1 v.1.1)) → Works X r → Works H r := by
  obtain ⟨S, hS, hR⟩ := hH
  have hfin : H.Finite := (links_finite S).subset hR
  intro n
  induction n with
  | zero =>
    intro X h hX _ hw
    have : H ⊆ X := by
      rwa [Set.ncard_eq_zero (hfin.subset Set.sdiff_subset), Set.sdiff_eq_empty] at h
    rwa [Set.Subset.antisymm this hX]
  | succ n ih =>
    intro X h hX hb hw
    obtain ⟨l, hl⟩ : (H \ X).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have step : Works (X ∪ {l}) r := by
      induction l with
      | h e f =>
        have hsub : X ∪ {s(e, f)} ⊆ H := Set.union_subset hX (by simpa using hl.1)
        have hX2 : X ⊆ H \ {s(e, f)} := fun a ha => ⟨hX ha, fun h => hl.2 (h ▸ ha)⟩
        have h1 := hb e f hl.1 hl.2
        by_cases hf : ∃ v ∈ r, SamePiece X f.1 v.1.1
        · have he : ¬ ∃ v ∈ r, SamePiece X e.1 v.1.1 := fun ⟨v, hv, h⟩ =>
            h1 ⟨⟨v, hv, h.mono hX2⟩, hf.imp fun v h => ⟨h.1, h.2.mono hX2⟩⟩
          rw [Sym2.eq_swap] at hsub ⊢
          exact works_tail ⟨S, hS, hsub.trans hR⟩ hn he hw
        · exact works_tail ⟨S, hS, hsub.trans hR⟩ hn hf hw
    refine ih ?_ (Set.union_subset hX (by simpa using hl.1)) (fun e f h1 h2 => ?_) step
    · have : H \ (X ∪ {l}) = (H \ X) \ {l} := by ext; simp; tauto
      rw [this, Set.ncard_sdiff_singleton_of_mem hl]; omega
    · exact hb e f h1 fun h => h2 (Or.inl h)

/-! ### Carrying out a class -/

theorem contacts_mem {r : Row α} {l : Sym2 (End α)} (h : l ∈ contacts r) :
    ∃ A v v' B, r = A ++ v :: v' :: B ∧ l = s(v.2, v'.1) := by
  induction r with
  | nil => simp [contacts] at h
  | cons v r ih =>
    cases r with
    | nil => simp [contacts] at h
    | cons v' r =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨[], v, v', r, rfl, rfl⟩
      · obtain ⟨A, u, u', B, h1, h2⟩ := ih h
        exact ⟨v :: A, u, u', B, by rw [h1]; rfl, h2⟩

theorem contact_ends {r : Row α} {e f : End α} (h : s(e, f) ∈ contacts r) :
    (∃ v ∈ r, e = v.1 ∨ e = v.2) ∧ ∃ v ∈ r, f = v.1 ∨ f = v.2 := by
  obtain ⟨A, v, v', B, rfl, h2⟩ := contacts_mem h
  rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨v, by simp, Or.inr rfl⟩, ⟨v', by simp, Or.inl rfl⟩⟩
  · exact ⟨⟨v', by simp, Or.inl rfl⟩, ⟨v, by simp, Or.inr rfl⟩⟩

theorem piece_end {G : Links α} {r : Row α} (h : cuts r ⊆ G) {v : Visit α} (hv : v ∈ r) {e : End α}
    (he : e = v.1 ∨ e = v.2) : SamePiece G v.1.1 e.1 := by
  rcases he with rfl | rfl
  · exact .refl' _
  · exact piece_cut h hv

/-- after one row of a class the others are still a class -/
theorem class_step {H : Links α} {r : Row α} {c : List (Row α)} (h : IsClass H (r :: c))
    (hn : ((r :: c).flatten.map cut).Nodup) :
    (∃ T, Full T ∧ Realizes T (perform H r)) ∧ IsClass (perform H r) c := by
  obtain ⟨h1, h2⟩ := h
  rw [List.pairwise_cons] at h2
  rw [List.flatten_cons, List.map_append, List.nodup_append] at hn
  obtain ⟨hc, T, T', hT, hG, hr⟩ := h1 r List.mem_cons_self
  have hR : ∃ T, Full T ∧ Realizes T (perform H r) :=
    ⟨T', hr.full hT, run_realizes hr hT.1 hn.1 hc hG⟩
  -- the pieces of another row have not changed
  have key : ∀ r' ∈ c, ∀ e f : End α, s(e, f) ∈ perform H r → (∃ v ∈ r', SamePiece H v.1.1 e.1) →
      s(e, f) ∈ H ∧ ∃ v ∈ r', SamePiece H v.1.1 f.1 := by
    rintro r' hr' e f (h | h) ⟨v, hv, hs⟩
    · exact ⟨h.1, v, hv, hs.trans' (.link h.1)⟩
    · obtain ⟨⟨u, hu, h3⟩, -⟩ := contact_ends h
      exact absurd ⟨u, hu, v, hv, (piece_end hc hu h3).trans' hs.symm'⟩ (h2.1 r' hr')
  refine ⟨hR, fun r' hr' => ?_, ?_⟩
  · have hw := h1 r' (List.mem_cons_of_mem _ hr')
    refine works_local (fun a => ∃ v ∈ r', SamePiece H v.1.1 a)
      (fun v hv => ⟨⟨v, hv, .refl' _⟩, ⟨v, hv, piece_cut hw.1 hv⟩⟩) hR ?_ (key r' hr') hw
    rintro _ ⟨v, hv, rfl⟩
    refine Or.inl ⟨hw.1 (cut_mem hv), ?_⟩
    rintro ⟨u, hu, e⟩
    refine hn.2.2 _ (List.mem_map.2 ⟨u, hu, rfl⟩) _ (List.mem_map.2 ⟨v, ?_, rfl⟩) e.symm
    exact List.mem_flatten.2 ⟨r', hr', hv⟩
  · refine h2.2.imp_of_mem ?_
    rintro r' r'' hr' - h3 ⟨v, hv, v', hv', h4⟩
    refine h3 ?_
    obtain ⟨u, hu, h5⟩ := (h4.closed (fun a => ∃ v ∈ r', SamePiece H v.1.1 a)
      (fun e f h h' => (key r' hr' e f h h').2)).1 ⟨v, hv, .refl' _⟩
    exact ⟨u, hu, v', hv', h5⟩

theorem class_realize : ∀ {c : List (Row α)} {H : Links α}, IsClass H c → (c.flatten.map cut).Nodup →
    (∃ T, Full T ∧ Realizes T H) → ∃ T, Full T ∧ Realizes T (performAll H c) := by
  intro c
  induction c with
  | nil => intro H _ _ h; exact h
  | cons r c ih =>
    intro H h hn _
    obtain ⟨h1, h2⟩ := class_step h hn
    refine ih h2 ?_ h1
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hn
    exact hn.2.1

/-! ### Signed flips and similar stacks -/

theorem SReach.trans' {m k : ℕ} {S T U : Stack α} (h : SReach m S T) (h' : SReach k T U) :
    SReach (m + k) S U := by
  induction h with
  | refl T => simpa using h'
  | @step m T' A B _ ih =>
    have := SReach.step A B (ih h')
    rwa [show m + k + 1 = m + 1 + k by omega] at this

theorem SReach.one (A B : Stack α) : SReach 1 (A ++ B) (rv A ++ B) := .step A B (.refl _)

theorem SReach.symm' {m : ℕ} {S T : Stack α} (h : SReach m S T) : SReach m T S := by
  induction h with
  | refl T => exact .refl T
  | step A B _ ih =>
    refine ih.trans' ?_
    have := SReach.one (rv A) B
    rwa [rv_rv] at this

set_option maxHeartbeats 1600000 in
/-- **Similar stacks are close.** The upper part is put right from the bottom. -/
theorem near_sort_aux : ∀ (n : ℕ) (S₀ : Links α) (A A' D : Stack α), A'.length = n →
    ((A' ++ D).map Prod.fst).Nodup → ((A ++ D).map Prod.fst).Perm ((A' ++ D).map Prod.fst) →
    (∀ l ∈ links (A' ++ D), l ∈ S₀ → l ∈ links (A ++ D)) →
    ∃ m, SReach m (A ++ D) (A' ++ D) ∧ m ≤ 3 * ((links (A' ++ D) \ S₀).ncard) + (if D = [] then 3 else 0) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S₀ A A' D hA' _ hp _
    have : A' = [] := List.length_eq_zero_iff.1 hA'
    subst this
    have : A = [] := by
      have := hp.length_eq
      simp at this; exact this
    subst this
    exact ⟨0, .refl _, by omega⟩
  | succ n ih =>
    intro S₀ A A' D hA' hn hp hl
    obtain ⟨A₂, z, rfl⟩ : ∃ A₂ z, A' = A₂ ++ [z] := by
      rcases List.eq_nil_or_concat A' with rfl | ⟨A₂, z, h⟩
      · simp at hA'
      · exact ⟨A₂, z, by simpa using h⟩
    have hlen : A₂.length = n := by simpa using hA'
    have eT : A₂ ++ [z] ++ D = A₂ ++ (z :: D) := by simp
    rw [eT] at hn hp hl ⊢
    have hnS : ((A ++ D).map Prod.fst).Nodup := hp.nodup_iff.2 hn
    -- `z` lies in `A`
    have hzA : z.1 ∈ A.map Prod.fst := by
      have h1 : z.1 ∈ (A ++ D).map Prod.fst := hp.mem_iff.2 (by simp)
      rw [List.map_append, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact h1
      · rw [List.map_append, List.nodup_append] at hn
        have := hn.2.1
        rw [List.map_cons, List.nodup_cons] at this
        exact absurd h1 this.1
    -- if `A` ends in `z` nothing is to be done
    by_cases hlast : ∃ A₁, A = A₁ ++ [z]
    · obtain ⟨A₁, rfl⟩ := hlast
      have eS : A₁ ++ [z] ++ D = A₁ ++ (z :: D) := by simp
      rw [eS] at hp hl ⊢
      obtain ⟨m, h1, h2⟩ := ih S₀ A₁ A₂ (z :: D) hlen hn hp hl
      refine ⟨m, h1, h2.trans ?_⟩
      simp
    -- the link below `z` is missing
    have hmiss : ∀ d D', D = d :: D' → s(lower z, d) ∈ links (A₂ ++ z :: D) \ S₀ := by
      rintro d D' rfl
      have h1 : s(lower z, d) ∈ links (A₂ ++ z :: d :: D') := links_iff.2 ⟨A₂, z, d, D', rfl, rfl⟩
      refine ⟨h1, fun h2 => hlast ?_⟩
      have h3 := hl _ h1 h2
      rcases List.eq_nil_or_concat A with rfl | ⟨A₁, w, hw⟩
      · simp at hzA
      · have hw : A = A₁ ++ [w] := by simpa using hw
        subst hw
        have h4 : s(lower w, d) ∈ links (A₁ ++ [w] ++ d :: D') :=
          links_iff.2 ⟨A₁, w, d, D', by simp, rfl⟩
        have := links_unique hnS (e := d) (by rw [Sym2.eq_swap]; exact h3) (by rw [Sym2.eq_swap]; exact h4)
        have : z = w := by rw [← lower_lower z, this, lower_lower]
        exact ⟨A₁, by rw [this]⟩
    -- `z` in place: three flips
    have move : ∃ A₁ m, m ≤ 3 ∧ SReach m (A ++ D) (A₁ ++ (z :: D)) ∧
        ∀ l ∈ links (A₂ ++ z :: D), l ∈ S₀ → l ∈ links (A₁ ++ (z :: D)) := by
      -- a flip loses no wanted link if the place is not wanted
      have good : ∀ U V : Stack α, (∀ U' x y V', U = U' ++ [x] → V = y :: V' →
          ¬ (s(lower x, y) ∈ links (A₂ ++ z :: D) ∧ s(lower x, y) ∈ S₀)) →
          (∀ l ∈ links (A₂ ++ z :: D), l ∈ S₀ → l ∈ links (U ++ V)) →
          ∀ l ∈ links (A₂ ++ z :: D), l ∈ S₀ → l ∈ links (rv U ++ V) := by
        intro U V hb h l h1 h2
        rcases links_append (h l h1 h2) with h3 | h3 | ⟨U', x, y, V', h3, h4, rfl⟩
        · exact links_append_left _ (links_rv_sub h3)
        · exact links_append_right _ h3
        · exact absurd ⟨h1, h2⟩ (hb U' x y V' h3 h4)
      -- the place above `D` is not wanted unless `z` lies there
      have hD : ∀ U : Stack α, (∀ U', U ≠ U' ++ [z]) → ∀ U' x y V', U = U' ++ [x] → D = y :: V' →
          ¬ (s(lower x, y) ∈ links (A₂ ++ z :: D) ∧ s(lower x, y) ∈ S₀) := by
        rintro U hU U' x y V' h1 rfl ⟨h2, -⟩
        have h3 := (hmiss y V' rfl).1
        have := links_unique hn (e := y) (by rw [Sym2.eq_swap]; exact h2) (by rw [Sym2.eq_swap]; exact h3)
        have : x = z := by rw [← lower_lower x, this, lower_lower]
        exact hU U' (by rw [h1, this])
      -- nothing is wanted below `z` except the top of `D`
      have hz : ∀ y, (∀ D', D ≠ y :: D') → s(lower z, y) ∉ links (A₂ ++ z :: D) := by
        intro y hy h
        cases D with
        | nil =>
          -- `z` is the last one
          obtain ⟨U, u, v, V, h1, h2⟩ := links_iff.1 h
          have hz1 : z.1 ∉ A₂.map Prod.fst := by
            rw [List.map_append, List.nodup_append] at hn
            exact fun h => hn.2.2 _ h _ (by simp) rfl
          have h1' : A₂ ++ [z] = (U ++ [u]) ++ v :: V := by simpa using h1
          rcases List.eq_nil_or_concat V with rfl | ⟨V', w, hV⟩
          · have h3 := List.append_inj' h1' rfl
            have h4 : v = z := by simpa using h3.2.symm
            have h5 : u.1 ∈ A₂.map Prod.fst := by rw [h3.1]; simp
            rcases Sym2.eq_iff.1 h2 with ⟨h6, -⟩ | ⟨h6, -⟩
            · have : z = u := by rw [← lower_lower z, h6, lower_lower]
              exact hz1 (this ▸ h5)
            · rw [h4] at h6
              simp [lower, Prod.ext_iff] at h6
          · have hV : V = V' ++ [w] := by simpa using hV
            have h3 : A₂ = U ++ [u] ++ v :: V' := by
              have : A₂ ++ [z] = (U ++ [u] ++ v :: V') ++ [w] := by rw [h1', hV]; simp
              exact (List.append_inj' this rfl).1
            rcases Sym2.eq_iff.1 h2 with ⟨h6, -⟩ | ⟨h6, -⟩
            · have : z.1 = u.1 := by simpa [lower] using congrArg Prod.fst h6
              exact hz1 (by rw [this, h3]; simp)
            · have : z.1 = v.1 := by simpa [lower] using congrArg Prod.fst h6
              exact hz1 (by rw [this, h3]; simp)
        | cons d D' =>
          have := links_unique hn h (hmiss d D' rfl).1
          exact hy D' (by rw [this])
      have hzD : ∀ y ∈ A, ∀ D', D ≠ lower y :: D' ∧ D ≠ y :: D' := by
        intro y hy D'
        rw [List.map_append, List.nodup_append] at hnS
        constructor <;>
        · rintro rfl
          exact hnS.2.2 y.1 (List.mem_map.2 ⟨y, hy, rfl⟩) y.1 (by simp [lower]) rfl
      -- the case of `z` the right way up
      have up : ∀ U V : Stack α, (∀ v ∈ V, ∀ D', D ≠ v :: D') → V ≠ [] →
          (∀ v ∈ V, v.1 ≠ z.1) →
          (∀ l ∈ links (A₂ ++ z :: D), l ∈ S₀ → l ∈ links ((U ++ z :: V) ++ D)) →
          ∃ A₁, SReach 2 ((U ++ z :: V) ++ D) (A₁ ++ (z :: D)) ∧
            ∀ l ∈ links (A₂ ++ z :: D), l ∈ S₀ → l ∈ links (A₁ ++ (z :: D)) := by
        intro U V hV hV0 hVz h
        have e1 : (U ++ z :: V) ++ D = (U ++ [z]) ++ (V ++ D) := by simp
        have h1 := good (U ++ [z]) (V ++ D) (by
          intro U' x y V' h1 h2 h3
          have : x = z := by simpa using (List.append_inj' h1 rfl).2.symm
          subst this
          cases V with
          | nil => exact hV0 rfl
          | cons v V =>
            simp only [List.cons_append, List.cons.injEq] at h2
            obtain ⟨rfl, -⟩ := h2
            exact hz v (hV v (by simp)) h3.1) (by rw [← e1]; exact h)
        have e2 : rv (U ++ [z]) ++ (V ++ D) = (rv (U ++ [z]) ++ V) ++ D := by simp
        have h2 := good (rv (U ++ [z]) ++ V) D (hD _ (by
          intro U' h2
          rcases List.eq_nil_or_concat V with h3 | ⟨V', w, h3⟩
          · exact hV0 h3
          · have h3 : V = V' ++ [w] := by simpa using h3
            rw [h3, ← List.append_assoc] at h2
            have : w = z := by simpa using (List.append_inj' h2 rfl).2
            exact hVz w (by rw [h3]; simp) (by rw [this]))) (by rw [← e2]; exact h1)
        have e3 : rv (rv (U ++ [z]) ++ V) ++ D = (rv V ++ U) ++ (z :: D) := by
          rw [rv_append, rv_rv]; simp
        refine ⟨rv V ++ U, ?_, by rw [← e3]; exact h2⟩
        have s1 := SReach.one (U ++ [z]) (V ++ D)
        have s2 := SReach.one (rv (U ++ [z]) ++ V) D
        rw [← e1, e2] at s1
        rw [e3] at s2
        exact s1.trans' s2
      obtain ⟨w, hw, hw1⟩ := List.mem_map.1 hzA
      obtain ⟨U, V, rfl⟩ := List.append_of_mem hw
      have hne : ∀ v, v ∈ U ∨ v ∈ V → v.1 ≠ z.1 := by
        intro v hv h
        rw [List.map_append, List.nodup_append, List.map_append, List.nodup_append, List.map_cons,
          List.nodup_cons] at hnS
        rcases hv with hv | hv
        · exact hnS.1.2.2 _ (List.mem_map.2 ⟨v, hv, rfl⟩) w.1 (by simp) (by rw [h, hw1])
        · exact hnS.1.2.1.1 (List.mem_map.2 ⟨v, hv, by rw [h, hw1]⟩)
      by_cases hw2 : w.2 = z.2
      · have : w = z := Prod.ext hw1 hw2
        subst this
        have hV0 : V ≠ [] := by rintro rfl; exact hlast ⟨U, rfl⟩
        obtain ⟨A₁, h1, h2⟩ := up U V (fun v hv D' => (hzD v (by simp [hv]) D').2) hV0
          (fun v hv => hne v (Or.inr hv)) hl
        exact ⟨A₁, 2, by omega, h1, h2⟩
      · have hwz : w = lower z := by
          refine Prod.ext hw1 ?_
          simp only [lower]
          cases h1 : w.2 <;> cases h2 : z.2 <;> simp_all
        -- turn everything over first
        have hnz : ∀ U', U ++ w :: V ≠ U' ++ [z] := fun U' h => hlast ⟨U', h⟩
        have h1 := good (U ++ w :: V) D (hD _ hnz) hl
        have e1 : rv (U ++ w :: V) = rv V ++ z :: rv U := by
          rw [hwz]; simp [rv, lower]
        have s1 := SReach.one (U ++ w :: V) D
        rw [e1] at h1 s1
        by_cases hU : U = []
        · subst hU
          refine ⟨rv V, 1, by omega, ?_, ?_⟩
          · simpa [rv] using s1
          · simpa [rv] using h1
        · have hrU : ∀ v ∈ rv U, ∃ u ∈ U, v = lower u := by
            intro v hv
            simp only [rv, List.mem_reverse, List.mem_map] at hv
            obtain ⟨u, hu, rfl⟩ := hv
            exact ⟨u, hu, rfl⟩
          obtain ⟨A₁, h3, h4⟩ := up (rv V) (rv U) (by
              intro v hv D'
              obtain ⟨u, hu, rfl⟩ := hrU v hv
              exact (hzD u (by simp [hu]) D').1) (by
              intro h; apply hU; rw [← rv_rv U, h]; rfl) (by
              intro v hv
              obtain ⟨u, hu, rfl⟩ := hrU v hv
              exact hne u (Or.inl hu)) h1
          exact ⟨A₁, 3, le_rfl, s1.trans' h3, h4⟩
    obtain ⟨A₁, m, hm, h1, h2⟩ := move
    have hp1 : ((A₁ ++ z :: D).map Prod.fst).Perm ((A₂ ++ z :: D).map Prod.fst) :=
      h1.reach.perm.trans hp
    have fin2 : (links (A₂ ++ z :: D) \ S₀).Finite := (links_finite _).subset Set.sdiff_subset
    cases D with
    | nil =>
      obtain ⟨m', h3, h4⟩ := ih S₀ A₁ A₂ [z] hlen hn hp1 h2
      refine ⟨m + m', h1.trans' h3, ?_⟩
      simp only [reduceCtorEq, if_false] at h4
      simp only [if_true]
      omega
    | cons d D' =>
      have hd := hmiss d D' rfl
      -- the link below `z` is no longer missing
      obtain ⟨m', h3, h4⟩ := ih (S₀ ∪ {s(lower z, d)}) A₁ A₂ (z :: d :: D') hlen hn hp1 (by
        rintro l h (h' | rfl)
        · exact h2 l h h'
        · exact links_iff.2 ⟨A₁, z, d, D', rfl, rfl⟩)
      have e : links (A₂ ++ z :: d :: D') \ (S₀ ∪ {s(lower z, d)}) =
          (links (A₂ ++ z :: d :: D') \ S₀) \ {s(lower z, d)} := by ext; simp; tauto
      have h5 := Set.ncard_sdiff_singleton_of_mem hd
      have h6 : 0 < (links (A₂ ++ z :: d :: D') \ S₀).ncard := (Set.ncard_pos fin2).2 ⟨_, hd⟩
      rw [e, h5] at h4
      simp only [reduceCtorEq, if_false] at h4 ⊢
      exact ⟨m + m', h1.trans' h3, by omega⟩

/-- **Similar stacks are close.** Every missing link costs at most three flips. -/
theorem near_sort {S S' : Stack α} (h : Full S) (h' : Full S') :
    ∃ m, SReach m S S' ∧ m ≤ 3 * (links S' \ links S).ncard + 3 := by
  have hp : (S.map Prod.fst).Perm (S'.map Prod.fst) :=
    (List.perm_ext_iff_of_nodup h.1 h'.1).2 fun a => ⟨fun _ => h'.2 a, fun _ => h.2 a⟩
  obtain ⟨m, h1, h2⟩ := near_sort_aux _ (links S) S S' [] rfl (by simpa using h'.1)
    (by simpa using hp) (by simp)
  exact ⟨m, by simpa using h1, by simpa using h2⟩

end Pancake.FT
