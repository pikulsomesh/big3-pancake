import PancakeBounds.BatchRun

/-!
# Rows on different pieces

A system of rows: every row has its own pieces of `G`, and different rows have different pieces. `after G rw E`
are the links when the rows of `E` have been carried out. The other rows keep their pieces, and every row
makes the number of links smaller by one.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α π ρ : Type}

/-- a whole piece of `G`, written as a stack -/
structure IsPiece (G : Links α) (C : Stack α) : Prop where
  ne : C ≠ []
  chain : C.IsChain fun x y => s(lower x, y) ∈ G
  top : ∀ x ∈ C.head?, ∀ l ∈ G, x ∉ l
  bot : ∀ x ∈ C.getLast?, ∀ l ∈ G, lower x ∉ l

theorem PieceSplit.isPiece {G : Links α} {B : π → Stack α} (h : PieceSplit G B) (p : π) : IsPiece G (B p) :=
  ⟨h.ne p, h.chain p, h.top p, h.bot p⟩

theorem IsPiece.sgn {G : Links α} {C : Stack α} (h : IsPiece G C) (b : Bool) : IsPiece G (Rows.sgn b C) := by
  cases b
  · refine ⟨by simpa [Rows.sgn, rv] using h.ne, ?_, ?_, ?_⟩
    · simp only [Rows.sgn, Bool.false_eq_true, ite_false, rv]
      rw [List.isChain_reverse, List.isChain_map]
      refine h.chain.imp fun x y hxy => ?_
      have e : s(lower (y.1, !y.2), ((x.1, !x.2) : End α)) = s(lower x, y) := by
        rw [Sym2.eq_swap]; simp [lower]
      rw [e]; exact hxy
    · intro x hx
      simp only [Rows.sgn, Bool.false_eq_true, ite_false, rv, List.head?_reverse, List.getLast?_map, Option.mem_def,
        Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h.bot y hy
    · intro x hx
      simp only [Rows.sgn, Bool.false_eq_true, ite_false, rv, List.getLast?_reverse, List.head?_map, Option.mem_def,
        Option.map_eq_some_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa [lower] using h.top y hy
  · exact h

/-- two pieces with the same top are equal -/
theorem IsPiece.eq {G : Links α} (hG : ∀ e f g : End α, s(e, f) ∈ G → s(e, g) ∈ G → f = g) :
    ∀ {C C' : Stack α} {x : End α}, IsPiece G (x :: C) → IsPiece G (x :: C') → C = C'
  | C, C', x, h, h' => by
    -- compare chains that need not be free at the top
    have key : ∀ (C C' : Stack α) (x : End α), (x :: C).IsChain (fun x y => s(lower x, y) ∈ G) →
        (x :: C').IsChain (fun x y => s(lower x, y) ∈ G) →
        (∀ y ∈ (x :: C).getLast?, ∀ l ∈ G, lower y ∉ l) → (∀ y ∈ (x :: C').getLast?, ∀ l ∈ G, lower y ∉ l) → C = C' := by
      intro C
      induction C with
      | nil =>
        intro C' x _ h2 h3 _
        cases C' with
        | nil => rfl
        | cons y C' =>
          rw [List.isChain_cons_cons] at h2
          exact absurd (Sym2.mem_mk_left _ _) (h3 x (by simp) _ h2.1)
      | cons c C ih =>
        intro C' x h1 h2 h3 h4
        rw [List.isChain_cons_cons] at h1
        cases C' with
        | nil => exact absurd (Sym2.mem_mk_left _ _) (h4 x (by simp) _ h1.1)
        | cons y C' =>
          rw [List.isChain_cons_cons] at h2
          obtain rfl := hG _ _ _ h1.1 h2.1
          rw [ih C' c h1.2 h2.2 (by rwa [List.getLast?_cons_cons] at h3) (by rwa [List.getLast?_cons_cons] at h4)]
    exact key C C' x h.chain h'.chain h.bot h'.bot

theorem matching {G : Links α} {T : Stack α} (hT : (T.map Prod.fst).Nodup) (h : Realizes T G) (e f g : End α)
    (h1 : s(e, f) ∈ G) (h2 : s(e, g) ∈ G) : f = g := links_unique hT (h h1) (h h2)

/-- a piece is a block, up to turning it over -/
theorem IsPiece.block {G : Links α} {B : π → Stack α} (hB : PieceSplit G B) {T : Stack α} (hT : Full T)
    (h : Realizes T G) {C : Stack α} (hC : IsPiece G C) : ∃ p s, Rows.sgn s (B p) = C := by
  obtain ⟨x, C, rfl⟩ := List.exists_cons_of_ne_nil hC.ne
  obtain ⟨p, s, C', h1⟩ := hB.free_end x (hC.top x (by simp))
  have h2 := (hB.isPiece p).sgn s
  rw [h1] at h2
  exact ⟨p, s, by rw [h1, IsPiece.eq (matching hT.1 h) h2 hC]⟩

/-! ### Systems of rows -/

/-- the links after the rows of `E` -/
def after (G : Links α) (rw : ρ → Row α) (E : Finset ρ) : Links α :=
  {l | (l ∈ G ∧ ∀ i ∈ E, l ∉ cuts (rw i)) ∨ ∃ i ∈ E, l ∈ contacts (rw i)}

/-- `D i` lists the pieces of row `i` -/
structure RowSys (G : Links α) (rw : ρ → Row α) (D : ρ → List (Stack α)) : Prop where
  cutsG : ∀ i, cuts (rw i) ⊆ G
  nodup : ∀ i, ((rw i).map cut).Nodup
  ne : ∀ i, rw i ≠ []
  piece : ∀ i, ∀ C ∈ D i, IsPiece G C
  cover : ∀ i, ∀ v ∈ rw i, ∀ e ∈ cut v, ∃ C ∈ D i, e.1 ∈ C.map Prod.fst
  disj : ∀ i i', i ≠ i' → ∀ C ∈ D i, ∀ C' ∈ D i', ∀ a, a ∈ C.map Prod.fst → a ∉ C'.map Prod.fst

theorem mem_contacts : ∀ {r : Row α} {l : Sym2 (End α)}, l ∈ contacts r →
    ∃ U v v' V, r = U ++ v :: v' :: V ∧ l = s(v.2, v'.1)
  | [], l, h => by simp [contacts] at h
  | [_], l, h => by simp [contacts] at h
  | v :: v' :: r, l, h => by
    rw [contacts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], v, v', r, rfl, rfl⟩
    · obtain ⟨U, u, u', V, h1, h2⟩ := mem_contacts h
      exact ⟨v :: U, u, u', V, by rw [h1]; rfl, h2⟩

namespace RowSys
variable {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)}

theorem contact_cover (h : RowSys G rw D) (i : ρ) {l : Sym2 (End α)} (hl : l ∈ contacts (rw i)) :
    ∀ e ∈ l, ∃ C ∈ D i, e.1 ∈ C.map Prod.fst := by
  obtain ⟨U, v, v', V, h1, rfl⟩ := mem_contacts hl
  intro e he
  rcases Sym2.mem_iff.1 he with rfl | rfl
  · exact h.cover i v (by rw [h1]; simp) _ (by simp [cut])
  · exact h.cover i v' (by rw [h1]; simp) _ (by simp [cut])

theorem cut_cover (h : RowSys G rw D) (i : ρ) {l : Sym2 (End α)} (hl : l ∈ cuts (rw i)) :
    ∀ e ∈ l, ∃ C ∈ D i, e.1 ∈ C.map Prod.fst := by
  obtain ⟨v, hv, rfl⟩ := hl
  exact h.cover i v hv

/-- a link at a piece of a row outside `E` is not changed by the rows of `E` -/
theorem after_iff (h : RowSys G rw D) {E : Finset ρ} {i : ρ} (hi : i ∉ E) {C : Stack α} (hC : C ∈ D i)
    {l : Sym2 (End α)} {e : End α} (he : e ∈ l) (hC' : e.1 ∈ C.map Prod.fst) : l ∈ after G rw E ↔ l ∈ G := by
  have hd : ∀ i' ∈ E, ∀ C' ∈ D i', e.1 ∉ C'.map Prod.fst := fun i' hi' C' h2 =>
    h.disj i i' (fun hh => hi (hh ▸ hi')) C hC C' h2 _ hC'
  constructor
  · rintro (⟨h1, _⟩ | ⟨i', hi', h1⟩)
    · exact h1
    · obtain ⟨C', h2, h3⟩ := h.contact_cover i' h1 e he
      exact absurd h3 (hd i' hi' C' h2)
  · refine fun h1 => Or.inl ⟨h1, fun i' hi' h2 => ?_⟩
    obtain ⟨C', h3, h4⟩ := h.cut_cover i' h2 e he
    exact hd i' hi' C' h3 h4

theorem isPiece_after (h : RowSys G rw D) {E : Finset ρ} {i : ρ} (hi : i ∉ E) {C : Stack α} (hC : C ∈ D i) :
    IsPiece (after G rw E) C := by
  have h1 := h.piece i C hC
  have h2 : ∀ x ∈ C, x.1 ∈ C.map Prod.fst := fun x hx => List.mem_map_of_mem hx
  refine ⟨h1.ne, ?_, fun x hx l hl hxl => ?_, fun x hx l hl hxl => ?_⟩
  · refine List.IsChain.imp_of_mem_imp (fun x y hx _ hxy => ?_) h1.chain
    exact (h.after_iff hi hC (Sym2.mem_mk_left _ _) (by simpa [lower] using h2 x hx)).2 hxy
  · exact h1.top x hx l ((h.after_iff hi hC hxl (h2 x (List.mem_of_mem_head? hx))).1 hl) hxl
  · exact h1.bot x hx l ((h.after_iff hi hC hxl
      (by simpa [lower] using h2 x (List.mem_of_mem_getLast? hx))).1 hl) hxl

/-- the remaining rows are again a system -/
theorem rest {σ : Type} (h : RowSys G rw D) (E : Finset ρ) (g : σ → ρ) (hg : Function.Injective g)
    (hE : ∀ j, g j ∉ E) : RowSys (after G rw E) (rw ∘ g) (D ∘ g) where
  cutsG j l hl := by
    obtain ⟨e, he⟩ : ∃ e, e ∈ l := by induction l using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
    obtain ⟨C, hC, h1⟩ := h.cut_cover (g j) hl e he
    exact (h.after_iff (hE j) hC he h1).2 (h.cutsG _ hl)
  nodup j := h.nodup _
  ne j := h.ne _
  piece j C hC := h.isPiece_after (hE j) hC
  cover j := h.cover _
  disj j j' hj := h.disj _ _ fun e => hj (hg e)

variable [DecidableEq ρ]

/-- rows in two steps -/
theorem after_after {σ : Type} (h : RowSys G rw D) (E : Finset ρ) (F : Finset σ) (g : σ ↪ ρ)
    (hE : ∀ j, g j ∉ E) : after (after G rw E) (rw ∘ g) F = after G rw (E ∪ F.map g) := by
  ext l
  constructor
  · rintro (⟨h1 | ⟨i, hi, h1⟩, h2⟩ | ⟨j, hj, h1⟩)
    · refine Or.inl ⟨h1.1, fun i hi => ?_⟩
      rcases Finset.mem_union.1 hi with hi | hi
      · exact h1.2 i hi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi; exact h2 j hj
    · exact Or.inr ⟨i, Finset.mem_union_left _ hi, h1⟩
    · exact Or.inr ⟨g j, Finset.mem_union_right _ (Finset.mem_map_of_mem _ hj), h1⟩
  · rintro (⟨h1, h2⟩ | ⟨i, hi, h1⟩)
    · exact Or.inl ⟨Or.inl ⟨h1, fun i hi => h2 i (Finset.mem_union_left _ hi)⟩, fun j hj =>
        h2 _ (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hj))⟩
    · rcases Finset.mem_union.1 hi with hi | hi
      · refine Or.inl ⟨Or.inr ⟨i, hi, h1⟩, fun j _ h2 => ?_⟩
        obtain ⟨e, he⟩ : ∃ e, e ∈ l := by induction l using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
        obtain ⟨C, hC, h3⟩ := h.contact_cover i h1 e he
        obtain ⟨C', hC', h4⟩ := h.cut_cover (g j) h2 e he
        exact h.disj i (g j) (fun e => hE j (e ▸ hi)) C hC C' hC' _ h3 h4
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        exact Or.inr ⟨j, hj, h1⟩

end RowSys
end Pancake.FT
