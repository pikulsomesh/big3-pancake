import PancakeBounds.BurntPhase

/-!
# Pieces and classes of rows

The state of a plan in phases: `X` are the links of the first stack that are not cut yet, `E` the links that were made,
and the pieces are a list of stacks. A class cuts at most one link in every piece (`Pl.cutset`), or it carries out
moves that take different pieces (`Pl.moves`).
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α : Type}

/-! ### Plans -/

/-- The classes `C` lead from the links `G` to the links `X ∪ E`: `X` are links of `G`, `E` are contacts. -/
structure Pl (G H : Links α) (C : List (List (Row α))) (X E : Links α) : Prop where
  cls : Classes G C
  perf : performAll G C.flatten = X ∪ E
  sub : X ⊆ G
  mem : E ⊆ H
  once : (C.flatten.flatten.map cut).Nodup
  all : ∀ l, l ∈ G \ X ↔ ∃ v ∈ C.flatten.flatten, l = cut v
  con : ∀ l, l ∈ E ↔ ∃ r ∈ C.flatten, l ∈ contacts r
  ne : ∀ c ∈ C, ∀ r ∈ c, r ≠ [] ∧ r.length ≤ 2

theorem Classes.snoc : ∀ {C : List (List (Row α))} {G : Links α} {c : List (Row α)}, Classes G C →
    IsClass (performAll G C.flatten) c → Classes G (C ++ [c]) := by
  intro C
  induction C with
  | nil => intro G c _ h; exact ⟨h, trivial⟩
  | cons a C ih =>
    rintro G c ⟨h1, h2⟩ h
    refine ⟨h1, ih h2 ?_⟩
    simpa [performAll, List.foldl_append] using h

theorem Pl.start (G H : Links α) : Pl G H [] G ∅ :=
  ⟨trivial, by simp [performAll], subset_rfl, Set.empty_subset _, by simp, by simp, by simp, by simp⟩

/-- one more class -/
theorem Pl.add {G H : Links α} (hM : Matching G) {C : List (List (Row α))} {X E : Links α} (h : Pl G H C X E)
    {c : List (Row α)} (h1 : IsClass (X ∪ E) c) (h2 : ∀ r ∈ c, cuts r ⊆ X)
    (h3 : (c.flatten.map cut).Nodup) (h4 : ∀ r ∈ c, ∀ l ∈ contacts r, l ∈ H) (h5 : ∀ r ∈ c, r ≠ [] ∧ r.length ≤ 2) :
    Pl G H (C ++ [c]) (X \ {l | ∃ r ∈ c, l ∈ cuts r}) (E ∪ {l | ∃ r ∈ c, l ∈ contacts r}) := by
  have fl : (C ++ [c]).flatten = C.flatten ++ c := by simp
  have cC : ∀ r ∈ C.flatten, cuts r ⊆ G := by
    rintro r hr _ ⟨v, hv, rfl⟩
    exact ((h.all _).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩).1
  have nC : ∀ r ∈ C.flatten, (r.map cut).Nodup := fun r hr =>
    List.Nodup.sublist ((List.sublist_flatten_of_mem hr).map _) h.once
  have nc : ∀ r ∈ c, (r.map cut).Nodup := fun r hr =>
    List.Nodup.sublist ((List.sublist_flatten_of_mem hr).map _) h3
  have new : ∀ l, l ∈ G ∧ (∃ v ∈ c.flatten, l = cut v) → l ∈ X := by
    rintro l ⟨-, v, hv, rfl⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    exact h2 r hr (cut_mem hv)
  refine ⟨h.cls.snoc (by rwa [h.perf]), ?_, Set.sdiff_subset.trans h.sub, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := performAll_eq hM C.flatten cC nC
    have e2 := performAll_eq hM (C.flatten ++ c) (fun r hr => (List.mem_append.1 hr).elim (cC r)
      fun hr => (h2 r hr).trans h.sub) fun r hr => (List.mem_append.1 hr).elim (nC r) (nc r)
    rw [fl, e2]
    ext l
    have e3 : l ∈ st G {r | r ∈ C.flatten} ↔ l ∈ X ∪ E := by rw [← e1, h.perf]
    simp only [st, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, List.mem_append] at e3 ⊢
    constructor
    · rintro (⟨a1, a2⟩ | ⟨r, hr | hr, a1⟩)
      · rcases e3.1 (.inl ⟨a1, fun r hr => a2 r (.inl hr)⟩) with a3 | a3
        · exact .inl ⟨a3, fun ⟨r, hr, a4⟩ => a2 r (.inr hr) a4⟩
        · exact .inr (.inl a3)
      · exact .inr (.inl ((h.con l).2 ⟨r, hr, a1⟩))
      · exact .inr (.inr ⟨r, hr, a1⟩)
    · rintro (⟨a1, a2⟩ | a1 | ⟨r, hr, a1⟩)
      · refine .inl ⟨h.sub a1, ?_⟩
        rintro r (hr | hr) a3
        · obtain ⟨v, hv, rfl⟩ := a3
          exact ((h.all _).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩).2 a1
        · exact a2 ⟨r, hr, a3⟩
      · obtain ⟨r, hr, a2⟩ := (h.con l).1 a1
        exact .inr ⟨r, .inl hr, a2⟩
      · exact .inr ⟨r, .inr hr, a1⟩
  · rintro l (hl | ⟨r, hr, hl⟩)
    · exact h.mem hl
    · exact h4 r hr l hl
  · rw [fl, List.flatten_append, List.map_append, List.nodup_append]
    refine ⟨h.once, h3, ?_⟩
    rintro _ ha _ hb rfl
    obtain ⟨v, hv, h6⟩ := List.mem_map.1 ha
    obtain ⟨w, hw, h7⟩ := List.mem_map.1 hb
    obtain ⟨r, hr, hw⟩ := List.mem_flatten.1 hw
    exact ((h.all _).2 ⟨v, hv, h6.symm⟩).2 (h7 ▸ h2 r hr (cut_mem hw))
  · intro l
    rw [fl, List.flatten_append]
    constructor
    · rintro ⟨a1, a2⟩
      by_cases a3 : l ∈ X
      · have : ∃ r ∈ c, l ∈ cuts r := by by_contra a4; exact a2 ⟨a3, a4⟩
        obtain ⟨r, hr, v, hv, rfl⟩ := this
        exact ⟨v, List.mem_append_right _ (List.mem_flatten.2 ⟨r, hr, hv⟩), rfl⟩
      · obtain ⟨v, hv, rfl⟩ := (h.all l).1 ⟨a1, a3⟩
        exact ⟨v, List.mem_append_left _ hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨a1, a2⟩ := (h.all _).2 ⟨v, hv, rfl⟩
        exact ⟨a1, fun a3 => a2 a3.1⟩
      · obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
        exact ⟨h.sub (h2 r hr (cut_mem hv)), fun a3 => a3.2 ⟨r, hr, cut_mem hv⟩⟩
  · intro l
    rw [fl]
    simp only [Set.mem_union, List.mem_append, h.con, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨r, hr, a⟩ | ⟨r, hr, a⟩)
      exacts [⟨r, .inl hr, a⟩, ⟨r, .inr hr, a⟩]
    · rintro ⟨r, hr | hr, a⟩
      exacts [.inl ⟨r, hr, a⟩, .inr ⟨r, hr, a⟩]
  · intro c' hc'
    rcases List.mem_append.1 hc' with h6 | h6
    · exact h.ne c' h6
    · rw [List.mem_singleton.1 h6]; exact h5

/-! ### Pieces -/

/-- the stacks `Ps` contain the links `Y` -/
structure Cov (Ps : List (Stack α)) (Y : Links α) : Prop where
  full : Full Ps.flatten
  mem : ∀ l ∈ Y, ∃ p ∈ Ps, l ∈ links p

/-- the stacks `Ps` are the pieces of the links `Y` -/
structure Pcs (Ps : List (Stack α)) (Y : Links α) : Prop extends Cov Ps Y where
  sub : ∀ p ∈ Ps, links p ⊆ Y

theorem links_flatten {Ps : List (Stack α)} {p : Stack α} (hp : p ∈ Ps) : links p ⊆ links Ps.flatten := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
  intro l hl
  rw [List.flatten_append, List.flatten_cons]
  exact links_append_right _ (links_append_left _ hl)

theorem Cov.real {Ps : List (Stack α)} {Y : Links α} (h : Cov Ps Y) : Realizes Ps.flatten Y := fun l hl => by
  obtain ⟨p, hp, h1⟩ := h.mem l hl
  exact links_flatten hp h1

/-- a pancake lies in one piece -/
theorem piece_uniq {Ps : List (Stack α)} (h : Full Ps.flatten) {p p' : Stack α} (hp : p ∈ Ps) (hp' : p' ∈ Ps) {a : α}
    (ha : a ∈ p.map Prod.fst) (ha' : a ∈ p'.map Prod.fst) : p = p' := by
  have hn := h.1
  rw [List.map_flatten, List.nodup_flatten] at hn
  have h2 := hn.2
  rw [List.pairwise_map] at h2
  by_contra hne
  have hs : Std.Symm fun a b : Stack α => a ≠ b → (a.map Prod.fst).Disjoint (b.map Prod.fst) :=
    ⟨fun a b h e => (h e.symm).symm⟩
  have h3 : Ps.Pairwise fun a b => a ≠ b → (a.map Prod.fst).Disjoint (b.map Prod.fst) := by
    refine h2.imp ?_; intro a b h _; exact h
  exact h3.forall_of_forall (fun a _ e => absurd rfl e) hp hp' hne ha ha'

theorem Cov.closed {Ps : List (Stack α)} {Y : Links α} (h : Cov Ps Y) {p : Stack α} (hp : p ∈ Ps) {a b : α}
    (hab : SamePiece Y a b) : a ∈ p.map Prod.fst ↔ b ∈ p.map Prod.fst := by
  refine hab.closed (fun a => a ∈ p.map Prod.fst) ?_
  intro e f hef he
  obtain ⟨p', hp', h1⟩ := h.mem _ hef
  obtain ⟨h2, h3⟩ := links_mem h1
  rw [piece_uniq h.full hp hp' he h2]; exact h3

theorem Cov.mono {Ps : List (Stack α)} {Y Y' : Links α} (h : Cov Ps Y) (hY : Y' ⊆ Y) : Cov Ps Y' :=
  ⟨h.full, fun l hl => h.mem l (hY hl)⟩

/-- **One cut in every piece** is a class. -/
theorem Pl.cut_one [DecidableEq α] {G H : Links α} (hM : Matching G) {C : List (List (Row α))}
    {X E : Links α} (h : Pl G H C X E) {Ps : List (Stack α)} (hP : Cov Ps (X ∪ E)) (D : Finset (Sym2 (End α)))
    (hD : ∀ l ∈ D, l ∈ X) (h1 : ∀ p ∈ Ps, ∀ l ∈ D, ∀ l' ∈ D, l ∈ links p → l' ∈ links p → l = l') :
    ∃ c, Pl G H (C ++ [c]) (X \ D) E := by
  classical
  have hm : ∀ {r : Row α}, r ∈ D.toList.map (fun l => [l.out]) → ∃ l ∈ D, r = [l.out] := by
    intro r hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    exact ⟨l, mem_toList.1 hl, rfl⟩
  have hc : ∀ l : Sym2 (End α), cuts [l.out] = {l} := by
    intro l; ext l'
    simp only [cuts, List.mem_singleton, exists_eq_left, Burnt.cut_out]; rfl
  have fl : (D.toList.map fun l => ([l.out] : Row α)).flatten.map cut = D.toList := by
    induction D.toList with
    | nil => rfl
    | cons l L ih => simp [ih, Burnt.cut_out]
  have key := h.add hM (c := D.toList.map fun l => [l.out]) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_
  · refine ⟨D.toList.map fun l => [l.out], ?_⟩
    convert key using 1
    · ext l
      simp only [Set.mem_sdiff, mem_coe, Set.mem_ofPred_eq, not_exists, not_and]
      refine and_congr_right fun _ => ⟨fun h2 r hr h3 => ?_, fun h2 h3 => ?_⟩
      · obtain ⟨l', hl', rfl⟩ := hm hr
        rw [hc] at h3
        exact h2 (h3 ▸ hl')
      · exact h2 _ (List.mem_map_of_mem (mem_toList.2 h3)) (by rw [hc]; rfl)
    · ext l
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨.inl, ?_⟩
      rintro (h2 | ⟨r, hr, h2⟩)
      · exact h2
      · obtain ⟨l', -, rfl⟩ := hm hr
        simp [contacts] at h2
  · intro r hr
    obtain ⟨l, hl, rfl⟩ := hm hr
    exact works_one hP.full hP.real _ (by rw [Burnt.cut_out]; exact .inl (hD l hl))
  · rw [List.pairwise_map]
    refine D.nodup_toList.imp_of_mem ?_
    rintro l l' hl hl' hne ⟨v, hv, v', hv', h2⟩
    rw [List.mem_singleton.1 hv, List.mem_singleton.1 hv'] at h2
    rw [mem_toList] at hl hl'
    have e1 : ∀ l ∈ D, ∃ p ∈ Ps, l ∈ links p ∧ l.out.1.1 ∈ p.map Prod.fst := by
      intro l hl
      obtain ⟨p, hp, h3⟩ := hP.mem l (.inl (hD l hl))
      refine ⟨p, hp, h3, ?_⟩
      have h4 : s(l.out.1, l.out.2) = l := Burnt.cut_out l
      rw [← h4] at h3
      exact (links_mem h3).1
    obtain ⟨p, hp, h3, h4⟩ := e1 l hl
    obtain ⟨p', hp', h3', h4'⟩ := e1 l' hl'
    have := piece_uniq hP.full hp hp' ((hP.closed hp h2).1 h4) h4'
    exact hne (h1 p hp l hl l' hl' h3 (this ▸ h3'))
  · intro r hr
    obtain ⟨l, hl, rfl⟩ := hm hr
    rw [hc]; rintro _ rfl; exact hD _ hl
  · rw [fl]; exact D.nodup_toList
  · intro r hr l hl
    obtain ⟨l', -, rfl⟩ := hm hr
    simp [contacts] at hl
  · intro r hr
    obtain ⟨l', -, rfl⟩ := hm hr
    simp

/-- **At most `n` cuts in every piece** are `n` classes. -/
theorem Pl.cutset [DecidableEq α] {G H : Links α} (hM : Matching G) {Ps : List (Stack α)} :
    ∀ (n : ℕ) {C : List (List (Row α))} {X E : Links α}, Pl G H C X E → Cov Ps (X ∪ E) →
      ∀ D : Finset (Sym2 (End α)), (∀ l ∈ D, l ∈ X) → (∀ p ∈ Ps, by classical exact (D.filter (· ∈ links p)).card ≤ n) →
      ∃ C', C'.length = C.length + n ∧ Pl G H C' (X \ D) E := by
  classical
  intro n
  induction n with
  | zero =>
    intro C X E h hP D hD h1
    refine ⟨C, rfl, ?_⟩
    have : D = ∅ := by
      by_contra h2
      obtain ⟨l, hl⟩ := nonempty_iff_ne_empty.2 h2
      obtain ⟨p, hp, h3⟩ := hP.mem l (.inl (hD l hl))
      have := card_eq_zero.1 (Nat.le_zero.1 (h1 p hp))
      exact absurd (mem_filter.2 ⟨hl, h3⟩) (by convert notMem_empty l)
    rw [this]; simpa using h
  | succ n ih =>
    intro C X E h hP D hD h1
    let f : Stack α → Option (Sym2 (End α)) := fun p =>
      if h : (D.filter (· ∈ links p)).Nonempty then some h.choose else none
    have hf : ∀ p l, f p = some l → l ∈ D ∧ l ∈ links p := by
      intro p l hl
      by_cases h2 : (D.filter (· ∈ links p)).Nonempty
      · simp only [f, dite_eq_left h2, Option.some_inj] at hl
        rw [← hl]; exact mem_filter.1 h2.choose_spec
      · simp [f, h2] at hl
    let D₁ := D.filter fun l => ∃ p ∈ Ps, f p = some l
    have uni : ∀ p ∈ Ps, ∀ l ∈ D₁, l ∈ links p → f p = some l := by
      intro p hp l hl h2
      obtain ⟨-, p', hp', h3⟩ := mem_filter.1 hl
      have h4 := (hf _ _ h3).2
      induction l with
      | h e g => rwa [piece_uniq hP.full hp hp' (links_mem h2).1 (links_mem h4).1]
    obtain ⟨c, h2⟩ := h.cut_one hM hP D₁ (fun l hl => hD l (mem_filter.1 hl).1)
      fun p hp l hl l' hl' h3 h4 => Option.some_inj.1 ((uni p hp l hl h3).symm.trans (uni p hp l' hl' h4))
    obtain ⟨C', h3, h4⟩ := ih h2 (hP.mono (Set.union_subset_union_left _ Set.sdiff_subset)) (D \ D₁)
      (fun l hl => ⟨hD l (mem_sdiff.1 hl).1, (mem_sdiff.1 hl).2⟩) (by
        intro p hp
        by_cases h5 : (D.filter (· ∈ links p)).Nonempty
        · have h6 : f p = some h5.choose := dite_eq_left h5
          have h7 := mem_filter.1 h5.choose_spec
          have h8 : (D \ D₁).filter (· ∈ links p) ⊆ (D.filter (· ∈ links p)).erase h5.choose := by
            intro l hl
            obtain ⟨hl, h9⟩ := mem_filter.1 hl
            obtain ⟨h10, h11⟩ := mem_sdiff.1 hl
            refine mem_erase.2 ⟨fun e => h11 (mem_filter.2 ⟨h10, p, hp, ?_⟩), mem_filter.2 ⟨h10, h9⟩⟩
            rw [e]; exact h6
          have h9 := card_le_card h8
          rw [card_erase_of_mem h5.choose_spec] at h9
          have h10 : (D.filter (· ∈ links p)).card ≤ n + 1 := by convert h1 p hp
          convert h9.trans (by omega : _ ≤ n)
        · rw [not_nonempty_iff_eq_empty] at h5
          have : (D \ D₁).filter (· ∈ links p) = ∅ := by
            rw [← subset_empty, ← h5]; exact filter_subset_filter _ sdiff_subset
          rw [this]; simp)
    refine ⟨C', by rw [h3]; simp; omega, ?_⟩
    convert h4 using 1
    ext l
    simp only [Set.mem_sdiff, mem_coe, mem_sdiff]
    constructor
    · rintro ⟨a1, a2⟩; exact ⟨⟨a1, fun a3 => a2 (mem_filter.1 a3).1⟩, fun a3 => a2 a3.1⟩
    · rintro ⟨⟨a1, a2⟩, a3⟩; exact ⟨a1, fun a4 => a3 ⟨a4, a2⟩⟩

end Pancake.FT
