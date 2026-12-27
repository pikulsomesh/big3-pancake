import PancakeBounds.Moves
import Mathlib.Data.List.SplitBy

/-!
# The stacks that keep a set of links are the signed orders of its pieces

For a stack `T₀` that realizes `G`, cut `T₀` at every place that is not a link of `G`. The parts are the
pieces `B p`. The stacks that realize `G` are exactly the lists `flat B Π`, for the signed orders `Π` of the
pieces, each once.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α π : Type}

structure PieceSplit (G : Links α) (B : π → Stack α) : Prop where
  /-- every pancake lies in exactly one block, once -/
  nodup : ∀ p, ((B p).map Prod.fst).Nodup
  disj : ∀ p q a, a ∈ (B p).map Prod.fst → a ∈ (B q).map Prod.fst → p = q
  cover : ∀ a, ∃ p, a ∈ (B p).map Prod.fst
  ne : ∀ p, B p ≠ []
  chain : ∀ p, (B p).IsChain fun x y => s(lower x, y) ∈ G
  /-- the outer ends of a block are in no link -/
  top : ∀ p, ∀ x ∈ (B p).head?, ∀ l ∈ G, x ∉ l
  bot : ∀ p, ∀ x ∈ (B p).getLast?, ∀ l ∈ G, lower x ∉ l
  inside : ∀ l ∈ G, ∃ p, l ∈ links (B p)

theorem b_links_append_left {S : Stack α} (T : Stack α) {l : Sym2 (End α)} (h : l ∈ links S) :
    l ∈ links (S ++ T) := by
  obtain ⟨e, f, rfl, A, x, y, B, rfl, h⟩ := h
  exact ⟨e, f, rfl, A, x, y, B ++ T, by simp, h⟩
theorem b_links_append_right (S : Stack α) {T : Stack α} {l : Sym2 (End α)} (h : l ∈ links T) :
    l ∈ links (S ++ T) := by
  obtain ⟨e, f, rfl, A, x, y, B, rfl, h⟩ := h
  exact ⟨e, f, rfl, S ++ A, x, y, B, by simp, h⟩
theorem links_rv {T : Stack α} {l : Sym2 (End α)} (h : l ∈ links T) : l ∈ links (rv T) := by
  obtain ⟨e, f, rfl, A, x, y, B, rfl, h⟩ := h
  refine ⟨e, f, rfl, rv B, (y.1, !y.2), (x.1, !x.2), rv A, by simp [rv], ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; simpa [lower, upper, and_comm] using ⟨h2, h1⟩
  · left; simpa [lower, upper, and_comm] using ⟨h2, h1⟩
theorem links_sgn {T : Stack α} {l : Sym2 (End α)} (h : l ∈ links T) (b : Bool) : l ∈ links (sgn b T) := by
  cases b
  · exact links_rv h
  · exact h

theorem sgn_fst (b : Bool) (T : Stack α) : ((sgn b T).map Prod.fst).Perm (T.map Prod.fst) := by
  cases b
  · simp only [sgn, Bool.false_eq_true, ite_false, rv_fst]; exact List.reverse_perm _
  · exact .refl _

theorem mem_flat {B : π → Stack α} {W : Stack π} {a : α} :
    a ∈ (flat B W).map Prod.fst ↔ ∃ w ∈ W, a ∈ (B w.1).map Prod.fst := by
  simp only [flat, List.map_flatMap, List.mem_flatMap]
  exact exists_congr fun w => and_congr_right fun _ => (sgn_fst _ _).mem_iff

theorem flat_cons (B : π → Stack α) (w : End π) (W : Stack π) :
    flat B (w :: W) = sgn w.2 (B w.1) ++ flat B W := rfl
theorem flat_append (B : π → Stack α) (V W : Stack π) : flat B (V ++ W) = flat B V ++ flat B W := by
  simp [flat]

/-- the top of a stack touches nothing -/
theorem top_free {T S : Stack α} {y : End α} (hn : (T.map Prod.fst).Nodup) (h2 : T = y :: S)
    {l : Sym2 (End α)} (hl : l ∈ links T) : y ∉ l := by
  intro hyl
  obtain ⟨e, f, rfl, A, u, v, V, h3, h4⟩ := hl
  have h5 : y = lower u ∨ y = v := by
    rcases Sym2.mem_iff.1 hyl with rfl | rfl <;> rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact Or.inl h4.symm
    · exact Or.inr h5.symm
    · exact Or.inr h5.symm
    · exact Or.inl h4.symm
  rw [h2] at hn h3
  cases A with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rcases h5 with h5 | h5
    · exact absurd (congrArg Prod.snd h5) (by simp [lower])
    · simp [← h5] at hn
  | cons a A =>
    simp only [List.cons_append, List.cons.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    have h6 : y.1 = u.1 ∨ y.1 = v.1 := h5.imp (fun h => by rw [h]; rfl) (fun h => by rw [h])
    simp only [List.map_cons, List.map_append, List.nodup_cons, List.mem_append, List.mem_cons] at hn
    exact hn.1 (Or.inr (h6.imp id Or.inl))

theorem bot_free {T S : Stack α} {y : End α} (hn : (T.map Prod.fst).Nodup) (h2 : T = S ++ [y])
    {l : Sym2 (End α)} (hl : l ∈ links T) : lower y ∉ l := by
  refine top_free (T := rv T) (S := rv S) ?_ (by rw [h2]; simp [rv, lower]) (links_rv hl)
  rw [rv_fst]; exact List.nodup_reverse.2 hn

theorem b_links_append {S T : Stack α} {l : Sym2 (End α)} (h : l ∈ links (S ++ T)) :
    l ∈ links S ∨ l ∈ links T ∨ ∃ x ∈ S.getLast?, ∃ y ∈ T.head?, l = s(lower x, y) := by
  obtain ⟨e, f, rfl, A, x, y, B, h1, h2⟩ := h
  rcases List.append_eq_append_iff.1 h1 with ⟨M, h3, h4⟩ | ⟨M, h3, h4⟩
  · exact Or.inr (Or.inl ⟨e, f, rfl, M, x, y, B, h4, h2⟩)
  · match M, h3, h4 with
    | [], h3, h4 => exact Or.inr (Or.inl ⟨e, f, rfl, [], x, y, B, by simpa using h4.symm, h2⟩)
    | [m], h3, h4 =>
      simp only [List.singleton_append, List.cons.injEq] at h4
      refine Or.inr (Or.inr ⟨x, by rw [h3, h4.1]; simp, y, by rw [← h4.2]; simp, ?_⟩)
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    | m :: m' :: M, h3, h4 =>
      simp only [List.cons_append, List.cons.injEq] at h4
      exact Or.inl ⟨e, f, rfl, A, x, y, M, by rw [h3, h4.1, h4.2.1], h2⟩

namespace PieceSplit
variable {G : Links α} {B : π → Stack α}

theorem flat_nodup (h : PieceSplit G B) {W : Stack π} (hW : (W.map Prod.fst).Nodup) :
    ((flat B W).map Prod.fst).Nodup := by
  induction W with
  | nil => simp [flat]
  | cons w W ih =>
    rw [List.map_cons, List.nodup_cons] at hW
    rw [flat_cons, List.map_append, List.nodup_append']
    refine ⟨(sgn_fst _ _).nodup_iff.2 (h.nodup _), ih hW.2, ?_⟩
    intro a h1 h2
    obtain ⟨v, hv, h3⟩ := mem_flat.1 h2
    have := h.disj _ _ a ((sgn_fst _ _).mem_iff.1 h1) h3
    exact hW.1 (List.mem_map.2 ⟨v, hv, this.symm⟩)

theorem flat_full (h : PieceSplit G B) {W : Stack π} (hW : Full W) : Full (flat B W) := by
  refine ⟨h.flat_nodup hW.1, fun a => ?_⟩
  obtain ⟨p, hp⟩ := h.cover a
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (hW.2 p)
  exact mem_flat.2 ⟨w, hw, hp⟩

theorem flat_realizes (h : PieceSplit G B) {W : Stack π} (hW : Full W) : Realizes (flat B W) G := by
  intro l hl
  obtain ⟨p, hp⟩ := h.inside l hl
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (hW.2 p)
  obtain ⟨U, V, rfl⟩ := List.append_of_mem hw
  rw [flat_append, flat_cons]
  exact b_links_append_right _ (b_links_append_left _ (links_sgn hp _))

theorem flat_inj (h : PieceSplit G B) : ∀ {V W : Stack π}, flat B V = flat B W → V = W
  | [], [], _ => rfl
  | [], w :: W, e => by
    have : sgn w.2 (B w.1) = [] := (List.append_eq_nil_iff.1 e.symm).1
    have h1 := (sgn_fst w.2 (B w.1)).length_eq
    rw [this] at h1
    exact absurd (List.eq_nil_of_length_eq_zero (by simpa using h1.symm)) (h.ne w.1)
  | v :: V, [], e => by
    have : sgn v.2 (B v.1) = [] := (List.append_eq_nil_iff.1 e).1
    have h1 := (sgn_fst v.2 (B v.1)).length_eq
    rw [this] at h1
    exact absurd (List.eq_nil_of_length_eq_zero (by simpa using h1.symm)) (h.ne v.1)
  | (p, s) :: V, (q, t) :: W, e => by
    rw [flat_cons, flat_cons] at e
    have hd : ∀ (p : π) (s : Bool), ∃ x S, sgn s (B p) = x :: S ∧ x.1 ∈ (B p).map Prod.fst := by
      intro p s
      cases hh : sgn s (B p) with
      | nil =>
        have h1 := (sgn_fst s (B p)).length_eq
        rw [hh] at h1
        exact absurd (List.eq_nil_of_length_eq_zero (by simpa using h1.symm)) (h.ne p)
      | cons x S => exact ⟨x, S, rfl, (sgn_fst s (B p)).mem_iff.1 (by rw [hh]; simp)⟩
    obtain ⟨x, S, h1, h2⟩ := hd p s
    obtain ⟨y, S', h3, h4⟩ := hd q t
    have hxy : x = y := by
      simp only [h1, h3, List.cons_append, List.cons.injEq] at e; exact e.1
    obtain rfl := h.disj p q x.1 h2 (hxy ▸ h4)
    have hst : s = t := by
      -- a block and its reverse begin with different ends
      have key : ∀ C : Stack α, (C.map Prod.fst).Nodup → ∀ x S S', C = x :: S → rv C = x :: S' → False := by
        intro C hC x S S' e1 e2
        rcases List.eq_nil_or_concat S with rfl | ⟨M, y, rfl⟩
        · rw [e1] at e2; simp [rv] at e2
          exact absurd (congrArg Prod.snd e2.1) (by simp)
        · rw [e1] at e2 hC
          have : (y.1, !y.2) = x := by simp [rv] at e2; exact e2.1
          simp only [List.concat_eq_append, List.map_cons, List.map_append, List.map_nil, List.nodup_cons,
            List.mem_append, List.mem_singleton, not_or] at hC
          exact hC.1.2 (by rw [← this])
      subst hxy
      cases s <;> cases t
      · rfl
      · exact (key _ (h.nodup p) x S' S (by simpa [sgn] using h3) (by simpa [sgn] using h1)).elim
      · exact (key _ (h.nodup p) x S S' (by simpa [sgn] using h1) (by simpa [sgn] using h3)).elim
      · rfl
    subst hst
    rw [h.flat_inj (List.append_cancel_left e)]

theorem sgn_chain (h : PieceSplit G B) (p : π) (s : Bool) :
    (sgn s (B p)).IsChain fun x y => s(lower x, y) ∈ G := by
  cases s
  · have := h.chain p
    simp only [sgn, Bool.false_eq_true, ite_false, rv]
    rw [List.isChain_reverse, List.isChain_map]
    refine this.imp fun x y hxy => ?_
    have e : s(lower (y.1, !y.2), ((x.1, !x.2) : End α)) = s(lower x, y) := by
      rw [Sym2.eq_swap]; simp [lower]
    rw [e]; exact hxy
  · exact h.chain p

/-- a chain of links is followed by every stack that realizes them -/
theorem follow {T : Stack α} (hT : (T.map Prod.fst).Nodup) (hG : Realizes T G) :
    ∀ (C : Stack α) (c : End α) (U S : Stack α), (c :: C).IsChain (fun x y => s(lower x, y) ∈ G) →
      T = U ++ c :: S → ∃ S', S = C ++ S'
  | [], _, _, S, _, _ => ⟨S, rfl⟩
  | d :: C, c, U, S, hc, e => by
    rw [List.isChain_cons_cons] at hc
    have h1 := hG hc.1
    cases S with
    | nil =>
      -- nothing lies below `c`
      exfalso
      obtain ⟨e', f, h2, A, x, y, V, h3, h4⟩ := h1
      have h5 : lower c = lower x ∨ lower c = y := by
        rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact Or.inl h4.symm
        · exact Or.inr h5.symm
        · exact Or.inr h5.symm
        · exact Or.inl h4.symm
      have h6 : c.1 ∉ U.map Prod.fst := by
        rw [e] at hT
        simp only [List.map_append, List.nodup_append', List.map_cons, List.map_nil] at hT
        exact fun h => hT.2.2 h (by simp)
      rcases List.eq_nil_or_concat V with rfl | ⟨V, v, rfl⟩
      · have : U = A ++ [x] ∧ c = y := by
          have := List.append_inj' (show U ++ [c] = (A ++ [x]) ++ [y] by rw [← e, h3]; simp) rfl
          exact ⟨this.1, by simpa using this.2⟩
        obtain ⟨rfl, rfl⟩ := this
        rcases h5 with h5 | h5
        · exact h6 (by simp [show c.1 = x.1 from congrArg (·.1) h5])
        · exact absurd (congrArg Prod.snd h5) (by simp [lower])
      · have : U = A ++ x :: y :: V ∧ c = v := by
          have := List.append_inj' (show U ++ [c] = (A ++ x :: y :: V) ++ [v] by rw [← e, h3]; simp) rfl
          exact ⟨this.1, by simpa using this.2⟩
        obtain ⟨rfl, rfl⟩ := this
        rcases h5 with h5 | h5
        · exact h6 (by simp [show c.1 = x.1 from congrArg (·.1) h5])
        · exact h6 (by simp [show c.1 = y.1 from congrArg (·.1) h5])
    | cons z S =>
      have h2 : s(lower c, z) ∈ links T := ⟨_, _, rfl, U, c, z, S, e, Or.inl ⟨rfl, rfl⟩⟩
      obtain rfl := links_unique hT h1 h2
      obtain ⟨S', h3⟩ := follow hT hG C d (U ++ [c]) S hc.2 (by rw [e]; simp)
      exact ⟨S', by rw [h3]; rfl⟩

/-- an end that is in no link is an outer end of its block -/
theorem free_end (h : PieceSplit G B) (y : End α) (hy : ∀ l ∈ G, y ∉ l) :
    ∃ p s C, sgn s (B p) = y :: C := by
  obtain ⟨p, hp⟩ := h.cover y.1
  obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hp
  obtain ⟨U, V, e⟩ := List.append_of_mem hx
  have hc := h.chain p
  by_cases hs : x = y
  · subst hs
    rcases List.eq_nil_or_concat U with rfl | ⟨U, u, rfl⟩
    · exact ⟨p, true, V, by simpa [sgn] using e⟩
    · rw [e] at hc
      have : s(lower u, x) ∈ G := by
        rw [List.concat_eq_append, List.append_assoc, List.isChain_append] at hc
        have := hc.2.1
        rw [List.singleton_append, List.isChain_cons_cons] at this
        exact this.1
      exact absurd (Sym2.mem_mk_right _ _) (hy _ this)
  · have hs : y = lower x := by
      refine Prod.ext hxy.symm ?_
      have : x.2 ≠ y.2 := fun h => hs (Prod.ext hxy h)
      cases h1 : x.2 <;> cases h2 : y.2 <;> simp_all [lower]
    cases V with
    | nil => exact ⟨p, false, rv U, by rw [e, hs]; simp [sgn, rv, lower]⟩
    | cons v V =>
      rw [e] at hc
      have : s(lower x, v) ∈ G := by
        rw [List.isChain_append] at hc
        have := hc.2.1
        rw [List.isChain_cons_cons] at this
        exact this.1
      exact absurd (hs ▸ Sym2.mem_mk_left _ _) (hy _ this)

theorem sgn_bot (h : PieceSplit G B) (p : π) (s : Bool) : ∀ x ∈ (sgn s (B p)).getLast?, ∀ l ∈ G, lower x ∉ l := by
  cases s
  · intro x hx
    simp only [sgn, Bool.false_eq_true, ite_false, rv, List.getLast?_reverse, List.head?_map, Option.mem_def,
      Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := h.top p y hy
    simpa [lower] using this
  · exact h.bot p

/-- **Every stack that realizes `G` is a signed order of the blocks.** -/
theorem exists_order (h : PieceSplit G B) {T : Stack α} (hT : Full T) (hG : Realizes T G) :
    ∃ W : Stack π, Full W ∧ T = flat B W := by
  have key : ∀ (m : ℕ) (W : Stack π) (S : Stack α), S.length ≤ m → T = flat B W ++ S → ∃ W', T = flat B W' := by
    intro m
    induction m with
    | zero =>
      intro W S h1 h2
      have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨W, by rw [h2, this]; simp⟩
    | succ m ih =>
      intro W S h1 h2
      cases S with
      | nil => exact ⟨W, by rw [h2]; simp⟩
      | cons y S =>
        -- the top of the rest is a free end
        have hy : ∀ l ∈ G, y ∉ l := by
          intro l hl hyl
          rcases List.eq_nil_or_concat W with rfl | ⟨W, w, rfl⟩
          · -- the top of `T` touches nothing
            exact top_free hT.1 (show T = y :: S from h2) (hG hl) hyl
          · obtain ⟨M, x, h3⟩ : ∃ M x, sgn w.2 (B w.1) = M ++ [x] := by
              rcases List.eq_nil_or_concat (sgn w.2 (B w.1)) with h3 | ⟨M, x, h3⟩
              · have h4 := (sgn_fst w.2 (B w.1)).length_eq
                rw [h3] at h4
                exact absurd (List.eq_nil_of_length_eq_zero (by simpa using h4.symm)) (h.ne w.1)
              · exact ⟨M, x, by simpa using h3⟩
            have h4 : T = (flat B W ++ M) ++ x :: y :: S := by
              rw [h2, List.concat_eq_append, flat_append]
              change flat B W ++ (sgn w.2 (B w.1) ++ []) ++ _ = _
              rw [h3]; simp
            have h5 : s(y, lower x) ∈ links T := by
              rw [Sym2.eq_swap]; exact ⟨_, _, rfl, _, x, y, S, h4, Or.inl ⟨rfl, rfl⟩⟩
            obtain ⟨f, rfl⟩ := Sym2.mem_iff_exists.1 hyl
            obtain rfl := links_unique hT.1 (hG hl) h5
            exact h.sgn_bot w.1 w.2 x (by rw [h3]; simp) _ hl (Sym2.mem_mk_right _ _)
        obtain ⟨p, s, C, h3⟩ := h.free_end y hy
        have h4 := h.sgn_chain p s
        rw [h3] at h4
        obtain ⟨S', rfl⟩ := follow hT.1 hG C y (flat B W) S h4 h2
        refine ih (W ++ [(p, s)]) S' ?_ ?_
        · simp at h1; omega
        · rw [h2, flat_append]
          change _ = flat B W ++ (sgn s (B p) ++ []) ++ _
          rw [h3]; simp
  obtain ⟨W, hW⟩ := key T.length [] T le_rfl rfl
  refine ⟨W, ⟨?_, fun p => ?_⟩, hW⟩
  · have hn := hT.1
    rw [hW] at hn
    clear hW key
    induction W with
    | nil => simp
    | cons w W ih =>
      rw [flat_cons, List.map_append, List.nodup_append'] at hn
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hw => ?_, ih hn.2.1⟩
      obtain ⟨v, hv, h1⟩ := List.mem_map.1 hw
      obtain ⟨x, V, h2⟩ := List.exists_cons_of_ne_nil (h.ne w.1)
      have h3 : x.1 ∈ (B w.1).map Prod.fst := by rw [h2]; simp
      exact hn.2.2 ((sgn_fst _ _).mem_iff.2 h3) (mem_flat.2 ⟨v, hv, h1 ▸ h3⟩)
  · obtain ⟨x, V, h2⟩ := List.exists_cons_of_ne_nil (h.ne p)
    have h3 : x.1 ∈ (B p).map Prod.fst := by rw [h2]; simp
    have := hT.2 x.1
    rw [hW] at this
    obtain ⟨w, hw, h4⟩ := mem_flat.1 this
    exact List.mem_map.2 ⟨w, hw, h.disj _ _ _ h4 h3⟩

end PieceSplit

/-- **Cutting a stack into blocks.** -/
theorem exists_pieceSplit {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G) :
    ∃ (m : ℕ) (B : Fin m → Stack α), PieceSplit G B ∧ T = flat B ((List.finRange m).map fun i => (i, true)) := by
  classical
  let r : End α → End α → Bool := fun x y => decide (s(lower x, y) ∈ G)
  let L := T.splitBy r
  have hL : L.flatten = T := List.flatten_splitBy r T
  have hflat : T = flat (fun i : Fin L.length => L[i]) ((List.finRange L.length).map fun i => (i, true)) := by
    rw [flat, List.flatMap_map]
    have : (List.finRange L.length).flatMap (fun i => sgn true L[i]) = L.flatten := by
      simp only [sgn, ite_true, List.flatMap]
      congr 1
      exact List.ext_getElem (by simp) (by simp)
    exact hL.symm.trans this.symm
  have hne : ∀ C ∈ L, C ≠ [] := fun C hC h => List.nil_notMem_splitBy r T (h ▸ hC)
  have hsp : ∀ i : Fin L.length, ∃ U V, L = U ++ L[i] :: V := fun i =>
    List.append_of_mem (List.getElem_mem i.2)
  have hn := hT.1
  have hbd : ∀ (U V : List (Stack α)) (C D : Stack α), L = U ++ C :: D :: V → ∀ x ∈ C.getLast?, ∀ y ∈ D.head?,
      s(lower x, y) ∉ G := by
    intro U V C D e x hx y hy
    have h1 := List.isChain_getLast_head_splitBy r T
    change L.IsChain _ at h1
    rw [e, List.isChain_append] at h1
    have h2 := h1.2.1
    rw [List.isChain_cons_cons] at h2
    obtain ⟨ha, hb, h3⟩ := h2.1
    rw [List.getLast?_eq_some_getLast ha, Option.mem_def, Option.some_inj] at hx
    rw [List.head?_eq_some_head hb, Option.mem_def, Option.some_inj] at hy
    rw [hx, hy] at h3
    simpa [r] using h3
  have htop : ∀ (U V : List (Stack α)) (C : Stack α), L = U ++ C :: V → ∀ x ∈ C.head?, ∀ l ∈ G, x ∉ l := by
    intro U V C e x hx l hl hxl
    obtain ⟨C, rfl⟩ : ∃ C', C = x :: C' := by
      cases C with
      | nil => simp at hx
      | cons c C => simp at hx; exact ⟨C, by rw [hx]⟩
    rcases List.eq_nil_or_concat U with rfl | ⟨U, D, rfl⟩
    · exact top_free hn (S := C ++ V.flatten) (by rw [← hL, e]; simp) (hG hl) hxl
    · have hD : D ≠ [] := hne D (by rw [e]; simp)
      obtain ⟨D, d, rfl⟩ := (List.eq_nil_or_concat D).resolve_left hD
      have h5 : s(x, lower d) ∈ links T := by
        rw [Sym2.eq_swap]
        exact ⟨_, _, rfl, U.flatten ++ D, d, x, C ++ V.flatten, by rw [← hL, e]; simp, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨f, rfl⟩ := Sym2.mem_iff_exists.1 hxl
      obtain rfl := links_unique hn (hG hl) h5
      refine hbd U V (D.concat d) (x :: C) (by rw [e]; simp) d (by simp) x (by simp) ?_
      rw [Sym2.eq_swap]; exact hl
  have hbot : ∀ (U V : List (Stack α)) (C : Stack α), L = U ++ C :: V → ∀ x ∈ C.getLast?, ∀ l ∈ G,
      lower x ∉ l := by
    intro U V C e x hx l hl hxl
    obtain ⟨C, rfl⟩ : ∃ C', C = C' ++ [x] := by
      rcases List.eq_nil_or_concat C with rfl | ⟨C, c, rfl⟩
      · simp at hx
      · simp at hx; exact ⟨C, by simp [hx]⟩
    cases V with
    | nil => exact bot_free hn (S := U.flatten ++ C) (by rw [← hL, e]; simp) (hG hl) hxl
    | cons D V =>
      have hD : D ≠ [] := hne D (by rw [e]; simp)
      obtain ⟨d, D, rfl⟩ := List.exists_cons_of_ne_nil hD
      have h5 : s(lower x, d) ∈ links T :=
        ⟨_, _, rfl, U.flatten ++ C, x, d, D ++ V.flatten, by rw [← hL, e]; simp, Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨f, rfl⟩ := Sym2.mem_iff_exists.1 hxl
      obtain rfl := links_unique hn (hG hl) h5
      exact hbd U V (C ++ [x]) (f :: D) e x (by simp) f (by simp) hl
  refine ⟨L.length, fun i => L[i], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hflat⟩
  · intro i
    obtain ⟨U, V, e⟩ := hsp i
    rw [← hL, e] at hn
    simp only [List.flatten_append, List.flatten_cons, List.map_append, List.nodup_append'] at hn
    exact hn.2.1.1
  · -- the parts of a list without repetitions are disjoint
    have key : ∀ L : List (Stack α), (L.flatten.map Prod.fst).Nodup → ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length)
        a, a ∈ L[i].map Prod.fst → a ∈ L[j].map Prod.fst → i = j := by
      intro L
      induction L with
      | nil => intro _ i _ hi; simp at hi
      | cons C L ih =>
        intro h i j hi hj a h1 h2
        rw [List.flatten_cons, List.map_append, List.nodup_append'] at h
        have hin : ∀ (k : ℕ) (hk : k < L.length), a ∈ L[k].map Prod.fst → a ∈ L.flatten.map Prod.fst := by
          intro k hk h3
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h3
          exact List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨_, List.getElem_mem hk, hx⟩, rfl⟩
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j => exact (h.2.2 (by simpa using h1) (hin j (by simpa using hj) (by simpa using h2))).elim
        | succ i =>
          cases j with
          | zero => exact (h.2.2 (by simpa using h2) (hin i (by simpa using hi) (by simpa using h1))).elim
          | succ j =>
            rw [ih h.2.1 i j (by simpa using hi) (by simpa using hj) a (by simpa using h1) (by simpa using h2)]
    intro i j a h1 h2
    exact Fin.ext (key L (by rw [hL]; exact hn) i j i.2 j.2 a h1 h2)
  · intro a
    have := hT.2 a
    rw [hflat] at this
    obtain ⟨w, _, h⟩ := mem_flat.1 this
    exact ⟨w.1, h⟩
  · exact fun i => hne _ (List.getElem_mem i.2)
  · intro i
    have := List.isChain_of_mem_splitBy (r := r) (l := T) (List.getElem_mem i.2)
    exact this.imp fun x y h => by simpa [r] using h
  · intro i; obtain ⟨U, V, e⟩ := hsp i; exact htop U V _ e
  · intro i; obtain ⟨U, V, e⟩ := hsp i; exact hbot U V _ e
  · intro l hl
    have key : ∀ (V U : List (Stack α)), L = U ++ V → l ∈ links V.flatten → ∃ C ∈ V, l ∈ links C := by
      intro V
      induction V with
      | nil => rintro U _ ⟨e, f, _, A, x, y, B, h, _⟩; simp at h
      | cons C V ih =>
        intro U e h
        rcases b_links_append (S := C) (T := V.flatten) (by simpa using h) with h | h | ⟨x, hx, y, _, rfl⟩
        · exact ⟨C, by simp, h⟩
        · obtain ⟨D, hD, h⟩ := ih (U ++ [C]) (by rw [e]; simp) h
          exact ⟨D, by simp [hD], h⟩
        · exact absurd (Sym2.mem_mk_left _ _) (hbot U V C e x hx _ hl)
    obtain ⟨C, hC, h⟩ := key L [] rfl (by rw [hL]; exact hG hl)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
    exact ⟨⟨i, hi⟩, h⟩

/-! ### The number of blocks -/

/-- the links of a stack as a list -/
def lk : Stack α → List (Sym2 (End α))
  | [] => []
  | [_] => []
  | x :: y :: T => s(lower x, y) :: lk (y :: T)

theorem links_single {l : Sym2 (End α)} {z : End α} : l ∉ links [z] := by
  rintro ⟨e, f, _, A, x, y, B, h, _⟩
  have := congrArg List.length h; simp at this; omega

theorem mem_lk {l : Sym2 (End α)} : ∀ {T : Stack α}, l ∈ lk T ↔ l ∈ links T
  | [] => by constructor
             · simp [lk]
             · rintro ⟨e, f, _, A, x, y, B, h, _⟩; simp at h
  | [z] => by simp [lk, links_single]
  | x :: y :: T => by
    rw [lk, List.mem_cons, mem_lk]
    constructor
    · rintro (rfl | h)
      · exact ⟨_, _, rfl, [], x, y, T, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact b_links_append_right [x] h
    · intro h
      rcases b_links_append (S := [x]) (T := y :: T) h with h | h | ⟨u, hu, v, hv, rfl⟩
      · exact absurd h links_single
      · exact Or.inr h
      · simp at hu hv; left; rw [hu, hv]

theorem lk_length : ∀ T : Stack α, T ≠ [] → (lk T).length + 1 = T.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: T, _ => by rw [lk, List.length_cons, lk_length (y :: T) (by simp)]; simp

theorem lk_nodup : ∀ {T : Stack α}, (T.map Prod.fst).Nodup → (lk T).Nodup
  | [], _ => by simp [lk]
  | [_], _ => by simp [lk]
  | x :: y :: T, h => by
    rw [lk, List.nodup_cons]
    refine ⟨fun hl => ?_, lk_nodup (by rw [List.map_cons, List.nodup_cons] at h; exact h.2)⟩
    have h1 : ∀ {l : Sym2 (End α)} {S : Stack α}, l ∈ links S → ∀ e ∈ l, e.1 ∈ S.map Prod.fst := by
      rintro l S ⟨e, f, rfl, A, u, v, B, rfl, h⟩ e' he
      rcases Sym2.mem_iff.1 he with rfl | rfl <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lower, upper]
    have := h1 (mem_lk.1 hl) (lower x) (Sym2.mem_mk_left _ _)
    rw [List.map_cons, List.nodup_cons] at h
    exact h.1 (by simpa [lower] using this)

theorem PieceSplit.card [Fintype α] [Fintype π] {G : Links α} {B : π → Stack α} (h : PieceSplit G B) :
    Fintype.card π + G.ncard = Fintype.card α := by
  classical
  have h1 : G = ((Finset.univ : Finset π).biUnion fun p => (lk (B p)).toFinset : Finset _) := by
    ext l
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      List.mem_toFinset, mem_lk]
    refine ⟨h.inside l, ?_⟩
    rintro ⟨p, e, f, rfl, A, x, y, S, h2, h3⟩
    have := h.chain p
    rw [h2, List.isChain_append] at this
    have := this.2.1
    rw [List.isChain_cons_cons] at this
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this.1
    · rw [Sym2.eq_swap]; exact this.1
  have h2 : ∀ {l : Sym2 (End α)} {S : Stack α}, l ∈ links S → ∃ e ∈ l, e.1 ∈ S.map Prod.fst := by
    rintro l S ⟨e, f, rfl, A, u, v, B, rfl, h | h⟩
    · exact ⟨e, by simp, by rw [← h.1]; simp [lower]⟩
    · exact ⟨f, by simp, by rw [← h.1]; simp [lower]⟩
  have h2' : ∀ {l : Sym2 (End α)} {S : Stack α}, l ∈ links S → ∀ e ∈ l, e.1 ∈ S.map Prod.fst := by
    rintro l S ⟨e, f, rfl, A, u, v, B, rfl, h⟩ e' he
    rcases Sym2.mem_iff.1 he with rfl | rfl <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [lower, upper]
  have h3 : G.ncard = ∑ p, (lk (B p)).length := by
    rw [h1, Set.ncard_coe_finset, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun p _ => List.toFinset_card_of_nodup (lk_nodup (h.nodup p))
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro l h4 h5
      rw [List.mem_toFinset, mem_lk] at h4 h5
      obtain ⟨e, he, h6⟩ := h2 h4
      exact hpq (h.disj p q _ h6 (h2' h5 e he))
  have h4 : Fintype.card α = ∑ p, (B p).length := by
    rw [← Finset.card_univ, show (Finset.univ : Finset α) = Finset.univ.biUnion fun p =>
      ((B p).map Prod.fst).toFinset from ?_, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [List.toFinset_card_of_nodup (h.nodup p), List.length_map]
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro a h4 h5
      rw [List.mem_toFinset] at h4 h5
      exact hpq (h.disj p q a h4 h5)
    · ext a
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, List.mem_toFinset, true_iff]
      exact h.cover a
  rw [h3, h4, Finset.sum_congr rfl fun p _ => (lk_length (B p) (h.ne p)).symm, Finset.sum_add_distrib]
  simp [add_comm]

end Pancake.FT
