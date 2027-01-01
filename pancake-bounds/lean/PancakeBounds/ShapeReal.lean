import PancakeBounds.ShapeRow

/-!
# Checking the lists by the kernel, part 3: from stacks to joinings

`jn_real`: the cuts of a stack give a joining in the sense of `Jn`. `works_arr`: if the joining of a row allows a right run, the row works.
`path_iff`: the joining of a row in a later state is found by walking along the pieces of the first state.
-/

namespace Pancake.FT.SC
open Pancake.Rows
variable {α : Type}

theorem link' {H : Links α} {e f : End α} (h : s(e, f) ∈ H) : SamePiece H e.1 f.1 := Relation.EqvGen.rel _ _ ⟨e.2, f.2, h⟩

theorem closed' {H : Links α} (V : α → Prop) (hV : ∀ e f : End α, s(e, f) ∈ H → V e.1 → V f.1) {a b : α} (h : SamePiece H a b) :
    V a ↔ V b :=
  iff_of_eq (SamePiece.const V (fun e f hef => propext ⟨hV e f hef, hV f e (by rwa [Sym2.eq_swap])⟩) h)

/-! ### The joining of a stack -/

theorem link_pos {T : Stack α} {e f : End α} (h : s(e, f) ∈ links T) :
    ∃ q x y, T[q]? = some x ∧ T[q + 1]? = some y ∧ ((lower x = e ∧ y = f) ∨ (lower x = f ∧ y = e)) := by
  obtain ⟨A, x, y, B, rfl, h'⟩ := facing_of_link h
  exact ⟨A.length, x, y, by simp, by simp, h'⟩

theorem pos_unique {T : Stack α} (hT : (T.map Prod.fst).Nodup) {p q : ℕ} {x y : End α} (h1 : T[p]? = some x) (h2 : T[q]? = some y)
    (h : x.1 = y.1) : p = q := by
  obtain ⟨hp, hx⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨hq, hy⟩ := List.getElem?_eq_some_iff.1 h2
  exact (hT.getElem_inj_iff (hi := by simpa using hp) (hj := by simpa using hq)).1 (by simp [hx, hy, h])

/-- the cut links of the tokens below `2 k` -/
def CL (e : ℕ → End α) (k : ℕ) : Links α := {l | ∃ t < 2 * k, l = s(e t, e (co t))}

/-- the joining of the tokens -/
def JR (e : ℕ → End α) (k : ℕ) (H : Links α) (s t : ℕ) : Prop := s < 2 * k ∧ t < 2 * k ∧ s ≠ t ∧ SamePiece H (e s).1 (e t).1

theorem jn_real {T : Stack α} {G : Links α} (hT : Full T) (hG : Realizes T G) (e : ℕ → End α) (k : ℕ) (hC : CL e k ⊆ G)
    (hi : ∀ s < 2 * k, ∀ t < 2 * k, e s = e t → s = t) : Jn (2 * k) (JR e k (G \ CL e k)) := by
  classical
  have hM := matching_of_realizes hT hG
  have hMH : IsMatching (G \ CL e k) := ⟨fun e f g h h' => hM.1 e f g h.1 h'.1, fun e h => hM.2 e h.1⟩
  have hcut : ∀ t < 2 * k, s(e t, e (co t)) ∈ CL e k := fun t ht => ⟨t, ht, rfl⟩
  have hfr : ∀ t < 2 * k, Free (G \ CL e k) (e t) := by
    rintro t ht f ⟨h1, h2⟩
    exact h2 (by rw [hM.1 _ _ _ h1 (hC (hcut t ht))]; exact hcut t ht)
  refine ⟨fun h => h.1, fun h => ⟨h.2.1, h.1, h.2.2.1.symm, .symm _ _ h.2.2.2⟩, ?_, fun a h => h.2.2.1 rfl, ?_⟩
  · rintro a b c ⟨h1, h2, h3, h4⟩ ⟨-, h6, h7, h8⟩
    exact hi b h2 c h6 (free_unique hMH (hfr a h1) (hfr b h2) (hfr c h6) (fun h => h3 (hi a h1 b h2 h)) (fun h => h7 (hi a h1 c h6 h)) h4 h8)
  -- number of cuts above a letter
  let P : ℕ → Prop := fun q => ∃ x y, T[q]? = some x ∧ T[q + 1]? = some y ∧ s(lower x, y) ∈ CL e k
  let c : α → ℕ := fun a => Nat.count P ((T.map Prod.fst).idxOf a)
  have hc : ∀ {q : ℕ} {x : End α}, T[q]? = some x → c x.1 = Nat.count P q := by
    intro q x h
    have h1 : x.1 ∈ T.map Prod.fst := hT.2 _
    have h2 := List.idxOf_lt_length_iff.2 h1
    have h3 : T[(T.map Prod.fst).idxOf x.1]? = some (T[(T.map Prod.fst).idxOf x.1]'(by simpa using h2)) := List.getElem?_eq_getElem _
    have h4 := List.getElem_idxOf h2
    rw [List.getElem_map] at h4
    show Nat.count P _ = _
    rw [pos_unique hT.1 h3 h h4]
  have hconst : ∀ {a b : α}, SamePiece (G \ CL e k) a b → c a = c b := by
    intro a b h
    refine SamePiece.const c (fun e' f hef => ?_) h
    obtain ⟨q, x, y, h1, h2, h3⟩ := link_pos (hG hef.1)
    have h4 : ¬ P q := by
      rintro ⟨x', y', h4, h5, h6⟩
      rw [h1] at h4; rw [h2] at h5
      obtain rfl := Option.some.inj h4
      obtain rfl := Option.some.inj h5
      refine hef.2 ?_
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h6
      · rwa [Sym2.eq_swap]
    have h5 : c x.1 = c y.1 := by rw [hc h1, hc h2, Nat.count_succ, ite_eq_right h4, add_zero]
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h5
    · exact h5.symm
  have hori : ∀ t < 2 * k, ∃ q x y, T[q]? = some x ∧ T[q + 1]? = some y ∧ P q ∧
      ((lower x = e t ∧ c (e t).1 = Nat.count P q ∧ c (e (co t)).1 = Nat.count P q + 1) ∨
       (y = e t ∧ c (e t).1 = Nat.count P q + 1 ∧ c (e (co t)).1 = Nat.count P q)) := by
    intro t ht
    obtain ⟨q, x, y, h1, h2, h3⟩ := link_pos (hG (hC (hcut t ht)))
    have h4 : P q := by
      refine ⟨x, y, h1, h2, ?_⟩
      rcases h3 with ⟨h3, h5⟩ | ⟨h3, h5⟩
      · rw [h3, h5]; exact hcut t ht
      · rw [h3, h5, Sym2.eq_swap]; exact hcut t ht
    have h5 : c y.1 = Nat.count P q + 1 := by rw [hc h2, Nat.count_succ, ite_eq_left h4]
    have h6 : c (lower x).1 = Nat.count P q := (show c (lower x).1 = c x.1 from rfl).trans (hc h1)
    refine ⟨q, x, y, h1, h2, h4, ?_⟩
    rcases h3 with ⟨h3, h7⟩ | ⟨h3, h7⟩
    · exact Or.inl ⟨h3, h3 ▸ h6, h7 ▸ h5⟩
    · exact Or.inr ⟨h7, h7 ▸ h5, h3 ▸ h6⟩
  refine ⟨fun t => (c (e t).1 : ℤ), fun t ht => ?_, ?_⟩
  · obtain ⟨q, x, y, -, -, -, h | h⟩ := hori t ht <;> · obtain ⟨-, h1, h2⟩ := h; simp only [h1, h2]; push_cast; omega
  · rintro s t ⟨hs, ht, hne, h⟩
    have h1 := hconst h
    obtain ⟨q, x, y, a1, a2, a3, a4⟩ := hori s hs
    obtain ⟨q', x', y', b1, b2, b3, b4⟩ := hori t ht
    refine ⟨congrArg Nat.cast h1, ?_⟩
    rcases a4 with ⟨a4, a5, a6⟩ | ⟨a4, a5, a6⟩ <;> rcases b4 with ⟨b4, b5, b6⟩ | ⟨b4, b5, b6⟩
    · obtain rfl := Nat.count_injective a3 b3 (by omega)
      rw [a1] at b1
      exact absurd (hi s hs t ht (by rw [← a4, ← b4, Option.some.inj b1])) hne
    · simp only [a5, a6, b5, b6]; push_cast; ring
    · simp only [a5, a6, b5, b6]; push_cast; ring
    · obtain rfl := Nat.count_injective a3 b3 (by omega)
      rw [a2] at b2
      exact absurd (hi s hs t ht (by rw [← a4, ← b4, Option.some.inj b2])) hne

/-! ### Rows that work -/

/-- `bldT` for named cuts -/
def bld {ι : Type} : List ι → List ℕ → List (Cut ι)
  | [], _ => []
  | v :: vs, ps => rv ((bld vs ps.tail).take (ps.headD 0)) ++ (v, true) :: (bld vs ps.tail).drop (ps.headD 0)

theorem run_bld {ι : Type} (vs : List ι) : ∀ ps, Run vs (bld vs ps) := by
  induction vs with
  | nil => intro ps; exact .nil
  | cons v vs ih =>
    intro ps
    exact Run.insert (by rw [List.take_append_drop]; exact ih _) v

theorem bld_map {ι : Type} (g : Cut ι → ℕ) (hg : ∀ i b, g (i, !b) = co (g (i, b))) (vs : List ι) :
    ∀ ps, (bld vs ps).map g = bldT (vs.map fun i => g (i, true)) ps := by
  induction vs with
  | nil => intro ps; rfl
  | cons v vs ih =>
    intro ps
    simp only [bld, bldT, List.map_cons, List.map_append, ← ih, List.map_drop, rv, List.map_reverse, List.map_map, ← List.map_take]
    congr 2
    refine List.map_congr_left fun x _ => ?_
    exact hg x.1 x.2

theorem face_facing {ι : Type} (g : Cut ι → ℕ) (hg : ∀ i b, g (i, !b) = co (g (i, b))) (hi : Function.Injective g) :
    ∀ (L : List (Cut ι)) (x y : Cut ι), (g x, g y) ∈ adjT (L.map g) → ∃ A p q B, L = A ++ p :: q :: B ∧ lower p = x ∧ upper q = y := by
  intro L
  induction L with
  | nil => intro x y h; simp [adjT] at h
  | cons p L ih =>
    intro x y h
    cases L with
    | nil => simp [adjT] at h
    | cons q L =>
      simp only [List.map_cons, adjT, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2⟩ | h
      · exact ⟨[], p, q, L, rfl, hi (by rw [h1]; exact hg p.1 p.2), (hi h2).symm⟩
      · obtain ⟨A, p', q', B, h1, h2⟩ := ih x y (by simpa using h)
        exact ⟨p :: A, p', q', B, by rw [h1]; rfl, h2⟩

/-- the row with the output tokens `r` -/
def rowE (e : ℕ → End α) (r : List ℕ) : Row α := r.map fun o => (e (co o), e o)

theorem works_arr {T : Stack α} {G : Links α} (hT : Full T) (hG : Realizes T G) (e : ℕ → End α) (n : ℕ) (hC : CL e n ⊆ G)
    (hi : ∀ s < 2 * n, ∀ t < 2 * n, e s = e t → s = t) (h : Arr n (JR e n (G \ CL e n))) : ∃ rev, Works G (rowE e (outs n rev)) := by
  obtain ⟨rev, ps, h⟩ := h
  refine ⟨rev, ?_⟩
  let g : Cut (Fin n) → ℕ := fun x => 2 * x.1 + (if x.2 = rev then 0 else 1)
  have hg : ∀ i b, g (i, !b) = co (g (i, b)) := by
    intro i b; simp only [g, co]; cases b <;> cases rev <;> simp <;> omega
  have hgi : Function.Injective g := by
    rintro ⟨i, b⟩ ⟨j, d⟩ h
    simp only [g] at h
    have h1 : (i : ℕ) = j := by split at h <;> split at h <;> omega
    have h2 : b = d := by cases b <;> cases d <;> cases rev <;> simp at h ⊢ <;> omega
    rw [Fin.ext h1, h2]
  have hlt : ∀ x, g x < 2 * n := by rintro ⟨i, b⟩; have := i.2; simp only [g]; split <;> omega
  have hsur : ∀ t < 2 * n, ∃ x, g x = t := by
    intro t ht
    refine ⟨(⟨t / 2, by omega⟩, if t % 2 = 0 then rev else !rev), ?_⟩
    simp only [g]; split <;> cases rev <;> simp <;> omega
  let vs : List (Fin n) := bif rev then (List.finRange n).reverse else List.finRange n
  have hv : ∀ i, i ∈ vs := by intro i; cases rev <;> simp [vs]
  have hvn : vs.Nodup := by cases rev <;> simp [vs, List.nodup_finRange]
  have ho : vs.map (fun i => g (i, true)) = outs n rev := by
    have h0 : ∀ f : ℕ → ℕ, (List.range n).map f = (List.finRange n).map fun i : Fin n => f i.1 := by
      intro f; apply List.ext_getElem <;> simp
    cases rev <;> simp [vs, outs, g, h0]
  have hrow : row (fun x => e (g x)) vs = rowE e (outs n rev) := by
    rw [← ho, rowE, row, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have := hg i true
    simp only [Bool.not_true] at this
    simp [this]
  have hcut : cuts (rowE e (outs n rev)) = CL e n := by
    rw [← hrow]
    ext l
    simp only [cuts, row, List.mem_map, CL, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨i, -, rfl⟩, rfl⟩
      exact ⟨g (i, false), hlt _, by rw [← hg i false]; rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨i, b⟩, rfl⟩ := hsur t ht
      refine ⟨_, ⟨i, hv i, rfl⟩, ?_⟩
      rw [← hg i b]
      cases b
      · rfl
      · exact Sym2.eq_swap
  rw [← hrow] at hcut ⊢
  refine works_named hT hG (fun x => e (g x)) hv (hcut ▸ hC) ?_ (bld vs ps) (run_bld vs ps) fun x y hxy hs => ?_
  · rw [row, List.map_map]
    refine hvn.map_on fun i _ j _ hij => ?_
    simp only [Function.comp, cut, Sym2.eq_iff] at hij
    rcases hij with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact (Prod.mk.inj (hgi (hi _ (hlt _) _ (hlt _) h1))).1
  · rw [hcut] at hs
    have h1 := h (g x) (g y) ⟨hlt _, hlt _, fun h => hxy (congrArg Prod.fst (hgi h)), hs⟩
    rw [← ho, ← bld_map g hg, Face] at h1
    rcases h1 with h1 | h1
    · obtain ⟨A, p, q, B, h2, h3, h4⟩ := face_facing g hg hgi _ _ _ h1
      exact ⟨A, p, q, B, h2, Or.inl ⟨h3, h4⟩⟩
    · obtain ⟨A, p, q, B, h2, h3, h4⟩ := face_facing g hg hgi _ _ _ h1
      exact ⟨A, p, q, B, h2, Or.inr ⟨h3, h4⟩⟩

/-! ### Later states -/

variable {m : ℕ} {R : ℕ → ℕ → Prop} {X : List (ℕ × ℕ)}

theorem PP.snoc {n : ℕ} : ∀ {s p r : ℕ}, PP R X n s p → look X p ≠ 77 → R (look X p) r → PP R X (n + 1) s r := by
  induction n with
  | zero => intro s p r h h1 h2; exact ⟨p, h, h1, h2⟩
  | succ n ih => rintro s p r ⟨q, h3, h4, h5⟩ h1 h2; exact ⟨q, h3, h4, ih h5 h1 h2⟩

/-- what is reached from `s` -/
def SS (R : ℕ → ℕ → Prop) (X : List (ℕ × ℕ)) (s r : ℕ) : Prop :=
  r = s ∨ (∃ n, PP R X n s r) ∨ ∃ p n, PP R X n s p ∧ look X p = r ∧ r ≠ 77

theorem SS.back (hR : Jn m R) : ∀ n s p r, PP R X n s p → R p r → SS R X s r := by
  intro n
  induction n with
  | zero => intro s p r h h1; exact Or.inl (hR.func h1 (hR.symm h))
  | succ n ih =>
    rintro s p r ⟨q, h2, h3, h4⟩ h1
    rcases ih _ p r h4 h1 with h5 | ⟨j, h5⟩ | ⟨p', j, h5, h6, h7⟩
    · exact Or.inr (Or.inr ⟨q, 0, h2, h5.symm, h5 ▸ h3⟩)
    · exact Or.inr (Or.inl ⟨j + 1, q, h2, h3, h5⟩)
    · exact Or.inr (Or.inr ⟨p', j + 1, ⟨q, h2, h3, h5⟩, h6, h7⟩)

theorem path_iff {e : ℕ → End α} {k : ℕ} {H H' : Links α} (hR : Jn (2 * k) (JR e k H)) (hX : ∀ p, look X p ≠ 77 → look X (look X p) = p ∧ p ≠ 77)
    (hlt : ∀ p, look X p ≠ 77 → p < 2 * k) (h1 : ∀ l ∈ H', l ∈ H ∨ ∃ p, look X p ≠ 77 ∧ l = s(e p, e (look X p)))
    (h2 : H ⊆ H') (h3 : ∀ p, look X p ≠ 77 → s(e p, e (look X p)) ∈ H')
    {s t : ℕ} (hs : s < 2 * k) (ht : t < 2 * k) (hst : s ≠ t) (hs' : look X s = 77) (ht' : look X t = 77) :
    SamePiece H' (e s).1 (e t).1 ↔ ∃ n, PP (JR e k H) X n s t := by
  constructor
  · intro h
    have hlt' : ∀ p, look X p ≠ 77 → look X p < 2 * k := fun p hp => hlt _ (by rw [(hX p hp).1]; exact (hX p hp).2)
    have clR : ∀ p r, SS (JR e k H) X s p → JR e k H p r → SS (JR e k H) X s r := by
      rintro p r (rfl | ⟨n, h4⟩ | ⟨p', n, h4, h5, h6⟩) h7
      · exact Or.inr (Or.inl ⟨0, h7⟩)
      · exact SS.back hR n s p r h4 h7
      · exact Or.inr (Or.inl ⟨n + 1, h4.snoc (h5 ▸ h6) (h5 ▸ h7)⟩)
    have clX : ∀ p, SS (JR e k H) X s p → look X p ≠ 77 → SS (JR e k H) X s (look X p) := by
      rintro p (rfl | ⟨n, h4⟩ | ⟨p', n, h4, h5, h6⟩) h7
      · exact absurd hs' h7
      · exact Or.inr (Or.inr ⟨p, n, h4, rfl, h7⟩)
      · subst h5; rw [(hX p' h6).1]; exact Or.inr (Or.inl ⟨n, h4⟩)
    have go : ∀ p < 2 * k, ∀ q < 2 * k, SS (JR e k H) X s p → SamePiece H (e p).1 (e q).1 → SS (JR e k H) X s q := by
      intro p hp q hq h4 h5
      by_cases hpq : p = q
      · exact hpq ▸ h4
      · exact clR p q h4 ⟨hp, hq, hpq, h5⟩
    have key := (closed' (fun a => ∃ p < 2 * k, SS (JR e k H) X s p ∧ SamePiece H (e p).1 a) (fun e' f hef => by
      rintro ⟨p, hp, h4, h5⟩
      rcases h1 _ hef with h6 | ⟨q, hq, h6⟩
      · exact ⟨p, hp, h4, h5.trans _ _ _ (link' h6)⟩
      · rcases Sym2.eq_iff.1 h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, hlt' q hq, clX q (go p hp q (hlt q hq) h4 h5) hq, .refl _⟩
        · refine ⟨q, hlt q hq, ?_, .refl _⟩
          have := clX _ (go p hp _ (hlt' q hq) h4 h5) (by rw [(hX q hq).1]; exact (hX q hq).2)
          rwa [(hX q hq).1] at this) h).1 ⟨s, hs, Or.inl rfl, .refl _⟩
    obtain ⟨p, hp, h4, h5⟩ := key
    rcases go p hp t ht h4 h5 with h6 | h6 | ⟨p', n, -, h7, h8⟩
    · exact absurd h6.symm hst
    · exact h6
    · subst h7; rw [(hX p' h8).1] at ht'; exact absurd ht' (hX p' h8).2
  · rintro ⟨n, h⟩
    clear hs ht hst hs' ht'
    induction n generalizing s with
    | zero => exact h.2.2.2.mono_links h2
    | succ n ih =>
      obtain ⟨p, h4, h5, h6⟩ := h
      exact .trans _ _ _ (h4.2.2.2.mono_links h2) (.trans _ _ _ (link' (h3 p h5)) (ih h6))

end Pancake.FT.SC
