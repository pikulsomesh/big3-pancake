import PancakeBounds.PlanGood

/-!
# Adding a leaf to a row

Towards Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200), Section 4, Lemma 6. A pancake `X` with a cut on each side is
put at the end `e` of a row: one of its two cuts becomes a row of its own, done first, the other one a
new last visit of the row. For this at most one link in a row is not enough: a piece that joins the two ends of one
and the same cut has to be counted as well (`OneLinkAll`, `Tight`).
-/

namespace Pancake.FT
open Pancake.Rows
variable {α : Type}

/-! ### The states are matchings -/

private theorem visit_cut {r : Row α} {v : Visit α} (h : v ∈ r) : s(v.1, v.2) ∈ cuts r := ⟨v, h, rfl⟩

/-- visits of a row with a common end are equal -/
private theorem visit_eq {G : Links α} (hG : IsMatching G) {r : Row α} (hc : cuts r ⊆ G) (hn : (r.map cut).Nodup)
    {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r) {u : End α} (h : u = v.1 ∨ u = v.2)
    (h' : u = v'.1 ∨ u = v'.2) : v = v' := by
  refine List.inj_on_of_nodup_map hn hv hv' ?_
  have key : ∀ {v : Visit α}, v ∈ r → (u = v.1 ∨ u = v.2) → ∃ f, s(u, f) ∈ G ∧ cut v = s(u, f) := by
    intro v hv h
    have h1 := hc (visit_cut hv)
    rcases h with rfl | rfl
    · exact ⟨_, h1, rfl⟩
    · exact ⟨v.1, by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
  obtain ⟨f, h1, h2⟩ := key hv h
  obtain ⟨f', h1', h2'⟩ := key hv' h'
  rw [h2, h2', hG.1 _ _ _ h1 h1']

private theorem split_inj {β : Type} {A A' B B' : List β} {v : β} (hn : (A ++ v :: B).Nodup)
    (h : A ++ v :: B = A' ++ v :: B') : A = A' ∧ B = B' := by
  have h1 : v ∉ A := fun h => (List.nodup_append.1 hn).2.2 _ h _ (by simp) rfl
  have hn' := h ▸ hn
  have h1' : v ∉ A' := fun h => (List.nodup_append.1 hn').2.2 _ h _ (by simp) rfl
  rcases List.append_eq_append_iff.1 h with ⟨M, rfl, h4⟩ | ⟨M, rfl, h4⟩
  · cases M with
    | nil => simp at h4; simp [h4]
    | cons m M => simp at h4; exact absurd (by simp [h4.1]) h1'
  · cases M with
    | nil => simp at h4; simp [h4]
    | cons m M => simp at h4; exact absurd (by simp [h4.1]) h1

private theorem contact_ends {r : Row α} {e f : End α} (h : s(e, f) ∈ contacts r) :
    ∃ A v v' B, r = A ++ v :: v' :: B ∧ ((e = v.2 ∧ f = v'.1) ∨ (e = v'.1 ∧ f = v.2)) := by
  obtain ⟨A, v, v', B, h1, h2⟩ := mem_contacts_iff.1 h
  exact ⟨A, v, v', B, h1, Sym2.eq_iff.1 h2⟩

private theorem matching_perform {G : Links α} (hG : IsMatching G) {r : Row α} (hc : cuts r ⊆ G)
    (hn : (r.map cut).Nodup) : IsMatching (perform G r) := by
  have hr := hn.of_map
  have ve := fun {v v' : Visit α} (h : v ∈ r) (h' : v' ∈ r) {u} => visit_eq hG hc hn h h' (u := u)
  have ne : ∀ v ∈ r, v.1 ≠ v.2 := fun v hv h => hG.2 v.1 (by
    have := hc (visit_cut hv); rwa [← h] at this)
  -- an end in a contact is in no link that is left
  have old : ∀ {e f g}, s(e, f) ∈ contacts r → s(e, g) ∈ G \ cuts r → False := by
    intro e f g h h'
    obtain ⟨A, v, v', B, rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := contact_ends h
    · have h1 := visit_cut (r := A ++ v :: v' :: B) (v := v) (by simp)
      rw [Sym2.eq_swap] at h1
      exact h'.2 (by rwa [← hG.1 _ _ _ (hc h1) h'.1])
    · have h1 := visit_cut (r := A ++ v :: v' :: B) (v := v') (by simp)
      exact h'.2 (by rwa [← hG.1 _ _ _ (hc h1) h'.1])
  constructor
  · rintro e f g (h | h) (h' | h')
    · exact hG.1 _ _ _ h.1 h'.1
    · exact (old h' h).elim
    · exact (old h h').elim
    · obtain ⟨A, v, v', B, h1, h2⟩ := contact_ends h
      obtain ⟨A', w, w', B', h1', h2'⟩ := contact_ends h'
      have m1 : v ∈ r := by simp [h1]
      have m2 : v' ∈ r := by simp [h1]
      have m3 : w ∈ r := by simp [h1']
      have m4 : w' ∈ r := by simp [h1']
      rcases h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;> rcases h2' with ⟨h3', rfl⟩ | ⟨h3', rfl⟩
      · obtain rfl := ve m1 m3 (Or.inr h3) (Or.inr h3')
        have := (split_inj (h1 ▸ hr) (h1.symm.trans h1')).2
        simp only [List.cons.injEq] at this; rw [this.1]
      · obtain rfl := ve m1 m4 (Or.inr h3) (Or.inl h3')
        exact absurd (h3'.symm.trans h3) (ne _ m1)
      · obtain rfl := ve m2 m3 (Or.inl h3) (Or.inr h3')
        exact absurd (h3.symm.trans h3') (ne _ m2)
      · obtain rfl := ve m2 m4 (Or.inl h3) (Or.inl h3')
        have h5 : (A ++ [v]) ++ v' :: B = (A' ++ [w]) ++ v' :: B' := by
          simpa using h1.symm.trans h1'
        have := (split_inj (by simpa using h1 ▸ hr) h5).1
        rw [(List.append_inj' this rfl).2 |> List.singleton_inj.1]
  · rintro e (h | h)
    · exact hG.2 e h.1
    · obtain ⟨A, v, v', B, h1, h2⟩ := contact_ends h
      have m1 : v ∈ r := by simp [h1]
      have m2 : v' ∈ r := by simp [h1]
      have : v = v' := by
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact ve m1 m2 (Or.inr h3) (Or.inl h4)
        · exact ve m1 m2 (Or.inr h4) (Or.inl h3)
      subst this
      rw [h1] at hr; simp [List.nodup_append] at hr

private theorem Proper.cuts_after {G : Links α} {rs₁ rs₂ : List (Row α)} {r : Row α}
    (h : Proper G (rs₁ ++ r :: rs₂)) : cuts r ⊆ afterRows G rs₁ := by
  refine fun l hl => Or.inl ⟨h.sub r (by simp) hl, ?_⟩
  rintro ⟨r', hr', v', hv', rfl⟩
  obtain ⟨v, hv, e⟩ := hl
  have := h.nodup
  simp only [List.flatten_append, List.flatten_cons, List.map_append, List.nodup_append] at this
  refine this.2.2 _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨r', hr', hv'⟩)) (cut v) ?_ e
  exact List.mem_append_left _ (List.mem_map_of_mem hv)

private theorem Proper.row_nodup {G : Links α} {rs : List (Row α)} (h : Proper G rs) {r : Row α} (hr : r ∈ rs) :
    (r.map cut).Nodup :=
  h.nodup.sublist ((List.sublist_flatten_of_mem hr).map _)

private theorem matching_after {G : Links α} (hG : IsMatching G) (rs₂ : List (Row α)) : ∀ rs₁ : List (Row α),
    Proper G (rs₁ ++ rs₂) → IsMatching (afterRows G rs₁) := by
  intro rs₁
  induction rs₁ using List.reverseRecOn generalizing rs₂ with
  | nil => intro _; rwa [after_nil]
  | append_singleton rs₁ r ih =>
    intro h
    have h' : Proper G (rs₁ ++ r :: rs₂) := by simpa using h
    rw [← after_append h']
    exact matching_perform (ih _ h') h'.cuts_after (h'.row_nodup (by simp))

/-! ### Pieces -/

/-- a pancake without links is alone -/
private theorem alone {K : Links α} {X : α} (hK : ∀ b f, s((X, b), f) ∉ K) {a b : α} (h : SamePiece K a b) :
    a = X ↔ b = X := by
  refine iff_of_eq (SamePiece.const (fun a => a = X) (fun e f hef => ?_) h)
  have h1 : e.1 ≠ X := by rintro rfl; exact hK e.2 f hef
  have h2 : f.1 ≠ X := by rintro rfl; exact hK f.2 e (by rwa [Sym2.eq_swap])
  simp [h1, h2]

/-- a pancake hanging at one link does not matter for the others -/
private theorem drop_leaf {K K' : Links α} {X : α} {b : Bool} {e : End α} (hK : ∀ b f, s((X, b), f) ∉ K)
    (he : e.1 ≠ X) (h : K' ⊆ K ∪ {s((X, b), e)}) {a a' : α} (ha : a ≠ X) (ha' : a' ≠ X)
    (g : SamePiece K' a a') : SamePiece K a a' := by
  classical
  have := SamePiece.map (H := K) (fun z => if z = X then e.1 else z) (fun x y hxy => ?_) g
  · simpa [ha, ha'] using this
  · rcases h hxy with h1 | h1
    · have h2 : x.1 ≠ X := by rintro rfl; exact hK x.2 y h1
      have h3 : y.1 ≠ X := by rintro rfl; exact hK y.2 x (by rwa [Sym2.eq_swap])
      simp only [h2, h3, ite_false]
      exact .rel _ _ ⟨x.2, y.2, h1⟩
    · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp [he]; exact .refl _)

/-- **The choice of the side.** `l` and `r₀` lie on one piece of `H`, but it is taken apart between them, which gives
`H'`. Then one of them can be added to the ends `Z` without a second link. -/
private theorem choose_side {H H' : Links α} (hs : H' ⊆ H) (hM : IsMatching H') {Z : Set (End α)} {l r₀ s t : End α}
    (hZ : ∀ u ∈ Z, Free H' u) (hl : Free H' l) (hr : Free H' r₀) (hlZ : l ∉ Z) (hrZ : r₀ ∉ Z) (hlr : l ≠ r₀)
    (h1 : ∀ u ∈ Z, ∀ w ∈ Z, u ≠ w → SamePiece H u.1 w.1 → s(u, w) = s(s, t))
    (hp : SamePiece H l.1 r₀.1) :
    ∃ c, (c = l ∨ c = r₀) ∧ ∃ s t, ∀ u ∈ insert c Z, ∀ w ∈ insert c Z, u ≠ w → SamePiece H' u.1 w.1 →
      s(u, w) = s(s, t) := by
  -- an end that is linked to nothing can be added
  have easy : ∀ c, (¬ ∃ u ∈ Z, SamePiece H' c.1 u.1) → ∃ s t, ∀ u ∈ insert c Z, ∀ w ∈ insert c Z, u ≠ w →
      SamePiece H' u.1 w.1 → s(u, w) = s(s, t) := by
    intro c hc
    refine ⟨s, t, ?_⟩
    rintro u (rfl | hu) w (rfl | hw) hne h
    · exact absurd rfl hne
    · exact absurd ⟨w, hw, h⟩ hc
    · exact absurd ⟨u, hu, h.symm⟩ hc
    · exact h1 u hu w hw hne (h.mono_links hs)
  by_cases hL : ∃ u ∈ Z, SamePiece H' l.1 u.1
  swap; · exact ⟨l, Or.inl rfl, easy l hL⟩
  by_cases hR : ∃ u ∈ Z, SamePiece H' r₀.1 u.1
  swap; · exact ⟨r₀, Or.inr rfl, easy r₀ hR⟩
  obtain ⟨a, ha, hla⟩ := hL
  obtain ⟨d, hd, hrd⟩ := hR
  have nl : ∀ u ∈ Z, l ≠ u := fun u hu h => hlZ (h ▸ hu)
  have nr : ∀ u ∈ Z, r₀ ≠ u := fun u hu h => hrZ (h ▸ hu)
  have had : a ≠ d := by
    rintro rfl
    exact hlr (free_unique hM (hZ a ha) hl hr (nl a ha).symm (nr a ha).symm hla.symm hrd.symm)
  -- the only link of `H` is that of `a` and `d` through the place taken apart
  have h2 := h1 a ha d hd had (((hla.mono_links hs).symm.trans _ _ _ hp).trans _ _ _ (hrd.mono_links hs))
  have only : ∀ u ∈ Z, SamePiece H' l.1 u.1 → u = a := fun u hu h =>
    free_unique hM hl (hZ u hu) (hZ a ha) (nl u hu) (nl a ha) h hla
  have none : ∀ g ∈ Z, a ≠ g → ¬ SamePiece H' a.1 g.1 := fun g hg h h' =>
    h (only g hg (hla.trans _ _ _ h')).symm
  refine ⟨l, Or.inl rfl, l, a, ?_⟩
  rintro u (rfl | hu) w (rfl | hw) hne h
  · exact absurd rfl hne
  · rw [only w hw h]
  · rw [only u hu h.symm]; exact Sym2.eq_swap
  · have h3 := (h1 u hu w hw hne (h.mono_links hs)).trans h2.symm
    rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h (none _ hw had)
    · exact absurd h.symm (none _ hu had)

theorem OneLinkAll.oneLink {G H : Links α} (hG : IsMatching G) {r : Row α} (hc : cuts r ⊆ G)
    (hn : (r.map cut).Nodup) {s t : End α} (h : OneLinkAll H r s t) : OneLink H r s t := by
  have ce : ∀ v ∈ r, ∀ u : End α, (u = v.1 ∨ u = v.2) → CutEnd r u := by
    rintro v hv u (rfl | rfl)
    · exact ⟨_, visit_cut hv⟩
    · exact ⟨v.1, by rw [Sym2.eq_swap]; exact visit_cut hv⟩
  intro v hv v' hv' hne u w hu hw hp
  refine h u w (ce v hv u hu) (ce v' hv' w hw) ?_ hp
  rintro rfl
  exact hne (visit_eq hG hc hn hv hv' hu hw)

/-! ### The new rows -/

private theorem contacts_snoc (P : Row α) (v x : Visit α) (l) :
    l ∈ contacts (P ++ [v] ++ [x]) ↔ l ∈ contacts (P ++ [v]) ∨ l = s(v.2, x.1) := by
  induction P with
  | nil => simp [contacts]
  | cons a P ih => cases P with
    | nil => simp [contacts]
    | cons b P => simp only [List.cons_append, contacts, List.mem_cons] at ih ⊢; rw [ih, or_assoc]

private theorem cuts_snoc (r : Row α) (x : Visit α) : cuts (r ++ [x]) = cuts r ∪ {cut x} := by
  ext l
  simp only [cuts, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  rfl

private theorem perm_mid {β : Type} {A B R R' : List β} (o : β) (h : R'.Perm R) :
    (A ++ ((R' ++ [o]) ++ B)).Perm (o :: (A ++ (R ++ B))) := by
  rw [List.append_assoc, List.singleton_append]
  have h1 : (R' ++ o :: B).Perm (o :: (R ++ B)) := List.perm_middle.trans (.cons _ (h.append_right B))
  exact (h1.append_left A).trans List.perm_middle

private theorem split_cases {β : Type} {x y q : β} {A B L M : List β} (h : x :: A ++ y :: B = L ++ q :: M) :
    (L = [] ∧ q = x) ∨ (∃ L' M', L = x :: L' ∧ A = L' ++ q :: M') ∨ (L = x :: A ∧ q = y) ∨
      ∃ L', L = x :: A ++ y :: L' ∧ B = L' ++ q :: M := by
  cases L with
  | nil => simp at h; exact Or.inl ⟨rfl, h.1.symm⟩
  | cons z L =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    right
    rcases List.append_eq_append_iff.1 h with ⟨N, rfl, h4⟩ | ⟨N, rfl, h4⟩
    · cases N with
      | nil => simp at h4; simp [h4]
      | cons n N => simp at h4; obtain ⟨rfl, rfl⟩ := h4; exact Or.inr (Or.inr ⟨N, by simp, rfl⟩)
    · cases N with
      | nil => simp at h4; simp [h4]
      | cons n N => simp at h4; obtain ⟨rfl, rfl⟩ := h4; exact Or.inl ⟨L, N, rfl, rfl⟩

private theorem rows_old {β : Type} {p : β → Prop} {A B : List β} {y : β} :
    (∃ r ∈ A ++ y :: B, p r) ↔ (∃ r ∈ A, p r) ∨ p y ∨ ∃ r ∈ B, p r := by
  simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem rows_new {β : Type} {p : β → Prop} {A B : List β} {x y : β} :
    (∃ r ∈ x :: A ++ y :: B, p r) ↔ p x ∨ (∃ r ∈ A, p r) ∨ p y ∨ ∃ r ∈ B, p r := by
  rw [List.cons_append, ← rows_old]
  simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

private theorem prop1 (s a r o b : Prop) : (s ∨ a ∨ (r ∨ o) ∨ b) ↔ (a ∨ r ∨ b) ∨ o ∨ s := by tauto
private theorem prop2 (s a r o b : Prop) (h : ¬ s) : (s ∨ a ∨ (r ∨ o) ∨ b) ↔ (a ∨ r ∨ b) ∨ o := by tauto

/-- the condition on a contact in `RowGood` -/
private def Apart (H : Links α) (pend : Set (Sym2 (End α) × Sym2 (End α))) (r : Row α) (a b : End α) : Prop :=
  ¬ SamePiece (H \ cuts r) a.1 b.1 ∨
    ∃ p ∈ pend, ¬ SamePiece ((H \ {p.1}) \ cuts r) a.1 b.1 ∧ ¬ SamePiece ((H \ {p.2}) \ cuts r) a.1 b.1

/-- when one cut of the pair `q` is done, the contact needs no excuse by `q` any more -/
private theorem Apart.transfer {H H' : Links α} {pend} {r r' : Row α} {a b : End α} {q : Sym2 (End α) × Sym2 (End α)}
    {S : Sym2 (End α)} (hq : S = q.1 ∨ S = q.2)
    (h : ∀ D : Links α, SamePiece ((H' \ D) \ cuts r') a.1 b.1 → SamePiece (((H \ {S}) \ D) \ cuts r) a.1 b.1)
    (g : Apart H pend r a b) : Apart H' (pend \ {q}) r' a b := by
  have h0 : SamePiece (H' \ cuts r') a.1 b.1 → SamePiece ((H \ {S}) \ cuts r) a.1 b.1 := by
    simpa using h ∅
  have sub : ∀ D : Links α, ((H \ {S}) \ D) \ cuts r ⊆ (H \ D) \ cuts r := fun D l hl => ⟨⟨hl.1.1.1, hl.1.2⟩, hl.2⟩
  rcases g with g | ⟨p, hp, g1, g2⟩
  · exact Or.inl fun k => g ((h0 k).mono_links (H := H \ cuts r) fun l hl => ⟨hl.1.1, hl.2⟩)
  · by_cases hpq : p = q
    · subst hpq
      left
      rcases hq with rfl | rfl
      · exact fun k => g1 (h0 k)
      · exact fun k => g2 (h0 k)
    · exact Or.inr ⟨p, ⟨hp, hpq⟩, fun k => g1 ((h _ k).mono_links (sub _)), fun k => g2 ((h _ k).mono_links (sub _))⟩

private theorem insert_core {G : Links α} (hG : IsMatching G) {pend : Set (Sym2 (End α) × Sym2 (End α))}
    {rs₁ rs₂ : List (Row α)} {r P : Row α} {v : Visit α} (hp : Proper G (rs₁ ++ r :: rs₂))
    (hg : Good G pend (rs₁ ++ r :: rs₂)) (ht : Tight G (rs₁ ++ r :: rs₂)) (X : α) (b : Bool) (c c' : End α)
    (hc : c.1 ≠ X) (hO : s(c, (X, b)) ∈ G) (hS : s(c', (X, !b)) ∈ G)
    (hO' : s(c, (X, b)) ∉ allCuts (rs₁ ++ r :: rs₂)) (hS' : s(c', (X, !b)) ∉ allCuts (rs₁ ++ r :: rs₂))
    (hX : ∀ b f, s((X, b), f) ∉ allContacts (rs₁ ++ r :: rs₂)) (hne : s((X, b), v.2) ∉ G)
    {q : Sym2 (End α) × Sym2 (End α)} (hq : s(c', (X, !b)) = q.1 ∨ s(c', (X, !b)) = q.2)
    (r1 : cuts (P ++ [v]) = cuts r) (r2 : ∀ l, l ∈ contacts (P ++ [v]) ↔ l ∈ contacts r)
    (r3 : ((P ++ [v]).map cut).Perm (r.map cut))
    (h1 : ∃ s t, ∀ u ∈ insert c {u | CutEnd r u}, ∀ w ∈ insert c {u | CutEnd r u}, u ≠ w →
      SamePiece ((afterRows G rs₁ \ cuts r) \ {s(c, (X, b)), s(c', (X, !b))}) u.1 w.1 → s(u, w) = s(s, t)) :
    ∃ rs' : List (Row α), Proper G rs' ∧ Good G (pend \ {q}) rs' ∧ Tight G rs' ∧
      allCuts rs' = allCuts (rs₁ ++ r :: rs₂) ∪ {s(c, (X, b)), s(c', (X, !b))} ∧
      allContacts rs' = allContacts (rs₁ ++ r :: rs₂) ∪ {s((X, b), v.2)} := by
  set rs := rs₁ ++ r :: rs₂ with hrs
  set O : Sym2 (End α) := s(c, (X, b)) with hOd
  set S : Sym2 (End α) := s(c', (X, !b)) with hSd
  set N : Sym2 (End α) := s((X, b), v.2) with hNd
  set r' : Row α := P ++ [v] ++ [((X, b), c)] with hr'
  have hOS : O ≠ S := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · exact hc (by rw [h])
  have cr' : cuts r' = cuts r ∪ {O} := by
    rw [hr', cuts_snoc, r1]; congr 2; exact Sym2.eq_swap
  have kr' : ∀ l, l ∈ contacts r' ↔ l ∈ contacts r ∨ l = N := by
    intro l; rw [hr', contacts_snoc, r2, hNd, Sym2.eq_swap]
  -- the links of the start at `X`
  have atX : ∀ d f, s((X, d), f) ∈ G → s((X, d), f) = O ∨ s((X, d), f) = S := by
    intro d f h
    by_cases hd : d = b
    · subst hd; left
      rw [hG.1 _ f c h (by rwa [Sym2.eq_swap])]; exact Sym2.eq_swap
    · obtain rfl : d = !b := Bool.eq_not_iff.2 hd
      right
      rw [hG.1 _ f c' h (by rwa [Sym2.eq_swap])]; exact Sym2.eq_swap
  have cutG : ∀ r₁ ∈ rs, cuts r₁ ⊆ G := hp.sub
  have endX : ∀ r₁ ∈ rs, ∀ u, CutEnd r₁ u → u.1 ≠ X := by
    rintro r₁ h u ⟨w, hw⟩ rfl
    rcases atX u.2 w (cutG r₁ h hw) with h2 | h2
    · exact hO' (h2 ▸ ⟨r₁, h, hw⟩)
    · exact hS' (h2 ▸ ⟨r₁, h, hw⟩)
  have conX : ∀ r₁ ∈ rs, ∀ a a', s(a, a') ∈ contacts r₁ → a.1 ≠ X ∧ a'.1 ≠ X := by
    refine fun r₁ h a a' hl => ⟨?_, ?_⟩
    · rintro rfl; exact hX a.2 a' ⟨r₁, h, hl⟩
    · rintro rfl; exact hX a'.2 a ⟨r₁, h, by rwa [Sym2.eq_swap]⟩
  have hr : r ∈ rs := by simp [hrs]
  have vX : v.2.1 ≠ X := endX r hr _ ⟨v.1, by rw [Sym2.eq_swap, ← r1]; exact visit_cut (by simp)⟩
  have hNG : N ∉ G := hne
  -- without `O` and `S` the pancake `X` has no link in an old state
  have noX : ∀ M : List (Row α), (∀ r₁ ∈ M, r₁ ∈ rs) → ∀ d f, s((X, d), f) ∉ afterRows G M \ {O, S} := by
    rintro M hM d f ⟨h | ⟨r₁, h, h2⟩, h3⟩
    · exact h3 (by simpa using atX d f h.1)
    · exact hX d f ⟨r₁, hM r₁ h, h2⟩
  -- transfer of an old row to a new state
  have old : ∀ L r₁ M L', rs = L ++ r₁ :: M → (∀ D : Links α, ∀ a a', a ≠ X → a' ≠ X →
      SamePiece ((afterRows G L' \ D) \ cuts r₁) a a' → SamePiece (((afterRows G L \ {S}) \ D) \ cuts r₁) a a') →
      RowGood (afterRows G L') (pend \ {q}) r₁ ∧ ∃ s t, OneLinkAll (afterRows G L' \ cuts r₁) r₁ s t := by
    intro L r₁ M L' h h2
    have hr₁ : r₁ ∈ rs := by simp [h]
    have h3 : ∃ s t, OneLinkAll (afterRows G L' \ cuts r₁) r₁ s t := by
      obtain ⟨s, t, hst⟩ := ht L r₁ M h
      refine ⟨s, t, fun u w hu hw huw k => hst u w hu hw huw ?_⟩
      have := h2 ∅ _ _ (endX r₁ hr₁ u hu) (endX r₁ hr₁ w hw) (by simpa using k)
      exact this.mono_links (H := afterRows G L \ cuts r₁) fun l hl => ⟨hl.1.1.1, hl.2⟩
    refine ⟨⟨?_, fun a a' ha => ?_⟩, h3⟩
    · obtain ⟨s, t, hst⟩ := h3
      exact ⟨s, t, hst.oneLink hG (cutG r₁ hr₁) (hp.row_nodup hr₁)⟩
    · obtain ⟨g1, g2⟩ := conX r₁ hr₁ a a' ha
      exact Apart.transfer hq (fun D k => h2 D _ _ g1 g2 k) ((hg L r₁ M h).2 a a' ha)
  have sideC : cuts [((c', (X, !b)) : Visit α)] = {S} := by ext l; simp [cuts, cut, hSd]
  have proper : Proper G ([(c', (X, !b))] :: rs₁ ++ r' :: rs₂) := by
    have mem : ∀ {r₁}, r₁ ∈ [(c', (X, !b))] :: rs₁ ++ r' :: rs₂ → r₁ = [(c', (X, !b))] ∨ r₁ = r' ∨ r₁ ∈ rs := by
      intro r₁ h; simp [hrs] at h ⊢; tauto
    constructor
    · have pm : (([(c', (X, !b))] :: rs₁ ++ r' :: rs₂).flatten.map cut).Perm (S :: O :: rs.flatten.map cut) := by
        have e : cut ((X, b), c) = O := Sym2.eq_swap
        have e1 : (([(c', (X, !b))] :: rs₁ ++ r' :: rs₂).flatten.map cut) = S ::
            (rs₁.flatten.map cut ++ (((P ++ [v]).map cut ++ [O]) ++ rs₂.flatten.map cut)) := by
          rw [← e]; simp [hr']; rfl
        have e2 : rs.flatten.map cut = rs₁.flatten.map cut ++ (r.map cut ++ rs₂.flatten.map cut) := by
          simp [hrs]
        rw [e1, e2]
        exact .cons _ (perm_mid O r3)
      rw [pm.nodup_iff]
      have nm : ∀ l, l ∉ allCuts rs → l ∉ rs.flatten.map cut := by
        intro l h h2
        obtain ⟨w, h3, rfl⟩ := List.mem_map.1 h2
        obtain ⟨r₁, h4, h5⟩ := List.mem_flatten.1 h3
        exact h ⟨r₁, h4, w, h5, rfl⟩
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hOS.symm, nm _ hS'⟩, nm _ hO', hp.nodup⟩
    · intro r₁ h
      rcases mem h with rfl | rfl | h
      · rw [sideC]; simpa using hS
      · rw [cr']; exact Set.union_subset (cutG r hr) (by simpa using hO)
      · exact cutG r₁ h
    · intro r₁ h l hl
      rcases mem h with rfl | rfl | h
      · simp [contacts] at hl
      · rcases (kr' l).1 hl with hl | rfl
        · exact hp.new r hr l hl
        · exact hNG
      · exact hp.new r₁ h l hl
    · intro r₁ h
      rcases mem h with rfl | rfl | h
      · simp
      · simp [hr']
      · exact hp.nonempty r₁ h
  -- the states before the longer row
  have st1 : ∀ L, (∀ r₁ ∈ L, r₁ ∈ rs) → afterRows G ([(c', (X, !b))] :: L) ⊆ afterRows G L \ {S} := by
    rintro L hL l (⟨h, h2⟩ | ⟨r₁, h, h2⟩)
    · refine ⟨Or.inl ⟨h, fun ⟨r₁, h3, h4⟩ => h2 ⟨r₁, by simp [h3], h4⟩⟩, ?_⟩
      rintro rfl
      exact h2 ⟨_, List.mem_cons_self, by rw [sideC]; rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · simp [contacts] at h2
      · refine ⟨Or.inr ⟨r₁, h, h2⟩, ?_⟩
        rintro rfl
        exact hp.new r₁ (hL r₁ h) _ h2 hS
  -- the states after it
  have st2 : ∀ L, (∀ r₁ ∈ L, r₁ ∈ rs) → afterRows G ([(c', (X, !b))] :: rs₁ ++ r' :: L) ⊆
      (afterRows G (rs₁ ++ r :: L) \ {O, S}) ∪ {N} := by
    intro L hL l h
    by_cases hN : l = N
    · exact Or.inr hN
    left
    rcases h with ⟨h, h2⟩ | ⟨r₁, h, h2⟩
    · refine ⟨Or.inl ⟨h, ?_⟩, ?_⟩
      · rintro ⟨r₁, h3, h4⟩
        rcases List.mem_append.1 h3 with h3 | h3
        · exact h2 ⟨r₁, by simp [h3], h4⟩
        rcases List.mem_cons.1 h3 with rfl | h3
        · exact h2 ⟨r', by simp, by rw [cr']; exact Or.inl h4⟩
        · exact h2 ⟨r₁, by simp [h3], h4⟩
      · rintro (rfl | rfl)
        · exact h2 ⟨r', by simp, by rw [cr']; exact Or.inr rfl⟩
        · exact h2 ⟨_, List.mem_cons_self, by rw [sideC]; rfl⟩
    · obtain ⟨r₂, h3, h4, h5⟩ : ∃ r₂ ∈ rs₁ ++ r :: L, l ∈ contacts r₂ ∧ r₂ ∈ rs := by
        simp only [List.cons_append, List.mem_cons, List.mem_append] at h
        rcases h with rfl | h | rfl | h
        · simp [contacts] at h2
        · exact ⟨r₁, by simp [h], h2, by simp [hrs, h]⟩
        · exact ⟨r, by simp, ((kr' l).1 h2).resolve_right hN, hr⟩
        · exact ⟨r₁, by simp [h], h2, hL r₁ h⟩
      refine ⟨Or.inr ⟨r₂, h3, h4⟩, ?_⟩
      have := hp.new r₂ h5 l h4
      rintro (rfl | rfl)
      · exact this hO
      · exact this hS
  -- the longer row itself
  have in1 : ∀ r₁ ∈ rs₁, r₁ ∈ rs := fun r₁ h => by simp [hrs, h]
  have new : RowGood (afterRows G ([(c', (X, !b))] :: rs₁)) (pend \ {q}) r' ∧
      ∃ s t, OneLinkAll (afterRows G ([(c', (X, !b))] :: rs₁) \ cuts r') r' s t := by
    have sb : afterRows G ([(c', (X, !b))] :: rs₁) \ cuts r' ⊆ (afterRows G rs₁ \ cuts r) \ {O, S} := by
      rintro l ⟨h, h2⟩
      rw [cr'] at h2
      have := st1 rs₁ in1 h
      refine ⟨⟨this.1, fun k => h2 (Or.inl k)⟩, ?_⟩
      rintro (k | k)
      · exact h2 (Or.inr k)
      · exact this.2 k
    have al : ∀ {a a'}, SamePiece (afterRows G ([(c', (X, !b))] :: rs₁) \ cuts r') a a' → (a = X ↔ a' = X) :=
      fun h => alone (fun d f hf => noX rs₁ in1 d f ⟨(sb hf).1.1, (sb hf).2⟩) h
    have h3 : ∃ s t, OneLinkAll (afterRows G ([(c', (X, !b))] :: rs₁) \ cuts r') r' s t := by
      obtain ⟨s, t, hst⟩ := h1
      have ends : ∀ u, CutEnd r' u → u = (X, b) ∨ (u ∈ insert c {u | CutEnd r u} ∧ u.1 ≠ X) := by
        rintro u ⟨w, hw⟩
        rw [cr'] at hw
        rcases hw with hw | hw
        · exact Or.inr ⟨Or.inr ⟨w, hw⟩, endX r hr u ⟨w, hw⟩⟩
        · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hw) with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact Or.inr ⟨Or.inl rfl, hc⟩
          · exact Or.inl rfl
      refine ⟨s, t, fun u w hu hw huw k => ?_⟩
      rcases ends u hu with rfl | ⟨hu, hu'⟩ <;> rcases ends w hw with rfl | ⟨hw, hw'⟩
      · exact absurd rfl huw
      · exact absurd ((al k).1 rfl) hw'
      · exact absurd ((al k).2 rfl) hu'
      · exact hst u hu w hw huw (k.mono_links sb)
    refine ⟨⟨?_, fun a a' ha => ?_⟩, h3⟩
    · obtain ⟨s, t, hst⟩ := h3
      have m : r' ∈ [(c', (X, !b))] :: rs₁ ++ r' :: rs₂ := by simp
      exact ⟨s, t, hst.oneLink hG (proper.sub r' m) (proper.row_nodup m)⟩
    · rcases (kr' _).1 ha with ha | ha
      · refine Apart.transfer hq (fun D k => k.mono_links ?_) ((hg rs₁ r rs₂ hrs).2 a a' ha)
        rintro l ⟨⟨h, h2⟩, h4⟩
        have := sb ⟨h, h4⟩
        exact ⟨⟨⟨this.1.1, fun k => this.2 (Or.inr k)⟩, h2⟩, this.1.2⟩
      · left
        intro k
        rcases Sym2.eq_iff.1 ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact vX ((al k).1 rfl)
        · exact vX ((al k).2 rfl)
  -- all rows
  have main : ∀ L r₁ M, [(c', (X, !b))] :: rs₁ ++ r' :: rs₂ = L ++ r₁ :: M →
      RowGood (afterRows G L) (pend \ {q}) r₁ ∧ ∃ s t, OneLinkAll (afterRows G L \ cuts r₁) r₁ s t := by
    intro L r₁ M h
    rcases split_cases h with ⟨rfl, rfl⟩ | ⟨L', M', rfl, h2⟩ | ⟨rfl, rfl⟩ | ⟨L', rfl, h2⟩
    · have h3 : OneLinkAll (afterRows G [] \ cuts [((c', (X, !b)) : Visit α)]) [(c', (X, !b))] c' (X, !b) := by
        have ends : ∀ u, CutEnd [((c', (X, !b)) : Visit α)] u → u = c' ∨ u = (X, !b) := by
          rintro u ⟨w, hw⟩
          rw [sideC] at hw
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hw) with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
        intro u w hu hw huw _
        rcases ends u hu with rfl | rfl <;> rcases ends w hw with rfl | rfl
        · exact absurd rfl huw
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huw
      refine ⟨⟨⟨_, _, h3.oneLink hG (proper.sub _ (by simp)) (by simp)⟩, ?_⟩, _, _, h3⟩
      intro a a' ha; simp [contacts] at ha
    · have h3 : rs = L' ++ r₁ :: (M' ++ r :: rs₂) := by simp [hrs, h2]
      refine old L' r₁ _ _ h3 fun D a a' _ _ k => k.mono_links ?_
      rintro l ⟨⟨g1, g2⟩, g3⟩
      exact ⟨⟨st1 L' (fun x hx => by simp [h3, hx]) g1, g2⟩, g3⟩
    · exact new
    · have h3 : rs = (rs₁ ++ r :: L') ++ r₁ :: M := by simp [hrs, h2]
      have in2 : ∀ x ∈ L', x ∈ rs := fun x hx => by simp [h3, hx]
      have in3 : ∀ x ∈ rs₁ ++ r :: L', x ∈ rs := fun x hx => by rw [h3]; exact List.mem_append_left _ hx
      refine old _ r₁ _ _ h3 fun D a a' ha ha' k => ?_
      have := drop_leaf (K := ((afterRows G (rs₁ ++ r :: L') \ {O, S}) \ D) \ cuts r₁) (b := b) (e := v.2)
        (fun d f hf => noX _ in3 d f hf.1.1) vX (fun l hl => ?_) ha ha' k
      · exact this.mono_links (H := ((afterRows G (rs₁ ++ r :: L') \ {S}) \ D) \ cuts r₁) fun l hl =>
          ⟨⟨⟨hl.1.1.1, fun k => hl.1.1.2 (Or.inr k)⟩, hl.1.2⟩, hl.2⟩
      · rcases st2 L' in2 hl.1.1 with g | g
        · exact Or.inl ⟨⟨g, hl.1.2⟩, hl.2⟩
        · exact Or.inr g
  refine ⟨_, proper, fun L r₁ M h => (main L r₁ M h).1, fun L r₁ M h => (main L r₁ M h).2, ?_, ?_⟩
  · ext l
    have h2 : l ∈ cuts r' ↔ l ∈ cuts r ∨ l = O := by rw [cr']; rfl
    have h3 : l ∈ cuts [((c', (X, !b)) : Visit α)] ↔ l = S := by rw [sideC]; rfl
    refine (rows_new (p := fun r => l ∈ cuts r)).trans ?_
    rw [h2, h3]
    refine .trans ?_ (or_congr_left (rows_old (p := fun r => l ∈ cuts r))).symm
    show _ ↔ _ ∨ l = O ∨ l = S
    exact prop1 _ _ _ _ _
  · ext l
    have h3 : l ∉ contacts [((c', (X, !b)) : Visit α)] := by simp [contacts]
    refine (rows_new (p := fun r => l ∈ contacts r)).trans ?_
    rw [kr']
    refine .trans ?_ (or_congr_left (rows_old (p := fun r => l ∈ contacts r))).symm
    show _ ↔ _ ∨ l = N
    exact prop2 _ _ _ _ _ h3

private theorem back_perm (r : Row α) : ((back r).map cut).Perm (r.map cut) := by
  have : (back r).map cut = (r.map cut).reverse := by
    simp only [back, List.map_reverse, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => Sym2.eq_swap
  rw [this]; exact List.reverse_perm _

/-- **Adding a leaf (Lemma 6).** `X` has the cuts `A`, `B` on its two sides, neither is cut by `rs`. The end `e` is at
a cut of `rs`, not yet joined. Then `X` can be joined to `e` by one of its two ends, all rows staying good. The
hypothesis `Tight` is also a conclusion, so that leaves can be added again and again. -/
theorem insert_leaf {G : Links α} (hG : IsMatching G) {pend : Set (Sym2 (End α) × Sym2 (End α))}
    {rs : List (Row α)} (hp : Proper G rs) (hg : Good G pend rs) (ht : Tight G rs) (X : α) (l r₀ e : End α)
    (hl : l.1 ≠ X) (hr : r₀.1 ≠ X)
    (hA : s(l, (X, false)) ∈ G) (hB : s(r₀, (X, true)) ∈ G)
    (hA' : s(l, (X, false)) ∉ allCuts rs) (hB' : s(r₀, (X, true)) ∉ allCuts rs)
    (hX : ∀ b f, s((X, b), f) ∉ allContacts rs)
    (he : ∃ f, s(e, f) ∈ allCuts rs) (he' : ∀ f, s(e, f) ∉ allContacts rs)
    -- the new contact is no link of the start
    (hne : ∀ b, s((X, b), e) ∉ G) :
    ∃ (b : Bool) (rs' : List (Row α)), Proper G rs' ∧
      Good G (pend \ {(s(l, (X, false)), s(r₀, (X, true)))}) rs' ∧ Tight G rs' ∧
      allCuts rs' = allCuts rs ∪ {s(l, (X, false)), s(r₀, (X, true))} ∧
      allContacts rs' = allContacts rs ∪ {s((X, b), e)} := by
  -- the row with the end `e`, turned so that `e` is its last output
  obtain ⟨f, r, hrm, v₀, hv₀, hcut⟩ := he
  obtain ⟨P, v, hv, r1, r2, r3⟩ : ∃ (P : Row α) (v : Visit α), v.2 = e ∧ cuts (P ++ [v]) = cuts r ∧
      (∀ l, l ∈ contacts (P ++ [v]) ↔ l ∈ contacts r) ∧ ((P ++ [v]).map cut).Perm (r.map cut) := by
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hv₀
    have he2 : ∀ f, s(e, f) ∉ contacts r := fun f h => he' f ⟨r, hrm, h⟩
    rcases Sym2.eq_iff.1 hcut with ⟨h, -⟩ | ⟨h, -⟩
    · -- `e` is an input, so it is the first one
      rcases List.eq_nil_or_concat P with rfl | ⟨P, w, rfl⟩
      · have : back Q ++ [v₀.swap] = back r := by rw [hPQ]; simp [back]
        exact ⟨back Q, v₀.swap, h.symm, by rw [this, cuts_back], fun l => by rw [this, mem_contacts_back],
          by rw [this]; exact back_perm r⟩
      · exact absurd (mem_contacts_iff.2 ⟨P, w, v₀, Q, by simp [hPQ], by rw [h]; exact Sym2.eq_swap⟩) (he2 w.2)
    · cases Q with
      | nil => exact ⟨P, v₀, h.symm, by rw [hPQ], fun l => by rw [hPQ], by rw [hPQ]⟩
      | cons w Q => exact absurd (mem_contacts_iff.2 ⟨P, v₀, w, Q, hPQ, by rw [h]⟩) (he2 w.1)
  subst hv
  obtain ⟨rs₁, rs₂, rfl⟩ := List.append_of_mem hrm
  have hAc : ∀ {l}, l ∈ G → l ∉ allCuts (rs₁ ++ r :: rs₂) → l ∈ afterRows G rs₁ \ cuts r := fun h h' =>
    ⟨Or.inl ⟨h, fun ⟨r₁, h1, h2⟩ => h' ⟨r₁, by simp [h1], h2⟩⟩, fun h2 => h' ⟨r, hrm, h2⟩⟩
  have a1 := hAc hA hA'
  have b1 := hAc hB hB'
  have hM := matching_after hG _ rs₁ hp
  have hcu := hp.cuts_after
  obtain ⟨s, t, hst⟩ := ht rs₁ r rs₂ rfl
  have notEnd : ∀ {l' : End α} {d}, s(l', (X, d)) ∈ G → s(l', (X, d)) ∉ allCuts (rs₁ ++ r :: rs₂) →
      ¬ CutEnd r l' := by
    rintro l' d h h' ⟨w, hw⟩
    exact h' (by rw [hG.1 _ _ _ h (hp.sub r hrm hw)]; exact ⟨r, hrm, hw⟩)
  obtain ⟨c, hc, h1⟩ := choose_side (H := afterRows G rs₁ \ cuts r)
    (H' := (afterRows G rs₁ \ cuts r) \ {s(l, (X, false)), s(r₀, (X, true))}) (Z := {u | CutEnd r u})
    (l := l) (r₀ := r₀) (s := s) (t := t) Set.sdiff_subset (hM.mono fun _ h => h.1.1)
    (by
      rintro u ⟨w, hw⟩ g hg'
      exact hg'.1.2 (by rwa [hM.1 _ _ _ hg'.1.1 (hcu hw)]))
    (fun g hg' => hg'.2 (Or.inl (by rw [hM.1 _ _ _ hg'.1.1 a1.1])))
    (fun g hg' => hg'.2 (Or.inr (by rw [hM.1 _ _ _ hg'.1.1 b1.1]; rfl)))
    (notEnd hA hA') (notEnd hB hB')
    (by
      rintro rfl
      have := congrArg Prod.snd (hG.1 _ _ _ hA hB)
      simp at this)
    (fun u hu w hw => hst u w hu hw)
    (.trans _ X _ (.rel _ _ ⟨_, _, a1⟩) (.symm _ _ (.rel _ _ ⟨_, _, b1⟩)))
  rcases hc with rfl | rfl
  · exact ⟨false, insert_core hG hp hg ht X false c r₀ hl hA hB hA' hB' hX (hne _) (Or.inr rfl) r1 r2 r3 h1⟩
  · rw [Set.pair_comm] at h1 ⊢
    exact ⟨true, insert_core hG hp hg ht X true c l hr hB hA hB' hA' hX (hne _) (Or.inl rfl) r1 r2 r3 h1⟩

end Pancake.FT
