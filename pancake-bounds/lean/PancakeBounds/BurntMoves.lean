import PancakeBounds.BurntRound

/-!
# The three moves that make a contact
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type} {H X₀ E₀ X E : Links α} {Ps U F T W D : List (Stack α)} {c₁ c₂ : List (Row α)}

theorem lk_join (A B : Stack α) (x y : End α) :
    links (A ++ [x] ++ y :: B) = links (A ++ [x]) ∪ links (y :: B) ∪ {s(lower x, y)} := by
  ext l
  constructor
  · intro h
    rcases links_append h with h | h | ⟨A', x', y', B', h2, h3, h4⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · obtain ⟨-, h2⟩ := List.append_inj' h2 rfl
      obtain ⟨rfl, -⟩ := List.cons.inj h2
      obtain ⟨rfl, -⟩ := List.cons.inj h3
      exact .inr h4
  · rintro ((h | h) | h)
    · exact links_append_left _ h
    · exact links_append_right _ h
    · rw [Set.mem_singleton_iff.1 h]; exact link_mid _ _ _ _

theorem not_both {A B : Stack α} {e f : End α}
    (he : e.1 ∈ A.map Prod.fst) (hf : f.1 ∈ B.map Prod.fst) (Z : Stack α)
    (hZ : (∀ a, a ∈ Z.map Prod.fst → a ∈ A.map Prod.fst → False) ∨ ∀ a, a ∈ Z.map Prod.fst → a ∈ B.map Prod.fst → False) :
    ∀ l ∈ links Z, l ≠ s(e, f) := by
  rintro l hl rfl
  rcases hZ with hZ | hZ
  · exact hZ _ (links_mem hl).1 he
  · exact hZ _ (links_mem hl).2 hf

theorem prop4 {p q r s x y k : Prop} (h1 : p → ¬ x) (h2 : q → ¬ x) (h3 : r → ¬ x) (h4 : s → ¬ x)
    (g1 : p → ¬ y) (g2 : q → ¬ y) (g3 : r → ¬ y) (g4 : s → ¬ y) :
    (p ∨ ((r ∨ q) ∨ k) ∨ s) ↔ ((((p ∨ q) ∨ x) ∨ ((r ∨ s) ∨ y)) ∧ ¬ (x ∨ y)) ∨ k := by
  by_cases hx : x
  · simp only [hx, not_true_eq_false, imp_false] at h1 h2 h3 h4
    simp [hx, h1, h2, h3, h4]
  · by_cases hy : y
    · simp only [hy, not_true_eq_false, imp_false] at g1 g2 g3 g4
      simp [hy, g1, g2, g3, g4]
    · simp only [hx, hy, or_false, not_false_eq_true, and_true]
      clear h1 h2 h3 h4 g1 g2 g3 g4
      tauto
theorem prop3 {p q r x y k : Prop} (h1 : p → ¬ x) (h2 : q → ¬ x) (h3 : r → ¬ x)
    (g1 : p → ¬ y) (g2 : q → ¬ y) (g3 : r → ¬ y) :
    (((p ∨ q) ∨ k) ∨ r) ↔ ((p ∨ (r ∨ q) ∨ x) ∨ y) ∧ ¬ (x ∨ y) ∨ k := by tauto
theorem prop3' {p q r x y k : Prop} (h1 : p → ¬ x) (h2 : q → ¬ x) (h3 : r → ¬ x)
    (g1 : p → ¬ y) (g2 : q → ¬ y) (g3 : r → ¬ y) :
    (p ∨ (r ∨ q) ∨ k) ↔ ((p ∨ (r ∨ q) ∨ x) ∨ y) ∧ ¬ (x ∨ y) ∨ k := by tauto

theorem cuts_two (v w : Visit α) : cuts [v, w] = {cut v, cut w} := by ext l; simp [cuts]
theorem contacts_two (v w : Visit α) : {l | l ∈ contacts [v, w]} = {s(v.2, w.1)} := by ext l; simp [contacts]

theorem Rnd.nd (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) : (nm F).Nodup := by
  have := R.full₂.1
  rw [nm_append, List.nodup_append, nm_append, List.nodup_append] at this
  exact this.1.2.1

theorem app_disj {A B : List α} (h : (A ++ B).Nodup) (a : α) (h1 : a ∈ A) (h2 : a ∈ B) : False := by
  rw [List.nodup_append] at h; exact h.2.2 _ h1 _ h2 rfl

theorem lower_rv_cons (z : End α) (B : Stack α) : rv (z :: B) = rv B ++ [lower z] := by simp [rv, lower, Function.comp_def]
theorem lower_rv_concat (z : End α) (B : Stack α) : rv (B ++ [z]) = lower z :: rv B := by simp [rv, lower, Function.comp_def]

/-- **A contact between two pieces.** -/
theorem Rnd.touch {A B M V : Stack α} {a z u v : End α}
    (R : Rnd H X₀ E₀ U ((A ++ [a] ++ z :: B) :: (M ++ [u] ++ v :: V) :: F) T W D c₁ c₂ X E)
    (h1 : s(lower a, z) ∈ X) (h2 : s(lower u, v) ∈ X) (hH : s(z, lower u) ∈ H) (hd : Disjoint X E) :
    Rnd H X₀ E₀ U F T ([A ++ [a] ++ z :: B, M ++ [u] ++ v :: V] ++ W)
      ([A ++ [a], M ++ [u] ++ z :: B, v :: V] ++ D) c₁ ([(lower a, z), (lower u, v)] :: c₂)
      (X \ {s(lower a, z), s(lower u, v)}) (E ∪ {s(z, lower u)}) := by
  have hn := R.nd
  have hn : ((A ++ [a]).map Prod.fst ++ ((z :: B).map Prod.fst ++ ((M ++ [u]).map Prod.fst ++ (v :: V).map Prod.fst))).Nodup := by
    simp only [nm, List.flatten_cons, List.map_append, List.nodup_append] at hn
    have := hn.1
    have h3 : ((((A ++ [a]) ++ (z :: B)) ++ ((M ++ [u]) ++ (v :: V)) ++ F.flatten).map Prod.fst).Nodup := by
      have := R.nd; simpa [nm] using this
    rw [List.map_append, List.nodup_append] at h3
    simpa using h3.1
  have d1 := app_disj hn
  have hn2 := (List.nodup_append.1 hn).2.1
  have d2 := app_disj hn2
  have d3 := app_disj (List.nodup_append.1 hn2).2.1
  have a1 : (lower a).1 ∈ (A ++ [a]).map Prod.fst := by simp [lower]
  have a2 : z.1 ∈ (z :: B).map Prod.fst := by simp
  have a3 : (lower u).1 ∈ (M ++ [u]).map Prod.fst := by simp [lower]
  have a4 : v.1 ∈ (v :: V).map Prod.fst := by simp
  have k1 : ∀ Z, _ := fun Z => not_both a1 a2 Z
  have k2 : ∀ Z, _ := fun Z => not_both a3 a4 Z
  have key := R.row (L := [A ++ [a] ++ z :: B, M ++ [u] ++ v :: V]) (L' := [A ++ [a], M ++ [u] ++ z :: B, v :: V])
    (F := F) (r := [(lower a, z), (lower u, v)])
    (S := rv (A ++ [a] ++ z :: B) ++ rv (M ++ [u] ++ v :: V))
    (S' := (v :: V) ++ (A ++ [a]) ++ rv (z :: B) ++ rv (M ++ [u])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ?_
  · rw [cuts_two, contacts_two] at key; exact key
  · simp only [nm, List.map_append, rv_map_fst, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (List.reverse_perm _).append (List.reverse_perm _)
  · rintro l ⟨p, hp, hl⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact links_append_left _ (links_rv_sub hl)
    · rw [List.mem_singleton.1 hp] at hl
      exact links_append_right _ (links_rv_sub hl)
  · have r2 := RunS.nil (rv (z :: B ++ rv (A ++ [a]) ++ rv V ++ [lower v]) ++ lower u :: rv M)
    have r2 := RunS.cons (z :: B ++ rv (A ++ [a]) ++ rv V) (rv M) (lower v) (lower u) r2
    rw [lower_lower_end] at r2
    have r1 := RunS.cons (r := [(lower u, v)]) (rv B) (rv A ++ rv (v :: V) ++ rv (M ++ [u])) (lower z) (lower a)
      (T' := rv (z :: B ++ rv (A ++ [a]) ++ rv V ++ [lower v]) ++ lower u :: rv M) (by
        convert r2 using 1
        simp [rv, lower, Function.comp_def])
    rw [lower_lower_end] at r1
    convert r1 using 1 <;> simp [rv, lower, Function.comp_def]
  · rw [cuts_two]; rintro l (rfl | rfl); exacts [h1, h2]
  · rw [cuts_two]; rintro l (rfl | rfl)
    · exact ⟨_, List.mem_cons_self, link_mid _ _ _ _⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), link_mid _ _ _ _⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h
    have h3 : s(lower u, v) ∈ links (A ++ [a] ++ z :: B) := by
      have : s(lower a, z) = s(lower u, v) := h
      rw [← this]; exact link_mid _ _ _ _
    have h4 := (links_mem h3).1
    rw [List.map_append, List.mem_append] at h4
    rcases h4 with h4 | h4
    · exact d1 _ h4 (by simp [lower])
    · exact d2 _ h4 (by simp [lower])
  · simp
  · intro l hl; simp only [contacts, List.mem_singleton] at hl; rw [hl]; exact hH
  · have : ∀ a b c d : List α, (a ++ ((c ++ b) ++ d)).Perm ((a ++ b) ++ (c ++ d)) := by
      intro a b c d
      have := (List.perm_append_comm (l₁ := c) (l₂ := b)).append_left a |>.append_right d
      simpa using this
    have := this ((A ++ [a]).map Prod.fst) ((z :: B).map Prod.fst) ((M ++ [u]).map Prod.fst) ((v :: V).map Prod.fst)
    simpa [nm] using this
  · have e1 : lkS [A ++ [a] ++ z :: B, M ++ [u] ++ v :: V] = links (A ++ [a] ++ z :: B) ∪ links (M ++ [u] ++ v :: V) := by
      ext l; simp only [lkS, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, exists_eq_or_imp, exists_eq_left,
        Set.mem_union]
    have e2 : lkS [A ++ [a], M ++ [u] ++ z :: B, v :: V] = links (A ++ [a]) ∪ (links (M ++ [u] ++ z :: B) ∪ links (v :: V)) := by
      ext l; simp only [lkS, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, exists_eq_or_imp, exists_eq_left,
        Set.mem_union]
    have q1 := k1 (A ++ [a]) (.inr fun x h h' => d1 x h (List.mem_append_left _ h'))
    have q2 := k1 (z :: B) (.inl fun x h h' => d1 x h' (List.mem_append_left _ h))
    have q3 := k1 (M ++ [u]) (.inl fun x h h' => d1 x h' (List.mem_append_right _ (List.mem_append_left _ h)))
    have q4 := k1 (v :: V) (.inl fun x h h' => d1 x h' (List.mem_append_right _ (List.mem_append_right _ h)))
    have t1 := k2 (A ++ [a]) (.inl fun x h h' => d1 x h (List.mem_append_right _ (List.mem_append_left _ h')))
    have t2 := k2 (z :: B) (.inl fun x h h' => d2 x h (List.mem_append_left _ h'))
    have t3 := k2 (M ++ [u]) (.inr fun x h h' => d3 x h h')
    have t4 := k2 (v :: V) (.inl fun x h h' => d3 x h' h)
    rw [e1, e2, cuts_two, contacts_two, lk_join, lk_join, lk_join]
    have e3 : s(lower u, z) = s(z, lower u) := Sym2.eq_swap
    rw [e3]
    ext l
    exact prop4 (q1 l) (q2 l) (q3 l) (q4 l) (t1 l) (t2 l) (t3 l) (t4 l)

/-- **A contact within a piece**, with the lower end of `u`. -/
theorem Rnd.same {M N N₁ N₂ B : Stack α} {a z u v : End α}
    (R : Rnd H X₀ E₀ U ((M ++ [u] ++ (N ++ z :: B)) :: F) T W D c₁ c₂ X E) (hv : N = v :: N₁) (ha : N = N₂ ++ [a])
    (h1 : s(lower a, z) ∈ X) (h2 : s(lower u, v) ∈ X) (hH : s(z, lower u) ∈ H) (hd : Disjoint X E) :
    Rnd H X₀ E₀ U F T ([M ++ [u] ++ (N ++ z :: B)] ++ W)
      ([M ++ [u] ++ z :: B, N] ++ D) c₁ ([(lower a, z), (lower u, v)] :: c₂)
      (X \ {s(lower a, z), s(lower u, v)}) (E ∪ {s(z, lower u)}) := by
  have hn : ((M ++ [u]).map Prod.fst ++ (N.map Prod.fst ++ (z :: B).map Prod.fst)).Nodup := by
    have h3 : (((M ++ [u]) ++ (N ++ (z :: B)) ++ F.flatten).map Prod.fst).Nodup := by
      have := R.nd; simpa [nm] using this
    rw [List.map_append, List.nodup_append] at h3
    simpa using h3.1
  have d1 := app_disj hn
  have d2 := app_disj (List.nodup_append.1 hn).2.1
  have a1 : (lower a).1 ∈ N.map Prod.fst := by simp [ha, lower]
  have a2 : z.1 ∈ (z :: B).map Prod.fst := by simp
  have a3 : (lower u).1 ∈ (M ++ [u]).map Prod.fst := by simp [lower]
  have a4 : v.1 ∈ N.map Prod.fst := by simp [hv]
  have j1 : links (N ++ z :: B) = links N ∪ links (z :: B) ∪ {s(lower a, z)} := by rw [ha]; exact lk_join _ _ _ _
  have j2 : links (M ++ [u] ++ (N ++ z :: B)) = links (M ++ [u]) ∪ links (N ++ z :: B) ∪ {s(lower u, v)} := by
    rw [hv]; exact lk_join _ _ _ _
  have k1 : ∀ Z, _ := fun Z => not_both a1 a2 Z
  have k2 : ∀ Z, _ := fun Z => not_both a3 a4 Z
  have key := R.row (L := [M ++ [u] ++ (N ++ z :: B)]) (L' := [M ++ [u] ++ z :: B, N])
    (F := F) (r := [(lower a, z), (lower u, v)]) (S := rv (M ++ [u] ++ (N ++ z :: B)))
    (S' := N ++ rv (z :: B) ++ rv (M ++ [u])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ?_
  · rw [cuts_two, contacts_two] at key; exact key
  · simp only [nm, rv_map_fst, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.reverse_perm _
  · rintro l ⟨p, hp, hl⟩
    rw [List.mem_singleton.1 hp] at hl
    exact links_rv_sub hl
  · have r2 := RunS.nil (rv (z :: B ++ rv N₁ ++ [lower v]) ++ lower u :: rv M)
    have r2 := RunS.cons (z :: B ++ rv N₁) (rv M) (lower v) (lower u) r2
    rw [lower_lower_end] at r2
    have e1 : lower a :: rv N₂ = rv N₁ ++ [lower v] := by
      rw [← lower_rv_cons, ← lower_rv_concat, ← ha, hv]
    have r1 := RunS.cons (r := [(lower u, v)]) (rv B) (rv N₂ ++ rv (M ++ [u])) (lower z) (lower a)
      (T' := rv (z :: B ++ rv N₁ ++ [lower v]) ++ lower u :: rv M) (by
        convert r2 using 1
        rw [← List.cons_append, e1]
        simp [rv, lower, Function.comp_def])
    rw [lower_lower_end] at r1
    convert r1 using 1
    · rw [ha]; simp [rv, lower, Function.comp_def]
    · rw [hv]; simp [rv, lower, Function.comp_def]
  · rw [cuts_two]; rintro l (rfl | rfl); exacts [h1, h2]
  · rw [cuts_two]; rintro l (rfl | rfl)
    · exact ⟨_, List.mem_singleton_self _, by rw [j2, j1]; exact .inl (.inr (.inr rfl))⟩
    · exact ⟨_, List.mem_singleton_self _, by rw [j2]; exact .inr rfl⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h
    have h3 : s(lower u, v) ∈ links (N ++ z :: B) := by
      have : s(lower a, z) = s(lower u, v) := h
      rw [← this, j1]; exact .inr rfl
    exact d1 _ a3 (by simpa using (links_mem h3).1)
  · simp
  · intro l hl; simp only [contacts, List.mem_singleton] at hl; rw [hl]; exact hH
  · have : ∀ a b c : List α, ((a ++ c) ++ b).Perm (a ++ (b ++ c)) := by
      intro a b c
      have := (List.perm_append_comm (l₁ := c) (l₂ := b)).append_left a
      simpa using this
    have := this ((M ++ [u]).map Prod.fst) (N.map Prod.fst) ((z :: B).map Prod.fst)
    simpa [nm] using this
  · have e1 : lkS [M ++ [u] ++ (N ++ z :: B)] = links (M ++ [u] ++ (N ++ z :: B)) := by
      ext l; simp only [lkS, List.mem_singleton, Set.mem_ofPred_eq, exists_eq_left]
    have e2 : lkS [M ++ [u] ++ z :: B, N] = links (M ++ [u] ++ z :: B) ∪ links N := by
      ext l; simp only [lkS, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, exists_eq_or_imp, exists_eq_left,
        Set.mem_union]
    have q1 := k1 (M ++ [u]) (.inl fun x h h' => d1 x h (List.mem_append_left _ h'))
    have q2 := k1 (z :: B) (.inl fun x h h' => d2 x h' h)
    have q3 := k1 N (.inr fun x h h' => d2 x h h')
    have t1 := k2 (M ++ [u]) (.inr fun x h h' => d1 x h (List.mem_append_left _ h'))
    have t2 := k2 (z :: B) (.inl fun x h h' => d1 x h' (List.mem_append_right _ h))
    have t3 := k2 N (.inl fun x h h' => d1 x h' (List.mem_append_left _ h))
    rw [e1, e2, cuts_two, contacts_two, j2, j1, lk_join]
    have e3 : s(lower u, z) = s(z, lower u) := Sym2.eq_swap
    rw [e3]
    ext l
    exact prop3 (q1 l) (q2 l) (q3 l) (t1 l) (t2 l) (t3 l)

/-- **A contact within a piece**, with the upper end of `v`. -/
theorem Rnd.turn {M N N₁ N₂ B : Stack α} {a z u v : End α}
    (R : Rnd H X₀ E₀ U ((M ++ [u] ++ (N ++ z :: B)) :: F) T W D c₁ c₂ X E) (hv : N = v :: N₁) (ha : N = N₂ ++ [a])
    (h1 : s(lower a, z) ∈ X) (h2 : s(lower u, v) ∈ X) (hH : s(z, v) ∈ H) (hd : Disjoint X E) :
    Rnd H X₀ E₀ U F T ([M ++ [u] ++ (N ++ z :: B)] ++ W)
      ([M ++ [u], rv N ++ z :: B] ++ D) c₁ ([(lower u, v), (z, lower a)] :: c₂)
      (X \ {s(lower a, z), s(lower u, v)}) (E ∪ {s(z, v)}) := by
  have hn : ((M ++ [u]).map Prod.fst ++ (N.map Prod.fst ++ (z :: B).map Prod.fst)).Nodup := by
    have h3 : (((M ++ [u]) ++ (N ++ (z :: B)) ++ F.flatten).map Prod.fst).Nodup := by
      have := R.nd; simpa [nm] using this
    rw [List.map_append, List.nodup_append] at h3
    simpa using h3.1
  have d1 := app_disj hn
  have d2 := app_disj (List.nodup_append.1 hn).2.1
  have a1 : (lower a).1 ∈ N.map Prod.fst := by simp [ha, lower]
  have a2 : z.1 ∈ (z :: B).map Prod.fst := by simp
  have a3 : (lower u).1 ∈ (M ++ [u]).map Prod.fst := by simp [lower]
  have a4 : v.1 ∈ N.map Prod.fst := by simp [hv]
  have j1 : links (N ++ z :: B) = links N ∪ links (z :: B) ∪ {s(lower a, z)} := by rw [ha]; exact lk_join _ _ _ _
  have j2 : links (M ++ [u] ++ (N ++ z :: B)) = links (M ++ [u]) ∪ links (N ++ z :: B) ∪ {s(lower u, v)} := by
    rw [hv]; exact lk_join _ _ _ _
  have j3 : links (rv N ++ z :: B) = links N ∪ links (z :: B) ∪ {s(z, v)} := by
    have := lk_join (rv N₁) B (lower v) z
    rw [← lower_rv_cons, ← hv, links_rv_eq, lower_lower_end, Sym2.eq_swap] at this; exact this
  have k1 : ∀ Z, _ := fun Z => not_both a1 a2 Z
  have k2 : ∀ Z, _ := fun Z => not_both a3 a4 Z
  have ec : cuts [(lower u, v), (z, lower a)] = {s(lower a, z), s(lower u, v)} := by
    rw [cuts_two, Set.pair_comm]
    simp only [cut]
    rw [Sym2.eq_swap (a := z)]
  have ek : {l | l ∈ contacts [(lower u, v), (z, lower a)]} = {s(z, v)} := by
    rw [contacts_two]; simp only; rw [Sym2.eq_swap]
  have key := R.row (L := [M ++ [u] ++ (N ++ z :: B)]) (L' := [M ++ [u], rv N ++ z :: B])
    (F := F) (r := [(lower u, v), (z, lower a)]) (S := rv (M ++ [u] ++ (N ++ z :: B)))
    (S' := rv N ++ z :: B ++ rv (M ++ [u])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ?_
  · rw [ec, ek] at key; exact key
  · simp only [nm, rv_map_fst, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.reverse_perm _
  · rintro l ⟨p, hp, hl⟩
    rw [List.mem_singleton.1 hp] at hl
    exact links_rv_sub hl
  · have r2 := RunS.nil (rv (N₂ ++ [a]) ++ z :: (B ++ rv (M ++ [u])))
    have r2 := RunS.cons N₂ (B ++ rv (M ++ [u])) a z r2
    have r1 := RunS.cons (r := [(z, lower a)]) (rv (z :: B) ++ rv N₁) (rv M) (lower v) (lower u)
      (T' := rv (N₂ ++ [a]) ++ z :: (B ++ rv (M ++ [u]))) (by
        convert r2 using 1
        have : rv (rv (z :: B) ++ rv N₁ ++ [lower v]) = N ++ z :: B := by
          rw [List.append_assoc, ← lower_rv_cons, ← hv, ← rv_append, rv_rv]
        rw [this, ha]; simp [rv, lower, Function.comp_def])
    rw [lower_lower_end] at r1
    convert r1 using 1
    · rw [hv]; simp [rv, lower, Function.comp_def]
    · rw [ha]; simp
  · rw [ec]; rintro l (rfl | rfl); exacts [h1, h2]
  · rw [ec]; rintro l (rfl | rfl)
    · exact ⟨_, List.mem_singleton_self _, by rw [j2, j1]; exact .inl (.inr (.inr rfl))⟩
    · exact ⟨_, List.mem_singleton_self _, by rw [j2]; exact .inr rfl⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro h
    have h3 : s(lower u, v) ∈ links (N ++ z :: B) := by
      have : s(lower u, v) = s(z, lower a) := h
      rw [this, j1, Sym2.eq_swap]; exact .inr rfl
    exact d1 _ a3 (by simpa using (links_mem h3).1)
  · simp
  · intro l hl
    have : l ∈ ({s(z, v)} : Links α) := by rw [← ek]; exact hl
    rw [Set.mem_singleton_iff.1 this]; exact hH
  · have := ((List.reverse_perm (N.map Prod.fst)).append_right ((z :: B).map Prod.fst)).append_left ((M ++ [u]).map Prod.fst)
    simpa [nm, rv_map_fst, -List.reverse_perm] using this
  · have e1 : lkS [M ++ [u] ++ (N ++ z :: B)] = links (M ++ [u] ++ (N ++ z :: B)) := by
      ext l; simp only [lkS, List.mem_singleton, Set.mem_ofPred_eq, exists_eq_left]
    have e2 : lkS [M ++ [u], rv N ++ z :: B] = links (M ++ [u]) ∪ links (rv N ++ z :: B) := by
      ext l; simp only [lkS, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, exists_eq_or_imp, exists_eq_left,
        Set.mem_union]
    have q1 := k1 (M ++ [u]) (.inl fun x h h' => d1 x h (List.mem_append_left _ h'))
    have q2 := k1 (z :: B) (.inl fun x h h' => d2 x h' h)
    have q3 := k1 N (.inr fun x h h' => d2 x h h')
    have t1 := k2 (M ++ [u]) (.inr fun x h h' => d1 x h (List.mem_append_left _ h'))
    have t2 := k2 (z :: B) (.inl fun x h h' => d1 x h' (List.mem_append_right _ h))
    have t3 := k2 N (.inl fun x h h' => d1 x h' (List.mem_append_left _ h))
    rw [e1, e2, ec, ek, j2, j1, j3]
    ext l
    exact prop3' (q1 l) (q2 l) (q3 l) (t1 l) (t2 l) (t3 l)

end Pancake.FT
