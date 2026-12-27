import PancakeBounds.BurntCount

/-!
# Choosing a quarter of the links of a stack

`pick_links`: in a stack, at least a quarter of the links can be chosen such that no two chosen links follow each other,
and no partner map `p` leads from one chosen link to another one. A link conflicts with at most four others, and one of
them comes before it in the stack, so the greedy choice from one end of the stack to the other loses a factor of four.
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α : Type}

namespace Burnt

/-- the greedy choice: every element is chosen or conflicts with an earlier chosen one -/
theorem exists_greedy {X : Type} [DecidableEq X] (R : Finset X) (f : X → ℕ) (C : X → X → Prop) :
    ∃ S ⊆ R, (∀ s ∈ S, ∀ t ∈ S, f s < f t → ¬ C s t) ∧ ∀ r ∈ R, r ∈ S ∨ ∃ s ∈ S, f s < f r ∧ C s r := by
  classical
  induction R using Finset.induction_on_max_value f with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a R ha hm ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih
    by_cases h : ∃ s ∈ S, f s < f a ∧ C s a
    · refine ⟨S, h1.trans (subset_insert _ _), h2, fun r hr => ?_⟩
      rcases mem_insert.1 hr with rfl | hr
      · exact .inr h
      · exact h3 r hr
    · push Not at h
      refine ⟨insert a S, insert_subset_insert _ h1, fun s hs t ht hst => ?_, fun r hr => ?_⟩
      · rcases mem_insert.1 hs with rfl | hs' <;> rcases mem_insert.1 ht with rfl | ht'
        · exact absurd hst (lt_irrefl _)
        · exact absurd (hm t (h1 ht')) (not_le.2 hst)
        · exact h s hs' hst
        · exact h2 s hs' t ht' hst
      · rcases mem_insert.1 hr with rfl | hr
        · exact .inl (mem_insert_self _ _)
        · rcases h3 r hr with h4 | ⟨s, hs, h4⟩
          · exact .inl (mem_insert_of_mem h4)
          · exact .inr ⟨s, mem_insert_of_mem hs, h4⟩

/-! ### Upper and lower ends in a stack -/

open Classical in
/-- the place of a pancake -/
noncomputable def place (Q : Stack α) (a : α) : ℕ := (Q.map Prod.fst).idxOf a

open Classical in
theorem place_eq {Q : Stack α} (hQ : Full Q) {A B : Stack α} {x : End α} (h : Q = A ++ x :: B) :
    place Q x.1 = A.length := by
  subst h
  have hn := hQ.1
  rw [List.map_append, List.nodup_append] at hn
  have : x.1 ∉ A.map Prod.fst := fun h => hn.2.2 _ h _ (by simp) rfl
  unfold place
  rw [List.map_append, List.map_cons, List.idxOf_append_of_notMem this]; simp

open Classical in
theorem place_inj {Q : Stack α} (hQ : Full Q) {a b : α} (h : place Q a = place Q b) : a = b :=
  (List.idxOf_inj (hQ.2 a)).1 h

theorem top_or {Q : Stack α} (hQ : Full Q) (e : End α) : e ∈ Q ∨ lower e ∈ Q := by
  obtain ⟨x, hx, h⟩ := List.mem_map.1 (hQ.2 e.1)
  rcases eq_or_lower_end h with rfl | rfl
  · exact .inl hx
  · exact .inr hx

theorem top_not {Q : Stack α} (hQ : Full Q) {e : End α} (h : e ∈ Q) : lower e ∉ Q := fun h' =>
  lower_ne e (List.inj_on_of_nodup_map hQ.1 h' h rfl)

/-- a link goes from a lower end to the upper end of the next pancake -/
theorem link_down {Q : Stack α} (hQ : Full Q) {e f : End α} (h : s(e, f) ∈ links Q) (he : e ∉ Q) :
    f ∈ Q ∧ place Q f.1 = place Q e.1 + 1 := by
  obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
  have h3 : Q = (A ++ [x]) ++ y :: B := by simp [h1]
  rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by simp [h1], ?_⟩
    have e1 : place Q (lower x).1 = A.length := place_eq (x := x) hQ h1
    rw [e1, place_eq hQ h3]; simp
  · exact absurd (by simp [h1]) he

theorem link_up {Q : Stack α} (hQ : Full Q) {e f : End α} (h : s(e, f) ∈ links Q) (he : e ∈ Q) :
    f ∉ Q ∧ place Q e.1 = place Q f.1 + 1 := by
  have h' : s(f, e) ∈ links Q := by rwa [Sym2.eq_swap]
  have hf : f ∉ Q := by
    intro hf
    obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
    have hx : lower x ∉ Q := top_not hQ (by simp [h1])
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact hx he
    · exact hx hf
  exact ⟨hf, (link_down hQ h' hf).2⟩

/-- the number of pancakes of the block that lie beyond the end opposite to `e` -/
noncomputable def room (Q : Stack α) (blk : α → ℕ) (e : End α) : ℕ :=
  {a | blk a = blk e.1 ∧ ((e ∈ Q ∧ place Q e.1 < place Q a) ∨ (e ∉ Q ∧ place Q a < place Q e.1))}.ncard

theorem room_le [Fintype α] {Q : Stack α} {blk : α → ℕ} {K : ℕ} (hK : ∀ c, {a | blk a = c}.ncard ≤ K) (e : End α) :
    room Q blk e ≤ K :=
  (Set.ncard_le_ncard (fun _ h => h.1) (Set.toFinite _)).trans (hK (blk e.1))

theorem room_lt [Fintype α] {Q : Stack α} (hQ : Full Q) {blk : α → ℕ} {e f : End α} (h : s(lower e, f) ∈ links Q)
    (hb : blk e.1 = blk f.1) : room Q blk f < room Q blk e := by
  by_cases he : e ∈ Q
  · obtain ⟨h1, h2⟩ := link_down hQ h (top_not hQ he)
    have h2 : place Q f.1 = place Q e.1 + 1 := h2
    refine Set.ncard_lt_ncard ⟨?_, fun hc => ?_⟩ (Set.toFinite _)
    · rintro a ⟨a1, ⟨-, a2⟩ | ⟨a2, -⟩⟩
      · exact ⟨a1.trans hb.symm, .inl ⟨he, by omega⟩⟩
      · exact absurd h1 a2
    · rcases (hc (a := f.1) ⟨hb.symm, .inl ⟨he, by omega⟩⟩).2 with ⟨-, a2⟩ | ⟨-, a2⟩ <;> omega
  · obtain ⟨h1, h2⟩ := link_up hQ h ((top_or hQ e).resolve_left he)
    have h2 : place Q e.1 = place Q f.1 + 1 := h2
    refine Set.ncard_lt_ncard ⟨?_, fun hc => ?_⟩ (Set.toFinite _)
    · rintro a ⟨a1, ⟨a2, -⟩ | ⟨-, a2⟩⟩
      · exact absurd a2 h1
      · exact ⟨a1.trans hb.symm, .inr ⟨he, by omega⟩⟩
    · rcases (hc (a := f.1) ⟨hb.symm, .inr ⟨he, by omega⟩⟩).2 with ⟨-, a2⟩ | ⟨-, a2⟩ <;> omega

/-! ### The choice -/

/-- the links at the ends `s ∈ S` (and `q s`) are different, no two follow each other, and `p` does not lead from one
to another -/
def Indep (p q : End α → End α) (S : Finset (End α)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, ∀ a, (a = s ∨ a = q s) → ∀ b, (b = t ∨ b = q t) →
    p a ≠ b ∧ lower a ≠ b ∧ (a = b → s = t)

variable [Fintype α]

theorem pick_links {Q : Stack α} (hQ : Full Q) {G H : Links α} (hH : H ⊆ links Q) (hMG : IsMatching G)
    (hGH : Disjoint G H) (Bd : Finset (End α)) (hB : loose G ⊆ Bd) :
    ∃ S : Finset (End α), Indep (mate G) (mate H) S ∧
      (∀ s ∈ S, s(s, mate H s) ∈ H ∧ s ∉ Bd ∧ mate H s ∉ Bd) ∧
      Fintype.card α ≤ 4 * S.card + (loose H).card + Bd.card := by
  classical
  have hMH := matching_of_realizes hQ hH
  set p := mate G with hp
  set q := mate H with hq
  have pp : ∀ e, p (p e) = e := mate_mate hMG
  have qq : ∀ e, q (q e) = e := mate_mate hMH
  let U : Finset (End α) := univ.filter fun e => e ∉ Q
  have hU : U.card = Fintype.card α := by
    have h1 : U.image Prod.fst = univ := by
      refine eq_univ_iff_forall.2 fun a => ?_
      rcases top_or hQ (a, true) with h | h
      · exact mem_image.2 ⟨lower (a, true), mem_filter.2 ⟨mem_univ _, top_not hQ h⟩, rfl⟩
      · refine mem_image.2 ⟨(a, true), mem_filter.2 ⟨mem_univ _, fun h' => top_not hQ h' h⟩, rfl⟩
    rw [← card_univ, ← h1, card_image_of_injOn]
    intro x hx y hy e
    rcases eq_or_lower_end e with h | h
    · exact h
    · have hx := (mem_filter.1 hx).2
      have hy := (mem_filter.1 hy).2
      rw [h] at hx
      exact absurd ((top_or hQ y).resolve_left hy) hx
  let kk : End α → End α := fun e => if e ∈ Q then q e else e
  let R : Finset (End α) := U.filter fun e => e ∉ loose H ∧ e ∉ Bd ∧ q e ∉ Bd
  have R1 : ∀ e ∈ R, e ∉ Q ∧ s(e, q e) ∈ H ∧ e ∉ Bd ∧ q e ∉ Bd := by
    intro e he
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 he
    refine ⟨(mem_filter.1 h1).2, mate_mem ?_, h3, h4⟩
    by_contra h; exact h2 (mem_filter.2 ⟨mem_univ _, h⟩)
  have R2 : ∀ e ∈ R, q e ∈ Q ∧ place Q (q e).1 = place Q e.1 + 1 := fun e he =>
    link_down hQ (hH (R1 e he).2.1) (R1 e he).1
  have kk1 : ∀ e ∈ R, kk e = e ∧ kk (q e) = e := fun e he =>
    ⟨ite_eq_right (R1 e he).1, (ite_eq_left (R2 e he).1 : kk (q e) = q (q e)).trans (qq e)⟩
  let C : End α → End α → Prop := fun s t => ∃ a, (a = s ∨ a = q s) ∧ ∃ b, (b = t ∨ b = q t) ∧ (p a = b ∨ lower a = b)
  obtain ⟨S, S1, S2, S3⟩ := exists_greedy R (fun e => place Q e.1) C
  have Csymm : ∀ s t, C s t → C t s := by
    rintro s t ⟨a, ha, b, hb, h⟩
    refine ⟨b, hb, a, ha, ?_⟩
    rcases h with h | h
    · exact .inl (by rw [← h, pp])
    · exact .inr (by rw [← h, lower_lower_end])
  have inj : ∀ s ∈ R, ∀ t ∈ R, place Q s.1 = place Q t.1 → s = t := by
    intro s hs t ht h
    rcases eq_or_lower_end (place_inj hQ h) with h1 | h1
    · exact h1
    · have := (R1 s hs).1
      rw [h1] at this
      exact absurd ((top_or hQ t).resolve_left (R1 t ht).1) this
  have self : ∀ s ∈ R, ¬ C s s := by
    rintro s hs ⟨a, ha, b, hb, h⟩
    obtain ⟨-, h1, h2, h3⟩ := R1 s hs
    have h1' : s(q s, s) ∈ H := by rwa [Sym2.eq_swap]
    have gl : ∀ e, e ∉ Bd → s(e, p e) ∈ G := fun e he => mate_mem (by
      by_contra h; exact he (hB (mem_filter.2 ⟨mem_univ _, h⟩)))
    have l1 := gl _ h2
    have l2 := gl _ h3
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases h with h | h
    · rw [h] at l1; exact hMG.2 _ l1
    · exact lower_ne _ h
    · rw [h] at l1; exact Set.disjoint_left.1 hGH l1 h1
    · exact link_ne hQ (hH h1) (by rw [← h]; rfl)
    · rw [h] at l2; exact Set.disjoint_left.1 hGH l2 h1'
    · have h' := congrArg Prod.fst h
      exact link_ne hQ (hH h1') h'
    · rw [h] at l2; exact hMG.2 _ l2
    · exact lower_ne _ h
  refine ⟨S, ?_, fun s hs => (R1 s (S1 hs)).2, ?_⟩
  · intro s hs t ht a ha b hb
    have h1 : ¬ C s t := by
      rcases lt_trichotomy (place Q s.1) (place Q t.1) with h | h | h
      · exact S2 s hs t ht h
      · rw [inj s (S1 hs) t (S1 ht) h]; exact self t (S1 ht)
      · exact fun h' => S2 t ht s hs h (Csymm _ _ h')
    refine ⟨fun h => h1 ⟨a, ha, b, hb, .inl h⟩, fun h => h1 ⟨a, ha, b, hb, .inr h⟩, fun h => ?_⟩
    have ka : kk a = s := by rcases ha with rfl | rfl; exacts [(kk1 _ (S1 hs)).1, (kk1 _ (S1 hs)).2]
    have kb : kk b = t := by rcases hb with rfl | rfl; exacts [(kk1 _ (S1 ht)).1, (kk1 _ (S1 ht)).2]
    rw [← ka, ← kb, h]
  · have cov : U ⊆ S.biUnion (fun s => [s, kk (p s), kk (p (q s)), lower (q s)].toFinset) ∪ loose H ∪ Bd.image kk := by
      intro t ht
      by_cases h1 : t ∈ loose H
      · exact mem_union_left _ (mem_union_right _ h1)
      have htQ := (mem_filter.1 ht).2
      by_cases h2 : t ∈ Bd
      · exact mem_union_right _ (mem_image.2 ⟨t, h2, ite_eq_right htQ⟩)
      by_cases h3 : q t ∈ Bd
      · refine mem_union_right _ (mem_image.2 ⟨q t, h3, ?_⟩)
        have : s(t, q t) ∈ H := mate_mem (by by_contra h; exact h1 (mem_filter.2 ⟨mem_univ _, h⟩))
        have h4 := (link_down hQ (hH this) htQ).1
        have h5 : kk (q t) = q (q t) := ite_eq_left h4
        rw [h5, qq]
      have hR : t ∈ R := mem_filter.2 ⟨ht, h1, h2, h3⟩
      refine mem_union_left _ (mem_union_left _ ?_)
      rcases S3 t hR with h | ⟨s, hs, hlt, a, ha, b, hb, h⟩
      · exact mem_biUnion.2 ⟨t, h, by simp⟩
      refine mem_biUnion.2 ⟨s, hs, ?_⟩
      have kb : kk b = t := by rcases hb with rfl | rfl; exacts [(kk1 _ hR).1, (kk1 _ hR).2]
      rcases h with h | h
      · rw [← kb, ← h]
        rcases ha with rfl | rfl <;> simp
      · obtain ⟨s1, s2⟩ := R2 s (S1 hs)
        obtain ⟨t1, t2⟩ := R2 t hR
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · have h4 : place Q a.1 = place Q b.1 := by rw [← h]; rfl
          omega
        · have h4 : place Q a.1 = place Q (q t).1 := by rw [← h]; rfl
          omega
        · simp [h]
        · exact absurd (h ▸ t1) (top_not hQ s1)
    have b1 : (S.biUnion (fun s => [s, kk (p s), kk (p (q s)), lower (q s)].toFinset)).card ≤ S.card * 4 :=
      card_biUnion_le_card_mul _ _ _ fun x _ => (List.toFinset_card_le _).trans (by simp)
    have b2 := card_le_card cov
    have b3 := card_union_le (S.biUnion (fun s => [s, kk (p s), kk (p (q s)), lower (q s)].toFinset) ∪ loose H)
      (Bd.image kk)
    have b4 := card_union_le (S.biUnion (fun s => [s, kk (p s), kk (p (q s)), lower (q s)].toFinset)) (loose H)
    have b5 : (Bd.image kk).card ≤ Bd.card := card_image_le
    omega

end Burnt
end Pancake.FT
