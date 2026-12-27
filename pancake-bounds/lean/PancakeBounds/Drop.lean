import PancakeBounds.System

/-!
# How many links a system of rows removes, and undoing runs

`RowSys.card_after`: every row lowers the number of links by one. `RunS.inj`: a run is determined by its last
stack and its length, when the outputs tell the visits apart.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α ρ : Type}

/-- every end is in at most one link, and no link joins an end to itself -/
def LinkMatching (G : Links α) : Prop :=
  (∀ e f g, s(e, f) ∈ G → s(e, g) ∈ G → f = g) ∧ ∀ e, s(e, e) ∉ G

theorem Realizes.matching {G : Links α} {T : Stack α} (hT : (T.map Prod.fst).Nodup) (h : Realizes T G) :
    LinkMatching G := by
  refine ⟨fun e f g h1 h2 => links_unique hT (h h1) (h h2), fun e h1 => ?_⟩
  obtain ⟨a, b, h2, A, x, y, B, rfl, h3⟩ := h h1
  have h4 : x.1 = y.1 := by
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      exact (congrArg (·.1) h3).trans (congrArg (·.1) h4).symm
  simp only [List.map_append, List.map_cons, List.nodup_append', List.nodup_cons, List.mem_cons, not_or] at hT
  exact hT.2.1.1.1 h4

/-- the ends of the visits of a row are all different -/
structure Apart (r : Row α) : Prop where
  nodup : r.Nodup
  out : ∀ u ∈ r, ∀ v ∈ r, u.2 = v.2 → u = v
  inp : ∀ u ∈ r, ∀ v ∈ r, u.1 = v.1 → u = v
  ne : ∀ u ∈ r, ∀ v ∈ r, u.1 ≠ v.2

theorem apart {G : Links α} (hG : LinkMatching G) {r : Row α} (hr : (r.map cut).Nodup) (hc : cuts r ⊆ G) :
    Apart r := by
  have hi : ∀ u ∈ r, ∀ v ∈ r, cut u = cut v → u = v := fun u hu v hv h => List.inj_on_of_nodup_map hr hu hv h
  have hm : ∀ u ∈ r, s(u.1, u.2) ∈ G := fun u hu => hc ⟨u, hu, rfl⟩
  have hm' : ∀ u ∈ r, s(u.2, u.1) ∈ G := fun u hu => by rw [Sym2.eq_swap]; exact hm u hu
  refine ⟨hr.of_map _, fun u hu v hv h => ?_, fun u hu v hv h => ?_, fun u hu v hv h => ?_⟩
  · exact Prod.ext (hG.1 _ _ _ (hm' u hu) (h ▸ hm' v hv)) h
  · exact Prod.ext h (hG.1 _ _ _ (hm u hu) (h ▸ hm v hv))
  · have h1 : u.2 = v.1 := hG.1 _ _ _ (hm u hu) (h ▸ hm' v hv)
    have h2 : u = v := hi u hu v hv (by rw [cut, cut, h, h1, Sym2.eq_swap])
    subst h2
    exact hG.2 u.1 (by have := hm u hu; rwa [← h] at this)

theorem contacts_nodup : ∀ {r : Row α}, Apart r → (contacts r).Nodup ∧ (contacts r).length + 1 = max r.length 1
  | [], _ => by simp [contacts]
  | [_], _ => by simp [contacts]
  | v :: v' :: r, h => by
    have h1 : Apart (v' :: r) := ⟨h.nodup.of_cons, fun a ha b hb => h.out a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
      fun a ha b hb => h.inp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
      fun a ha b hb => h.ne a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨h2, h3⟩ := contacts_nodup h1
    rw [contacts, List.nodup_cons]
    refine ⟨⟨fun hl => ?_, h2⟩, by rw [List.length_cons, h3]; simp⟩
    obtain ⟨U, u, u', V, h4, h5⟩ := mem_contacts hl
    have hu : u ∈ v' :: r := by rw [h4]; simp
    have hu' : u' ∈ v' :: r := by rw [h4]; simp
    rcases Sym2.eq_iff.1 h5 with ⟨h6, _⟩ | ⟨h6, _⟩
    · have := h.out v (by simp) u (List.mem_cons_of_mem _ hu) h6
      exact (List.nodup_cons.1 h.nodup).1 (this ▸ hu)
    · exact h.ne u' (List.mem_cons_of_mem _ hu') v (by simp) h6.symm

/-- a contact shares no end with a link that is kept -/
theorem contact_new {G : Links α} (hG : LinkMatching G) {r : Row α} (hc : cuts r ⊆ G) {l : Sym2 (End α)}
    (hl : l ∈ contacts r) {e : End α} (he : e ∈ l) {l' : Sym2 (End α)} (hl' : l' ∈ G) (he' : e ∈ l') :
    l' ∈ cuts r := by
  obtain ⟨U, v, v', V, h1, rfl⟩ := mem_contacts hl
  obtain ⟨f, rfl⟩ := Sym2.mem_iff_exists.1 he'
  have hv : v ∈ r := by rw [h1]; simp
  have hv' : v' ∈ r := by rw [h1]; simp
  rcases Sym2.mem_iff.1 he with rfl | rfl
  · refine ⟨v, hv, ?_⟩
    have : s(v.2, v.1) ∈ G := by rw [Sym2.eq_swap]; exact hc ⟨v, hv, rfl⟩
    rw [hG.1 _ _ _ hl' this, Sym2.eq_swap]; rfl
  · refine ⟨v', hv', ?_⟩
    rw [hG.1 _ _ _ hl' (hc ⟨v', hv', rfl⟩)]; rfl

namespace RowSys
variable {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)}

/-- **Every row lowers the number of links by one.** -/
theorem card_after [Fintype α] (h : RowSys G rw D) (hG : LinkMatching G) (E : Finset ρ) :
    (after G rw E).ncard + E.card = G.ncard := by
  classical
  let A : Finset (Sym2 (End α)) := E.biUnion fun i => ((rw i).map cut).toFinset
  let C : Finset (Sym2 (End α)) := E.biUnion fun i => (contacts (rw i)).toFinset
  have hap : ∀ i, Apart (rw i) := fun i => apart hG (h.nodup i) (h.cutsG i)
  have hmem : ∀ l : Sym2 (End α), ∃ e, e ∈ l := fun l => by
    induction l using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
  have hcut : ∀ i l, l ∈ (rw i).map cut ↔ l ∈ cuts (rw i) := fun i l => by
    simp only [List.mem_map, cuts, Set.mem_ofPred_eq, eq_comm]
  have hA : A.card = ∑ i ∈ E, (rw i).length := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.toFinset_card_of_nodup (h.nodup i), List.length_map]
    · intro i _ i' _ hi
      rw [Function.onFun, Finset.disjoint_left]
      intro l h1 h2
      rw [List.mem_toFinset, hcut] at h1 h2
      obtain ⟨e, he⟩ := hmem l
      obtain ⟨C, hC, h3⟩ := h.cut_cover i h1 e he
      obtain ⟨C', hC', h4⟩ := h.cut_cover i' h2 e he
      exact h.disj i i' hi C hC C' hC' _ h3 h4
  have hC : C.card + E.card = ∑ i ∈ E, (rw i).length := by
    rw [Finset.card_biUnion]
    · rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := contacts_nodup (hap i)
      rw [List.toFinset_card_of_nodup h1.1, h1.2]
      exact max_eq_left (List.length_pos_iff.2 (h.ne i))
    · intro i _ i' _ hi
      rw [Function.onFun, Finset.disjoint_left]
      intro l h1 h2
      rw [List.mem_toFinset] at h1 h2
      obtain ⟨e, he⟩ := hmem l
      obtain ⟨C, hC, h3⟩ := h.contact_cover i h1 e he
      obtain ⟨C', hC', h4⟩ := h.contact_cover i' h2 e he
      exact h.disj i i' hi C hC C' hC' _ h3 h4
  have e1 : after G rw E = (G \ (A : Set _)) ∪ (C : Set _) := by
    ext l
    simp only [after, Set.mem_union, Set.mem_sdiff, Finset.mem_coe, A, C, Finset.mem_biUnion, List.mem_toFinset,
      hcut, Set.mem_ofPred_eq, not_exists, not_and]
  have hAG : (A : Set (Sym2 (End α))) ⊆ G := by
    intro l hl
    simp only [A, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset, hcut] at hl
    obtain ⟨i, _, hl⟩ := hl
    exact h.cutsG i hl
  have hdis : Disjoint (G \ (A : Set _)) (C : Set _) := by
    rw [Set.disjoint_left]
    rintro l ⟨h1, h2⟩ h3
    simp only [C, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset] at h3
    obtain ⟨i, hi, h3⟩ := h3
    obtain ⟨e, he⟩ := hmem l
    refine h2 ?_
    simp only [A, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset, hcut]
    exact ⟨i, hi, contact_new hG (h.cutsG i) h3 he h1 he⟩
  have hfin : G.Finite := Set.toFinite _
  rw [e1, Set.ncard_union_eq hdis (hfin.subset Set.sdiff_subset) (Set.toFinite _), Set.ncard_coe_finset]
  have := Set.ncard_sdiff_add_ncard_of_subset hAG hfin
  rw [Set.ncard_coe_finset] at this
  omega

end RowSys

/-! ### Undoing a run -/

theorem RunS.full_stack {r : Row α} {T T' : Stack α} (h : RunS r T T') (hT : Full T) : Full T' := by
  induction h with
  | nil T => exact hT
  | cons A B x y _ ih =>
    refine ih ⟨?_, fun a => ?_⟩
    · exact nodup_turn (by simpa using hT.1)
    · have := hT.2 a
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, rv_fst, List.mem_reverse,
        List.map_nil, List.not_mem_nil, or_false] at this ⊢
      tauto

theorem RunS.snoc {v : Visit α} : ∀ {r : Row α} {T T' : Stack α}, RunS (r ++ [v]) T T' →
    ∃ S, RunS r T S ∧ RunS [v] S T'
  | [], T, T', h => ⟨T, .nil T, h⟩
  | u :: r, T, T', h => by
    cases h with
    | cons A B x y h =>
      obtain ⟨S, h1, h2⟩ := RunS.snoc h
      exact ⟨S, .cons A B x y h1, h2⟩

/-- The last stack tells which visit was the last one, and what the stack was before. -/
theorem RunS.inj : ∀ {r r' : Row α} {S S' T : Stack α}, r.length = r'.length → (T.map Prod.fst).Nodup →
    RunS r S T → RunS r' S' T → (∀ v ∈ r, ∀ v' ∈ r', v.2 = v'.2 → v = v') → r = r' ∧ S = S' := by
  intro r
  induction r using List.reverseRecOn with
  | nil =>
    intro r' S S' T hl _ h h' _
    obtain rfl : r' = [] := List.eq_nil_of_length_eq_zero hl.symm
    cases h; cases h'; exact ⟨rfl, rfl⟩
  | append_singleton r v ih =>
    intro r' S S' T hl hT h h' hv
    rcases List.eq_nil_or_concat r' with rfl | ⟨r', v', rfl⟩
    · simp at hl
    rw [List.concat_eq_append] at h' hv hl ⊢
    obtain ⟨U, h1, h2⟩ := h.snoc
    obtain ⟨U', h3, h4⟩ := h'.snoc
    cases h2 with
    | cons A B x y h2 =>
    cases h4 with
    | cons A' B' x' y' h4 =>
    generalize e1 : rv (A ++ [x]) ++ y :: B = T1 at h2
    generalize e2 : rv (A' ++ [x']) ++ y' :: B' = T2 at h4
    cases h2; cases h4
    have e3 : lower x = lower x' := by
      have := e1.trans e2.symm
      simp only [rv, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq] at this
      exact this.1
    have e4 := hv (y, lower x) (by simp) (y', lower x') (by simp) e3
    obtain ⟨rfl, -⟩ := Prod.mk.inj e4
    have e5 : x = x' := by
      have h5 := congrArg (·.1) e3
      have h6 := congrArg (·.2) e3
      exact Prod.ext h5 (by simpa [lower] using h6)
    subst e5
    have e6 : rv (A ++ [x]) = rv (A' ++ [x]) ∧ B = B' := by
      have h5 := e1.trans e2.symm
      have hn : y ∉ rv (A ++ [x]) ∧ y ∉ rv (A' ++ [x]) := by
        constructor <;> intro hy
        · rw [← e1, List.map_append, List.nodup_append'] at hT
          exact hT.2.2 (List.mem_map_of_mem hy) (by simp)
        · rw [← e2, List.map_append, List.nodup_append'] at hT
          exact hT.2.2 (List.mem_map_of_mem hy) (by simp)
      rcases List.append_eq_append_iff.1 h5 with ⟨M, h6, h7⟩ | ⟨M, h6, h7⟩
      · cases M with
        | nil => simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at h6 h7; exact ⟨h6.symm, h7⟩
        | cons m M =>
          simp only [List.cons_append, List.cons.injEq] at h7
          exact absurd (by rw [h6, ← h7.1]; simp) hn.2
      · cases M with
        | nil => simp only [List.append_nil, List.nil_append, List.cons.injEq, true_and] at h6 h7; exact ⟨h6, h7.symm⟩
        | cons m M =>
          simp only [List.cons_append, List.cons.injEq] at h7
          exact absurd (by rw [h6, ← h7.1]; simp) hn.1
    have e7 : A = A' := by
      have := congrArg rv e6.1
      rw [rv_rv, rv_rv] at this
      exact List.append_cancel_right this
    obtain rfl := e6.2
    subst e7
    have hU : ((A ++ x :: y :: B).map Prod.fst).Nodup := by
      have h5 : (rv (rv (A ++ [x])) ++ y :: B) = A ++ x :: y :: B := by rw [rv_rv]; simp
      rw [← h5]; exact nodup_turn (by rw [e1]; exact hT)
    obtain ⟨rfl, rfl⟩ := ih (by simpa using hl) hU h1 h3 fun u hu u' hu' =>
      hv u (List.mem_append_left _ hu) u' (List.mem_append_left _ hu')
    exact ⟨rfl, rfl⟩

end Pancake.FT
