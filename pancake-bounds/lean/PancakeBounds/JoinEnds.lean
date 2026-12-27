import PancakeBounds.JoinSide
import PancakeBounds.JoinClock

/-!
# The free ends of a plan

Towards `Batching → Joining` (Section 5 of Qin, Sun and Wang, arXiv 2612.29200). The ends that a plan
leaves without a partner are the first inputs and the last outputs of its rows (`plan_ends`). Start times without
conflicts turn the rows into the classes used in `Setup` (`plan_sched`).
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α : Type}

theorem ends_card [Fintype α] {T : Stack α} (hT : Full T) :
    by classical exact (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ links T).card ≤ 2 := by
  classical
  have h1 : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ links T) ⊆
      T.head?.toFinset ∪ (T.getLast?.map lower).toFinset := by
    intro e he
    have he := (mem_filter.1 he).2
    obtain ⟨z, hz, hz1⟩ := List.mem_map.1 (hT.2 e.1)
    obtain ⟨A, C, hAC⟩ := List.append_of_mem hz
    rcases eq_or_lower hz1.symm with h | h
    · refine mem_union_left _ ?_
      rcases List.eq_nil_or_concat A with rfl | ⟨A', x, hx⟩
      · rw [hAC, h]; simp
      · exfalso
        have hx : A = A' ++ [x] := by simpa using hx
        refine he ⟨lower x, links_iff.2 ⟨A', x, z, C, by rw [hAC, hx]; simp, ?_⟩⟩
        rw [h]; exact Sym2.eq_swap
    · refine mem_union_right _ ?_
      cases C with
      | nil => rw [hAC, h]; simp
      | cons y C => exact absurd ⟨y, links_iff.2 ⟨A, z, y, C, hAC, by rw [h]⟩⟩ he
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h2 : ∀ o : Option (End α), o.toFinset.card ≤ 1 := by intro o; cases o <;> simp
  have := h2 T.head?
  have := h2 (T.getLast?.map lower)
  omega

/-- the ends that a set of links touches -/
theorem touched_card [Fintype α] (L : Links α) :
    by classical exact (univ.filter fun e : End α => ∃ f, s(e, f) ∈ L).card ≤ 2 * L.ncard := by
  classical
  have h1 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ L) ⊆
      (univ.filter fun l : Sym2 (End α) => l ∈ L).biUnion fun l => univ.filter fun e => e ∈ l := by
    intro e he
    obtain ⟨f, hf⟩ := (mem_filter.1 he).2
    exact mem_biUnion.2 ⟨_, by simpa using hf, by simp⟩
  have h2 : (univ.filter fun l : Sym2 (End α) => l ∈ L).card = L.ncard := by
    rw [← Set.ncard_coe_finset]; simp
  rw [← h2, mul_comm]
  refine (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun l _ => ?_)
  induction l with
  | h e f =>
    have : (univ.filter fun x => x ∈ s(e, f)) ⊆ {e, f} := by intro x hx; simpa using hx
    exact (card_le_card this).trans card_le_two

/-- ends without a link in `G`, when `G` has nearly all links of a stack -/
theorem unlinked_card [Fintype α] {T : Stack α} (hT : Full T) {G : Links α} {L : ℕ}
    (hL : (links T \ G).ncard ≤ L) :
    by classical exact (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ G).card ≤ 2 * L + 2 := by
  classical
  have h1 : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ G) ⊆
      (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ links T) ∪
      univ.filter fun e : End α => ∃ f, s(e, f) ∈ links T \ G := by
    intro e he
    have he := (mem_filter.1 he).2
    by_cases h : ∃ f, s(e, f) ∈ links T
    · obtain ⟨f, hf⟩ := h
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, f, hf, fun h => he ⟨f, h⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := ends_card hT
  have h4 := touched_card (links T \ G)
  have h5 : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ links T).card ≤ 2 := by convert h3
  have h6 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ links T \ G).card ≤ 2 * (links T \ G).ncard := by
    convert h4
  omega

theorem links_card [Fintype α] {T : Stack α} (hT : Full T) : (links T).ncard ≤ Fintype.card α := by
  classical
  have h1 : links T ⊆ ((T.zip T.tail).map fun z => s(lower z.1, z.2)).toFinset := by
    intro l hl
    obtain ⟨A, x, y, C, rfl, rfl⟩ := links_iff.1 hl
    simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
    refine ⟨(x, y), ?_, rfl⟩
    rw [List.mem_iff_getElem?]
    refine ⟨A.length, ?_⟩
    rw [List.getElem?_zip_eq_some]
    simp
  refine (Set.ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, List.length_zip]
  have h2 : (T.map Prod.fst).length ≤ Fintype.card α := hT.1.length_le_card
  rw [List.length_map] at h2
  exact (min_le_left _ _).trans h2

/-! ### Plans -/

/-- the rows of a plan are separate -/
theorem plan_sep {G F E : Links α} {ops : List (List (Row α))} (h : IsPlan G F E ops) :
    Sep G {r | r ∈ ops.flatten} := by
  have hc : ∀ v ∈ ops.flatten.flatten, cut v ∈ G := fun v hv => ((h.all _).2 ⟨v, hv, rfl⟩).1
  refine ⟨?_, ?_, ?_⟩
  · rintro r hr _ ⟨v, hv, rfl⟩
    exact hc v (List.mem_flatten.2 ⟨r, hr, hv⟩)
  · intro r hr
    exact List.Nodup.sublist ((List.sublist_flatten_of_mem hr).map _) h.once
  · intro r hr r' hr' v hv v' hv' e
    obtain ⟨i, k, h1⟩ := mem_ops.1 hr
    obtain ⟨j, m, h2⟩ := mem_ops.1 hr'
    obtain ⟨rfl, rfl⟩ := rowAt_unique h.once h1 h2 hv hv' e
    exact Option.some_inj.1 (h1.symm.trans h2)

/-- what we know about the free ends of a plan -/
structure Ends (G F E : Links α) (ops : List (List (Row α))) (Ain Aout : Finset (End α))
    (op k : End α → ℕ) : Prop where
  disj : Disjoint Ain Aout
  same : Ain.card = Aout.card
  row : ∀ e, e ∈ Ain ∨ e ∈ Aout → ∃ (i : Fin ops.length) (r : Row α), RowAt ops i (k e) r ∧ op e = i ∧
    (e ∈ Ain → ∃ v, r.head? = some v ∧ e = v.1) ∧ (e ∈ Aout → ∃ v, r.getLast? = some v ∧ e = v.2)
  other : ∀ e, e ∉ Ain → e ∉ Aout → (∃ f, s(e, f) ∈ E ∪ F) ∨ ¬ ∃ f, s(e, f) ∈ G
  free : ∀ e, e ∈ Ain ∨ e ∈ Aout → ¬ ∃ f, s(e, f) ∈ E ∪ F

theorem plan_ends {G F E : Links α} {ops : List (List (Row α))} (hG : ∃ T, Full T ∧ Realizes T G)
    (h : IsPlan G F E ops) : ∃ Ain Aout op k, Ends G F E ops Ain Aout op k := by
  classical
  have hM := Matching.of_real hG
  have hS := plan_sep h
  let 𝓡 := ops.flatten.toFinset
  have h𝓡 : ∀ r, r ∈ 𝓡 ↔ r ∈ ops.flatten := by intro r; simp [𝓡]
  have hhead : ∀ r ∈ ops.flatten, ∃ v, r.head? = some v ∧ v ∈ r := by
    intro r hr
    obtain ⟨v, r', rfl⟩ := List.exists_cons_of_ne_nil (h.nonempty r hr)
    exact ⟨v, rfl, by simp⟩
  have hlast : ∀ r ∈ ops.flatten, ∃ v, r.getLast? = some v ∧ v ∈ r := by
    intro r hr
    have := List.getLast?_eq_some_getLast (h.nonempty r hr)
    exact ⟨_, this, List.getLast_mem _⟩
  rcases isEmpty_or_nonempty (Visit α) with hemp | hnon
  · exact ⟨∅, ∅, fun _ => 0, fun _ => 0, by simp, rfl, fun e => (hemp.false (e, e)).elim,
      fun e => (hemp.false (e, e)).elim, fun e => (hemp.false (e, e)).elim⟩
  choose! hd hd1 hd2 using hhead
  choose! la la1 la2 using hlast
  have hne : ∀ r ∈ ops.flatten, ∀ v ∈ r, v.1 ≠ v.2 := fun r hr v hv =>
    cut_ne hG (hS.sub r hr (cut_mem hv))
  let Ain := 𝓡.image fun r => (hd r).1
  let Aout := 𝓡.image fun r => (la r).2
  have mIn : ∀ {e}, e ∈ Ain → ∃ r ∈ ops.flatten, (hd r).1 = e := by
    intro e he; obtain ⟨r, hr, h1⟩ := mem_image.1 he; exact ⟨r, (h𝓡 r).1 hr, h1⟩
  have mOut : ∀ {e}, e ∈ Aout → ∃ r ∈ ops.flatten, (la r).2 = e := by
    intro e he; obtain ⟨r, hr, h1⟩ := mem_image.1 he; exact ⟨r, (h𝓡 r).1 hr, h1⟩
  have hdis : ∀ e, e ∈ Ain → e ∈ Aout → False := by
    intro e h1 h2
    obtain ⟨r, hr, rfl⟩ := mIn h1
    obtain ⟨r', hr', h3⟩ := mOut h2
    obtain ⟨rfl, h4⟩ := hS.ends hM hr hr' (hd2 r hr) (la2 r' hr') (Or.inl rfl) (Or.inr h3.symm)
    rw [← h4] at h3
    exact hne r hr _ (hd2 r hr) h3.symm
  have hex : ∀ e, e ∈ Ain ∨ e ∈ Aout → ∃ (i k : ℕ) (hi : i < ops.length) (r : Row α),
      RowAt ops ⟨i, hi⟩ k r ∧ (e ∈ Ain → ∃ v, r.head? = some v ∧ e = v.1) ∧
      (e ∈ Aout → ∃ v, r.getLast? = some v ∧ e = v.2) := by
    rintro e (he | he)
    · obtain ⟨r, hr, h1⟩ := mIn he
      obtain ⟨i, k, h2⟩ := mem_ops.1 hr
      exact ⟨i, k, i.2, r, h2, fun _ => ⟨_, hd1 r hr, h1.symm⟩, fun h3 => (hdis e he h3).elim⟩
    · obtain ⟨r, hr, h1⟩ := mOut he
      obtain ⟨i, k, h2⟩ := mem_ops.1 hr
      exact ⟨i, k, i.2, r, h2, fun h3 => (hdis e h3 he).elim, fun _ => ⟨_, la1 r hr, h1.symm⟩⟩
  choose! op k hop using hex
  refine ⟨Ain, Aout, op, k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; exact fun e h1 h2 => hdis e h1 h2
  · rw [card_image_of_injOn, card_image_of_injOn]
    · intro r hr r' hr' h1
      have hr := (h𝓡 r).1 hr
      have hr' := (h𝓡 r').1 hr'
      exact (hS.ends hM hr hr' (la2 r hr) (la2 r' hr') (e := (la r).2) (Or.inr rfl) (Or.inr h1)).1
    · intro r hr r' hr' h1
      have hr := (h𝓡 r).1 hr
      have hr' := (h𝓡 r').1 hr'
      exact (hS.ends hM hr hr' (hd2 r hr) (hd2 r' hr') (e := (hd r).1) (Or.inl rfl) (Or.inl h1)).1
  · intro e he
    obtain ⟨hi, r, h1, h2, h3⟩ := hop e he
    exact ⟨⟨op e, hi⟩, r, h1, rfl, h2, h3⟩
  · intro e h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨hno, f, hf⟩ := hcon
    have hfF : s(e, f) ∉ F := fun h => hno f (Or.inr h)
    obtain ⟨v, hv, h3⟩ := (h.all _).1 ⟨hf, hfF⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    have he : e = v.1 ∨ e = v.2 := by
      have h3 : s(e, f) = s(v.1, v.2) := h3
      rcases Sym2.eq_iff.1 h3 with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨A, C, hAC⟩ := List.append_of_mem hv
    have hcon : ∀ l ∈ contacts r, l ∈ E := fun l hl => (h.contacts l).2 ⟨r, hr, hl⟩
    rcases he with rfl | rfl
    · rcases List.eq_nil_or_concat A with rfl | ⟨A', u, hu⟩
      · apply h1
        refine mem_image.2 ⟨r, (h𝓡 r).2 hr, ?_⟩
        have := hd1 r hr
        rw [hAC] at this
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
        simp only [List.nil_append] at hAC
        rw [hAC, ← this]
      · have hu : A = A' ++ [u] := by simpa using hu
        have : s(u.2, v.1) ∈ contacts r := contacts_iff.2 ⟨A', u, v, C, by rw [hAC, hu]; simp, rfl⟩
        exact hno u.2 (Or.inl (by rw [Sym2.eq_swap]; exact hcon _ this))
    · cases C with
      | nil =>
        apply h2
        refine mem_image.2 ⟨r, (h𝓡 r).2 hr, ?_⟩
        have := la1 r hr
        have h5 : r.getLast? = some v := by rw [hAC]; simp
        rw [h5] at this
        rw [← Option.some_inj.1 this]
      | cons u C =>
        have : s(v.2, u.1) ∈ contacts r := contacts_iff.2 ⟨A, v, u, C, hAC, rfl⟩
        exact hno u.1 (Or.inl (hcon _ this))
  · rintro e he ⟨f, hf⟩
    -- the visit of a free end
    obtain ⟨r, hr, v, hv, hev, hside⟩ : ∃ r ∈ ops.flatten, ∃ v ∈ r, IsEnd e v ∧
        ((e = v.1 ∧ r.head? = some v) ∨ (e = v.2 ∧ r.getLast? = some v)) := by
      rcases he with he | he
      · obtain ⟨r, hr, rfl⟩ := mIn he
        exact ⟨r, hr, _, hd2 r hr, Or.inl rfl, Or.inl ⟨rfl, hd1 r hr⟩⟩
      · obtain ⟨r, hr, rfl⟩ := mOut he
        exact ⟨r, hr, _, la2 r hr, Or.inr rfl, Or.inr ⟨rfl, la1 r hr⟩⟩
    rcases hf with hf | hf
    · obtain ⟨r', hr', h1⟩ := (h.contacts _).1 hf
      obtain ⟨A, u, u', C, h2, h3⟩ := contacts_iff.1 h1
      have hn : r'.Nodup := List.Nodup.of_map _ (hS.nd r' hr')
      have mu : u ∈ r' := by rw [h2]; simp
      have mu' : u' ∈ r' := by rw [h2]; simp
      rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩
      · obtain ⟨rfl, rfl⟩ := hS.ends hM hr hr' hv mu hev (Or.inr h4)
        rcases hside with ⟨h5, -⟩ | ⟨-, h5⟩
        · exact hne r hr v hv (h5.symm.trans h4)
        · obtain ⟨V, hV⟩ : ∃ V, r = V ++ [v] := by
            rcases List.eq_nil_or_concat r with rfl | ⟨r₁, w, h⟩
            · simp at h5
            · rw [h] at h5; simp at h5; exact ⟨r₁, by rw [h, h5]; simp⟩
          have := (nodup_split (h2 ▸ hn) (h2.symm.trans hV)).2
          simp at this
      · obtain ⟨rfl, rfl⟩ := hS.ends hM hr hr' hv mu' hev (Or.inl h4)
        rcases hside with ⟨-, h5⟩ | ⟨h5, -⟩
        · obtain ⟨V, hV⟩ : ∃ V, r = v :: V := by
            cases r with
            | nil => simp at h5
            | cons w V => simp at h5; exact ⟨V, by rw [h5]⟩
          have h6 : (A ++ [u]) ++ v :: C = [] ++ v :: V := by
            rw [List.nil_append, ← hV, h2]; simp
          have := (nodup_split (by rw [h2] at hn; simpa using hn) h6).1
          simp at this
        · exact hne r hr v hv (h4.symm.trans h5)
    · obtain ⟨f', h1, -⟩ := isEnd_link hev
      have h2 := (h.all (cut v)).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩
      rw [h1] at h2
      rw [← hM e f f' (h.keep hf) h2.1] at h2
      exact h2.2 hf

/-- the ends in one operation -/
theorem Ends.fiber [Fintype α] [DecidableEq α] {G F E : Links α} {ops : List (List (Row α))}
    {Ain Aout : Finset (End α)} {op k : End α → ℕ} (h : Ends G F E ops Ain Aout op k) {B : ℕ}
    (hB : ∀ o ∈ ops, o.flatten.length ≤ B) (Z : Finset (End α)) (hZ : ∀ e ∈ Z, e ∈ Ain ∨ e ∈ Aout) (i : ℕ) :
    (Z.filter fun e => op e = i).card ≤ 2 * B := by
  by_cases hi : i < ops.length
  · let vs := ops[i].flatten
    have h1 : (Z.filter fun e => op e = i) ⊆ (vs.map Prod.fst).toFinset ∪ (vs.map Prod.snd).toFinset := by
      intro e he
      obtain ⟨he, hei⟩ := mem_filter.1 he
      obtain ⟨j, r, h1, h2, h3, h4⟩ := h.row e (hZ e he)
      have hr : r ∈ ops[i] := by
        have := h1.mem
        have h5 : (j : ℕ) = i := h2.symm.trans hei
        simpa [h5] using this
      rcases hZ e he with he | he
      · obtain ⟨v, h5, rfl⟩ := h3 he
        refine mem_union_left _ ?_
        rw [List.mem_toFinset]
        exact List.mem_map_of_mem (List.mem_flatten.2 ⟨r, hr, List.mem_of_head? h5⟩)
      · obtain ⟨v, h5, rfl⟩ := h4 he
        refine mem_union_right _ ?_
        rw [List.mem_toFinset]
        exact List.mem_map_of_mem (List.mem_flatten.2 ⟨r, hr, List.mem_of_getLast? h5⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    have h2 := List.toFinset_card_le (vs.map Prod.fst)
    have h3 := List.toFinset_card_le (vs.map Prod.snd)
    have h4 := hB ops[i] (List.getElem_mem hi)
    rw [List.length_map] at h2 h3
    have h5 : vs.length = ops[i].flatten.length := rfl
    omega
  · rw [filter_eq_empty_iff.2]
    · simp
    · intro e he hei
      obtain ⟨j, r, -, h2, -⟩ := h.row e (hZ e he)
      have := j.2; omega

/-- **Rows on the clock.** With the operations in `kept` starting at `s`, the rows get the ticks `cl`. -/
theorem plan_sched {G F E : Links α} {ops : List (List (Row α))} {B : ℕ} (hG : ∃ T, Full T ∧ Realizes T G)
    (h : IsPlan G F E ops) (hsize : ∀ o ∈ ops, o.flatten.length ≤ B)
    (horder : ∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll G ops'.flatten)
    (K : Fin ops.length → Fin ops.length → Prop)
    (hK : ∀ (S : List (Fin ops.length)) (i j : Fin ops.length), S.Nodup → i ∉ S → j ∉ S → i ≠ j →
      (∃ r ∈ ops[i], ∃ r' ∈ ops[j], Meet (performAll G (S.map (ops[·])).flatten) r r') → K i j)
    (s : Fin ops.length → ℕ) (kept : Set (Fin ops.length)) (M : ℕ)
    (hM : ∀ i ∈ kept, s i + B ≤ M)
    (hkept : ∀ i ∈ kept, ∀ j ∈ kept, i ≠ j → K i j → ¬ (s i < s j + B ∧ s j < s i + B)) :
    ∃ (𝓡 : Finset (Row α)) (cl : Row α → ℕ), Sched G 𝓡 cl B M ∧
      (∀ r, r ∈ 𝓡 ↔ ∃ i ∈ kept, r ∈ ops[i]) ∧ ∀ i ∈ kept, ∀ k r, RowAt ops i k r → cl r = s i + k := by
  classical
  have hS := plan_sep h
  have rowmem : ∀ {i k r}, RowAt ops i k r → r ∈ ops.flatten := fun h => mem_ops.2 ⟨_, _, h⟩
  have uniq : ∀ {i j k m r}, RowAt ops i k r → RowAt ops j m r → i = j ∧ k = m := by
    intro i j k m r h1 h2
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (h.nonempty r (rowmem h1))
    exact rowAt_unique h.once h1 h2 hv hv rfl
  let 𝓡 := ops.flatten.toFinset.filter fun r => ∃ i ∈ kept, r ∈ ops[i]
  let cl : Row α → ℕ := fun r => if h : ∃ i k, RowAt ops i k r then s h.choose + h.choose_spec.choose else 0
  have hcl : ∀ i k r, RowAt ops i k r → cl r = s i + k := by
    intro i k r h1
    have hex : ∃ i k, RowAt ops i k r := ⟨i, k, h1⟩
    simp only [cl, dif_pos hex]
    obtain ⟨h2, h3⟩ := uniq hex.choose_spec.choose_spec h1
    rw [h3, h2]
  have h𝓡 : ∀ r, r ∈ 𝓡 ↔ ∃ i ∈ kept, r ∈ ops[i] := by
    intro r
    simp only [𝓡, mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
    rintro ⟨i, -, hr⟩
    exact List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩
  have hat : ∀ r ∈ 𝓡, ∃ i ∈ kept, ∃ k, RowAt ops i k r := by
    intro r hr
    obtain ⟨i, hi, hr⟩ := (h𝓡 r).1 hr
    obtain ⟨k, hk⟩ := exists_rowAt hr
    exact ⟨i, hi, k, hk⟩
  have hfl : ∀ r ∈ 𝓡, r ∈ ops.flatten := fun r hr => by
    obtain ⟨i, -, k, hk⟩ := hat r hr; exact rowmem hk
  have hlen : ∀ i : Fin ops.length, ops[i].length ≤ B := fun i =>
    (length_le_flatten fun r hr => h.nonempty r (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩)).trans
      (hsize _ (List.getElem_mem i.2))
  refine ⟨𝓡, cl, ⟨hG, fun r hr => h.nonempty r (hfl r hr), ?_, hS.mono fun r hr => hfl r hr, ?_, ?_⟩, h𝓡,
    fun i _ k r h1 => hcl i k r h1⟩
  · intro r hr
    obtain ⟨i, -, hr⟩ := (h𝓡 r).1 hr
    exact (List.sublist_flatten_of_mem hr).length_le.trans (hsize _ (List.getElem_mem i.2))
  · intro r hr
    obtain ⟨i, hi, k, hk⟩ := hat r hr
    rw [hcl i k r hk]
    have := hk.lt; have := hlen i; have := hM i hi
    omega
  · intro c W X hW hW' hX hXr r hr hrc hrW hcut
    obtain ⟨i, hi, k, hk⟩ := hat r hr
    obtain ⟨h1, h2⟩ := sched_works hG h.once (fun v hv => ((h.all _).2 ⟨v, hv, rfl⟩).1) h.nonempty hsize
      horder K hK s kept hkept c W (by
        intro r' hr'
        obtain ⟨h1, h2⟩ := hW r' hr'
        obtain ⟨j, hj, m, hm⟩ := hat r' h1
        exact ⟨j, hj, m, hm, by rw [← hcl j m r' hm]; exact h2⟩) (by
        intro j hj m r' hm hlt
        exact hW' r' ((h𝓡 r').2 ⟨j, hj, hm.mem⟩) (by rw [hcl j m r' hm]; exact hlt))
      hX hXr hi hk (by rw [← hcl i k r hk]; exact hrc) hrW hcut
    refine ⟨h1, fun r' hr' hrc' hrW' hne => ?_⟩
    obtain ⟨j, hj, m, hm⟩ := hat r' hr'
    exact h2 j hj m r' hm (by rw [← hcl j m r' hm]; exact hrc') hrW' hne

end Pancake.FT
