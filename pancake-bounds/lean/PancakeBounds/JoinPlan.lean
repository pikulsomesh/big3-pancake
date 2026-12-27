import PancakeBounds.JoinStacks

/-!
# Rows on a clock

Towards `Batching → Joining` (Claim 10 of Qin, Sun and Wang, arXiv 2612.29200). The operations of a plan
get start times, and the rows of an operation take the ticks that follow. If operations that are neighbours in the
conflict graph never overlap, then the rows of one tick work, and they use different pieces (`sched_works`).
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

/-- the links after the rows in `W`, in whatever order they were carried out -/
def st (G : Links α) (W : Set (Row α)) : Links α :=
  {l | (l ∈ G ∧ ∀ r ∈ W, l ∉ cuts r) ∨ ∃ r ∈ W, l ∈ contacts r}

/-- every end has at most one link -/
def Matching (G : Links α) : Prop := ∀ e f g : End α, s(e, f) ∈ G → s(e, g) ∈ G → f = g

theorem Matching.mono {G H : Links α} (h : Matching H) (hG : G ⊆ H) : Matching G :=
  fun e f g h1 h2 => h e f g (hG h1) (hG h2)

theorem Full.matching {T : Stack α} (h : Full T) : Matching (links T) :=
  fun _ _ _ h1 h2 => links_unique h.1 h1 h2

theorem Matching.of_real {G : Links α} (h : ∃ T, Full T ∧ Realizes T G) : Matching G := by
  obtain ⟨T, h1, h2⟩ := h
  exact h1.matching.mono h2

/-- the two ends of a link belong to different pancakes -/
theorem link_ne {T : Stack α} (h : Full T) {e f : End α} (hl : s(e, f) ∈ links T) : e.1 ≠ f.1 := by
  obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 hl
  have hn := h.1
  rw [h1, List.map_append, List.nodup_append, List.map_cons, List.map_cons, List.nodup_cons] at hn
  have h3 : x.1 ≠ y.1 := fun e => hn.2.1.1 (by rw [e]; simp)
  rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h3
  · exact h3.symm

/-- an end of a visit -/
def IsEnd (e : End α) (v : Visit α) : Prop := e = v.1 ∨ e = v.2

theorem isEnd_link {e : End α} {v : Visit α} (h : IsEnd e v) : ∃ f, cut v = s(e, f) ∧ IsEnd f v := by
  rcases h with rfl | rfl
  · exact ⟨v.2, rfl, Or.inr rfl⟩
  · exact ⟨v.1, Sym2.eq_swap, Or.inl rfl⟩

/-- cuts that share an end are the same link -/
theorem cut_eq_of_end {G : Links α} (hG : Matching G) {v v' : Visit α} (h : cut v ∈ G) (h' : cut v' ∈ G)
    {e : End α} (he : IsEnd e v) (he' : IsEnd e v') : cut v = cut v' := by
  obtain ⟨f, h1, -⟩ := isEnd_link he
  obtain ⟨f', h1', -⟩ := isEnd_link he'
  rw [h1] at h ⊢
  rw [h1'] at h' ⊢
  rw [hG e f f' h h']

/-- an output and an input of different cuts are not linked yet -/
theorem join_not_mem {G : Links α} (hG : Matching G) {v v' : Visit α} (h : cut v ∈ G) (h' : cut v' ∈ G)
    (hne : cut v ≠ cut v') : s(v.2, v'.1) ∉ G := by
  intro hl
  have h1 : v'.1 = v.1 := hG v.2 _ _ hl (by rw [Sym2.eq_swap]; exact h)
  exact hne (cut_eq_of_end hG h h' (e := v.1) (Or.inl rfl) (Or.inl h1.symm))

theorem contact_not_mem {G : Links α} (hG : Matching G) {r : Row α} (hc : cuts r ⊆ G)
    (hn : (r.map cut).Nodup) {l : Sym2 (End α)} (hl : l ∈ contacts r) : l ∉ G := by
  obtain ⟨A, v, v', B, rfl, rfl⟩ := contacts_mem hl
  refine join_not_mem hG (hc (cut_mem (by simp))) (hc (cut_mem (by simp))) ?_
  rw [List.map_append, List.nodup_append, List.map_cons, List.map_cons, List.nodup_cons] at hn
  exact fun e => hn.2.1.1 (by rw [e]; simp)

theorem performAll_st {G : Links α} (hG : Matching G) : ∀ (rs : List (Row α)) (W : Set (Row α)),
    (∀ r ∈ rs, cuts r ⊆ G) → (∀ r ∈ W, cuts r ⊆ G ∧ (r.map cut).Nodup) →
    (∀ r ∈ rs, (r.map cut).Nodup) → performAll (st G W) rs = st G (W ∪ {r | r ∈ rs}) := by
  intro rs
  induction rs with
  | nil => intro W _ _ _; simp [performAll]
  | cons r rs ih =>
    intro W h1 h2 h3
    have e : perform (st G W) r = st G (W ∪ {r}) := by
      ext l
      simp only [perform, st, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨⟨h, h'⟩ | ⟨r', hr', h⟩, h4⟩ | h)
        · exact Or.inl ⟨h, by rintro r' (hr' | rfl); exacts [h' r' hr', h4]⟩
        · exact Or.inr ⟨r', Or.inl hr', h⟩
        · exact Or.inr ⟨r, Or.inr rfl, h⟩
      · rintro (⟨h, h'⟩ | ⟨r', hr' | rfl, h⟩)
        · exact Or.inl ⟨Or.inl ⟨h, fun r' hr' => h' r' (Or.inl hr')⟩, h' r (Or.inr rfl)⟩
        · refine Or.inl ⟨Or.inr ⟨r', hr', h⟩, fun h4 => ?_⟩
          exact contact_not_mem hG (h2 r' hr').1 (h2 r' hr').2 h (h1 r List.mem_cons_self h4)
        · exact Or.inr h
    change performAll (perform (st G W) r) rs = _
    rw [e, ih _ (fun r' h => h1 r' (List.mem_cons_of_mem _ h)) ?_
      (fun r' h => h3 r' (List.mem_cons_of_mem _ h))]
    · congr 1; ext r'; simp; tauto
    · rintro r' (h | rfl)
      · exact h2 r' h
      · exact ⟨h1 _ List.mem_cons_self, h3 _ List.mem_cons_self⟩

theorem st_empty (G : Links α) : st G ∅ = G := by ext l; simp [st]

theorem performAll_eq {G : Links α} (hG : Matching G) (rs : List (Row α))
    (h1 : ∀ r ∈ rs, cuts r ⊆ G) (h3 : ∀ r ∈ rs, (r.map cut).Nodup) :
    performAll G rs = st G {r | r ∈ rs} := by
  have := performAll_st hG rs ∅ h1 (by simp) h3
  rwa [st_empty, Set.empty_union] at this

theorem workAll_mid : ∀ (rs : List (Row α)) {G : Links α} {r : Row α} {rs' : List (Row α)},
    WorkAll G (rs ++ r :: rs') → Works (performAll G rs) r := by
  intro rs
  induction rs with
  | nil => intro G r rs' h; exact h.1
  | cons a rs ih => intro G r rs' h; exact ih h.2

theorem length_le_flatten {β : Type*} {o : List (List β)} (h : ∀ r ∈ o, r ≠ []) :
    o.length ≤ o.flatten.length := by
  induction o with
  | nil => simp
  | cons r o ih =>
    have h1 := List.length_pos_iff.2 (h r List.mem_cons_self)
    have h2 := ih fun r' h' => h r' (List.mem_cons_of_mem _ h')
    simp only [List.flatten_cons, List.length_append, List.length_cons]; omega

/-! ### The rows of a plan -/

/-- `r` is row number `k` of operation `i` -/
def RowAt (ops : List (List (Row α))) (i : Fin ops.length) (k : ℕ) (r : Row α) : Prop :=
  ops[i][k]? = some r

theorem RowAt.mem {ops : List (List (Row α))} {i : Fin ops.length} {k : ℕ} {r : Row α}
    (h : RowAt ops i k r) : r ∈ ops[i] := List.mem_of_getElem? h

theorem RowAt.lt {ops : List (List (Row α))} {i : Fin ops.length} {k : ℕ} {r : Row α}
    (h : RowAt ops i k r) : k < ops[i].length := (List.getElem?_eq_some_iff.1 h).1

theorem exists_rowAt {ops : List (List (Row α))} {i : Fin ops.length} {r : Row α} (h : r ∈ ops[i]) :
    ∃ k, RowAt ops i k r := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  exact ⟨k, List.getElem?_eq_getElem hk⟩

theorem mem_ops {ops : List (List (Row α))} {r : Row α} :
    r ∈ ops.flatten ↔ ∃ i k, RowAt ops i k r := by
  constructor
  · intro h
    obtain ⟨o, ho, hr⟩ := List.mem_flatten.1 h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    obtain ⟨k, hk⟩ := exists_rowAt (i := ⟨i, hi⟩) hr
    exact ⟨_, k, hk⟩
  · rintro ⟨i, k, h⟩
    exact List.mem_flatten.2 ⟨_, List.getElem_mem i.2, h.mem⟩

/-- rows with a common cut are the same row, at the same place -/
theorem rowAt_unique {ops : List (List (Row α))} (hn : (ops.flatten.flatten.map cut).Nodup)
    {i j : Fin ops.length} {k m : ℕ} {r r' : Row α} (h : RowAt ops i k r) (h' : RowAt ops j m r')
    {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r') (e : cut v = cut v') : i = j ∧ k = m := by
  have hn1 : ops.flatten.flatten.Pairwise fun a b => cut a ≠ cut b := by
    rwa [List.Nodup, List.pairwise_map] at hn
  rw [List.pairwise_flatten] at hn1
  have hn2 := hn1.2
  rw [List.pairwise_flatten] at hn2
  obtain ⟨ho, hn3⟩ := hn2
  have hij : i = j := by
    by_contra hne
    rw [List.pairwise_iff_getElem] at hn3
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : (i : ℕ) ≠ j) with hlt | hlt
    · exact hn3 i j i.2 j.2 hlt r h.mem r' h'.mem v hv v' hv' e
    · exact hn3 j i j.2 i.2 hlt r' h'.mem r h.mem v' hv' v hv e.symm
  subst hij
  refine ⟨rfl, ?_⟩
  by_contra hne
  have ho1 := ho ops[i] (List.getElem_mem i.2)
  rw [List.pairwise_iff_getElem] at ho1
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 h'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ho1 k m l1 l2 hlt v (e1 ▸ hv) v' (e2 ▸ hv') e
  · exact ho1 m k l2 l1 hlt v' (e2 ▸ hv') v (e1 ▸ hv) e.symm

theorem perm_front {β : Type*} (L : List β) (S : List (Fin L.length)) (i : Fin L.length) (hS : S.Nodup)
    (hi : i ∉ S) : ∃ R, (S.map (L[·]) ++ L[i] :: R).Perm L := by
  classical
  have h1 : (S ++ [i]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hS, by simp, fun a ha b hb hab => hi (by simp at hb; rw [← hb, ← hab]; exact ha)⟩
  obtain ⟨S', hS', hsub⟩ := List.subperm_of_subset h1 (fun x _ => List.mem_finRange x)
  obtain ⟨R, hR⟩ := hsub.exists_perm_append
  replace hR := hR.trans (hS'.append_right R)
  refine ⟨R.map (L[·]), ?_⟩
  have h2 := (hR.map (L[·])).symm
  have h3 : (List.finRange L.length).map (L[·]) = L := by
    apply List.ext_getElem <;> simp
  rw [h3] at h2
  simpa using h2

/-- **The rows of one tick.** `W` are the rows done so far: all rows of earlier ticks and some of tick `c`.
In a state `X` that has at most the links it should have, every other row of tick `c` works, and two of them never
use the same piece. -/
theorem sched_works {G : Links α} {ops : List (List (Row α))} {B : ℕ} (hG : ∃ T, Full T ∧ Realizes T G)
    (hn : (ops.flatten.flatten.map cut).Nodup) (hcG : ∀ v ∈ ops.flatten.flatten, cut v ∈ G)
    (hne : ∀ r ∈ ops.flatten, r ≠ []) (hsize : ∀ o ∈ ops, o.flatten.length ≤ B)
    (horder : ∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll G ops'.flatten)
    (K : Fin ops.length → Fin ops.length → Prop)
    (hK : ∀ (S : List (Fin ops.length)) (i j : Fin ops.length), S.Nodup → i ∉ S → j ∉ S → i ≠ j →
      (∃ r ∈ ops[i], ∃ r' ∈ ops[j], Meet (performAll G (S.map (ops[·])).flatten) r r') → K i j)
    (s : Fin ops.length → ℕ) (kept : Set (Fin ops.length))
    (hkept : ∀ i ∈ kept, ∀ j ∈ kept, i ≠ j → K i j → ¬ (s i < s j + B ∧ s j < s i + B))
    (c : ℕ) (W : Set (Row α))
    (hW : ∀ r ∈ W, ∃ i ∈ kept, ∃ k, RowAt ops i k r ∧ s i + k ≤ c)
    (hW' : ∀ i ∈ kept, ∀ k r, RowAt ops i k r → s i + k < c → r ∈ W)
    {X : Links α} (hX : X ⊆ st G W) (hXr : ∃ T, Full T ∧ Realizes T X)
    {i : Fin ops.length} (hi : i ∈ kept) {k : ℕ} {r : Row α} (hr : RowAt ops i k r) (hc : s i + k = c)
    (hrW : r ∉ W) (hcut : cuts r ⊆ X) :
    Works X r ∧ ∀ j ∈ kept, ∀ m r', RowAt ops j m r' → s j + m = c → r' ∉ W → r' ≠ r → ¬ Meet X r r' := by
  classical
  have hM : Matching G := .of_real hG
  have rowcut : ∀ {i k r}, RowAt ops i k r → ∀ v ∈ r, cut v ∈ G := fun h v hv =>
    hcG v (List.mem_flatten.2 ⟨_, mem_ops.2 ⟨_, _, h⟩, hv⟩)
  have rownd : ∀ {i k r}, RowAt ops i k r → (r.map cut).Nodup := fun h =>
    List.Nodup.sublist ((List.sublist_flatten_of_mem (mem_ops.2 ⟨_, _, h⟩)).map _) hn
  have rowne : ∀ {i k r}, RowAt ops i k r → ∃ v, v ∈ r := fun h =>
    List.exists_mem_of_ne_nil _ (hne _ (mem_ops.2 ⟨_, _, h⟩))
  have uniq : ∀ {i j k m r}, RowAt ops i k r → RowAt ops j m r → i = j ∧ k = m := by
    intro i j k m r h h'
    obtain ⟨v, hv⟩ := rowne h
    exact rowAt_unique hn h h' hv hv rfl
  have hlen : ∀ i : Fin ops.length, ops[i].length ≤ B := fun i =>
    (length_le_flatten fun r hr => hne r (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩)).trans
      (hsize _ (List.getElem_mem i.2))
  -- the finished operations
  let S : List (Fin ops.length) := (List.finRange ops.length).filter fun j =>
    decide (j ∈ kept ∧ ∀ r ∈ ops[j], r ∈ W)
  have hSmem : ∀ j, j ∈ S ↔ j ∈ kept ∧ ∀ r ∈ ops[j], r ∈ W := by intro j; simp [S]
  have hSn : S.Nodup := (List.nodup_finRange _).filter _
  have hiS : ∀ {j m r'}, RowAt ops j m r' → r' ∉ W → j ∉ S := fun h h' h'' =>
    h' (((hSmem _).1 h'').2 _ h.mem)
  -- operations that are under way at the same time
  have hact : ∀ j ∈ kept, j ∉ S → j ≠ i → (∃ m r', RowAt ops j m r' ∧ s j + m ≤ c) → ¬ K i j := by
    rintro j hj hjS hji ⟨m, r', hr', hm⟩ hKij
    have h1 : ∃ r'' ∈ ops[j], r'' ∉ W := by
      by_contra hcon
      push Not at hcon
      exact hjS ((hSmem j).2 ⟨hj, hcon⟩)
    obtain ⟨r'', h2, h3⟩ := h1
    obtain ⟨m', hm'⟩ := exists_rowAt h2
    have h4 : c ≤ s j + m' := by
      by_contra hcon
      exact h3 (hW' j hj m' r'' hm' (by omega))
    have h5 := hm'.lt
    have h6 := hlen j
    have h7 := hr.lt
    have h8 := hlen i
    exact hkept i hi j hj (Ne.symm hji) hKij ⟨by omega, by omega⟩
  set RS : List (Row α) := (S.map (ops[·])).flatten with hRS
  have hRSmem : ∀ r', r' ∈ RS ↔ ∃ j ∈ S, r' ∈ ops[j] := by
    intro r'; simp only [hRS, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩
  have hRSat : ∀ r' ∈ RS, ∃ j ∈ S, ∃ m, RowAt ops j m r' := by
    intro r' h
    obtain ⟨j, hj, h⟩ := (hRSmem r').1 h
    obtain ⟨m, hm⟩ := exists_rowAt h
    exact ⟨j, hj, m, hm⟩
  have hGS : performAll G RS = st G {r | r ∈ RS} := by
    refine performAll_eq hM _ ?_ ?_
    · intro r' h
      obtain ⟨j, -, m, hm⟩ := hRSat r' h
      rintro _ ⟨v, hv, rfl⟩; exact rowcut hm v hv
    · intro r' h
      obtain ⟨j, -, m, hm⟩ := hRSat r' h
      exact rownd hm
  set GS := performAll G RS with hGSdef
  have hk := hr.lt
  have hrk : ops[i][k] = r := by
    have := List.getElem?_eq_some_iff.1 hr
    exact this.2
  have htake : ops[i] = ops[i].take k ++ r :: ops[i].drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k ops[i], List.drop_eq_getElem_cons hk, hrk]
  have htakeAt : ∀ r' ∈ ops[i].take k, ∃ m < k, RowAt ops i m r' := by
    intro r' h
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem h
    have hm' : m < k := by
      have := List.length_take_le k ops[i]; omega
    refine ⟨m, hm', ?_⟩
    rw [List.getElem_take]
    exact List.getElem?_eq_getElem (by omega)
  -- the row works after the finished operations and the earlier rows of its own operation
  obtain ⟨R, hR⟩ := perm_front ops S i hSn (hiS hr hrW)
  have hY : Works (performAll G (RS ++ ops[i].take k)) r := by
    have h1 := horder _ hR
    have e : (S.map (ops[·]) ++ ops[i] :: R).flatten =
        (RS ++ ops[i].take k) ++ r :: (ops[i].drop (k + 1) ++ R.flatten) := by
      rw [List.flatten_append, List.flatten_cons, ← hRS]
      conv_lhs => rw [htake]
      simp
    rw [e] at h1
    exact workAll_mid _ h1
  have hYe : performAll G (RS ++ ops[i].take k) = st G {r | r ∈ RS ++ ops[i].take k} := by
    refine performAll_eq hM _ ?_ ?_
    · intro r' h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨j, -, m, hm⟩ := hRSat r' h
        rintro _ ⟨v, hv, rfl⟩; exact rowcut hm v hv
      · obtain ⟨m, -, hm⟩ := htakeAt r' h
        rintro _ ⟨v, hv, rfl⟩; exact rowcut hm v hv
    · intro r' h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨j, -, m, hm⟩ := hRSat r' h
        exact rownd hm
      · obtain ⟨m, -, hm⟩ := htakeAt r' h
        exact rownd hm
  -- cuts of unfinished operations are still there
  have hcutS : ∀ {j m r'}, RowAt ops j m r' → j ∉ S → cuts r' ⊆ GS := by
    rintro j m r' h hj _ ⟨v, hv, rfl⟩
    rw [hGS]
    refine Or.inl ⟨rowcut h v hv, ?_⟩
    rintro r'' hr'' ⟨u, hu, e⟩
    obtain ⟨j', hj', m', hm'⟩ := hRSat r'' hr''
    exact hj ((rowAt_unique hn h hm' hv hu e).1 ▸ hj')
  let V : α → Prop := fun a => ∃ r₁ ∈ ops[i], ∃ v ∈ r₁, SamePiece GS v.1.1 a
  have hiS' : i ∉ S := hiS hr hrW
  have key : ∀ e f : End α, s(e, f) ∈ X → V e.1 → s(e, f) ∈ st G {r | r ∈ RS ++ ops[i].take k} ∧ V f.1 := by
    rintro e f hl ⟨r₁, h1, v₁, hv₁, h2⟩
    have viaGS : s(e, f) ∈ GS → V f.1 := fun h => ⟨r₁, h1, v₁, hv₁, h2.trans' (.link h)⟩
    rcases hX hl with ⟨h3, h4⟩ | ⟨r₂, h3, h4⟩
    · refine ⟨Or.inl ⟨h3, fun r' hr' => h4 r' ?_⟩, viaGS ?_⟩
      · rcases List.mem_append.1 hr' with h | h
        · obtain ⟨j, hj, h⟩ := (hRSmem r').1 h
          exact ((hSmem j).1 hj).2 r' h
        · obtain ⟨m, hm, h⟩ := htakeAt r' h
          exact hW' i hi m r' h (by omega)
      · rw [hGS]
        refine Or.inl ⟨h3, fun r' hr' => h4 r' ?_⟩
        obtain ⟨j, hj, h⟩ := (hRSmem r').1 hr'
        exact ((hSmem j).1 hj).2 r' h
    · obtain ⟨j, hj, m, hm, hmc⟩ := hW r₂ h3
      by_cases hjS : j ∈ S
      · have h5 : r₂ ∈ RS := (hRSmem r₂).2 ⟨j, hjS, hm.mem⟩
        refine ⟨Or.inr ⟨r₂, List.mem_append_left _ h5, h4⟩, viaGS ?_⟩
        rw [hGS]; exact Or.inr ⟨r₂, h5, h4⟩
      · obtain ⟨⟨u, hu, hu'⟩, ⟨u', hu1, hu2⟩⟩ := contact_ends h4
        by_cases hji : j = i
        · subst hji
          have hmk : m < k := by
            rcases Nat.lt_or_ge m k with h | h
            · exact h
            · have : m = k := by omega
              subst this
              have : r₂ = r := Option.some_inj.1 (hm.symm.trans hr)
              exact absurd (this ▸ h3) hrW
          refine ⟨Or.inr ⟨r₂, List.mem_append_right _ ?_, h4⟩, r₂, hm.mem, u', hu1,
            piece_end (hcutS hm hjS) hu1 hu2⟩
          have := List.getElem?_eq_some_iff.1 hm
          exact List.mem_iff_getElem?.2 ⟨m, by rw [List.getElem?_take_of_lt hmk]; exact hm⟩
        · refine absurd ?_ (hact j hj hjS hji ⟨m, r₂, hm, hmc⟩)
          refine hK S i j hSn hiS' hjS (Ne.symm hji) ⟨r₁, h1, r₂, hm.mem, v₁, hv₁, u, hu, ?_⟩
          exact h2.trans' (piece_end (hcutS hm hjS) hu hu').symm'
  refine ⟨?_, ?_⟩
  · rw [hYe] at hY
    exact works_local V (fun v hv => ⟨⟨r, hr.mem, v, hv, .refl' _⟩,
      ⟨r, hr.mem, v, hv, piece_cut (hcutS hr hiS') hv⟩⟩) hXr hcut key hY
  · rintro j hj m r' hr' hm hr'W hrr ⟨v, hv, v', hv', h⟩
    have hji : j ≠ i := by
      rintro rfl
      have : m = k := by omega
      subst this
      exact hrr (Option.some_inj.1 (hr'.symm.trans hr))
    obtain ⟨r₁, h1, v₁, hv₁, h2⟩ := (h.closed V (fun e f h h' => (key e f h h').2)).1
      ⟨r, hr.mem, v, hv, .refl' _⟩
    exact hact j hj (hiS hr' hr'W) hji ⟨m, r', hr', by omega⟩
      (hK S i j hSn hiS' (hiS hr' hr'W) (Ne.symm hji) ⟨r₁, h1, r', hr'.mem, v₁, hv₁, v', hv', h2⟩)

end Pancake.FT
