import PancakeBounds.Restart

/-!
# Scheduling single rows that need not work in every order

`rw i` are rows with different cuts. `RS.classes`: rows whose cuts lie on different pieces, when their class comes, and that do not meet
another row of their class, can be carried out class by class.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT.Restart Finset

variable {α : Type} {ι : Type} [Fintype ι]

theorem links_rv_eq' (T : Stack α) : links (rv T) = links T :=
  Set.Subset.antisymm (fun _ h => by have := links_rv_sub h; rwa [rv_rv] at this) fun _ h => links_rv_sub h

theorem full_rv {T : Stack α} (h : Full T) : Full (rv T) := by
  refine h.of_perm ?_
  rw [rv_map_fst]; exact List.reverse_perm _

theorem works_single {X : Links α} (hX : ∃ T, Full T ∧ Realizes T X) {v : Visit α} (hv : cut v ∈ X) : Works X [v] := by
  obtain ⟨T, h1, h2⟩ := hX
  have key : ∀ T : Stack α, Full T → Realizes T X → (∃ A x y B, T = A ++ x :: y :: B ∧ v = (y, lower x)) → Works X [v] := by
    rintro T h1 h2 ⟨A, x, y, B, rfl, rfl⟩
    refine ⟨?_, _, _, h1, h2, .cons A B x y (.nil _)⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [List.mem_singleton.1 hu]; exact hv
  obtain ⟨A, x, y, B, h3, h4⟩ := links_iff.1 (h2 hv)
  rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · refine key (rv T) (full_rv h1) (fun l h => by rw [links_rv_eq']; exact h2 h)
      ⟨rv B, lower y, lower x, rv A, ?_, ?_⟩
    · rw [h3]; simp [rv, lower]
    · rw [lower_lower_end]; exact Prod.ext h5 h6
  · exact key T h1 h2 ⟨A, x, y, B, h3, Prod.ext h5 h6⟩

/-- a row whose cuts lie on different pieces works -/
theorem works_apart {X : Links α} (hX : ∃ T, Full T ∧ Realizes T X) {r : Row α} (hc : ∀ v ∈ r, cut v ∈ X) (hn : (r.map cut).Nodup)
    (h : r.Pairwise fun v v' => ¬ SamePiece X v.1.1 v'.1.1) : Works X r := by
  have e : (r.map fun v => [v]).flatten = r := by
    clear hc hn h
    induction r with
    | nil => rfl
    | cons v r ih => simp [ih]
  have := works_flatten hX (C := r.map fun v => [v]) (by
    intro r' hr'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr'
    exact works_single hX (hc v hv)) (by
    rw [List.pairwise_map]
    refine h.imp ?_
    rintro v v' h ⟨u, hu, u', hu', h'⟩
    rw [List.mem_singleton.1 hu, List.mem_singleton.1 hu'] at h'
    exact h h') (by rw [e]; exact hn)
  rwa [e] at this

/-- rows with different cuts, on the links `G` -/
structure RS (G : Links α) (rw : ι → Row α) (B : ℕ) : Prop where
  real : ∃ T, Full T ∧ Realizes T G
  once : ∀ i j, ∀ v ∈ rw i, ∀ v' ∈ rw j, cut v = cut v' → i = j
  nd : ∀ i, ((rw i).map cut).Nodup
  sub : ∀ i, ∀ v ∈ rw i, cut v ∈ G
  ne : ∀ i, rw i ≠ []
  size : ∀ i, (rw i).length ≤ B

/-- the links when the rows in `W` have been carried out -/
def Y (G : Links α) (rw : ι → Row α) (W : Set ι) : Links α := st G (rw '' W)

structure Fine (G X : Links α) (rw : ι → Row α) {m : ℕ} (f : ι → Fin m) (good : Set ι) : Prop where
  cut : ∀ i ∈ good, (∀ l ∈ cuts (rw i), l ∉ X) ∧ ∀ l ∈ contacts (rw i), l ∉ X
  apart : ∀ i ∈ good, ∀ i', i' ≠ i → f i' = f i → ¬ Meet (Y G rw {k | f k < f i} \ X) (rw i) (rw i')
  own : ∀ i ∈ good, (rw i).Pairwise fun v v' => ¬ SamePiece (Y G rw {k | f k < f i} \ X) v.1.1 v'.1.1

open Classical in
/-- the class `t` -/
noncomputable def cl (rw : ι → Row α) {m : ℕ} (f : ι → Fin m) (good : Set ι) (t : ℕ) : List (Row α) :=
  ((univ : Finset ι).toList.filter fun i => i ∈ good ∧ (f i).val = t).map rw

theorem mem_cl {rw : ι → Row α} {m : ℕ} {f : ι → Fin m} {good : Set ι} {t : ℕ} {r : Row α} :
    r ∈ cl rw f good t ↔ ∃ i ∈ good, (f i).val = t ∧ rw i = r := by
  simp [cl, and_assoc]

noncomputable def cls (rw : ι → Row α) {m : ℕ} (f : ι → Fin m) (good : Set ι) : List (List (Row α)) :=
  (List.range' 0 m).map (cl rw f good)

theorem mem_cls {rw : ι → Row α} {m : ℕ} {f : ι → Fin m} {good : Set ι} {r : Row α} :
    r ∈ (cls rw f good).flatten ↔ ∃ i ∈ good, rw i = r := by
  simp only [cls, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, -, rfl⟩, h⟩
    obtain ⟨i, a, -, b⟩ := mem_cl.1 h; exact ⟨i, a, b⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨(f i).val, by rw [List.mem_range'_1]; have := (f i).2; omega, rfl⟩, mem_cl.2 ⟨i, hi, rfl, h⟩⟩

section
variable {G : Links α} {rw : ι → Row α} {B : ℕ} (O : RS G rw B)
include O

theorem RS.cl_nodup {m : ℕ} {f : ι → Fin m} {good : Set ι} (t : ℕ) : ((cl rw f good t).flatten.map cut).Nodup := by
  classical
  rw [List.Nodup, List.pairwise_map, List.pairwise_flatten]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨i, -, -, rfl⟩ := mem_cl.1 hr
    have := O.nd i
    rwa [List.Nodup, List.pairwise_map] at this
  · unfold cl
    rw [List.pairwise_map]
    refine ((nodup_toList _).filter _).imp ?_
    intro i j hij v hv v' hv' e
    exact hij (O.once i j v hv v' hv' e)

theorem RS.cls_once {m : ℕ} {f : ι → Fin m} {good : Set ι} : ((cls rw f good).flatten.flatten.map cut).Nodup := by
  have e : (cls rw f good).flatten.flatten = ((cls rw f good).map List.flatten).flatten := by rw [List.flatten_flatten]
  rw [e, List.Nodup, List.pairwise_map, List.pairwise_flatten]
  constructor
  · intro L hL
    simp only [cls, List.mem_map] at hL
    obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hL
    have := O.cl_nodup (f := f) (good := good) t
    rwa [List.Nodup, List.pairwise_map] at this
  · unfold cls
    rw [List.pairwise_map, List.pairwise_map]
    refine (List.nodup_range' (n := m) (s := 0)).imp ?_
    intro t t' htt v hv v' hv' h
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    obtain ⟨r', hr', hv'⟩ := List.mem_flatten.1 hv'
    obtain ⟨i, -, a1, rfl⟩ := mem_cl.1 hr
    obtain ⟨j, -, b1, rfl⟩ := mem_cl.1 hr'
    obtain rfl := O.once i j v hv v' hv' h
    exact htt (a1.symm.trans b1)

theorem RS.classes {X : Links α} {m : ℕ} {f : ι → Fin m} {good : Set ι}
    (hg : Fine G X rw f good) {G' : Links α} (h1 : G' ⊆ G) (h2 : ∀ l ∈ G', l ∉ X)
    (h3 : ∀ i ∉ good, ∀ l ∈ cuts (rw i), l ∉ G') (h4 : ∀ i ∈ good, cuts (rw i) ⊆ G') :
    Classes G' (cls rw f good) := by
  unfold cls
  have hM : Matching G := .of_real O.real
  have hreal : ∃ T, Full T ∧ Realizes T G' := by
    obtain ⟨T, a, b⟩ := O.real; exact ⟨T, a, h1.trans b⟩
  have h0 : st G' {r | ∃ t' < 0, r ∈ cl rw f good t'} = G' := by
    rw [show {r | ∃ t' < 0, r ∈ cl rw f good t'} = ∅ by ext; simp]; exact st_empty G'
  have main := classes_build (hM.mono h1) (cl rw f good) (fun t r hr => by
      obtain ⟨i, a, -, rfl⟩ := mem_cl.1 hr; exact h4 i a) (fun t => O.cl_nodup t) hreal ?_ m 0 (by rwa [h0])
  · rwa [h0] at main
  · intro t ht
    set D := {r | ∃ t' < t, r ∈ cl rw f good t'} with hD
    have sub : ∀ i, (f i).val = t → st G' D ⊆ Y G rw {k | f k < f i} \ X := by
      rintro i rfl l (⟨a1, a2⟩ | ⟨r, ⟨t', a1, a2⟩, a3⟩)
      · refine ⟨.inl ⟨h1 a1, ?_⟩, h2 l a1⟩
        rintro _ ⟨j, hj, rfl⟩ hl
        by_cases hjg : j ∈ good
        · exact a2 _ ⟨_, hj, mem_cl.2 ⟨j, hjg, rfl, rfl⟩⟩ hl
        · exact h3 j hjg l hl a1
      · obtain ⟨j, b1, rfl, rfl⟩ := mem_cl.1 a2
        exact ⟨.inr ⟨_, ⟨j, a1, rfl⟩, a3⟩, (hg.cut j b1).2 l a3⟩
    constructor
    · intro r hr
      obtain ⟨i, hi, hfi, rfl⟩ := mem_cl.1 hr
      refine works_apart ht (fun v hv => .inl ⟨h4 i hi (cut_mem hv), ?_⟩) (O.nd i)
        ((hg.own i hi).imp fun h h' => h (h'.mono (sub i hfi)))
      rintro r' ⟨t', a1, a2⟩ ⟨v', a3, a4⟩
      obtain ⟨j, -, a5, rfl⟩ := mem_cl.1 a2
      obtain rfl := O.once i j v hv v' a3 a4
      omega
    · classical
      unfold cl
      rw [List.pairwise_map, List.pairwise_filter]
      refine (nodup_toList _).imp ?_
      intro i j hij hi hj hm
      simp only [decide_eq_true_eq] at hi hj
      obtain ⟨v, hv, v', hv', hs⟩ := hm
      exact hg.apart i hi.1 j (Ne.symm hij) (Fin.ext (hj.2.trans hi.2.symm)) ⟨v, hv, v', hv', hs.mono (sub i hi.2)⟩

/-- the rows in `good` make almost as many contacts as cuts -/
theorem RS.contact_card [Finite α] (good : Set ι) :
    {l | ∃ i ∈ good, l ∈ cuts (rw i)}.ncard ≤ {l | ∃ i ∈ good, l ∈ contacts (rw i)}.ncard + good.ncard := by
  classical
  have hM := Matching.of_real O.real
  set A1 : Links α := {l | ∃ i ∈ good, ∃ v r₁, rw i = v :: r₁ ∧ l = Pancake.FT.cut v}
  set A2 : Links α := {l | ∃ i ∈ good, ∃ U u v V, rw i = U ++ u :: v :: V ∧ l = Pancake.FT.cut v}
  have h1 : {l | ∃ i ∈ good, l ∈ cuts (rw i)} ⊆ A2 ∪ A1 := by
    rintro _ ⟨i, hi, v, hv, rfl⟩
    obtain ⟨U, V, h⟩ := List.append_of_mem hv
    rcases List.eq_nil_or_concat U with rfl | ⟨U, u, rfl⟩
    · exact .inr ⟨i, hi, v, V, h, rfl⟩
    · exact .inl ⟨i, hi, U, u, v, V, by rw [h]; simp, rfl⟩
  have h2 : A1.ncard ≤ good.ncard := by
    refine card_rel (Set.toFinite _) (fun l i => ∃ v r₁, rw i = v :: r₁ ∧ l = Pancake.FT.cut v) ?_ ?_
    · rintro l ⟨i, hi, h⟩; exact ⟨i, hi, h⟩
    · rintro l l' i - - ⟨v, r₁, h, rfl⟩ ⟨v', r₂, h', rfl⟩
      rw [(List.cons.inj (h.symm.trans h')).1]
  have h3 : A2.ncard ≤ {l | ∃ i ∈ good, l ∈ contacts (rw i)}.ncard := by
    refine card_rel (Set.toFinite _) (fun l m => ∃ i, ∃ v ∈ rw i, ∃ j, ∃ u ∈ rw j,
      l = Pancake.FT.cut v ∧ m = s(u.2, v.1)) ?_ ?_
    · rintro _ ⟨i, hi, U, u, v, V, h, rfl⟩
      refine ⟨s(u.2, v.1), ⟨i, hi, ?_⟩, i, v, by rw [h]; simp, i, u, by rw [h]; simp, rfl, rfl⟩
      rw [h]
      have key : ∀ U : List (Visit α), s(u.2, v.1) ∈ contacts (U ++ u :: v :: V) := by
        intro U
        induction U with
        | nil => exact List.mem_cons_self
        | cons w U ih =>
          cases U with
          | nil => exact List.mem_cons_of_mem _ ih
          | cons w' U => exact List.mem_cons_of_mem _ ih
      exact key U
    · rintro l l' m - - ⟨i, v, hv, j, u, hu, rfl, rfl⟩ ⟨i', v', hv', j', u', hu', rfl, h⟩
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h4, h5⟩
      · exact cut_eq_of_end hM (O.sub i v hv) (O.sub i' v' hv') (.inl rfl) (.inl h)
      · exfalso
        have h6 : Pancake.FT.cut u = Pancake.FT.cut v' := cut_eq_of_end hM (O.sub j u hu) (O.sub i' v' hv') (.inr rfl) (.inl h4)
        obtain rfl := O.once j i' u hu v' hv' h6
        have h7 : u = v' := List.inj_on_of_nodup_map (O.nd j) hu hv' h6
        have h8 := cut_ne O.real (O.sub j u hu)
        subst h7
        exact h8 (by rw [h4])
  calc _ ≤ (A2 ∪ A1).ncard := Set.ncard_le_ncard h1 (Set.toFinite _)
    _ ≤ A2.ncard + A1.ncard := Set.ncard_union_le _ _
    _ ≤ _ := add_le_add h3 h2

omit O in
theorem few_rows [Finite α] (bad : Set ι) (g : ι → List (Sym2 (End α))) (hg : ∀ i, (g i).length ≤ B) :
    {l | ∃ i ∈ bad, l ∈ g i}.ncard ≤ bad.ncard * B := by
  classical
  have h1 : {l | ∃ i ∈ bad, l ∈ g i} ⊆
      ((bad.toFinite.toFinset.biUnion fun i => (g i).toFinset : Finset _) : Set (Sym2 (End α))) := by
    rintro l ⟨i, hi, hl⟩
    simp only [coe_biUnion, Set.mem_iUnion]
    exact ⟨i, by simpa using hi, by simpa using hl⟩
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card bad]
  exact card_biUnion_le_card_mul _ _ _ fun i _ => (List.toFinset_card_le _).trans (hg i)

theorem RS.count [Fintype α] {P : Stack α} (hP : Full P) (hG : G ⊆ links P) : Fintype.card ι ≤ Fintype.card α := by
  refine le_trans ?_ (links_card hP)
  have := card_rel (A := (Set.univ : Set ι)) (B := links P) (Set.toFinite _)
    (fun i l => ∃ v ∈ rw i, l = Pancake.FT.cut v) (fun i _ => by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (O.ne i)
      exact ⟨_, hG (O.sub i v hv), v, hv, rfl⟩) (by
      rintro i j l - - ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
      exact O.once i j v hv v' hv' h)
  simpa [Set.ncard_univ] using this

end

end Pancake.FT.Scat
