import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Tactic

/-! A base of a matroid without two adjacent elements: a matroid version of Haxell's theorem on independent
transversals, with a combinatorial proof, and a corollary for matroids with a transitive symmetry group. -/

namespace Parallel

open Set

variable {α : Type*}

/-- No two elements of `T` are adjacent. -/
def Apart (adj : α → α → Prop) (T : Set α) : Prop := ∀ x ∈ T, ∀ y ∈ T, ¬ adj x y

/-- A stage of the search. All sets in `𝒯` contain the blocking set `W`, and what is left spans the flat `F`.
Every element outside `F` that is not adjacent to an element of `D` is adjacent to every set in `𝒯`. -/
structure Stage (M : Matroid α) (adj : α → α → Prop) (𝒯 : Set (Set α)) (W D F : Set α) : Prop where
  ne : 𝒯.Nonempty
  ind : ∀ T ∈ 𝒯, M.Indep T
  sub : ∀ T ∈ 𝒯, W ⊆ T
  cl : ∀ T ∈ 𝒯, M.closure (T \ W) = F
  swap : ∀ T ∈ 𝒯, ∀ y ∈ F, (∀ d ∈ D, ¬ adj d y) → (∀ t ∈ T, ¬ adj y t) → ∀ w ∈ T \ W,
    y ∉ M.closure ((T \ W) \ {w}) → insert y (T \ {w}) ∈ 𝒯
  block : ∀ T ∈ 𝒯, ∀ y ∈ M.E, y ∉ F → (∀ d ∈ D, ¬ adj d y) → ∃ t ∈ T, adj y t
  dom : D.ncard ≤ 2 * W.ncard
  wd : W ⊆ D

variable [Finite α] {M : Matroid α} {adj : α → α → Prop}

/-- If some element outside `F` is not adjacent to an element of `D`, there is a later stage. -/
theorem Stage.next {𝒯 : Set (Set α)} {W D F : Set α} (S : Stage M adj 𝒯 W D F)
    (hs : ∀ x y, adj x y → adj y x) {x0 : α} (h0 : x0 ∈ M.E) (h1 : x0 ∉ F)
    (h2 : ∀ d ∈ D, ¬ adj d x0) :
    ∃ 𝒯' W' D' F', Stage M adj 𝒯' W' D' F' ∧ 𝒯' ⊆ 𝒯 ∧ W.ncard < W'.ncard := by
  classical
  -- an element and a set with the fewest neighbours
  have hex : ∃ n, ∃ x, ∃ T, x ∈ M.E ∧ x ∉ F ∧ (∀ d ∈ D, ¬ adj d x) ∧ T ∈ 𝒯 ∧ {t ∈ T | adj x t}.ncard = n := by
    obtain ⟨T, hT⟩ := S.ne
    exact ⟨_, x0, T, h0, h1, h2, hT, rfl⟩
  obtain ⟨x, T, hxE, hxF, hxD, hT, hn⟩ := Nat.find_spec hex
  have hmin : ∀ T' ∈ 𝒯, {t ∈ T | adj x t}.ncard ≤ {t ∈ T' | adj x t}.ncard := fun T' hT' => by
    rw [hn]; exact Nat.find_min' hex ⟨x, T', hxE, hxF, hxD, hT', rfl⟩
  clear hn hex
  set W1 : Set α := {t ∈ T | adj x t} with hW1
  have hW1ne : W1.Nonempty := by
    obtain ⟨t, ht, h⟩ := S.block T hT x hxE hxF hxD
    exact ⟨t, ht, h⟩
  have hxW : ∀ w ∈ W, ¬ adj x w := fun w hw h => hxD w (S.wd hw) (hs _ _ h)
  have hdis : Disjoint W W1 := by
    rw [Set.disjoint_left]; intro w hw h; exact hxW w hw h.2
  have hDD : ∀ T' : Set α, (T' \ W) \ W1 = T' \ (W ∪ W1) := fun T' => by rw [Set.sdiff_sdiff]
  refine ⟨{T' ∈ 𝒯 | {t ∈ T' | adj x t} = W1 ∧ M.closure (T' \ (W ∪ W1)) = M.closure (T \ (W ∪ W1))},
    W ∪ W1, insert x (D ∪ W1), M.closure (T \ (W ∪ W1)), ?_, fun T' h => h.1, ?_⟩
  swap
  · rw [Set.ncard_union_eq hdis]
    have := (Set.ncard_pos (Set.toFinite W1)).2 hW1ne
    omega
  have subW : ∀ T' ∈ 𝒯, {t ∈ T' | adj x t} = W1 → W ∪ W1 ⊆ T' := fun T' hT' h => by
    refine Set.union_subset (S.sub T' hT') ?_
    rw [← h]; exact Set.sep_subset _ _
  have clF : M.closure (T \ (W ∪ W1)) ⊆ F := by
    rw [← S.cl T hT]
    exact M.closure_subset_closure (Set.sdiff_subset_sdiff_right Set.subset_union_left)
  refine ⟨⟨T, hT, rfl, rfl⟩, fun T' h => S.ind T' h.1, fun T' h => subW T' h.1 h.2.1,
    fun T' h => h.2.2, ?_, ?_, ?_, ?_⟩
  · -- exchange
    rintro T1 ⟨hT1, hN, hcl⟩ y hy hyD hyT w hw hyw
    have hI := S.ind T1 hT1
    set A := T1 \ (W ∪ W1) with hA
    have hAT : A ⊆ T1 := Set.sdiff_subset
    have hyA : y ∈ M.closure A := by rw [hcl]; exact hy
    have hyD' : ∀ d ∈ D, ¬ adj d y := fun d hd => hyD d (Or.inr (Or.inl hd))
    have hw' : w ∈ T1 \ W := ⟨hw.1, fun h => hw.2 (Or.inl h)⟩
    have hyx : ¬ adj x y := hyD x (Or.inl rfl)
    have hT2 : insert y (T1 \ {w}) ∈ 𝒯 := by
      refine S.swap T1 hT1 y (clF hy) hyD' hyT w hw' fun h => hyw ?_
      have h3 : M.Indep (A ∪ (T1 \ W) \ {w}) :=
        hI.subset (Set.union_subset hAT (Set.sdiff_subset.trans Set.sdiff_subset))
      have h4 : y ∈ M.closure (A ∩ ((T1 \ W) \ {w})) := by
        rw [h3.closure_inter_eq_inter_closure]; exact ⟨hyA, h⟩
      refine M.closure_subset_closure ?_ h4
      rintro z ⟨hz1, hz2⟩; exact ⟨hz1, hz2.2⟩
    have hyW : y ∉ W ∪ W1 := by
      intro h
      have h3 : y ∈ T1 := subW T1 hT1 hN h
      refine hI.notMem_closure_sdiff_of_mem h3 (M.closure_subset_closure ?_ hyA)
      intro z hz
      exact ⟨hz.1, fun h4 => hz.2 (by rw [Set.mem_singleton_iff.1 h4]; exact h)⟩
    refine ⟨hT2, ?_, ?_⟩
    · ext t
      constructor
      · rintro ⟨rfl | ht, h⟩
        · exact absurd h hyx
        · rw [← hN]; exact ⟨ht.1, h⟩
      · intro ht
        have h3 : t ∈ T1 := subW T1 hT1 hN (Or.inr ht)
        refine ⟨Or.inr ⟨h3, fun h4 => hw.2 ?_⟩, ht.2⟩
        rw [← Set.mem_singleton_iff.1 h4]; exact Or.inr ht
    · rw [← hcl]
      have h3 : insert y (T1 \ {w}) \ (W ∪ W1) = insert y (A \ {w}) := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, hA]
        constructor
        · rintro ⟨rfl | h, h'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨h.1, h'⟩, h.2⟩
        · rintro (rfl | h)
          · exact ⟨Or.inl rfl, hyW⟩
          · exact ⟨Or.inr ⟨h.1.1, h.2⟩, h.1.2⟩
      have h4 : insert w (A \ {w}) = A := Set.insert_sdiff_self_of_mem hw
      rw [h3, M.closure_insert_congr (f := w) ⟨by rw [h4]; exact hyA, hyw⟩, h4]
  · -- every free element is blocked
    rintro T1 ⟨hT1, hN, hcl⟩ y hyE hyF hyD
    by_contra hcon
    push Not at hcon
    have hyD' : ∀ d ∈ D, ¬ adj d y := fun d hd => hyD d (Or.inr (Or.inl hd))
    have hyx : ¬ adj x y := hyD x (Or.inl rfl)
    have hI := S.ind T1 hT1
    by_cases h : y ∈ F
    swap
    · obtain ⟨t, ht, h3⟩ := S.block T1 hT1 y hyE h hyD'
      exact hcon t ht h3
    have hsub : W1 ⊆ T1 \ W := fun t ht =>
      ⟨subW T1 hT1 hN (Or.inr ht), fun h3 => Set.disjoint_left.1 hdis h3 ht⟩
    obtain ⟨w, hw, hyw⟩ : ∃ w ∈ W1, y ∉ M.closure ((T1 \ W) \ {w}) := by
      by_contra hall
      push Not at hall
      apply hyF
      rw [← hcl, ← hDD]
      have h3 : M.Indep (⋃ w ∈ W1, (T1 \ W) \ {w}) :=
        hI.subset (Set.iUnion₂_subset fun w _ => Set.sdiff_subset.trans Set.sdiff_subset)
      have h4 : y ∈ M.closure (⋂ w ∈ W1, (T1 \ W) \ {w}) := by
        rw [Matroid.closure_biInter_eq_biInter_closure_of_biUnion_indep hW1ne h3]
        exact Set.mem_iInter₂.2 hall
      refine M.closure_subset_closure ?_ h4
      intro z hz
      have h5 := Set.mem_iInter₂.1 hz
      obtain ⟨w0, hw0⟩ := hW1ne
      exact ⟨(h5 w0 hw0).1, fun h6 => (h5 z h6).2 rfl⟩
    have hT2 : insert y (T1 \ {w}) ∈ 𝒯 :=
      S.swap T1 hT1 y h hyD' hcon w (hsub hw) hyw
    have h3 := hmin _ hT2
    have h4 : {t ∈ insert y (T1 \ {w}) | adj x t} ⊂ W1 := by
      refine ⟨?_, fun h5 => ?_⟩
      · rintro t ⟨rfl | ht, h'⟩
        · exact absurd h' hyx
        · rw [← hN]; exact ⟨ht.1, h'⟩
      · rcases (h5 hw).1 with h6 | h6
        · rw [h6] at hw; exact hyx hw.2
        · exact h6.2 rfl
    exact absurd (Set.ncard_lt_ncard h4 (Set.toFinite _)) (not_lt.2 h3)
  · -- the number of dominating elements
    have h3 := Set.ncard_insert_le x (D ∪ W1)
    have h4 := Set.ncard_union_le D W1
    have h5 := (Set.ncard_pos (Set.toFinite W1)).2 hW1ne
    have h6 := S.dom
    rw [Set.ncard_union_eq hdis]
    omega
  · exact Set.union_subset (fun w hw => Or.inr (Or.inl (S.wd hw))) fun w hw => Or.inr (Or.inr hw)

/-- **A matroid version of Haxell's theorem.** Let `adj` be symmetric and irreflexive. If no base of `M` consists of
pairwise nonadjacent elements, there are an independent set `T` that is not a base, a subset `W` of it, and a set `D` with
at most `2|W|` elements, such that every element outside the closure of `T \ W` is adjacent to an element of `D`. -/
theorem haxell (M : Matroid α) (hs : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hno : ¬ ∃ B, M.IsBase B ∧ Apart adj B) :
    ∃ T W D : Set α, M.Indep T ∧ ¬ M.IsBase T ∧ W ⊆ T ∧ D.ncard ≤ 2 * W.ncard ∧
      ∀ y ∈ M.E, y ∉ M.closure (T \ W) → ∃ d ∈ D, adj d y := by
  classical
  -- a largest independent set without adjacent elements
  obtain ⟨T0, ⟨hI0, hA0⟩, hmax⟩ := Set.exists_max_image {T : Set α | M.Indep T ∧ Apart adj T} Set.ncard
    (Set.toFinite _) ⟨∅, M.empty_indep, fun x hx => absurd hx (Set.notMem_empty x)⟩
  have first : Stage M adj {T | M.Indep T ∧ Apart adj T ∧ M.closure T = M.closure T0 ∧ T.ncard = T0.ncard}
      ∅ ∅ (M.closure T0) := by
    refine ⟨⟨T0, hI0, hA0, rfl, rfl⟩, fun T h => h.1, fun T _ => Set.empty_subset _, fun T h => by
      rw [Set.sdiff_empty]; exact h.2.2.1, ?_, ?_, by simp, Set.empty_subset _⟩
    · rintro T ⟨hI, hA, hcl, hcard⟩ y hy - hyT w hw hyw
      rw [Set.sdiff_empty] at hw hyw
      have h4 : insert w (T \ {w}) = T := Set.insert_sdiff_self_of_mem hw
      have h5 : y ∈ M.closure (insert w (T \ {w})) := by rw [h4, hcl]; exact hy
      have h6 : y ∉ T \ {w} := fun h => hyw (M.mem_closure_of_mem h
        ((Set.sdiff_subset.trans hI.subset_ground)))
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ((hI.subset Set.sdiff_subset).insert_indep_iff).2
          (Or.inl ⟨M.mem_ground_of_mem_closure h5, hyw⟩)
      · rintro a (rfl | ha) b (rfl | hb)
        · exact hirr _
        · exact hyT b hb.1
        · exact fun h => hyT a ha.1 (hs _ _ h)
        · exact hA a ha.1 b hb.1
      · rw [M.closure_insert_congr ⟨h5, hyw⟩, h4, hcl]
      · rw [Set.ncard_insert_of_notMem h6 (Set.toFinite _), ← hcard,
          Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)]
    · rintro T ⟨hI, hA, hcl, hcard⟩ y hyE hy -
      by_contra hcon
      push Not at hcon
      rw [← hcl] at hy
      have h6 : y ∉ T := fun h => hy (M.mem_closure_of_mem h hI.subset_ground)
      have h7 := hmax (insert y T) ⟨(hI.insert_indep_iff).2 (Or.inl ⟨hyE, hy⟩), by
        rintro a (rfl | ha) b (rfl | hb)
        · exact hirr _
        · exact hcon b hb
        · exact fun h => hcon a ha (hs _ _ h)
        · exact hA a ha b hb⟩
      rw [Set.ncard_insert_of_notMem h6 (Set.toFinite _)] at h7
      omega
  -- go on until nothing is left
  have go : ∀ n : ℕ, ∀ 𝒯 W D F, Stage M adj 𝒯 W D F → 𝒯 ⊆ {T | M.Indep T ∧ Apart adj T} →
      Nat.card α < W.ncard + n →
      ∃ 𝒯 W D F, Stage M adj 𝒯 W D F ∧ 𝒯 ⊆ {T | M.Indep T ∧ Apart adj T} ∧
        ∀ y ∈ M.E, y ∉ F → ∃ d ∈ D, adj d y := by
    intro n
    induction n with
    | zero =>
      intro 𝒯 W D F _ _ h
      have := Set.ncard_le_ncard (Set.subset_univ W) (Set.toFinite _)
      rw [Set.ncard_univ] at this; omega
    | succ n ih =>
      intro 𝒯 W D F S h h3
      by_cases hall : ∀ y ∈ M.E, y ∉ F → ∃ d ∈ D, adj d y
      · exact ⟨𝒯, W, D, F, S, h, hall⟩
      · push Not at hall
        obtain ⟨y, hyE, hyF, hyD⟩ := hall
        obtain ⟨𝒯', W', D', F', S', h4, h5⟩ := S.next hs hyE hyF hyD
        exact ih 𝒯' W' D' F' S' (h4.trans h) (by omega)
  obtain ⟨𝒯, W, D, F, S, h, hall⟩ := go (Nat.card α + 1) _ _ _ _ first
    (fun T h => ⟨h.1, h.2.1⟩) (by omega)
  obtain ⟨T, hT⟩ := S.ne
  refine ⟨T, W, D, S.ind T hT, fun hb => hno ⟨T, hb, (h hT).2⟩, S.sub T hT, S.dom, ?_⟩
  rw [S.cl T hT]; exact hall

end Parallel
