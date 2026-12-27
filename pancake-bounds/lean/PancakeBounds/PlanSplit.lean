import Mathlib.Tactic
/-!
# Chopping a functional graph

Towards Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200), Section 4.3. `chop`: if every point has at most one arrow out and
at most `d` arrows in, then deleting few arrows leaves only small components.
-/

namespace Pancake.FT
open Relation Finset

/-- `b` is reached from `a` by following `g` -/
abbrev Leads {ι : Type} (g : ι → Option ι) : ι → ι → Prop := ReflTransGen fun a b => g a = some b

/-- `v` lies on a cycle of `g` -/
def Cyclic {ι : Type} (g : ι → Option ι) (v : ι) : Prop := ∃ p, g p = some v ∧ Leads g v p

section
variable {ι : Type} {g : ι → Option ι}

/-- everything reached from a cycle lies on that cycle -/
theorem Cyclic.back {u v : ι} (hu : Cyclic g u) (h : Leads g u v) : Leads g v u := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    rcases ih.cases_head with rfl | ⟨c', h1, h2⟩
    · obtain ⟨p, hp, h⟩ := hu
      rcases h.cases_head with rfl | ⟨c', h1, h2⟩
      · rw [hbc, Option.some_inj] at hp; rw [hp]
      · rw [hbc, Option.some_inj] at h1; subst h1; exact h2.tail hp
    · rw [hbc, Option.some_inj] at h1; subst h1; exact h2

theorem Cyclic.arrow {u v : ι} (hu : Cyclic g u) (h : Leads g u v) : ∃ c, g v = some c := by
  rcases (hu.back h).cases_head with rfl | ⟨c, h1, _⟩
  · obtain ⟨p, hp, h⟩ := hu
    rcases h.cases_head with rfl | ⟨c, h1, _⟩
    exacts [⟨_, hp⟩, ⟨_, h1⟩]
  · exact ⟨_, h1⟩

/-- two cycles reached from the same point are equal -/
theorem Cyclic.same {u v x : ι} (hu : Cyclic g u) (hv : Cyclic g v) (h : Leads g x u)
    (h' : Leads g x v) : Leads g u v ∧ Leads g v u := by
  have ht : Relator.RightUnique fun a b => g a = some b :=
    fun a b c h1 h2 => Option.some_inj.1 (h1.symm.trans h2)
  rcases ReflTransGen.total_of_right_unique ht h h' with h | h
  exacts [⟨h, hu.back h⟩, ⟨hv.back h, h⟩]
end

open Classical in
/-- If no point with `s` ancestors lies on a cycle, one deleted arrow per `s` points is enough. The
set `N` of the points that are left is closed under `g`. -/
theorem chop_acyclic (d s : ℕ) {ι : Type} [Fintype ι] (g : ι → Option ι)
    (hd : ∀ v, (univ.filter fun u => g u = some v).card ≤ d)
    (hc : ∀ v, s ≤ (univ.filter fun u => Leads g u v).card → ¬ Cyclic g v) (N : Finset ι) :
    (∀ u ∈ N, ∀ w, g u = some w → w ∈ N) →
    ∃ (X : Finset ι) (lab : ι → ι), s * X.card ≤ N.card ∧
      (∀ u ∈ N, u ∉ X → ∀ w, g u = some w → lab u = lab w) ∧ (∀ u ∈ N, lab u ∈ N) ∧
      ∀ a, (N.filter fun u => lab u = a).card ≤ (d + 1) * s + 1 := by
  induction N using Finset.strongInduction with
  | H N ih =>
  intro hN
  -- the ancestors of `v` in `N` become one class
  have step : ∀ v ∈ N, ∀ Y : Finset ι, s * Y.card ≤ (N.filter (Leads g · v)).card →
      (N.filter (Leads g · v)).card ≤ (d + 1) * s + 1 →
      (∀ u ∈ N, Leads g u v → u ∉ Y → ∀ w, g u = some w → Leads g w v) →
      ∃ (X : Finset ι) (lab : ι → ι), s * X.card ≤ N.card ∧
        (∀ u ∈ N, u ∉ X → ∀ w, g u = some w → lab u = lab w) ∧ (∀ u ∈ N, lab u ∈ N) ∧
        ∀ a, (N.filter fun u => lab u = a).card ≤ (d + 1) * s + 1 := by
    intro v hv Y hY hA hs
    set A := N.filter (Leads g · v) with hAd
    have hAN : A ⊆ N := filter_subset _ _
    have hvA : v ∈ A := mem_filter.2 ⟨hv, .refl⟩
    obtain ⟨X, lab, h1, h2, h3, h4⟩ := ih (N \ A) (sdiff_ssubset hAN ⟨v, hvA⟩) (by
      intro u hu w hw
      rw [mem_sdiff] at hu ⊢
      exact ⟨hN u hu.1 w hw, fun h => hu.2 (mem_filter.2 ⟨hu.1, .head hw (mem_filter.1 h).2⟩)⟩)
    refine ⟨X ∪ Y, fun u => if u ∈ A then v else lab u, ?_, ?_, ?_, fun a => ?_⟩
    · have e := card_sdiff_add_card_eq_card hAN
      have := Nat.mul_le_mul_left s (card_union_le X Y)
      rw [Nat.mul_add] at this
      omega
    · intro u hu hX w hw
      rw [mem_union, not_or] at hX
      by_cases huA : u ∈ A
      · have : w ∈ A := mem_filter.2 ⟨hN u hu w hw, hs u hu (mem_filter.1 huA).2 hX.2 w hw⟩
        simp [huA, this]
      · have : w ∉ A := fun h => huA (mem_filter.2 ⟨hu, .head hw (mem_filter.1 h).2⟩)
        simp only [huA, this, ite_false]
        exact h2 u (mem_sdiff.2 ⟨hu, huA⟩) hX.1 w hw
    · intro u hu
      by_cases huA : u ∈ A
      · simpa [huA] using hv
      · simpa [huA] using (mem_sdiff.1 (h3 u (mem_sdiff.2 ⟨hu, huA⟩))).1
    · by_cases ha : a = v
      · refine (card_le_card fun u hu => ?_).trans hA
        obtain ⟨hu, e⟩ := mem_filter.1 hu
        by_contra huA
        simp only [huA, ite_false] at e
        have := h3 u (mem_sdiff.2 ⟨hu, huA⟩)
        rw [e, ha] at this
        exact (mem_sdiff.1 this).2 hvA
      · refine (card_le_card fun u hu => ?_).trans (h4 a)
        obtain ⟨hu, e⟩ := mem_filter.1 hu
        by_cases huA : u ∈ A
        · simp only [huA, ite_true] at e; exact absurd e.symm ha
        · simp only [huA, ite_false] at e
          exact mem_filter.2 ⟨mem_sdiff.2 ⟨hu, huA⟩, e⟩
  rcases N.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, id, by simp, by simp, by simp, by simp⟩
  by_cases hbig : ∃ v ∈ N, s ≤ (N.filter (Leads g · v)).card
  · -- a smallest large set of ancestors
    obtain ⟨v, hv, hmin⟩ := exists_min_image (N.filter fun v => s ≤ (N.filter (Leads g · v)).card)
      (fun v => (N.filter (Leads g · v)).card) (by simpa [Finset.Nonempty] using hbig)
    obtain ⟨hvN, hvs⟩ := mem_filter.1 hv
    have hcyc := hc v (hvs.trans (card_le_card (filter_subset_filter _ (subset_univ _))))
    refine step v hvN {v} (by simpa using hvs) ?_ ?_
    · have hsub : N.filter (Leads g · v) ⊆ insert v
          ((N.filter fun c => g c = some v).biUnion fun c => N.filter (Leads g · c)) := by
        intro u hu
        obtain ⟨hu, h⟩ := mem_filter.1 hu
        rcases h.cases_tail with rfl | ⟨c, h1, h2⟩
        · exact mem_insert_self _ _
        · have hcN : c ∈ N := by
            clear h h2
            induction h1 with
            | refl => exact hu
            | tail _ h ih => exact hN _ ih _ h
          exact mem_insert_of_mem (mem_biUnion.2 ⟨c, mem_filter.2 ⟨hcN, h2⟩, mem_filter.2 ⟨hu, h1⟩⟩)
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ ?_))
      refine (card_biUnion_le_card_mul _ _ s fun c hcv => ?_).trans ?_
      · obtain ⟨hcN, hcv⟩ := mem_filter.1 hcv
        by_contra hlt
        have h1 := hmin c (mem_filter.2 ⟨hcN, by omega⟩)
        have h2 : N.filter (Leads g · c) ⊆ N.filter (Leads g · v) := fun u hu =>
          mem_filter.2 ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2.tail hcv⟩
        have h3 := eq_of_subset_of_card_le h2 h1
        have h4 : v ∈ N.filter (Leads g · c) := by rw [h3]; exact mem_filter.2 ⟨hvN, .refl⟩
        exact hcyc ⟨c, hcv, (mem_filter.1 h4).2⟩
      · exact Nat.mul_le_mul_right s (((card_le_card
          (filter_subset_filter _ (subset_univ _))).trans (hd v)).trans (Nat.le_succ d))
    · intro u _ h huv w hw
      rcases h.cases_head with rfl | ⟨c, h1, h2⟩
      · simp at huv
      · rw [hw, Option.some_inj] at h1; rwa [h1]
  · -- a largest set of ancestors is a whole component
    push Not at hbig
    obtain ⟨v, hvN, hmax⟩ := exists_max_image N (fun v => (N.filter (Leads g · v)).card) hne
    refine step v hvN ∅ (by simp) ?_ ?_
    · have := hbig v hvN
      have : 1 * s ≤ (d + 1) * s := Nat.mul_le_mul_right s (by omega)
      omega
    · intro u hu h _ w hw
      rcases h.cases_head with rfl | ⟨c, h1, h2⟩
      · have hwN := hN u hu w hw
        have h3 := eq_of_subset_of_card_le (s := N.filter (Leads g · u)) (t := N.filter (Leads g · w))
          (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.tail hw⟩) (hmax w hwN)
        have h4 : w ∈ N.filter (Leads g · u) := by rw [h3]; exact mem_filter.2 ⟨hwN, .refl⟩
        exact (mem_filter.1 h4).2
      · rw [hw, Option.some_inj] at h1; rwa [h1]

open Classical in
/-- Deleting one arrow per `s` points destroys all cycles in components of size at least `s`. -/
theorem open_cycles (s : ℕ) {ι : Type} [Fintype ι] (g : ι → Option ι) :
    ∃ (R : Finset ι) (g' : ι → Option ι), s * R.card ≤ Fintype.card ι ∧
      (∀ u w, g' u = some w → g u = some w) ∧ (∀ u, u ∉ R → g' u = g u) ∧
      ∀ v, s ≤ (univ.filter fun u => Leads g' u v).card → ¬ Cyclic g' v := by
  let C : Set ι := {v | s ≤ (univ.filter (Leads g · v)).card ∧ Cyclic g v}
  obtain ⟨R', hR, hb⟩ := Set.exists_subset_bijOn C fun v => univ.filter (Leads g · v)
  let R : Finset ι := univ.filter (· ∈ R')
  have hmem : ∀ u, u ∈ R ↔ u ∈ R' := fun u => by simp [R]
  let g' : ι → Option ι := fun u => if u ∈ R then none else g u
  have harr : ∀ {a b}, g' a = some b → a ∉ R ∧ g a = some b := by
    intro a b h
    by_cases ha : a ∈ R
    · simp [g', ha] at h
    · exact ⟨ha, by simpa [g', ha] using h⟩
  refine ⟨R, g', ?_, fun u w h => (harr h).2, fun u hu => by simp [g', hu], fun v hv hcy => ?_⟩
  · have hdis : (R : Set ι).PairwiseDisjoint fun v => univ.filter (Leads g · v) := by
      intro u hu v hv hne
      have hu := (hmem u).1 hu
      have hv := (hmem v).1 hv
      refine disjoint_left.2 fun x hx hx' => hne (hb.injOn hu hv ?_)
      obtain ⟨h1, h2⟩ := (hR hu).2.same (hR hv).2 (mem_filter.1 hx).2 (mem_filter.1 hx').2
      ext y
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans h1, fun h => h.trans h2⟩
    calc s * R.card = R.card • s := by rw [smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ v ∈ R, (univ.filter (Leads g · v)).card :=
        card_nsmul_le_sum _ _ _ fun v hv => (hR ((hmem v).1 hv)).1
      _ = (R.biUnion fun v => univ.filter (Leads g · v)).card := (card_biUnion hdis).symm
      _ ≤ _ := card_le_univ _
  · have hmono : ∀ {a b}, Leads g' a b → Leads g a b := 
      fun h => ReflTransGen.mono (fun _ _ h => (harr h).2) _ _ h
    have hvC : v ∈ C := by
      refine ⟨hv.trans (card_le_card fun u hu => ?_), ?_⟩
      · exact mem_filter.2 ⟨mem_univ _, hmono (mem_filter.1 hu).2⟩
      · obtain ⟨p, h1, h2⟩ := hcy
        exact ⟨p, (harr h1).2, hmono h2⟩
    obtain ⟨u, hu, e⟩ := hb.surjOn ⟨v, hvC, rfl⟩
    have hvu : Leads g v u := by
      have : v ∈ univ.filter (Leads g · u) := by
        rw [show univ.filter (Leads g · u) = univ.filter (Leads g · v) from e]
        exact mem_filter.2 ⟨mem_univ _, .refl⟩
      exact (mem_filter.1 this).2
    have hvu' : Leads g' v u := by
      clear e hu
      induction hvu with
      | refl => exact .refl
      | @tail b c _ hbc ih =>
        obtain ⟨c', h⟩ := hcy.arrow ih
        have := (harr h).2
        rw [hbc, Option.some_inj] at this
        exact ih.tail (this ▸ h)
    obtain ⟨c, h⟩ := hcy.arrow hvu'
    exact (harr h).1 ((hmem u).2 hu)

/-- **Chopping a functional graph.** By deleting few arrows, all components become small. -/
theorem chop (d s : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Option ι)
    (hd : ∀ v, (Finset.univ.filter fun u => g u = some v).card ≤ d) :
    ∃ (X : Finset ι) (lab : ι → ι), s * X.card ≤ 2 * Fintype.card ι ∧
      (∀ u, u ∉ X → ∀ w, g u = some w → lab u = lab w) ∧
      ∀ a, (Finset.univ.filter fun u => lab u = a).card ≤ (d + 1) * s + 1 := by
  classical
  obtain ⟨R, g', h1, hsub, heq, h2⟩ := open_cycles s g
  obtain ⟨X, lab, h3, h4, -, h5⟩ := chop_acyclic d s g'
    (fun v => by
      refine (card_le_card fun u hu => ?_).trans (hd v)
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact hsub u v hu)
    h2 univ (fun _ _ _ _ => mem_univ _)
  refine ⟨X ∪ R, lab, ?_, fun u hu w hw => ?_, fun a => by convert h5 a⟩
  · have := Nat.mul_le_mul_left s (card_union_le X R)
    rw [Nat.mul_add] at this
    rw [card_univ] at h3
    omega
  · rw [mem_union, not_or] at hu
    exact h4 u (mem_univ _) hu.1 w (by rwa [heq u hu.2])
end Pancake.FT
