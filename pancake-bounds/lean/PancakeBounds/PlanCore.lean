import PancakeBounds.PlanCore4

/-!
# The rows without trees

`core_rows`: rows for the roots and the cycles of the target plan. First come single cuts: all cuts of the roots, and the
outer cut of the left vertex of every *merged* pair, that is a facing pair `x_i`, `x_j` where `x_{i+1}` is no tree
vertex. Then come all cycles that are not merged pairs, and last the merged pairs from left to right.
-/

namespace Pancake.FT
open Pancake.Rows

namespace TargetData
variable {t K : ℕ} {d : TargetData t K}

theorem Cyc.tg {i : Fin t} (h : d.Cyc i) : d.tg i ≠ none := by
  obtain ⟨j, ⟨τ, h1, -⟩, -⟩ := Relation.TransGen.head'_iff.1 h
  rw [h1]; simp
theorem Cyc.nx {i : Fin t} (h : d.Cyc i) : d.Cyc (d.nx i) := by
  obtain ⟨j, ⟨τ, h1, h2⟩, h3⟩ := Relation.TransGen.head'_iff.1 h
  rw [nx_eq h1, h2]
  exact .tail' h3 ⟨τ, h1, h2⟩
theorem Cyc.iter {i : Fin t} (h : d.Cyc i) (j : ℕ) : d.Cyc (d.nx^[j] i) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.nx
theorem Cyc.isCyc {i : Fin t} (h : d.Cyc i) : ∃ m, d.IsCyc i m := by
  have key : ∀ {a b}, Relation.TransGen d.Nxt a b → ∃ m, 0 < m ∧ d.nx^[m] a = b := by
    intro a b hab
    induction hab with
    | single h1 => obtain ⟨τ, h1, h2⟩ := h1; exact ⟨1, one_pos, (nx_eq h1).trans h2⟩
    | tail _ h1 ih =>
      obtain ⟨m, h3, h4⟩ := ih
      obtain ⟨τ, h1, h2⟩ := h1
      exact ⟨m + 1, by omega, by rw [Function.iterate_succ_apply', h4]; exact (nx_eq h1).trans h2⟩
  obtain ⟨m, h1, h2⟩ := key h
  exact ⟨_, rfl, Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.2 ⟨m, h1, h2⟩),
    fun j => (h.iter j).tg⟩

theorem Facing.nx {i j : Fin t} (h : d.Facing i j) : d.nx i = j ∧ d.nx j = i := ⟨nx_eq h.2.2.1, nx_eq h.2.2.2⟩
theorem Facing.cyc {i j : Fin t} (h : d.Facing i j) : d.Cyc i ∧ d.Cyc j :=
  have a : d.Nxt i j := ⟨_, h.2.2.1, rfl⟩
  have b : d.Nxt j i := ⟨_, h.2.2.2, rfl⟩
  ⟨.head a (.single b), .head b (.single a)⟩

/-- the left vertices of merged pairs -/
def ML (d : TargetData t K) (U : Set (Fin t)) : Set (Fin t) :=
  {i | i ∈ U ∧ ∃ j, d.Facing i j ∧ ∃ v : Fin t, (v : ℕ) = i + 1 ∧ ¬ d.Tree v}
/-- the vertices of merged pairs -/
def MV (d : TargetData t K) (U : Set (Fin t)) : Set (Fin t) := {x | x ∈ d.ML U ∨ ∃ i ∈ d.ML U, d.Facing i x}
/-- the vertices on cycles -/
def CV (d : TargetData t K) (U : Set (Fin t)) : Set (Fin t) := {x | x ∈ U ∧ d.Cyc x}
/-- the single cuts at the beginning -/
def B0 (d : TargetData t K) (U : Set (Fin t)) : Set (Ct t) :=
  {c | c ∈ d.cutsIn ∧ c.1 ∈ U ∧ d.tg c.1 = none ∨ c.1 ∈ d.ML U ∧ c.2 = false}

/-- the cycles in `S` are done -/
def Stage (d : TargetData t K) (U : Set (Fin t)) (S : Set (Fin t)) : Prop :=
  S ⊆ d.CV U ∧ (∀ k ∈ S, d.nx k ∈ S) ∧ ∃ (ch : Fin t → Bool) (rs : List (Row (Lt t))),
    (∀ i, i ∉ d.CV U → ch i = d.ch₀ i) ∧ Inv d ch {v | v ∈ U ∧ d.Tree v} (d.B0 U ∪ {c | c.1 ∈ S}) S rs

variable {U : Set (Fin t)}

theorem Closed.nx (hU : d.Closed U) {x : Fin t} (h : x ∈ d.CV U) : d.nx x ∈ d.CV U := by
  refine ⟨?_, h.2.nx⟩
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 h.2.tg
  rw [nx_eq hτ]; exact (hU.arrow x τ hτ).1 h.1

theorem iter_mem {S : Set (Fin t)} (h : ∀ k ∈ S, d.nx k ∈ S) {x : Fin t} (hx : x ∈ S) (j : ℕ) : d.nx^[j] x ∈ S := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact h _ ih

theorem MV.nx {x : Fin t} (h : x ∈ d.MV U) : d.nx x ∈ d.MV U := by
  rcases h with h | ⟨i, hi, h⟩
  · obtain ⟨-, j, h1, -⟩ := id h
    rw [h1.nx.1]; exact Or.inr ⟨x, h, h1⟩
  · rw [h.nx.2]; exact Or.inl hi

theorem ML_cyc {i : Fin t} (h : i ∈ d.ML U) : i ∈ d.CV U := ⟨h.1, by obtain ⟨-, j, h1, -⟩ := h; exact h1.cyc.1⟩

theorem stage_start (d : TargetData t K) (U : Set (Fin t)) : d.Stage U ∅ := by
  refine ⟨by simp, by simp, d.ch₀, ?_⟩
  have hf : (d.B0 U).Finite := Set.toFinite _
  obtain ⟨rs, h⟩ := exists_base (d := d) d.ch₀ {v | v ∈ U ∧ d.Tree v} hf.toFinset (by
    intro c hc
    rcases hf.mem_toFinset.1 hc with h | h
    · exact h.1
    · exact d.both c.1 (ML_cyc h.1).2.tg c.2)
  refine ⟨rs, fun _ _ => rfl, ?_⟩
  simpa using h

/-- one more cycle that is not a merged pair -/
theorem stage_cycle (hU : d.Closed U) {S : Set (Fin t)} (hS : d.Stage U S) {v : Fin t} (hv : v ∈ d.CV U)
    (hvS : v ∉ S) (hvM : v ∉ d.MV U) : ∃ O : Set (Fin t), v ∈ O ∧ O ⊆ d.CV U ∧ d.Stage U (S ∪ O) := by
  obtain ⟨h1, h2, ch, rs, h3, h4⟩ := hS
  obtain ⟨m, hm⟩ := hv.2.isCyc
  -- a closed set without `v` contains no vertex of the cycle
  have out : ∀ S : Set (Fin t), (∀ k ∈ S, d.nx k ∈ S) → v ∉ S → ∀ x ∈ d.orb v, x ∉ S := by
    rintro S hS hv x ⟨j, rfl⟩ hx
    have : v ∈ d.orb (d.nx^[j] v) := by rw [hm.orb_shift]; exact ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := this
    exact hv (by rw [hi]; exact iter_mem hS hx i)
  have hO : d.orb v ⊆ d.CV U := by
    rintro x ⟨j, rfl⟩; exact iter_mem (fun k hk => hU.nx hk) hv j
  have oM := out _ (fun k hk => MV.nx hk) hvM
  have oS := out _ h2 hvS
  suffices H : (∀ x ∈ d.orb v, ∀ b, (x, b) ∉ d.B0 U ∪ {c | c.1 ∈ S}) ∧
      ∀ i j, i ∈ d.orb v → d.Facing i j → ∃ v' ∈ {v | v ∈ U ∧ d.Tree v}, (v' : ℕ) = i + 1 by
    obtain ⟨ch', h5, rs', h6⟩ := one_cycle hm (fun k hk b => Or.inr hk) h2 H.1 H.2 h4
    refine ⟨d.orb v, ⟨0, rfl⟩, hO, Set.union_subset h1 hO, ?_, ch', rs', fun i hi => ?_, ?_⟩
    · rintro k (hk | hk)
      · exact Or.inl (h2 k hk)
      · exact Or.inr (orb_nx hk)
    · rw [h5 i fun h => hi (hO h), h3 i hi]
    · rw [Set.union_assoc] at h6; exact h6
  refine ⟨?_, ?_⟩
  · rintro x hx b ((h | h) | h)
    · exact (hO hx).2.tg h.2.2
    · exact oM x hx (Or.inl h.1)
    · exact oS x hx h
  · intro i j hi hij
    have h7 := d.notNext i j hij.2.2.1 hij.2.2.2
    have h8 : (i : ℕ) < j := hij.1
    refine ⟨⟨i + 1, by omega⟩, ?_, rfl⟩
    by_contra hT
    refine oM i hi (Or.inl ⟨(hO hi).1, j, hij, ⟨i + 1, by omega⟩, rfl, fun h => hT ⟨?_, h⟩⟩)
    exact hU.facing i j _ hij rfl (hO hi).1

/-- one more merged pair, the first one -/
theorem stage_pair (hU : d.Closed U) {S : Set (Fin t)} (hS : d.Stage U S) (hS' : d.CV U \ d.MV U ⊆ S) {i : Fin t}
    (hi : i ∈ d.ML U) (hiS : i ∉ S) (hmin : ∀ i' ∈ d.ML U, i' < i → i' ∈ S) :
    ∃ O : Set (Fin t), i ∈ O ∧ O ⊆ d.CV U ∧ d.Stage U (S ∪ O) := by
  obtain ⟨h1, h2, ch, rs, h3, h4⟩ := hS
  obtain ⟨hiU, j, hij, v, hv, hvT⟩ := id hi
  have ti := hij.2.2.1
  have tj := hij.2.2.2
  have hlt : (i : ℕ) < j := hij.1
  have hnn := d.notNext i j ti tj
  have hjS : j ∉ S := fun h => hiS (by rw [← hij.nx.2]; exact h2 j h)
  have hiC := ML_cyc hi
  have hjC : j ∈ d.CV U := by rw [← hij.nx.1]; exact hU.nx hiC
  have hO : ({i, j} : Set (Fin t)) ⊆ d.CV U := by rintro x (rfl | rfl); exacts [hiC, hjC]
  have hne : i ≠ j := fun e => by rw [e] at hlt; omega
  -- a break between the two
  obtain ⟨P, hP, hP1, hP2⟩ : ∃ P, d.Brk (d.B0 U ∪ {c | c.1 ∈ S}) P ∧ 3 * (i : ℕ) + 1 < P ∧ P < 3 * j := by
    by_cases hvK : (v : ℕ) % K = 0
    · refine ⟨3 * v, ⟨by omega, fun c hc _ h => d.inside c hc ?_⟩, by omega, by omega⟩
      rw [show (c.1 : ℕ) = v by simp only [ps] at h; split at h <;> omega]; exact hvK
    · obtain ⟨b, hb, hbc⟩ : ∃ b, (v, b) ∈ d.B0 U ∪ {c | c.1 ∈ S} ∧ (v, b) ∈ d.cutsIn := by
        have hvU : v ∈ U := hU.facing i j v hij hv hiU
        by_cases ht : d.tg v = none
        · obtain ⟨b, hb⟩ := d.someCut v hvK
          exact ⟨b, Or.inl (Or.inl ⟨hb, hvU, ht⟩), hb⟩
        · have hvC : d.Cyc v := by by_contra h; exact hvT ⟨ht, h⟩
          refine ⟨false, ?_, d.both v ht false⟩
          by_cases hvM : v ∈ d.MV U
          · rcases hvM with h | ⟨i', hi', h⟩
            · exact Or.inl (Or.inr ⟨h, rfl⟩)
            · right
              have h5 : i' < i := by
                have h6 : (i' : ℕ) < v := h.1
                refine Fin.lt_def.2 (lt_of_le_of_ne (by omega) fun e => ?_)
                obtain rfl : i' = i := Fin.ext e
                have : v = j := h.nx.1.symm.trans hij.nx.1
                rw [this] at hv; exact hnn hv
              have := h2 _ (hmin i' hi' h5)
              rwa [h.nx.1] at this
          · exact Or.inr (hS' ⟨⟨hvU, hvC⟩, hvM⟩)
      refine ⟨ps (v, b), brk_of_mem hb, ?_⟩
      cases b
      · rw [ps_f]; omega
      · rw [ps_t]; omega
  let ch' : Fin t → Bool := fun x => if x = i ∨ x = j then true else ch x
  have ci : ch' i = true := ite_eq_left (Or.inl rfl)
  have cj : ch' j = true := ite_eq_left (Or.inr rfl)
  have co : ∀ x, x ≠ i → x ≠ j → ch' x = ch x := fun x hx hx' => ite_eq_right (by tauto)
  have h4' : Inv d ch' {v | v ∈ U ∧ d.Tree v} (d.B0 U ∪ {c | c.1 ∈ S}) S rs := by
    have hx : ∀ k ∈ S, ch' k = ch k := fun k hk =>
      co k (fun e => hiS (e ▸ hk)) (fun e => hjS (e ▸ hk))
    exact h4.congr fun k hk τ hτ => ⟨hx k hk, by rw [← nx_eq hτ]; exact hx _ (h2 k hk)⟩
  have bi := d.both i hiC.2.tg
  have bj := d.both j hjC.2.tg
  have hjM : j ∉ d.ML U := by
    rintro ⟨-, j', h, -⟩
    have := h.2.2.1; rw [tj] at this; simp at this
  have hR : ∀ x b, x = i ∧ b = true ∨ x = j → (x, b) ∉ d.B0 U ∪ {c | c.1 ∈ S} := by
    rintro x b hx ((⟨-, -, h⟩ | ⟨h, h'⟩) | h)
    · rcases hx with ⟨rfl, -⟩ | rfl
      · exact hiC.2.tg h
      · exact hjC.2.tg h
    · rcases hx with ⟨rfl, rfl⟩ | rfl
      · exact absurd h' (by simp)
      · exact hjM h
    · rcases hx with ⟨rfl, -⟩ | rfl
      · exact hiS h
      · exact hjS h
  have := h4'.snoc (r := [(sw (j, true), sx (j, true)), (sw (i, true), sx (i, true)), (sw (j, false), sx (j, false))])
    (M := {i, j}) (R' := (d.B0 U ∪ {c | c.1 ∈ S}) ∪ {(j, true), (i, true), (j, false)})
    [(j, true), (i, true), (j, false)] rfl (by simp [hne, hne.symm]) ?_ (by simp) ?_ ?_
    (fun c => by simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons,
      List.not_mem_nil, or_false])
    (gd_pair (fun k hk b => Or.inr hk) hiS hjS hP hP1 hP2 (Or.inl (Or.inr ⟨hi, rfl⟩)))
  · have eR : (d.B0 U ∪ {c | c.1 ∈ S}) ∪ {(j, true), (i, true), (j, false)} =
        d.B0 U ∪ {c | c.1 ∈ S ∪ {i, j}} := by
      ext ⟨x, b⟩
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ((h | h) | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> simp [h]
      · rintro (h | h | rfl | rfl)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · cases b
          · exact Or.inl (Or.inl (Or.inr ⟨hi, rfl⟩))
          · simp
        · cases b <;> simp
    rw [eR] at this
    refine ⟨{i, j}, Or.inl rfl, hO, Set.union_subset h1 hO, ?_, ch', _, fun x hx => ?_, this⟩
    · rintro k (hk | rfl | rfl)
      · exact Or.inl (h2 k hk)
      · rw [hij.nx.1]; simp
      · rw [hij.nx.2]; simp
    · rw [co x (fun e => hx (e ▸ hiC)) (fun e => hx (e ▸ hjC)), h3 x hx]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨bj _, hR _ _ (by simp)⟩, ⟨bi _, hR _ _ (by simp)⟩, bj _, hR _ _ (by simp)⟩
  · intro l
    simp [contacts, ti, tj, Pancake.FT.arrow, tslot, ci, cj, or_comm]
  · rintro k (rfl | rfl) τ hτ
    · rw [ti] at hτ; rw [← Option.some.inj hτ]
      exact ⟨bj _, fun h => hne (congrArg Prod.fst h).symm⟩
    · rw [tj] at hτ; rw [← Option.some.inj hτ]
      exact ⟨bi _, fun h => hne (congrArg Prod.fst h)⟩

/-- all cycles can be done -/
theorem stage_all (hU : d.Closed U) : d.Stage U (d.CV U) := by
  have step : ∀ C : Set (Fin t), (∀ S, d.Stage U S → S ⊆ d.CV U → ¬ C ⊆ S →
      ∃ O : Set (Fin t), (∃ x ∈ O, x ∉ S) ∧ O ⊆ d.CV U ∧ d.Stage U (S ∪ O)) →
      ∀ n S, (d.CV U \ S).ncard ≤ n → d.Stage U S → ∃ S', C ⊆ S' ∧ S ⊆ S' ∧ d.Stage U S' := by
    intro C hC n
    induction n with
    | zero =>
      intro S hn hS
      by_cases h : C ⊆ S
      · exact ⟨S, h, subset_rfl, hS⟩
      · obtain ⟨O, ⟨x, h1, h2⟩, h3, -⟩ := hC S hS hS.1 h
        have : d.CV U \ S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 (by omega)
        exact absurd (show x ∈ d.CV U \ S from ⟨h3 h1, h2⟩) (by rw [this]; simp)
    | succ n ih =>
      intro S hn hS
      by_cases h : C ⊆ S
      · exact ⟨S, h, subset_rfl, hS⟩
      · obtain ⟨O, ⟨x, h1, h2⟩, h3, h4⟩ := hC S hS hS.1 h
        have : (d.CV U \ (S ∪ O)).ncard < (d.CV U \ S).ncard := by
          refine Set.ncard_lt_ncard ⟨fun y hy => ⟨hy.1, fun h => hy.2 (Or.inl h)⟩, fun h5 => ?_⟩ (Set.toFinite _)
          exact (h5 ⟨h3 h1, h2⟩).2 (Or.inr h1)
        obtain ⟨S', h5, h6, h7⟩ := ih (S ∪ O) (by omega) h4
        exact ⟨S', h5, Set.subset_union_left.trans h6, h7⟩
  obtain ⟨S, h1, -, h2⟩ := step (d.CV U \ d.MV U) (fun S hS _ h => by
    obtain ⟨v, hv, hvS⟩ := Set.not_subset.1 h
    obtain ⟨O, h1, h2, h3⟩ := stage_cycle hU hS hv.1 hvS hv.2
    exact ⟨O, ⟨v, h1, hvS⟩, h2, h3⟩) _ ∅ le_rfl (stage_start d U)
  obtain ⟨S', h3, -, h4⟩ := step (d.CV U) (fun S'' hS _ h => by
    by_cases h' : d.CV U \ d.MV U ⊆ S''
    · obtain ⟨v, hv, hvS⟩ := Set.not_subset.1 h
      have hvM : v ∈ d.MV U := by by_contra h; exact hvS (h' ⟨hv, h⟩)
      have : ({i | i ∈ d.ML U ∧ i ∉ S''} : Set (Fin t)).Nonempty := by
        rcases hvM with h | ⟨i, hi, h⟩
        · exact ⟨v, h, hvS⟩
        · exact ⟨i, hi, fun h1 => hvS (by rw [← h.nx.1]; exact hS.2.1 i h1)⟩
      obtain ⟨i, ⟨hi, hiS⟩, hmin⟩ := (Set.toFinite _).exists_minimal this
      obtain ⟨O, h1, h2, h3⟩ := stage_pair hU hS h' hi hiS fun i' hi' hlt => by
        by_contra h
        exact absurd (hmin ⟨hi', h⟩ hlt.le) (not_le.2 hlt)
      exact ⟨O, ⟨i, h1, hiS⟩, h2, h3⟩
    · obtain ⟨v, hv, hvS⟩ := Set.not_subset.1 h'
      obtain ⟨O, h1, h2, h3⟩ := stage_cycle hU hS hv.1 hvS hv.2
      exact ⟨O, ⟨v, h1, hvS⟩, h2, h3⟩) _ S le_rfl h2
  rwa [h4.1.antisymm h3] at h4
end TargetData

/-- **The rows without trees**: roots and cycles. The cuts beside `x_v` for tree vertices `v` are not cut yet, but
it may be used that they will be. -/
theorem core_rows {t K : ℕ} (d : TargetData t K) (U : Set (Fin t)) (hU : d.Closed U) :
    ∃ (ch : Fin t → Bool) (rs : List (Row (Lt t))), (∀ i, d.tg i = none → ch i = d.ch₀ i) ∧
      Proper d.G rs ∧ Good d.G (pairsOf {v | v ∈ U ∧ d.Tree v}) rs ∧ Tight d.G rs ∧
      allCuts rs = {l | ∃ c ∈ d.cutsIn, c.1 ∈ U ∧ ¬ d.Tree c.1 ∧ l = cutL c} ∧
      allContacts rs = {l | ∃ k τ, k ∈ U ∧ d.Cyc k ∧ d.tg k = some τ ∧ l = arrow ch k τ} := by
  obtain ⟨-, -, ch, rs, h1, h2⟩ := TargetData.stage_all hU
  refine ⟨ch, rs, fun i hi => h1 i fun h => h.2.tg hi, h2.proper, fun r₁ r r₂ e => (h2.good r₁ r r₂ e).1,
    fun r₁ r r₂ e => (h2.good r₁ r r₂ e).2, ?_, ?_⟩
  · rw [h2.cutsEq]
    ext l
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c, h2.sub hc, ?_⟩
      rcases hc with (h | h) | h
      · exact ⟨h.2.1, fun h' => h'.1 h.2.2, rfl⟩
      · exact ⟨h.1.1, fun h' => h'.2 (TargetData.ML_cyc h.1).2, rfl⟩
      · exact ⟨h.1, fun h' => h'.2 h.2, rfl⟩
    · rintro ⟨c, hc, h3, h4, rfl⟩
      refine ⟨c, ?_, rfl⟩
      by_cases h5 : d.tg c.1 = none
      · exact Or.inl (Or.inl ⟨hc, h3, h5⟩)
      · exact Or.inr ⟨h3, by by_contra h; exact h4 ⟨h5, h⟩⟩
  · rw [h2.consEq]
    ext l
    constructor
    · rintro ⟨k, ⟨h3, h4⟩, τ, h5, h6⟩; exact ⟨k, τ, h3, h4, h5, h6⟩
    · rintro ⟨k, τ, h3, h4, h5, h6⟩; exact ⟨k, ⟨h3, h4⟩, τ, h5, h6⟩

end Pancake.FT
