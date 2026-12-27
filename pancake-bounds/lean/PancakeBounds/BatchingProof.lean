import PancakeBounds.Pattern

/-!
# Proposition 9 of Qin, Sun and Wang

`batching : Batching`. The rows of one class are carried out pattern by pattern, the classes one after another.
The number of bad stacks is counted from the end: few bad stacks after a part of the plan mean few bad
stacks before it. At the start there are fewer bad stacks than stacks.
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α ρ : Type}

open Classical in
/-- the stacks for `G` from which no stack for `G'` outside `F` is reached with at most `m` flips -/
noncomputable def BadTo [Fintype α] (G G' : Links α) (F : Finset (Stack α)) (m : ℕ) : Finset (Stack α) :=
  (St G).filter fun T => ¬ ∃ T' ∈ St G', T' ∉ F ∧ ∃ k ≤ m, SReach k T T'

theorem mem_badTo [Fintype α] {G G' : Links α} {F : Finset (Stack α)} {m : ℕ} {T : Stack α} : T ∈ BadTo G G' F m ↔
    T ∈ St G ∧ ¬ ∃ T' ∈ St G', T' ∉ F ∧ ∃ k ≤ m, SReach k T T' := by simp [BadTo]

theorem mem_bad [Fintype α] [Fintype ρ] {G : Links α} {rw : ρ → Row α} {t b : ℕ} {F : Finset (Stack α)}
    {E : Finset ρ} {T : Stack α} : T ∈ Bad G rw t F E b ↔ T ∈ St (after G rw E) ∧
      ¬ ∃ T' ∈ St (after G rw univ), T' ∉ F ∧ ∃ m ≤ b + t * (Fintype.card ρ - E.card), SReach m T T' := by simp [Bad]

theorem badTo_trans [Fintype α] (G G1 G2 : Links α) (F : Finset (Stack α)) (m m' : ℕ) :
    BadTo G G2 F (m + m') ⊆ BadTo G G1 (BadTo G1 G2 F m') m := by
  intro T hT
  obtain ⟨h1, h2⟩ := mem_badTo.1 hT
  refine mem_badTo.2 ⟨h1, ?_⟩
  rintro ⟨T1, h3, h4, k, hk, h5⟩
  refine h4 (mem_badTo.2 ⟨h3, ?_⟩)
  rintro ⟨T2, h6, h7, k', hk', h8⟩
  exact h2 ⟨T2, h6, h7, k + k', by omega, h5.trans h8⟩

theorem badTo_mono [Fintype α] {G G' : Links α} {F : Finset (Stack α)} {m m' : ℕ} (h : m ≤ m') :
    BadTo G G' F m' ⊆ BadTo G G' F m := by
  intro T hT
  obtain ⟨h1, h2⟩ := mem_badTo.1 hT
  refine mem_badTo.2 ⟨h1, ?_⟩
  rintro ⟨T1, h3, h4, k, hk, h5⟩
  exact h2 ⟨T1, h3, h4, k, hk.trans h, h5⟩

theorem after_empty (G : Links α) (rw : ρ → Row α) : after G rw ∅ = G := by
  ext l; simp [after]

/-! ### Patterns -/

/-- a pattern: the number of cuts, the number of pieces, and the cuts of each piece -/
abbrev Pat := Σ t r : ℕ, Fin r → List (Cut (Fin t))

def Pat.Ok (p : Pat) : Prop :=
  0 < p.2.1 ∧ (∀ b, p.2.2 b ≠ []) ∧ Run (List.finRange p.1) ((List.finRange p.2.1).flatMap p.2.2)

theorem pat_finite (R : ℕ) : {p : Pat | p.Ok ∧ p.1 ≤ R}.Finite := by
  have h1 : (⋃ t ∈ Set.Iic R, ⋃ r ∈ Set.Iic R, (fun β => (⟨t, r, β⟩ : Pat)) ''
      {β : Fin r → List (Cut (Fin t)) | ∀ b, β b ∈ {L : List (Cut (Fin t)) | L.length ≤ R}}).Finite := by
    refine Set.Finite.biUnion (Set.finite_Iic R) fun t _ => Set.Finite.biUnion (Set.finite_Iic R) fun r _ => ?_
    refine Set.Finite.image _ ?_
    exact Set.Finite.pi' fun _ => List.finite_length_le _ _
  refine h1.subset ?_
  rintro ⟨t, r, β⟩ ⟨⟨-, h2, h3⟩, h4⟩
  have h4 : t ≤ R := h4
  have h5 : ((List.finRange r).map fun b => (β b).length).sum = t := by
    have := (Batch.run_perm h3).length_eq
    rw [List.length_map, List.length_flatMap, List.length_finRange] at this
    exact this
  have h6 : ∀ b, (β b).length ≤ t := fun b => by
    have := List.single_le_sum (l := (List.finRange r).map fun b => (β b).length) (by simp) _
      (List.mem_map.2 ⟨b, List.mem_finRange b, rfl⟩)
    rwa [h5] at this
  have h2 : ∀ b : Fin r, β b ≠ [] := h2
  have h7 : r ≤ t := by
    have : ∀ L : List (Fin r), L.length ≤ (L.map fun b => (β b).length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons b L ih =>
        rw [List.length_cons, List.map_cons, List.sum_cons]
        have := List.length_pos_iff.2 (h2 b); omega
    have := this (List.finRange r)
    rwa [h5, List.length_finRange] at this
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iic]
  exact ⟨t, h4, r, h7.trans h4, β, fun b => (h6 b).trans h4, rfl⟩

/-- the row has the pattern `p` -/
def HasPat (p : Pat) (R : Row α) (D : List (Stack α)) : Prop := OfType p.2.2 R D

theorem HasPat.length {p : Pat} {R : Row α} {D : List (Stack α)} (h : HasPat p R D) : R.length = p.1 := OfType.length h

/-- some stack realizes the links after any set of rows -/
theorem real_after [Fintype α] [DecidableEq ρ] {G : Links α} {rw : ρ → Row α} {Dp : ρ → List (Stack α)} (h : RowSys G rw Dp)
    (τ : ρ → Pat) (hτ : ∀ i, (τ i).Ok ∧ HasPat (τ i) (rw i) (Dp i)) (hreal : ∃ T, Full T ∧ Realizes T G)
    (E : Finset ρ) : ∃ T, Full T ∧ Realizes T (after G rw E) := by
  induction E using Finset.induction_on with
  | empty => rw [after_empty]; exact hreal
  | insert i E hi ih =>
    obtain ⟨T, hT, hTG⟩ := ih
    obtain ⟨⟨-, h1, h2⟩, h3⟩ := hτ i
    obtain ⟨N, hN⟩ := batch_run (τ i).2.2 h1 h2
    obtain ⟨pos, hpos⟩ := hN 1
    let g : Unit ↪ ρ := ⟨fun _ => i, fun _ _ _ => rfl⟩
    have h4 := h.rest E g g.injective fun _ => hi
    obtain ⟨Φ, hΦ⟩ := single hpos h4 fun _ => h3
    obtain ⟨T', code, h5⟩ := hΦ T (mem_St.2 ⟨hT, hTG⟩) ()
    refine ⟨T', h5.choose_spec.2.1, ?_⟩
    have h6 := h5.realizes
    rw [h.after_after E _ g fun _ => hi] at h6
    convert h6 using 2
    ext x
    simp only [mem_insert, mem_union, mem_map, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr ⟨(), ⟨0, trivial⟩, rfl⟩
      · exact Or.inl hx
    · rintro (hx | ⟨_, _, rfl⟩)
      · exact Or.inr hx
      · exact Or.inl rfl

/-- **All rows of a system.** `L` lists the patterns that occur. -/
theorem patterns : ∀ (L : List Pat), (∀ p ∈ L, p.Ok) → ∀ (ε : ℚ), 0 < ε → ∀ D : ℕ,
    ∃ D' n0 : ℕ, ∀ (α ρ : Type) [Fintype α] [Fintype ρ], n0 ≤ Fintype.card α →
      ∀ (G : Links α) (rw : ρ → Row α) (Dp : ρ → List (Stack α)) (j : ℕ) (F : Finset (Stack α)), RowSys G rw Dp →
        (∀ i, ∃ p ∈ L, HasPat p (rw i) (Dp i)) → (∃ T, Full T ∧ Realizes T G) → j + G.ncard = Fintype.card α →
        F.card * 2 ^ (D' * Fintype.card α) ≤ wt (j + Fintype.card ρ) →
        ∃ b : ℕ, (b : ℚ) ≤ ε * Fintype.card α ∧
          (BadTo G (after G rw univ) F (b + ∑ i, (rw i).length)).card * 2 ^ (D * Fintype.card α) ≤ wt j
  | [], _, ε, hε, D => ⟨D, 0, fun α ρ _ _ _ G rw Dp j F _ hL _ _ hF => by
      have : IsEmpty ρ := ⟨fun i => by obtain ⟨p, hp, _⟩ := hL i; simp at hp⟩
      refine ⟨0, by push_cast; positivity, ?_⟩
      have h1 : BadTo G (after G rw univ) F (0 + ∑ i, (rw i).length) ⊆ F := by
        intro T hT
        obtain ⟨h1, h2⟩ := mem_badTo.1 hT
        by_contra hTF
        refine h2 ⟨T, ?_, hTF, 0, Nat.zero_le _, .refl _⟩
        rw [univ_eq_empty, after_empty]; exact h1
      refine (Nat.mul_le_mul_right _ (card_le_card h1)).trans ?_
      simpa using hF⟩
  | p :: L, hL, ε, hε, D => by
    obtain ⟨h1, h2, h3⟩ := hL p List.mem_cons_self
    obtain ⟨D1, n1, hstage⟩ := stage h1 p.2.2 h2 h3 (ε / 2) (by positivity) D
    obtain ⟨D2, n2, ih⟩ := patterns L (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (ε / 2) (by positivity) D1
    refine ⟨D2, n1 + n2, fun α ρ _ _ hn G rw Dp j F hS hpat hreal hj hF => ?_⟩
    classical
    let E : Finset ρ := {i | HasPat p (rw i) (Dp i)}
    have hE : ∀ i, i ∈ E ↔ HasPat p (rw i) (Dp i) := fun i => by simp [E]
    choose τ hτ1 hτ2 using hpat
    have hG : LinkMatching G := by obtain ⟨T, hT, hTG⟩ := hreal; exact hTG.matching hT.1
    set G1 := after G rw E
    -- the rows of the other patterns come later
    let g2 : {i // i ∉ E} ↪ ρ := Function.Embedding.subtype _
    have hS2 : RowSys G1 (rw ∘ g2) (Dp ∘ g2) := hS.rest E g2 g2.injective fun i => i.2
    have hcE : Fintype.card {i // i ∈ E} = E.card := Fintype.card_coe E
    have hcE2 : Fintype.card {i // i ∉ E} = Fintype.card ρ - E.card := by
      rw [Fintype.card_subtype_compl, hcE]
    have hEle : E.card ≤ Fintype.card ρ := card_le_univ E
    have hj1 : (j + E.card) + G1.ncard = Fintype.card α := by 
      have : G1.ncard + E.card = G.ncard := hS.card_after hG E
      omega
    have hreal1 := real_after hS τ (fun i => ⟨hL _ (hτ1 i), hτ2 i⟩) hreal E
    have e2 : after G1 (rw ∘ g2) univ = after G rw univ := by
      rw [hS.after_after E univ g2 fun i => i.2]
      congr 1
      ext i
      by_cases hi : i ∈ E
      · simp [hi]
      · simp [hi, g2]
    obtain ⟨b2, hb2, h4⟩ := ih α {i // i ∉ E} (by omega) G1 (rw ∘ g2) (Dp ∘ g2) (j + E.card) F hS2 (fun i => by
        refine ⟨τ i.1, (List.mem_cons.1 (hτ1 i.1)).resolve_left fun e => i.2 ?_, hτ2 i.1⟩
        rw [hE, ← e]; exact hτ2 i.1) hreal1 hj1
      (by rw [hcE2, show j + E.card + (Fintype.card ρ - E.card) = j + Fintype.card ρ by omega]; exact hF)
    rw [e2] at h4
    -- the rows of the first pattern
    let g1 : {i // i ∈ E} ↪ ρ := Function.Embedding.subtype _
    have hS1 : RowSys G (rw ∘ g1) (Dp ∘ g1) := by
      have := hS.rest ∅ g1 g1.injective fun _ => notMem_empty _
      rwa [after_empty] at this
    have e1 : after G (rw ∘ g1) univ = G1 := by
      have := hS.after_after ∅ univ g1 fun _ => notMem_empty _
      rw [after_empty] at this
      rw [this]
      congr 1
      ext i; simp [g1]
    set F1 := BadTo G1 (after G rw univ) F (b2 + ∑ i, ((rw ∘ g2) i).length)
    obtain ⟨b1, hb1, h5⟩ := hstage α {i // i ∈ E} (by omega) G (rw ∘ g1) (Dp ∘ g1) j F1 hS1
      (fun i => (hE i.1).1 i.2) hreal hj (by rw [hcE]; exact h4)
    refine ⟨b1 + b2, by push_cast; linarith, ?_⟩
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans h5
    have hlen : ∑ i, (rw i).length = p.1 * E.card + ∑ i, ((rw ∘ g2) i).length := by
      rw [← Finset.sum_add_sum_compl E]
      congr 1
      · rw [Finset.sum_congr rfl fun i hi => ((hE i).1 hi).length]; simp [mul_comm]
      · rw [Finset.sum_subtype (p := fun i => i ∉ E) Eᶜ (fun i => by simp)]; rfl
    have h6 := badTo_trans G G1 (after G rw univ) F (b1 + p.1 * E.card) (b2 + ∑ i, ((rw ∘ g2) i).length)
    rw [show b1 + p.1 * E.card + (b2 + ∑ i, ((rw ∘ g2) i).length) = b1 + b2 + ∑ i, (rw i).length by omega] at h6
    refine h6.trans fun T hT => ?_
    obtain ⟨h7, h8⟩ := mem_badTo.1 hT
    refine mem_bad.2 ⟨by rw [after_empty]; exact h7, ?_⟩
    rw [e1]
    rw [hcE, card_empty, Nat.sub_zero]
    exact h8

/-! ### Classes -/

theorem samePiece_symm {G : Links α} {a b : α} (h : SamePiece G a b) : SamePiece G b a := Relation.EqvGen.symm _ _ h

/-- the pancakes of a piece lie on one piece -/
theorem chain_same {G : Links α} : ∀ {C : Stack α}, C.IsChain (fun x y => s(lower x, y) ∈ G) →
    ∀ a ∈ C.map Prod.fst, ∀ b ∈ C.map Prod.fst, SamePiece G a b
  | [], _, a, ha, _, _ => by simp at ha
  | [x], _, a, ha, b, hb => by simp at ha hb; rw [ha, hb]; exact .refl _
  | x :: y :: C, h, a, ha, b, hb => by
    rw [List.isChain_cons_cons] at h
    have ih := chain_same h.2
    have hxy : SamePiece G x.1 y.1 := .rel _ _ ⟨!x.2, y.2, h.1⟩
    have hy : y.1 ∈ (y :: C).map Prod.fst := by simp
    rw [List.map_cons, List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact .refl _
    · exact .trans _ _ _ hxy (ih _ hy _ hb)
    · exact .trans _ _ _ (ih _ ha _ hy) (samePiece_symm hxy)
    · exact ih _ ha _ hb

theorem performAll_class : ∀ (c : List (Row α)) (G : Links α),
    c.Pairwise (fun r r' => ∀ l ∈ contacts r, l ∉ cuts r') →
    performAll G c = {l | (l ∈ G ∧ ∀ r ∈ c, l ∉ cuts r) ∨ ∃ r ∈ c, l ∈ contacts r}
  | [], G, _ => by ext l; simp [performAll]
  | r :: c, G, h => by
    rw [List.pairwise_cons] at h
    have ih := performAll_class c (perform G r) h.2
    change performAll (perform G r) c = _
    rw [ih]
    ext l
    constructor
    · rintro (⟨⟨h1, h2⟩ | h1, h3⟩ | ⟨r', hr', h1⟩)
      · exact Or.inl ⟨h1, fun r' hr' => (List.mem_cons.1 hr').elim (fun e => e ▸ h2) (h3 r')⟩
      · exact Or.inr ⟨r, List.mem_cons_self, h1⟩
      · exact Or.inr ⟨r', List.mem_cons_of_mem _ hr', h1⟩
    · rintro (⟨h1, h2⟩ | ⟨r', hr', h1⟩)
      · exact Or.inl ⟨Or.inl ⟨h1, h2 r List.mem_cons_self⟩, fun r' hr' => h2 r' (List.mem_cons_of_mem _ hr')⟩
      · rcases List.mem_cons.1 hr' with rfl | hr'
        · exact Or.inl ⟨Or.inr h1, fun r' hr' => h.1 r' hr' l h1⟩
        · exact Or.inr ⟨r', hr', h1⟩

/-- a class is a system of rows with patterns -/
theorem class_sys {G : Links α} {c : List (Row α)} (hc : IsClass G c) (hne : ∀ r ∈ c, r ≠ [])
    (hn : (c.flatten.map cut).Nodup) : ∃ (Dp : Fin c.length → List (Stack α)) (τ : Fin c.length → Pat),
      RowSys G (fun i => c[i]) Dp ∧ (∀ i, (τ i).Ok ∧ (τ i).1 = c[i].length ∧ HasPat (τ i) c[i] (Dp i)) ∧
      performAll G c = after G (fun i : Fin c.length => c[i]) univ := by
  have hmem : ∀ i : Fin c.length, c[i] ∈ c := fun i => List.getElem_mem i.2
  have hn' : ∀ r ∈ c, (r.map cut).Nodup := by
    intro r hr
    rw [List.map_flatten, List.nodup_flatten] at hn
    exact hn.1 _ (List.mem_map_of_mem hr)
  choose r β Dp h1 h2 h3 h4 h5 h6 h7 using fun i : Fin c.length =>
    exists_type (hc.1 _ (hmem i)) (hne _ (hmem i)) (hn' _ (hmem i))
  have hmeet : ∀ i i' : Fin c.length, i ≠ i' → ¬ Meet G c[i] c[i'] := by
    intro i i' hi hm
    have h := List.pairwise_iff_getElem.1 hc.2
    rcases lt_or_gt_of_ne hi with h8 | h8
    · exact h i i' i.2 i'.2 h8 hm
    · obtain ⟨v, hv, v', hv', h9⟩ := hm
      exact h i' i i'.2 i.2 h8 ⟨v', hv', v, hv, samePiece_symm h9⟩
  have hS : RowSys G (fun i : Fin c.length => c[i]) Dp := by
    refine ⟨fun i => (hc.1 _ (hmem i)).1, fun i => hn' _ (hmem i), fun i => hne _ (hmem i), h5, h6, ?_⟩
    intro i i' hi C hC C' hC' a ha ha'
    obtain ⟨v, hv, h8⟩ := h7 i C hC
    obtain ⟨v', hv', h9⟩ := h7 i' C' hC'
    exact hmeet i i' hi ⟨v, hv, v', hv', .trans _ _ _ (chain_same (h5 i C hC).chain _ h8 _ ha)
      (chain_same (h5 i' C' hC').chain _ ha' _ h9)⟩
  refine ⟨Dp, fun i => ⟨c[i].length, r i, β i⟩, hS, fun i => ⟨⟨h1 i, h2 i, h3 i⟩, rfl, h4 i⟩, ?_⟩
  rw [performAll_class]
  · ext l
    constructor
    · rintro (⟨h8, h9⟩ | ⟨r', hr', h8⟩)
      · exact Or.inl ⟨h8, fun i _ => h9 _ (hmem i)⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
        exact Or.inr ⟨⟨i, hi⟩, mem_univ _, h8⟩
    · rintro (⟨h8, h9⟩ | ⟨i, _, h8⟩)
      · refine Or.inl ⟨h8, fun r' hr' => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
        exact h9 ⟨i, hi⟩ (mem_univ _)
      · exact Or.inr ⟨_, hmem i, h8⟩
  · rw [List.pairwise_iff_getElem]
    intro i i' hi hi' hii l h8 h9
    obtain ⟨e, he⟩ : ∃ e, e ∈ l := by induction l using Sym2.ind with | _ a b => exact ⟨a, by simp⟩
    obtain ⟨C, hC, h10⟩ := hS.contact_cover ⟨i, hi⟩ h8 e he
    obtain ⟨C', hC', h11⟩ := hS.cut_cover ⟨i', hi'⟩ h9 e he
    exact hS.disj ⟨i, hi⟩ ⟨i', hi'⟩ (fun e => hii.ne (congrArg Fin.val e)) C hC C' hC' _ h10 h11

/-- **All classes.** -/
theorem classes (R : ℕ) : ∀ (M : ℕ) (ε : ℚ), 0 < ε → ∀ D : ℕ, ∃ n0 : ℕ, ∀ (α : Type) [Fintype α], n0 ≤ Fintype.card α →
    ∀ (G : Links α) (C : List (List (Row α))) (j : ℕ), C.length ≤ M → (∀ c ∈ C, ∀ r ∈ c, r ≠ [] ∧ r.length ≤ R) →
      (C.flatten.flatten.map cut).Nodup → Classes G C → (∃ T, Full T ∧ Realizes T G) → j + G.ncard = Fintype.card α →
      ∃ b : ℕ, (b : ℚ) ≤ ε * Fintype.card α ∧
        (BadTo G (performAll G C.flatten) ∅ (b + C.flatten.flatten.length)).card * 2 ^ (D * Fintype.card α) ≤ wt j
  | 0, ε, hε, D => ⟨0, fun α _ _ G C j hM _ _ _ _ _ => by
      obtain rfl : C = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨0, by push_cast; positivity, ?_⟩
      have : BadTo G (performAll G [].flatten) ∅ (0 + ([] : List (List (Row α))).flatten.flatten.length) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro T hT
        obtain ⟨h1, h2⟩ := mem_badTo.1 hT
        exact h2 ⟨T, h1, notMem_empty _, 0, Nat.zero_le _, .refl _⟩
      rw [this]; simp⟩
  | M + 1, ε, hε, D => by
    let L := (pat_finite R).toFinset.toList
    have hL : ∀ p, p ∈ L ↔ p.Ok ∧ p.1 ≤ R := fun p => by simp [L]
    obtain ⟨D1, n1, h1⟩ := patterns L (fun p hp => ((hL p).1 hp).1) (ε / 2) (by positivity) D
    obtain ⟨n2, ih⟩ := classes R M (ε / 2) (by positivity) D1
    refine ⟨n1 + n2, fun α _ hn G C j hM hR hnd hC hreal hj => ?_⟩
    cases C with
    | nil =>
      refine ⟨0, by push_cast; positivity, ?_⟩
      have : BadTo G (performAll G [].flatten) ∅ (0 + ([] : List (List (Row α))).flatten.flatten.length) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro T hT
        obtain ⟨h1, h2⟩ := mem_badTo.1 hT
        exact h2 ⟨T, h1, notMem_empty _, 0, Nat.zero_le _, .refl _⟩
      rw [this]; simp
    | cons c C =>
      obtain ⟨hc, hC⟩ := hC
      rw [List.flatten_cons, List.flatten_append, List.map_append, List.nodup_append'] at hnd
      obtain ⟨Dp, τ, hS, hτ, hp⟩ := class_sys hc (fun r hr => (hR c List.mem_cons_self r hr).1) hnd.1
      have hG : LinkMatching G := by obtain ⟨T, hT, hTG⟩ := hreal; exact hTG.matching hT.1
      have hreal1 := real_after hS τ (fun i => ⟨(hτ i).1, (hτ i).2.2⟩) hreal univ
      have hj1 := hS.card_after hG univ
      rw [← hp] at hreal1 hj1
      rw [card_univ, Fintype.card_fin] at hj1
      obtain ⟨b2, hb2, h2⟩ := ih α (by omega) (performAll G c) C (j + c.length) (by simpa using hM)
        (fun c' hc' => hR c' (List.mem_cons_of_mem _ hc')) hnd.2.1 hC hreal1 (by omega)
      obtain ⟨b1, hb1, h3⟩ := h1 α (Fin c.length) (by omega) G _ Dp j _ hS (fun i => ⟨τ i, (hL _).2 ⟨(hτ i).1, by
        rw [(hτ i).2.1]; exact (hR c List.mem_cons_self _ (List.getElem_mem i.2)).2⟩, (hτ i).2.2⟩) hreal hj
        (by rw [Fintype.card_fin]; exact h2)
      refine ⟨b1 + b2, by push_cast; linarith, ?_⟩
      refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans h3
      rw [← hp]
      have hlen : c.flatten.length = ∑ i : Fin c.length, c[i].length := by
        rw [List.length_flatten, ← List.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (by simp)
      have e : performAll G (c :: C).flatten = performAll (performAll G c) C.flatten := by
        simp [performAll, List.foldl_append]
      rw [e]
      have h4 := badTo_trans G (performAll G c) (performAll (performAll G c) C.flatten) ∅ (b1 + c.flatten.length)
        (b2 + C.flatten.flatten.length)
      rw [hlen] at h4
      refine (badTo_mono (le_of_eq ?_)).trans h4
      rw [List.flatten_cons, List.flatten_append, List.length_append, hlen]; omega

/-- **Proposition 9 of Qin, Sun and Wang (arXiv 2612.29200).** -/
theorem batching : Batching := by
  intro M R ε hε
  obtain ⟨n0, h⟩ := classes R M ε hε 1
  refine ⟨n0 + 1, fun α _ _ hn G C hreal hM hR hnd _ hC => ?_⟩
  obtain ⟨T1, hT1, hT1G⟩ := hreal
  obtain ⟨m, B, hB, -⟩ := exists_pieceSplit hT1 hT1G
  have hj : m + G.ncard = Fintype.card α := by simpa using hB.card
  obtain ⟨b, hb, h1⟩ := h α (by omega) G C m hM hR hnd hC ⟨T1, hT1, hT1G⟩ hj
  -- fewer bad stacks than stacks
  have h2 : (BadTo G (performAll G C.flatten) ∅ (b + C.flatten.flatten.length)).card < (St G).card := by
    have h3 := wt_le_St hT1 hT1G hj
    have h4 := wt_pos m
    have h5 : 2 ≤ 2 ^ (1 * Fintype.card α) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 := Nat.mul_le_mul_left (BadTo G (performAll G C.flatten) ∅ (b + C.flatten.flatten.length)).card h5
    omega
  obtain ⟨T, hT, h3⟩ := exists_mem_notMem_of_card_lt_card h2
  have h4 : ∃ T' ∈ St (performAll G C.flatten), T' ∉ (∅ : Finset (Stack α)) ∧
      ∃ k ≤ b + C.flatten.flatten.length, SReach k T T' := by
    by_contra h5; exact h3 (mem_badTo.2 ⟨hT, h5⟩)
  obtain ⟨T', hT', -, k, hk, h5⟩ := h4
  refine ⟨T, T', k, (mem_St.1 hT).1, (mem_St.1 hT).2, (mem_St.1 hT').2, h5, ?_⟩
  have : (k : ℚ) ≤ b + C.flatten.flatten.length := by exact_mod_cast hk
  linarith

end Pancake.FT
