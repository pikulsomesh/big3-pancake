import PancakeBounds.ScatterSched

/-!
# Scheduled rows are cheap

`near`: scheduled rows lead from `P` to any stack `T` with the links that they keep and their contacts, with about one flip for a contact and two for
a row. This is `Restart.go_near` for rows that come with a schedule; the proof is the same.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT.Restart Finset

variable {α : Type} {ι : Type} [Fintype ι]

set_option maxHeartbeats 2000000 in
theorem near : ∃ c₀ : ℚ, 0 ≤ c₀ ∧ ∀ (B : ℕ) (ε : ℚ), 0 < ε → ∃ ε₁ : ℚ, 0 < ε₁ ∧ ∀ m : ℕ, ∃ C : ℚ, 0 ≤ C ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (ι : Type) [Fintype ι]
    (P T : Stack α) (G X : Links α) (rw : ι → Row α) (f : ι → Fin m) (good₀ : Set ι), Full P → G ⊆ links P → Full T →
    RS G rw B → Fine G X rw f good₀ → ((good₀ᶜ.ncard : ℚ) + (G ∩ X).ncard) ≤ ε₁ * Fintype.card α →
    (∀ l ∈ G, l ∉ X → (∀ i, l ∉ cuts (rw i)) → l ∈ links T) → (∀ i ∈ good₀, ∀ l ∈ contacts (rw i), l ∈ links T) →
    ∃ q : ℕ, SReach q P T ∧ (q : ℚ) ≤ {l | ∃ i, l ∈ contacts (rw i)}.ncard + 2 * Fintype.card ι
      + c₀ * (links P \ G).ncard + ε * Fintype.card α + C := by
  classical
  obtain ⟨c, hc, hj⟩ := short_joining
  refine ⟨c + 2, by linarith, fun B ε hε => ?_⟩
  -- the constants
  set b : ℚ := (B : ℚ) + 1 with hb
  have hb1 : 1 ≤ b := by rw [hb]; have : (0 : ℚ) ≤ B := Nat.cast_nonneg _; linarith
  set ε₁ : ℚ := ε / (8 * b * (c + 3)) with hε₁
  have hd : 0 < 8 * b * (c + 3) := by positivity
  have hε₁0 : 0 < ε₁ := div_pos hε hd
  have hεe : ε₁ * (8 * b * (c + 3)) = ε := div_mul_cancel₀ _ hd.ne'
  refine ⟨ε₁, hε₁0, fun m => ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε₁)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKp : 0 < K := by exact_mod_cast hK0
  obtain ⟨D, hD, hj⟩ := hj (B + 1) (K + K) m (ε / 4) (by linarith)
  refine ⟨(c + 3) * (8 * b) + D + 4, by positivity,
    fun α _ _ ι _ P T G X rw f good₀ hP hG hT O hg₀ hcount hFT hET₀ => ?_⟩
  set n : ℚ := (Fintype.card α : ℚ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hfit : ∀ i ∈ good₀, ∀ l ∈ contacts (rw i), ∃ e f, l = s(e, f) ∧ Fit Set.univ T e f := by
    intro i hi l hl
    induction l with
    | h e f =>
      rcases (mem_links_iff hT).1 (hET₀ i hi _ hl) with h | h
      · exact ⟨e, f, rfl, h⟩
      · exact ⟨f, e, Sym2.eq_swap, h⟩
  have hM := Matching.of_real O.real
  obtain ⟨GQ₀, blk, -, hblk, hblkK, hblkL⟩ := Burnt.exists_blocks hT hKp
  -- contacts across two blocks of `T`
  set cr : Set α := {a | ∃ b, Below T a b ∧ blk a ≠ blk b} with hcr
  have hcr1 : cr.ncard ≤ Fintype.card α / K + 1 := by
    refine le_trans ?_ hblkL
    refine card_rel (Set.toFinite _) (fun a l => ∃ e f, l = s(e, f) ∧ Fit Set.univ T e f ∧ e.1 = a) ?_ ?_
    · rintro a ⟨b, h1, h2⟩
      obtain ⟨x, hx, rfl⟩ := exists_entry hT a
      obtain ⟨y, hy, rfl⟩ := exists_entry hT b
      have h3 : Fit Set.univ T (lower x) y := ⟨h1, fun _ => by rwa [lower_lower_end], fun _ => hy⟩
      exact ⟨_, ⟨(mem_links_iff hT).2 (.inl h3), fun h => h2 (hblk (lower x) y h)⟩, _, _, rfl, h3, rfl⟩
    · rintro a a' l - - ⟨e, f, rfl, h1, rfl⟩ ⟨e', f', h2, h3, rfl⟩
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd rfl (h1.1.ne hT h3.1)
  set far : Set ι := {i | i ∈ good₀ ∧ ∃ e f, s(e, f) ∈ contacts (rw i) ∧ blk e.1 ≠ blk f.1} with hfar
  have hfar1 : far.ncard ≤ 2 * (Fintype.card α / K + 1) := by
    have h1 : far.ncard ≤ (cr ×ˢ (Set.univ : Set Bool)).ncard := by
      refine card_rel (Set.toFinite _) (fun i x => ∃ v ∈ rw i, IsEnd x v) ?_ ?_
      · rintro i ⟨hi, e, f, h1, h2⟩
        obtain ⟨e', f', h3, h4⟩ := hfit i hi _ h1
        have h5 : blk e'.1 ≠ blk f'.1 := by
          rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2
          · exact h2.symm
        rw [h3] at h1
        obtain ⟨⟨v, hv, h6⟩, -⟩ := contact_ends h1
        exact ⟨e', ⟨⟨f'.1, h4.1, h5⟩, trivial⟩, v, hv, h6⟩
      · rintro i j x - - ⟨v, hv, h1⟩ ⟨v', hv', h2⟩
        exact O.once i j v hv v' hv' (cut_eq_of_end hM (O.sub i v hv) (O.sub j v' hv') h1 h2)
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h1
    omega
  set good : Set ι := good₀ \ far with hgood
  have hg : Fine G X rw f good := ⟨fun i hi => hg₀.cut i hi.1, fun i hi => hg₀.apart i hi.1, fun i hi => hg₀.own i hi.1⟩
  have hbad : goodᶜ.ncard ≤ good₀ᶜ.ncard + far.ncard := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_union_le _ _)
    intro i hi
    by_cases h : i ∈ good₀
    · exact .inr (by by_contra h'; exact hi ⟨h, h'⟩)
    · exact .inl h
  -- the state after all good operations
  set C := cls rw f good with hC
  set A : Links α := {l | ∃ i ∈ good, l ∈ cuts (rw i)} with hA
  set A' : Links α := {l | ∃ i ∈ goodᶜ, l ∈ cuts (rw i)} with hA'
  set E' : Links α := {l | ∃ i ∈ good, l ∈ contacts (rw i)} with hE'
  set E : Links α := {l | ∃ i, l ∈ contacts (rw i)} with hE
  set G₁ : Links α := G \ (X ∪ A') with hG₁
  have hAP : A ⊆ G := by
    rintro _ ⟨i, -, v, hv, rfl⟩; exact O.sub i v hv
  have hAG : A ⊆ G₁ := by
    rintro l h
    refine ⟨hAP h, ?_⟩
    obtain ⟨i, hi, v, hv, rfl⟩ := h
    rintro (h1 | ⟨j, hj, v', hv', h1⟩)
    · exact (hg.cut i hi).1 _ (cut_mem hv) h1
    · obtain rfl := O.once i j v hv v' hv' h1
      exact hj hi
  have cl : ∀ G' : Links α, A ⊆ G' → G' ⊆ G₁ → Classes G' C := by
    intro G' h1 h2
    refine O.classes hg (fun l h => (h2 h).1) (fun l h hX => (h2 h).2 (.inl hX)) ?_ ?_
    · intro i hi l hl h; exact (h2 h).2 (.inr ⟨i, hi, hl⟩)
    · intro i hi l hl; exact h1 ⟨i, hi, hl⟩
  have hflat : ∀ r, r ∈ C.flatten ↔ ∃ i ∈ good, rw i = r := fun r => mem_cls
  have hEE : E' ⊆ E := by
    rintro l ⟨i, hi, hl⟩; exact ⟨i, hl⟩
  have hET : E' ⊆ links T := by
    rintro l ⟨i, hi, hl⟩; exact hET₀ i hi.1 l hl
  have hF₁T : G₁ \ A ⊆ links T := by
    rintro l ⟨h1, h2⟩
    refine hFT l h1.1 (fun h => h1.2 (.inl h)) fun i hi => ?_
    by_cases h : i ∈ good
    · exact h2 ⟨i, h, hi⟩
    · exact h1.2 (.inr ⟨i, h, hi⟩)
  have hEb : ∀ e f : End α, s(e, f) ∈ E' → blk e.1 = blk f.1 := by
    rintro e f ⟨i, hi, hl⟩
    by_contra h; exact hi.2 ⟨hi.1, e, f, hl, h⟩
  obtain ⟨blk', b1, b2, b3⟩ := run_blocks hT hET blk hEb hblkK hKp
  set GQ : Links α := {l | l ∈ links T ∧ ∀ e f : End α, l = s(e, f) → blk' e.1 = blk' f.1} with hGQ
  have hlost : (links T \ GQ).ncard ≤ Fintype.card α / K + 1 := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) b3
    rintro l ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩
  set F : Links α := (G₁ \ A) ∩ GQ with hF
  set GP : Links α := A ∪ F with hGP
  have hGP1 : GP ⊆ G₁ := by
    rintro l (h | h); exacts [hAG h, h.1.1]
  have hAF : Disjoint A F := Set.disjoint_left.2 fun l h1 h2 => h2.1.2 h1
  have few1 : A'.ncard ≤ goodᶜ.ncard * (B + 1) := by
    have := few_rows (B := B + 1) goodᶜ (fun i => (rw i).map cut) (fun i => by
      rw [List.length_map]; exact (O.size i).trans (Nat.le_succ _))
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) this
    rintro l ⟨i, hi, v, hv, rfl⟩
    exact ⟨i, hi, List.mem_map_of_mem hv⟩
  have few2 : E.ncard ≤ E'.ncard + goodᶜ.ncard * (B + 1) := by
    have := few_rows (B := B + 1) goodᶜ (fun i => contacts (rw i)) fun i =>
      (contacts_length _).trans ((O.size i).trans (Nat.le_succ _))
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) ((Set.ncard_union_le E' _).trans (Nat.add_le_add_left this _))
    rintro l ⟨i, h1⟩
    by_cases hi : i ∈ good
    · exact .inl ⟨i, hi, h1⟩
    · exact .inr ⟨i, hi, h1⟩
  set L : ℕ := (links P \ G).ncard + (G ∩ X).ncard + goodᶜ.ncard * (B + 1) + (Fintype.card α / K + 1) with hL
  have hLP : (links P \ GP).ncard ≤ L := by
    have h1 : links P \ GP ⊆ (((links P \ G) ∪ (G ∩ X)) ∪ A') ∪ (links T \ GQ) := by
      rintro l ⟨h0, h2⟩
      by_cases h1 : l ∈ G
      swap
      · exact .inl (.inl (.inl ⟨h0, h1⟩))
      by_cases h3 : l ∈ G₁
      · have h4 : l ∉ A := fun h => h2 (.inl h)
        exact .inr ⟨hF₁T ⟨h3, h4⟩, fun h5 => h2 (.inr ⟨⟨h3, h4⟩, h5⟩)⟩
      · by_cases h4 : l ∈ X
        · exact .inl (.inl (.inr ⟨h1, h4⟩))
        · exact .inl (.inr (by by_contra h5; exact h3 ⟨h1, by rintro (h | h); exacts [h4 h, h5 h]⟩))
    refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
    exact add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_union_le _ _) few1)) hlost
  have hp : IsPlan GP F E' C := by
    refine ⟨fun l h => .inr h, O.cls_once, fun l => ?_, fun l => ?_, fun r hr => ?_⟩
    · constructor
      · rintro ⟨h | h, h'⟩
        · obtain ⟨i, hi, v, hv, rfl⟩ := h
          exact ⟨v, List.mem_flatten.2 ⟨_, (hflat _).2 ⟨i, hi, rfl⟩, hv⟩, rfl⟩
        · exact absurd h h'
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
        obtain ⟨i, hi, rfl⟩ := (hflat r).1 hr
        have : cut v ∈ A := ⟨i, hi, cut_mem hv⟩
        exact ⟨.inl this, Set.disjoint_left.1 hAF this⟩
    · constructor
      · rintro ⟨i, hi, hl⟩; exact ⟨_, (hflat _).2 ⟨i, hi, rfl⟩, hl⟩
      · rintro ⟨r, hr, hl⟩
        obtain ⟨i, hi, rfl⟩ := (hflat r).1 hr; exact ⟨i, hi, hl⟩
    · obtain ⟨i, -, rfl⟩ := (hflat r).1 hr; exact O.ne i
  obtain ⟨q, q1, q2⟩ := hj F.ncard α P T GP GQ F E' C blk' L rfl hP hT (fun l h => hG (hGP1 h).1) (fun l h => h.1) hLP
    (hlost.trans (by omega)) hp (fun l h => h.2)
    (fun l h => ⟨hET h, fun e f hl => b1 e f (hl ▸ h)⟩) (cl GP (fun l h => .inl h) hGP1) (by simp [hC, cls])
    (fun c hc r hr => by
      obtain ⟨i, hi, rfl⟩ := (hflat r).1 (List.mem_flatten.2 ⟨c, hc, hr⟩)
      exact (O.size i).trans (Nat.le_succ _))
    (fun e f h => h.2 e f rfl) b2
  refine ⟨q, q1, ?_⟩
  set lost : ℚ := (((links P \ G).ncard : ℕ) : ℚ) with hlo
  have w1 : ((Fintype.card α / K : ℕ) : ℚ) ≤ ε₁ * n := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ hK0]
    rw [div_lt_iff₀ hε₁0] at hK
    nlinarith
  have w2 : (goodᶜ.ncard : ℚ) ≤ (good₀ᶜ.ncard : ℚ) + 2 * (ε₁ * n + 1) := by
    have : (goodᶜ.ncard : ℚ) ≤ good₀ᶜ.ncard + 2 * ((Fintype.card α / K : ℕ) + 1) := by
      exact_mod_cast hbad.trans (Nat.add_le_add_left hfar1 _)
    linarith
  have w3 : (0 : ℚ) ≤ (G ∩ X).ncard := Nat.cast_nonneg _
  have w4 : (0 : ℚ) ≤ good₀ᶜ.ncard := Nat.cast_nonneg _
  have w5 : (goodᶜ.ncard : ℚ) * b ≤ (3 * (ε₁ * n) + 2) * b := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w6 : 0 ≤ ε₁ * n := by positivity
  have w7 : ε * n = ε₁ * n * (8 * b * (c + 3)) := by rw [← hεe]; ring
  have x0 : (E'.ncard : ℚ) ≤ E.ncard := by exact_mod_cast Set.ncard_le_ncard hEE (Set.toFinite _)
  have x1 : (A.ncard : ℚ) ≤ E'.ncard + Fintype.card ι := by
    have h1 := O.contact_card good
    have h2 : good.ncard ≤ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  have x2 : n ≤ F.ncard + A.ncard + L + 1 := by
    have h1 := links_low hP
    have h2 : (links P).ncard ≤ GP.ncard + (links P \ GP).ncard := by
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      intro l hl; by_cases h : l ∈ GP; exacts [.inl h, .inr ⟨hl, h⟩]
    have h3 : GP.ncard ≤ A.ncard + F.ncard := Set.ncard_union_le _ _
    rw [hn]; exact_mod_cast (by omega : Fintype.card α ≤ F.ncard + A.ncard + L + 1)
  have x3 : (L : ℚ) ≤ lost + (5 * (ε₁ * n) + 3) * b := by
    have : (L : ℚ) = lost + (G ∩ X).ncard + goodᶜ.ncard * b + ((Fintype.card α / K : ℕ) + 1) := by
      rw [hL, hb, hlo]; push_cast; ring
    rw [this]
    nlinarith
  have x4 : (0 : ℚ) ≤ L := Nat.cast_nonneg _
  have x5 : (c + 2) * L ≤ (c + 2) * (lost + (5 * (ε₁ * n) + 3) * b) := mul_le_mul_of_nonneg_left x3 (by linarith)
  have x6 : (c + 2) * ((5 * (ε₁ * n) + 3) * b) + c ≤ ε₁ * n * (8 * b * (c + 3)) * (1 - 3 / 8) + (c + 3) * (8 * b) := by
    have a1 : 0 ≤ ε₁ * n * b := by positivity
    have a3 : c ≤ c * b := by nlinarith
    nlinarith
  have x7 : ε₁ * n * (8 * b * (c + 3)) * (1 - 3 / 8) = ε * n * (5 / 8) := by rw [w7]; ring
  have x8 : 0 ≤ ε * n := by positivity
  change (q : ℚ) ≤ 2 * (n - F.ncard) - E'.ncard + c * (L + 1) + ε / 4 * n + D at q2
  have x9 : (c + 2) * (L : ℚ) = c * (L + 1) + 2 * L - c := by ring
  rw [mul_add (c + 2) lost] at x5
  linarith

end Pancake.FT.Scat
