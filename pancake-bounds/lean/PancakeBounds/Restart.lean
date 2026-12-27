import PancakeBounds.RestartSched

/-!
# Restart: local gains and a mixed bound give a constant below 4/3

* `Mixed A W`: at most `A` flips for every unsigned pancake and `W` for every signed one. `Mixed (4/3) 2` is proved in `LayoutWeight`; it is
  not proved for `A = 4/3` and a smaller `W`.
* `SiteGain w` (NOT proved): every stack has sites that work in every order and whose total gain is linear, when a signed pancake
  has the weight `4/3 + w`.
* `restart`: `Mixed (4/3) (4/3 + w)` and `SiteGain w` give a constant below `4/3` for all stacks.

First the sites are carried out, up to a few of them (`go_near`); the stack `T` reached, which may be chosen, keeps all links of `P` that the sites do not cut,
so this costs only about one flip for every contact and two for every row. The links made are glued, and the mixed bound is applied from scratch.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Restart
open Pancake.Rows Pancake.FT.Game Finset

variable {α : Type}

/-- At most `A` flips for every unsigned and `W` for every signed pancake. The pancakes of `S` have a fixed sign in `Q`. -/
def Mixed (A W : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ C : ℚ, ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α), Full P → Full Q →
    ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
      (k : ℚ) ≤ (A + ε) * (Sᶜ).ncard + (W + ε) * S.ncard + C

/-- the same, only for stacks without a common link; `mixed_of_free` -/
def MixedFree (A W : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ C : ℚ, ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α), Full P → Full Q →
    (∀ e f, Fit S Q e f → s(e, f) ∉ links P) → ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
      (k : ℚ) ≤ (A + ε) * (Sᶜ).ncard + (W + ε) * S.ncard + C

/-- pancakes with an end in a link of `E` -/
def touched (E : Links α) : Set α := {a | ∃ l ∈ E, ∃ b, (a, b) ∈ l}

/-- places where `P` and `Q` have the same two pancakes next to each other; the signs of `Q` are free -/
def common (P Q : Stack α) : Links α := {l | l ∈ links P ∧ ∃ e f, l = s(e, f) ∧ Fit ∅ Q e f}

/-- **Sites with a linear gain.** `ops` are the sites, `E` their contacts, `F` the links of `P` that are never cut. The sites work in
every order. A block of `k` pancakes that the sites make counts `(k - 1)/3 - w`, every row costs `2`. Every
common link of `P` and `Q` may spoil a bounded number of sites. -/
def SiteGain (w : ℚ) : Prop := ∃ (B : ℕ) (η D : ℚ), 0 < η ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (P Q : Stack α),
  Full P → Full Q → ∃ (F E : Links α) (ops : List (List (Row α))),
    IsPlan (links P) F E ops ∧ (∀ o ∈ ops, o ≠ [] ∧ o.flatten.length ≤ B) ∧
    (∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll (links P) ops'.flatten) ∧
    (∀ l ∈ E, ∃ e f, l = s(e, f) ∧ Fit ∅ Q e f) ∧
    η * Fintype.card α ≤ (1 / 3 + w) * E.ncard - w * (touched E).ncard - 2 * ops.flatten.length
      + D * ((common P Q).ncard + 1)

/-! ### From `P` to a stack with the new links -/

theorem links_low [Fintype α] [DecidableEq α] {P : Stack α} (hP : Full P) : Fintype.card α ≤ (links P).ncard + 1 := by
  classical
  have h1 : Fintype.card α = P.length := by
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hP.1, ← card_univ]
    congr 1; ext a; simp [show a ∈ P.map Prod.fst from hP.2 a, -List.mem_map]
  have h2 := card_rel (A := ((Finset.range (P.length - 1) : Finset ℕ) : Set ℕ)) (B := links P) (Set.toFinite _)
    (fun q l => ∃ A x y B, P = A ++ x :: y :: B ∧ l = s(lower x, y) ∧ q = A.length) (by
      intro q hq
      rw [coe_range, Set.mem_Iio] at hq
      have e : P = P.take q ++ P[q] :: P[q + 1] :: P.drop (q + 2) := by
        rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop]
      exact ⟨_, links_iff.2 ⟨_, _, _, _, e, rfl⟩, _, _, _, _, e, rfl, by simp; omega⟩) (by
      rintro q q' l - - ⟨A, x, y, B, a1, a2, rfl⟩ ⟨A', x', y', B', b1, b2, rfl⟩
      have low : ∀ {A x y B A' x' y' B'}, P = A ++ x :: y :: B → P = A' ++ x' :: y' :: B' → x.1 = x'.1 →
          A.length = A'.length := by
        intro A x y B A' x' y' B' h h' e
        rw [← idx_of hP h, ← idx_of hP h', e]
      rcases Sym2.eq_iff.1 (a2.symm.trans b2) with ⟨h, -⟩ | ⟨h, h'⟩
      · have h := congrArg Prod.fst h
        exact low a1 b1 h
      · have h := congrArg Prod.fst h
        have h' := congrArg Prod.fst h'
        have c1 := idx_of hP a1
        have c2 := idx_of hP (A := A ++ [x]) (B := B) (x := y) (by simp [a1])
        have c3 := idx_of hP b1
        have c4 := idx_of hP (A := A' ++ [x']) (B := B') (x := y') (by simp [b1])
        have d1 : x.1 = y'.1 := h
        have d2 : y.1 = x'.1 := h'
        rw [d1, c4] at c1; rw [d2, c3] at c2
        simp at c1 c2; omega)
  rw [Set.ncard_coe_finset, card_range] at h2
  omega

/-- **The end of the sites.** The sites, carried out in the order given, lead to a stack with the links that are kept and the contacts. -/
theorem sites_end {P : Stack α} {G F E : Links α} {ops : List (List (Row α))} (hP : Full P) (hG : G ⊆ links P) (hp : IsPlan G F E ops)
    (hw : WorkAll G ops.flatten) : ∃ T, Full T ∧ F ⊆ links T ∧ E ⊆ links T := by
  have hn : ∀ r ∈ ops.flatten, (r.map cut).Nodup := fun r hr =>
    List.Nodup.sublist ((List.sublist_flatten_of_mem hr).map _) hp.once
  obtain ⟨T, hT, hTr⟩ := workAll_real hw hn ⟨P, hP, hG⟩
  rw [performAll_eq (hP.matching.mono hG) ops.flatten (fun r hr l ⟨v, hv, e⟩ =>
    ((hp.all l).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, e⟩).1) hn] at hTr
  refine ⟨T, hT, fun l hl => hTr (.inl ⟨hp.keep hl, fun r hr ⟨v, hv, e⟩ => ?_⟩), fun l hl => hTr (.inr ((hp.contacts l).1 hl))⟩
  exact ((hp.all l).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, e⟩).2 hl

set_option maxHeartbeats 2000000 in
/-- **The sites are cheap.** `T` is any stack with the links `F` that the sites keep and the contacts `E`; so the direction of each
piece of `T` may be chosen. The sites are planned on the links `G` of `P`. Up to `ε n + C`, a contact costs one flip, a row two, and
a link of `P` outside `G` a bounded number `c₀`. -/
theorem go_near : ∃ c₀ : ℚ, 0 ≤ c₀ ∧ ∀ (B : ℕ) (ε : ℚ), 0 < ε → ∃ C : ℚ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α]
    (P T : Stack α) (G F E : Links α) (ops : List (List (Row α))), Full P → G ⊆ links P → Full T → IsPlan G F E ops →
    (∀ o ∈ ops, o ≠ [] ∧ o.flatten.length ≤ B) →
    (∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll G ops'.flatten) → F ⊆ links T → E ⊆ links T →
    ∃ q : ℕ, SReach q P T ∧
      (q : ℚ) ≤ E.ncard + 2 * ops.flatten.length + c₀ * (links P \ G).ncard + ε * Fintype.card α + C := by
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
  obtain ⟨m, hsch⟩ := exists_good (B + 1) ε₁ hε₁0
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε₁)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKp : 0 < K := by exact_mod_cast hK0
  obtain ⟨D, hD, hj⟩ := hj (B + 1) (K + K) (m * (B + 1)) (ε / 4) (by linarith)
  refine ⟨(c + 3) * (8 * b) + D + 4, by positivity, fun α _ _ P T G F₀ E ops hP hG hT hplan hsz hord hFT hET₀ => ?_⟩
  set n : ℚ := (Fintype.card α : ℚ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hfit : ∀ l ∈ E, ∃ e f, l = s(e, f) ∧ Fit Set.univ T e f := by
    intro l hl
    induction l with
    | h e f =>
      rcases (mem_links_iff hT).1 (hET₀ hl) with h | h
      · exact ⟨e, f, rfl, h⟩
      · exact ⟨f, e, Sym2.eq_swap, h⟩
  have O : Ops G ops (B + 1) := ⟨⟨P, hP, hG⟩, hplan.once, fun v hv => ((hplan.all _).2 ⟨v, hv, rfl⟩).1,
    hplan.nonempty, fun o h => (hsz o h).2.trans (Nat.le_succ B), hord⟩
  obtain ⟨X, f, good₀, hg₀, hcount⟩ := hsch α P G ops hP hG O fun o h => (hsz o h).1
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
  set far : Set (Fin ops.length) := {i | ∃ r ∈ ops[i], ∃ e f, s(e, f) ∈ contacts r ∧ blk e.1 ≠ blk f.1} with hfar
  have hfar1 : far.ncard ≤ 2 * (Fintype.card α / K + 1) := by
    have h1 : far.ncard ≤ (cr ×ˢ (Set.univ : Set Bool)).ncard := by
      refine card_rel (Set.toFinite _) (fun i x => ∃ v ∈ ops[i].flatten, IsEnd x v) ?_ ?_
      · rintro i ⟨r, hr, e, f, h1, h2⟩
        obtain ⟨e', f', h3, h4⟩ := hfit _ ((hplan.contacts _).2 ⟨r, O.row_mem hr, h1⟩)
        have h5 : blk e'.1 ≠ blk f'.1 := by
          rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2
          · exact h2.symm
        rw [h3] at h1
        obtain ⟨⟨v, hv, h6⟩, -⟩ := contact_ends h1
        exact ⟨e', ⟨⟨f'.1, h4.1, h5⟩, trivial⟩, v, List.mem_flatten.2 ⟨r, hr, hv⟩, h6⟩
      · rintro i j x - - ⟨v, hv, h1⟩ ⟨v', hv', h2⟩
        exact O.end_op hv hv' h1 h2
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h1
    omega
  set good : Set (Fin ops.length) := good₀ \ far with hgood
  have hg : Good ops G X f good := ⟨fun i hi => hg₀.cut i hi.1, fun i hi => hg₀.apart i hi.1⟩
  have hbad : goodᶜ.ncard ≤ good₀ᶜ.ncard + far.ncard := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_union_le _ _)
    intro i hi
    by_cases h : i ∈ good₀
    · exact .inr (by by_contra h'; exact hi ⟨h, h'⟩)
    · exact .inl h
  -- the state after all good operations
  set C := cls ops (B + 1) f good with hC
  set A : Links α := {l | ∃ i ∈ good, ∃ r ∈ ops[i], l ∈ cuts r} with hA
  set A' : Links α := {l | ∃ i ∈ goodᶜ, ∃ r ∈ ops[i], l ∈ cuts r} with hA'
  set E' : Links α := {l | ∃ i ∈ good, ∃ r ∈ ops[i], l ∈ contacts r} with hE'
  set G₁ : Links α := G \ (X ∪ A') with hG₁
  have hAP : A ⊆ G := by
    rintro _ ⟨i, -, r, hr, v, hv, rfl⟩; exact O.cut_in hr hv
  have hAG : A ⊆ G₁ := by
    rintro l h
    refine ⟨hAP h, ?_⟩
    obtain ⟨i, hi, r, hr, v, hv, rfl⟩ := h
    rintro (h1 | ⟨j, hj, r', hr', v', hv', h1⟩)
    · exact (hg.cut i hi r hr).1 _ (cut_mem hv) h1
    · obtain ⟨k, hk⟩ := exists_rowAt hr
      obtain ⟨k', hk'⟩ := exists_rowAt hr'
      obtain rfl := (rowAt_unique O.once hk hk' hv hv' h1).1
      exact hj hi
  have cl : ∀ G' : Links α, A ⊆ G' → G' ⊆ G₁ → Classes G' C := by
    intro G' h1 h2
    refine O.classes (Nat.succ_pos B) hg (fun l h => (h2 h).1) (fun l h hX => (h2 h).2 (.inl hX)) ?_ ?_
    · intro i hi r hr l hl h; exact (h2 h).2 (.inr ⟨i, hi, r, hr, hl⟩)
    · intro i hi r hr l hl; exact h1 ⟨i, hi, r, hr, hl⟩
  have hflat : ∀ r, r ∈ C.flatten ↔ ∃ i ∈ good, r ∈ ops[i] := fun r => O.mem_cls
  have hrC : ∀ r ∈ C.flatten, r ∈ ops.flatten := fun r hr => by
    obtain ⟨i, -, h⟩ := (hflat r).1 hr; exact O.row_mem h
  have hEE : E' ⊆ E := by
    rintro l ⟨i, hi, r, hr, hl⟩; exact (hplan.contacts l).2 ⟨r, O.row_mem hr, hl⟩
  have hET : E' ⊆ links T := hEE.trans hET₀
  have hF₁T : G₁ \ A ⊆ links T := by
    rintro l ⟨h1, h2⟩
    refine hFT ?_
    by_contra h3
    obtain ⟨v, hv, h4⟩ := (hplan.all l).1 ⟨h1.1, h3⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    obtain ⟨i, k, hk⟩ := mem_ops.1 hr
    by_cases hi : i ∈ good
    · exact h2 ⟨i, hi, r, hk.mem, v, hv, h4⟩
    · exact h1.2 (.inr ⟨i, hi, r, hk.mem, v, hv, h4⟩)
  have hEb : ∀ e f : End α, s(e, f) ∈ E' → blk e.1 = blk f.1 := by
    rintro e f ⟨i, hi, r, hr, hl⟩
    by_contra h; exact hi.2 ⟨r, hr, e, f, hl, h⟩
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
    have := O.few goodᶜ (fun r => r.map cut) (fun o => by rw [List.flatMap_def, ← List.map_flatten, List.length_map])
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) this
    rintro l ⟨i, hi, r, hr, v, hv, rfl⟩
    exact ⟨i, hi, r, hr, List.mem_map_of_mem hv⟩
  have few2 : E.ncard ≤ E'.ncard + goodᶜ.ncard * (B + 1) := by
    have := O.few goodᶜ contacts flatMap_contacts_length
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) ((Set.ncard_union_le E' _).trans (Nat.add_le_add_left this _))
    intro l hl
    obtain ⟨r, hr, h1⟩ := (hplan.contacts l).1 hl
    obtain ⟨i, k, hk⟩ := mem_ops.1 hr
    by_cases hi : i ∈ good
    · exact .inl ⟨i, hi, r, hk.mem, h1⟩
    · exact .inr ⟨i, hi, r, hk.mem, h1⟩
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
    refine ⟨fun l h => .inr h, O.cls_once, fun l => ?_, fun l => ?_, fun r hr => O.ne r (hrC r hr)⟩
    · constructor
      · rintro ⟨h | h, h'⟩
        · obtain ⟨i, hi, r, hr, v, hv, rfl⟩ := h
          exact ⟨v, List.mem_flatten.2 ⟨r, (hflat r).2 ⟨i, hi, hr⟩, hv⟩, rfl⟩
        · exact absurd h h'
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
        obtain ⟨i, hi, hr⟩ := (hflat r).1 hr
        have : cut v ∈ A := ⟨i, hi, r, hr, cut_mem hv⟩
        exact ⟨.inl this, Set.disjoint_left.1 hAF this⟩
    · constructor
      · rintro ⟨i, hi, r, hr, hl⟩; exact ⟨r, (hflat r).2 ⟨i, hi, hr⟩, hl⟩
      · rintro ⟨r, hr, hl⟩
        obtain ⟨i, hi, hr⟩ := (hflat r).1 hr; exact ⟨i, hi, r, hr, hl⟩
  obtain ⟨q, q1, q2⟩ := hj F.ncard α P T GP GQ F E' C blk' L rfl hP hT (fun l h => hG (hGP1 h).1) (fun l h => h.1) hLP
    (hlost.trans (by omega)) hp (fun l h => h.2)
    (fun l h => ⟨hET h, fun e f hl => b1 e f (hl ▸ h)⟩) (cl GP (fun l h => .inl h) hGP1) (by simp [hC, cls])
    (fun c hc r hr => by
      obtain ⟨i, hi, h⟩ := (hflat r).1 (List.mem_flatten.2 ⟨c, hc, hr⟩)
      refine le_trans ?_ (O.size _ (List.getElem_mem i.2))
      exact (List.sublist_flatten_of_mem h).length_le)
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
  have x1 : (A.ncard : ℚ) ≤ E'.ncard + ops.flatten.length := by exact_mod_cast O.contact_card good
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

/-! ### Gluing the links that were made -/

theorem mem_touched {E : Links α} {x y : End α} (h : s(x, y) ∈ E) : x.1 ∈ touched E := ⟨_, h, x.2, by simp⟩

theorem touched_mono {E E' : Links α} (h : E ⊆ E') : touched E ⊆ touched E' := by
  rintro a ⟨l, h1, h2⟩; exact ⟨l, h h1, h2⟩

theorem touched_card [Fintype α] [DecidableEq α] (E : Links α) : (touched E).ncard ≤ 2 * E.ncard := by
  classical
  have h : touched E ⊆ ((E.toFinite.toFinset.biUnion fun l => l.toFinset.image Prod.fst : Finset α) : Set α) := by
    rintro a ⟨l, h1, b, h2⟩
    simp only [coe_biUnion, Set.mem_iUnion]
    exact ⟨l, by simpa using h1, by
      rw [mem_coe, mem_image]; exact ⟨(a, b), by simpa using h2, rfl⟩⟩
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card E, mul_comm]
  refine card_biUnion_le_card_mul _ _ _ fun l _ => card_image_le.trans ?_
  induction l with
  | h x y => rw [Sym2.toFinset_mk_eq]; exact card_le_two

/-- the cost of a stack in which the links `E` are glued already -/
theorem glue_common {a w C : ℚ} (h : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α), Full P →
      Full Q → ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
        (k : ℚ) ≤ a * Fintype.card α + w * S.ncard + C) (hw : 0 ≤ w) :
    ∀ (j : ℕ) (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α) (E : Links α), E.ncard = j →
      Full P → Full Q → E ⊆ links P → E ⊆ links Q → ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
        (k : ℚ) ≤ a * (Fintype.card α - j) + w * ((S ∪ touched E).ncard - j) + C := by
  classical
  intro j
  induction j with
  | zero =>
    intro α _ _ S P Q E h0 hP hQ _ _
    obtain ⟨k, Q', h1, h2, h3⟩ := h α S P Q hP hQ
    refine ⟨k, Q', h1, h2, h3.trans ?_⟩
    have : (S.ncard : ℚ) ≤ (S ∪ touched E).ncard := by
      exact_mod_cast Set.ncard_le_ncard Set.subset_union_left (Set.toFinite _)
    have := mul_le_mul_of_nonneg_left this hw
    push_cast; linarith
  | succ j ih =>
    intro α _ _ S P Q E h0 hP hQ hEP hEQ
    obtain ⟨l, hl⟩ : E.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    induction l with
    | h e f =>
      have h1 := hEP hl
      have h2 := hEQ hl
      have hne := link_ne hP h1
      have hc : (dn e f hne E).ncard = j := by
        rw [dn_card fun m a1 a2 => av_link hP.matching h1 (hEP a1) a2, Set.ncard_sdiff_singleton_of_mem hl]; omega
      set S' : Set {a // a ≠ f.1} := {i | i.1 ∈ S ∨ i.1 = e.1} with hS'
      obtain ⟨k, R, r1, r2, r3⟩ := ih {a // a ≠ f.1} S' (del f P) (del f Q) (dn e f hne E) hc (del_full hP)
        (del_full hQ) ((dn_mono hEP).trans (links_del hP h1)) ((dn_mono hEQ).trans (links_del hQ h2))
      refine ⟨k, flat (yy e f) R, ?_, ?_, r3.trans ?_⟩
      · have := turned_flat (S := S) (S' := S') (yy e f) (fun i hi => ⟨i.1, fun h => hi (.inl h),
          ite_eq_right fun h => hi (.inr h)⟩) r1
        rwa [flat_del hQ h2] at this
      · have := Burnt.reach_flat (yy e f) r2
        rwa [flat_del hP h1] at this
      · have c1 : (Fintype.card {a // a ≠ f.1} : ℚ) + 1 = Fintype.card α := by exact_mod_cast card_ne f.1
        have hf : f.1 ∈ S ∪ touched E := .inr (mem_touched (x := f) (y := e) (by rwa [Sym2.eq_swap]))
        have c2 : (S' ∪ touched (dn e f hne E)).ncard + 1 ≤ (S ∪ touched E).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_sdiff_singleton_add_one hf (Set.toFinite _)]
          refine Nat.add_le_add_right (Set.ncard_le_ncard ?_ (Set.toFinite _)) 1
          rintro _ ⟨i, hi, rfl⟩
          refine ⟨?_, i.2⟩
          rcases hi with (hi | hi) | ⟨l, ⟨m, a1, a2, rfl⟩, b, a3⟩
          · exact .inl hi
          · rw [hi]; exact .inr (mem_touched hl)
          · obtain ⟨x, a4, a5⟩ := Sym2.mem_map.1 a3
            obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 a4
            by_cases hx : x.1 = f.1
            · rw [ps_eq hx] at a5
              have : i.1 = e.1 := (congrArg (fun z => z.1.1) a5).symm
              rw [this]; exact .inr (mem_touched hl)
            · rw [ps_ne hx] at a5
              have : i.1 = x.1 := (congrArg (fun z => z.1.1) a5).symm
              rw [this]; exact .inr (mem_touched a1)
        have c2 : ((S' ∪ touched (dn e f hne E)).ncard : ℚ) + 1 ≤ (S ∪ touched E).ncard := by exact_mod_cast c2
        have := mul_le_mul_of_nonneg_left (show ((S' ∪ touched (dn e f hne E)).ncard : ℚ) - j ≤
          (S ∪ touched E).ncard - ((j + 1 : ℕ) : ℚ) by push_cast; linarith) hw
        have c3 : (Fintype.card {a // a ≠ f.1} : ℚ) - j = Fintype.card α - ((j + 1 : ℕ) : ℚ) := by push_cast; linarith
        rw [c3]; linarith

/-! ### The two forms of the mixed bound -/

theorem card_split [Fintype α] (S : Set α) : ((Sᶜ).ncard : ℚ) = Fintype.card α - S.ncard := by
  have := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at this
  have : (S.ncard : ℚ) + (Sᶜ).ncard = Fintype.card α := by exact_mod_cast this
  linarith

theorem Mixed.free {A W : ℚ} (h : Mixed A W) : MixedFree A W := fun ε hε => by
  obtain ⟨C, h⟩ := h ε hε
  exact ⟨C, fun α _ _ S P Q hP hQ _ => h α S P Q hP hQ⟩

/-- common links can be glued -/
theorem mixed_of_free {A W : ℚ} (h1 : A ≤ W) (h2 : W ≤ 2 * A) (h : MixedFree A W) : Mixed A W := by
  classical
  intro ε hε
  obtain ⟨C, h⟩ := h ε hε
  refine ⟨C, ?_⟩
  have main : ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n → ∀ (S : Set α) (P Q : Stack α),
      Full P → Full Q → ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
        (k : ℚ) ≤ (A + ε) * n + (W - A) * S.ncard + C := by
    intro n
    have free : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α), Full P → Full Q →
        (∀ e f, Fit S Q e f → s(e, f) ∉ links P) → ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
          (k : ℚ) ≤ (A + ε) * Fintype.card α + (W - A) * S.ncard + C := by
      intro α _ _ S P Q hP hQ hd
      obtain ⟨k, Q', a1, a2, a3⟩ := h α S P Q hP hQ hd
      refine ⟨k, Q', a1, a2, a3.trans (le_of_eq ?_)⟩
      rw [card_split]; ring
    induction n with
    | zero =>
      intro α _ _ hα S P Q hP hQ
      have : IsEmpty α := Fintype.card_eq_zero_iff.1 hα
      have := free α S P Q hP hQ fun e => isEmptyElim e.1
      rwa [hα] at this
    | succ n ih =>
      intro α _ _ hα S P Q hP hQ
      by_cases hd : ∀ e f, Fit S Q e f → s(e, f) ∉ links P
      · have := free α S P Q hP hQ hd
        rwa [hα] at this
      · push Not at hd
        obtain ⟨e, f, h3, h4⟩ := hd
        obtain ⟨c₀, S', P', Q', b1, b2, b3, b4⟩ := glue_free hP hQ h4 h3
        obtain ⟨m, R, r1, r2, r3⟩ := ih _ (by have := card_ne (α := α) c₀; omega) S' P' Q' b1 b2
        obtain ⟨R', r4, r5⟩ := b4 m R r1 r2
        refine ⟨m, R', r4, r5, r3.trans ?_⟩
        have b3 : (S'.ncard : ℚ) ≤ S.ncard + 1 := by exact_mod_cast b3
        have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ W - A by linarith)
        push_cast; linarith
  intro α _ _ S P Q hP hQ
  obtain ⟨k, Q', a1, a2, a3⟩ := main _ α rfl S P Q hP hQ
  refine ⟨k, Q', a1, a2, a3.trans (le_of_eq ?_)⟩
  rw [card_split]; ring

/-! ### The composition -/

theorem P_of_reach {n : ℕ} {b : ℚ} (h : ∀ P Q : Stack (Fin n), Full P → Full Q →
    ∃ (m : ℕ) (Q' : Stack (Fin n)), Turned ∅ Q Q' ∧ SReach m P Q' ∧ (m : ℚ) ≤ b) : (Pancake.P n : ℚ) ≤ b := by
  have key : ∀ s : List ℕ, s.Perm (List.range n) → SortsIn n ⌊b⌋₊ s := by
    intro s hs
    have hlt : ∀ a ∈ s, a < n := fun a ha => List.mem_range.1 (hs.mem_iff.1 ha)
    let T : Stack (Fin n) := s.attach.map fun a => (⟨a.1, hlt a.1 a.2⟩, true)
    have e1 : (T.map Prod.fst).map Fin.val = s := by simp [T, Function.comp_def]
    have hT : Full T := by
      refine ⟨List.Nodup.of_map Fin.val (e1 ▸ hs.nodup_iff.2 List.nodup_range), fun a => ?_⟩
      have : a.val ∈ (T.map Prod.fst).map Fin.val := by rw [e1]; exact hs.mem_iff.2 (List.mem_range.2 a.2)
      obtain ⟨b, h1, h2⟩ := List.mem_map.1 this
      rwa [← Fin.ext h2]
    obtain ⟨m, Q', h1, h2, h3⟩ := h T (sorted n) hT (sorted_full n)
    obtain ⟨ks, h4, h5⟩ := h2.reach
    refine ⟨ks, h4.trans (Nat.le_floor h3), ?_⟩
    have h6 := flips_map Fin.val ks (T.map Prod.fst)
    rw [e1, h5, h1.map_fst] at h6
    rw [h6]; simp [sorted, Function.comp_def]
  have h0 : 0 ≤ b := by
    obtain ⟨m, _, _, _, h3⟩ := h _ _ (sorted_full n) (sorted_full n)
    exact (Nat.cast_nonneg m).trans h3
  exact (Nat.cast_le.2 (P_le key)).trans (Nat.floor_le h0)

/-- **Restart.** The mixed bound and sites with a linear gain give a constant below `4/3`. `SiteGain` is open. The mixed bound is
proved for `w = 2/3` (`Lay.mixed_two`) and open for smaller `w`. -/
theorem restart {w : ℚ} (hw : 0 ≤ w) (hw' : w < 4 / 3) (hM : MixedFree (4 / 3) (4 / 3 + w)) (hE : SiteGain w) :
    ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ) * n + C := by
  classical
  obtain ⟨B, η, D, hη, hE⟩ := hE
  set D' := max D 0 with hD'
  have hD0 : 0 ≤ D' := le_max_right _ _
  have hD1 : D ≤ D' := le_max_left _ _
  set θ := η / (2 * (D' + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : D' * θ ≤ η / 2 := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  set d := min ((4 / 3 - w) * θ) (η / 2) with hd
  have hd0 : 0 < d := lt_min (mul_pos (by linarith) hθ0) (by linarith)
  obtain ⟨c₀, -, near⟩ := go_near
  obtain ⟨C₁, hC₁, near⟩ := near B (d / 8) (by linarith)
  obtain ⟨C₂, mix⟩ := mixed_of_free (by linarith) (by linarith) hM (d / 8) (by linarith)
  have glue := glue_common (a := 4 / 3 + d / 8) (w := w) (C := C₂) (fun α _ _ S P Q hP hQ => by
    obtain ⟨k, Q', a1, a2, a3⟩ := mix α S P Q hP hQ
    refine ⟨k, Q', a1, a2, a3.trans (le_of_eq ?_)⟩
    rw [card_split]; ring) hw
  refine ⟨d / 2, by linarith, max C₂ 0 + 4 * C₁ + D', fun n => P_of_reach fun P Q hP hQ => ?_⟩
  have hC₂ : C₂ ≤ max C₂ 0 := le_max_left _ _
  have hC₂' : 0 ≤ max C₂ 0 := le_max_right _ _
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have dn1 : 0 ≤ d * n := by positivity
  set E₀ := common P Q with hE₀
  by_cases hc : θ * n ≤ E₀.ncard
  · -- many common links: they are glued at once
    obtain ⟨Q₁, q1, q2⟩ := read_signs (S := ∅) (E := E₀) hP hQ (fun l h => h.1) fun l h => h.2
    obtain ⟨k, Q', a1, a2, a3⟩ := glue _ (Fin n) ∅ P Q₁ E₀ rfl hP (q1.full hQ) (fun l h => h.1) q2
    refine ⟨k, Q', q1.trans a1, a2, a3.trans ?_⟩
    rw [Set.empty_union, Fintype.card_fin]
    have t1 : ((touched E₀).ncard : ℚ) ≤ 2 * E₀.ncard := by exact_mod_cast touched_card E₀
    have t2 := mul_le_mul_of_nonneg_left (show ((touched E₀).ncard : ℚ) - E₀.ncard ≤ E₀.ncard by linarith) hw
    have t3 := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 / 3 - w by linarith)
    have t4 : d * n ≤ (4 / 3 - w) * θ * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn
    have t5 : (0 : ℚ) ≤ d / 8 * E₀.ncard := by positivity
    have e : (4 / 3 - w) * (θ * n) = (4 / 3 - w) * θ * n := by ring
    rw [e] at t3
    nlinarith
  · push Not at hc
    obtain ⟨F, E, ops, h1, h2, h3, h4, h5⟩ := hE (Fin n) P Q hP hQ
    obtain ⟨T, a1, a3, a2⟩ := sites_end hP subset_rfl h1 (h3 _ (.refl _))
    obtain ⟨q, a4, a6⟩ := near (Fin n) P T _ F E ops hP subset_rfl a1 h1 h2 h3 a3 a2
    obtain ⟨Q₁, q1, q2⟩ := read_signs (S := ∅) (E := E) a1 hQ a2 h4
    obtain ⟨k, Q', b1, b2, b3⟩ := glue _ (Fin n) ∅ T Q₁ E rfl a1 (q1.full hQ) a2 q2
    refine ⟨q + k, Q', q1.trans b1, a4.trans' b2, ?_⟩
    rw [Fintype.card_fin] at h5 a6 b3
    rw [Set.sdiff_self, Set.ncard_empty, Nat.cast_zero, mul_zero, add_zero] at a6
    rw [Set.empty_union] at b3
    have t3 : D * ((E₀.ncard : ℚ) + 1) ≤ η / 2 * n + D' := by
      have x1 : D * ((E₀.ncard : ℚ) + 1) ≤ D' * (E₀.ncard + 1) := mul_le_mul_of_nonneg_right hD1 (by positivity)
      have x2 : D' * (E₀.ncard : ℚ) ≤ D' * (θ * n) := mul_le_mul_of_nonneg_left hc.le hD0
      have x3 : D' * (θ * n) ≤ η / 2 * n := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hθ1 hn
      linarith
    have t4 : d * n ≤ η / 2 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn
    have t7 : (0 : ℚ) ≤ d / 8 * E.ncard := by positivity
    push_cast
    have e1 : (4 / 3 + d / 8) * ((n : ℚ) - E.ncard) = 4 / 3 * n - 4 / 3 * E.ncard + d / 8 * n - d / 8 * E.ncard := by ring
    rw [e1] at b3
    linarith

/-- the case where a signed pancake costs `5/3`, as for burnt pancakes -/
theorem restart_five_thirds (hM : Mixed (4 / 3) (5 / 3)) (hE : SiteGain (1 / 3)) :
    ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ) * n + C :=
  restart (by norm_num) (by norm_num) (by norm_num; exact hM.free) hE

/-- the case where a signed pancake costs `2` -/
theorem restart_two (hM : Mixed (4 / 3) 2) (hE : SiteGain (2 / 3)) :
    ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ) * n + C :=
  restart (by norm_num) (by norm_num) (by norm_num; exact hM.free) hE

end Pancake.FT.Restart
