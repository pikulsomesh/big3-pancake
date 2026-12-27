import PancakeBounds.GameSigns
import PancakeBounds.BurntFiveThirds
import PancakeBounds.Lower

/-!
# A one-sided game for ordinary pancakes

`Playable δ` says that the first plan alone can make many links of the second stack, in a bounded number of classes.
`upper_of_playable`: then `P n ≤ (4/3 - δ + ε) n + C`. So a proof of `Playable δ` for some `δ > 0` would beat `4/3`.
That is NOT proved: `GameConjecture` is only a statement. Proved are `playable_neg` (`δ = -1/3`) and that `δ ≤ 1/4` is
necessary (`playable_le`).
-/

namespace Pancake.FT.Game
open Pancake.Rows

variable {α : Type}

/-- One play. The pancakes of `S` have a fixed sign in `Q`, the others do not. `GP` are the links of `P` that are cut,
`E` the links of `Q` that are made, `C` the classes, `blk` the blocks of `Q`. No signs of `Q` have to be chosen. -/
structure Play (S : Set α) (P Q : Stack α) (B m K : ℕ) (GP E : Links α) (C : List (List (Row α))) (blk : α → ℕ) :
    Prop where
  sub : GP ⊆ links P
  /-- every link of `GP` is cut once, and `E` are the contacts -/
  plan : IsPlan GP ∅ E C
  /-- in every class the rows work and use different pieces -/
  cls : Classes GP C
  num : C.length ≤ m
  size : ∀ c ∈ C, ∀ r ∈ c, r.length ≤ B
  /-- every contact joins neighbours of `Q` in one block, with the right signs in `S` -/
  fit : ∀ l ∈ E, ∃ e f, l = s(e, f) ∧ Fit S Q e f ∧ blk e.1 = blk f.1
  small : ∀ c, {a | blk a = c}.ncard ≤ K

/-- **The game can be played with waste `1/3 - δ`.** `P` and `Q` have no common link, for no choice of the free signs.
A pancake of `S` stands for at least two pancakes that were glued, so it counts twice on the right side.
`ε n + D` places in `P` and `Q` may be given up. -/
def Playable (δ : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ (B m K : ℕ) (D : ℚ), ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α),
    Full P → Full Q → (∀ e f, Fit S Q e f → s(e, f) ∉ links P) →
    ∃ (GP E : Links α) (C : List (List (Row α))) (blk : α → ℕ), Play S P Q B m K GP E C blk ∧
      ((links P \ GP).ncard : ℚ) ≤ ε * Fintype.card α + D ∧
      ({a | ∃ b, Below Q a b ∧ blk a ≠ blk b}.ncard : ℚ) ≤ ε * Fintype.card α + D ∧
      2 * (Fintype.card α : ℚ) ≤ E.ncard + (4 / 3 - δ + ε) * (Fintype.card α + S.ncard) + D

/-- A conjecture, NOT proved: the game can be played with waste below one third. -/
def GameConjecture : Prop := ∃ δ : ℚ, 0 < δ ∧ Playable δ

/-! ### From a play to flips -/

theorem classes_realize : ∀ {C : List (List (Row α))} {G : Links α}, Classes G C → (C.flatten.flatten.map cut).Nodup →
    (∃ T, Full T ∧ Realizes T G) → ∃ T, Full T ∧ Realizes T (performAll G C.flatten)
  | [], _, _, _, h => h
  | c :: C, G, hC, hn, h => by
    rw [List.flatten_cons, List.flatten_append, List.map_append, List.nodup_append] at hn
    have := classes_realize hC.2 hn.2.1 (class_realize hC.1 hn.1 h)
    simpa [performAll, List.foldl_append] using this

theorem Play.real {S : Set α} {P Q : Stack α} {B m K : ℕ} {GP E : Links α} {C : List (List (Row α))} {blk : α → ℕ}
    (h : Play S P Q B m K GP E C blk) (hP : Full P) : ∃ T, Full T ∧ E ⊆ links T := by
  obtain ⟨T, h1, h2⟩ := classes_realize h.cls h.plan.once ⟨P, hP, h.sub⟩
  refine ⟨T, h1, fun l hl => h2 ?_⟩
  obtain ⟨r, hr, h3⟩ := (h.plan.contacts l).1 hl
  have hS := plan_sep h.plan
  rw [performAll_eq (hP.matching.mono h.sub) _ hS.sub hS.nd]
  exact .inr ⟨r, hr, h3⟩

theorem lost_le [Fintype α] {Q : Stack α} (hQ : Full Q) (blk : α → ℕ) :
    (links Q \ {l | l ∈ links Q ∧ ∀ e f : End α, l = s(e, f) → blk e.1 = blk f.1}).ncard ≤
      {a | ∃ b, Below Q a b ∧ blk a ≠ blk b}.ncard := by
  refine card_rel (Set.toFinite _) (fun l a => ∃ e f, l = s(e, f) ∧ Fit Set.univ Q e f ∧ e.1 = a) ?_ ?_
  · rintro l ⟨h1, h2⟩
    obtain ⟨A, x, y, B, h3, rfl⟩ := links_iff.1 h1
    have key : ∃ e f, s(lower x, y) = s(e, f) ∧ Fit Set.univ Q e f := by
      rcases (mem_links_iff hQ).1 h1 with h | h
      · exact ⟨_, _, rfl, h⟩
      · exact ⟨_, _, Sym2.eq_swap, h⟩
    obtain ⟨e, f, h4, h5⟩ := key
    refine ⟨e.1, ⟨f.1, h5.1, fun h6 => h2 ⟨h1, fun e' f' h7 => ?_⟩⟩, e, f, h4, h5, rfl⟩
    rcases Sym2.eq_iff.1 (h4.symm.trans h7) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h6
    · exact h6.symm
  · rintro l l' a - - ⟨e, f, rfl, h1, h2⟩ ⟨e', f', rfl, h3, h4⟩
    have e1 : e = e' := by
      have := entry_unique hQ (h1.2.1 trivial) (h3.2.1 trivial) (h2.trans h4.symm)
      rw [← lower_lower_end e, this, lower_lower_end]
    subst e1
    rw [entry_unique hQ (h1.2.2 trivial) (h3.2.2 trivial) (h1.1.right hQ h3.1)]

/-- **The reduction**, for all stacks with some fixed signs -/
theorem reach_of_playable {δ : ℚ} (hδ : δ ≤ 4 / 3) (h : Playable δ) (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℚ, ∀ (n : ℕ) (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = n → ∀ (S : Set α) (P Q : Stack α),
      Full P → Full Q → ∃ (m : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach m P Q' ∧
        (m : ℚ) ≤ (4 / 3 - δ + ε) * (n + S.ncard) + C := by
  obtain ⟨c, hj⟩ := joining_phases batching
  set c' := max c 0
  have hc : 0 ≤ c' := le_max_right _ _
  set ε₁ := ε / (2 + c') with hε₁
  have h2c : 0 < 2 + c' := by linarith
  have hε₁0 : 0 < ε₁ := by positivity
  have hεe : ε₁ * (2 + c') = ε := div_mul_cancel₀ _ h2c.ne'
  obtain ⟨B, M, K, D, hplay⟩ := h ε₁ hε₁0
  obtain ⟨n₀, hn⟩ := hj B K M ε₁ hε₁0
  set D' := max D 0
  have hD : 0 ≤ D' := le_max_right _ _
  have hD1 : D ≤ D' := le_max_left _ _
  have hn₀ : (0 : ℚ) ≤ n₀ := n₀.cast_nonneg
  refine ⟨D' + c' * (D' + 1) + 3 * n₀ + 3, fun n => ?_⟩
  have easy : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α), Full P → Full Q →
      Fintype.card α ≤ n₀ → ∃ (m : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach m P Q' ∧
        (m : ℚ) ≤ (4 / 3 - δ + ε) * (Fintype.card α + S.ncard) + (D' + c' * (D' + 1) + 3 * n₀ + 3) := by
    intro α _ _ S P Q hP hQ h0
    obtain ⟨m, h1, h2⟩ := near_sort hP hQ
    have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links Q) (t := links P)) (Set.toFinite _)).trans
      (links_card hQ)
    refine ⟨m, Q, List.forall₂_same.2 fun _ _ => ⟨rfl, fun _ => rfl⟩, h1, ?_⟩
    have h4 : (m : ℚ) ≤ 3 * n₀ + 3 := by exact_mod_cast (by omega : m ≤ 3 * n₀ + 3)
    have h5 : (0 : ℚ) ≤ (4 / 3 - δ + ε) * (Fintype.card α + S.ncard) := mul_nonneg (by linarith) (by positivity)
    have : 0 ≤ c' * (D' + 1) := by positivity
    linarith
  induction n with
  | zero =>
    intro α _ _ hα S P Q hP hQ
    have := easy α S P Q hP hQ (by omega)
    rwa [hα] at this
  | succ n ih =>
    intro α _ _ hα S P Q hP hQ
    by_cases hd : ∀ e f, Fit S Q e f → s(e, f) ∉ links P
    · by_cases h0 : n₀ ≤ Fintype.card α
      · obtain ⟨GP, E, C, blk, a1, a2, a3, a4⟩ := hplay α S P Q hP hQ hd
        obtain ⟨T, t1, t2⟩ := a1.real hP
        obtain ⟨Q', q1, q2⟩ := read_signs t1 hQ t2 fun l hl => by
          obtain ⟨e, f, h1, h2, -⟩ := a1.fit l hl; exact ⟨e, f, h1, h2⟩
        have hQ' := q1.full hQ
        set GQ : Links α := {l | l ∈ links Q' ∧ ∀ e f : End α, l = s(e, f) → blk e.1 = blk f.1} with hGQ
        have a3' : ((links Q' \ GQ).ncard : ℚ) ≤ ε₁ * Fintype.card α + D := by
          have := lost_le hQ' blk
          unfold Below at this a3
          rw [q1.map_fst] at this
          exact (Nat.cast_le.2 this).trans a3
        set L := max (links P \ GP).ncard (links Q' \ GQ).ncard with hL
        have hL1 : (L : ℚ) ≤ ε₁ * Fintype.card α + D := by
          rw [hL, Nat.cast_max]; exact max_le a2 a3'
        obtain ⟨m, b1, b2⟩ := hn α h0 P Q' GP GQ E C blk L hP hQ' a1.sub (fun l h => h.1) (le_max_left _ _)
          (le_max_right _ _) a1.plan a1.cls a1.num a1.size (fun l hl => ⟨q2 hl, fun e f he => by
            obtain ⟨e', f', h1, -, h2⟩ := a1.fit l hl
            rcases Sym2.eq_iff.1 (h1.symm.trans he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h2
            · exact h2.symm⟩) (fun e f h => h.2 e f rfl) a1.small
        refine ⟨m, Q', q1, b1, b2.trans ?_⟩
        rw [hα] at a4 hL1 ⊢
        set N : ℚ := ((n + 1 : ℕ) : ℚ)
        have hN : 0 ≤ N := Nat.cast_nonneg _
        have hS : (0 : ℚ) ≤ S.ncard := Nat.cast_nonneg _
        have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg _
        have g1 : c * (L + 1) ≤ c' * (L + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        have g2 : c' * (L + 1) ≤ c' * (ε₁ * N + D' + 1) := mul_le_mul_of_nonneg_left (by linarith) hc
        have g3 : (0 : ℚ) ≤ ε₁ * (1 + c') * S.ncard := by positivity
        have g4 : (4 / 3 - δ + ε) * (N + S.ncard) = (4 / 3 - δ + ε₁) * (N + S.ncard) + ε₁ * N + c' * (ε₁ * N) +
            ε₁ * (1 + c') * S.ncard := by rw [← hεe]; ring
        rw [g4]
        have g5 : c' * (ε₁ * N + D' + 1) = c' * (ε₁ * N) + c' * (D' + 1) := by ring
        linarith
      · have := easy α S P Q hP hQ (by omega)
        rwa [hα] at this
    · push Not at hd
      obtain ⟨e, f, h1, h2⟩ := hd
      obtain ⟨c₀, S', P', Q', h3, h4, h5, h7⟩ := glue_free hP hQ h2 h1
      have h6 : Fintype.card {a // a ≠ c₀} = n := by
        have := Fintype.card_subtype_compl (fun a : α => a = c₀)
        rw [Fintype.card_subtype_eq, hα] at this
        simpa using this
      obtain ⟨m, R, r1, r2, r3⟩ := ih _ h6 S' P' Q' h3 h4
      obtain ⟨R', r4, r5⟩ := h7 m R r1 r2
      refine ⟨m, R', r4, r5, r3.trans ?_⟩
      have : ((n : ℚ) + S'.ncard) ≤ ((n + 1 : ℕ) : ℚ) + S.ncard := by exact_mod_cast (by omega)
      have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 4 / 3 - δ + ε)
      linarith

/-- **The reduction.** If the game can be played with waste `1/3 - δ`, then `P n ≤ (4/3 - δ + ε) n + C`. -/
theorem upper_of_playable {δ : ℚ} (hδ : δ ≤ 4 / 3) (h : Playable δ) (ε : ℚ) (hε : 0 < ε) :
    ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ + ε) * n + C := by
  obtain ⟨C, h⟩ := reach_of_playable hδ h ε hε
  refine ⟨C, fun n => ?_⟩
  have key : ∀ s : List ℕ, s.Perm (List.range n) → SortsIn n ⌊(4 / 3 - δ + ε) * n + C⌋₊ s := by
    intro s hs
    have hlt : ∀ a ∈ s, a < n := fun a ha => List.mem_range.1 (hs.mem_iff.1 ha)
    let T : Stack (Fin n) := s.attach.map fun a => (⟨a.1, hlt a.1 a.2⟩, true)
    have e1 : (T.map Prod.fst).map Fin.val = s := by simp [T, Function.comp_def]
    have hT : Full T := by
      refine ⟨List.Nodup.of_map Fin.val (e1 ▸ hs.nodup_iff.2 List.nodup_range), fun a => ?_⟩
      have : a.val ∈ (T.map Prod.fst).map Fin.val := by rw [e1]; exact hs.mem_iff.2 (List.mem_range.2 a.2)
      obtain ⟨b, h1, h2⟩ := List.mem_map.1 this
      rwa [← Fin.ext h2]
    obtain ⟨m, Q', h1, h2, h3⟩ := h n (Fin n) (Fintype.card_fin n) ∅ T (sorted n) hT (sorted_full n)
    obtain ⟨ks, h4, h5⟩ := h2.reach
    refine ⟨ks, h4.trans (Nat.le_floor (by simpa using h3)), ?_⟩
    have h6 := flips_map Fin.val ks (T.map Prod.fst)
    rw [e1, h5, h1.map_fst] at h6
    rw [h6]; simp [sorted, Function.comp_def]
  have h0 : 0 ≤ (4 / 3 - δ + ε) * n + C := by
    obtain ⟨m, _, _, _, h3⟩ := h n (Fin n) (Fintype.card_fin n) ∅ _ _ (sorted_full n) (sorted_full n)
    exact (Nat.cast_nonneg m).trans (by simpa using h3)
  exact (Nat.cast_le.2 (P_le key)).trans (Nat.floor_le h0)

/-- What the conjecture gives: a constant below `4/3` for all stacks. -/
theorem below_four_thirds (h : GameConjecture) :
    ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ) * n + C := by
  obtain ⟨δ, h0, h⟩ := h
  have mono : Playable (min δ 1) := by
    intro ε hε
    obtain ⟨B, m, K, D, h⟩ := h ε hε
    refine ⟨B, m, K, D, fun α _ _ S P Q hP hQ hd => ?_⟩
    obtain ⟨GP, E, C, blk, a1, a2, a3, a4⟩ := h α S P Q hP hQ hd
    refine ⟨GP, E, C, blk, a1, a2, a3, a4.trans ?_⟩
    have : (4 / 3 - δ + ε) * ((Fintype.card α : ℚ) + S.ncard) ≤ (4 / 3 - min δ 1 + ε) * (Fintype.card α + S.ncard) :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left δ 1]) (by positivity)
    linarith
  have h1 : 0 < min δ 1 := lt_min h0 one_pos
  obtain ⟨C, hC⟩ := upper_of_playable ((min_le_right δ 1).trans (by norm_num)) mono (min δ 1 / 2) (by linarith)
  exact ⟨min δ 1 / 2, by linarith, C, fun n => (hC n).trans (by linarith)⟩

/-! ### Two checks of the statement -/

/-- The statement is not empty: the plan of `burnt_upper_5_3` plays the game with `δ = -1/3`. -/
theorem playable_neg : Playable (-1 / 3) := by
  classical
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / ε)
  have ht0 : (0 : ℚ) < t := lt_of_le_of_lt (by positivity) ht
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  obtain ⟨m, h⟩ := phase_plan (2 * t) K (by have : 0 < t := by exact_mod_cast ht0
                                            omega) (by exact_mod_cast hK0)
  refine ⟨2, m, K, 2, fun α _ _ S P Q hP hQ hd => ?_⟩
  have fit : ∀ l ∈ links Q, ∃ e f, l = s(e, f) ∧ Fit Set.univ Q e f := by
    intro l hl
    obtain ⟨A, x, y, B, -, rfl⟩ := links_iff.1 hl
    rcases (mem_links_iff hQ).1 hl with h | h
    · exact ⟨_, _, rfl, h⟩
    · exact ⟨_, _, Sym2.eq_swap, h⟩
  have hPQ : Disjoint (links P) (links Q) := Set.disjoint_left.2 fun l h1 h2 => by
    obtain ⟨e, f, rfl, h3⟩ := fit l h2
    exact hd e f (h3.mono (Set.subset_univ _)) h1
  obtain ⟨GP, GQ, E, C, blk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h α P Q hP hQ hPQ
  have f1 : ((Fintype.card α / K : ℕ) : ℚ) ≤ (Fintype.card α : ℚ) / K := Nat.cast_div_le
  set N : ℚ := (Fintype.card α : ℚ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have f3 : N / K ≤ ε / 6 * N := by
    rw [div_lt_iff₀ hε] at hK
    rw [div_le_iff₀ hK0]; nlinarith
  have f4 : 0 ≤ ε * N := by positivity
  refine ⟨GP, E, C, blk, ⟨a1, a5, a6, a7, a8, fun l hl => ?_, a11⟩, ?_, ?_, ?_⟩
  · obtain ⟨e, f, rfl, h3⟩ := fit l (a2 (a9 hl))
    exact ⟨e, f, rfl, h3.mono (Set.subset_univ _), a10 e f (a9 hl)⟩
  · have : ((links P \ GP).ncard : ℚ) ≤ (Fintype.card α / K : ℕ) + 1 := by exact_mod_cast a3
    linarith
  · have h1 : {a | ∃ b, Below Q a b ∧ blk a ≠ blk b}.ncard ≤ (links Q \ GQ).ncard := by
      refine card_rel (Set.toFinite _) (fun a l => ∃ e f, l = s(e, f) ∧ Fit Set.univ Q e f ∧ e.1 = a) ?_ ?_
      · rintro a ⟨b, h1, h2⟩
        obtain ⟨x, hx, rfl⟩ := exists_entry hQ a
        obtain ⟨y, hy, rfl⟩ := exists_entry hQ b
        have h3 : Fit Set.univ Q (lower x) y := ⟨h1, fun _ => by rwa [lower_lower_end], fun _ => hy⟩
        exact ⟨_, ⟨(mem_links_iff hQ).2 (.inl h3), fun h => h2 (a10 (lower x) y h)⟩, _, _, rfl, h3, rfl⟩
      · rintro a a' l - - ⟨e, f, rfl, h1, rfl⟩ ⟨e', f', h2, h3, rfl⟩
        rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd rfl (h1.1.ne hQ h3.1)
    have : ({a | ∃ b, Below Q a b ∧ blk a ≠ blk b}.ncard : ℚ) ≤ (Fintype.card α / K : ℕ) + 1 := by
      exact_mod_cast h1.trans a4
    linarith
  · have a12 : (2 * t : ℚ) * N ≤ N + 3 * (2 * t) * E.ncard + 3 * (2 * t) * ((Fintype.card α / K : ℕ) + 2) := by
      have := (Nat.cast_le (α := ℚ)).2 a12
      push_cast at this
      exact this
    have g3 : N ≤ t * (ε * N) := by
      rw [div_lt_iff₀ hε] at ht
      nlinarith
    have g4 : 2 * N ≤ ε * N + 6 * E.ncard + 6 * ((Fintype.card α / K : ℕ) + 2) := by
      have : (t : ℚ) * (2 * N) ≤ t * (ε * N + 6 * E.ncard + 6 * ((Fintype.card α / K : ℕ) + 2)) := by linarith
      exact le_of_mul_le_mul_left this ht0
    have g5 : 0 ≤ (4 / 3 - -1 / 3 + ε) * (S.ncard : ℚ) := by positivity
    linarith

/-- Only `δ ≤ 1/4` is possible, because of Shapko's lower bound `13 n / 12`. -/
theorem playable_le {δ : ℚ} (hδ : δ ≤ 4 / 3) (h : Playable δ) : δ ≤ 1 / 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := upper_of_playable hδ h ((δ - 1 / 4) / 2) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 169 / 12) / ((δ - 1 / 4) / 2))
  rw [div_lt_iff₀ (by linarith)] at hn
  have h1 : (13 * n : ℚ) ≤ 12 * Pancake.P n + 169 := by exact_mod_cast P_lower_linear n
  have h2 := hC n
  nlinarith

end Pancake.FT.Game
