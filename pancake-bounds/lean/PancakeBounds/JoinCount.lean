import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

/-!
# Counting lemmas for joining two plans

Towards `Batching → Joining` (Lemma 3 of Qin, Sun and Wang, arXiv 2612.29200). Where the paper makes
random choices, we make them one at a time, always at least as good as the average.

* `hit`: a few elements meet nearly all sets of a family of large sets;
* `chains`: chains can be cut into pieces of bounded length with few breaks;
* `colour`: colouring a relation of bounded degree;
* `greedy`, `clock`: start times on a circular clock that balance many sums and avoid conflicts;
* `ball_card`: few points are near a given one.
-/

namespace Pancake.FT
open Finset

/-! ### Hitting large sets -/

theorem hit {X J : Type*} [DecidableEq X] [DecidableEq J] (E : Finset X) (F : Finset J) (S : J → Finset X) (m N : ℕ)
    (hN : E.card ≤ N) (hS : ∀ j ∈ F, S j ⊆ E ∧ m ≤ (S j).card) (t : ℕ) :
    ∃ D ⊆ E, D.card ≤ t ∧
      ((F.filter fun j => Disjoint (S j) D).card : ℚ) * (N + t * m) ≤ N * F.card := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    simp [mul_comm]
  induction t with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp [mul_comm]⟩
  | succ t ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih
    set U := F.filter fun j => Disjoint (S j) D with hU
    by_cases h0 : U.card = 0
    · refine ⟨D, h1, by omega, ?_⟩
      rw [← hU, h0]; simp; positivity
    -- some element lies in many of the sets that are left
    have key : ∃ x ∈ E, m * U.card ≤ N * (U.filter fun j => x ∈ S j).card := by
      by_contra hc
      push Not at hc
      have e1 : ∑ x ∈ E, (U.filter fun j => x ∈ S j).card = ∑ j ∈ U, (S j).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [← card_filter]
        congr 1
        ext x
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun h => (hS j (mem_filter.1 hj).1).1 h
      have e2 : m * U.card ≤ ∑ j ∈ U, (S j).card := by
        rw [mul_comm, ← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun j hj => (hS j (mem_filter.1 hj).1).2
      by_cases hE : E.Nonempty
      · have e3 : ∑ x ∈ E, N * (U.filter fun j => x ∈ S j).card < ∑ _x ∈ E, m * U.card :=
          sum_lt_sum_of_nonempty hE hc
        rw [← mul_sum, e1, sum_const, smul_eq_mul] at e3
        have e4 : E.card * (m * U.card) ≤ N * ∑ j ∈ U, (S j).card := Nat.mul_le_mul hN e2
        omega
      · rw [not_nonempty_iff_eq_empty] at hE
        obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
        have h5 := hS j (mem_filter.1 hj).1
        have h6 : S j = ∅ := by rw [hE] at h5; exact subset_empty.1 h5.1
        have h7 : m = 0 := by have := h5.2; rw [h6] at this; simpa using this
        exact hm h7
    obtain ⟨x, hx, hx2⟩ := key
    refine ⟨insert x D, insert_subset hx h1, (card_insert_le _ _).trans (by omega), ?_⟩
    have e : (F.filter fun j => Disjoint (S j) (insert x D)) = U \ (U.filter fun j => x ∈ S j) := by
      ext j
      simp only [hU, mem_filter, mem_sdiff, disjoint_insert_right]
      tauto
    have hle : (U.filter fun j => x ∈ S j).card ≤ U.card := card_filter_le _ _
    rw [e, card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub hle]
    have hx3 : (m : ℚ) * (U.card : ℚ) ≤ N * ((U.filter fun j => x ∈ S j).card : ℚ) := by
      exact_mod_cast hx2
    have hcu : ((U.filter fun j => x ∈ S j).card : ℚ) ≤ (U.card : ℚ) := by exact_mod_cast hle
    have hc0 : (0 : ℚ) ≤ ((U.filter fun j => x ∈ S j).card : ℚ) := by positivity
    have hu0 : (0 : ℚ) ≤ (U.card : ℚ) := by positivity
    generalize ((U.filter fun j => x ∈ S j).card : ℚ) = c at *
    generalize (U.card : ℚ) = u at *
    push_cast
    have hm0 : (0 : ℚ) ≤ m := by positivity
    have ht0 : (0 : ℚ) ≤ t := by positivity
    have hN0 : (0 : ℚ) ≤ N := by positivity
    -- `(u - c) (N + t m + m) ≤ u (N + t m)`
    nlinarith [mul_nonneg hc0 hm0, mul_nonneg (mul_nonneg hc0 ht0) hm0]

/-! ### Cutting chains -/

theorem chains {X : Type*} [DecidableEq X] (R : X → X → Prop) (hf : ∀ x y z, R x y → R x z → y = z)
    (hi : ∀ x y z, R x z → R y z → x = y) (b : ℕ) (hb : 0 < b)
    (hc : ∀ (x y : X) (C : List X), (C.Nodup) → C.IsChain R → C.length < b →
      C.head? = some x → C.getLast? = some y → ¬ R y x) (S : Finset X) :
    ∃ 𝓑 : List (List X), 𝓑.flatten.Nodup ∧ (∀ x, x ∈ 𝓑.flatten ↔ x ∈ S) ∧
      (∀ C ∈ 𝓑, C ≠ [] ∧ C.length ≤ b ∧ C.IsChain R) ∧
      ∃ Br : Finset X, b * Br.card ≤ 2 * S.card ∧
        ∀ x ∈ S, ∀ y ∈ S, R x y → x ∉ Br → ∃ C ∈ 𝓑, ∃ A B, C = A ++ x :: y :: B := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨[], by simp, by simp, by simp, ∅, by simp, by simp⟩
    let Q : ℕ → Prop := fun k => ∃ C : List X, C.Nodup ∧ C.IsChain R ∧ (∀ x ∈ C, x ∈ S) ∧ C.length = k
    have hQ1 : Q 1 := ⟨[x₀], by simp, by simp, by simpa using hx₀, rfl⟩
    have hk1 : 1 ≤ Nat.findGreatest Q b := Nat.le_findGreatest hb hQ1
    have hkb : Nat.findGreatest Q b ≤ b := Nat.findGreatest_le b
    obtain ⟨C, h1, h2, h3, h4⟩ : Q (Nat.findGreatest Q b) := Nat.findGreatest_spec hb hQ1
    have hmax : ∀ C' : List X, C'.Nodup → C'.IsChain R → (∀ x ∈ C', x ∈ S) → C'.length ≤ b →
        C'.length ≤ C.length := by
      intro C' h1' h2' h3' h4'
      rw [h4]; exact Nat.le_findGreatest h4' ⟨C', h1', h2', h3', rfl⟩
    have hC0 : C ≠ [] := by rintro rfl; simp at h4; omega
    let S' := S \ C.toFinset
    have hcard : S'.card + C.length = S.card := by
      have hsub : C.toFinset ⊆ S := fun x hx => h3 x (by simpa using hx)
      rw [← List.toFinset_card_of_nodup h1, card_sdiff_add_card_eq_card hsub]
    have hlt : S' ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset, fun h => ?_⟩
      rw [h] at hcard
      have : 0 < C.length := List.length_pos_iff.2 hC0
      omega
    obtain ⟨𝓑, g1, g2, g3, Br, g4, g5⟩ := ih S' hlt
    -- a link from a place of `C` leads to the next place, unless it starts at the end
    have inner : ∀ A x B y, C = A ++ x :: B → B ≠ [] → R x y → ∃ B', C = A ++ x :: y :: B' := by
      rintro A x B y rfl hB hxy
      obtain ⟨z, B', rfl⟩ := List.exists_cons_of_ne_nil hB
      have : R x z := by
        have := (List.isChain_append.1 h2).2.1
        exact (List.isChain_cons_cons.1 this).1
      exact ⟨B', by rw [hf x y z hxy this]⟩
    have inner' : ∀ A x B y, C = A ++ x :: B → A ≠ [] → R y x → y ∈ C := by
      rintro A x B y rfl hA hyx
      rcases List.eq_nil_or_concat A with rfl | ⟨A', z, hz⟩
      · exact absurd rfl hA
      · have hz : A = A' ++ [z] := by simpa using hz
        subst hz
        have : R z x := by
          have h2 : (A' ++ z :: x :: B).IsChain R := by simpa using h2
          exact (List.isChain_cons_cons.1 (List.isChain_append.1 h2).2.1).1
        rw [hi y z x hyx this]; simp
    refine ⟨C :: 𝓑, ?_, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨h1, g1, fun x hx y hy hxy => ?_⟩
      subst hxy
      have := (g2 x).1 hy
      simp [S', hx] at this
    · intro x
      rw [List.flatten_cons, List.mem_append, g2]
      simp only [S', mem_sdiff, List.mem_toFinset]
      by_cases hx : x ∈ C
      · simp [hx, h3 x hx]
      · simp [hx]
    · intro C' hC'
      rcases List.mem_cons.1 hC' with rfl | hC'
      · exact ⟨hC0, by omega, h2⟩
      · exact g3 C' hC'
    · obtain ⟨u, U, hu⟩ := List.exists_cons_of_ne_nil hC0
      obtain ⟨V, v, hv⟩ : ∃ V v, C = V ++ [v] := by
        rcases List.eq_nil_or_concat C with h | ⟨V, v, h⟩
        · exact absurd h hC0
        · exact ⟨V, v, by simpa using h⟩
      -- links inside `C`
      have inC : ∀ x ∈ C, ∀ y, R x y → x ≠ v → ∃ A B, C = A ++ x :: y :: B := by
        intro x hx y hxy hne
        obtain ⟨A, B, hAB⟩ := List.append_of_mem hx
        have hB : B ≠ [] := by
          rintro rfl
          rw [hv] at hAB
          have := (List.append_inj' hAB rfl).2
          simp at this; exact hne this.symm
        obtain ⟨B', h⟩ := inner A x B y hAB hB hxy
        exact ⟨A, B', h⟩
      by_cases hfull : C.length = b
      · -- a full piece: two breaks at most
        let P := S.filter fun x => R x u
        have hP : P.card ≤ 1 := card_le_one.2 fun x hx y hy =>
          hi x y u (mem_filter.1 hx).2 (mem_filter.1 hy).2
        refine ⟨Br ∪ (P ∪ {v}), ?_, ?_⟩
        · have : (Br ∪ (P ∪ {v})).card ≤ Br.card + 2 := by
            refine (card_union_le _ _).trans ?_
            have := card_union_le P {v}
            rw [card_singleton] at this; omega
          calc b * (Br ∪ (P ∪ {v})).card ≤ b * (Br.card + 2) := Nat.mul_le_mul_left _ this
            _ = b * Br.card + 2 * b := by ring
            _ ≤ 2 * S.card := by omega
        · intro x hx y hy hxy hB
          simp only [mem_union, mem_singleton, not_or] at hB
          by_cases hxC : x ∈ C
          · obtain ⟨A, B, h⟩ := inC x hxC y hxy hB.2.2
            exact ⟨C, by simp, A, B, h⟩
          · have hyC : y ∉ C := by
              intro hyC
              obtain ⟨A, B, hAB⟩ := List.append_of_mem hyC
              rcases A with _ | ⟨a, A⟩
              · rw [hu] at hAB
                simp only [List.nil_append, List.cons.injEq] at hAB
                exact hB.2.1 (mem_filter.2 ⟨hx, hAB.1 ▸ hxy⟩)
              · exact hxC (inner' _ _ _ _ hAB (by simp) hxy)
            obtain ⟨C', h, h'⟩ := g5 x (by simp [S', hx, hxC]) y (by simp [S', hy, hyC]) hxy hB.1
            exact ⟨C', by simp [h], h'⟩
      · -- a piece that cannot be made longer: no breaks
        have hl : C.length < b := by omega
        have hcyc : ¬ R v u := hc u v C h1 h2 hl (by rw [hu]; rfl) (by rw [hv]; simp)
        have hend : ∀ y ∈ S, ¬ R v y := by
          intro y hy hvy
          by_cases hyC : y ∈ C
          · obtain ⟨A, B, hAB⟩ := List.append_of_mem hyC
            rcases A with _ | ⟨a, A⟩
            · rw [hu] at hAB
              simp only [List.nil_append, List.cons.injEq] at hAB
              exact hcyc (hAB.1 ▸ hvy)
            · -- then the one before `y` is `v`, which is last
              rcases List.eq_nil_or_concat (a :: A) with h | ⟨A', z, hz⟩
              · cases h
              · have hz : a :: A = A' ++ [z] := by simpa using hz
                rw [hz] at hAB
                have h5 : (A' ++ z :: y :: B).IsChain R := by rw [hAB] at h2; simpa using h2
                have h6 := (List.isChain_cons_cons.1 (List.isChain_append.1 h5).2.1).1
                have h7 : v = z := hi _ _ _ hvy h6
                subst h7
                have h8 : V ++ [v] = (A' ++ [v]) ++ y :: B := hv ▸ hAB
                have h9 : v ∉ V := by
                  rw [hv, List.nodup_append] at h1
                  exact fun h => h1.2.2 v h v (by simp) rfl
                rcases List.eq_nil_or_concat (y :: B) with h | ⟨B', w, hw⟩
                · cases h
                · have hw : y :: B = B' ++ [w] := by simpa using hw
                  rw [hw, ← List.append_assoc] at h8
                  exact h9 (by rw [(List.append_inj' h8 rfl).1]; simp)
          · have := hmax (C ++ [y]) (by
              rw [List.nodup_append]
              exact ⟨h1, by simp, fun a ha b hb hab => hyC (by simp at hb; rw [← hb, ← hab]; exact ha)⟩) (by
              rw [List.isChain_append]
              refine ⟨h2, by simp, fun a ha b hb => ?_⟩
              rw [hv] at ha; simp at ha hb; subst ha hb; exact hvy) (by
              intro x hx
              rcases List.mem_append.1 hx with hx | hx
              · exact h3 x hx
              · simp at hx; exact hx ▸ hy) (by simp; omega)
            simp at this
        have hbeg : ∀ x ∈ S, x ∉ C → ¬ R x u := by
          intro x hx hxC hxu
          have := hmax (x :: C) (List.nodup_cons.2 ⟨hxC, h1⟩) (by
            rw [hu]; rw [hu] at h2; exact List.isChain_cons_cons.2 ⟨hxu, h2⟩) (by
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · exact hx
            · exact h3 y hy) (by simp; omega)
          simp at this
        refine ⟨Br, by omega, ?_⟩
        intro x hx y hy hxy hB
        by_cases hxC : x ∈ C
        · have hne : x ≠ v := by rintro rfl; exact hend y hy hxy
          obtain ⟨A, B, h⟩ := inC x hxC y hxy hne
          exact ⟨C, by simp, A, B, h⟩
        · have hyC : y ∉ C := by
            intro hyC
            obtain ⟨A, B, hAB⟩ := List.append_of_mem hyC
            rcases A with _ | ⟨a, A⟩
            · rw [hu] at hAB
              simp only [List.nil_append, List.cons.injEq] at hAB
              exact hbeg x hx hxC (hAB.1 ▸ hxy)
            · exact hxC (inner' _ _ _ _ hAB (by simp) hxy)
          obtain ⟨C', h, h'⟩ := g5 x (by simp [S', hx, hxC]) y (by simp [S', hy, hyC]) hxy hB
          exact ⟨C', by simp [h], h'⟩

/-! ### Colouring -/

theorem colour {X : Type*} (K : X → X → Prop) (hK : ∀ x y, K x y → K y x) (d : ℕ) (S : Finset X)
    (hd : ∀ x ∈ S, ∀ N : Finset X, N ⊆ S → (∀ y ∈ N, K x y) → N.card ≤ d) :
    ∃ c : X → ℕ, (∀ x, c x ≤ d) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c, h1, h2⟩ := ih fun x hx N hN h =>
      hd x (mem_insert_of_mem hx) N (hN.trans (subset_insert _ _)) h
    have h3 := hd a (mem_insert_self _ _) (S.filter (K a)) ((filter_subset _ _).trans (subset_insert _ _))
      (fun y hy => (mem_filter.1 hy).2)
    obtain ⟨q, hq, hq2⟩ : ∃ q ∈ range (d + 1), q ∉ (S.filter (K a)).image c := by
      by_contra hc
      push Not at hc
      have := card_le_card (show range (d + 1) ⊆ (S.filter (K a)).image c from hc)
      rw [card_range] at this
      have := this.trans card_image_le
      omega
    have hq3 : ∀ y ∈ S, K a y → q ≠ c y := fun y hy h e =>
      hq2 (mem_image.2 ⟨y, mem_filter.2 ⟨hy, h⟩, e.symm⟩)
    refine ⟨Function.update c a q, fun x => ?_, ?_⟩
    · by_cases hx : x = a
      · subst hx; simp at hq ⊢; omega
      · simpa [Function.update_of_ne hx] using h1 x
    · intro x hx y hy hxy hk
      rcases mem_insert.1 hx with rfl | hxS
      · rcases mem_insert.1 hy with rfl | hy
        · exact absurd rfl hxy
        · rw [Function.update_self, Function.update_of_ne hxy.symm]
          exact hq3 y hy hk
      · have hxa : x ≠ a := fun h => ha (h ▸ hxS)
        rcases mem_insert.1 hy with rfl | hy
        · rw [Function.update_self, Function.update_of_ne hxa]
          exact (hq3 x hxS (hK _ _ hk)).symm
        · have hya : y ≠ a := fun h => ha (h ▸ hy)
          rw [Function.update_of_ne hxa, Function.update_of_ne hya]
          exact h2 x hxS y hy hxy hk

/-! ### Balanced choices -/

/-- choose one after the other, never worse than the average -/
theorem greedy {ι S τ : Type*} [DecidableEq ι] [Fintype S] [Nonempty S] [Fintype τ]
    (v : ι → S → τ → ℚ) (C κ : ℚ) (hC : 0 < C) (hκ : 0 < κ)
    (hmean : ∀ i t, ∑ x, v i x t = 0) (hv : ∀ i x, ∑ t, v i x t ^ 2 ≤ C)
    (q : Finset ι → (ι → S) → ℚ) (hq0 : ∀ s, q ∅ s = 0) (hq : ∀ I s, 0 ≤ q I s)
    (hstep : ∀ I i s, i ∉ I →
      ∑ x, q (insert i I) (Function.update s i x) ≤ Fintype.card S * (q I s + κ)) (I : Finset ι) :
    ∃ s : ι → S, ∑ t, (∑ i ∈ I, v i (s i) t) ^ 2 ≤ 2 * I.card * C ∧ q I s ≤ 2 * I.card * κ := by
  suffices H : ∃ s : ι → S, κ * ∑ t, (∑ i ∈ I, v i (s i) t) ^ 2 + C * q I s ≤ 2 * I.card * (C * κ) by
    obtain ⟨s, h⟩ := H
    have h1 : 0 ≤ ∑ t, (∑ i ∈ I, v i (s i) t) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2 := hq I s
    refine ⟨s, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc hκ, mul_nonneg hC.le h2]
    · by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc hC, mul_nonneg hκ.le h1]
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty S›
    exact ⟨fun _ => x, by simp [hq0]⟩
  | @insert i I hi ih =>
    obtain ⟨s, hs⟩ := ih
    set w : τ → ℚ := fun t => ∑ j ∈ I, v j (s j) t with hw
    have hn : (0 : ℚ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    have e1 : ∀ x t, ∑ j ∈ insert i I, v j (Function.update s i x j) t = v i x t + w t := by
      intro x t
      rw [sum_insert hi, Function.update_self]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
    -- the average
    have e2 : ∑ x, ∑ t, (v i x t + w t) ^ 2 ≤ Fintype.card S * (C + ∑ t, w t ^ 2) := by
      have : ∀ x, ∑ t, (v i x t + w t) ^ 2 = ∑ t, v i x t ^ 2 + 2 * ∑ t, v i x t * w t + ∑ t, w t ^ 2 := by
        intro x
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun t _ => by ring
      simp_rw [this]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
        sum_comm (f := fun x t => v i x t * w t)]
      have h0 : ∑ t, ∑ x, v i x t * w t = 0 :=
        sum_eq_zero fun t _ => by rw [← sum_mul, hmean, zero_mul]
      rw [h0, sum_const, card_univ, nsmul_eq_mul]
      have : ∑ x, ∑ t, v i x t ^ 2 ≤ ∑ _x : S, C := sum_le_sum fun x _ => hv i x
      rw [sum_const, card_univ, nsmul_eq_mul] at this
      linarith
    have e3 := hstep I i s hi
    obtain ⟨x, -, hx⟩ : ∃ x ∈ (univ : Finset S), κ * ∑ t, (v i x t + w t) ^ 2 +
        C * q (insert i I) (Function.update s i x) ≤ κ * (C + ∑ t, w t ^ 2) + C * (q I s + κ) := by
      refine exists_le_of_sum_le univ_nonempty ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left e2 hκ.le, mul_le_mul_of_nonneg_left e3 hC.le]
    refine ⟨Function.update s i x, ?_⟩
    simp_rw [e1]
    rw [card_insert_of_notMem hi]
    push_cast
    nlinarith

/-- two places on the clock are less than `B` ticks apart -/
def Close {J : ℕ} (B : ℕ) (x y : ZMod J) : Prop := ∃ d < B, y = x + (d : ℕ) ∨ x = y + (d : ℕ)

theorem Close.symm {J B : ℕ} {x y : ZMod J} (h : Close B x y) : Close B y x := by
  obtain ⟨d, h1, h2⟩ := h; exact ⟨d, h1, h2.symm⟩

open Classical in
theorem close_card {J : ℕ} [NeZero J] (B : ℕ) (y : ZMod J) :
    (univ.filter fun x : ZMod J => Close B x y).card ≤ 2 * B := by
  have : (univ.filter fun x : ZMod J => Close B x y) ⊆
      (range B).image (fun d => y - (d : ℕ)) ∪ (range B).image (fun d => y + (d : ℕ)) := by
    intro x hx
    obtain ⟨d, h1, h2 | h2⟩ := (mem_filter.1 hx).2
    · exact mem_union_left _ (mem_image.2 ⟨d, mem_range.2 h1, by rw [h2]; ring⟩)
    · exact mem_union_right _ (mem_image.2 ⟨d, mem_range.2 h1, h2.symm⟩)
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  have h1 := card_image_le (s := range B) (f := fun d => y - ((d : ℕ) : ZMod J))
  have h2 := card_image_le (s := range B) (f := fun d => y + ((d : ℕ) : ZMod J))
  rw [card_range] at h1 h2; omega

theorem wrap_card {J : ℕ} [NeZero J] (B : ℕ) :
    (univ.filter fun x : ZMod J => J < x.val + B).card ≤ B := by
  have h : ((univ.filter fun x : ZMod J => J < x.val + B).image ZMod.val) ⊆ Ico (J + 1 - B) J := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    have h1 := (mem_filter.1 hx).2
    have h2 := ZMod.val_lt x
    rw [mem_Ico]; omega
  rw [← card_image_of_injective _ (ZMod.val_injective J)]
  refine (card_le_card h).trans ?_
  rw [Nat.card_Ico]; omega

open Classical in
/-- operations that go over the end of the clock or overlap a neighbour -/
noncomputable def badOps {ι : Type*} {J : ℕ} (B : ℕ) (K : ι → ι → Prop) (I : Finset ι)
    (s : ι → ZMod J) : Finset ι :=
  I.filter fun i => J < (s i).val + B ∨ ∃ j ∈ I, j ≠ i ∧ K i j ∧ Close B (s i) (s j)

theorem badOps_mem {ι : Type*} {J : ℕ} {B : ℕ} {K : ι → ι → Prop} {I : Finset ι} {s : ι → ZMod J} {i : ι} :
    i ∈ badOps B K I s ↔ i ∈ I ∧ (J < (s i).val + B ∨ ∃ j ∈ I, j ≠ i ∧ K i j ∧ Close B (s i) (s j)) := by
  simp [badOps]

open Classical in
/-- **The clock.** Start times for which every weighted sum over one tick is close to its average over all
ticks, and few operations are bad. -/
theorem clock {ι Z T : Type*} [Fintype T] (J : ℕ) [NeZero J] (B D A : ℕ)
    (K : ι → ι → Prop) (hK : ∀ i j, K i j → K j i) (I : Finset ι)
    (hD : ∀ i, (I.filter (K i)).card ≤ D)
    (E : Finset Z) (op : Z → ι) (k : Z → ZMod J) (w : T → Z → ℚ) (hw : ∀ t z, |w t z| ≤ 1)
    (hA : ∀ i, (E.filter fun z => op z = i).card ≤ A) (hop : ∀ z ∈ E, op z ∈ I) :
    ∃ s : ι → ZMod J, (∀ t c, (∑ z ∈ E.filter (fun z => s (op z) + k z = c), w t z
        - (∑ z ∈ E, w t z) / J) ^ 2 ≤ 2 * I.card * (Fintype.card T * J * A ^ 2 + 1)) ∧
      ((badOps B K I s).card : ℚ) * J ≤ 2 * I.card * (2 * B + 4 * B * D + 1) := by
  have hJ : (0 : ℚ) < J := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne J)
  have hcS : (Fintype.card (ZMod J) : ℚ) = J := by rw [ZMod.card]
  let v : ι → ZMod J → T × ZMod J → ℚ := fun i x t =>
    ∑ z ∈ E.filter (fun z => op z = i), w t.1 z * ((if x + k z = t.2 then 1 else 0) - 1 / J)
  have hmean : ∀ i t, ∑ x, v i x t = 0 := by
    intro i t
    simp only [v]
    rw [sum_comm]
    refine sum_eq_zero fun z _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    have : ∑ x : ZMod J, (if x + k z = t.2 then (1 : ℚ) else 0) = 1 := by
      rw [sum_eq_single (t.2 - k z)]
      · simp
      · intro x _ hx
        rw [ite_eq_right]
        exact fun h => hx (by rw [← h]; ring)
      · simp
    rw [this, sum_const, card_univ, nsmul_eq_mul, hcS]
    field_simp; simp
  have hv : ∀ i x, ∑ t, v i x t ^ 2 ≤ Fintype.card T * J * A ^ 2 + 1 := by
    intro i x
    have h1 : ∀ t, v i x t ^ 2 ≤ A ^ 2 := by
      intro t
      have : |v i x t| ≤ A := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ z ∈ E.filter (fun z => op z = i),
            |w t.1 z * ((if x + k z = t.2 then 1 else 0) - 1 / J)| ≤ 1 := by
          intro z _
          rw [abs_mul]
          have h2 : |((if x + k z = t.2 then 1 else 0) - 1 / J : ℚ)| ≤ 1 := by
            have h3 : (0 : ℚ) < 1 / J := by positivity
            have h4 : (1 : ℚ) / J ≤ 1 := by
              rw [div_le_one hJ]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne J)
            rw [abs_le]
            split_ifs <;> constructor <;> linarith
          calc _ ≤ (1 : ℚ) * 1 := mul_le_mul (hw _ _) h2 (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        refine (sum_le_card_nsmul _ _ _ this).trans ?_
        simp only [nsmul_eq_mul, mul_one]
        exact_mod_cast hA i
      exact sq_le_sq' (by linarith [(abs_le.1 this).1]) (abs_le.1 this).2
    refine (sum_le_card_nsmul _ _ _ fun t _ => h1 t).trans ?_
    rw [card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast; linarith
  have hstep : ∀ (I' : Finset ι) (i : ι) (s : ι → ZMod J), i ∉ I' →
      ∑ x, ((badOps B K (insert i I' ∩ I) (Function.update s i x)).card : ℚ) ≤
        Fintype.card (ZMod J) * (((badOps B K (I' ∩ I) s).card : ℚ) + (2 * B + 4 * B * D + 1) / J) := by
    intro I' i s hi
    set M := (I' ∩ I).filter (K i) with hM
    have hMc : M.card ≤ D :=
      (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hD i)
    -- what one step adds
    have h1 : ∀ x, (badOps B K (insert i I' ∩ I) (Function.update s i x)).card ≤
        (badOps B K (I' ∩ I) s).card + 2 * ((if J < x.val + B then 1 else 0) +
          ∑ j ∈ M, if Close B x (s j) then 1 else 0) := by
      intro x
      set M' := M.filter fun j => Close B x (s j) with hM'
      have h2 : ∑ j ∈ M, (if Close B x (s j) then 1 else 0) = M'.card := by rw [hM', card_filter]
      have hne : ∀ j ∈ I' ∩ I, Function.update s i x j = s j := fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hi (mem_inter.1 hj).1) _ _
      have h3 : badOps B K (insert i I' ∩ I) (Function.update s i x) ⊆
          (badOps B K (I' ∩ I) s ∪ M') ∪
            (if J < x.val + B ∨ M'.Nonempty then {i} else ∅) := by
        intro j hj
        obtain ⟨hjI, hj⟩ := mem_filter.1 hj
        by_cases hji : j = i
        · subst hji
          refine mem_union_right _ ?_
          rw [ite_eq_left]
          · simp
          rw [Function.update_self] at hj
          rcases hj with hj | ⟨l, hl, hl2, hl3, hl4⟩
          · exact Or.inl hj
          · right
            have hl' : l ∈ I' ∩ I := by
              simp only [mem_inter, mem_insert] at hl ⊢
              exact ⟨hl.1.resolve_left hl2, hl.2⟩
            rw [hne l hl'] at hl4
            exact ⟨l, mem_filter.2 ⟨mem_filter.2 ⟨hl', hl3⟩, hl4⟩⟩
        · refine mem_union_left _ ?_
          have hj' : j ∈ I' ∩ I := by
            simp only [mem_inter, mem_insert] at hjI ⊢
            exact ⟨hjI.1.resolve_left hji, hjI.2⟩
          rw [hne j hj'] at hj
          rcases hj with hj | ⟨l, hl, hl2, hl3, hl4⟩
          · exact mem_union_left _ (mem_filter.2 ⟨hj', Or.inl hj⟩)
          · by_cases hli : l = i
            · subst hli
              rw [Function.update_self] at hl4
              exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hj', hK _ _ hl3⟩, hl4.symm⟩)
            · have hl' : l ∈ I' ∩ I := by
                simp only [mem_inter, mem_insert] at hl ⊢
                exact ⟨hl.1.resolve_left hli, hl.2⟩
              rw [hne l hl'] at hl4
              exact mem_union_left _ (mem_filter.2 ⟨hj', Or.inr ⟨l, hl', hl2, hl3, hl4⟩⟩)
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      have h5 := card_union_le (badOps B K (I' ∩ I) s) M'
      rw [h2]
      by_cases h6 : J < x.val + B
      · simp only [h6, true_or, ite_true, card_singleton] at h4 ⊢
        omega
      · by_cases h7 : M'.Nonempty
        · have := card_pos.2 h7
          simp only [h7, or_true, ite_true, card_singleton] at h4
          omega
        · simp only [h6, h7, or_false, ite_false, card_empty] at h4
          omega
    have h2 : ∑ x : ZMod J, (badOps B K (insert i I' ∩ I) (Function.update s i x)).card ≤
        J * (badOps B K (I' ∩ I) s).card + 2 * (B + D * (2 * B)) := by
      refine (sum_le_sum fun x _ => h1 x).trans ?_
      rw [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum, sum_add_distrib,
        ← card_filter, sum_comm]
      have h3 : ∑ j ∈ M, ∑ x : ZMod J, (if Close B x (s j) then 1 else 0) ≤ M.card * (2 * B) := by
        rw [← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun j _ => ?_
        rw [← card_filter]; exact close_card B _
      have h4 := wrap_card (J := J) B
      have h5 := Nat.mul_le_mul_right (2 * B) hMc
      omega
    rw [hcS, mul_add, mul_div_cancel₀ _ hJ.ne']
    have h3 : (∑ x : ZMod J, ((badOps B K (insert i I' ∩ I) (Function.update s i x)).card : ℚ)) ≤
        J * (badOps B K (I' ∩ I) s).card + 2 * (B + D * (2 * B)) := by exact_mod_cast h2
    linarith
  obtain ⟨s, h1, h2⟩ := greedy v (Fintype.card T * J * A ^ 2 + 1) ((2 * B + 4 * B * D + 1) / J)
    (by positivity) (by positivity) hmean hv (fun I' s => ((badOps B K (I' ∩ I) s).card : ℚ))
    (by intro s; simp [badOps]) (by intro I' s; positivity) hstep I
  refine ⟨s, fun t c => ?_, ?_⟩
  · refine le_trans ?_ h1
    have e : ∑ i ∈ I, v i (s i) (t, c) = ∑ z ∈ E.filter (fun z => s (op z) + k z = c), w t z
        - (∑ z ∈ E, w t z) / J := by
      have : ∀ i ∈ I, v i (s i) (t, c) = ∑ z ∈ E.filter (fun z => op z = i),
          w t z * ((if s (op z) + k z = c then 1 else 0) - 1 / J) := by
        intro i _
        refine sum_congr rfl fun z hz => ?_
        rw [(mem_filter.1 hz).2]
      rw [sum_congr rfl this, sum_fiberwise_of_maps_to hop, sum_filter, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [← e]
    exact single_le_sum (f := fun t => (∑ i ∈ I, v i (s i) t) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ (t, c))
  · rw [inter_self, mul_div_assoc', le_div_iff₀ hJ] at h2
    exact h2

/-! ### Near points -/

/-- a walk of at most `n` steps -/
inductive Near {X : Type*} (A : X → X → Prop) : ℕ → X → X → Prop
  | refl (n x) : Near A n x x
  | step {n x y z} (h : Near A n x y) (h' : A y z) : Near A (n + 1) x z

theorem Near.mono' {X : Type*} {A A' : X → X → Prop} (h : ∀ x y, A x y → A' x y) {n x y}
    (hn : Near A n x y) : Near A' n x y := by
  induction hn with
  | refl n x => exact .refl n x
  | step _ h' ih => exact .step ih (h _ _ h')

theorem Near.le {X : Type*} {A : X → X → Prop} {n x y} (hn : Near A n x y) : ∀ {m}, n ≤ m → Near A m x y := by
  induction hn with
  | refl n x => intro m _; exact .refl m x
  | @step n x y z _ h' ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact .step (ih (by omega)) h'

theorem Near.trans {X : Type*} {A : X → X → Prop} {n m x y z} (h : Near A n x y) (h' : Near A m y z) :
    Near A (n + m) x z := by
  induction h' with
  | refl m y => exact h.le (by omega)
  | step _ h2 ih => exact .step (ih h) h2

theorem Near.symm {X : Type*} {A : X → X → Prop} (hA : ∀ x y, A x y → A y x) {n x y}
    (h : Near A n x y) : Near A n y x := by
  induction h with
  | refl n x => exact .refl n x
  | @step n x y z _ h2 ih => exact ((Near.refl 0 z).step (hA _ _ h2) |>.trans ih).le (by omega)

theorem ball_card {X : Type*} [Fintype X] {A : X → X → Prop} (d : ℕ)
    (hd : ∀ x, {y | A x y}.ncard ≤ d) (n : ℕ) (x : X) : {y | Near A n x y}.ncard ≤ (d + 1) ^ n := by
  classical
  have key : ∃ S : Finset X, S.card ≤ (d + 1) ^ n ∧ ∀ y, Near A n x y → y ∈ S := by
    induction n with
    | zero => exact ⟨{x}, by simp, fun y h => by cases h; simp⟩
    | succ n ih =>
      obtain ⟨S, h1, h2⟩ := ih
      refine ⟨S ∪ S.biUnion fun y => univ.filter (A y), ?_, ?_⟩
      · refine (card_union_le _ _).trans ?_
        have : (S.biUnion fun y => univ.filter (A y)).card ≤ S.card * d := by
          refine card_biUnion_le_card_mul _ _ _ fun y _ => ?_
          have := hd y
          rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
        rw [pow_succ]; nlinarith
      · intro y hy
        rcases hy with _ | ⟨h, h'⟩
        · exact mem_union_left _ (h2 _ (.refl _ _))
        · exact mem_union_right _ (mem_biUnion.2 ⟨_, h2 _ h, by simpa using h'⟩)
  obtain ⟨S, h1, h2⟩ := key
  refine (Set.ncard_le_ncard (t := (S : Set X)) (fun y hy => h2 y hy) S.finite_toSet).trans ?_
  rwa [Set.ncard_coe_finset]

end Pancake.FT
