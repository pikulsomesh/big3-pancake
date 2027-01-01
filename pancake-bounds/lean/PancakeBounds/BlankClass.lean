import PancakeBounds.BlankMean

/-!
# Rows in any number of classes

A row needs its slots in a certain order and leaves them in another order. The rows of one class share no slot, so they can run in any
sequence; we take the mean over all sequences. By `mean_many` the demands on the order of the slots cost on average at most `ε` for a row, except for
the first few and the last few rows of the class, where they cost a bounded amount. `schedule` does the classes one after the other.
-/

namespace Pancake.Blank.Sched
open Pancake.Rows Pancake.FT Finset

/-! ### Steps in random order -/

section chain
variable {ι : Type} [DecidableEq ι]

/-- a set of `e` elements with one element outside it is a set of `e + 1` elements with one element of it -/
theorem pairs_sum (L : Finset ι) (e : ℕ) (f : Finset ι → ι → ℚ) :
    ∑ E ∈ powersetCard e L, ∑ i ∈ L \ E, f (insert i E) i = ∑ E ∈ powersetCard (e + 1) L, ∑ i ∈ E, f E i := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨E, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩, mem_insert_self _ _⟩
  · rintro ⟨E, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩, h.1.1 h.2, notMem_erase _ _⟩
  · rintro ⟨E, i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    rw [erase_insert h.2.2]
  · rintro ⟨E, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h ⊢
    rw [insert_erase h.2]
  · rintro ⟨E, i⟩ h
    rfl

/-- one layer: the mean of `F` over the sets of `e` elements and over the sets of `e + 1` elements -/
theorem layer_step {L : Finset ι} {F : Finset ι → ℚ} {a b : Finset ι → ι → ℚ} {η : ℕ → ℚ}
    (h : ∀ E ⊆ L, ∀ i ∈ L \ E, F E + a E i ≤ F (insert i E) + b (insert i E) i)
    (ha : ∀ E ⊆ L, -(η (L \ E).card * (L \ E).card) ≤ ∑ i ∈ L \ E, a E i)
    (hb : ∀ E ⊆ L, ∑ i ∈ E, b E i ≤ η E.card * E.card) {e : ℕ} (he : e < L.card) :
    (∑ E ∈ powersetCard e L, F E) / (L.card.choose e : ℚ) ≤
      (∑ E ∈ powersetCard (e + 1) L, F E) / (L.card.choose (e + 1) : ℚ) + (η (L.card - e) + η (e + 1)) := by
  have hc : ∀ E ∈ powersetCard e L, (L \ E).card = L.card - e := fun E hE => by
    rw [card_sdiff_of_subset (mem_powersetCard.1 hE).1, (mem_powersetCard.1 hE).2]
  have h1 : ∑ E ∈ powersetCard e L, ∑ i ∈ L \ E, (F E + a E i) ≤ ∑ E ∈ powersetCard (e + 1) L, ∑ i ∈ E, (F E + b E i) := by
    rw [← pairs_sum L e fun E i => F E + b E i]
    exact sum_le_sum fun E hE => sum_le_sum fun i hi => h E (mem_powersetCard.1 hE).1 i hi
  have h2 : ∑ E ∈ powersetCard e L, (((L.card - e : ℕ) : ℚ) * F E - η (L.card - e) * (L.card - e : ℕ)) ≤
      ∑ E ∈ powersetCard e L, ∑ i ∈ L \ E, (F E + a E i) := by
    refine sum_le_sum fun E hE => ?_
    have := ha E (mem_powersetCard.1 hE).1
    rw [hc E hE] at this
    rw [sum_add_distrib, sum_const, hc E hE, nsmul_eq_mul]
    linarith
  have h3 : ∑ E ∈ powersetCard (e + 1) L, ∑ i ∈ E, (F E + b E i) ≤
      ∑ E ∈ powersetCard (e + 1) L, (((e + 1 : ℕ) : ℚ) * F E + η (e + 1) * (e + 1 : ℕ)) := by
    refine sum_le_sum fun E hE => ?_
    have := hb E (mem_powersetCard.1 hE).1
    rw [(mem_powersetCard.1 hE).2] at this
    rw [sum_add_distrib, sum_const, (mem_powersetCard.1 hE).2, nsmul_eq_mul]
    linarith
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_powersetCard, nsmul_eq_mul] at h2
  rw [sum_add_distrib, ← mul_sum, sum_const, card_powersetCard, nsmul_eq_mul] at h3
  have h4 : ((L.card.choose (e + 1) : ℕ) : ℚ) * (e + 1 : ℕ) = (L.card.choose e : ℕ) * (L.card - e : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq L.card e
  have c0 : (0 : ℚ) < (L.card.choose e : ℕ) := by exact_mod_cast Nat.choose_pos he.le
  have c1 : (0 : ℚ) < (L.card.choose (e + 1) : ℕ) := by exact_mod_cast Nat.choose_pos he
  have c2 : (0 : ℚ) < (L.card - e : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt he
  have c3 : (0 : ℚ) < (e + 1 : ℕ) := by positivity
  generalize ((L.card.choose (e + 1) : ℕ) : ℚ) = C1 at *
  generalize ((L.card.choose e : ℕ) : ℚ) = C0 at *
  generalize ((L.card - e : ℕ) : ℚ) = n at *
  generalize ((e + 1 : ℕ) : ℚ) = k at *
  generalize ∑ E ∈ powersetCard e L, F E = S0 at *
  generalize ∑ E ∈ powersetCard (e + 1) L, F E = S1 at *
  have h5 : S0 / C0 = n * S0 / (C0 * n) := by field_simp
  have h6 : S1 / C1 = k * S1 / (C0 * n) := by rw [← h4]; field_simp
  rw [h5, h6, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  have h7 : C1 * (η (e + 1) * k) = C0 * n * η (e + 1) := by rw [← h4]; ring
  linarith

/-- **Steps in random order.** `F E` is the value after the steps of `E`. One more step `i` costs at most `v i` and two errors: `a` depends on the set
before the step, `b` on the set after it. If for every set the errors have a small sum, all steps together cost little more than the sum of `v`. -/
theorem chain_mean {L : Finset ι} {F : Finset ι → ℚ} {v : ι → ℚ} {a b : Finset ι → ι → ℚ} {η : ℕ → ℚ}
    (h : ∀ E ⊆ L, ∀ i ∈ L \ E, F E + a E i ≤ v i + F (insert i E) + b (insert i E) i)
    (ha : ∀ E ⊆ L, -(η (L \ E).card * (L \ E).card) ≤ ∑ i ∈ L \ E, a E i)
    (hb : ∀ E ⊆ L, ∑ i ∈ E, b E i ≤ η E.card * E.card) :
    F ∅ ≤ F L + ∑ i ∈ L, v i + 2 * ∑ n ∈ range L.card, η (n + 1) := by
  have h1 : ∀ e ≤ L.card, (∑ E ∈ powersetCard 0 L, (F E + ∑ i ∈ E, v i)) / (L.card.choose 0 : ℚ) ≤
      (∑ E ∈ powersetCard e L, (F E + ∑ i ∈ E, v i)) / (L.card.choose e : ℚ) +
        ∑ n ∈ range e, (η (L.card - n) + η (n + 1)) := by
    intro e
    induction e with
    | zero => intro _; simp
    | succ e ih =>
      intro he
      refine (ih (by omega)).trans ?_
      have := layer_step (L := L) (F := fun E => F E + ∑ i ∈ E, v i) (a := a) (b := b) (η := η) (fun E hE i hi => by
        have := h E hE i hi
        have h2 := (mem_sdiff.1 hi).2
        rw [sum_insert h2]
        linarith) ha hb he
      rw [sum_range_succ]
      linarith
  have h2 := h1 L.card le_rfl
  have h3 : ∑ n ∈ range L.card, η (L.card - n) = ∑ n ∈ range L.card, η (n + 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun n hn => ?_
    have := mem_range.1 hn
    congr 1; omega
  rw [sum_add_distrib (f := fun n => η (L.card - n)), h3] at h2
  simp only [powersetCard_zero, sum_singleton, sum_empty, powersetCard_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, div_one,
    add_zero] at h2
  linarith

end chain

/-- the two error bounds of a class add up to little -/
theorem eta_sum {ε K : ℚ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (q₀ q : ℕ) :
    2 * ∑ n ∈ range q, (if q₀ ≤ n + 1 then ε / 2 else K) ≤ ε * q + 2 * q₀ * K := by
  have h1 : ∑ n ∈ range q, (if q₀ ≤ n + 1 then ε / 2 else K) ≤ ∑ n ∈ range q, (ε / 2 + if n < q₀ then K else 0) := by
    refine sum_le_sum fun n _ => ?_
    by_cases h : q₀ ≤ n + 1
    · rw [ite_eq_left h]; split_ifs <;> linarith
    · rw [ite_eq_right h, ite_eq_left (by omega)]; linarith
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul] at h1
  have h2 : (((range q).filter fun n => n < q₀).card : ℚ) ≤ q₀ := by
    have : (range q).filter (fun n => n < q₀) ⊆ range q₀ := fun n hn => mem_range.2 (mem_filter.1 hn).2
    exact_mod_cast (card_le_card this).trans_eq (card_range _)
  have h3 := mul_le_mul_of_nonneg_right h2 hK
  linarith

/-! ### One row -/

/-- one flip of the slots is one flip of the whole stack -/
theorem lip_flat {α S : Type} {D : Stack α → ℚ} (hD : Lip D) (Y : S → Stack α) : Lip fun W : Stack S => D (flat Y W) := by
  intro A B
  have := hD (flat Y A) (flat Y B)
  rwa [← flat_rv, ← flat_append, ← flat_append] at this

open Classical in
/-- **One row.** It costs its flips, if its slots lie in the order that it needs before, and in the order that it leaves after. -/
theorem row_step {α S : Type} [Fintype S] {X : Finset S} {Y Y' : S → Stack α} {v : ℕ} {w w' : Stack S} {φ : Stack S → Stack S}
    (hw : OrderOf X w) (hw' : OrderOf X w') (hφ : Set.InjOn φ {W | Full W})
    (h : ∀ W, Full W → res X W = w → Full (φ W) ∧ res X (φ W) = w' ∧
      ∀ Z Z' : S → Stack α, (∀ s ∈ X, Z s = Y s) → (∀ s ∈ X, Z' s = Y' s) → (∀ s ∉ X, Z' s = Z s) →
        SReach v (flat Z W) (flat Z' (φ W)))
    {Z Z' : S → Stack α} (h1 : ∀ s ∈ X, Z s = Y s) (h2 : ∀ s ∈ X, Z' s = Y' s) (h3 : ∀ s ∉ X, Z' s = Z s)
    {D : Stack α → ℚ} (hD : Lip D) :
    cmean X w (fun W => D (flat Z W)) ≤ v + cmean X w' fun W => D (flat Z' W) := by
  have c1 := card_res (S := S) hw
  have c2 := card_res (S := S) hw'
  have c0 := allSt_pos (S := S)
  unfold cmean
  set A := (allSt S).filter fun W => res X W = w with hA
  set B := (allSt S).filter fun W => res X W = w' with hB
  have hwt : 0 < wt X.card := by unfold wt; positivity
  have h4 : A.card = B.card := Nat.eq_of_mul_eq_mul_right hwt (c1.trans c2.symm)
  have h5 : 0 < A.card := Nat.pos_of_mul_pos_right (c1 ▸ c0)
  have h6 : ∀ W ∈ A, Full W ∧ res X W = w := fun W hW => ⟨mem_allSt.1 (mem_filter.1 hW).1, (mem_filter.1 hW).2⟩
  have h7 : Set.InjOn φ A := fun W hW W' hW' e => hφ (h6 W hW).1 (h6 W' hW').1 e
  have h8 : A.image φ = B := by
    refine eq_of_subset_of_card_le (fun V hV => ?_) ?_
    · obtain ⟨W, hW, rfl⟩ := mem_image.1 hV
      obtain ⟨h8, h9, -⟩ := h W (h6 W hW).1 (h6 W hW).2
      exact mem_filter.2 ⟨mem_allSt.2 h8, h9⟩
    · rw [card_image_of_injOn h7, h4]
  have h9 : ∑ W ∈ A, D (flat Z W) ≤ ∑ W ∈ A, ((v : ℚ) + D (flat Z' (φ W))) := by
    refine sum_le_sum fun W hW => ?_
    have := lip_reach hD ((h W (h6 W hW).1 (h6 W hW).2).2.2 Z Z' h1 h2 h3)
    linarith [(abs_le.1 this).2]
  have h10 : ∑ V ∈ B, D (flat Z' V) = ∑ W ∈ A, D (flat Z' (φ W)) := by
    rw [← h8, sum_image h7]
  have h11 : (0 : ℚ) < A.card := by exact_mod_cast h5
  rw [h10, ← h4, div_le_iff₀ h11, add_mul, div_mul_cancel₀ _ h11.ne']
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h9
  linarith

/-! ### The contents of the slots when a set of rows is done -/

section contents
variable {α S : Type} {N : ℕ} {X : ℕ → Finset S} {Y : ℕ → S → Stack α}

/-- the first row that touches the slot `s` and is not in `E`, or `N` -/
noncomputable def nxt (N : ℕ) (X : ℕ → Finset S) (E : Finset ℕ) (s : S) : ℕ := sInf {j | N ≤ j ∨ (j ∉ E ∧ s ∈ X j)}

/-- the contents of the slots when the rows of `E` are done -/
noncomputable def cont (N : ℕ) (X : ℕ → Finset S) (Y : ℕ → S → Stack α) (E : Finset ℕ) (s : S) : Stack α := Y (nxt N X E s) s

theorem nxt_le (E : Finset ℕ) (s : S) : nxt N X E s ≤ N := Nat.sInf_le (Or.inl le_rfl)

theorem nxt_min {E : Finset ℕ} {s : S} {j : ℕ} (h : j < nxt N X E s) (hs : s ∈ X j) : j ∈ E := by
  by_contra hj
  exact Nat.notMem_of_lt_sInf h (Or.inr ⟨hj, hs⟩)

theorem le_nxt {E : Finset ℕ} {s : S} {k : ℕ} (hk : k ≤ N) (h : ∀ j < k, s ∈ X j → j ∈ E) : k ≤ nxt N X E s := by
  have h1 : N ≤ nxt N X E s ∨ (nxt N X E s ∉ E ∧ s ∈ X (nxt N X E s)) :=
    Nat.sInf_mem (s := {j | N ≤ j ∨ (j ∉ E ∧ s ∈ X j)}) ⟨N, Or.inl le_rfl⟩
  by_contra hlt
  push Not at hlt
  rcases h1 with h1 | ⟨h1, h2⟩
  · omega
  · exact h1 (h _ hlt h2)

/-- a slot keeps its contents while no row touches it -/
theorem keep (hY : ∀ k < N, ∀ s ∉ X k, Y (k + 1) s = Y k s) {s : S} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N)
    (h : ∀ k, i ≤ k → k < j → s ∉ X k) : Y j s = Y i s := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [hY j hj s (h j hij (Nat.lt_succ_self j)), ih (by omega) fun k h1 h2 => h k h1 (by omega)]

/-- before row `k` -/
theorem cont_at {E : Finset ℕ} {k : ℕ} (hk : k < N) (hE : k ∉ E) {s : S} (hs : s ∈ X k) (h : ∀ j < k, s ∈ X j → j ∈ E) :
    cont N X Y E s = Y k s := by
  have h1 : nxt N X E s = k := le_antisymm (Nat.sInf_le (Or.inr ⟨hE, hs⟩)) (le_nxt hk.le h)
  rw [cont, h1]

/-- after row `k` -/
theorem cont_next (hY : ∀ k < N, ∀ s ∉ X k, Y (k + 1) s = Y k s) {E : Finset ℕ} {k : ℕ} (hk : k < N) {s : S}
    (h : ∀ j < k, s ∈ X j → j ∈ E) (h' : ∀ j < N, k < j → s ∈ X j → j ∉ E) : cont N X Y (insert k E) s = Y (k + 1) s := by
  refine keep hY (le_nxt hk fun j hj hs => ?_) (nxt_le _ _) fun j h1 h2 hs => ?_
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact mem_insert_of_mem (h j hj hs)
    · exact mem_insert_self _ _
  · rcases mem_insert.1 (nxt_min h2 hs) with rfl | h3
    · omega
    · exact h' j (h2.trans_le (nxt_le _ _)) h1 hs h3

/-- row `k` does not change the other slots -/
theorem cont_off {E : Finset ℕ} {k : ℕ} {s : S} (hs : s ∉ X k) : cont N X Y (insert k E) s = cont N X Y E s := by
  have h1 : {j | N ≤ j ∨ (j ∉ insert k E ∧ s ∈ X j)} = {j | N ≤ j ∨ (j ∉ E ∧ s ∈ X j)} := by
    ext j
    simp only [Set.mem_ofPred_eq, mem_insert, not_or]
    constructor
    · rintro (h | ⟨⟨_, h⟩, h'⟩)
      exacts [Or.inl h, Or.inr ⟨h, h'⟩]
    · rintro (h | ⟨h, h'⟩)
      exacts [Or.inl h, Or.inr ⟨⟨fun e => hs (e ▸ h'), h⟩, h'⟩]
  rw [cont, cont, nxt, nxt, h1]

/-- at the start -/
theorem cont_empty (hY : ∀ k < N, ∀ s ∉ X k, Y (k + 1) s = Y k s) : cont N X Y ∅ = Y 0 :=
  funext fun _ => keep hY (Nat.zero_le _) (nxt_le _ _) fun _ _ h hs => absurd (nxt_min h hs) (notMem_empty _)

/-- at the end -/
theorem cont_all {E : Finset ℕ} (h : ∀ j < N, (X j).Nonempty → j ∈ E) : cont N X Y E = Y N := by
  funext s
  rw [cont, le_antisymm (nxt_le _ _) (le_nxt le_rfl fun j hj hs => h j hj ⟨s, hs⟩)]

end contents

/-! ### One class -/

/-- the errors of rows on different slots have a small sum -/
theorem mean_errs (R : ℕ) {ε : ℚ} (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (S : Type) [Fintype S] (ι : Type) (I : Finset ι) (X : ι → Finset S)
    (w : ι → Stack S) (D : Stack S → ℚ), (∀ i ∈ I, (X i).card ≤ R) → (∀ i ∈ I, OrderOf (X i) (w i)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (X i) (X j)) → Lip D →
    |∑ i ∈ I, (cmean (X i) (w i) D - mean D)| ≤ (if q₀ ≤ I.card then ε else 6 * R + 3) * I.card := by
  obtain ⟨q₀, hq⟩ := mean_many R hε
  refine ⟨q₀, fun S _ ι I X w D hX hw hd hD => ?_⟩
  by_cases h : q₀ ≤ I.card
  · rw [ite_eq_left h]
    exact hq S ι I X w D h hX hw hd hD
  · rw [ite_eq_right h, mul_comm, ← nsmul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun i hi => ?_)
    have h1 := mean_one (hw i hi) hD
    have h2 : ((X i).card : ℚ) ≤ R := by exact_mod_cast hX i hi
    linarith

/-- the rows below level `l` (rows without slots do nothing and are left out) -/
def below {S : Type} (N : ℕ) (X : ℕ → Finset S) (lev : ℕ → ℕ) (l : ℕ) : Finset ℕ :=
  (range N).filter fun k => (X k).Nonempty ∧ lev k < l

/-- the rows of level `l` -/
def level {S : Type} (N : ℕ) (X : ℕ → Finset S) (lev : ℕ → ℕ) (l : ℕ) : Finset ℕ :=
  (range N).filter fun k => (X k).Nonempty ∧ lev k = l

theorem mem_below {S : Type} {N : ℕ} {X : ℕ → Finset S} {lev : ℕ → ℕ} {l k : ℕ} :
    k ∈ below N X lev l ↔ k < N ∧ (X k).Nonempty ∧ lev k < l := by simp [below]

theorem mem_level {S : Type} {N : ℕ} {X : ℕ → Finset S} {lev : ℕ → ℕ} {l k : ℕ} :
    k ∈ level N X lev l ↔ k < N ∧ (X k).Nonempty ∧ lev k = l := by simp [level]

/-- **One class.** After all rows of lower levels, the rows of level `l` together cost their flips, `ε` for each, and a constant. -/
theorem level_step (R : ℕ) {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ (α S : Type) [Fintype S] (N : ℕ) (X : ℕ → Finset S) (Y : ℕ → S → Stack α)
    (v lev : ℕ → ℕ) (D : Stack α → ℚ), Lip D →
    (∀ k < N, (X k).card ≤ R) →
    (∀ k < N, ∀ s ∉ X k, Y (k + 1) s = Y k s) →
    (∀ k < N, (X k).Nonempty → Exec (X k) (Y k) (Y (k + 1)) (v k)) →
    (∀ k < N, ∀ l < N, k < l → ∀ s ∈ X k, s ∈ X l → lev k < lev l) → ∀ l : ℕ,
    mean (fun W : Stack S => D (flat (cont N X Y (below N X lev l)) W)) ≤
      mean (fun W : Stack S => D (flat (cont N X Y (below N X lev l ∪ level N X lev l)) W)) +
        ∑ k ∈ level N X lev l, ((v k : ℚ) + ε) + C := by
  obtain ⟨q₀, hq⟩ := mean_errs R (half_pos hε)
  refine ⟨2 * q₀ * (6 * R + 3), fun α S _ N X Y v lev D hD hX hY hE hl l => ?_⟩
  have h0 : ∀ k, ∃ (w w' : Stack S) (φ : Stack S → Stack S), k ∈ level N X lev l → OrderOf (X k) w ∧ OrderOf (X k) w' ∧
      Set.InjOn φ {W | Full W} ∧ ∀ W, Full W → res (X k) W = w → Full (φ W) ∧ res (X k) (φ W) = w' ∧
        ∀ Z Z' : S → Stack α, (∀ s ∈ X k, Z s = Y k s) → (∀ s ∈ X k, Z' s = Y (k + 1) s) → (∀ s ∉ X k, Z' s = Z s) →
          SReach (v k) (flat Z W) (flat Z' (φ W)) := by
    intro k
    by_cases hk : k ∈ level N X lev l
    · obtain ⟨h1, h2, -⟩ := mem_level.1 hk
      obtain ⟨w, w', φ, h⟩ := hE k h1 h2
      exact ⟨w, w', φ, fun _ => h⟩
    · exact ⟨[], [], id, fun h => absurd h hk⟩
  choose w w' φ hφ using h0
  have hdisj : ∀ i ∈ level N X lev l, ∀ j ∈ level N X lev l, i ≠ j → Disjoint (X i) (X j) := by
    intro i hi j hj hij
    obtain ⟨h1, -, h2⟩ := mem_level.1 hi
    obtain ⟨h3, -, h4⟩ := mem_level.1 hj
    rw [Finset.disjoint_left]
    intro s h5 h6
    rcases lt_or_gt_of_ne hij with h | h
    · have := hl i h1 j h3 h s h5 h6; omega
    · have := hl j h3 i h1 h s h6 h5; omega
  have herr : ∀ (u : ℕ → Stack S), (∀ k ∈ level N X lev l, OrderOf (X k) (u k)) → ∀ I ⊆ level N X lev l, ∀ E : Finset ℕ,
      |∑ i ∈ I, (cmean (X i) (u i) (fun W => D (flat (cont N X Y E) W)) - mean fun W => D (flat (cont N X Y E) W))| ≤
        (if q₀ ≤ I.card then ε / 2 else 6 * R + 3) * I.card := fun u hu I hI E =>
    hq S ℕ I X u _ (fun i hi => hX i (mem_level.1 (hI hi)).1) (fun i hi => hu i (hI hi))
      (fun i hi j hj => hdisj i (hI hi) j (hI hj)) (lip_flat hD _)
  have key := chain_mean (L := level N X lev l)
    (F := fun E => mean fun W : Stack S => D (flat (cont N X Y (below N X lev l ∪ E)) W)) (v := fun k => (v k : ℚ))
    (a := fun E i => cmean (X i) (w i) (fun W => D (flat (cont N X Y (below N X lev l ∪ E)) W)) -
      mean fun W => D (flat (cont N X Y (below N X lev l ∪ E)) W))
    (b := fun E i => cmean (X i) (w' i) (fun W => D (flat (cont N X Y (below N X lev l ∪ E)) W)) -
      mean fun W => D (flat (cont N X Y (below N X lev l ∪ E)) W))
    (η := fun n => if q₀ ≤ n then ε / 2 else 6 * R + 3) ?_ ?_ ?_
  · rw [union_empty] at key
    have h1 := eta_sum (ε := ε) (K := 6 * R + 3) (by positivity) hε.le q₀ (level N X lev l).card
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith
  · intro E hEL i hi
    obtain ⟨hi, hiE⟩ := mem_sdiff.1 hi
    obtain ⟨h1, h2, h3, h4⟩ := hφ i hi
    obtain ⟨h5, h6, h7⟩ := mem_level.1 hi
    have h8 : i ∉ below N X lev l ∪ E := by
      rw [mem_union, not_or]
      exact ⟨fun h => by have := (mem_below.1 h).2.2; omega, hiE⟩
    have h9 : ∀ s ∈ X i, ∀ j < i, s ∈ X j → j ∈ below N X lev l ∪ E := fun s hs j hj hsj =>
      mem_union_left _ (mem_below.2 ⟨hj.trans h5, ⟨s, hsj⟩, h7 ▸ hl j (hj.trans h5) i h5 hj s hsj hs⟩)
    have h10 : ∀ s ∈ X i, ∀ j < N, i < j → s ∈ X j → j ∉ below N X lev l ∪ E := by
      intro s hs j hj hij hsj h
      have h11 := hl i h5 j hj hij s hs hsj
      rcases mem_union.1 h with h | h
      · have := (mem_below.1 h).2.2; omega
      · have := (mem_level.1 (hEL h)).2.2; omega
    have := row_step h1 h2 h3 h4 (Z := cont N X Y (below N X lev l ∪ E)) (Z' := cont N X Y (insert i (below N X lev l ∪ E)))
      (fun s hs => cont_at h5 h8 hs (h9 s hs)) (fun s hs => cont_next hY h5 (h9 s hs) (h10 s hs)) (fun s hs => cont_off hs) hD
    rw [union_insert]
    linarith
  · intro E _
    exact (abs_le.1 (herr w (fun k hk => (hφ k hk).1) _ sdiff_subset _)).1
  · intro E hE
    exact (abs_le.1 (herr w' (fun k hk => (hφ k hk).2.1) _ hE _)).2

theorem below_succ {S : Type} (N : ℕ) (X : ℕ → Finset S) (lev : ℕ → ℕ) (l : ℕ) :
    below N X lev (l + 1) = below N X lev l ∪ level N X lev l := by
  ext k
  rw [mem_union, mem_below, mem_below, mem_level, Nat.lt_succ_iff_lt_or_eq]
  tauto

theorem below_level {S : Type} (N : ℕ) (X : ℕ → Finset S) (lev : ℕ → ℕ) (l : ℕ) : Disjoint (below N X lev l) (level N X lev l) :=
  Finset.disjoint_left.2 fun _ h h' => by have := (mem_below.1 h).2.2; have := (mem_level.1 h').2.2; omega

end Pancake.Blank.Sched

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset Sched

open Classical in
/-- **Rows in any number of classes.** Row `k` changes the contents of the slots `X k` from `Y k` to `Y (k + 1)` with `v k` flips.
If rows that share a slot are in increasing levels, all rows together cost little more than the sum of their flips,
on the mean over all orders of the slots. -/
theorem schedule (R : ℕ) {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ (α S : Type) [Fintype S] (N : ℕ) (X : ℕ → Finset S) (Y : ℕ → S → Stack α)
    (v lev : ℕ → ℕ) (m : ℕ) (D : Stack α → ℚ), Lip D →
    (∀ k < N, (X k).card ≤ R) →
    (∀ k < N, ∀ s ∉ X k, Y (k + 1) s = Y k s) →
    (∀ k < N, (X k).Nonempty → Exec (X k) (Y k) (Y (k + 1)) (v k)) →
    (∀ k < N, ∀ l < N, k < l → ∀ s ∈ X k, s ∈ X l → lev k < lev l) →
    (∀ k < N, (X k).Nonempty → lev k < m) →
    mean (fun W : Stack S => D (flat (Y 0) W)) ≤ mean (fun W : Stack S => D (flat (Y N) W)) +
      ∑ k ∈ (range N).filter (fun k => (X k).Nonempty), ((v k : ℚ) + ε) + C * m := by
  obtain ⟨C, hC⟩ := level_step R hε
  refine ⟨C, fun α S _ N X Y v lev m D hD hX hY hE hl hm => ?_⟩
  have h : ∀ l : ℕ, mean (fun W : Stack S => D (flat (Y 0) W)) ≤ mean (fun W : Stack S => D (flat (cont N X Y (below N X lev l)) W)) +
      ∑ k ∈ below N X lev l, ((v k : ℚ) + ε) + C * l := by
    intro l
    induction l with
    | zero =>
      have h1 : below N X lev 0 = ∅ := by ext k; simp [mem_below]
      rw [h1, cont_empty hY]; simp
    | succ l ih =>
      have h1 := hC α S N X Y v lev D hD hX hY hE hl l
      rw [below_succ, sum_union (below_level N X lev l)]
      push_cast
      linarith
  have h1 : below N X lev m = (range N).filter fun k => (X k).Nonempty := by
    ext k
    rw [mem_below, mem_filter, mem_range]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hm k h.1 h.2⟩⟩
  have h2 := h m
  rwa [cont_all fun j hj hs => mem_below.2 ⟨hj, hs, hm j hj hs⟩, h1] at h2

end Pancake.Blank
