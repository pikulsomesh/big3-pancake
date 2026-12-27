import OddOrders.Norm

/-! A short cycle with a wide turn exists (`ODD_ORDERS.md`). -/

namespace OddOrders

open HardCase PathTheorem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- A wide step. -/
def Med (a b c : G) (D : Subgroup G) (T : ℕ) (x y : G) : Prop := Adj a D x y ∧ ¬ Nar a b c T x y

/-- A closed chain `y 0, …, y (L-1)` in which all turns are wide, except perhaps the one between
`k - 1` and `k` (which stays between two hexagons), and the last one, which is arbitrary. -/
structure Ech (a b c : G) (D : Subgroup G) (T : ℕ) (y : ℕ → G) (L k : ℕ) : Prop where
  pos : 0 < L
  step : ∀ i, i + 1 < L → Adj a D (y i) (y (i + 1)) ∧ hx a b (y i) ≠ hx a b (y (i + 1))
  med : ∀ i, i + 1 < L → i + 1 ≠ k → Med a b c D T (y i) (y (i + 1))
  close : Adj a D (y (L - 1)) (y 0)

/-- The elements on the way of a word: `1, a w₀, a w₀ a w₁, …`. -/
def ev (a : G) (w : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => ev a w i * a * w i

lemma ev_congr {w w' : ℕ → G} {n : ℕ} (h : ∀ i < n, w i = w' i) : ev a w n = ev a w' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev, ev, ih fun i hi => h i (by omega), h n (by omega)]

section
variable (H : Pts a b c D)
include H

lemma Med.hx {T : ℕ} (hT : 0 < T) {x y : G} (h : Med a b c D T x y) : hx a b x ≠ hx a b y := by
  intro h1
  refine h.2 ?_
  rcases same H (x := x * a) (y := y) (by rw [hx_a H, h1]) h.1 with rfl | rfl
  · exact ⟨0, by simpa using hT, Or.inl (by simp)⟩
  · exact ⟨0, by simpa using hT, Or.inr (by group)⟩

/-- A letter that makes a wide step. -/
def MedL (b c : G) (D : Subgroup G) (T : ℕ) (x : G) : Prop := x ∈ D ∧ ¬ Near b c T x

omit H in
lemma med_ev {T : ℕ} {w : ℕ → G} {i : ℕ} (h : MedL b c D T (w i)) :
    Med a b c D T (ev a w i) (ev a w (i + 1)) := by
  refine ⟨(QuotientGroup.mk_mul_of_mem _ h.1).symm, fun h1 => h.2 ?_⟩
  unfold Nar at h1
  rwa [ev, inv_mul_cancel_left] at h1

lemma med_ev' {T : ℕ} {w : ℕ → G} {i : ℕ} (h : MedL b c D T (w i)) :
    Med a b c D T (ev a w (i + 1) * a) (ev a w i * a) := by
  refine ⟨?_, fun h1 => h.2 ?_⟩
  · unfold Adj; rw [H.aa]; exact QuotientGroup.mk_mul_of_mem _ h.1
  · rw [nar_a H] at h1
    have := Near.inv H h1
    rwa [ev, mul_inv_rev, inv_inv, inv_mul_cancel_left] at this

lemma ech_of {T : ℕ} (hT : 0 < T) {w w' : ℕ → G} {n n' : ℕ} (hw : ∀ i < n, MedL b c D T (w i))
    (hw' : ∀ i < n', MedL b c D T (w' i))
    (h : ((ev a w n * a : G) : G ⧸ D) = (ev a w' n' * a : G))
    (hne : hx a b (ev a w n) ≠ hx a b (ev a w' n')) :
    Ech a b c D T (fun i => if i ≤ n then ev a w i else ev a w' (n + 1 + n' - i) * a)
      (n + n' + 2) (n + 1) := by
  have key : ∀ i, i + 1 < n + n' + 2 → i + 1 ≠ n + 1 → Med a b c D T
      (if i ≤ n then ev a w i else ev a w' (n + 1 + n' - i) * a)
      (if i + 1 ≤ n then ev a w (i + 1) else ev a w' (n + 1 + n' - (i + 1)) * a) := by
    intro i hi hk
    by_cases h1 : i < n
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact med_ev (hw i h1)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      obtain ⟨j, hj⟩ : ∃ j, n + 1 + n' - i = j + 1 := ⟨n + n' - i, by omega⟩
      rw [hj, show n + 1 + n' - (i + 1) = j by omega]
      exact med_ev' H (hw' j (by omega))
  refine ⟨by omega, fun i hi => ?_, key, ?_⟩
  · by_cases hk : i + 1 = n + 1
    · obtain rfl : i = n := by omega
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), show i + 1 + n' - (i + 1) = n' by omega,
        hx_a H]
      exact ⟨h, hne⟩
    · exact ⟨(key i hi hk).1, (key i hi hk).hx H hT⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show n + 1 + n' - (n + n' + 2 - 1) = 0 by omega]
    unfold Adj; rw [H.aa]; rfl

/-- Two different wide words with the same end give such a chain. -/
lemma ech_of_words {T : ℕ} (hT : 0 < T) {w w' : ℕ → G} (hw : ∀ i, MedL b c D T (w i))
    (hw' : ∀ i, MedL b c D T (w' i)) (n : ℕ) (hne : ∃ i < n, w i ≠ w' i)
    (h : ((ev a w n * a : G) : G ⧸ D) = (ev a w' n * a : G)) :
    ∃ y L k, L ≤ 2 * n + 2 ∧ Ech a b c D T y L k := by
  induction n with
  | zero => obtain ⟨i, hi, -⟩ := hne; omega
  | succ n ih =>
    by_cases h1 : hx a b (ev a w (n + 1)) = hx a b (ev a w' (n + 1))
    · rcases same H (x := ev a w (n + 1) * a) (y := ev a w' (n + 1) * a)
        (by rw [hx_a H, hx_a H, h1]) h with h2 | h2
      · have h3 : ev a w n * a * w n = ev a w' n * a * w' n := (mul_right_cancel h2).symm
        have h4 : ((ev a w n * a : G) : G ⧸ D) = (ev a w' n * a : G) := by
          rw [← QuotientGroup.mk_mul_of_mem _ (hw n).1, h3, QuotientGroup.mk_mul_of_mem _ (hw' n).1]
        have h5 : ∃ i < n, w i ≠ w' i := by
          by_contra hcon
          push Not at hcon
          obtain ⟨i, hi, hi'⟩ := hne
          by_cases hin : i < n
          · exact hi' (hcon i hin)
          · obtain rfl : i = n := by omega
            rw [ev_congr hcon] at h3
            exact hi' (mul_left_cancel h3)
        obtain ⟨y, L, k, hL, h6⟩ := ih h5 h4
        exact ⟨y, L, k, by omega, h6⟩
      · have h3 : ev a w' (n + 1) = ev a w (n + 1) * b * a * b := by
          rw [← H.aa (ev a w' (n + 1)), h2, H.aba]
        let w₁ := Function.update w n (w n * b)
        have e1 : ev a w₁ n = ev a w n := ev_congr fun i hi => by
          simp only [w₁]; rw [Function.update_of_ne (by omega)]
        have e2 : ev a w₁ (n + 1) = ev a w (n + 1) * b := by
          rw [ev, ev, e1]; simp only [w₁, Function.update_self, mul_assoc]
        have h4 := ech_of H hT (w := w₁) (w' := w') (n := n + 1) (n' := n) (T := T)
          (fun i _ => by
            by_cases hi : i = n
            · subst hi
              simp only [w₁, Function.update_self]
              exact ⟨D.mul_mem (hw _).1 H.b_mem, fun h => (hw _).2 ((Near.mul_b H).1 h)⟩
            · simp only [w₁]; rw [Function.update_of_ne hi]; exact hw i)
          (fun i _ => hw' i) (by
            rw [e2, ← QuotientGroup.mk_mul_of_mem (ev a w' n * a) (hw' n).1, ← ev, h3, H.pb]) (by
            rw [e2, hx_b H, h1]
            exact ((med_ev (hw' n)).hx H hT).symm)
        exact ⟨_, _, _, by omega, h4⟩
    · exact ⟨_, _, _, by omega, ech_of H hT (fun i _ => hw i) (fun i _ => hw' i) h h1⟩

/-! ### The shortest such chain is a cycle -/

/-- The list of a chain. -/
def lst (y : ℕ → G) (L : ℕ) : List G := (List.range L).map y

omit H [Group G] in
lemma chain_lst {S : G → G → Prop} {y : ℕ → G} {L : ℕ} (hL : 0 < L) :
    Cycle.Chain S (lst y L : Cycle G) ↔ S (y (L - 1)) (y 0) ∧ ∀ i, i + 1 < L → S (y i) (y (i + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have : (lst y (n + 1) : Cycle G) = Cycle.map y (List.range n.succ : Cycle ℕ) := rfl
  rw [this, Cycle.chain_map, Cycle.chain_range_succ]
  refine and_congr Iff.rfl ⟨fun h i hi => h i (by omega), fun h i hi => h i (by omega)⟩

omit H [Group G] in
lemma nodup_lst {α : Type*} (f : G → α) {y : ℕ → G} {L : ℕ}
    (h : ∀ i j, i < j → j < L → f (y i) ≠ f (y j)) : ((lst y L).map f).Nodup := by
  rw [lst, List.map_map]
  refine List.nodup_range.map_on ?_
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  exacts [h i j h1 hj hij, h j i h1 hi hij.symm]

lemma Ech.isCyc {T : ℕ} (hT : 0 < T) {y : ℕ → G} {L k : ℕ} (h : Ech a b c D T y L k)
    (hmin : ∀ y' L' k', Ech a b c D T y' L' k' → L ≤ L') : Cyc a b D (lst y L) := by
  have h0 := h.pos
  have hp : ∀ i j, i < j → j < L → pt D (y i) ≠ pt D (y j) := by
    intro i j hij hj h1
    have := hmin (fun t => y (i + t)) (j - i) (k - i) ⟨by omega, fun t ht => h.step (i + t) (by omega),
      fun t ht hk => h.med (i + t) (by omega) (by omega), by
        have h2 := (h.step (j - 1) (by omega)).1
        rw [show j - 1 + 1 = j by omega] at h2
        beta_reduce
        rw [show i + (j - i - 1) = j - 1 by omega, Nat.add_zero]
        exact Eq.trans h2 h1.symm⟩
    omega
  have h2 : 2 ≤ L := by
    by_contra hL
    have h3 := h.close
    rw [show L - 1 = 0 by omega] at h3
    exact H.ne1 _ h3.symm
  -- the last turn
  have hc : hx a b (y (L - 1)) ≠ hx a b (y 0) := by
    intro h1
    have h3 := h.step 0 (by omega)
    rw [zero_add] at h3
    by_cases hL : L = 2
    · subst hL; exact h3.2 h1.symm
    rcases same H (x := y (L - 1) * a) (y := y 0) (by rw [hx_a H, h1]) h.close with h4 | h4
    · refine hp 1 (L - 1) (by omega) (by omega) ?_
      have h5 := h3.1
      rw [h4] at h5; unfold Adj at h5; rw [H.aa] at h5; exact h5.symm
    · have := hmin (fun t => if t + 2 = L then y (t + 1) * b else y (t + 1)) (L - 1) (k - 1)
        ⟨by omega, fun t ht => ?_, fun t ht hk => ?_, ?_⟩
      · omega
      · beta_reduce
        rw [ite_eq_right (by omega)]
        have h5 := h.step (t + 1) (by omega)
        split_ifs
        · rw [adj_b H, hx_b H]; exact h5
        · exact h5
      · beta_reduce
        rw [ite_eq_right (by omega)]
        have h5 := h.med (t + 1) (by omega) (by omega)
        split_ifs
        · unfold Med; rw [adj_b H, nar_b H]; exact h5
        · exact h5
      · beta_reduce
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        have h5 := h3.1
        rw [h4] at h5
        unfold Adj at h5 ⊢
        rw [H.aba, H.pb] at h5
        rw [show L - 1 - 1 + 1 = L - 1 by omega]
        exact h5
  have hch : Cycle.Chain (Adj a D) (lst y L : Cycle G) :=
    (chain_lst h0).2 ⟨h.close, fun i hi => (h.step i hi).1⟩
  refine ⟨by rw [lst, Ne, List.map_eq_nil_iff, List.range_eq_nil]; omega, nodup_lst _ hp, ?_, hch⟩
  refine nodup_lst _ fun i j hij hj h1 => ?_
  -- the points after `y i` and `y j`
  have a1 := (h.step i (by omega))
  have a2 : ∃ j', j' < L ∧ Adj a D (y j) (y j') ∧ hx a b (y j) ≠ hx a b (y j') ∧ j' ≠ i + 1 := by
    by_cases hjl : j + 1 < L
    · exact ⟨j + 1, hjl, (h.step j hjl).1, (h.step j hjl).2, by omega⟩
    · obtain rfl : j = L - 1 := by omega
      exact ⟨0, h0, h.close, hc, by omega⟩
  obtain ⟨j', hj', a3, a4, a5⟩ := a2
  have hp' : ∀ i j, i < L → j < L → i ≠ j → ((y i : G) : G ⧸ D) ≠ y j := by
    intro i j hi hj hne h3
    rcases lt_or_gt_of_ne hne with h2 | h2
    exacts [hp i j h2 hj h3, hp j i h2 hi h3.symm]
  have n1 := hp' i j (by omega) hj (by omega)
  have n2 := hp' (i + 1) j' (by omega) hj' (Ne.symm a5)
  have a1' : ((y i * a : G) : G ⧸ D) = y (i + 1) := a1.1
  have a3' : ((y j * a : G) : G ⧸ D) = y j' := a3
  have c1 : ((y j : G) : G ⧸ D) = y (i + 1) → False := by
    intro h2
    have : j = i + 1 := by
      by_contra hne; exact hp' j (i + 1) hj (by omega) hne h2
    exact a1.2 (by rw [h1, this])
  have c2 : ((y i : G) : G ⧸ D) = y j' → False := by
    intro h2
    have : i = j' := by
      by_contra hne; exact hp' i j' (by omega) hj' hne h2
    exact a4 (by rw [← h1, this])
  rw [← a1'] at c1 n2
  rw [← a3'] at c2 n2
  rcases (hx_eq H).1 h1 with h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at c1 c2 n1 n2 <;>
    simp only [H.pb, H.aa, H.bb, H.aba, not_true_eq_false, imp_false, ne_eq] at c1 c2 n1 n2

/-- The number of elements of `D` that are near. -/
lemma card_near [Finite G] (T : ℕ) : {x ∈ (D : Set G) | Near b c T x}.ncard ≤ 4 * T := by
  classical
  let F : Finset G := (Finset.Ioo (-(T : ℤ)) T).image (fun j => (c * b) ^ j) ∪
    (Finset.Ioo (-(T : ℤ)) T).image (fun j => (c * b) ^ j * b)
  have h1 : {x ∈ (D : Set G) | Near b c T x} ⊆ F := by
    rintro x ⟨-, j, hj, h | h⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨j, Finset.mem_Ioo.2 (by omega), h.symm⟩))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨j, Finset.mem_Ioo.2 (by omega), h.symm⟩))
  refine (Set.ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_union_le _ _).trans ?_
  have h2 : (Finset.Ioo (-(T : ℤ)) T).card ≤ 2 * T := by rw [Int.card_Ioo]; omega
  have := Finset.card_image_le (s := Finset.Ioo (-(T : ℤ)) T) (f := fun j => (c * b) ^ j)
  have := Finset.card_image_le (s := Finset.Ioo (-(T : ℤ)) T) (f := fun j => (c * b) ^ j * b)
  omega

/-- **Lemma 2.** A cycle with at most `2n + 2` hexagons and a turn of at least `κ (L - 4)`. -/
theorem exists_wide [Finite G] (hG : NoShort a b D) {κ n T : ℕ} (hT : 0 < T) (hκ : κ * (2 * n) ≤ T)
    (hcard : Nat.card (G ⧸ D) < (Nat.card D - 4 * T) ^ n) :
    ∃ l, Wide a b c D κ l ∧ l.length ≤ 2 * n + 2 := by
  classical
  have := Fintype.ofFinite G
  -- two words
  let M := {x : G // MedL b c D T x}
  have hM : Nat.card D - 4 * T ≤ Nat.card M := by
    have h1 : (D : Set G) \ {x ∈ (D : Set G) | Near b c T x} = {x | MedL b c D T x} := by
      ext x; simp only [Set.mem_diff, Set.mem_setOf_eq, MedL, SetLike.mem_coe]; tauto
    have h2 := Set.le_ncard_diff {x ∈ (D : Set G) | Near b c T x} (D : Set G)
    rw [h1] at h2
    have h3 : Nat.card M = {x | MedL b c D T x}.ncard := rfl
    have h4 : Nat.card D = (D : Set G).ncard := rfl
    have := card_near H T
    omega
  have h1 : Fintype.card (G ⧸ D) < Fintype.card (Fin n → M) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard.trans_le (Nat.pow_le_pow_left hM n)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Nat.card_pos (α := G ⧸ D); rw [pow_zero] at hcard; omega
    · exact h
  obtain ⟨m₀⟩ : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := Fintype.card_eq_zero (α := M)
    rw [Fintype.card_fun, Fintype.card_fin, this, zero_pow hn.ne'] at h1
    omega
  let W : (Fin n → M) → ℕ → G := fun f i => if h : i < n then (f ⟨i, h⟩).1 else m₀.1
  have hW : ∀ f i, MedL b c D T (W f i) := by
    intro f i; simp only [W]; split_ifs
    exacts [(f _).2, m₀.2]
  obtain ⟨f, f', hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun f : Fin n → M => ((ev a (W f) n * a : G) : G ⧸ D)) h1
  obtain ⟨y, L, k, hL, hE⟩ := ech_of_words H hT (hW f) (hW f') n (by
    by_contra hcon
    push Not at hcon
    refine hne (funext fun i => Subtype.ext ?_)
    have := hcon i i.2
    simpa [W] using this) hf
  -- the shortest one
  have hex : ∃ L, ∃ y k, Ech a b c D T y L k := ⟨L, y, k, hE⟩
  obtain ⟨y', k', hE'⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ L := Nat.find_min' hex ⟨y, k, hE⟩
  set L' := Nat.find hex
  have hC := hE'.isCyc H hT fun y'' L'' k'' h => Nat.find_min' hex ⟨y'', k'', h⟩
  have h5 := hC.five H hG
  have hlen : (lst y' L').length = L' := by simp [lst]
  rw [hlen] at h5
  refine ⟨lst y' L', ⟨hC, ?_⟩, by omega⟩
  rw [hlen, chain_lst hE'.pos]
  rintro ⟨-, h6⟩
  have hTT : κ * (L' - 4) ≤ T := (Nat.mul_le_mul_left κ (by omega)).trans hκ
  by_cases hk : k' = 1
  · exact (hE'.med 1 (by omega) (by omega)).2 (Nar.mono hTT _ _ (h6 1 (by omega)))
  · exact (hE'.med 0 (by omega) (by omega)).2 (Nar.mono hTT _ _ (h6 0 (by omega)))

/-- A shortest one: a short cycle with a wide turn and without short chords. -/
theorem exists_chordless [Finite G] (hG : NoShort a b D) {κ n T : ℕ} (hT : 0 < T)
    (hκ : κ * (2 * n) ≤ T) (hcard : Nat.card (G ⧸ D) < (Nat.card D - 4 * T) ^ n) :
    ∃ l, Wide a b c D κ l ∧ Chordless a b D l ∧ 5 ≤ l.length ∧ l.length ≤ 2 * n + 2 := by
  classical
  obtain ⟨l, hl, hln⟩ := exists_wide H hG hT hκ hcard
  have hex : ∃ L, ∃ l, Wide a b c D κ l ∧ l.length = L := ⟨_, l, hl, rfl⟩
  obtain ⟨l', hl', hL⟩ := Nat.find_spec hex
  have hle := Nat.find_min' hex ⟨l, hl, rfl⟩
  exact ⟨l', hl', chordless H hG hl' fun l'' h => by
    rw [hL]; exact Nat.find_min' hex ⟨l'', h, rfl⟩, hl'.1.five H hG, by omega⟩

end

end OddOrders
