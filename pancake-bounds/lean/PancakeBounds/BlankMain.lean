import PancakeBounds.BlankRuns
import PancakeBounds.BlankMark

/-!
# Free blanks

A stack has letters of a set `H` and other letters, the blanks. A flip is *priced* if it has a letter of `H` on top before or after. The
theorem `free_blanks` says that the letters of `H` alone need at most as many flips as there are priced flips, up to `ε |H| + C` and a
constant for each stretch of letters of `H` at the start and at the end.

`run_bound` proves this for a set `H` that is prepared for it. Here we remove a few letters from `H`, so that the rest is prepared:

* markers (`exists_short`): without them a priced flip sees few letters on average;
* letters that come to the top with the last flip of a window of `R` priced flips (`exists_ends`);
* the letters on top at the start and at the end (`exists_tops`);
* letters that are seen twice at a bad distance (`exists_level`), for the best one of `G` scales.

A removed letter costs at most ten flips (`dist_remove`). If there are at least `3 |H|` priced flips, there is nothing to prove.
-/

namespace Pancake.Blank.Free
open Pancake.Rows Pancake.FT Finset

variable {α : Type}

/-! ### The priced flips and their numbers -/

open Classical in
/-- the priced flips before flip `F` -/
noncomputable def paid (H : Finset α) (T : ℕ → Stack α) (F : ℕ) : Finset ℕ := (range F).filter (Priced H T)

theorem mem_paid {H : Finset α} {T : ℕ → Stack α} {F i : ℕ} : i ∈ paid H T F ↔ i < F ∧ Priced H T i := by
  classical
  simp [paid]

theorem card_paid (H : Finset α) (T : ℕ → Stack α) (F : ℕ) : (paid H T F).card = price H T F := rfl

theorem priced_mono {H H' : Finset α} (h : H' ⊆ H) {T : ℕ → Stack α} {i : ℕ} (hp : Priced H' T i) : Priced H T i := by
  rcases hp with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact .inl ⟨a, h h1, h2⟩
  · exact .inr ⟨a, h h1, h2⟩

theorem price_subset {H H' : Finset α} (h : H' ⊆ H) (T : ℕ → Stack α) (F : ℕ) : price H' T F ≤ price H T F :=
  card_le_card (s := paid H' T F) (t := paid H T F) fun i hi => by
    rw [mem_paid] at hi ⊢
    exact ⟨hi.1, priced_mono h hi.2⟩

theorem price_mono (H : Finset α) (T : ℕ → Stack α) {i k : ℕ} (h : i ≤ k) : price H T i ≤ price H T k :=
  card_le_card (s := paid H T i) (t := paid H T k) fun x hx => by
    rw [mem_paid] at hx ⊢
    exact ⟨by omega, hx.2⟩

theorem price_succ {H : Finset α} {T : ℕ → Stack α} {i : ℕ} (h : Priced H T i) : price H T (i + 1) = price H T i + 1 := by
  classical
  unfold price
  rw [range_add_one, filter_insert, ite_eq_left h, card_insert_of_notMem (by simp)]

/-- `price H T i` is the number of the priced flip `i`; these numbers increase -/
theorem price_lt {H : Finset α} {T : ℕ → Stack α} {i k : ℕ} (h : i < k) (hp : Priced H T i) : price H T i < price H T k := by
  have h1 := price_succ hp
  have h2 := price_mono H T (show i + 1 ≤ k from h)
  omega

theorem price_inj {H : Finset α} {T : ℕ → Stack α} {i k : ℕ} (hi : Priced H T i) (hk : Priced H T k)
    (h : price H T i = price H T k) : i = k := by
  rcases lt_trichotomy i k with h1 | h1 | h1
  · have := price_lt h1 hi; omega
  · exact h1
  · have := price_lt h1 hk; omega

/-! ### The letters that a flip sees -/

theorem lead_nil (H : Finset α) : lead H [] = [] := rfl

theorem lead_cons (H : Finset α) (x : End α) (A : Stack α) [Decidable (x.1 ∈ H)] :
    lead H (x :: A) = if x.1 ∈ H then x.1 :: lead H A else [] := by
  unfold lead
  by_cases h : x.1 ∈ H <;> simp [h]

theorem mem_lead {H : Finset α} {A : Stack α} {a : α} (h : a ∈ lead H A) : a ∈ H := by
  classical
  induction A with
  | nil => simp [lead_nil] at h
  | cons x A ih =>
    rw [lead_cons] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · subst h; assumption
      · exact ih h
    · simp at h

theorem lead_nodup (H : Finset α) {A : Stack α} (h : (A.map Prod.fst).Nodup) : (lead H A).Nodup :=
  h.sublist ((List.takeWhile_sublist _).map _)

/-- without the letters of `Z`, the stretch ends at the first letter of `Z` -/
theorem lead_sdiff [DecidableEq α] (H Z : Finset α) (A : Stack α) :
    lead (H \ Z) A = (lead H A).takeWhile fun a => decide (a ∉ Z) := by
  classical
  induction A with
  | nil => simp [lead_nil]
  | cons x A ih =>
    rw [lead_cons, lead_cons, ih]
    by_cases h1 : x.1 ∈ H <;> by_cases h2 : x.1 ∈ Z <;> simp [h1, h2]

theorem lead_mono {H H' : Finset α} (h : H' ⊆ H) (A : Stack α) : lead H' A <+: lead H A := by
  classical
  have : H' = H \ (H \ H') := (Finset.sdiff_sdiff_eq_self h).symm
  rw [this, lead_sdiff]
  exact List.takeWhile_prefix _

theorem mem_near {H : Finset α} {A B : Stack α} {a : α} (h : a ∈ near H A B) : a ∈ H := by
  simp only [near, List.mem_append] at h
  rcases h with h | h | h <;> exact mem_lead h

theorem near_mono {H H' : Finset α} (h : H' ⊆ H) {A B : Stack α} {a : α} (ha : a ∈ near H' A B) : a ∈ near H A B := by
  simp only [near, List.mem_append] at ha ⊢
  rcases ha with ha | ha | ha
  · exact .inl ((lead_mono h A).subset ha)
  · exact .inr (.inl ((lead_mono h (rv A)).subset ha))
  · exact .inr (.inr ((lead_mono h B).subset ha))

theorem near_length [DecidableEq α] {H H' Z : Finset α} (h : H' ⊆ H \ Z) (A B : Stack α) :
    (near H' A B).length ≤ ((lead H A).takeWhile fun a => decide (a ∉ Z)).length +
      (((lead H (rv A)).takeWhile fun a => decide (a ∉ Z)).length + ((lead H B).takeWhile fun a => decide (a ∉ Z)).length) := by
  simp only [near, List.length_append, ← lead_sdiff]
  exact Nat.add_le_add (lead_mono h _).length_le (Nat.add_le_add (lead_mono h _).length_le (lead_mono h _).length_le)

/-! ### Flips keep the letters -/

theorem flips_perm {F : ℕ} {T A B : ℕ → Stack α} (hf : ∀ i < F, T i = A i ++ B i ∧ T (i + 1) = rv (A i) ++ B i) :
    ∀ i ≤ F, ((T 0).map Prod.fst).Perm ((T i).map Prod.fst) := by
  intro i
  induction i with
  | zero => exact fun _ => List.Perm.refl _
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans ?_
    rw [(hf i (by omega)).1, (hf i (by omega)).2]
    simp only [List.map_append, rv_fst]
    exact (List.reverse_perm _).symm.append_right _

theorem res_length (H : Finset α) {T : Stack α} (h : (T.map Prod.fst).Nodup) : (res H T).length ≤ H.card := by
  classical
  have h1 : ((res H T).map Prod.fst).Nodup := h.sublist (List.filter_sublist.map _)
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup h1]
  refine card_le_card fun a ha => ?_
  rw [List.mem_toFinset, List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  simpa using (List.mem_filter.1 hx).2

/-! ### The removed letters -/

/-- three lists for each number in `s` -/
theorem sum_three {β : Type} (s : Finset ℕ) (f₁ f₂ f₃ : ℕ → β) (g : β → ℕ) :
    ((s.toList.flatMap fun i => [f₁ i, f₂ i, f₃ i]).map g).sum = ∑ i ∈ s, (g (f₁ i) + (g (f₂ i) + g (f₃ i))) := by
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp

theorem length_three {β : Type} (s : Finset ℕ) (f₁ f₂ f₃ : ℕ → β) :
    (s.toList.flatMap fun i => [f₁ i, f₂ i, f₃ i]).length = 3 * s.card := by
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp
    omega

/-- **Markers.** Without a few letters, a priced flip sees at most `6 K` letters on average. -/
theorem exists_short [DecidableEq α] (H : Finset α) {K : ℕ} (hK : 0 < K) {F : ℕ} {T A B : ℕ → Stack α}
    (hT : ((T 0).map Prod.fst).Nodup) (hf : ∀ i < F, T i = A i ++ B i ∧ T (i + 1) = rv (A i) ++ B i) :
    ∃ Z ⊆ H, Z.card * K ≤ 2 * H.card ∧
      ∀ H' ⊆ H \ Z, ∑ i ∈ paid H T F, (near H' (A i) (B i)).length ≤ 6 * K * price H T F := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_marks H hK
    ((paid H T F).toList.flatMap fun i => [lead H (A i), lead H (rv (A i)), lead H (B i)]) (by
      intro L hL
      obtain ⟨i, hi, hL⟩ := List.mem_flatMap.1 hL
      rw [Finset.mem_toList, mem_paid] at hi
      have n1 : ((T i).map Prod.fst).Nodup := (flips_perm hf i hi.1.le).nodup_iff.1 hT
      have n2 : ((T (i + 1)).map Prod.fst).Nodup := (flips_perm hf (i + 1) hi.1).nodup_iff.1 hT
      rw [(hf i hi.1).1, List.map_append] at n1
      rw [(hf i hi.1).2, List.map_append] at n2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl
      · exact ⟨lead_nodup H n1.of_append_left, fun a ha => mem_lead ha⟩
      · exact ⟨lead_nodup H n2.of_append_left, fun a ha => mem_lead ha⟩
      · exact ⟨lead_nodup H n1.of_append_right, fun a ha => mem_lead ha⟩)
  refine ⟨Z, h1, h2, fun H' hH => ?_⟩
  rw [sum_three, length_three, card_paid] at h3
  calc ∑ i ∈ paid H T F, (near H' (A i) (B i)).length ≤ _ := sum_le_sum fun i _ => near_length hH (A i) (B i)
    _ ≤ _ := h3
    _ = 6 * K * price H T F := by ring

/-- **Windows.** Few letters come to the top with the last flip of a window of `R` priced flips. -/
theorem exists_ends [DecidableEq α] (H : Finset α) (T : ℕ → Stack α) (F R : ℕ) :
    ∃ Z ⊆ H, Z.card ≤ price H T F / R + 1 ∧
      ∀ x ∈ H, x ∉ Z → ∀ i < F, Priced H T i → top (T (i + 1)) = some x → price H T i % R ≠ R - 1 := by
  classical
  refine ⟨H.filter fun x => ∃ i, i < F ∧ Priced H T i ∧ top (T (i + 1)) = some x ∧ price H T i % R = R - 1, filter_subset _ _, ?_, ?_⟩
  · have h : ∀ x ∈ H.filter (fun x => ∃ i, i < F ∧ Priced H T i ∧ top (T (i + 1)) = some x ∧ price H T i % R = R - 1),
        ∃ i, i < F ∧ Priced H T i ∧ top (T (i + 1)) = some x ∧ price H T i % R = R - 1 := fun x hx => (mem_filter.1 hx).2
    choose! f hf using h
    refine (card_le_card_of_injOn (fun x => price H T (f x) / R) (t := range (price H T F / R + 1)) ?_ ?_).trans (card_range _).le
    · intro x hx
      have h1 := hf x hx
      have h2 : price H T (f x) / R ≤ price H T F / R := Nat.div_le_div_right (price_lt h1.1 h1.2.1).le
      simp only [coe_range, Set.mem_Iio]
      omega
    · intro x hx y hy hxy
      obtain ⟨-, a2, a3, a4⟩ := hf x hx
      obtain ⟨-, b2, b3, b4⟩ := hf y hy
      have e : price H T (f x) = price H T (f y) := by
        rw [← Nat.div_add_mod (price H T (f x)) R, ← Nat.div_add_mod (price H T (f y)) R, a4, b4]
        simp only at hxy
        rw [hxy]
      rw [price_inj a2 b2 e, b3] at a3
      exact (Option.some.inj a3).symm
  · intro x hx hZ i hi hp ht hr
    exact hZ (mem_filter.2 ⟨hx, i, hi, hp, ht, hr⟩)

theorem exists_tops [DecidableEq α] (H : Finset α) (T T' : Stack α) :
    ∃ Z ⊆ H, Z.card ≤ 2 ∧ ∀ x ∈ H, x ∉ Z → top T ≠ some x ∧ top T' ≠ some x := by
  refine ⟨H ∩ ((top T).toFinset ∪ (top T').toFinset), inter_subset_left, ?_, ?_⟩
  · have h : ∀ o : Option α, o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
    have h1 := h (top T)
    have h2 := h (top T')
    have h3 := card_le_card (inter_subset_right (s₁ := H) (s₂ := (top T).toFinset ∪ (top T').toFinset))
    have h4 := card_union_le (top T).toFinset (top T').toFinset
    omega
  · intro x hx hZ
    simp only [mem_inter, mem_union, Option.mem_toFinset, Option.mem_def, not_and, not_or] at hZ
    exact hZ hx

open Classical in
/-- the numbers of the priced flips that see `x` -/
noncomputable def uses (H H' : Finset α) (T A B : ℕ → Stack α) (F : ℕ) (x : α) : Finset ℕ :=
  ((paid H T F).filter fun i => x ∈ near H' (A i) (B i)).image (price H T)

theorem mem_uses {H H' : Finset α} {T A B : ℕ → Stack α} {F i : ℕ} {x : α} (hi : i < F) (hp : Priced H T i)
    (hx : x ∈ near H' (A i) (B i)) : price H T i ∈ uses H H' T A B F x := by
  classical
  exact mem_image_of_mem _ (mem_filter.2 ⟨mem_paid.2 ⟨hi, hp⟩, hx⟩)

theorem sum_uses (H H' : Finset α) (T A B : ℕ → Stack α) (F : ℕ) :
    ∑ x ∈ H', (uses H H' T A B F x).card ≤ ∑ i ∈ paid H T F, (near H' (A i) (B i)).length := by
  classical
  calc ∑ x ∈ H', (uses H H' T A B F x).card
      ≤ ∑ x ∈ H', ((paid H T F).filter fun i => x ∈ near H' (A i) (B i)).card := sum_le_sum fun x _ => by
        unfold uses
        exact card_image_le
    _ = ∑ i ∈ paid H T F, (H'.filter fun x => x ∈ near H' (A i) (B i)).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ _ := sum_le_sum fun i _ => by
        refine (card_le_card (t := (near H' (A i) (B i)).toFinset) fun x hx => ?_).trans (List.toFinset_card_le _)
        exact List.mem_toFinset.2 (mem_filter.1 hx).2

/-- **Scales.** For one of `G` scales `R b ^ g`, few letters are seen twice in different intervals of this length, but in one interval of
the next scale. -/
theorem exists_level (H H' : Finset α) (T A B : ℕ → Stack α) (F : ℕ) {R b G : ℕ} (hR : 0 < R) (hb : 0 < b) (hG : 0 < G) :
    ∃ g < G, ∃ Z ⊆ H', Z.card * G ≤ ∑ i ∈ paid H T F, (near H' (A i) (B i)).length ∧
      ∀ i < F, ∀ i' < F, i < i' → Priced H T i → Priced H T i' → ∀ x ∉ Z, x ∈ near H' (A i) (B i) → x ∈ near H' (A i') (B i') →
        price H T i / (R * b ^ g) = price H T i' / (R * b ^ g) ∨ price H T i / (R * b ^ g * b) < price H T i' / (R * b ^ g * b) := by
  classical
  obtain ⟨g, hg, h⟩ := exists_scale H' (uses H H' T A B F) hR hb hG
  refine ⟨g, hg, _, filter_subset _ _, h.trans (sum_uses H H' T A B F), ?_⟩
  intro i hi i' hi' hii hp hp' x hx h1 h2
  rw [mem_filter, not_and] at hx
  have h3 := hx (mem_near h1)
  push Not at h3
  have h4 := h3 _ (mem_uses hi hp h1) _ (mem_uses hi' hp' h2)
  by_cases h5 : price H T i / (R * b ^ g) = price H T i' / (R * b ^ g)
  · exact .inl h5
  · refine .inr (lt_of_le_of_ne (Nat.div_le_div_right (price_lt hii hp).le) ?_)
    have h6 := h4 h5
    rwa [pow_succ, ← mul_assoc] at h6

theorem div_succ {j R : ℕ} (hR : 0 < R) (h : j % R ≠ R - 1) : j / R = (j + 1) / R := by
  have h1 := Nat.mod_lt j hR
  have h2 := Nat.div_add_mod j R
  have h3 : (j % R + 1) / R = 0 := Nat.div_eq_of_lt (by omega)
  have h4 : j + 1 = R * (j / R) + (j % R + 1) := by omega
  rw [h4, Nat.mul_add_div hR, h3, add_zero]

/-- **All removed letters.** Without a few letters `Z`, the set `H` is prepared for `run_bound`. -/
theorem exists_removed [DecidableEq α] (H : Finset α) {K R G b : ℕ} (hK : 0 < K) (hR : 0 < R) (hG : 0 < G) (hb : 0 < b) {F : ℕ}
    {T A B : ℕ → Stack α} (hT : ((T 0).map Prod.fst).Nodup) (hf : ∀ i < F, T i = A i ++ B i ∧ T (i + 1) = rv (A i) ++ B i) :
    ∃ g < G, ∃ Z ⊆ H,
      (∃ z₁ z₂ : ℕ, Z.card ≤ z₁ + z₂ + price H T F / R + 3 ∧ z₁ * K ≤ 2 * H.card ∧ z₂ * G ≤ 6 * K * price H T F) ∧
      (∀ x ∈ H \ Z, top (T 0) ≠ some x ∧ top (T F) ≠ some x) ∧
      (∀ i, i + 1 < F → (∃ x ∈ H \ Z, top (T (i + 1)) = some x) → price H T i / R = price H T (i + 1) / R) ∧
      ∀ i < F, ∀ i' < F, i < i' → Priced (H \ Z) T i → Priced (H \ Z) T i' →
        ∀ x ∈ near (H \ Z) (A i) (B i), x ∈ near (H \ Z) (A i') (B i') →
          price H T i / (R * b ^ g) = price H T i' / (R * b ^ g) ∨ price H T i / (R * b ^ g * b) < price H T i' / (R * b ^ g * b) := by
  obtain ⟨Z₁, a1, a2, a3⟩ := exists_short H hK hT hf
  obtain ⟨Z₂, b1, b2, b3⟩ := exists_ends H T F R
  obtain ⟨Z₃, c1, c2, c3⟩ := exists_tops H (T 0) (T F)
  have hs : H \ (Z₁ ∪ Z₂ ∪ Z₃) ⊆ H \ Z₁ := sdiff_subset_sdiff le_rfl (subset_union_left.trans subset_union_left)
  obtain ⟨g, hg, Z₄, d1, d2, d3⟩ := exists_level H (H \ (Z₁ ∪ Z₂ ∪ Z₃)) T A B F hR hb hG
  have e1 : H \ (Z₁ ∪ Z₂ ∪ Z₃ ∪ Z₄) ⊆ H \ (Z₁ ∪ Z₂ ∪ Z₃) := sdiff_subset_sdiff le_rfl subset_union_left
  refine ⟨g, hg, Z₁ ∪ Z₂ ∪ Z₃ ∪ Z₄, ?_, ⟨Z₁.card, Z₄.card, ?_, a2, d2.trans (a3 _ hs)⟩, ?_, ?_, ?_⟩
  · exact union_subset (union_subset (union_subset a1 b1) c1) (d1.trans sdiff_subset)
  · have h1 := card_union_le (Z₁ ∪ Z₂ ∪ Z₃) Z₄
    have h2 := card_union_le (Z₁ ∪ Z₂) Z₃
    have h3 := card_union_le Z₁ Z₂
    omega
  · intro x hx
    simp only [mem_sdiff, mem_union, not_or] at hx
    exact c3 x hx.1 hx.2.1.2
  · rintro i hi ⟨x, hx, ht⟩
    simp only [mem_sdiff, mem_union, not_or] at hx
    have hp : Priced H T i := .inr ⟨x, hx.1, ht⟩
    rw [price_succ hp]
    exact div_succ hR (b3 x hx.1 hx.2.1.1.2 i (by omega) hp ht)
  · intro i hi i' hi' hii hp hp' x hx hx'
    have h1 := mem_near hx
    simp only [mem_sdiff, mem_union, not_or] at h1
    exact d3 i hi i' hi' hii (priced_mono sdiff_subset hp) (priced_mono sdiff_subset hp') x h1.2.2 (near_mono e1 hx) (near_mono e1 hx')

/-! ### The sum of all losses -/

theorem small {ε c x K y : ℚ} (hε : 0 ≤ ε) (hx : 0 ≤ x) (h : c ≤ ε * K) (h' : x * K ≤ y) : x * c ≤ ε * y :=
  calc x * c ≤ x * (ε * K) := mul_le_mul_of_nonneg_left h hx
    _ = ε * (x * K) := by ring
    _ ≤ ε * y := mul_le_mul_of_nonneg_left h' hε

/-- the number of removed letters is at most `ε h / 32 + 3` -/
theorem loss_letters {ε h N K R G z z₁ z₂ w : ℚ} (hε : 0 < ε) (hK : 0 < K) (h1 : 192 ≤ ε * K) (h2 : 288 ≤ ε * R) (h3 : 1728 * K ≤ ε * G)
    (hN : N ≤ 3 * h) (z0 : 0 ≤ z₁) (z0' : 0 ≤ z₂) (w0 : 0 ≤ w) (hz : z ≤ z₁ + z₂ + w + 3) (a1 : z₁ * K ≤ 2 * h) (a2 : z₂ * G ≤ 6 * K * N)
    (a3 : w * R ≤ N) : 32 * z ≤ ε * h + 96 := by
  have b1 := small hε.le z0 h1 a1
  have b2 := small hε.le z0' h3 a2
  have b3 := small hε.le w0 h2 a3
  have b4 : ε * N ≤ ε * (3 * h) := mul_le_mul_of_nonneg_left hN hε.le
  have b5 : 288 * z₂ ≤ ε * N := le_of_mul_le_mul_left (by linarith : (6 * K) * (288 * z₂) ≤ (6 * K) * (ε * N)) (by positivity)
  linarith

/-- the loss at the ends of the intervals of `run_bound`: `L` is the length of all but one of them, `L'` the length of one -/
theorem loss_levels {ε h N C b L L' M : ℚ} (hε : 0 < ε) (hC : 0 ≤ C) (h1 : 12 * C ≤ ε * b) (hN : N ≤ 3 * h) (hL : 0 ≤ L)
    (a1 : L * b ≤ N) (a2 : L' ≤ M) : C * (L + L') ≤ ε * h / 4 + C * M := by
  have b1 := small hε.le hL h1 a1
  have b2 : ε * N ≤ ε * (3 * h) := mul_le_mul_of_nonneg_left hN hε.le
  have b3 := mul_le_mul_of_nonneg_left a2 hC
  linarith

theorem loss_all {ε h N z X Y d d' p u v u' v' : ℚ} (hε : 0 < ε) (hN : N ≤ 3 * h) (hz : 32 * z ≤ ε * h + 96) (hX : X ≤ ε * h / 4 + Y)
    (hY : 0 ≤ Y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : p ≤ N) (h1 : d ≤ d' + 10 * z) (h2 : d' ≤ (1 + ε / 12) * p + X + 3 * u' + 3 * v')
    (h3 : u' ≤ u + z) (h4 : v' ≤ v + z) : d ≤ N + ε * h + (Y + 51) * (u + v + 1) := by
  have b1 : (1 + ε / 12) * p ≤ (1 + ε / 12) * N := mul_le_mul_of_nonneg_left hp (by positivity)
  have b2 : ε * N ≤ ε * (3 * h) := mul_le_mul_of_nonneg_left hN hε.le
  have b3 : 0 ≤ Y * (u + v) := by positivity
  linarith

end Pancake.Blank.Free

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset

/-- **Free blanks.** If the letters outside `H` are blanks, the letters of `H` alone need at most as many flips as there are flips with a
letter of `H` on top before or after, up to `ε |H| + C` and a constant for each stretch of letters of `H` at the start and at the end. -/
theorem free_blanks {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ (α : Type) (H : Finset α) (F : ℕ) (T : ℕ → Stack α),
    ((T 0).map Prod.fst).Nodup → (∀ a ∈ H, a ∈ (T 0).map Prod.fst) → Flips F T →
    (dist (res H (T 0)) (res H (T F)) : ℚ) ≤ price H T F + ε * H.card + C * (blocks H (T 0) + blocks H (T F) + 1 : ℕ) := by
  classical
  -- the parameters
  have pick : ∀ c : ℚ, ∃ n : ℕ, 0 < n ∧ c ≤ ε * n := fun c => by
    obtain ⟨n, hn⟩ := exists_nat_ge (c / ε)
    refine ⟨n + 1, n.succ_pos, ?_⟩
    rw [div_le_iff₀' hε] at hn
    push_cast
    linarith
  obtain ⟨K, hK, hK'⟩ := pick 192
  obtain ⟨R, hR, hR'⟩ := pick 288
  obtain ⟨G, hG, hG'⟩ := pick (1728 * K)
  obtain ⟨C₁, hC₁⟩ := run_bound hR (show (0 : ℚ) < ε / 12 by positivity)
  obtain ⟨b, hb, hb'⟩ := pick (12 * max C₁ 0)
  have hC : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max C₁ 0 * (R * b ^ G : ℕ) + 51, fun α H F T hT _ hF => ?_⟩
  choose! A B hf using hF
  have hp := Free.flips_perm hf F le_rfl
  have hT' : ((T F).map Prod.fst).Nodup := hp.nodup_iff.1 hT
  rcases le_total (3 * H.card) (price H T F) with hN | hN
  · -- many priced flips
    have h1 := (dist_spec (Mark.res_perm H hp)).2
    have h2 := Free.res_length H hT'
    have h3 : dist (res H (T 0)) (res H (T F)) ≤ price H T F := by omega
    rw [← Nat.cast_le (α := ℚ)] at h3
    have h4 : (0 : ℚ) ≤ ε * H.card := by positivity
    have h5 : (0 : ℚ) ≤ (max C₁ 0 * (R * b ^ G : ℕ) + 51) * (blocks H (T 0) + blocks H (T F) + 1 : ℕ) := by positivity
    linarith
  -- few priced flips: remove the letters of `Z` and run the rest
  obtain ⟨g, hg, Z, hZ, ⟨z₁, z₂, c1, c2, c3⟩, c4, c5, c6⟩ := Free.exists_removed H hK hR hG hb hT hf
  have hm := hC₁ α (H \ Z) F T A B hT hf (fun x hx => (c4 x hx).1) (fun x hx => (c4 x hx).2) (price H T) (price H T F) (b ^ g) b
    (pow_pos hb g) hb (fun i hi h => Free.price_lt hi (Free.priced_mono sdiff_subset h))
    (fun i _ i' _ hii h _ => Free.price_lt hii (Free.priced_mono sdiff_subset h)) c5 c6
  -- the sum of all losses
  have e1 : (price H T F / (R * b ^ g * b) + 1) * (R * b ^ g) = price H T F / (R * b ^ g * b) * (R * b ^ g) + R * b ^ g := by ring
  have e2 : price H T F / (R * b ^ g * b) * (R * b ^ g) * b ≤ price H T F := by
    rw [mul_assoc]
    exact Nat.div_mul_le_self _ _
  have e3 : R * b ^ g ≤ R * b ^ G := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hg.le)
  have e4 : price H T F / R * R ≤ price H T F := Nat.div_mul_le_self _ _
  have l1 := dist_remove hT hT' hp hZ
  have l2 := blocks_remove (H := H) (Z := Z) hT
  have l3 := blocks_remove (H := H) (Z := Z) hT'
  have l4 := Free.price_subset (sdiff_subset (s := H) (t := Z)) T F
  rw [e1] at hm
  rw [← Nat.cast_le (α := ℚ)] at hN c1 c2 c3 e2 e3 e4 l1 l2 l3 l4
  push_cast at hN c1 c2 c3 e2 e3 e4 l1 l2 l3 l4 hm ⊢
  have z0 : (0 : ℚ) ≤ z₁ := z₁.cast_nonneg
  have z0' : (0 : ℚ) ≤ z₂ := z₂.cast_nonneg
  have s1 := Free.loss_letters hε (Nat.cast_pos.2 hK) hK' hR' hG' hN z0 z0' (Nat.cast_nonneg _) c1 c2 c3 e4
  have s2 := Free.loss_levels hε hC hb' hN (by positivity) e2 e3
  have s3 := mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
    (by positivity : (0 : ℚ) ≤ (price H T F / (R * b ^ g * b) : ℕ) * (R * b ^ g) + R * b ^ g)
  exact Free.loss_all hε hN s1 (s3.trans s2) (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) l4 l1 hm l2 l3

end Pancake.Blank
