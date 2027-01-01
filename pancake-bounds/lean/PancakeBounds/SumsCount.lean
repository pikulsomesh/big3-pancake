import PancakeBounds.BlankBasic

/-!
# Counting neighbours in a sequence of flips

One flip of `x … a` above `b` replaces the neighbours `a, b` by `x, b` and changes no other neighbours (`nb_flip`). The letters lie in parts.
A flip is priced for the part of `x` and for the part of `a`. If these are two parts, then one of the pairs `a, b` and `x, b` has letters of two parts.
Neighbours in one part are broken if they are not consecutive numbers (`bad`).

* `count_many`: the prices for all parts together are at most three times the number of flips, minus twice the number of broken neighbours in the
  beginning, plus one for each border between two parts in the end.
* `count_two`: a bound for the price of the upper one of two parts.
-/

namespace Pancake.Sums
open Pancake.Rows Pancake.FT Pancake.Blank Finset

/-- the sum of `f x y` over all neighbours `x`, `y` in a list -/
def nb (f : ℕ → ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: L => f x y + nb f (y :: L)

@[simp] theorem nb_nil (f : ℕ → ℕ → ℕ) : nb f [] = 0 := rfl
@[simp] theorem nb_one (f : ℕ → ℕ → ℕ) (x : ℕ) : nb f [x] = 0 := rfl
@[simp] theorem nb_cons (f : ℕ → ℕ → ℕ) (x y : ℕ) (L : List ℕ) : nb f (x :: y :: L) = f x y + nb f (y :: L) := rfl

theorem nb_split (f : ℕ → ℕ → ℕ) (a b : ℕ) (B : List ℕ) : ∀ A : List ℕ, nb f (A ++ a :: b :: B) = nb f (A ++ [a]) + f a b + nb f (b :: B)
  | [] => by simp
  | [x] => by simp; ring
  | x :: y :: A => by
    have := nb_split f a b B (y :: A)
    simp only [List.cons_append, nb_cons] at this ⊢
    omega

/-- the sum of a part of a list is at most the sum of the list -/
theorem nb_left (f : ℕ → ℕ → ℕ) (B : List ℕ) : ∀ A : List ℕ, nb f A ≤ nb f (A ++ B)
  | [] => by simp
  | [x] => by simp
  | x :: y :: A => by
    have := nb_left f B (y :: A)
    simp only [List.cons_append, nb_cons] at this ⊢
    omega

theorem nb_right (f : ℕ → ℕ → ℕ) (B : List ℕ) : ∀ A : List ℕ, nb f B ≤ nb f (A ++ B)
  | [] => by simp
  | [x] => by cases B <;> simp
  | x :: y :: A => by
    have := nb_right f B (y :: A)
    simp only [List.cons_append, nb_cons] at this ⊢
    omega

theorem nb_reverse {f : ℕ → ℕ → ℕ} (hf : ∀ u v, f u v = f v u) : ∀ A : List ℕ, nb f A.reverse = nb f A
  | [] => rfl
  | [x] => rfl
  | x :: y :: A => by
    have := nb_reverse hf (y :: A)
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append, nb_split, nb_cons, hf y x, ← this, List.reverse_cons]
    simp; ring

theorem nb_congr {f g : ℕ → ℕ → ℕ} : ∀ A : List ℕ, (∀ u ∈ A, ∀ v ∈ A, f u v = g u v) → nb f A = nb g A
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: A, h => by
    rw [nb_cons, nb_cons, h x (by simp) y (by simp), nb_congr (y :: A) fun u hu v hv => h u (by simp [hu]) v (by simp [hv])]

theorem nb_map (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) : ∀ A : List ℕ, nb f (A.map g) = nb (fun u v => f (g u) (g v)) A
  | [] => rfl
  | [x] => rfl
  | x :: y :: A => by
    have := nb_map f g (y :: A)
    simp only [List.map_cons, nb_cons] at this ⊢
    rw [this]

/-- **One flip** of `x … a` above `b` replaces the neighbours `a, b` by `x, b`. -/
theorem nb_flip {A B : List ℕ} (hB : B ≠ []) : ∃ x a b : ℕ, (A ++ B).head? = some x ∧ (A.reverse ++ B).head? = some a ∧
    ∀ f : ℕ → ℕ → ℕ, (∀ u v, f u v = f v u) → nb f (A.reverse ++ B) + f a b = nb f (A ++ B) + f x b := by
  obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hB
  rcases List.eq_nil_or_concat A with rfl | ⟨A', a, h⟩
  · exact ⟨b, b, b, by simp, by simp, fun f _ => by simp⟩
  · obtain ⟨x, A'', rfl⟩ : ∃ x A'', A = x :: A'' := by cases A with
      | nil => simp at h
      | cons x A'' => exact ⟨x, A'', rfl⟩
    refine ⟨x, a, b, by simp, by rw [h]; simp, fun f hf => ?_⟩
    have h1 : nb f ((x :: A'').reverse ++ b :: B) = nb f (x :: A'') + f x b + nb f (b :: B) := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, nb_split, ← List.reverse_cons, nb_reverse hf]
    have h2 : nb f ((x :: A'') ++ b :: B) = nb f (x :: A'') + f a b + nb f (b :: B) := by
      rw [h, List.concat_eq_append, List.append_assoc, List.singleton_append, nb_split]
    rw [h1, h2]; ring

/-! ### Sequences of flips -/

/-- the flips of `SReach`, one after the other -/
theorem exists_seq {α : Type} {m : ℕ} {T T' : Stack α} (h : SReach m T T') : ∃ S : ℕ → Stack α, S 0 = T ∧ S m = T' ∧ Flips m S := by
  induction h with
  | refl T => exact ⟨fun _ => T, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @step m T' A B _ ih =>
    obtain ⟨S, h0, h1, h2⟩ := ih
    refine ⟨fun i => Nat.casesOn i (A ++ B) S, rfl, h1, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨A, B, rfl, h0⟩
    | succ i => exact h2 i (by omega)

/-- a pancake below all others that does not move -/
theorem flips_below {α : Type} {F : ℕ} {T : ℕ → Stack α} (h : Flips F T) (Z : Stack α) : Flips F fun i => T i ++ Z := fun i hi => by
  obtain ⟨A, B, h1, h2⟩ := h i hi
  exact ⟨A, B ++ Z, by simp [h1], by simp [h2]⟩

/-- the letters of a stack -/
abbrev ltr (T : Stack ℕ) : List ℕ := T.map Prod.fst

/-- Every flip `i` of a stack with an unmoved bottom replaces one pair of neighbours `a i, b i` by `x i, b i`, where `x i` is the top before and `a i` is
the top after the flip. -/
theorem exists_steps {F : ℕ} {T : ℕ → Stack ℕ} (h : Flips F T) {z : ℕ × Bool} : ∃ x a b : ℕ → ℕ, ∀ i < F,
    top (T i ++ [z]) = some (x i) ∧ top (T (i + 1) ++ [z]) = some (a i) ∧ ∀ f : ℕ → ℕ → ℕ, (∀ u v, f u v = f v u) →
      nb f (ltr (T (i + 1) ++ [z])) + f (a i) (b i) = nb f (ltr (T i ++ [z])) + f (x i) (b i) := by
  have key : ∀ i, ∃ q : ℕ × ℕ × ℕ, i < F → top (T i ++ [z]) = some q.1 ∧ top (T (i + 1) ++ [z]) = some q.2.1 ∧
      ∀ f : ℕ → ℕ → ℕ, (∀ u v, f u v = f v u) →
        nb f (ltr (T (i + 1) ++ [z])) + f q.2.1 q.2.2 = nb f (ltr (T i ++ [z])) + f q.1 q.2.2 := fun i => by
    by_cases hi : i < F
    · obtain ⟨A, B, h1, h2⟩ := h i hi
      obtain ⟨x, a, b, h3, h4, h5⟩ := nb_flip (A := ltr A) (B := ltr B ++ [z.1]) (by simp)
      refine ⟨(x, a, b), fun _ => ⟨?_, ?_, fun f hf => ?_⟩⟩
      · rw [top, h1, ← h3]; simp [ltr]
      · rw [top, h2, ← h4, ltr, ← rv_fst]; simp [ltr]
      · have := h5 f hf
        rw [ltr, ← rv_fst] at this
        rw [h1, h2]
        simpa [ltr] using this
    · exact ⟨(0, 0, 0), fun h => absurd h hi⟩
  choose q hq using key
  exact ⟨fun i => (q i).1, fun i => (q i).2.1, fun i => (q i).2.2, hq⟩

/-- the sums over all flips -/
theorem sum_steps {F : ℕ} {L : ℕ → List ℕ} {x a b : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ i < F, nb f (L (i + 1)) + f (a i) (b i) = nb f (L i) + f (x i) (b i)) :
    nb f (L F) + ∑ i ∈ range F, f (a i) (b i) = nb f (L 0) + ∑ i ∈ range F, f (x i) (b i) := by
  induction F with
  | zero => simp
  | succ F ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h F (by omega)
    rw [sum_range_succ, sum_range_succ]; omega

/-! ### Parts

The letters lie in parts: `π x` is the number of the part of `x`. -/

/-- neighbours in different parts -/
def cross (π : ℕ → ℕ) (u v : ℕ) : ℕ := if π u = π v then 0 else 1

/-- neighbours in part `i` that are not consecutive numbers -/
def bad (π : ℕ → ℕ) (i u v : ℕ) : ℕ := if π u = i ∧ π v = i ∧ ¬(u + 1 = v ∨ v + 1 = u) then 1 else 0

theorem cross_symm (π : ℕ → ℕ) (u v : ℕ) : cross π u v = cross π v u := by
  unfold cross; split_ifs <;> omega

theorem bad_symm (π : ℕ → ℕ) (i u v : ℕ) : bad π i u v = bad π i v u := by
  unfold bad; split_ifs <;> omega

/-- neighbours `a`, `b` are not both in different parts and not consecutive in one part -/
theorem cross_add_bad (π : ℕ → ℕ) (k a b : ℕ) : cross π a b + ∑ i ∈ range k, bad π i a b ≤ 1 := by
  by_cases h : π a = π b
  · have h1 : ∑ i ∈ range k, bad π i a b ≤ ∑ i ∈ range k, if π a = i then 1 else 0 := sum_le_sum fun i _ => by
      unfold bad; split_ifs <;> omega
    rw [sum_ite_eq] at h1
    have h2 : cross π a b = 0 := by simp [cross, h]
    split_ifs at h1 <;> omega
  · have h1 : ∑ i ∈ range k, bad π i a b = 0 := sum_eq_zero fun i _ => by
      unfold bad; split_ifs <;> omega
    simp [h1, cross, h]

/-- `1` if `p` or `q` is `i` -/
def one_of (p q i : ℕ) : ℕ := if p = i ∨ q = i then 1 else 0

theorem sum_one_of (k p q : ℕ) : ∑ i ∈ range k, one_of p q i ≤ 1 + if p = q then 0 else 1 := by
  have h1 : ∑ i ∈ range k, one_of p q i ≤ ∑ i ∈ range k, ((if p = i then 1 else 0) + if q = i then (if p = q then 0 else 1) else 0) :=
    sum_le_sum fun i _ => by unfold one_of; split_ifs <;> omega
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq] at h1
  refine h1.trans ?_
  split_ifs <;> omega

theorem price_le {α : Type} {H : Finset α} {T : ℕ → Stack α} {F : ℕ} {g : ℕ → ℕ} (h : ∀ j < F, Priced H T j → 1 ≤ g j) :
    price H T F ≤ ∑ j ∈ range F, g j := by
  classical
  rw [price, card_filter]
  refine sum_le_sum fun j hj => ?_
  split_ifs with h1
  · exact h j (mem_range.1 hj) h1
  · exact Nat.zero_le _

/-- a flip is priced only for the part of the old top and the part of the new top -/
theorem price_part {H : Finset ℕ} {T : ℕ → Stack ℕ} {F : ℕ} {π x a : ℕ → ℕ} {i : ℕ} (hH : ∀ y ∈ H, π y = i)
    (h : ∀ j < F, top (T j) = some (x j) ∧ top (T (j + 1)) = some (a j)) :
    price H T F ≤ ∑ j ∈ range F, one_of (π (x j)) (π (a j)) i := price_le fun j hj h1 => by
  obtain ⟨h2, h3⟩ := h j hj
  rw [one_of, ite_eq_left]
  rcases h1 with ⟨y, hy, h4⟩ | ⟨y, hy, h4⟩
  · rw [h2] at h4; rw [Option.some.inj h4]; exact .inl (hH y hy)
  · rw [h3] at h4; rw [Option.some.inj h4]; exact .inr (hH y hy)

/-- **Counting for many parts.** `π z` is a part of its own, and in the end there are no broken neighbours inside the parts `0, …, k - 1`. -/
theorem count_many {F : ℕ} {T : ℕ → Stack ℕ} (h : Flips F T) (z : ℕ × Bool) (π : ℕ → ℕ) (k : ℕ) (H : ℕ → Finset ℕ)
    (hH : ∀ i < k, ∀ y ∈ H i, π y = i) (h0 : ∀ i < k, nb (bad π i) (ltr (T F ++ [z])) = 0) :
    ∑ i ∈ range k, price (H i) (fun j => T j ++ [z]) F + 2 * ∑ i ∈ range k, nb (bad π i) (ltr (T 0 ++ [z])) ≤
      3 * F + nb (cross π) (ltr (T F ++ [z])) := by
  obtain ⟨x, a, b, hs⟩ := exists_steps h (z := z)
  have h1 : ∑ i ∈ range k, price (H i) (fun j => T j ++ [z]) F ≤ ∑ j ∈ range F, (1 + cross π (x j) (b j) + cross π (a j) (b j)) := by
    refine (sum_le_sum fun i hi => price_part (hH i (mem_range.1 hi)) fun j hj => ⟨(hs j hj).1, (hs j hj).2.1⟩).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun j _ => (sum_one_of k _ _).trans ?_
    unfold cross; split_ifs <;> omega
  have h2 := sum_steps (L := fun i => ltr (T i ++ [z])) fun i hi => (hs i hi).2.2 (cross π) (cross_symm π)
  have h3 : ∑ i ∈ range k, nb (bad π i) (ltr (T 0 ++ [z])) ≤ ∑ i ∈ range k, ∑ j ∈ range F, bad π i (a j) (b j) :=
    sum_le_sum fun i hi => by
      have := sum_steps (L := fun i => ltr (T i ++ [z])) fun j hj => (hs j hj).2.2 (bad π i) (bad_symm π i)
      have h4 := h0 i (mem_range.1 hi)
      omega
  have h4 : ∑ j ∈ range F, cross π (a j) (b j) + ∑ i ∈ range k, ∑ j ∈ range F, bad π i (a j) (b j) ≤ F := by
    rw [sum_comm, ← sum_add_distrib]
    exact (sum_le_sum fun j _ => cross_add_bad π k (a j) (b j)).trans (by simp)
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at h1 h2
  omega

/-- **Counting for two parts.** -/
theorem count_two {F : ℕ} {T : ℕ → Stack ℕ} (h : Flips F T) (z : ℕ × Bool) (π : ℕ → ℕ) (H : Finset ℕ) (hH : ∀ y ∈ H, π y = 0)
    (h0 : ∀ i < 2, nb (bad π i) (ltr (T F ++ [z])) = 0) :
    price H (fun j => T j ++ [z]) F + nb (bad π 0) (ltr (T 0 ++ [z])) + 2 * nb (bad π 1) (ltr (T 0 ++ [z])) ≤
      2 * F + nb (cross π) (ltr (T F ++ [z])) := by
  obtain ⟨x, a, b, hs⟩ := exists_steps h (z := z)
  have h1 : price H (fun j => T j ++ [z]) F + ∑ j ∈ range F, bad π 1 (a j) (b j) ≤ ∑ j ∈ range F, (1 + cross π (x j) (b j)) := by
    refine (Nat.add_le_add_right (price_part hH fun j hj => ⟨(hs j hj).1, (hs j hj).2.1⟩) _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold one_of bad cross; split_ifs <;> omega
  have h2 := sum_steps (L := fun i => ltr (T i ++ [z])) fun i hi => (hs i hi).2.2 (cross π) (cross_symm π)
  have h3 : ∀ i < 2, nb (bad π i) (ltr (T 0 ++ [z])) ≤ ∑ j ∈ range F, bad π i (a j) (b j) := fun i hi => by
    have := sum_steps (L := fun i => ltr (T i ++ [z])) fun j hj => (hs j hj).2.2 (bad π i) (bad_symm π i)
    have h4 := h0 i hi
    omega
  have h4 : ∑ j ∈ range F, cross π (a j) (b j) + (∑ j ∈ range F, bad π 0 (a j) (b j) + ∑ j ∈ range F, bad π 1 (a j) (b j)) ≤ F := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine (sum_le_sum fun j _ => ?_).trans (b := ∑ j ∈ range F, 1) (by simp)
    have := cross_add_bad π 2 (a j) (b j)
    rwa [sum_range_succ, sum_range_one] at this
  have h5 := h3 0 (by omega)
  have h6 := h3 1 (by omega)
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at h1 h2
  omega

/-! ### The sorted stack, and one part of a stack -/

/-- in the sorted stack the number of the part grows at every border between two parts -/
theorem cross_range {π : ℕ → ℕ} (hπ : Monotone π) (n : ℕ) : nb (cross π) (List.range (n + 1)) + π 0 ≤ π n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := nb_split (cross π) n (n + 1) [] (List.range n)
    have h2 : π n ≤ π (n + 1) := hπ (Nat.le_succ n)
    have h3 : List.range (n + 1 + 1) = List.range n ++ n :: (n + 1) :: [] := by simp [List.range_succ]
    have h4 : cross π n (n + 1) + π n ≤ π (n + 1) := by unfold cross; split_ifs <;> omega
    rw [show List.range n ++ [n] = List.range (n + 1) from List.range_succ.symm, nb_one] at h1
    rw [h3, h1]; omega

/-- the sorted stack has no broken neighbours -/
theorem bad_range (π : ℕ → ℕ) (i n : ℕ) : nb (bad π i) (List.range (n + 1)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := nb_split (bad π i) n (n + 1) [] (List.range n)
    have h3 : List.range (n + 1 + 1) = List.range n ++ n :: (n + 1) :: [] := by simp [List.range_succ]
    rw [← List.range_succ, nb_one, ih] at h1
    rw [h3, h1]; simp [bad]

section blocks
variable {α : Type} {H : Finset α}

theorem blocks_out : ∀ {V : Stack α}, (∀ a ∈ V.map Prod.fst, a ∉ H) → blocks H V = 0
  | [], _ => rfl
  | [x], h => by
    have := h x.1 (by simp)
    simp [blocks, this]
  | x :: y :: V, h => by
    have h1 := h x.1 (by simp)
    have h2 := blocks_out (V := y :: V) fun a ha => h a (by rw [List.map_cons]; exact List.mem_cons_of_mem _ ha)
    simp [blocks, h1, h2]

theorem blocks_in : ∀ {M V : Stack α}, (∀ a ∈ M.map Prod.fst, a ∈ H) → (∀ a ∈ V.map Prod.fst, a ∉ H) → blocks H (M ++ V) ≤ 1
  | [], V, _, h => by simp [blocks_out h]
  | [x], [], _, _ => by
    simp only [List.append_nil, blocks]; split_ifs <;> omega
  | [x], y :: V, _, h => by
    simp only [List.singleton_append, blocks, blocks_out h]; split_ifs <;> omega
  | x :: y :: M, V, h, h' => by
    have h1 := h y.1 (by simp)
    have h2 := blocks_in (M := y :: M) (fun a ha => h a (by rw [List.map_cons]; exact List.mem_cons_of_mem _ ha)) h'
    simpa [blocks, h1] using h2

theorem blocks_skip {W : Stack α} : ∀ {U : Stack α}, (∀ a ∈ U.map Prod.fst, a ∉ H) → blocks H (U ++ W) ≤ blocks H W
  | [], _ => le_rfl
  | x :: U, h => by
    have h1 := h x.1 (by simp)
    have h2 := blocks_skip (W := W) (U := U) fun a ha => h a (by rw [List.map_cons]; exact List.mem_cons_of_mem _ ha)
    refine le_trans ?_ h2
    rw [List.cons_append]
    cases h3 : U ++ W with
    | nil => simp [blocks, h1]
    | cons y V => simp [blocks, h1]

/-- a part that lies in one piece of the stack -/
theorem one_block {T : Stack α} {U M V : List α} (h : T.map Prod.fst = U ++ M ++ V) (hU : ∀ a ∈ U, a ∉ H) (hM : ∀ a ∈ M, a ∈ H)
    (hV : ∀ a ∈ V, a ∉ H) : (res H T).map Prod.fst = M ∧ blocks H T ≤ 1 := by
  obtain ⟨T₁, V, rfl, h1, rfl⟩ := List.map_eq_append_iff.1 h
  obtain ⟨U, M, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 h1
  have e1 : res H U = [] := List.filter_eq_nil_iff.2 fun x hx => by simpa using hU x.1 (List.mem_map_of_mem hx)
  have e2 : res H M = M := List.filter_eq_self.2 fun x hx => by simpa using hM x.1 (List.mem_map_of_mem hx)
  have e3 : res H V = [] := List.filter_eq_nil_iff.2 fun x hx => by simpa using hV x.1 (List.mem_map_of_mem hx)
  refine ⟨?_, ?_⟩
  · have : res H (U ++ M ++ V) = res H U ++ res H M ++ res H V := by simp [res]
    rw [this, e1, e2, e3]; simp
  · rw [List.append_assoc]; exact (blocks_skip hU).trans (blocks_in hM hV)

end blocks

end Pancake.Sums
