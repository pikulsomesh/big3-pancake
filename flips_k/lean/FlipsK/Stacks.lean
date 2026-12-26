import FlipsK.Cycle

/-!
# Stacks as lists, and as permutations

The definitions `flip`, `IsStack` and `flipGraph` are those of `../../flips_2/lean/Flips2/Stacks.lean`.
-/

namespace FlipsK
open List

/-- `flip k p` reverses the top `k` pancakes of the stack `p`. -/
def flip (k : ℕ) (p : List ℕ) : List ℕ := (p.take k).reverse ++ p.drop k

/-- A stack of `n` pancakes: the numbers `1, …, n` in some order. -/
def IsStack (n : ℕ) (p : List ℕ) : Prop := p ~ range' 1 n

abbrev Stack (n : ℕ) := {p : List ℕ // IsStack n p}

/-- Two stacks are joined when a flip of length `n`, `n - 1` or `k` turns one into the other. -/
def flipGraph (n k : ℕ) : SimpleGraph (Stack n) :=
  SimpleGraph.fromRel fun p q => q.1 = flip n p.1 ∨ q.1 = flip (n - 1) p.1 ∨ q.1 = flip k p.1

instance (n : ℕ) : Fintype (Stack n) :=
  Fintype.subtype (range' 1 n).permutations.toFinset fun p => by simp [IsStack]

theorem card_stack (n : ℕ) : Fintype.card (Stack n) = n.factorial := by
  rw [Fintype.card_of_subtype (range' 1 n).permutations.toFinset (fun p => by simp [IsStack]),
    toFinset_card_of_nodup (nodup_permutations _ (nodup_range')), length_permutations, length_range']

theorem flip_perm (k : ℕ) (p : List ℕ) : flip k p ~ p := by
  unfold flip
  exact ((reverse_perm _).append_right _).trans (by rw [take_append_drop])
theorem IsStack.flip {n p} (h : IsStack n p) (k : ℕ) : IsStack n (flip k p) := (flip_perm k p).trans h
theorem IsStack.length {n p} (h : IsStack n p) : p.length = n := by simpa using List.Perm.length_eq h
theorem IsStack.nodup {n p} (h : IsStack n p) : p.Nodup := (List.Perm.nodup_iff h).2 (nodup_range')

theorem flip_invol {k : ℕ} {p : List ℕ} (h : k ≤ p.length) : flip k (flip k p) = p := by
  have h1 : (p.take k).reverse.length = k := by simp [h]
  unfold flip
  rw [take_left' h1, drop_left' h1, reverse_reverse, take_append_drop]

theorem flip_ne {k : ℕ} {p : List ℕ} (hp : p.Nodup) (h2 : 2 ≤ k) (h : k ≤ p.length) : flip k p ≠ p := by
  intro e
  have h0 : (flip k p)[0]? = p[0]? := by rw [e]
  unfold flip at h0
  rw [getElem?_append_left (by simp; omega), getElem?_reverse (by simp; omega), getElem?_take] at h0
  simp only [length_take, Nat.min_eq_left h, show k - 1 - 0 < k by omega, ite_true] at h0
  rw [getElem?_eq_getElem (by omega), getElem?_eq_getElem (by omega), Option.some.injEq,
    hp.getElem_inj_iff] at h0
  omega

theorem flip_all {n p} (h : IsStack n p) : flip n p = p.reverse := by
  have := h.length; simp [flip, ← this]


/-! ## Stacks as permutations -/

/-- Reverse the first `k` of `n` places. -/
def topRev (n k : ℕ) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm
    (fun i => if h : i.1 < k ∧ k ≤ n then ⟨k - 1 - i.1, by omega⟩ else i) (by
      intro i
      by_cases h : i.1 < k ∧ k ≤ n
      · have h' : k - 1 - i.1 < k ∧ k ≤ n := by omega
        simp only [h, h', and_self, dite_true]
        exact Fin.ext (by simp; omega)
      · simp only [h, dite_false])

theorem topRev_val {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (topRev n k i).1 = if i.1 < k then k - 1 - i.1 else i.1 := by
  show (if h : i.1 < k ∧ k ≤ n then (⟨k - 1 - i.1, _⟩ : Fin n) else i).1 = _
  by_cases h : i.1 < k <;> simp [h, hk]

/-- A stack of `n` pancakes is a permutation, from places to pancakes. Two stacks are joined when one of three
rearrangements of the places turns one into the other: reversing all places, reversing all but the last, or `c`. -/
def moveGraph (n : ℕ) (c : Equiv.Perm (Fin n)) : SimpleGraph (Equiv.Perm (Fin n)) :=
  SimpleGraph.fromRel fun v w => w = v * topRev n n ∨ w = v * topRev n (n - 1) ∨ w = v * c

def toList {n : ℕ} (v : Equiv.Perm (Fin n)) : List ℕ := ofFn fun i => (v i).1 + 1

theorem toList_get {n : ℕ} (v : Equiv.Perm (Fin n)) (i : ℕ) (h : i < n) : (toList v)[i]? = some ((v ⟨i, h⟩).1 + 1) := by
  simp [toList, h]

theorem toList_stack {n : ℕ} (v : Equiv.Perm (Fin n)) : IsStack n (toList v) := by
  have h1 : (toList v).Nodup := nodup_ofFn.2 fun i j h => v.injective (Fin.ext (by simpa using h))
  refine (perm_ext_iff_of_nodup h1 nodup_range').2 fun a => ?_
  rw [toList, mem_ofFn, mem_range'_1]
  constructor
  · rintro ⟨i, rfl⟩; have := (v i).2; omega
  · rintro ⟨h1, h2⟩
    exact ⟨v.symm ⟨a - 1, by omega⟩, by simp; omega⟩

theorem toList_flip {n k : ℕ} (hk : k ≤ n) (v : Equiv.Perm (Fin n)) : toList (v * topRev n k) = flip k (toList v) := by
  have hl : (toList v).length = n := by simp [toList]
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < n
  · rw [toList_get _ _ hi]
    unfold flip
    by_cases h : i < k
    · rw [getElem?_append_left (by simp [hl]; omega), getElem?_reverse (by simp [hl]; omega), getElem?_take]
      simp only [length_take, hl, Nat.min_eq_left hk]
      rw [ite_eq_left (by omega), toList_get _ _ (by omega)]
      congr 3
      rw [Equiv.Perm.mul_apply]; congr 1
      exact Fin.ext (by rw [topRev_val hk]; simp [h])
    · rw [getElem?_append_right (by simp [hl]; omega), getElem?_drop]
      simp only [length_reverse, length_take, hl, Nat.min_eq_left hk]
      rw [show k + (i - k) = i by omega, toList_get _ _ hi]
      congr 3
      rw [Equiv.Perm.mul_apply]; congr 1
      exact Fin.ext (by rw [topRev_val hk]; simp [h])
  · rw [getElem?_eq_none (by simp [toList]; omega), getElem?_eq_none (by rw [(flip_perm k _).length_eq, hl]; omega)]

theorem toList_inj {n : ℕ} : Function.Injective (toList (n := n)) := by
  intro v w h
  refine Equiv.ext fun i => Fin.ext ?_
  have h1 := toList_get v i.1 i.2
  rw [h, toList_get w i.1 i.2] at h1
  simpa using h1.symm

/-- the two pictures of the graph are the same -/
noncomputable def moveIso {n k : ℕ} (hk : k ≤ n) : moveGraph n (topRev n k) ≃g flipGraph n k where
  toEquiv := Equiv.ofBijective (fun v => (⟨toList v, toList_stack v⟩ : Stack n))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun v w h => toList_inj (congrArg Subtype.val h), by rw [card_stack, Fintype.card_perm, Fintype.card_fin]⟩)
  map_rel_iff' := by
    intro v w
    have key : ∀ {v w : Equiv.Perm (Fin n)} {j}, j ≤ n → (toList w = flip j (toList v) ↔ w = v * topRev n j) :=
      fun hj => by rw [← toList_flip hj]; exact toList_inj.eq_iff
    simp only [Equiv.ofBijective_apply, flipGraph, moveGraph, SimpleGraph.fromRel_adj, key le_rfl, key hk,
      key (Nat.sub_le n 1), ne_eq, Subtype.mk.injEq, toList_inj.eq_iff]

end FlipsK
