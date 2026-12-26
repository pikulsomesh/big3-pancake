import Flips2.Cycle
import Flips2.Glue

/-!
# Stacks, flips and the pancake graph
-/

namespace Flips2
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

open Classical in
/-- Second move of the walk: flip `k` on the stacks in `S`, flip `n` elsewhere. -/
noncomputable def rule (n k : ℕ) (S : Set (List ℕ)) (p : List ℕ) : List ℕ := if p ∈ S then flip k p else flip n p

/-- One step of the walk, on stacks. -/
def RStep (n k : ℕ) (S : Set (List ℕ)) (p q : List ℕ) : Prop :=
  IsStack n p ∧ (q = flip (n - 1) p ∨ q = rule n k S p)

theorem rule_stack {n k S p} (h : IsStack n p) : IsStack n (rule n k S p) := by
  unfold rule; split <;> exact h.flip _

theorem rule_invol {n k : ℕ} {S : Set (List ℕ)} (hkn : k ≤ n)
    (hS : ∀ p, IsStack n p → p ∈ S → flip k p ∈ S ∧ flip n p ∈ S) :
    Function.Involutive fun p : Stack n => (⟨rule n k S p.1, rule_stack p.2⟩ : Stack n) := by
  intro p
  have hl := p.2.length
  apply Subtype.ext
  show rule n k S (rule n k S p.1) = p.1
  by_cases h : p.1 ∈ S
  · have h1 : rule n k S p.1 = flip k p.1 := by simp [rule, h]
    rw [h1]
    have h2 : rule n k S (flip k p.1) = flip k (flip k p.1) := by simp [rule, (hS _ p.2 h).1]
    rw [h2, flip_invol (by omega)]
  · have h1 : rule n k S p.1 = flip n p.1 := by simp [rule, h]
    have h3 : flip n p.1 ∉ S := fun h' => h (by
      have := (hS _ (p.2.flip n) h').2; rwa [flip_invol (by omega)] at this)
    rw [h1]
    have h2 : rule n k S (flip n p.1) = flip n (flip n p.1) := by simp [rule, h3]
    rw [h2, flip_invol (by omega)]

theorem rule_ne {n k : ℕ} {S : Set (List ℕ)} {p} (hk : 2 ≤ k ∧ k ≤ n) (h : IsStack n p) : rule n k S p ≠ p := by
  have := h.length
  unfold rule; split
  · exact flip_ne h.nodup hk.1 (by omega)
  · exact flip_ne h.nodup (by omega) (by omega)

/-- If flip `n - 1` and the rule given by `S` connect all stacks, there is a Hamilton cycle. -/
theorem ham_of_rule {n k : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (S : Set (List ℕ))
    (hS : ∀ p, IsStack n p → p ∈ S → flip k p ∈ S ∧ flip n p ∈ S)
    (hc : ∀ p q, IsStack n p → IsStack n q → Conn (RStep n k S) p q) :
    ∃ p, ∃ w : (flipGraph n k).Walk p p, w.IsHamiltonianCycle := by
  classical
  let a : Stack n → Stack n := fun p => ⟨flip (n - 1) p.1, p.2.flip _⟩
  let b : Stack n → Stack n := fun p => ⟨rule n k S p.1, rule_stack p.2⟩
  have adj : ∀ (p q : Stack n) (j : ℕ), (j = n ∨ j = n - 1 ∨ j = k) → q.1 = flip j p.1 → (flipGraph n k).Adj p q := by
    intro p q j hj h
    rw [flipGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun e => ?_, .inl ?_⟩
    · subst e
      have := p.2.length
      exact flip_ne p.2.nodup (by omega) (by omega) h.symm
    · rcases hj with rfl | rfl | rfl
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have hb : Function.Involutive b := rule_invol hkn hS
  refine ham_of_involutions (flipGraph n k) a b ?_ hb ?_ ?_ ?_ ⟨range' 1 n, Perm.refl _⟩ ?_
  · intro p; have := p.2.length; exact Subtype.ext (flip_invol (by omega))
  · exact fun p => adj p _ (n - 1) (.inr (.inl rfl)) rfl
  · intro p
    by_cases h : p.1 ∈ S
    · exact adj p _ k (.inr (.inr rfl)) (by simp [b, rule, h])
    · exact adj p _ n (.inl rfl) (by simp [b, rule, h])
  · intro p q
    have key : ∀ u v, Conn (RStep n k S) u v → (IsStack n u ↔ IsStack n v) ∧ ∀ (hu : IsStack n u) (hv : IsStack n v),
        Relation.EqvGen (fun x y => y = a x ∨ y = b x) ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v h
      induction h with
      | rel u v h =>
        obtain ⟨h0, h | h⟩ := h
        · subst h
          exact ⟨⟨fun _ => h0.flip _, fun _ => h0⟩, fun hu hv => .rel _ _ (.inl rfl)⟩
        · subst h
          exact ⟨⟨fun _ => rule_stack h0, fun _ => h0⟩, fun hu hv => .rel _ _ (.inr rfl)⟩
      | refl => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, fun hu hv => .symm _ _ (ih.2 hv hu)⟩
      | trans _ y _ _ _ h1 h2 =>
        exact ⟨h1.1.trans h2.1, fun hu hv => .trans _ ⟨y, h1.1.1 hu⟩ _ (h1.2 hu _) (h2.2 _ hv)⟩
    exact (key _ _ (hc p.1 q.1 p.2 q.2)).2 p.2 q.2
  · rw [card_stack]; exact hn.trans (Nat.self_le_factorial n)

end Flips2
