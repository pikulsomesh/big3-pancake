import Mathlib.Tactic

/-!
# The pancake number `P n`

A stack is a list, top pancake first. `flip k` turns over the top `k` pancakes.
`P n` is the least `m` such that every stack of `n` different pancakes can be sorted with at most
`m` flips.
-/

namespace Pancake

variable {α β : Type*}

/-- turn over the top `k` pancakes -/
def flip (k : ℕ) (s : List α) : List α := (s.take k).reverse ++ s.drop k

/-- carry out flips one after the other -/
def flips : List ℕ → List α → List α
  | [], s => s
  | k :: ks, s => flips ks (flip k s)

/-- the stack `s` of the pancakes `0, …, n - 1` can be sorted with at most `m` flips -/
def SortsIn (n m : ℕ) (s : List ℕ) : Prop :=
  ∃ ks : List ℕ, ks.length ≤ m ∧ flips ks s = List.range n

/-- the pancake number: the least `m` such that every stack of `n` pancakes can be sorted
with at most `m` flips -/
noncomputable def P (n : ℕ) : ℕ :=
  sInf {m | ∀ s : List ℕ, s.Perm (List.range n) → SortsIn n m s}

theorem flip_perm (k : ℕ) (s : List α) : (flip k s).Perm s := by
  conv_rhs => rw [← List.take_append_drop k s]
  exact List.Perm.append_right _ (List.reverse_perm _)

@[simp] theorem flip_length (k : ℕ) (s : List α) : (flip k s).length = s.length :=
  (flip_perm k s).length_eq

theorem flips_perm (ks : List ℕ) (s : List α) : (flips ks s).Perm s := by
  induction ks generalizing s with
  | nil => exact List.Perm.refl _
  | cons k ks ih => exact (ih _).trans (flip_perm k s)

theorem flips_append (ks js : List ℕ) (s : List α) :
    flips (ks ++ js) s = flips js (flips ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem flip_app (p q : List α) : flip p.length (p ++ q) = p.reverse ++ q := by
  simp [flip]

theorem flip_map (f : α → β) (k : ℕ) (s : List α) : flip k (s.map f) = (flip k s).map f := by
  simp [flip]

theorem flips_map (f : α → β) (ks : List ℕ) (s : List α) :
    flips ks (s.map f) = (flips ks s).map f := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => rw [flips, flip_map, ih, flips]

/-- `Reach m s t`: at most `m` flips lead from `s` to `t` -/
def Reach (m : ℕ) (s t : List α) : Prop := ∃ ks : List ℕ, ks.length ≤ m ∧ flips ks s = t

theorem Reach.refl (s : List α) : Reach 0 s s := ⟨[], le_rfl, rfl⟩
theorem Reach.trans {m k : ℕ} {s t u : List α} (h : Reach m s t) (g : Reach k t u) :
    Reach (m + k) s u := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := g
  exact ⟨a ++ b, by simp; omega, flips_append a b s⟩
theorem Reach.mono {m k : ℕ} {s t : List α} (h : Reach m s t) (g : m ≤ k) : Reach k s t := by
  obtain ⟨a, ha, e⟩ := h
  exact ⟨a, ha.trans g, e⟩
/-- one flip of the upper part `p` -/
theorem Reach.one (p q : List α) : Reach 1 (p ++ q) (p.reverse ++ q) :=
  ⟨[p.length], le_rfl, flip_app p q⟩
theorem Reach.perm {m : ℕ} {s t : List α} (h : Reach m s t) : t.Perm s := by
  obtain ⟨a, _, rfl⟩ := h
  exact flips_perm a s

theorem sortsIn_iff {n m : ℕ} {s : List ℕ} : SortsIn n m s ↔ Reach m s (List.range n) := Iff.rfl

/-- fixing the bottom pancake first: at most `2n` flips -/
theorem sortsIn_two_mul (n : ℕ) (s : List ℕ) (h : s.Perm (List.range n)) : SortsIn n (2 * n) s := by
  induction n generalizing s with
  | zero => exact ⟨[], by simp, by simpa [flips] using h⟩
  | succ n ih =>
    have hm : n ∈ s := h.mem_iff.2 (by simp)
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
    have h1 : Reach 2 (a ++ n :: b) (b.reverse ++ a ++ [n]) := by
      have e1 := Reach.one (a ++ [n]) b
      have e2 := Reach.one ((a ++ [n]).reverse ++ b) []
      have := e1.trans (by simpa using e2)
      simpa using this
    have hp : (b.reverse ++ a).Perm (List.range n) := by
      have := h1.perm.trans h
      rw [List.range_succ] at this
      exact (List.perm_append_right_iff _).1 this
    obtain ⟨ks, hk, e⟩ := ih _ hp
    have key : ∀ (ks : List ℕ) (t : List ℕ), ∃ js : List ℕ, js.length = ks.length ∧
        flips js (t ++ [n]) = flips ks t ++ [n] := by
      intro ks
      induction ks with
      | nil => exact fun t => ⟨[], rfl, rfl⟩
      | cons k ks ih =>
        intro t
        obtain ⟨js, h1, h2⟩ := ih (flip k t)
        refine ⟨min k t.length :: js, by simp [h1], ?_⟩
        rw [flips, flips, ← h2]
        congr 1
        rcases le_total k t.length with g | g
        · rw [min_eq_left g, flip, flip, List.take_append_of_le_length g,
            List.drop_append_of_le_length g, List.append_assoc]
        · rw [min_eq_right g, flip, flip, List.take_append_of_le_length le_rfl,
            List.drop_append_of_le_length le_rfl, List.take_of_length_le g,
            List.drop_eq_nil_of_le g]
          simp
    obtain ⟨js, h2, h3⟩ := key ks (b.reverse ++ a)
    have := h1.trans (k := 2 * n) ⟨js, by omega, h3⟩
    rw [e, ← List.range_succ] at this
    exact this.mono (by omega)

/-- every stack can be sorted with at most `P n` flips -/
theorem sortsIn_P (n : ℕ) (s : List ℕ) (h : s.Perm (List.range n)) : SortsIn n (P n) s :=
  Nat.sInf_mem (s := {m | ∀ s : List ℕ, s.Perm (List.range n) → SortsIn n m s})
    ⟨2 * n, sortsIn_two_mul n⟩ s h

/-- upper bounds: sort every stack -/
theorem P_le {n m : ℕ} (h : ∀ s : List ℕ, s.Perm (List.range n) → SortsIn n m s) : P n ≤ m :=
  Nat.sInf_le h

/-- lower bounds: one bad stack is enough -/
theorem le_P {n m : ℕ} (s : List ℕ) (hs : s.Perm (List.range n))
    (h : ∀ ks : List ℕ, flips ks s = List.range n → m ≤ ks.length) : m ≤ P n := by
  obtain ⟨ks, h1, h2⟩ := sortsIn_P n s hs
  exact (h ks h2).trans h1

/-- some stack really needs `P n` flips -/
theorem exists_worst (n : ℕ) : ∃ s : List ℕ, s.Perm (List.range n) ∧
    ∀ ks : List ℕ, flips ks s = List.range n → P n ≤ ks.length := by
  by_contra hc
  push Not at hc
  have h0 : P n ≠ 0 := by
    intro h0
    obtain ⟨ks, _, h⟩ := hc _ (List.Perm.refl _)
    omega
  have : P n ≤ P n - 1 := P_le fun s hs => by
    obtain ⟨ks, h1, h2⟩ := hc s hs
    exact ⟨ks, by omega, h1⟩
  omega

end Pancake
