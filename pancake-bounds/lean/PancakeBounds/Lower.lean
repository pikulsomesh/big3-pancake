import PancakeBounds.LowerStart
import PancakeBounds.Upper

/-!
# Lower bounds for `P n`

* `le_P_self`: `n ≤ P n` for `n ≥ 4`
* `P_lower`: Shapko's bound, `13 ⌊(n - 2) / 12⌋ ≤ P n`, so `P n ≥ 13 n / 12 - 169 / 12`
-/

namespace Pancake
open Lower

/-! ### more pancakes never need fewer flips -/

theorem filter_flip (f : α → Bool) (k : ℕ) (s : List α) :
    ∃ j, (flip k s).filter f = flip j (s.filter f) := by
  refine ⟨((s.take k).filter f).length, ?_⟩
  have : s.filter f = (s.take k).filter f ++ (s.drop k).filter f := by
    rw [← List.filter_append, List.take_append_drop]
  rw [this, flip_app, flip, List.filter_append, List.filter_reverse]

theorem filter_flips (f : α → Bool) (ks : List ℕ) (s : List α) :
    ∃ js : List ℕ, js.length = ks.length ∧ (flips ks s).filter f = flips js (s.filter f) := by
  induction ks generalizing s with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨js, h1, h2⟩ := ih (flip k s)
    obtain ⟨j, h3⟩ := filter_flip f k s
    exact ⟨j :: js, by simp [h1], by rw [flips, h2, h3, flips]⟩

theorem P_mono_succ (n : ℕ) : P n ≤ P (n + 1) := P_le fun s hs => by
  obtain ⟨ks, h1, h2⟩ := sortsIn_P (n + 1) (s ++ [n])
    (by rw [List.range_succ]; exact hs.append_right _)
  obtain ⟨js, h3, h4⟩ := filter_flips (fun x => decide (x < n)) ks (s ++ [n])
  have e1 : (s ++ [n]).filter (fun x => decide (x < n)) = s := by
    rw [List.filter_append, List.filter_eq_self.2]
    · simp
    · intro x hx; simpa using List.mem_range.1 (hs.mem_iff.1 hx)
  have e2 : (List.range (n + 1)).filter (fun x => decide (x < n)) = List.range n := by
    rw [List.range_succ, List.filter_append, List.filter_eq_self.2]
    · simp
    · intro x hx; simpa using hx
  rw [h2, e1, e2] at h4
  exact ⟨js, by omega, h4.symm⟩

theorem P_mono {n k : ℕ} (h : n ≤ k) : P n ≤ P k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (P_mono_succ k)

/-! ### the simple bound: every flip makes at most one new contact -/

/-- number of places where two pancakes of neighbouring sizes touch -/
def con : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => (if y = x + 1 ∨ x = y + 1 then 1 else 0) + con (y :: t)

theorem con_append : ∀ (p q : List ℕ), con p + con q ≤ con (p ++ q) ∧
    con (p ++ q) ≤ con p + con q + 1
  | [], q => by simp [con]
  | [a], [] => by simp [con]
  | [a], b :: t => by simp only [List.singleton_append, con]; split_ifs <;> omega
  | a :: b :: t, q => by
    have := con_append (b :: t) q
    simp only [List.cons_append, con] at this ⊢
    omega

theorem con_concat : ∀ (p : List ℕ) (x y : ℕ), con (p ++ [x, y]) =
    con (p ++ [x]) + if y = x + 1 ∨ x = y + 1 then 1 else 0
  | [], x, y => by simp [con]
  | [a], x, y => by simp [con]
  | a :: b :: t, x, y => by
    have := con_concat (b :: t) x y
    simp only [List.cons_append, con] at this ⊢
    omega

theorem con_reverse : ∀ p : List ℕ, con p.reverse = con p
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := con_reverse (b :: t)
    have e : (a :: b :: t).reverse = t.reverse ++ [b, a] := by simp
    have e' : (b :: t).reverse = t.reverse ++ [b] := by simp
    rw [e, con_concat, ← e', ih, con]
    simp only [or_comm]; omega

theorem con_flip (k : ℕ) (s : List ℕ) (n : ℕ) : con (flip k s ++ [n]) ≤ con (s ++ [n]) + 1 := by
  have h1 := (con_append (s.take k).reverse (s.drop k ++ [n])).2
  have h2 := (con_append (s.take k) (s.drop k ++ [n])).1
  rw [← List.append_assoc, List.take_append_drop] at h2
  rw [con_reverse, ← List.append_assoc] at h1
  rw [flip]; omega

theorem con_flips (ks : List ℕ) (s : List ℕ) (n : ℕ) :
    con (flips ks s ++ [n]) ≤ con (s ++ [n]) + ks.length := by
  induction ks generalizing s with
  | nil => simp [flips]
  | cons k ks ih =>
    have h1 := ih (flip k s)
    have h2 := con_flip k s n
    rw [flips, List.length_cons]; omega

theorem con_range (n : ℕ) : con (List.range n ++ [n]) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.append_assoc]
    change con (List.range n ++ [n, n + 1]) = _
    rw [con_concat, ih]; simp

/-- `k` pancakes in steps of two, then `l` more in steps of two, then the plate -/
def zig (c k : ℕ) : List ℕ := (List.range k).map (fun x : ℕ => 2 * x + c)

theorem con_zig (c k : ℕ) (hk : 0 < k) (t : List ℕ) (y : ℕ) (h1 : y ≠ 2 * (k - 1) + c + 1)
    (h2 : 2 * (k - 1) + c ≠ y + 1) : con (zig c k ++ y :: t) = con (y :: t) := by
  induction k generalizing y t with
  | zero => omega
  | succ k ih =>
    have e : zig c (k + 1) ++ y :: t = zig c k ++ (2 * k + c) :: y :: t := by
      simp [zig, List.range_succ]
    have e2 : con ((2 * k + c) :: y :: t) = con (y :: t) := by
      rw [con, ite_eq_right (by simp at h1 h2; omega), zero_add]
    rw [e]
    by_cases hk : 0 < k
    · rw [ih hk _ _ (by omega) (by omega), e2]
    · obtain rfl : k = 0 := by omega
      simpa [zig] using e2

theorem zig_perm (a b c d n : ℕ) (hc : c + d = 1) (h : ∀ x, x < n ↔
    (∃ i < a, 2 * i + c = x) ∨ ∃ i < b, 2 * i + d = x) :
    (zig c a ++ zig d b).Perm (List.range n) := by
  have hn : ∀ c k, (zig c k).Nodup := fun c k =>
    List.Nodup.map (fun x y h => by simp at h; omega) List.nodup_range
  refine (List.perm_ext_iff_of_nodup (List.nodup_append.2 ⟨hn _ _, hn _ _, ?_⟩)
    List.nodup_range).2 fun x => ?_
  · intro x hx y hy
    simp only [zig, List.mem_map, List.mem_range] at hx hy
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, rfl⟩ := hy
    omega
  · rw [List.mem_append, List.mem_range, h]
    simp [zig]

/-- a stack without contacts needs `n` flips -/
theorem le_P_self (n : ℕ) (hn : 4 ≤ n) : n ≤ P n := by
  have key : ∀ s : List ℕ, s.Perm (List.range n) → con (s ++ [n]) = 0 → n ≤ P n := by
    intro s hs h0
    refine le_P s hs fun ks hk => ?_
    have := con_flips ks s n
    rw [hk, con_range, h0] at this; omega
  have two : ∀ a b c d, 0 < a → 0 < b → d ≠ 2 * (a - 1) + c + 1 → 2 * (a - 1) + c ≠ d + 1 →
      n ≠ 2 * (b - 1) + d + 1 → 2 * (b - 1) + d ≠ n + 1 →
      con (zig c a ++ zig d b ++ [n]) = 0 := by
    intro a b c d ha hb h1 h2 h3 h4
    have e : zig d b ++ [n] = d :: ((zig d b).tail ++ [n]) := by
      obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      simp [zig, List.range_succ_eq_map]
    rw [List.append_assoc, e, con_zig c a ha _ _ h1 h2, ← e, con_zig d b hb _ _ h3 h4]; rfl
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine key _ (zig_perm k k 1 0 _ rfl fun x => ?_)
      (two _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    refine ⟨fun h => ?_, by rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> omega⟩
    rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
    · exact Or.inr ⟨j, by omega, rfl⟩
    · exact Or.inl ⟨j, by omega, rfl⟩
  · refine key _ (zig_perm (k + 1) k 0 1 _ rfl fun x => ?_)
      (two _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    refine ⟨fun h => ?_, by rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> omega⟩
    rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr ⟨j, by omega, rfl⟩

/-! ### Shapko's bound -/

theorem abs_rn (p : List ℤ) : (rn p).map (|·|) = (p.map (|·|)).reverse := by
  rw [rn, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left; intro x _; simp

/-- flips of a stack are flips of the signed stack on its plate -/
theorem hist_of_flips (z : ℤ) (ks : List ℕ) (s : List ℤ) : ∃ L c t, L ≤ ks.length ∧
    Hist L (s ++ [z]) (t ++ [z]) c ∧ t.map (|·|) = flips ks (s.map (|·|)) := by
  induction ks generalizing s with
  | nil => exact ⟨0, _, s, le_rfl, Hist.nil _, rfl⟩
  | cons k ks ih =>
    obtain ⟨L, c, t, h1, h2, h3⟩ := ih (rn (s.take k) ++ s.drop k)
    have e : (rn (s.take k) ++ s.drop k).map (|·|) = flip k (s.map (|·|)) := by
      rw [flip_map, flip, List.map_append, List.map_append]
      congr 1
      rw [abs_rn, List.map_reverse]
    rw [e] at h3
    by_cases h : s.take k = []
    · refine ⟨L, c, t, by simp; omega, ?_, h3⟩
      have : s.drop k = s := by
        conv_rhs => rw [← List.take_append_drop k s, h]
        rfl
      rw [h, this] at h2; exact h2
    · have := Hist.cons (s.take k) (s.drop k ++ [z]) h (by simp) (by simpa using h2)
      rw [← List.append_assoc, List.take_append_drop] at this
      exact ⟨L + 1, _, t, by simp; omega, this, h3⟩

theorem shape_perm : shape.Perm ((List.range 12).map (fun x : ℕ => (x : ℤ) + 1)) := by decide +kernel

theorem tl_perm (m : ℕ) (a : ℤ) :
    (tl a m).Perm ((List.range (12 * m + 2)).map (fun x : ℕ => (x : ℤ) + (a + 1))) := by
  induction m generalizing a with
  | zero => simp [tl, List.range_succ]; ring_nf
  | succ m ih =>
    rw [tl, show 12 * (m + 1) + 2 = 12 + (12 * m + 2) by ring, List.range_add, List.map_append,
      List.map_map]
    refine List.Perm.append ?_ ((ih (a + 12)).trans (List.Perm.of_eq ?_))
    · refine (shape_perm.map _).trans (List.Perm.of_eq ?_)
      rw [List.map_map]
      apply List.map_congr_left; intro x _; simp; ring
    · apply List.map_congr_left; intro x _; simp; ring

/-- Shapko's bad stack on `12 m + 2` pancakes: pancakes `0, …, 12 m + 1`, top first -/
def bad (m : ℕ) : List ℕ := (start m).dropLast.map (fun x => (x - 1).toNat)

theorem start_eq (m : ℕ) : start m = (start m).dropLast ++ [12 * (m : ℤ) + 3] := by
  have h : (start m).getLast? = some (12 * (m : ℤ) + 3) := by
    rw [start, List.getLast?_cons, tl_last]; simp; ring
  exact (List.dropLast_append_getLast? _ h).symm

theorem start_perm (m : ℕ) :
    (start m).dropLast.Perm ((List.range (12 * m + 2)).map (fun x : ℕ => (x : ℤ) + 1)) := by
  have h : (start m).Perm ((List.range (12 * m + 2)).map (fun x : ℕ => (x : ℤ) + 1) ++
      [12 * (m : ℤ) + 3]) := by
    have e : (List.range (12 * m + 2)).map (fun x : ℕ => (x : ℤ) + 1) ++ [12 * (m : ℤ) + 3] =
        1 :: (List.range (12 * m + 2)).map (fun x : ℕ => (x : ℤ) + (1 + 1)) := by
      have : [12 * (m : ℤ) + 3] = [12 * m + 2].map (fun x : ℕ => (x : ℤ) + 1) := by simp; ring
      rw [this, ← List.map_append, ← List.range_succ, List.range_succ_eq_map, List.map_cons,
        List.map_map]
      congr 1
    rw [e]; exact (tl_perm m 1).cons _
  rw [start_eq m] at h
  exact (List.perm_append_right_iff _).1 h

theorem bad_perm (m : ℕ) : (bad m).Perm (List.range (12 * m + 2)) := by
  refine ((start_perm m).map _).trans (List.Perm.of_eq ?_)
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (List.range (12 * m + 2))]
  apply List.map_congr_left; intro x _; simp

theorem bad_needs (m : ℕ) (ks : List ℕ) (h : flips ks (bad m) = List.range (12 * m + 2)) :
    13 * m ≤ ks.length := by
  obtain ⟨L, c, t, h1, h2, h3⟩ := hist_of_flips (12 * (m : ℤ) + 3) ks (start m).dropLast
  rw [← start_eq] at h2
  have e : (start m).dropLast.map (|·|) = (bad m).map (fun x : ℕ => (x : ℤ) + 1) := by
    rw [bad, List.map_map]
    apply List.map_congr_left
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 ((start_perm m).mem_iff.1 hx)
    simp only [Function.comp]; rw [abs_of_nonneg (by omega)]; omega
  rw [e, flips_map, h] at h3
  refine (lower_signed m h2 ?_).trans h1
  rw [List.map_append, h3, srt, show 12 * m + 3 = (12 * m + 2) + 1 by omega, range'_split,
    List.map_append, List.range'_eq_map_range, List.map_map]
  congr 1
  · apply List.map_congr_left; intro x _; simp; ring
  · simp only [List.map_cons, List.map_nil, List.range'_one]
    rw [abs_of_nonneg (by omega)]; congr 1; push_cast; ring

/-- **Shapko's lower bound**, with an explicit constant -/
theorem P_lower (n : ℕ) : 13 * ((n - 2) / 12) ≤ P n := by
  by_cases h : n < 14
  · have : (n - 2) / 12 = 0 := by omega
    rw [this]; omega
  · exact (le_P _ (bad_perm _) (bad_needs _)).trans (P_mono (by omega))

/-- the same as an inequality: `P n ≥ 13 n / 12 - 169 / 12` -/
theorem P_lower_linear (n : ℕ) : 13 * n ≤ 12 * P n + 169 := by
  have := P_lower n
  omega

end Pancake
