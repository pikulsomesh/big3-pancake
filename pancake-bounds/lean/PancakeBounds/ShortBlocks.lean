import PancakeBounds.CopyRate

/-!
# Short blocks: what is checked

`perms n` lists all stacks of `n` pancakes. `chk n S E` says that the list `E` has a good entry `(k, ks)` for every block in `S`: the
flips `ks` sort `k` copies of the block, and there are at most `(5 / 4) k n - 4` of them. `chk_mem` takes an entry out of the list, and `good_cost` says what follows for every
number of copies. The results are in `ShortBlocksRate.lean`.
-/

namespace Pancake.Rate

open Pancake.FT.Scat (cost)

/-- `x` put in at every place of `s` -/
def ins (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: s => (x :: y :: s) :: (ins x s).map (y :: ·)

theorem mem_ins (x : ℕ) : ∀ a b : List ℕ, a ++ x :: b ∈ ins x (a ++ b)
  | [], [] => by simp [ins]
  | [], _ :: _ => by simp [ins]
  | z :: a, b => by
    rw [List.cons_append, List.cons_append, ins]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_ins x a b))

/-- all stacks of `n` pancakes -/
def perms : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (perms n).flatMap (ins n)

theorem mem_perms : ∀ {n : ℕ} {s : List ℕ}, s.Perm (List.range n) → s ∈ perms n
  | 0, s, h => by simpa [perms] using h
  | n + 1, s, h => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem (h.mem_iff.2 (List.mem_range.2 (Nat.lt_succ_self n)))
    refine List.mem_flatMap.2 ⟨a ++ b, mem_perms ?_, mem_ins n a b⟩
    rw [List.range_succ] at h
    have h1 := (List.perm_middle.symm.trans h).trans (List.perm_append_singleton n _)
    exact (List.perm_cons n).1 h1

/-- turn over the top `k` in one pass, quick for the kernel; `a` is what has been turned already -/
def rt : ℕ → List ℕ → List ℕ → List ℕ
  | 0, s, a => a ++ s
  | _ + 1, [], a => a
  | k + 1, x :: s, a => rt k s (x :: a)

theorem rt_eq : ∀ (k : ℕ) (s a : List ℕ), rt k s a = (s.take k).reverse ++ a ++ s.drop k
  | 0, s, a => by simp [rt]
  | k + 1, [], a => by simp [rt]
  | k + 1, x :: s, a => by simp [rt, rt_eq k s]

/-- the stack after the flips `ks` -/
def after : List ℕ → List ℕ → List ℕ
  | [], s => s
  | k :: ks, s => after ks (rt k s [])

theorem after_eq : ∀ ks s : List ℕ, after ks s = flips ks s
  | [], s => rfl
  | k :: ks, s => by
    rw [after, after_eq ks, rt_eq]
    simp [flips, flip]

/-- `s` is `i, i + 1, i + 2, ...` -/
def up : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: s, i => Nat.beq x i && up s (i + 1)

theorem up_eq : ∀ {s : List ℕ} {i : ℕ}, up s i = true → s = List.range' i s.length
  | [], _, _ => rfl
  | x :: s, i, h => by
    rw [up, Bool.and_eq_true] at h
    rw [List.length_cons, List.range'_succ, ← up_eq h.2, Nat.eq_of_beq_eq_true h.1]

/-- an entry is good for the block `s` -/
def good (n : ℕ) (s : List ℕ) (e : ℕ × List ℕ) : Bool :=
  decide (0 < e.1) && decide (e.1 * n ≤ 36) && decide (4 * (e.2.length + 4) ≤ 5 * (e.1 * n)) && up (after e.2 (copies n s e.1)) 0

def chk (n : ℕ) : List (List ℕ) → List (ℕ × List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: S, e :: E => good n s e && chk n S E

theorem chk_mem {n : ℕ} : ∀ {S : List (List ℕ)} {E : List (ℕ × List ℕ)}, chk n S E = true → ∀ s ∈ S, ∃ e, good n s e = true
  | [], _, _, s, hs => by simp at hs
  | _ :: _, [], h, _, _ => by simp [chk] at h
  | s :: S, e :: E, h, t, ht => by
    rw [chk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨e, h.1⟩
    · exact chk_mem h.2 t ht

theorem flips_length {α : Type*} : ∀ (ks : List ℕ) (s : List α), (flips ks s).length = s.length
  | [], _ => rfl
  | k :: ks, s => by
    have h : flips (k :: ks) s = flips ks (flip k s) := rfl
    rw [h, flips_length ks, flip, List.length_append, List.length_reverse, ← List.length_append, List.take_append_drop]

theorem good_iff {n : ℕ} {s : List ℕ} (hs : s.Perm (List.range n)) {e : ℕ × List ℕ} (h : good n s e = true) :
    0 < e.1 ∧ e.1 * n ≤ 36 ∧ 4 * (cost (e.1 * n) (copies n s e.1) + 4) ≤ 5 * (e.1 * n) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h5 := up_eq h4
  rw [after_eq, flips_length, (copies_perm hs e.1).length_eq, List.length_range, ← List.range_eq_range'] at h5
  have := cost_le ⟨e.2, le_rfl, h5⟩
  exact ⟨h1, h2, by omega⟩

/-- **One good sorting of a few copies bounds the cost of every number of copies.** -/
theorem good_cost {n : ℕ} {s : List ℕ} (hs : s.Perm (List.range n)) {e : ℕ × List ℕ} (h : good n s e = true) (k : ℕ) :
    4 * cost (k * n) (copies n s k) ≤ 5 * (k * n) + 108 := by
  obtain ⟨h1, h2, h3⟩ := good_iff hs h
  obtain ⟨m, ks⟩ := e
  simp only at h1 h2 h3
  have step : ∀ q r, cost ((q * m + r) * n) (copies n s (q * m + r)) ≤ q * (cost (m * n) (copies n s m) + 4) + cost (r * n) (copies n s r) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have := cost_atop (copies_perm hs m) (copies_perm hs (q * m + r))
      rw [← copies_add, ← add_mul] at this
      have e : (q + 1) * m + r = m + (q * m + r) := by ring
      rw [e, add_mul q 1]; omega
  have h4 := step (k / m) (k % m)
  rw [Nat.div_add_mod' k m] at h4
  have h5 : cost (k % m * n) (copies n s (k % m)) ≤ 2 * (k % m * n) := cost_le (sortsIn_two_mul _ _ (copies_perm hs _))
  have h6 : k % m * n ≤ 36 := (Nat.mul_le_mul_right n (Nat.mod_lt k h1).le).trans h2
  have h7 : k * n = k / m * (m * n) + k % m * n := by rw [← mul_assoc, ← add_mul, Nat.div_add_mod' k m]
  have h8 := Nat.mul_le_mul_left (k / m) h3
  have h9 : k / m * (4 * (cost (m * n) (copies n s m) + 4)) = 4 * (k / m * (cost (m * n) (copies n s m) + 4)) := by ring
  have h10 : k / m * (5 * (m * n)) = 5 * (k / m * (m * n)) := by ring
  rw [h9, h10] at h8
  omega

/-- the blocks of 7 pancakes in 24 parts -/
def part (i : ℕ) : List (List ℕ) := (((perms 6).drop (30 * i)).take 30).flatMap (ins 6)

end Pancake.Rate
