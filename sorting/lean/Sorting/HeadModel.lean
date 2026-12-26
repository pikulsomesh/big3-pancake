import Sorting.Burnt

/-!
# One model for plain and burnt stacks

This is section 2 of `sorting/computer-tests/README.md`. A head walks on the line of cells. Flips number
1, 3, 5, … move it left and flips 2, 4, 6, … move it right: `A` by 0 cells, `B` by 1, and `C` by 2 while the
two pancakes it crosses change places. `m j` counts how often the head crossed pancake `j` to the left minus
how often it crossed it to the right.

Main results: `head_model`, and for burnt stacks `burnt_side`.
-/

namespace Big3Sort
open Finset Letter

/-- State of the model: head, number of flips done, cell of each pancake, net crossings of each pancake.
Pancake `j` is the one that starts at place `j` from the top, `0 ≤ j < n`. -/
structure Head where
  h : ℤ
  t : ℕ
  pos : ℕ → ℤ
  m : ℕ → ℤ

/-- How many cells the head moves. -/
def Letter.cells : Letter → ℤ
  | A => 0
  | B => 1
  | C => 2

/-- `-1` (left) before flips 1, 3, 5, …; `1` (right) before flips 2, 4, 6, … -/
def Head.dir (s : Head) : ℤ := if s.t % 2 = 0 then -1 else 1

/-- The `i`-th cell (`i = 0, 1`) in front of the head. -/
def Head.cell (s : Head) (i : ℤ) : ℤ := if s.t % 2 = 0 then s.h - 1 - i else s.h + i

/-- Pancake `j` (or a copy of it, `n` cells away) lies in the `i`-th cell in front of the head. -/
def Head.hit (n : ℕ) (s : Head) (j : ℕ) (i : ℤ) : Prop := (n : ℤ) ∣ s.pos j - s.cell i

instance (n s j i) : Decidable (Head.hit n s j i) := by unfold Head.hit; infer_instance

/-- One flip. -/
def Head.step (n : ℕ) (s : Head) (l : Letter) : Head where
  h := s.h + s.dir * l.cells
  t := s.t + 1
  pos j := if l = C then (if s.hit n j 0 then s.pos j + s.dir else if s.hit n j 1 then s.pos j - s.dir
    else s.pos j) else s.pos j
  m j := s.m j - s.dir * ((if 1 ≤ l.cells ∧ s.hit n j 0 then 1 else 0) + if 2 ≤ l.cells ∧ s.hit n j 1 then 1 else 0)

def Head.start : Head := ⟨0, 0, fun j => j, fun _ => 0⟩

def headRun (n : ℕ) (w : List Letter) : Head := w.foldl (Head.step n) Head.start

/-- Where the flip of the top `k` sends place `i`. -/
def fl1 (k i : ℕ) : ℕ := if i < k then k - 1 - i else i

theorem gflip_get {α : Type*} {ν : α → α} {k : ℕ} {q : List α} (hk : k ≤ q.length) {i : ℕ} (_hi : i < q.length) :
    (gflip ν k q)[fl1 k i]? = if i < k then q[i]?.map ν else q[i]? := by
  unfold fl1
  by_cases h : i < k
  · simp only [h, ite_true, gflip]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_reverse (by simp; omega)]
    congr 1
    rw [List.getElem?_take_of_lt (by simp; omega)]
    congr 1; simp; omega
  · simp only [h, ite_false, gflip]
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1; simp; omega

theorem gflip_length {α : Type*} {ν : α → α} {k : ℕ} {q : List α} : (gflip ν k q).length = q.length := by
  simp [gflip]; omega

/-- The cell of a pancake after one flip. -/
theorem pos_step {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) (h m : ℤ) (l : Letter) (t t' : ℕ) (ht : t' % 2 = 0 ↔ ¬ t % 2 = 0) :
    (if l = C then
        if i + 1 = n then (if t % 2 = 0 then h + i + n * m else h - i - 1 + n * (m + 1)) + (if t % 2 = 0 then -1 else 1)
        else if i + 1 + 1 = n then
          (if t % 2 = 0 then h + i + n * m else h - i - 1 + n * (m + 1)) - (if t % 2 = 0 then -1 else 1)
        else if t % 2 = 0 then h + i + n * m else h - i - 1 + n * (m + 1)
      else if t % 2 = 0 then h + i + n * m else h - i - 1 + n * (m + 1)) =
    if t' % 2 = 0 then
      h + (if t % 2 = 0 then -1 else 1) * l.cells + (fl1 (l.len n) i : ℕ) +
        n * (m - (if t % 2 = 0 then -1 else 1) * ((if 1 ≤ l.cells ∧ i + 1 = n then 1 else 0) +
          if 2 ≤ l.cells ∧ i + 1 + 1 = n then 1 else 0))
    else
      h + (if t % 2 = 0 then -1 else 1) * l.cells - (fl1 (l.len n) i : ℕ) - 1 +
        n * (m - (if t % 2 = 0 then -1 else 1) * ((if 1 ≤ l.cells ∧ i + 1 = n then 1 else 0) +
          if 2 ≤ l.cells ∧ i + 1 + 1 = n then 1 else 0) + 1) := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ, fl1 (l.len n) i = f ∧ ((i < l.len n ∧ f + i + 1 = l.len n) ∨ (l.len n ≤ i ∧ f = i)) :=
    ⟨_, rfl, by unfold fl1; split_ifs <;> omega⟩
  rw [hf]
  have hc : (i + 1 = n ∧ ¬ i + 1 + 1 = n) ∨ (¬ i + 1 = n ∧ i + 1 + 1 = n) ∨
      (¬ i + 1 = n ∧ ¬ i + 1 + 1 = n ∧ i < n - 2) := by omega
  by_cases q : t % 2 = 0 <;> rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ <;> cases l <;>
    simp only [Letter.len] at hf' <;>
    norm_num [ht, q, c1, c2, Letter.cells] <;>
    first
    | (have : (f : ℤ) + i + 1 = n := by omega
       linarith)
    | (have : (f : ℤ) + i + 2 = n := by omega
       linarith)
    | (have : (f : ℤ) + i + 3 = n := by omega
       linarith)
    | (have : (f : ℤ) = i := by omega
       have : (i : ℤ) + 1 = n := by omega
       linarith)
    | (have : (f : ℤ) = i := by omega
       have : (i : ℤ) + 2 = n := by omega
       linarith)

/-- The side of a pancake after one flip. -/
theorem side_step {α : Type*} {ν : α → α} (hν : ∀ x, ν (ν x) = x) {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) (m : ℤ)
    (l : Letter) (t : ℕ) (o : Option α) :
    (if i < l.len n then (if (m + t) % 2 = 0 then o else o.map ν).map ν else if (m + t) % 2 = 0 then o else o.map ν) =
    if (m - (if t % 2 = 0 then -1 else 1) * ((if 1 ≤ l.cells ∧ i + 1 = n then 1 else 0) +
        if 2 ≤ l.cells ∧ i + 1 + 1 = n then 1 else 0) + ((t + 1 : ℕ) : ℤ)) % 2 = 0 then o else o.map ν := by
  have hνν : (o.map ν).map ν = o := by cases o <;> simp [hν]
  have key : ∀ (e : ℤ) (P : Prop) [Decidable P], (P ↔ e % 2 = 0) →
      (if P then (if (m + t) % 2 = 0 then o else o.map ν).map ν else if (m + t) % 2 = 0 then o else o.map ν) =
        if (m + t + 1 + e) % 2 = 0 then o else o.map ν := by
    intro e P _ hP
    by_cases q : P <;> by_cases q' : (m + t) % 2 = 0 <;> simp only [q, q', ite_true, ite_false]
    · rw [ite_eq_right (by have := hP.1 q; omega)]
    · rw [ite_eq_left (by have := hP.1 q; omega)]; exact hνν
    · rw [ite_eq_left (by have := hP.not.1 q; omega)]
    · rw [ite_eq_right (by have := hP.not.1 q; omega)]
  have hc : (i + 1 = n ∧ ¬ i + 1 + 1 = n) ∨ (¬ i + 1 = n ∧ i + 1 + 1 = n) ∨
      (¬ i + 1 = n ∧ ¬ i + 1 + 1 = n ∧ i < n - 2) := by omega
  refine (key (-(if t % 2 = 0 then -1 else 1) * ((if 1 ≤ l.cells ∧ i + 1 = n then 1 else 0) +
        if 2 ≤ l.cells ∧ i + 1 + 1 = n then 1 else 0)) _ ?_).trans ?_
  · rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ <;> cases l <;> by_cases q : t % 2 = 0 <;>
      simp only [Letter.len, Letter.cells, c1, c2, q, and_true, and_false, ite_true, ite_false] <;> norm_num <;> omega
  · congr 2
    push_cast; ring_nf

/-- **One model for both versions.** After the flips `w`, with `T = w.length`: the head is at minus the sum of
the net crossings; the pancake that ends at place `i` from the top (`i = 0` is the top) is at cell
`h + i + n m` if `T` is even and `h - i - 1 + n (m + 1)` if `T` is odd; and it has been turned over (`ν`)
exactly when `m + T` is odd. Here `idx j` is the final place of pancake `j`. -/
theorem head_model {α : Type*} {ν : α → α} (hν : ∀ x, ν (ν x) = x) {n : ℕ} (hn : 3 ≤ n) {p : List α}
    (hp : p.length = n) (w : List Letter) :
    let s := headRun n w
    ∃ idx : ℕ → ℕ, Set.BijOn idx (range n) (range n) ∧ s.h = -∑ j ∈ range n, s.m j ∧ ∀ j < n,
      s.pos j = (if w.length % 2 = 0 then s.h + idx j + n * s.m j else s.h - idx j - 1 + n * (s.m j + 1)) ∧
      (gflips ν n p w)[idx j]? = if (s.m j + w.length) % 2 = 0 then p[j]? else p[j]?.map ν := by
  suffices H : let s := headRun n w
      s.t = w.length ∧ (gflips ν n p w).length = n ∧ ∃ idx : ℕ → ℕ, Set.BijOn idx (range n) (range n) ∧
      s.h = -∑ j ∈ range n, s.m j ∧ ∀ j < n,
      s.pos j = (if w.length % 2 = 0 then s.h + idx j + n * s.m j else s.h - idx j - 1 + n * (s.m j + 1)) ∧
      (gflips ν n p w)[idx j]? = if (s.m j + w.length) % 2 = 0 then p[j]? else p[j]?.map ν from H.2.2
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, hp, id, Set.bijOn_id _, by simp [headRun, Head.start], fun j hj => ?_⟩
    simp [headRun, Head.start, gflips]
  | append_singleton w l ih =>
    obtain ⟨ht, hlen, idx, hb, hh, hi⟩ := ih
    have e1 : headRun n (w ++ [l]) = (headRun n w).step n l := by simp [headRun]
    have e2 : gflips ν n p (w ++ [l]) = gflip ν (l.len n) (gflips ν n p w) := by simp [gflips]
    rw [e1, e2]
    generalize headRun n w = s at *
    obtain ⟨h, t, pos, m⟩ := s
    obtain rfl : t = w.length := ht
    replace hh : h = -∑ j ∈ range n, m j := hh
    replace hi : ∀ j < n, pos j = (if w.length % 2 = 0 then h + idx j + n * m j else h - idx j - 1 + n * (m j + 1)) ∧
        (gflips ν n p w)[idx j]? = if (m j + w.length) % 2 = 0 then p[j]? else p[j]?.map ν := hi
    generalize gflips ν n p w = q at *
    have hlt : ∀ j < n, idx j < n := fun j hj => by
      have := hb.mapsTo (mem_coe.2 (mem_range.2 hj)); simpa using this
    have hk : l.len n ≤ q.length := by cases l <;> simp [Letter.len] <;> omega
    -- which pancakes are crossed
    have hit : ∀ j < n, ∀ i : ℕ, i ≤ 1 → ((⟨h, w.length, pos, m⟩ : Head).hit n j i ↔ idx j + 1 + i = n) := by
      intro j hj i hi'
      have a := hlt j hj
      have b := (hi j hj).1
      simp only [Head.hit, Head.cell, b]
      split_ifs
      · rw [show h + idx j + n * m j - (h - 1 - i) = (idx j + 1 + i) + n * m j by ring, dvd_add_left (Dvd.intro _ rfl)]
        constructor
        · rintro ⟨c, hc⟩
          have c0 : 0 < c := by
            by_contra q'; have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ n) (not_lt.1 q'); omega
          have c1 : c < 2 := by
            by_contra q'; have := mul_le_mul_of_nonneg_left (not_lt.1 q') (by omega : (0 : ℤ) ≤ n); omega
          obtain rfl : c = 1 := by omega
          omega
        · intro h; exact ⟨1, by omega⟩
      · rw [show h - idx j - 1 + n * (m j + 1) - (h + i) = -(idx j + 1 + i) + n * (m j + 1) by ring,
          dvd_add_left (Dvd.intro _ rfl), dvd_neg]
        constructor
        · rintro ⟨c, hc⟩
          have c0 : 0 < c := by
            by_contra q'; have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ n) (not_lt.1 q'); omega
          have c1 : c < 2 := by
            by_contra q'; have := mul_le_mul_of_nonneg_left (not_lt.1 q') (by omega : (0 : ℤ) ≤ n); omega
          obtain rfl : c = 1 := by omega
          omega
        · intro h; exact ⟨1, by omega⟩
    have hit0 := fun j hj => hit j hj 0 (by omega)
    have hit1 := fun j hj => hit j hj 1 (by omega)
    simp only [Nat.cast_zero, Nat.cast_one, add_zero] at hit0 hit1
    refine ⟨by simp [Head.step], by rw [gflip_length, hlen], fun j => fl1 (l.len n) (idx j), ?_, ?_, ?_⟩
    · have hf : Set.BijOn (fl1 (l.len n)) (range n) (range n) := by
        have hinv : ∀ i, fl1 (l.len n) (fl1 (l.len n) i) = i := by
          intro i; unfold fl1; split_ifs <;> omega
        have hm : Set.MapsTo (fl1 (l.len n)) (range n) (range n) := by
          intro i hi'
          rw [mem_coe, mem_range] at hi' ⊢
          unfold fl1; split_ifs <;> omega
        exact ⟨hm, fun a _ b _ hab => by rw [← hinv a, hab, hinv], fun i hi' => ⟨_, hm hi', hinv i⟩⟩
      exact hf.comp hb
    · -- the head moves by the number of pancakes crossed
      have cnt : ∀ c < n, ∑ j ∈ range n, (if idx j = c then (1 : ℤ) else 0) = 1 := by
        intro c hc
        obtain ⟨j0, hj0, hj0'⟩ := hb.surjOn (mem_coe.2 (mem_range.2 hc))
        rw [sum_eq_single_of_mem j0 hj0, ite_eq_left hj0']
        intro j hj hne
        exact ite_eq_right fun hh => hne (hb.injOn (mem_coe.2 hj) hj0 (hh.trans hj0'.symm))
      have c0 : ∑ j ∈ range n, (if (1 ≤ l.cells ∧ (⟨h, w.length, pos, m⟩ : Head).hit n j 0) then (1 : ℤ) else 0) =
          if 1 ≤ l.cells then 1 else 0 := by
        by_cases q1 : 1 ≤ l.cells
        · simp only [q1, true_and, ite_true]
          refine (sum_congr rfl fun j hj => ?_).trans (cnt (n - 1) (by omega))
          rw [mem_range] at hj
          simp only [hit0 j hj, show idx j + 1 = n ↔ idx j = n - 1 by omega]
        · simp [q1]
      have c1 : ∑ j ∈ range n, (if (2 ≤ l.cells ∧ (⟨h, w.length, pos, m⟩ : Head).hit n j 1) then (1 : ℤ) else 0) =
          if 2 ≤ l.cells then 1 else 0 := by
        by_cases q1 : 2 ≤ l.cells
        · simp only [q1, true_and, ite_true]
          refine (sum_congr rfl fun j hj => ?_).trans (cnt (n - 2) (by omega))
          rw [mem_range] at hj
          simp only [hit1 j hj, show idx j + 1 + 1 = n ↔ idx j = n - 2 by omega]
        · simp [q1]
      simp only [Head.step, sum_sub_distrib, ← mul_sum, sum_add_distrib]
      rw [c0, c1, show ∑ j ∈ range n, m j = -h by linarith]
      cases l <;> simp [Letter.cells] <;> ring
    · intro j hj
      obtain ⟨b1, b2⟩ := hi j hj
      have a := hlt j hj
      rw [gflip_get hk (by omega), b2, List.length_append, List.length_singleton]
      constructor
      · simp only [Head.step, hit0 j hj, hit1 j hj, b1, Head.dir]
        exact pos_step hn a h (m j) l _ _ (by omega)
      · simp only [Head.step, hit0 j hj, hit1 j hj, Head.dir]
        exact side_step hν hn a (m j) l _ _

/-- **A burnt pancake has changed sides exactly when `m + T` is odd.** -/
theorem burnt_side {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} (hp : p.length = n) (w : List Letter) :
    let s := headRun n w
    ∃ idx : ℕ → ℕ, Set.BijOn idx (range n) (range n) ∧ ∀ j < n,
      (gflips (- ·) n p w)[idx j]? = if (s.m j + w.length) % 2 = 0 then p[j]? else p[j]?.map (- ·) := by
  obtain ⟨idx, a, _, b⟩ := head_model (ν := fun x : ℤ => -x) neg_neg hn hp w
  exact ⟨idx, a, fun j hj => (b j hj).2⟩

end Big3Sort

#print axioms Big3Sort.head_model
