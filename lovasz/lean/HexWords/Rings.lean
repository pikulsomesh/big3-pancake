import HexWords.Main

/-! A word that runs through all hexagons of a coset of `⟨b c b, b a c a b⟩`. -/

namespace HexWords

open Subgroup

variable {G : Type*} [Group G]

/-- `(b c b)(b a c a b)`: two steps around a ring of hexagons. -/
def turn (a b c : G) : G := b * c * b * (b * a * c * a * b)

/-- In hexagon steps: `bc`, then `2L - 2` times `ac`, then `bc`. -/
def ring (a b c : G) (L : ℕ) : List G :=
  half a b c false ++ ((List.replicate (2 * L - 2) (half a b c true)).flatten ++ half a b c false)

omit [Group G] in
lemma ring_length (a b c : G) {L : ℕ} (hL : 0 < L) : (ring a b c L).length = 12 * L := by
  have h1 : ∀ t, (half a b c t).length = 6 := by intro t; cases t <;> rfl
  simp only [ring, List.length_append, List.length_flatten, List.map_replicate, h1,
    List.sum_replicate, smul_eq_mul]
  omega

omit [Group G] in
lemma ring_mem (a b c : G) (L : ℕ) {s : G} (hs : s ∈ ring a b c L) : s = a ∨ s = b ∨ s = c := by
  have h1 : ∀ t, s ∈ half a b c t → s = a ∨ s = b ∨ s = c := by
    intro t h; cases t <;> simp [half] at h <;> tauto
  simp only [ring, List.mem_append, List.mem_flatten, List.mem_replicate] at hs
  rcases hs with h | ⟨l, ⟨_, rfl⟩, h⟩ | h <;> exact h1 _ h

section
variable {a b c : G}

lemma cancel2 {x : G} (h : x * x = 1) (y : G) : x * (x * y) = y := by
  rw [← mul_assoc, h, one_mul]

lemma turn_step (ha : a * a = 1) (hb : b * b = 1) :
    b * c * (a * c) * (a * c) = turn a b c * (b * c) := by
  simp [turn, mul_assoc, cancel2 hb]

lemma turn_steps (ha : a * a = 1) (hb : b * b = 1) (i : ℕ) :
    b * c * (a * c) ^ (2 * i) = turn a b c ^ i * (b * c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc b * c * (a * c) ^ (2 * (i + 1))
        = b * c * (a * c) ^ (2 * i) * ((a * c) * (a * c)) := by
          rw [mul_add, pow_add, mul_one, pow_two (a * c), ← mul_assoc (b * c)]
      _ = turn a b c ^ i * (b * c * (a * c) * (a * c)) := by rw [ih]; simp only [mul_assoc]
      _ = _ := by rw [turn_step ha hb, pow_succ, mul_assoc]

lemma ring_prod (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (h3 : (a * b) ^ 3 = 1) {L : ℕ}
    (hL : 0 < L) (hr : turn a b c ^ L = 1) : (ring a b c L).prod = b * a * c * a * b * c := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [ring, List.prod_append, List.prod_append, List.prod_flatten, List.map_replicate,
    List.prod_replicate, half_prod ha hb h3, half_prod ha hb h3]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [← mul_assoc, show 2 * (k + 1) - 2 = 2 * k by omega, turn_steps ha hb]
  have e : b * c * (b * c) = turn a b c * (b * a * c * a * b * c) := by
    simp [turn, mul_assoc, cancel2 ha, cancel2 hb, cancel2 hc]
  rw [mul_assoc, e, ← mul_assoc, ← pow_succ, hr, one_mul]

/-- The hexagons of `u r^i` and `u r^i (b c b)` are all met. -/
lemma ring_covers (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) {L : ℕ}
    (u : G) {i : ℕ} (hi : i < L) {s : G} (hs : s ∈ closure {a, b}) :
    u * turn a b c ^ i * s ∈ visits u (ring a b c L) ∧
    u * turn a b c ^ i * (b * c * b) * s ∈ visits u (ring a b c L) := by
  have ma : a ∈ closure ({a, b} : Set G) := subset_closure (by simp)
  have mb : b ∈ closure ({a, b} : Set G) := subset_closure (by simp)
  have p : ∀ t, (half a b c t).prod = (if t then a else b) * c := half_prod ha hb h3
  have mid : ∀ k < 2 * L - 2, ∀ s ∈ closure ({a, b} : Set G),
      u * (b * c) * (a * c) ^ k * s ∈ visits u (ring a b c L) := by
    intro k hk s hs
    rw [ring, visits_append, visits_append, p]
    right; left
    refine visits_replicate hk ?_
    rw [p]
    exact half_covers ha hb h3 true _ hs
  constructor
  · rcases i with _ | i
    · rw [ring, visits_append]; left
      simpa using half_covers ha hb h3 false u hs
    · have := mid (2 * i + 1) (by omega) (a * (b * s)) (mul_mem ma (mul_mem mb hs))
      convert this using 1
      rw [pow_succ (a * c), mul_assoc u (b * c), ← mul_assoc (b * c), turn_steps ha hb, pow_succ]
      simp [turn, mul_assoc, cancel2 hb]
  · have e : u * turn a b c ^ i * (b * c * b) * s = u * (b * c) * (a * c) ^ (2 * i) * (b * s) := by
      rw [mul_assoc u (b * c), turn_steps ha hb]; simp [mul_assoc]
    rw [e]
    by_cases h : 2 * i < 2 * L - 2
    · exact mid _ h _ (mul_mem mb hs)
    · have : 2 * i = 2 * L - 2 := by omega
      rw [this, ring, visits_append, visits_append, p]
      right; right
      have := half_covers (c := c) ha hb h3 false (u * (b * c) * (a * c) ^ (2 * L - 2))
        (mul_mem mb hs)
      simpa [List.prod_flatten, p] using this

end

end HexWords
