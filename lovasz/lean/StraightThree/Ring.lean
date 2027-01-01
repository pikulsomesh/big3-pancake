import StraightRot.CaseOne

/-! Rings of three hexagons if `|abac| = 3`, without overlap: what the relation of a ring says
(`STRAIGHT_THREE.md`, section 6). -/

namespace StraightThree

section
variable {H : Type*} [Group H] {a b c : H} (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1)
  (br : b * (a * b) = a * (b * a))
include a2 b2 c2 br

omit a2 b2 c2 br in
/-- If a power with exponent 9 and a power with exponent 12 or 15 are trivial, then so is the third power. -/
lemma cube_one {x : H} (h9 : x ^ 9 = 1) (h : x ^ 12 = 1 ∨ x ^ 15 = 1) : x ^ 3 = 1 := by
  rcases h with h | h
  · rwa [show 12 = 9 + 3 from rfl, pow_add, h9, one_mul] at h
  · have h1 : x ^ 30 = 1 := by rw [show 30 = 15 * 2 from rfl, pow_mul, h, one_pow]
    rwa [show 30 = 9 * 3 + 3 from rfl, pow_add, pow_mul, h9, one_pow, one_mul] at h1

/-- `a = c b c b c` and `(abac)³ = 1` give `a = b`. -/
lemma eq_of_word (s3 : (a * b * a * c) ^ 3 = 1) (h : a = c * (b * (c * (b * c)))) : a = b := by
  have bb : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, b2, one_mul]
  have cc : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, c2, one_mul]
  have e1 : a * b = (c * b) ^ 3 := by rw [h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (a * b) ^ 3 = 1 := by
    have : (a * b) ^ 3 = a * (b * (a * b)) * (a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, br]
    calc a * (a * (b * a)) * (a * b) = (a * a) * b * (a * a) * b := by simp only [mul_assoc]
      _ = 1 := by rw [a2, one_mul, mul_one, b2]
  have e3 : a * b * a * c = (c * b) ^ 5 := by
    rw [mul_assoc (a * b), e1, h]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2, mul_one]
  rw [e1, ← pow_mul] at e2
  rw [e3, ← pow_mul] at s3
  have e4 := cube_one e2 (Or.inr s3)
  rw [← e1] at e4
  calc a = a * b * b := by rw [mul_assoc, b2, mul_one]
    _ = b := by rw [e4, one_mul]

omit c2 in
/-- `b = c a c a c` and `(abac)³ = 1` give `a = b`. -/
lemma eq_of_word' (s3 : (a * b * a * c) ^ 3 = 1) (h : b = c * (a * (c * (a * c)))) : a = b := by
  have e1 : a * b = (a * c) ^ 3 := by rw [h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (a * b) ^ 3 = 1 := by
    have : (a * b) ^ 3 = a * (b * (a * b)) * (a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, br]
    calc a * (a * (b * a)) * (a * b) = (a * a) * b * (a * a) * b := by simp only [mul_assoc]
      _ = 1 := by rw [a2, one_mul, mul_one, b2]
  have e3 : a * b * a * c = (a * c) ^ 4 := by
    rw [mul_assoc (a * b), e1, ← pow_succ]
  rw [e1, ← pow_mul] at e2
  rw [e3, ← pow_mul] at s3
  have e4 := cube_one e2 (Or.inl s3)
  rw [← e1] at e4
  calc a = a * b * b := by rw [mul_assoc, b2, mul_one]
    _ = b := by rw [e4, one_mul]

set_option hygiene false in
/-- normal form of words -/
local macro "words" "at" h:ident : tactic => `(tactic|
  simp only [pow_zero, pow_one, one_mul, mul_one, mul_assoc, a2, b2, c2, aa, bb, cc, br, brr] at $h:ident)

set_option hygiene false in
/-- normal form of words -/
local macro "words" : tactic => `(tactic|
  simp only [pow_zero, pow_one, one_mul, mul_one, mul_assoc, a2, b2, c2, aa, bb, cc, br, brr])

set_option linter.unusedSimpArgs false in
/-- The relation of a ring, as words. In each case one of the four relations, or a word of `D` that is fixed by
conjugation with `a` or `b`. -/
lemma ring_words (s3 : (a * b * a * c) ^ 3 = 1) {i j : ℕ} (hi : i = 1 ∨ i = 2)
    (hj : j = 0 ∨ j = 1 ∨ j = 2) {y : H} (hy : y = a ∨ y = b)
    (h : a * (a * b * a * c) ^ i * y = (a * b * a * c) ^ j * (a * b * a * (a * (a * b * a * c) ^ i))) :
    (c * (a * c) = a * (c * a) ∨ c * (b * c) = b * (c * b) ∨ a * (c * (a * (c * a))) = b * (c * b) ∨
      b * (c * (b * (c * b))) = a * (c * a)) ∨ a * (c * a) = c ∨ b * (c * b) = c ∨
      a * (a * b * a * c) * a = a * b * a * c ∨ a * (a * b * a * c) * a = (a * b * a * c)⁻¹ ∨
      b * (a * b * a * c) * b = (a * b * a * c)⁻¹ ∨ a = b := by
  have aa : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, a2, one_mul]
  have bb : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, b2, one_mul]
  have cc : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, c2, one_mul]
  have brr : ∀ x, b * (a * (b * x)) = a * (b * (a * x)) := fun x => by
    have := congrArg (· * x) br
    simpa only [mul_assoc] using this
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  have si : (a * b * a * c)⁻¹ = c * (a * (b * a)) := by
    simp only [mul_inv_rev, ia, ib, ic, mul_assoc]
  have s2 : (a * b * a * c) ^ 2 = c * (a * (b * a)) := by
    rw [← si, eq_inv_iff_mul_eq_one, ← pow_succ, s3]
  -- `t c t = c t c`
  have h2 : c * (a * (b * (a * c))) = a * (b * (a * (c * (a * (b * a))))) := by
    have h3 : (a * b * a * c) * (a * b * a * c) = c * (a * (b * a)) := by rw [← pow_two, s2]
    have h4 := congrArg (· * c) h3
    simp only [mul_assoc, c2, mul_one] at h4
    exact h4.symm
  have mul : ∀ {u v : H} (L R : H), u = v → L * u * R = L * v * R := fun L R h => by rw [h]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rcases hy with hy | hy <;>
    rw [hy] at h <;> clear hy <;> (try rw [s2] at h)
  · -- `i = 1, j = 0, y = a`
    have h1 := mul b 1 h
    words at h1
    exact Or.inr (Or.inl h1)
  · -- `i = 1, j = 0, y = b`
    have h1 := mul (c * b) (b * c) h
    words at h1
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    words
    rw [h1]; words
  · -- `i = 1, j = 1, y = a`
    have h1 := mul (c * a * b) 1 h
    words at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of_word a2 b2 c2 br s3 h1))))))
  · -- `i = 1, j = 1, y = b`
    have h1 := mul (a * b) c h
    words at h1
    exact Or.inl (Or.inr (Or.inl h1))
  · -- `i = 1, j = 2, y = a`
    have h1 := mul b (c * a) h
    words at h1
    exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
  · -- `i = 1, j = 2, y = b`: `(bc)³ = s⁻¹`, and so `b` inverts `s`
    have h1 : c * (a * (b * c)) = b * (c * (a * b)) := by
      have h1 := mul (b * c * a * b) (c * a * b * c) h
      words at h1
      exact h1
    have h3 : b * (c * (b * (c * (b * (a * (b * (a * (c * (a * (b * a)))))))))) = 1 := by
      calc _ = b * c * b * (c * (a * (b * c))) * (a * b * a) := by words
        _ = b * c * b * (b * (c * (a * b))) * (a * b * a) := by rw [h1]
        _ = 1 := by words
    have h4 : b * (c * (b * (c * (b * c)))) = c * (a * (b * a)) := by
      calc _ = b * c * b * c * b * (c * (a * (b * (a * c)))) * (c * a * b * a) := by words
        _ = b * (c * (b * (c * (b * (a * (b * (a * (c * (a * (b * a)))))))))) * (c * a * b * a) := by
          rw [h2]; simp only [mul_assoc]
        _ = _ := by rw [h3]; words
    have h5 : b * c * (c * (a * (b * a))) = c * (a * (b * a)) * (b * c) := by
      rw [← h4]; simp only [mul_assoc]
    have h6 := mul 1 (c * b) h5
    words at h6
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    rw [si]; words
    exact h6
  · -- `i = 2, j = 0, y = a`
    have h1 := mul (b * a) (a * b * a) h
    words at h1
    exact Or.inr (Or.inr (Or.inl h1))
  · -- `i = 2, j = 0, y = b`
    have h1 := mul a (a * b * a) h
    words at h1
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    words
    rw [h1]; words
  · -- `i = 2, j = 1, y = a`
    have h1 := mul (b * a) (a * b * a * (c * b)) h
    words at h1
    exact Or.inl (Or.inr (Or.inr (Or.inr h1)))
  · -- `i = 2, j = 1, y = b`: `(ac)³ = s⁻¹`, and so `a` inverts `s`
    have h0 := mul (a * b * a) (a * b * a) h
    words at h0
    have h1 : c * (b * (a * c)) = a * (c * (b * a)) := by
      have h1 := mul (a * c * b * a) (c * b * a * c) h0
      words at h1
      exact h1
    have h3 : a * (c * (a * (c * (a * (a * (b * (a * (c * (a * (b * a)))))))))) = 1 := by
      calc _ = a * c * a * (c * (b * (a * c))) * (a * b * a) := by words
        _ = a * c * a * (a * (c * (b * a))) * (a * b * a) := by rw [h1]
        _ = 1 := by words
    have h4 : a * (c * (a * (c * (a * c)))) = c * (a * (b * a)) := by
      calc _ = a * c * a * c * a * (c * (a * (b * (a * c)))) * (c * a * b * a) := by words
        _ = a * (c * (a * (c * (a * (a * (b * (a * (c * (a * (b * a)))))))))) * (c * a * b * a) := by
          rw [h2]; simp only [mul_assoc]
        _ = _ := by rw [h3]; words
    have h5 : a * c * (c * (a * (b * a))) = c * (a * (b * a)) * (a * c) := by
      rw [← h4]; simp only [mul_assoc]
    have h6 := mul 1 (c * a) h5
    words at h6
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [si]; words
    exact h6
  · -- `i = 2, j = 2, y = a`
    have h1 := mul (c * a) (a * b * a) h
    words at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of_word' a2 b2 br s3 h1))))))
  · -- `i = 2, j = 2, y = b`
    have h1 := mul 1 (a * b * a) h
    words at h1
    exact Or.inl (Or.inl h1.symm)

end

end StraightThree
