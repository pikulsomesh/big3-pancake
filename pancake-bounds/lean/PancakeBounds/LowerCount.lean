import PancakeBounds.LowerBlock

/-!
# Adding up the charges

Every flip makes one new contact, with two sides, and each side belongs to at most one block.
-/

namespace Pancake.Lower

/-- weight of two labels on top of each other -/
def pot (x y : ℕ) : ℕ := bif gd x y then own (ng x) + own y else 0
/-- weight of a word -/
def Q : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: t => pot x y + Q (y :: t)

theorem Q_append : ∀ {p q : List ℕ} {x y : ℕ}, p.getLast? = some x → q.head? = some y →
    Q (p ++ q) = Q p + Q q + pot x y
  | [a], b :: t, x, y, h1, h2 => by
    simp at h1 h2; subst h1 h2; simp [Q]; omega
  | a :: b :: t, q, x, y, h1, h2 => by
    have := Q_append (p := b :: t) (q := q) (x := x) (y := y) (by simpa using h1) h2
    simp only [List.cons_append, Q] at this ⊢
    omega
  | [], _, _, _, h1, _ => by simp at h1
  | [_], [], _, _, _, h2 => by simp at h2

theorem pot_symm : ∀ x ≤ 26, ∀ y ≤ 26, pot (ng y) (ng x) = pot x y := by decide +kernel

theorem Q_rw' : ∀ (p : List ℕ), (∀ x ∈ p, x ≤ 26) → Q (rw' p) = Q p
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    have ih := Q_rw' (b :: t) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [rw'_cons, Q_append (x := ng b) (y := ng a) (by rw [rw'_getLast?]; rfl) rfl, ih,
      pot_symm a (h a (by simp)) b (h b (by simp))]
    simp [Q]; omega

/-- weight of a stack for block `i` -/
def QS (i : ℕ) (s : List ℤ) : ℕ := Q (s.map (code (base i)))

/-- weight of the two sides of the new contact -/
def ins (i : ℕ) (t y : ℤ) : ℕ := own (code (base i) t) + own (code (base i) y)

theorem price_eq (x : ℕ) {t y : ℕ} (ht : t ≤ 26) (hy : y ≤ 26) :
    price t x y + pot (ng t) y = own t + own y + pot x y := by
  have k : ∀ t ≤ 26, ∀ y ≤ 26,
      (bif gd t y then 0 else own t + own y) + pot (ng t) y = own t + own y := by decide +kernel
  have := k t ht y hy
  unfold price
  change pot x y + _ + _ = _
  omega

theorem step_weight (i : ℕ) {p q : List ℤ} (hp : p ≠ []) (hq : q ≠ []) :
    pr i p q + QS i (rn p ++ q) = ins i (p.headD 0) (q.headD 0) + QS i (p ++ q) := by
  have ht : (p.map (code (base i))).head? = some (code (base i) (p.headD 0)) := by
    cases p <;> simp_all
  have hx : (p.map (code (base i))).getLast? = some (code (base i) (p.getLastD 0)) := by
    rw [List.getLast?_map, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hp]; rfl
  have hy : (q.map (code (base i))).head? = some (code (base i) (q.headD 0)) := by
    cases q <;> simp_all
  have hle : ∀ l : List ℤ, ∀ x ∈ l.map (code (base i)), x ≤ 26 := by
    intro l x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact code_lt
  have e := price_eq (code (base i) (p.getLastD 0)) (t := code (base i) (p.headD 0))
    (y := code (base i) (q.headD 0)) code_lt code_lt
  rw [QS, QS, List.map_append, List.map_append, codes_rn (base_pos i), Q_append hx hy,
    Q_append (by rw [rw'_getLast?, ht]; rfl) hy, Q_rw' _ (hle p)]
  unfold pr ins
  omega

theorem own_le (x : ℕ) : own x ≤ 1 := by
  unfold own; cases (Nat.beq x 0 || Nat.beq x 1 || Nat.beq x 26) <;> simp

theorem own_code {a z : ℤ} (h : own (code a z) ≠ 0) :
    (a + 2 ≤ z ∧ z ≤ a + 13) ∨ (-(a + 12) ≤ z ∧ z ≤ -(a + 1)) := by
  have h1 : code a z ≠ 0 := fun g => h (by rw [g]; rfl)
  have h2 : code a z ≠ 1 := fun g => h (by rw [g]; rfl)
  have h3 : code a z ≠ 26 := fun g => h (by rw [g]; rfl)
  unfold code at h1 h2 h3
  split_ifs at h1 h2 h3 <;> omega

/-- every side of a pancake belongs to at most one block -/
theorem own_sum (m : ℕ) (z : ℤ) : ∑ i ∈ Finset.range m, own (code (base i) z) ≤ 1 := by
  by_cases h : ∃ i ∈ Finset.range m, own (code (base i) z) ≠ 0
  · obtain ⟨i, hi, h⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact own_le _
    · intro j _ hj
      by_contra g
      have g1 := own_code h
      have g2 := own_code g
      unfold base at g1 g2
      omega
  · push Not at h
    rw [Finset.sum_eq_zero h]; omega

/-- **Adding up**: twice the number of flips is at least the weight gained plus all charges -/
theorem account (m : ℕ) {L : ℕ} {s t : List ℤ} {c : ℕ → ℕ} (h : Hist L s t c) :
    ∑ i ∈ Finset.range m, c i + ∑ i ∈ Finset.range m, QS i t
      ≤ 2 * L + ∑ i ∈ Finset.range m, QS i s := by
  induction h with
  | nil s => simp
  | @cons L t c p q hp hq h ih =>
    have e := Finset.sum_congr (rfl : Finset.range m = Finset.range m)
      (fun i _ => step_weight i hp hq)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e
    have h1 := own_sum m (p.headD 0)
    have h2 := own_sum m (q.headD 0)
    have h3 : ∑ i ∈ Finset.range m, ins i (p.headD 0) (q.headD 0) ≤ 2 := by
      unfold ins; rw [Finset.sum_add_distrib]; omega
    rw [Finset.sum_add_distrib]
    omega

end Pancake.Lower
