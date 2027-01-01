import OrderFive.Finite

/-! Closed words `a y₁ a y₂ … a yᵣ` with `yᵢ` in the dihedral group `⟨b, c⟩` of order 2m, m = 5 or 9: arithmetic with the numbers
of the elements, removal of `y = 1` and `y = b`, rotation and inversion. -/

namespace OrderFiveNine

universe u

open OrderSix PathTheorem HardCase

/-- product and inverse of the elements number `x`, `y` of `⟨b, c⟩` -/
def mulD (m x y : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (Nat.mod (Nat.add (Nat.div x 2) (bif Nat.beq (Nat.mod x 2) 0 then Nat.div y 2 else Nat.sub m (Nat.div y 2))) m))
    (Nat.mod (Nat.add x y) 2)
def invD (m x : ℕ) : ℕ := bif Nat.beq (Nat.mod x 2) 0 then Nat.mul 2 (Nat.mod (Nat.sub m (Nat.div x 2)) m) else x

/-- the word `a y₁ a y₂ …` -/
def cyc (l : List ℕ) : List ℕ := l.flatMap fun y => 0 :: dw y

/-- multiply the last element by `z` -/
def lastMul (m z : ℕ) : List ℕ → List ℕ
  | [] => []
  | [y] => [mulD m y z]
  | y :: x :: l => y :: lastMul m z (x :: l)

/-- remove the elements 1 and `b`; the result `(false, [z])` stands for the relation `z = 1` -/
def red (m : ℕ) : ℕ → List ℕ → Bool × List ℕ
  | 0, l => (true, l)
  | n + 1, l => bif l.all fun y => Nat.blt 1 y then (true, l) else
    match l with
    | [] => (true, [])
    | y :: r => bif Nat.beq y 0 then
        match r with
        | [] => (true, l)
        | [z] => (false, [z])
        | z :: x :: r => red m n (lastMul m z (x :: r))
      else bif Nat.beq y 1 then
        match r with
        | [] => (true, l)
        | [z] => (true, [mulD m 1 (mulD m z 1)])
        | z :: x :: r => red m n (mulD m 1 z :: lastMul m 1 (x :: r))
      else red m n (r ++ [y])

def enc (l : List ℕ) : ℕ := l.foldl (fun n y => Nat.add (Nat.mul 32 n) y) 0

/-- the rotation with the smallest number, among `n` -/
def small : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, b => b
  | n + 1, [], b => b
  | n + 1, y :: r, b => small n (r ++ [y]) (bif Nat.blt (enc (y :: r)) (enc b) then y :: r else b)
/-- the smallest rotation of the word or its inverse -/
def canon (m : ℕ) (l : List ℕ) : List ℕ := small l.length (l.reverse.map (invD m)) (small l.length l l)

/-- The groups that are considered here: `|ac|` and `|bc|` are 5 and 9, in some order, and `⟨a, c⟩ ∩ b⟨a, c⟩b = 1` as well. -/
structure OkS {G : Type u} [Group G] (a b c : G) (n m : ℕ) : Prop extends Ok a b c n m where
  nm : n = 5 ∧ m = 9 ∨ n = 9 ∧ m = 5
  free2 : ∀ x ∈ Subgroup.closure {a, c}, b * x * b ∈ Subgroup.closure {a, c} → x = 1

section group
variable {G : Type u} [Group G] {a b c : G} {n m : ℕ} (O : OkS a b c n m)
include O

lemma OkS.h57 : m = 5 ∨ m = 9 := by rcases O.nm with h | h <;> simp [h.2]
lemma OkS.l57 : n = 5 ∨ n = 9 := by rcases O.nm with h | h <;> simp [h.1]
omit O in
lemma nm_swap (h : n = 5 ∧ m = 9 ∨ n = 9 ∧ m = 5) : m = 5 ∧ n = 9 ∨ m = 9 ∧ n = 5 := by
  rcases h with h | h <;> simp [h.1, h.2]
omit O in
lemma swap_invs (I : TheoremD.Invs a b c) : TheoremD.Invs b a c :=
  ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
omit O in
lemma swap_h3 (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1) : (b * a) ^ 3 = 1 := by
  have : (b * a) ^ 3 = ((a * b) ^ 3)⁻¹ := by
    rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
  rw [this, h3, inv_one]
/-- `a` and `b` can be exchanged -/
lemma OkS.swap : OkS b a c m n :=
  ⟨⟨swap_invs O.I, swap_h3 O.I O.h3, O.hm, O.hl, O.free2⟩, nm_swap O.nm, O.free⟩
lemma OkS.pos : 0 < m := by rcases O.h57 with h | h <;> omega

lemma rc : (b * c) ^ m = 1 := by rw [← O.hm]; exact pow_orderOf_eq_one _

lemma b_conj (n : ℕ) (hn : n ≤ m) : b * (b * c) ^ n = (b * c) ^ (m - n) * b := by
  have h : (b * c) ^ (m - n) = ((b * c) ^ n)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_add, Nat.sub_add_cancel hn, rc O]
  have h1 : ∀ n : ℕ, b * (b * c) ^ n * b = ((b * c) ^ n)⁻¹ := by
    intro n
    have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left O.I.b2
    have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left O.I.c2
    have h2 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by rw [mul_inv_rev, ib, ic, ← mul_assoc, O.I.b2, one_mul]
    calc b * (b * c) ^ n * b = b * (b * c) ^ n * b⁻¹ := by rw [ib]
      _ = (b * (b * c) * b⁻¹) ^ n := (conj_pow).symm
      _ = _ := by rw [h2, inv_pow]
  rw [h, ← h1 n, mul_assoc, mul_assoc, O.I.b2, mul_one]

lemma ev_mulD (x : ℕ) {y : ℕ} (hy : y < 2 * m) : ev a b c (dw (mulD m x y)) = ev a b c (dw x) * ev a b c (dw y) := by
  have hr : ∀ n, (b * c) ^ (n % m) = (b * c) ^ n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, rc O, one_pow, mul_one]
  have hm : ∀ k e : ℕ, e < 2 → (2 * k + e) / 2 = k ∧ (2 * k + e) % 2 = e := by omega
  simp only [ev_dw]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have e : mulD m x y = 2 * ((x / 2 + y / 2) % m) + y % 2 := by
      change 2 * ((x / 2 + bif Nat.beq (x % 2) 0 then _ else _) % m) + (x + y) % 2 = _
      rw [h]; change 2 * ((x / 2 + y / 2) % m) + (x + y) % 2 = _; omega
    rw [e, (hm _ _ (Nat.mod_lt _ two_pos)).1, (hm _ _ (Nat.mod_lt _ two_pos)).2, hr, h, pow_zero, mul_one,
      pow_add, mul_assoc]
  · have e : mulD m x y = 2 * ((x / 2 + (m - y / 2)) % m) + (1 + y % 2) % 2 := by
      change 2 * ((x / 2 + bif Nat.beq (x % 2) 0 then _ else _) % m) + (x + y) % 2 = _
      rw [h]; change 2 * ((x / 2 + (m - y / 2)) % m) + (x + y) % 2 = _; omega
    rw [e, (hm _ _ (Nat.mod_lt _ two_pos)).1, (hm _ _ (Nat.mod_lt _ two_pos)).2, hr, h, pow_one,
      pow_add, mul_assoc, mul_assoc, ← mul_assoc b, b_conj O _ (by omega), mul_assoc]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> rw [h']
    · simp
    · simp [O.I.b2]

omit O in
lemma ev_dw0 : ev a b c (dw 0) = 1 := by simp [ev_dw]
omit O in
lemma ev_dw1 : ev a b c (dw 1) = b := by simp [ev_dw]

lemma mulD_lt (x y : ℕ) : mulD m x y < 2 * m := by
  change 2 * (_ % m) + _ % 2 < 2 * m
  have := Nat.mod_lt (Nat.add (Nat.div x 2) (bif Nat.beq (Nat.mod x 2) 0 then Nat.div y 2 else Nat.sub m (Nat.div y 2))) O.pos
  omega

lemma invD_lt {x : ℕ} (hx : x < 2 * m) : invD m x < 2 * m := by
  rcases O.h57 with rfl | rfl <;> interval_cases x <;> decide

lemma ev_invD {x : ℕ} (hx : x < 2 * m) : ev a b c (dw (invD m x)) = (ev a b c (dw x))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ev_mulD O _ hx, ← ev_dw0 (a := a) (b := b) (c := c)]
  congr 2
  rcases O.h57 with rfl | rfl <;> interval_cases x <;> decide

omit O in
lemma cyc_cons (y : ℕ) (l : List ℕ) : ev a b c (cyc (y :: l)) = a * ev a b c (dw y) * ev a b c (cyc l) := by
  rw [cyc, List.flatMap_cons, List.cons_append, ev_cons, ev_append, let0, mul_assoc]; rfl
omit O in
@[simp] lemma cyc_nil : ev a b c (cyc []) = 1 := rfl
omit O in
lemma cyc_append (l l' : List ℕ) : ev a b c (cyc (l ++ l')) = ev a b c (cyc l) * ev a b c (cyc l') := by
  rw [cyc, List.flatMap_append, ev_append]; rfl

lemma ev_lastMul {z : ℕ} (hz : z < 2 * m) (y : ℕ) (l : List ℕ) :
    ev a b c (cyc (lastMul m z (y :: l))) = ev a b c (cyc (y :: l)) * ev a b c (dw z) := by
  induction l generalizing y with
  | nil => rw [lastMul, cyc_cons, cyc_cons, cyc_nil, ev_mulD O _ hz]; group
  | cons x l ih => rw [lastMul, cyc_cons, ih, cyc_cons y]; group

omit O in
lemma lastMul_lt {z : ℕ} (hO : OkS a b c n m) {l : List ℕ} (hl : ∀ y ∈ l, y < 2 * m) : ∀ y ∈ lastMul m z l, y < 2 * m := by
  induction l with
  | nil => simp [lastMul]
  | cons x l ih =>
    cases l with
    | nil => intro y hy; rw [lastMul, List.mem_singleton] at hy; rw [hy]; exact mulD_lt hO _ _
    | cons w l =>
      intro y hy
      rw [lastMul, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hl _ (by simp)
      · exact ih (fun y hy => hl y (by simp only [List.mem_cons] at hy ⊢; tauto)) y hy

/-- the statement of a reduced relation -/
def Val (a b c : G) (r : Bool × List ℕ) : Prop := if r.1 then ev a b c (cyc r.2) = 1 else ev a b c (dw (r.2.headD 0)) = 1

omit O in
lemma rot1 {y : ℕ} {r : List ℕ} (h : ev a b c (cyc (y :: r)) = 1) : ev a b c (cyc (r ++ [y])) = 1 := by
  rw [cyc_cons] at h
  rw [cyc_append, cyc_cons, cyc_nil, mul_one]
  exact mul_eq_one_comm.1 h

lemma red_spec (k : ℕ) : ∀ {l : List ℕ}, (∀ y ∈ l, y < 2 * m) → ev a b c (cyc l) = 1 →
    Val a b c (red m k l) ∧ ∀ y ∈ (red m k l).2, y < 2 * m := by
  have a2 := O.I.a2
  have b2 := O.I.b2
  have h3 : a * b * a = b * a * b := braid_of_pow O.I O.h3
  induction k with
  | zero => intro l hl h; exact ⟨h, hl⟩
  | succ k ih =>
    intro l hl h
    unfold red
    cases hs : l.all fun y => Nat.blt 1 y with
    | true => exact ⟨h, hl⟩
    | false =>
      rw [cond_false]
      cases l with
      | nil => exact ⟨h, hl⟩
      | cons y r =>
        simp only
        cases h0 : Nat.beq y 0 with
        | true =>
          rw [_root_.cond_true]
          obtain rfl := Nat.eq_of_beq_eq_true h0
          rw [cyc_cons, ev_dw0, mul_one] at h
          cases r with
          | nil => exact ⟨by simpa [Val, cyc_cons, ev_dw0] using h, hl⟩
          | cons z r =>
            rw [cyc_cons, ← mul_assoc, ← mul_assoc, a2, one_mul] at h
            have hz := hl z (by simp)
            cases r with
            | nil => exact ⟨by simpa [Val] using h, by simpa using hz⟩
            | cons x r =>
              refine ih (lastMul_lt O fun y hy => hl y (by simp only [List.mem_cons] at hy ⊢; tauto)) ?_
              rw [ev_lastMul O hz]; exact mul_eq_one_comm.1 h
        | false =>
          rw [cond_false]
          cases h1 : Nat.beq y 1 with
          | true =>
            rw [_root_.cond_true]
            obtain rfl := Nat.eq_of_beq_eq_true h1
            rw [cyc_cons, ev_dw1] at h
            cases r with
            | nil => exact ⟨by simpa [Val, cyc_cons, ev_dw1] using h, hl⟩
            | cons z r =>
              rw [cyc_cons, ← mul_assoc, ← mul_assoc, h3] at h
              have hz := hl z (by simp)
              have h5 : ev a b c (dw 1) = b := ev_dw1
              cases r with
              | nil =>
                refine ⟨?_, by simpa using mulD_lt O _ _⟩
                simp only [Val, if_true, cyc_cons, cyc_nil, mul_one]
                rw [ev_mulD O _ (mulD_lt O _ _), ev_mulD O _ (by have := O.pos; omega), h5]
                rw [cyc_nil, mul_one] at h
                have h6 : b * (b * a * b * ev a b c (dw z)) * b = 1 := by rw [h, mul_one, b2]
                rw [← h6]; simp only [← mul_assoc, b2, one_mul]
              | cons x r =>
                refine ih ?_ ?_
                · intro y hy
                  rcases List.mem_cons.1 hy with rfl | hy
                  · exact mulD_lt O _ _
                  · exact lastMul_lt O (fun y hy => hl y (by simp only [List.mem_cons] at hy ⊢; tauto)) y hy
                · rw [cyc_cons, ev_lastMul O (by have := O.pos; omega), ev_mulD O _ hz, h5]
                  have h6 : b * (b * a * b * ev a b c (dw z) * ev a b c (cyc (x :: r))) * b = 1 := by rw [h, mul_one, b2]
                  rw [← h6]; simp only [← mul_assoc, b2, one_mul]
          | false =>
            rw [cond_false]
            refine ih (fun z hz => hl z ?_) (rot1 h)
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
            tauto

omit O in
lemma small_spec {P : List ℕ → Prop} (hP : ∀ y r, P (y :: r) → P (r ++ [y])) (n : ℕ) :
    ∀ {l b}, P l → P b → P (small n l b) := by
  induction n with
  | zero => intro l b _ h; exact h
  | succ n ih =>
    intro l b h h'
    cases l with
    | nil => exact h'
    | cons y r =>
      rw [small]
      refine ih (hP y r h) ?_
      cases Nat.blt (enc (y :: r)) (enc b)
      exacts [h', h]

lemma ev_inverse {l : List ℕ} (hl : ∀ y ∈ l, y < 2 * m) : a * ev a b c (cyc (l.reverse.map (invD m))) * a = (ev a b c (cyc l))⁻¹ := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left O.I.a2
  induction l with
  | nil => simp [O.I.a2]
  | cons y l ih =>
    have := ih fun y hy => hl y (by simp [hy])
    rw [List.reverse_cons, List.map_append, cyc_append, cyc_cons, mul_inv_rev, ← this, List.map_singleton, cyc_cons,
      cyc_nil, mul_one, ev_invD O (hl y (by simp)), mul_inv_rev, ia]
    simp only [mul_assoc]

lemma canon_spec {l : List ℕ} (hl : ∀ y ∈ l, y < 2 * m) (h : ev a b c (cyc l) = 1) : ev a b c (cyc (canon m l)) = 1 := by
  have h1 : ev a b c (cyc (l.reverse.map (invD m))) = 1 := by
    have h2 := ev_inverse O hl
    rw [h, inv_one] at h2
    have h3 : a * (a * ev a b c (cyc (l.reverse.map (invD m))) * a) * a = 1 := by rw [h2, mul_one, O.I.a2]
    rw [← h3]; simp only [← mul_assoc, O.I.a2, one_mul]; rw [mul_assoc, O.I.a2, mul_one]
  have hP : ∀ y r, ev a b c (cyc (y :: r)) = 1 → ev a b c (cyc (r ++ [y])) = 1 := fun _ _ => rot1
  exact small_spec (P := fun l => ev a b c (cyc l) = 1) hP _ h1 (small_spec (P := fun l => ev a b c (cyc l) = 1) hP _ h h)

end group

end OrderFiveNine
