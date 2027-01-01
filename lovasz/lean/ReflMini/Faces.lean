import PathTheorem.NonBipartite

/-! A Hamilton cycle from a table, for a word `W` of any length `n` whose beginnings run once through the classes of a
cyclic normal subgroup. The table also holds elements `w^i z^j` of the subgroup. Each entry is found from earlier ones
by going around a relator; the order and the relators are part of the table, and everything is checked by evaluation in
the kernel. The tables are stored in the digits of numbers.
The letters are `0, 1, 2` for `a, b, c`, and `3` for a reflection that is only used in the tables. -/

namespace ReflMini

open TheoremD (fac Valid Invs)

universe u

/-- Words in the four letters. -/
abbrev Word := List (Fin 4)

/-- The value of a word. -/
def ev {M : Type u} [Monoid M] (x : Fin 4 → M) (w : Word) : M := (w.map x).prod

section
variable {M : Type u} [Monoid M] (x : Fin 4 → M)
@[simp] lemma ev_nil : ev x [] = 1 := rfl
@[simp] lemma ev_append (v w : Word) : ev x (v ++ w) = ev x v * ev x w := by simp [ev]
@[simp] lemma ev_cons (s : Fin 4) (w : Word) : ev x (s :: w) = x s * ev x w := by simp [ev]
end

/-- digit number `i` of `M`, each digit has `d` bits -/
def dig (d M i : ℕ) : ℕ := (M >>> (d * i)) % 2 ^ d

/-- a check for all numbers below `n` -/
def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allB f n

lemma getD_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

lemma allB_spec {f : ℕ → Bool} {n : ℕ} (h : allB f n = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | rfl
    · exact ih h.2 k h1
    · exact h.1

/-- The tables. `P` holds a word for each class, `T` holds the classes, `A`, `B` the exponents (with 2048 added), `R` the order, `J` the reasons, `C` the letters that
the cycle does not use. -/
structure Dat where
  n : ℕ
  W : Word
  P : List Word
  T : ℕ
  A : ℕ
  B : ℕ
  R : ℕ
  J : ℕ
  C : ℕ
  rel : List (Word × ℤ × ℤ)

namespace Dat
variable (D : Dat)

def p (k : ℕ) : Word := D.P.getD k []
def t (k : ℕ) (s : Fin 4) : ℕ := dig 10 D.T (4 * k + s)
def va (k : ℕ) (s : Fin 4) : ℤ := (dig 12 D.A (4 * k + s) : ℤ) - 2048
def vb (k : ℕ) (s : Fin 4) : ℤ := (dig 12 D.B (4 * k + s) : ℤ) - 2048
def rk (k : ℕ) (s : Fin 4) : ℕ := dig 12 D.R (4 * k + s)
def why (k : ℕ) (s : Fin 4) : ℕ := dig 12 D.J (4 * k + s)

def col (k : ℕ) : Fin 4 := match dig 2 D.C k with
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- Walk through the table, with the sum of the exponents; only entries before `r` are used. -/
def go (r : ℕ) : Word → ℕ → ℤ → ℤ → Option (ℕ × ℤ × ℤ)
  | [], k, x, y => some (k, x, y)
  | s :: w, k, x, y => if k < D.n ∧ D.rk k s < r then go r w (D.t k s) (x + D.va k s) (y + D.vb k s) else none

/-- the sign of a word of length `k` -/
def sg (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

/-- The entry that comes from going around relator `i`, without its letter number `j`. -/
def around (r k i j : ℕ) (s : Fin 4) : Option (ℕ × ℤ × ℤ) :=
  match D.rel[i]? with
  | none => none
  | some q => if j < q.1.length ∧ q.1.getD j 0 = s then
      D.go r ((q.1.take j).reverse ++ (q.1.drop (j + 1)).reverse) k (sg (k + j) * q.2.1) (sg (k + j) * q.2.2) else none

def okEdge (k : ℕ) (s : Fin 4) : Bool :=
  match D.why k s with
  | 0 => decide (D.p (D.t k s) = D.p k ++ [s] ∧ D.va k s = 0 ∧ D.vb k s = 0)
  | 1 => decide (D.t k s < D.n ∧ D.rk (D.t k s) s < D.rk k s ∧ D.t (D.t k s) s = k ∧
      D.va k s = -D.va (D.t k s) s ∧ D.vb k s = -D.vb (D.t k s) s)
  | j + 2 => decide (D.around (D.rk k s) k (j / 64) (j % 64) s = some (D.t k s, D.va k s, D.vb k s))

/-- All entries are right. -/
def good : Bool := allB (fun k => D.okEdge k 0 && D.okEdge k 1 && D.okEdge k 2 && D.okEdge k 3) D.n

/-- The tables are in the range, and the word is a cycle. -/
def shape : Bool := decide (D.W.length = D.n ∧ 0 < D.n ∧ D.n % 2 = 0 ∧ D.p 0 = []) && allB (fun k =>
  decide (D.t k 0 < D.n ∧ D.t k 1 < D.n ∧ D.t k 2 < D.n ∧ D.t k 3 < D.n) &&
  decide (D.t (D.t k 0) 0 = k ∧ D.t (D.t k 1) 1 = k ∧ D.t (D.t k 2) 2 = k ∧ D.t (D.t k 3) 3 = k) &&
  decide ((D.p k).length % 2 = k % 2 ∧ D.W.getD k 0 ≠ 3 ∧ D.col k ≠ 3 ∧ D.t k (D.W.getD k 0) = (k + 1) % D.n ∧ D.col k ≠ D.W.getD k 0 ∧ D.col (D.t k (D.col k)) = D.col k)) D.n

def wk (k : ℕ) (w : Word) : ℕ := w.foldl D.t k

/-- No class but the first is trivial: `L` gives for each class a word and an element that is known to be not trivial. -/
def free (ys : List Word) (L : ℕ) : Bool := allB (fun k => k = 0 || k % 2 = 1 ||
  (decide (dig 12 L (2 * k) < D.n ∧ dig 12 L (2 * k + 1) < ys.length) &&
  decide (D.wk k (D.W.take (dig 12 L (2 * k))) = D.wk (dig 12 L (2 * k)) (ys.getD (dig 12 L (2 * k + 1)) [])))) D.n

variable {G : Type u} [Group G] {x : Fin 4 → G} {w z : G} {D : Dat}

/-- What is used of the group. -/
structure Rules (D : Dat) (x : Fin 4 → G) (w z : G) : Prop where
  sq : ∀ s, x s * x s = 1
  com : Commute w z
  xw : ∀ s, x s * w = w⁻¹ * x s
  xz : ∀ s, x s * z = z⁻¹ * x s
  rel : ∀ q ∈ D.rel, ev x q.1 = w ^ q.2.1 * z ^ q.2.2

section
variable (H : Rules D x w z)
include H

lemma mulv (i j i' j' : ℤ) : w ^ i * z ^ j * (w ^ i' * z ^ j') = w ^ (i + i') * z ^ (j + j') := by
  rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (z ^ j), ((H.com.zpow_zpow i' j).eq).symm]
  simp only [mul_assoc]

lemma xpow (s : Fin 4) (i j : ℤ) : x s * (w ^ i * z ^ j) = w ^ (-i) * z ^ (-j) * x s := by
  have h1 : ∀ (y : G), x s * y = y⁻¹ * x s → ∀ i : ℤ, x s * y ^ i = y ^ (-i) * x s := fun y hy i => by
    have h : SemiconjBy (x s) y y⁻¹ := hy
    have := h.zpow_right i
    rw [inv_zpow, ← zpow_neg] at this; exact this
  rw [← mul_assoc, h1 w (H.xw s), mul_assoc, h1 z (H.xz s), mul_assoc]

lemma evpow (v : Word) (i j : ℤ) : ev x v * (w ^ i * z ^ j) = w ^ (sg v.length * i) * z ^ (sg v.length * j) * ev x v := by
  induction v with
  | nil => simp [sg]
  | cons s v ih =>
    rw [ev_cons, mul_assoc, ih, ← mul_assoc, xpow H, List.length_cons, mul_assoc]
    have : sg (v.length + 1) = - sg v.length := by unfold sg; split_ifs <;> first | rfl | omega
    rw [this, neg_mul, neg_mul]

lemma ev_rev (v : Word) : ev x v.reverse * ev x v = 1 := by
  induction v with
  | nil => simp
  | cons s v ih =>
    rw [List.reverse_cons, ev_append, ev_cons, ev_cons, ev_nil, mul_one, mul_assoc, ← mul_assoc (x s), H.sq, one_mul, ih]

omit H in
/-- the claim of an entry -/
def Cl (D : Dat) (x : Fin 4 → G) (w z : G) (k : ℕ) (s : Fin 4) : Prop :=
  ev x (D.p k) * x s = w ^ D.va k s * z ^ D.vb k s * ev x (D.p (D.t k s))

lemma go_spec {r : ℕ} (hr : ∀ k s, k < D.n → D.rk k s < r → Cl D x w z k s) (v : Word) (k : ℕ) (i j : ℤ) {k' : ℕ}
    {i' j' : ℤ} (h : D.go r v k i j = some (k', i', j')) :
    w ^ i * z ^ j * (ev x (D.p k) * ev x v) = w ^ i' * z ^ j' * ev x (D.p k') := by
  induction v generalizing k i j with
  | nil => simp only [go, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
  | cons s v ih =>
    rw [go] at h
    split_ifs at h with h1
    rw [← ih _ _ _ h, ev_cons, ← mul_assoc (ev x _), hr k s h1.1 h1.2, ← mulv H]
    simp only [mul_assoc]

lemma around_spec {r k i j : ℕ} {s : Fin 4} (hk : (D.p k).length % 2 = k % 2) (hr : ∀ k s, k < D.n → D.rk k s < r → Cl D x w z k s)
    {k' : ℕ} {i' j' : ℤ} (h : D.around r k i j s = some (k', i', j')) :
    ev x (D.p k) * x s = w ^ i' * z ^ j' * ev x (D.p k') := by
  unfold around at h
  split at h
  · exact absurd h (by simp)
  next q hq =>
    split_ifs at h with h1
    have h2 := go_spec H hr _ _ _ _ h
    rw [← h2, ev_append]
    obtain ⟨h3, h4⟩ := h1
    have h5 := H.rel q (List.mem_of_getElem? hq)
    have h6 : q.1 = q.1.take j ++ s :: q.1.drop (j + 1) := by
      rw [← h4, getD_lt _ _ h3, ← List.drop_eq_getElem_cons h3, List.take_append_drop]
    have h7 : x s = ev x (q.1.take j).reverse * ev x q.1 * ev x (q.1.drop (j + 1)).reverse := by
      have e1 := ev_rev H (q.1.take j)
      have e2 := ev_rev H (q.1.drop (j + 1)).reverse
      rw [List.reverse_reverse] at e2
      conv_rhs => rw [h6]
      rw [ev_append, ev_cons]
      rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, min_self]
      have e3 : (q.1.take j ++ s :: q.1.drop (j + 1)).drop (j + 1) = q.1.drop (j + 1) := by rw [← h6]
      rw [e3]
      rw [show ev x (q.1.take j).reverse * (ev x (q.1.take j) * (x s * ev x (q.1.drop (j + 1)))) *
          ev x (q.1.drop (j + 1)).reverse = (ev x (q.1.take j).reverse * ev x (q.1.take j)) * x s *
          (ev x (q.1.drop (j + 1)) * ev x (q.1.drop (j + 1)).reverse) by simp only [mul_assoc], e1, e2, one_mul, mul_one]
    have h8 : sg (k + j) = sg k * sg j := by
      unfold sg; split_ifs <;> first | rfl | omega
    have l1 : (q.1.take j).reverse.length = j := by rw [List.length_reverse, List.length_take]; omega
    have l2 : sg (D.p k).length = sg k := by unfold sg; rw [hk]
    have h9 := evpow H (q.1.take j).reverse q.2.1 q.2.2
    have h10 := evpow H (D.p k) (sg j * q.2.1) (sg j * q.2.2)
    rw [l1] at h9; rw [l2] at h10
    conv_lhs => rw [h7, h5, h9]
    rw [h8, mul_assoc (sg k), mul_assoc (sg k), ← mul_assoc (w ^ _ * z ^ _), ← h10]
    simp only [mul_assoc]

/-- **All entries are right.** -/
lemma good_spec (hg : D.good = true) (hW : ∀ k < D.n, (D.p k).length % 2 = k % 2) : ∀ k s, k < D.n → Cl D x w z k s := by
  have h0 : ∀ k s, k < D.n → D.okEdge k s = true := fun k s hk => by
    have := allB_spec hg k hk
    simp only [Bool.and_eq_true] at this
    fin_cases s
    exacts [this.1.1.1, this.1.1.2, this.1.2, this.2]
  have key : ∀ r k s, k < D.n → D.rk k s < r → Cl D x w z k s := by
    intro r
    induction r with
    | zero => intro k s _ h; omega
    | succ r ih =>
      intro k s hk hr
      have h1 := h0 k s hk
      have ih' : ∀ k' s', k' < D.n → D.rk k' s' < D.rk k s → Cl D x w z k' s' := fun k' s' h h' => ih k' s' h (by omega)
      unfold okEdge at h1
      split at h1
      · obtain ⟨a1, a2, a3⟩ := of_decide_eq_true h1
        rw [Cl, a1, a2, a3, zpow_zero, zpow_zero, one_mul, one_mul, ev_append]
        simp
      · obtain ⟨a1, a2, a3, a4, a5⟩ := of_decide_eq_true h1
        have h2 := ih' _ s a1 a2
        unfold Cl at h2 ⊢
        rw [a3] at h2
        have h3 : ev x (D.p (D.t k s)) = w ^ D.va (D.t k s) s * z ^ D.vb (D.t k s) s * (ev x (D.p k) * x s) := by
          rw [← mul_assoc, ← h2, mul_assoc, H.sq, mul_one]
        rw [h3, ← mul_assoc, mulv H, a4, a5]; simp
      · exact around_spec H (hW k hk) ih' (of_decide_eq_true h1)
  exact fun k s hk => key _ k s hk (Nat.lt_succ_self _)

end

lemma wk_lt (ht : ∀ k < D.n, ∀ s, D.t k s < D.n) (v : Word) {k : ℕ} (hk : k < D.n) : D.wk k v < D.n := by
  induction v generalizing k with
  | nil => exact hk
  | cons s v ih => exact ih (ht k hk s)

section Main
variable {N : Subgroup G}

lemma wk_spec [N.Normal] {q : ℕ → G} (ht : ∀ k < D.n, ∀ s, D.t k s < D.n)
    (hm : ∀ k < D.n, ∀ s, ((q k * x s : G) : G ⧸ N) = (q (D.t k s) : G)) (v : Word) {k : ℕ}
    (hk : k < D.n) : ((q k * ev x v : G) : G ⧸ N) = (q (D.wk k v) : G) := by
  induction v generalizing k with
  | nil => simp [wk]
  | cons s v ih =>
    rw [ev_cons, ← mul_assoc, QuotientGroup.mk_mul, hm k hk, ← QuotientGroup.mk_mul, ih (ht k hk s)]; rfl

/-- **The Hamilton cycle from a table.** -/
theorem hamilton [Fintype G] [DecidableEq G] [N.Normal] (H : Rules D x w z) (hg : D.good = true) (hs : D.shape = true)
    {ys : List Word} {L : ℕ} (hf : D.free ys L = true) (I : Invs (x 0) (x 1) (x 2))
    (hgen : Subgroup.closure {x 0, x 1, x 2} = ⊤) {χ : G →* ℤˣ} (hχ : ∀ s, χ (x s) = -1) (hχN : N ≤ χ.ker)
    (hw : w ∈ N) (hz : z ∈ N) (hy : ∀ y ∈ ys, ev x y ∉ N)
    {i₀ j₀ : ℤ}
    (hgo : D.go 4096 D.W 0 0 0 = some (0, i₀, j₀)) (hN : N = Subgroup.zpowers (w ^ i₀ * z ^ j₀)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({x 0, x 1, x 2} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
  unfold shape at hs
  rw [Bool.and_eq_true] at hs
  obtain ⟨len, hn0, hn2, hp0⟩ := of_decide_eq_true hs.1
  have hs2 := allB_spec hs.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2
  have hlt : ∀ k < D.n, ∀ s, D.t k s < D.n := fun k hk s => by
    have := (hs2 k hk).1.1
    fin_cases s; exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
  have hback : ∀ k < D.n, ∀ s, D.t (D.t k s) s = k := fun k hk s => by
    have := (hs2 k hk).1.2
    fin_cases s; exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
  have hnext : ∀ k < D.n, D.t k (D.W.getD k 0) = (k + 1) % D.n := fun k hk => (hs2 k hk).2.2.2.2.1
  have hcol1 : ∀ k < D.n, D.col k ≠ D.W.getD k 0 := fun k hk => (hs2 k hk).2.2.2.2.2.1
  have hcol2 : ∀ k < D.n, D.col (D.t k (D.col k)) = D.col k := fun k hk => (hs2 k hk).2.2.2.2.2.2
  have hW3 : ∀ k < D.n, D.W.getD k 0 ≠ 3 := fun k hk => (hs2 k hk).2.2.1
  have hc3 : ∀ k < D.n, D.col k ≠ 3 := fun k hk => (hs2 k hk).2.2.2.1
  have hrev : ∀ (v : Word), ∀ k < D.n, D.wk (D.wk k v) v.reverse = k := by
    intro v
    induction v with
    | nil => intro k _; rfl
    | cons s v ih =>
      intro k hk
      have h1 := ih (D.t k s) (hlt k hk s)
      rw [List.reverse_cons]
      change List.foldl D.t _ _ = k
      rw [List.foldl_append]
      change D.t (D.wk (D.wk (D.t k s) v) v.reverse) s = k
      rw [h1, hback k hk]
  have hwk0 : ∀ k ≤ D.n, k < D.n → D.wk 0 (D.W.take k) = k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro h1 h2
      have hk' : k < D.W.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk']
      change List.foldl D.t 0 _ = _
      rw [List.foldl_append]
      change D.t (D.wk 0 (D.W.take k)) _ = _
      rw [ih (by omega) (by omega)]
      have := hnext k (by omega)
      rw [getD_lt _ _ hk', Nat.mod_eq_of_lt h2] at this
      exact this
  have hcl := good_spec H hg fun k hk => (hs2 k hk).2.1
  have hvN : ∀ i j : ℤ, w ^ i * z ^ j ∈ N := fun i j => N.mul_mem (N.zpow_mem hw i) (N.zpow_mem hz j)
  have hpre : ∀ k < D.n, ((ev x (D.W.take k) : G) : G ⧸ N) = (ev x (D.p k) : G) := fun k hk => by
    have h1 := wk_spec (N := N) (x := x) (q := fun k => ev x (D.p k)) hlt (fun k hk s => by
      rw [hcl k s hk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (hvN _ _), one_mul]) (D.W.take k) hn0
    simp only [hp0, ev_nil, one_mul] at h1
    rw [h1, hwk0 k hk.le hk]
  have hmul : ∀ k < D.n, ∀ s, ((ev x (D.W.take k) * x s : G) : G ⧸ N) = (ev x (D.W.take (D.t k s)) : G) := fun k hk s => by
    rw [QuotientGroup.mk_mul, hpre k hk, hpre _ (hlt k hk s), ← QuotientGroup.mk_mul,
      hcl k s hk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (hvN _ _), one_mul]
  have hWN : N = Subgroup.zpowers (ev x D.W) := by
    have h1 := go_spec H (fun k s hk _ => hcl k s hk) _ _ _ _ hgo
    rw [hp0, ev_nil, one_mul, mul_one, zpow_zero, zpow_zero, one_mul, one_mul] at h1
    rw [hN, h1]
  -- the classes are different
  have hwalk := fun (v : Word) {k : ℕ} (hk : k < D.n) =>
    wk_spec (N := N) (x := x) (q := fun k => ev x (D.W.take k)) hlt hmul v hk
  have hone : ∀ k < D.n, ((ev x (D.W.take k) : G) : G ⧸ N) = (1 : G) → k = 0 := by
    intro k hk h1
    have h2 := allB_spec hf k hk
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h2
    rcases h2 with (h2 | h2) | ⟨⟨h2, h3⟩, h4⟩
    · exact h2
    · exfalso
      have h3 : χ (ev x (D.W.take k)) = 1 := by
        have h4 := (QuotientGroup.eq.1 h1)
        have h5 := hχN h4
        rw [MonoidHom.mem_ker, mul_one, map_inv, inv_eq_one] at h5; exact h5
      have h4 : ∀ v : Word, χ (ev x v) = (-1) ^ v.length := fun v => by
        induction v with
        | nil => simp
        | cons s v ih => rw [ev_cons, map_mul, ih, hχ, List.length_cons, pow_succ, mul_comm]
      rw [h4, List.length_take, len, min_eq_left hk.le, Odd.neg_one_pow (Nat.odd_iff.2 h2)] at h3
      exact absurd h3 (by decide)
    · exfalso
      set j := dig 12 L (2 * k)
      set y := ys.getD (dig 12 L (2 * k + 1)) [] with hyd
      have h5 := hwalk (D.W.take j) hk
      have h6 := hwalk y h2
      rw [h4, ← h6, QuotientGroup.mk_mul, h1, ← QuotientGroup.mk_mul, one_mul] at h5
      have h7 := QuotientGroup.eq.1 h5
      rw [inv_mul_cancel_left] at h7
      refine hy y ?_ h7
      rw [hyd, getD_lt _ _ h3]; exact List.getElem_mem _
  have hinj : ∀ k < D.n, ∀ j < D.n, ((ev x (D.W.take k) : G) : G ⧸ N) = (ev x (D.W.take j) : G) → k = j := by
    intro k hk j hj h
    have r1 := hrev (D.W.take k) 0 hn0
    rw [hwk0 k hk.le hk] at r1
    have h1 := hwalk (D.W.take k).reverse hk
    have h2 := hwalk (D.W.take k).reverse hj
    rw [r1, List.take_zero, ev_nil, QuotientGroup.mk_mul, h, ← QuotientGroup.mk_mul, h2] at h1
    have h3 := hone _ (wk_lt hlt _ hj) h1
    have r2 : ∀ v : Word, ∀ k' < D.n, D.wk (D.wk k' v.reverse) v = k' := fun v k' h' => by
      have := hrev v.reverse k' h'; rwa [List.reverse_reverse] at this
    have h4 := r2 (D.W.take k) j hj
    rw [h3, hwk0 k hk.le hk] at h4; exact h4
  -- the 2-factor: `cl g` is the letter that the cycle does not use at `g`
  set f : ℕ → G := fun k => ev x (D.W.take k) with hf
  have hq : ∀ (g h y : G), (g : G ⧸ N) = h → ((g * y : G) : G ⧸ N) = (h * y : G) := by
    intro g h y e; rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, e]
  have hx2 : ∀ s, x s * x s = 1 := H.sq
  have hxi : ∀ s, (x s)⁻¹ = x s := fun s => inv_eq_of_mul_eq_one_left (hx2 s)
  have hxinj : ∀ s t, s ≠ 3 → t ≠ 3 → x s = x t → s = t := by
    intro s t s3 t3 h
    have h1 := I.ab
    have h2 := I.ac
    have h3 := I.bc
    fin_cases s <;> fin_cases t <;> first | rfl | exact absurd rfl s3 | exact absurd rfl t3 | exact absurd h ‹_› | exact absurd h.symm ‹_›
  have hmem : ∀ s, s ≠ 3 → x s = x 0 ∨ x s = x 1 ∨ x s = x 2 := by
    intro s s3; fin_cases s
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd rfl s3]
  -- every class is in the table
  have hsurj : ∀ g : G, ∃ k < D.n, (g : G ⧸ N) = f k := by
    intro g
    have hg : g ∈ Subgroup.closure ({x 0, x 1, x 2} : Set G) := by rw [hgen]; trivial
    have hs : ∀ y ∈ ({x 0, x 1, x 2} : Set G), y⁻¹ = y ∧ ∃ s, y = x s := by
      rintro y (rfl | rfl | rfl) <;> exact ⟨hxi _, _, rfl⟩
    have key : ∀ (g : G) (s : Fin 4), (∃ k < D.n, (g : G ⧸ N) = f k) →
        ∃ k < D.n, ((g * x s : G) : G ⧸ N) = f k := by
      rintro g s ⟨k, hk, h⟩
      exact ⟨D.t k s, hlt k hk s, (hq _ _ _ h).trans (hmul k hk s)⟩
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, hn0, rfl⟩
    | mul_right g _ y hy h => obtain ⟨-, s, rfl⟩ := hs y hy; exact key _ _ h
    | mul_inv_cancel g _ y hy h =>
      obtain ⟨h1, s, rfl⟩ := hs y hy; rw [h1]; exact key _ _ h
  choose idx hidx hidx' using hsurj
  have huniq : ∀ (g : G) (k : ℕ), k < D.n → (g : G ⧸ N) = f k → idx g = k := fun g k hk h =>
    hinj _ (hidx g) k hk ((hidx' g).symm.trans h)
  have hstep : ∀ (g : G) (s : Fin 4), idx (g * x s) = D.t (idx g) s := fun g s =>
    huniq _ _ (hlt _ (hidx g) s) ((hq _ _ _ (hidx' g)).trans (hmul _ (hidx g) s))
  let cl : G → G := fun g => x (D.col (idx g))
  have hv : Valid (x 0) (x 1) (x 2) cl := fun g => by
    refine ⟨hmem _ (hc3 _ (hidx g)), ?_⟩
    change x (D.col (idx (g * x (D.col (idx g))))) = x (D.col (idx g))
    rw [hstep, hcol2 _ (hidx g)]
  -- one step along the word
  have hwalk : ∀ g : G,
      (fac (x 0) (x 1) (x 2) cl).Reachable g (g * x (D.W.getD (idx g) 0)) := fun g =>
    (I.adj hv (hmem _ (hW3 _ (hidx g))) g fun h => hcol1 _ (hidx g)
      (hxinj _ _ (hW3 _ (hidx g)) (hc3 _ (hidx g)) h).symm).reachable
  have hfs : ∀ k < D.n, f (k + 1) = f k * x (D.W.getD k 0) := by
    intro k hk
    have hk' : k < D.W.length := by rw [len]; exact hk
    change ev x (D.W.take (k + 1)) = _
    rw [List.take_add_one, ev_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    simp [hf]
  have hrow : ∀ n ∈ N, ∀ k ≤ D.n, (fac (x 0) (x 1) (x 2) cl).Reachable n (n * f k) := by
    intro n hn k
    induction k with
    | zero => intro _; simp [hf]
    | succ k ih =>
      intro hk
      have h1 : idx (n * f k) = k := huniq _ k (by omega) (by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul])
      have h2 := hwalk (n * f k)
      rw [h1, mul_assoc, ← hfs k (by omega)] at h2
      exact (ih (by omega)).trans h2
  have hnn : f D.n = ev x D.W := by
    simp only [hf]; rw [← len, List.take_length]
  have hWN' : ev x D.W ∈ N := by rw [hWN]; exact Subgroup.mem_zpowers _
  have hpow : ∀ i : ℕ, (fac (x 0) (x 1) (x 2) cl).Reachable 1 (ev x D.W ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]
    | succ i ih =>
      have := hrow _ (N.pow_mem hWN' i) D.n le_rfl
      rw [hnn, ← pow_succ] at this
      exact ih.trans this
  refine I.hamiltonian hv fun g => ?_
  have h1 : g * (f (idx g))⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hidx' g,
      mul_inv_cancel]
  have h2 := h1
  rw [hWN, ← mem_powers_iff_mem_zpowers] at h2
  obtain ⟨i, hi⟩ := h2
  have h3 := hrow _ h1 (idx g) (hidx g).le
  rw [inv_mul_cancel_right] at h3
  have h4 := hpow i
  rw [show ev x D.W ^ i = g * (f (idx g))⁻¹ from hi] at h4
  exact h4.trans h3


/-- Two ways around give a relation. -/
lemma relation (H : Rules D x w z) (hg : D.good = true) (hs : D.shape = true) {k i j : ℕ} {s : Fin 4} {i' j' : ℤ}
    (hk : k < D.n) (h : D.around 4096 k i j s = some (D.t k s, i', j')) :
    w ^ (i' - D.va k s) * z ^ (j' - D.vb k s) = 1 := by
  unfold shape at hs
  rw [Bool.and_eq_true] at hs
  have hs2 := allB_spec hs.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs2
  have hp : ∀ k < D.n, (D.p k).length % 2 = k % 2 := fun k hk => (hs2 k hk).2.1
  have hcl := good_spec H hg hp
  have h1 := around_spec H (hp k hk) (fun k s hk _ => hcl k s hk) h
  rw [hcl k s hk] at h1
  have h2 := mul_right_cancel h1
  have h3 := mulv H (i' - D.va k s) (j' - D.vb k s) (D.va k s) (D.vb k s)
  rw [sub_add_cancel, sub_add_cancel, ← h2] at h3
  exact mul_eq_right.1 h3

end Main

end Dat

end ReflMini
