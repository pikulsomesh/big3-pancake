import Mathlib.Tactic
import Mathlib.Data.List.Rotate
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# An explicit Hamilton cycle in the Big-3 pancake network

A stack of `n` pancakes is a list containing `1, …, n` once each, top first. The Big-3 flips reverse the
top `n`, `n - 1` or `n - 2` pancakes. The main results are

* `Big3.rule_visits_every_stack`: for `n ≥ 5` the walk given by the rule visits every stack exactly once
  and returns to its start after `n!` flips;
* `Big3.big3_hamiltonian`: for `n ≥ 4` the Big-3 pancake network has a Hamilton cycle.

The argument follows `explicit_rule/PROOF.md`, with one shortcut. Two fixed-point-free involutions (flip
everything; do what the rule says) always split the stacks into closed cycles, so it is enough to show that
the two moves connect all stacks. Sections 3 to 5 of `PROOF.md` are used only for that: excursions return
(`good`), the special words form chains (`C1` to `C6`), and the last gluing joins the chains (`Hc`).
-/

namespace Big3
open List

/-! ## The rule -/

/-- `flip k p` reverses the top `k` pancakes of the stack `p`. -/
def flip (k : ℕ) (p : List ℕ) : List ℕ := (p.take k).reverse ++ p.drop k

/-- `φ(1) = φ(3) = m` and `φ(r) = r - 1` otherwise. -/
def phi (m r : ℕ) : ℕ := if r = 1 ∨ r = 3 then m else r - 1

/-- Read the circle `K` from just after `n`, in the direction that meets 1 before 2. -/
def word (n : ℕ) (K : List ℕ) : List ℕ :=
  let u := K.drop (K.idxOf n + 1) ++ K.take (K.idxOf n)
  if u.filter (· ≤ 2) = [1, 2] then u else u.reverse

/-- The set `S` of the rule: bottom pancake `x`, circle `K` of the others. -/
def InS (n x : ℕ) (K : List ℕ) : Prop :=
  if x = n then K ~r range' 1 (n - 1) ∨ K.reverse ~r range' 1 (n - 1)
  else 3 ≤ x ∧ x = phi (n - 1) ((word n K).headD 0)

instance (n x : ℕ) (K : List ℕ) : Decidable (InS n x K) := by unfold InS; infer_instance

/-- The flip chosen by the rule: length `n - 2` if (bottom, rest) is in `S`, else `n - 1`. -/
def ruleFlip (n : ℕ) (p : List ℕ) : List ℕ :=
  if InS n (p.getLastD 0) p.dropLast then flip (n - 2) p else flip (n - 1) p

/-- The walk: flip everything, then follow the rule, and repeat. -/
def walk (n : ℕ) (p : List ℕ) : ℕ → List ℕ
  | 0 => p
  | i + 1 => if i % 2 = 0 then flip n (walk n p i) else ruleFlip n (walk n p i)

/-- A stack of `n` pancakes: the numbers `1, …, n` in some order. -/
def IsStack (n : ℕ) (p : List ℕ) : Prop := p ~ range' 1 n


/-! ## Connections -/

inductive Step (n : ℕ) : List ℕ → List ℕ → Prop
  | all {p} (h : IsStack n p) : Step n p p.reverse
  | rule {p} (h : IsStack n p) : Step n p (ruleFlip n p)

abbrev Conn (n : ℕ) := Relation.EqvGen (Step n)

theorem Conn.rfl' {n p} : Conn n p p := Relation.EqvGen.refl _
theorem Conn.symm {n p q} (h : Conn n p q) : Conn n q p := Relation.EqvGen.symm _ _ h
theorem Conn.trans {n p q r} (h : Conn n p q) (h' : Conn n q r) : Conn n p r :=
  Relation.EqvGen.trans _ _ _ h h'

theorem conn_rev {n p} (h : IsStack n p) : Conn n p p.reverse := .rel _ _ (.all h)

theorem IsStack.length {n p} (h : IsStack n p) : p.length = n := by
  simpa using List.Perm.length_eq h
theorem IsStack.nodup {n p} (h : IsStack n p) : p.Nodup := (List.Perm.nodup_iff h).2 (nodup_range')
theorem IsStack.reverse {n p} (h : IsStack n p) : IsStack n p.reverse := (reverse_perm p).trans h

theorem ruleFlip_off {n x : ℕ} {q : List ℕ} (hl : (q ++ [x]).length = n) (h : ¬ InS n x q) :
    ruleFlip n (q ++ [x]) = q.reverse ++ [x] := by
  have : n - 1 = q.length := by simp at hl; omega
  simp [ruleFlip, h, flip, this]

theorem ruleFlip_on {n x y : ℕ} {q : List ℕ} (hl : (q ++ [y, x]).length = n)
    (h : InS n x (q ++ [y])) : ruleFlip n (q ++ [y, x]) = q.reverse ++ [y, x] := by
  have h2 : n - 2 = q.length := by simp at hl; omega
  have e : q ++ [y, x] = (q ++ [y]) ++ [x] := by simp
  have h3 : (q ++ [y, x]).getLastD 0 = x := by rw [e]; simp
  have h4 : (q ++ [y, x]).dropLast = q ++ [y] := by rw [e]; simp
  unfold ruleFlip
  rw [h3, h4, ite_eq_left h, h2]
  simp [flip]

/-- Rotation move. -/
theorem conn_off {n x : ℕ} {r : List ℕ} (hs : IsStack n (x :: r)) (h : ¬ InS n x r.reverse) :
    Conn n (x :: r) (r ++ [x]) := by
  refine (conn_rev hs).trans ?_
  have h1 : (x :: r).reverse = r.reverse ++ [x] := by simp
  have h2 := Step.rule hs.reverse
  rw [h1, ruleFlip_off (by have := hs.length; simpa using this) h] at h2
  rw [h1]; simpa using Relation.EqvGen.rel _ _ h2

/-- Jump move. -/
theorem conn_on {n x y : ℕ} {r : List ℕ} (hs : IsStack n (x :: y :: r))
    (h : InS n x (y :: r).reverse) : Conn n (x :: y :: r) (r ++ [y, x]) := by
  refine (conn_rev hs).trans ?_
  have h1 : (x :: y :: r).reverse = r.reverse ++ [y, x] := by simp
  have h2 := Step.rule hs.reverse
  rw [h1, ruleFlip_on (by have := hs.length; simpa using this) (by simpa using h)] at h2
  rw [h1]; simpa using Relation.EqvGen.rel _ _ h2

/-! ## Words: circles read from just after `n = m + 1`, with 1 before 2 -/

structure W (m : ℕ) (w : List ℕ) : Prop where
  perm : w ~ range' 1 m
  ord : w.filter (· ≤ 2) = [1, 2]

/-- The circle `n, xs, ys` cut between `xs` and `ys`. -/
def st (m : ℕ) (xs ys : List ℕ) : List ℕ := ys ++ (m + 1) :: xs

theorem W.nodup {m w} (h : W m w) : w.Nodup := (List.Perm.nodup_iff h.perm).2 (nodup_range')
theorem W.mem {m w} (h : W m w) {x} : x ∈ w ↔ 1 ≤ x ∧ x ≤ m := by
  rw [h.perm.mem_iff, mem_range'_1]; omega
theorem W.length {m w} (h : W m w) : w.length = m := by simpa using h.perm.length_eq

theorem W.stack {m xs ys} (h : W m (xs ++ ys)) : IsStack (m + 1) (st m xs ys) := by
  unfold IsStack st
  have h1 : range' 1 (m + 1) = range' 1 m ++ [m + 1] := by
    rw [range'_1_concat, Nat.add_comm]
  rw [h1]
  refine (perm_middle).trans ?_
  refine Perm.trans ?_ (perm_append_singleton _ _).symm
  exact ((perm_append_comm).trans h.perm).cons _

theorem word_eq {n : ℕ} {xs ys : List ℕ} (h : n ∉ ys) :
    word n (ys ++ n :: xs) =
      if (xs ++ ys).filter (· ≤ 2) = [1, 2] then xs ++ ys else (xs ++ ys).reverse := by
  have h1 : (ys ++ n :: xs).idxOf n = ys.length := by
    rw [idxOf_append_of_notMem h]; simp
  have h2 : drop (ys.length + 1) ys = [] := drop_eq_nil_of_le (by omega)
  simp [word, h1, drop_append, h2]

theorem inS_rev {m x : ℕ} {xs ys : List ℕ} (hx : x ≠ m + 1) (h1 : m + 1 ∉ xs)
    (ho : 3 ≤ x → (xs ++ ys).filter (· ≤ 2) = [1, 2]) :
    InS (m + 1) x (ys ++ (m + 1) :: xs).reverse ↔ 3 ≤ x ∧ x = phi m ((xs ++ ys).headD 0) := by
  unfold InS
  rw [ite_eq_right hx]
  refine and_congr_right fun h3 => ?_
  have ho := ho h3
  have e : (ys ++ (m + 1) :: xs).reverse = xs.reverse ++ (m + 1) :: ys.reverse := by simp
  rw [e, word_eq (by simpa using h1)]
  have e2 : ys.reverse ++ xs.reverse = (xs ++ ys).reverse := by simp
  rw [e2, filter_reverse, ho]
  simp

theorem W.ord_erase {m z : ℕ} {xs ys : List ℕ} (h : W m (xs ++ z :: ys)) (hz : 3 ≤ z) :
    (xs ++ ys).filter (· ≤ 2) = [1, 2] := by
  have := h.ord
  rw [filter_append, filter_cons_of_neg (by simp; omega)] at this
  rwa [filter_append]

theorem W.move {m z : ℕ} {xs ys xs' ys' : List ℕ} (h : W m (xs ++ z :: ys)) (hz : 3 ≤ z)
    (e : xs ++ ys = xs' ++ ys') : W m (xs' ++ z :: ys') := by
  refine ⟨(perm_middle.trans ?_).trans h.perm, ?_⟩
  · rw [← e]; exact perm_middle.symm
  · rw [filter_append, filter_cons_of_neg (by simp; omega), ← filter_append, ← e]
    exact h.ord_erase hz

theorem W.not_mem_top {m w} (h : W m w) : m + 1 ∉ w := by rw [h.mem]; omega

/-- A bead that does not act: the cut moves across it. -/
theorem m1 {m z : ℕ} {xs ys : List ℕ} (h : W m (xs ++ z :: ys))
    (ho : ¬ (3 ≤ z ∧ z = phi m ((xs ++ ys).headD 0))) :
    Conn (m + 1) (st m xs (z :: ys)) (st m (xs ++ [z]) ys) := by
  have hz : z ≠ m + 1 := by have := h.mem.1 (show z ∈ xs ++ z :: ys by simp); omega
  have hx : m + 1 ∉ xs := fun c => h.not_mem_top (by simp [c])
  have := conn_off (n := m + 1) (x := z) (r := ys ++ (m + 1) :: xs) h.stack
    (by rw [inS_rev hz hx h.ord_erase]; exact ho)
  simpa [st] using this

/-- An acting bead jumps over the next value. -/
theorem m2 {m z y : ℕ} {xs ys : List ℕ} (h : W m (xs ++ z :: y :: ys)) (h3 : 3 ≤ z)
    (ho : z = phi m ((xs ++ y :: ys).headD 0)) :
    Conn (m + 1) (st m xs (z :: y :: ys)) (st m (xs ++ [y, z]) ys) := by
  have hz : z ≠ m + 1 := by have := h.mem.1 (show z ∈ xs ++ z :: y :: ys by simp); omega
  have hx : m + 1 ∉ xs := fun c => h.not_mem_top (by simp [c])
  have := conn_on (n := m + 1) (x := z) (y := y) (r := ys ++ (m + 1) :: xs) h.stack
    (by have := (inS_rev (ys := y :: ys) hz hx h.ord_erase).2 ⟨h3, ho⟩; simpa using this)
  simpa [st] using this

/-- An acting bead at the end jumps over `n`. -/
theorem m3 {m z : ℕ} {xs : List ℕ} (h : W m (xs ++ [z])) (h3 : 3 ≤ z)
    (ho : z = phi m (xs.headD 0)) :
    Conn (m + 1) (st m xs [z]) (st m [z] xs) := by
  have hz : z ≠ m + 1 := by have := h.mem.1 (show z ∈ xs ++ [z] by simp); omega
  have hx : m + 1 ∉ xs := fun c => h.not_mem_top (by simp [c])
  have := conn_on (n := m + 1) (x := z) (y := m + 1) (r := xs) h.stack
    (by have := (inS_rev (ys := []) hz hx h.ord_erase).2 ⟨h3, by simpa using ho⟩; simpa using this)
  simpa [st] using this

/-- The words on which the last gluing `(n, (1 2 … m))` acts. -/
def Special (m : ℕ) (w : List ℕ) : Prop := w ~r range' 1 m ∨ w.reverse ~r range' 1 m

/-- `n` does not act on a word that is not special. -/
theorem m4 {m w} (h : W m w) (hs : ¬ Special m w) : Conn (m + 1) (st m w []) (st m [] w) := by
  have := conn_off (n := m + 1) (x := m + 1) (r := w)
    (by simpa [st] using (show W m (w ++ []) by simpa using h).stack)
    (by unfold InS; simp only [ite_true, reverse_reverse, Nat.add_sub_cancel]
        intro c; exact hs c.symm)
  simpa [st] using this

/-- The last gluing: `n` jumps over the next value. -/
theorem m5 {m y : ℕ} {r : List ℕ} (h : IsStack (m + 1) ((m + 1) :: y :: r))
    (hs : Special m (y :: r)) : Conn (m + 1) ((m + 1) :: y :: r) (r ++ [y, m + 1]) := by
  refine conn_on h ?_
  unfold InS; simp only [ite_true, reverse_reverse, Nat.add_sub_cancel]
  exact hs.symm

/-- Pass a run of beads that do not act. -/
theorem sweep {m r : ℕ} (zs : List ℕ) : ∀ {us ys : List ℕ}, W m (r :: us ++ (zs ++ ys)) →
    (∀ z ∈ zs, z ≠ phi m r) →
    Conn (m + 1) (st m (r :: us) (zs ++ ys)) (st m (r :: us ++ zs) ys) := by
  induction zs with
  | nil => intro us ys _ _; simpa using Conn.rfl'
  | cons z zs ih =>
    intro us ys h hz
    have h1 := m1 (xs := r :: us) (z := z) (ys := zs ++ ys) (by simpa using h)
      (by rintro ⟨-, c⟩; exact hz z (by simp) (by simpa using c))
    have h2 := ih (us := us ++ [z]) (ys := ys) (by simpa using h)
      (fun z' hz' => hz z' (by simp [hz']))
    simpa using h1.trans (by simpa using h2)

/-- Parent of a word: move `φ(first letter)` to the front. -/
def par (m : ℕ) (w : List ℕ) : List ℕ := phi m (w.headD 0) :: w.erase (phi m (w.headD 0))

theorem par_split {m x : ℕ} {us vs : List ℕ} (h : x ∉ us) (hu : us ≠ []) (hx : x = phi m (us.headD 0)) :
    par m (us ++ x :: vs) = x :: (us ++ vs) := by
  obtain ⟨r, us, rfl⟩ := exists_cons_of_ne_nil hu
  simp only [par, cons_append, headD_cons] at hx ⊢
  rw [← hx, ← cons_append, erase_append_right _ h]; simp

theorem W.phi_head {m r : ℕ} {w : List ℕ} (hm : 4 ≤ m) (h : W m (r :: w)) :
    3 ≤ phi m r ∧ phi m r ≤ m ∧ phi m r ≠ r := by
  have h1 := h.mem.1 (show r ∈ r :: w by simp)
  have h2 : r ≠ 2 := by
    rintro rfl; have := h.ord; simp at this
  unfold phi; split <;> omega

theorem W.par {m w} (hm : 4 ≤ m) (h : W m w) : W m (par m w) := by
  cases w with
  | nil => have := h.length; simp at this; omega
  | cons r w =>
    obtain ⟨a, b, c⟩ := h.phi_head hm
    have hmem : phi m r ∈ r :: w := h.mem.2 ⟨by omega, b⟩
    obtain ⟨p, q, e⟩ := append_of_mem hmem
    have hn : phi m r ∉ p := by
      have := h.nodup; rw [e] at this
      intro hc; exact (nodup_append.1 this).2.2 _ hc _ (by simp) rfl
    have hp : p ≠ [] := by rintro rfl; simp at e; exact c e.1.symm
    have hr : r = p.headD 0 := by
      obtain ⟨a, p, rfl⟩ := exists_cons_of_ne_nil hp; simp at e; simp [e.1]
    rw [e, par_split hn hp (by rw [← hr])]
    rw [e] at h
    exact h.move (xs' := []) a (by simp)

/-! ### The special families of words -/

def c (m j : ℕ) : List ℕ := range' j (m + 1 - j) ++ range' 1 (j - 1)
def d (m j : ℕ) : List ℕ := range' j (m + 1 - j) ++ 1 :: (range' 2 (j - 2)).reverse
def L (m j : ℕ) : List ℕ := range' j (m + 1 - j) ++ range' 3 (j - 3) ++ [1, 2]
def uC (m j : ℕ) : List ℕ := range' (j + 1) (m - j) ++ range' 1 (j - 1)
def pD (m j : ℕ) : List ℕ := range' (j + 1) (m - j) ++ [1]
def qD (j : ℕ) : List ℕ := (range' 2 (j - 2)).reverse
def pL (m j : ℕ) : List ℕ := range' (j + 1) (m - j) ++ range' 3 (j - 3)

theorem c_root {m j} (h : j ≤ m) : c m j = j :: uC m j := by
  unfold c uC; rw [show m + 1 - j = (m - j) + 1 by omega, range'_succ]; simp
theorem c_next {m j} (h : 1 ≤ j) : c m (j + 1) = uC m j ++ [j] := by
  unfold c uC
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [range'_1_concat, Nat.add_comm]
  omega
theorem d_root {m j} (h : j ≤ m) : d m j = j :: (pD m j ++ qD j) := by
  unfold d pD qD; rw [show m + 1 - j = (m - j) + 1 by omega, range'_succ]; simp
theorem d_next {m j} (h : 2 ≤ j) : d m (j + 1) = pD m j ++ j :: qD j := by
  unfold d pD qD
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [show j + 2 + 1 - 2 = j + 1 by omega, range'_1_concat]
  simp [Nat.add_comm]
  omega
theorem L_root {m j} (h : j ≤ m) : L m j = j :: (pL m j ++ [1, 2]) := by
  unfold L pL; rw [show m + 1 - j = (m - j) + 1 by omega, range'_succ]; simp
theorem L_next {m j} (h : 3 ≤ j) : L m (j + 1) = pL m j ++ j :: [1, 2] := by
  unfold L pL
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [show j + 3 + 1 - 3 = j + 1 by omega, range'_1_concat]
  simp [Nat.add_comm]
  omega
theorem L_top {m} (h : 3 ≤ m) : L m 3 = pL m m ++ m :: [1, 2] := by
  unfold L pL
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [show m + 3 + 1 - 3 = m + 1 by omega, range'_1_concat]
  simp [Nat.add_comm]
theorem c3 {m} : c m 3 = L m 3 := by simp [c, L, range'_succ]
theorem uC3 {m} : uC m 3 = pL m 3 ++ [1, 2] := by simp [uC, pL, range'_succ]
theorem pD3 {m} : pD m 3 = pL m 3 ++ [1] := by simp [pD, pL]
theorem d4 {m} : d m 4 = pL m 3 ++ 1 :: 3 :: [2] := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, d_next (by omega), pD3]; simp [qD]

theorem phi_run {m j : ℕ} (h3 : 3 ≤ j) (h : j ≤ m) (t : List ℕ) :
    j = phi m ((range' (j + 1) (m - j) ++ 1 :: t).headD 0) := by
  rcases Nat.lt_or_ge j m with h1 | h1
  · rw [show m - j = (m - j - 1) + 1 by omega, range'_succ]
    simp [phi]; omega
  · obtain rfl : j = m := by omega
    simp [phi]
theorem uC_eq {m j : ℕ} (h : 2 ≤ j) : uC m j = range' (j + 1) (m - j) ++ 1 :: range' 2 (j - 2) := by
  unfold uC; rw [show j - 1 = (j - 2) + 1 by omega, range'_succ]
theorem phi_uC {m j : ℕ} (h3 : 3 ≤ j) (h : j ≤ m) : j = phi m ((uC m j).headD 0) := by
  rw [uC_eq (by omega)]; exact phi_run h3 h _
theorem phi_pD {m j : ℕ} (h3 : 3 ≤ j) (h : j ≤ m) (t) : j = phi m ((pD m j ++ t).headD 0) := by
  unfold pD; simpa using phi_run h3 h t
theorem phi_pL {m j : ℕ} (hm : 4 ≤ m) (h3 : 3 ≤ j) (h : j ≤ m) (t) : j = phi m ((pL m j ++ t).headD 0) := by
  unfold pL
  rcases Nat.lt_or_ge j m with h1 | h1
  · rw [show m - j = (m - j - 1) + 1 by omega, range'_succ]
    simp [phi]; omega
  · obtain rfl : j = m := by omega
    rw [show j - 3 = (j - 4) + 1 by omega, range'_succ]
    simp [phi]
theorem pL_ne {m j : ℕ} (hm : 4 ≤ m) (h3 : 3 ≤ j) (h : j ≤ m) : pL m j ≠ [] := by
  intro e; have := congrArg length e; simp [pL] at this; omega
theorem uC_ne {m j : ℕ} (h3 : 3 ≤ j) : uC m j ≠ [] := by
  intro e; have := congrArg length e; simp [uC] at this; omega
theorem pD_ne {m j : ℕ} : pD m j ≠ [] := by simp [pD]
theorem pL_app {m j} (hm : 4 ≤ m) (h3 : 3 ≤ j) (h : j ≤ m) : j = phi m ((pL m j).headD 0) := by
  simpa using phi_pL hm h3 h []
theorem pD_app {m j} (h3 : 3 ≤ j) (h : j ≤ m) : j = phi m ((pD m j).headD 0) := by
  simpa using phi_pD h3 h []

theorem par_c {m j} (h3 : 3 ≤ j) (h : j ≤ m) : par m (c m (j + 1)) = c m j := by
  rw [c_next (by omega), par_split _ (uC_ne h3) (phi_uC h3 h), c_root h]
  · simp
  · simp [uC]; omega
theorem par_d {m j} (h3 : 4 ≤ j) (h : j ≤ m) : par m (d m (j + 1)) = d m j := by
  rw [d_next (by omega), par_split _ pD_ne (pD_app (by omega) h), d_root h]
  simp [pD]; omega
theorem par_d4 {m} (hm : 4 ≤ m) : par m (d m 4) = L m 3 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, d_next (by omega), par_split _ pD_ne (pD_app (by omega) (by omega)),
    L_root (by omega), pD3]
  · simp [qD]
  · simp [pD]
theorem par_L {m j} (hm : 4 ≤ m) (h3 : 3 ≤ j) (h : j ≤ m) : par m (L m (j + 1)) = L m j := by
  rw [L_next h3, par_split _ (pL_ne hm h3 h) (pL_app hm h3 h), L_root h]
  simp [pL]; omega
theorem par_L3 {m} (hm : 4 ≤ m) : par m (L m 3) = L m m := by
  rw [L_top (by omega), par_split _ (pL_ne hm (by omega) le_rfl) (pL_app hm (by omega) le_rfl), L_root le_rfl]
  simp [pL]; omega

/-- The words that need explicit treatment. -/
def K (m : ℕ) (w : List ℕ) : Prop :=
  (∃ j, 3 ≤ j ∧ j ≤ m ∧ w = c m (j + 1)) ∨ (∃ j, 3 ≤ j ∧ j ≤ m ∧ w = d m (j + 1)) ∨
    (∃ j, 3 ≤ j ∧ j ≤ m ∧ w = L m j)

theorem K_L {m j} (h3 : 3 ≤ j) (h : j ≤ m) : K m (L m j) := .inr (.inr ⟨j, h3, h, rfl⟩)
theorem K_par {m w} (hm : 4 ≤ m) (h : K m w) : K m (par m w) := by
  rcases h with ⟨j, a, b, rfl⟩ | ⟨j, a, b, rfl⟩ | ⟨j, a, b, rfl⟩
  · rw [par_c a b]
    rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [c3]; exact K_L le_rfl b
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      exact .inl ⟨j, by omega, by omega, rfl⟩
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_d4 hm]; exact K_L le_rfl b
    · rw [par_d a' b]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      exact .inr (.inl ⟨j, by omega, by omega, rfl⟩)
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_L3 hm]; exact K_L (by omega) le_rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      rw [par_L hm (by omega) (by omega)]; exact K_L (by omega) (by omega)

theorem W_c {m} (hm : 4 ≤ m) : ∀ i j, j + i = m + 1 → 3 ≤ j → W m (c m j) := by
  intro i
  induction i with
  | zero =>
    intro j e _
    obtain rfl : j = m + 1 := by omega
    refine ⟨by simp [c], ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    simp [c, range'_succ, filter_eq_nil_iff]
    omega
  | succ i ih =>
    intro j e h3
    rw [← par_c h3 (by omega)]; exact (ih (j + 1) (by omega) (by omega)).par hm
theorem W_d {m} (hm : 4 ≤ m) : ∀ i j, j + i = m + 1 → 4 ≤ j → W m (d m j) := by
  intro i
  induction i with
  | zero =>
    intro j e _
    obtain rfl : j = m + 1 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    refine ⟨?_, ?_⟩
    · have : range' 1 (m + 2) = 1 :: range' 2 (m + 1) := by simp [range'_succ]
      rw [this]; simp only [d, Nat.sub_self, range'_zero, nil_append]
      exact (reverse_perm _).cons 1
    · simp [d, range'_succ, filter_eq_nil_iff]
      omega
  | succ i ih =>
    intro j e h3
    rw [← par_d h3 (by omega)]; exact (ih (j + 1) (by omega) (by omega)).par hm
theorem W_L {m} (hm : 4 ≤ m) {j} (h3 : 3 ≤ j) (h : j ≤ m) : W m (L m j) := by
  have h0 : W m (L m 3) := by rw [← c3]; exact W_c hm (m - 2) 3 (by omega) le_rfl
  obtain ⟨i, e⟩ : ∃ i, j + i = m := ⟨m - j, by omega⟩
  induction i generalizing j with
  | zero => obtain rfl : j = m := by omega
            rw [← par_L3 hm]; exact h0.par hm
  | succ i ih => rw [← par_L hm h3 h]; exact (ih (j := j + 1) (by omega) (by omega) (by omega)).par hm

/-! ### Every word reaches the loop, and special words are in `K` -/

def Form (m t : ℕ) (w : List ℕ) : Prop :=
  ∃ y a b rest, 3 ≤ y ∧ 1 ≤ a ∧ a + b = t ∧ (b = 0 ∨ y + a = m + 1) ∧ y + a ≤ m + 1 ∧
    w = range' y a ++ range' 3 b ++ rest

theorem Form.step {m t w} (hm : 4 ≤ m) (h : Form m t w) (ht : t < m - 2) : Form m (t + 1) (par m w) := by
  obtain ⟨y, a, b, rest, h3, h1, hab, hb, hy, rfl⟩ := h
  have hd : (range' y a ++ range' 3 b ++ rest).headD 0 = y := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h1
    simp [range'_succ]
  unfold par
  rw [hd]
  rcases Nat.eq_or_lt_of_le h3 with rfl | h4
  · obtain rfl : b = 0 := by omega
    have e : phi m 3 = m := by simp [phi]
    rw [e, erase_append_right _ (by simp; omega)]
    refine ⟨m, 1, a, rest.erase m, by omega, le_rfl, by omega, .inr rfl, le_rfl, ?_⟩
    simp
  · have e : phi m y = y - 1 := by unfold phi; rw [ite_eq_right (by omega)]
    rw [e, erase_append_right _ (by simp; omega)]
    refine ⟨y - 1, a + 1, b, rest.erase (y - 1), by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [range'_succ, show y - 1 + 1 = y by omega]; simp

theorem reach_K {m} (hm : 4 ≤ m) {w} (h : W m w) : K m ((par m)^[m - 2] w) := by
  have hw : ∀ t, W m ((par m)^[t] w) := by
    intro t; induction t with
    | zero => exact h
    | succ t ih => rw [Function.iterate_succ_apply']; exact ih.par hm
  have hf : ∀ t, t + 1 ≤ m - 2 → Form m (t + 1) ((par m)^[t + 1] w) := by
    intro t; induction t with
    | zero =>
      intro _
      cases w with
      | nil => have := h.length; simp at this; omega
      | cons r w =>
        obtain ⟨a, b, _⟩ := h.phi_head hm
        exact ⟨phi m r, 1, 0, (r :: w).erase (phi m r), a, le_rfl, rfl, .inl rfl, by omega, by simp [par]⟩
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply']
      exact (ih (by omega)).step hm (by omega)
  have h1 := hf (m - 3) (by omega)
  have h2 := hw (m - 2)
  rw [show m - 3 + 1 = m - 2 by omega] at h1
  obtain ⟨y, a, b, rest, h3, ha, hab, hb, hy, e⟩ := h1
  rw [e] at h2 ⊢
  have hr : rest = [1, 2] := by
    have o := h2.ord
    have l := h2.length
    rw [filter_append, filter_eq_nil_iff.2 (by intro x; simp; omega), nil_append] at o
    simp at l
    have := (filter_sublist (p := fun x => decide (x ≤ 2)) (l := rest)).eq_of_length (by rw [o]; simp; omega)
    rw [← this]; exact o
  have ey : y + a = m + 1 := by
    rcases hb with rfl | hb
    · omega
    · exact hb
  have : range' y a ++ range' 3 b ++ rest = L m y := by
    unfold L; rw [hr, show m + 1 - y = a by omega, show y - 3 = b by omega]
  rw [this]; exact K_L h3 (by omega)

theorem take_range'_le {s n k : ℕ} (h : k ≤ n) : (range' s n).take k = range' s k := by
  apply ext_getElem <;> simp; omega

/-- The special words are the rotations `c j` and the word `d (m+1) = 1 m … 2`. -/
theorem special_form {m} (hm : 4 ≤ m) {w} (h : W m w) (hs : Special m w) :
    (∃ j, 3 ≤ j ∧ j ≤ m + 1 ∧ w = c m j) ∨ w = d m (m + 1) := by
  have key : ∀ v, v ~r range' 1 m → v = c m (m + 1) ∨ v = range' 2 (m - 1) ++ [1] ∨
      ∃ j, 3 ≤ j ∧ j ≤ m ∧ v = c m j := by
    intro v hv
    obtain ⟨k, hk, e⟩ := isRotated_iff_mod.1 hv.symm
    simp at hk
    rw [rotate_eq_drop_append_take (by simpa using hk), drop_range', take_range'_le hk] at e
    simp at e
    rcases Nat.lt_or_ge k 2 with h1 | h1
    · interval_cases k
      · left; simp [c, ← e]
      · right; left; simp [← e]
    · rcases Nat.eq_or_lt_of_le hk with rfl | h2
      · left; simp [c, ← e]
      · right; right
        refine ⟨k + 1, by omega, by omega, ?_⟩
        rw [← e]; unfold c; simp [Nat.add_comm]
  have f21 : (range' 2 (m - 1) ++ [1]).filter (· ≤ 2) = [2, 1] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    simp [range'_succ, filter_eq_nil_iff]; omega
  rcases hs with hs | hs
  · rcases key _ hs with rfl | rfl | ⟨j, a, b, rfl⟩
    · exact .inl ⟨m + 1, by omega, le_rfl, rfl⟩
    · have := h.ord; rw [f21] at this; simp at this
    · exact .inl ⟨j, a, by omega, rfl⟩
  · have o : w.reverse.filter (· ≤ 2) = [2, 1] := by rw [filter_reverse, h.ord]; rfl
    rcases key _ hs with e | e | ⟨j, a, b, e⟩
    · rw [e, (W_c hm 0 (m + 1) rfl (by omega)).ord] at o; simp at o
    · have : w = d m (m + 1) := by
        rw [← reverse_reverse w, e]; simp [d]
      exact .inr this
    · rw [e, (W_c hm (m + 1 - j) j (by omega) a).ord] at o; simp at o

theorem K_c {m j} (h3 : 3 ≤ j) (h : j ≤ m + 1) (hm : 4 ≤ m) : K m (c m j) := by
  rcases Nat.eq_or_lt_of_le h3 with rfl | h5
  · rw [c3]; exact K_L le_rfl (by omega)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    exact .inl ⟨j, by omega, by omega, rfl⟩
theorem special_K {m} (hm : 4 ≤ m) {w} (h : W m w) (hs : Special m w) : K m w := by
  rcases special_form hm h hs with ⟨j, a, b, rfl⟩ | rfl
  · exact K_c a b hm
  · exact .inr (.inl ⟨m, by omega, le_rfl, rfl⟩)

/-! ### Which members of a pair lie in `K` -/

theorem c_last {m j} (h : 4 ≤ j) : (c m j).getLastD 0 = j - 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  rw [c_next (by omega)]; simp
theorem L_last {m j} : (L m j).getLastD 0 = 2 := by simp [L]
theorem d_tail {m j} (h : 4 ≤ j) : ∃ l, d m j = l ++ [3, 2] := by
  unfold d
  refine ⟨range' j (m + 1 - j) ++ 1 :: (range' 4 (j - 4)).reverse, ?_⟩
  rw [show j - 2 = (j - 4) + 1 + 1 by omega, range'_succ, range'_succ]; simp
theorem d_last {m j} (h : 4 ≤ j) : (d m j).getLastD 0 = 2 := by
  obtain ⟨l, e⟩ := d_tail (m := m) h; rw [e]
  have : l ++ [3, 2] = (l ++ [3]) ++ [2] := by simp
  rw [this]; simp
theorem c_ne_L {m i j} (h : 4 ≤ i) : c m i ≠ L m j := by
  intro e; have := congrArg (·.getLastD 0) e; simp only [c_last h, L_last] at this; omega
theorem c_ne_d {m i j} (h : 4 ≤ i) (h' : 4 ≤ j) : c m i ≠ d m j := by
  intro e; have := congrArg (·.getLastD 0) e; simp only [c_last h, d_last h'] at this; omega
theorem d_ne_L {m i j} (h : 4 ≤ i) : d m i ≠ L m j := by
  intro e; obtain ⟨l, e'⟩ := d_tail (m := m) h
  rw [e'] at e; unfold L at e
  have := congrArg List.reverse e; simp at this
theorem c_inj {m i j} (h : i ≤ m) (h' : j ≤ m) (e : c m i = c m j) : i = j := by
  rw [c_root h, c_root h'] at e; exact (cons.inj e).1
theorem d_inj {m i j} (h : i ≤ m) (h' : j ≤ m) (e : d m i = d m j) : i = j := by
  rw [d_root h, d_root h'] at e; exact (cons.inj e).1
theorem L_inj {m i j} (h : i ≤ m) (h' : j ≤ m) (e : L m i = L m j) : i = j := by
  rw [L_root h, L_root h'] at e; exact (cons.inj e).1

theorem K_child_c {m v j} (hm : 4 ≤ m) (hv : K m v) (h4 : 4 ≤ j) (h : j ≤ m) (e : par m v = c m j) :
    v = c m (j + 1) := by
  rcases hv with ⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩
  · rw [par_c a b] at e; rw [c_inj b h e]
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_d4 hm] at e; exact absurd e.symm (c_ne_L h4)
    · rw [par_d a' b] at e; exact absurd e.symm (c_ne_d h4 a')
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_L3 hm] at e; exact absurd e.symm (c_ne_L h4)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
      rw [par_L hm (by omega) (by omega)] at e; exact absurd e.symm (c_ne_L h4)
theorem K_child_d {m v j} (hm : 4 ≤ m) (hv : K m v) (h4 : 4 ≤ j) (h : j ≤ m) (e : par m v = d m j) :
    v = d m (j + 1) := by
  rcases hv with ⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩
  · rw [par_c a b] at e
    rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [c3] at e; exact absurd e.symm (d_ne_L h4)
    · exact absurd e (c_ne_d a' h4)
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_d4 hm] at e; exact absurd e.symm (d_ne_L h4)
    · rw [par_d a' b] at e; rw [d_inj b h e]
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_L3 hm] at e; exact absurd e.symm (d_ne_L h4)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
      rw [par_L hm (by omega) (by omega)] at e; exact absurd e.symm (d_ne_L h4)
/-- Members in `K` of the pair whose root is `L j`. -/
theorem K_child_L {m v j} (hm : 4 ≤ m) (hv : K m v) (h3 : 3 ≤ j) (h : j ≤ m) (e : par m v = L m j) :
    (j < m ∧ v = L m (j + 1)) ∨ (j = m ∧ v = L m 3) ∨ (j = 3 ∧ (v = c m 4 ∨ v = d m 4)) := by
  rcases hv with ⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩
  · rw [par_c a b] at e
    rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [c3] at e; exact .inr (.inr ⟨(L_inj b h e).symm, .inl rfl⟩)
    · exact absurd e (c_ne_L a')
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_d4 hm] at e; exact .inr (.inr ⟨(L_inj b h e).symm, .inr rfl⟩)
    · rw [par_d a' b] at e; exact absurd e (d_ne_L a')
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [par_L3 hm] at e; exact .inr (.inl ⟨(L_inj le_rfl h e).symm, rfl⟩)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
      rw [par_L hm (by omega) (by omega)] at e
      have := L_inj (by omega) h e
      subst this; exact .inl ⟨by omega, rfl⟩

/-! ### Excursions -/

/-- Passing the acting bead `x` of the circle `us, x, vs` changes nothing. -/
def Good (m x : ℕ) (us vs : List ℕ) : Prop :=
  Conn (m + 1) (st m (us ++ [x]) vs) (st m us (x :: vs))

theorem seg {m x : ℕ} (h3 : 3 ≤ x) (mid : List ℕ) : ∀ {us vs : List ℕ}, mid ≠ [] →
    W m (us ++ x :: (mid ++ vs)) → x = phi m ((us ++ mid ++ vs).headD 0) →
    (∀ p q, mid = p ++ q → p ≠ [] → q ≠ [] → Good m x (us ++ p) (q ++ vs)) →
    Conn (m + 1) (st m us (x :: (mid ++ vs))) (st m (us ++ mid ++ [x]) vs) := by
  induction mid with
  | nil => intro _ _ h; exact absurd rfl h
  | cons v mid ih =>
    intro us vs _ h hx hg
    have h1 := m2 (xs := us) (z := x) (y := v) (ys := mid ++ vs) (by simpa using h) h3 (by simpa using hx)
    by_cases hmid : mid = []
    · subst hmid; simpa using h1
    · have h2 := hg [v] mid (by simp) (by simp) hmid
      have h4 := ih (us := us ++ [v]) (vs := vs) hmid
        (by have := h.move (xs' := us ++ [v]) (ys' := mid ++ vs) h3 (by simp); simpa using this)
        (by simpa using hx)
        (fun p q e hp hq => by simpa using hg (v :: p) q (by simp [e]) (by simp) hq)
      unfold Good at h2
      have h1' : Conn (m + 1) (st m us (x :: (v :: mid ++ vs))) (st m (us ++ [v] ++ [x]) (mid ++ vs)) := by
        simpa using h1
      simpa using h1'.trans (h2.trans h4)

theorem segEnd {m x : ℕ} (h3 : 3 ≤ x) {us vs : List ℕ} (h : W m (us ++ x :: vs))
    (hx : x = phi m ((us ++ vs).headD 0))
    (hg : ∀ p q, vs = p ++ q → p ≠ [] → Good m x (us ++ p) q) :
    Conn (m + 1) (st m us (x :: vs)) (st m [x] (us ++ vs)) := by
  have h5 : Conn (m + 1) (st m (us ++ vs) [x]) (st m [x] (us ++ vs)) :=
    m3 (by have := h.move (xs' := us ++ vs) (ys' := []) h3 (by simp); simpa using this) h3 hx
  by_cases hv : vs = []
  · subst hv; simpa using h5
  · have h1 := seg h3 vs (us := us) (vs := []) hv (by simpa using h) (by simpa using hx)
      (fun p q e hp hq => by simpa using hg p q e hp)
    have h2 := hg vs [] (by simp) hv
    unfold Good at h2
    simp only [append_nil] at h1
    exact h1.trans (h2.trans h5)

theorem good {m} (hm : 4 ≤ m) (D : ℕ) : ∀ {us vs : List ℕ} {x : ℕ}, us ≠ [] → W m (us ++ x :: vs) →
    x = phi m (us.headD 0) → (∃ k, k + D = m - 2 ∧ ¬ K m ((par m)^[k] (us ++ x :: vs))) →
    Good m x us vs := by
  induction D with
  | zero =>
    rintro us vs x _ h _ ⟨k, hk, hn⟩
    obtain rfl : k = m - 2 := by omega
    exact absurd (reach_K hm h) hn
  | succ D ih =>
    rintro us vs x hu h hx ⟨k, hk, hn⟩
    have hKw : ¬ K m (us ++ x :: vs) := by
      intro hc; apply hn; clear hk hn
      induction k with
      | zero => exact hc
      | succ k ih' => rw [Function.iterate_succ_apply']; exact K_par hm ih'
    obtain ⟨r, us, rfl⟩ := exists_cons_of_ne_nil hu
    simp only [headD_cons] at hx
    have hnd := h.nodup
    have hx3 : 3 ≤ x := by
      have := (W.phi_head hm (r := r) (w := us ++ x :: vs) (by simpa using h)).1
      omega
    have hxr : x ≠ r := by
      have := (W.phi_head hm (r := r) (w := us ++ x :: vs) (by simpa using h)).2.2
      omega
    have hnotin : x ∉ us ++ vs := by
      have := (nodup_middle (l₁ := r :: us) (l₂ := vs) (a := x)).1 hnd
      intro hc; exact (nodup_cons.1 this).1 (by simp at hc ⊢; tauto)
    have hsp : ¬ Special m (r :: us ++ x :: vs) := fun hs => hKw (special_K hm h hs)
    -- from just after `x` to `n`
    have s1 := sweep vs (r := r) (us := us ++ [x]) (ys := []) (by simpa using h)
      (fun z hz e => hnotin (by rw [hx, ← e]; simp [hz]))
    -- over `n`
    have s2 := m4 h hsp
    -- over the first letter
    have s3 : Conn (m + 1) (st m [] (r :: (us ++ x :: vs))) (st m [r] (us ++ x :: vs)) := by
      by_cases hr : 3 ≤ r ∧ r = phi m ((us ++ x :: vs).headD 0)
      · have := segEnd (us := []) (vs := us ++ x :: vs) hr.1 (by simpa using h) (by simpa using hr.2) (by
          intro p q e hp
          have hW : W m (p ++ r :: q) := by
            have := W.move (xs := []) (ys := us ++ x :: vs) (z := r) (xs' := p) (ys' := q)
              (by simpa using h) hr.1 (by simpa using e)
            exact this
          have hph : r = phi m (p.headD 0) := by
            obtain ⟨a, p, rfl⟩ := exists_cons_of_ne_nil hp
            rw [e] at hr; simpa using hr.2
          have hrp : r ∉ p := by
            intro hc; exact (nodup_append.1 hW.nodup).2.2 _ hc _ (by simp) rfl
          have := ih (us := p) (vs := q) (x := r) hp hW hph ⟨k + 1, by omega, by
            rw [Function.iterate_succ_apply, par_split hrp hp hph, ← e]; simpa using hn⟩
          simpa using this)
        simpa using this
      · have := m1 (xs := []) (z := r) (ys := us ++ x :: vs) (by simpa using h) (by simpa using hr)
        simpa using this
    -- up to `x`
    have s4 := sweep us (r := r) (us := []) (ys := x :: vs) (by simpa using h)
      (fun z hz e => hnotin (by rw [hx, ← e]; simp [hz]))
    unfold Good
    simp only [append_nil, nil_append, cons_append, append_assoc] at s1 s2 s3 s4 ⊢
    exact s1.trans (s2.trans (s3.trans s4))

/-- Excursions through a word outside `K` return. -/
theorem good' {m} (hm : 4 ≤ m) {us vs : List ℕ} {x : ℕ} (hu : us ≠ []) (h : W m (us ++ x :: vs))
    (hx : x = phi m (us.headD 0)) (hn : ¬ K m (us ++ x :: vs)) : Good m x us vs :=
  good hm (m - 2) hu h hx ⟨0, by omega, hn⟩

theorem split_eq {x : ℕ} {p q p' q' : List ℕ} (h : x ∉ p) (h' : x ∉ p')
    (e : p ++ x :: q = p' ++ x :: q') : p = p' ∧ q = q' := by
  induction p generalizing p' with
  | nil =>
    cases p' with
    | nil => simpa using e
    | cons a p' => simp at e; exact absurd e.1 (by simp at h'; exact h'.1)
  | cons a p ih =>
    cases p' with
    | nil => simp at e; exact absurd e.1.symm (by simp at h; exact h.1)
    | cons b p' =>
      simp at e h h'
      obtain ⟨h1, h2⟩ := ih h.2 h'.2 e.2
      exact ⟨by rw [e.1, h1], h2⟩

theorem W.notin {m x p q} (h : W m (p ++ x :: q)) : x ∉ p ∧ x ∉ q ∧ x ∉ p ++ q := by
  have := (nodup_cons.1 (nodup_middle.1 h.nodup)).1
  simp at this; simp; tauto

theorem rootB {m j x : ℕ} {u p q : List ℕ} (e : j :: u = p ++ x :: q) (hp : p ≠ [])
    (hx : x = phi m (p.headD 0)) (h : W m (p ++ x :: q)) :
    Conn (m + 1) (st m [j] u) (st m p (x :: q)) := by
  obtain ⟨a, p, rfl⟩ := exists_cons_of_ne_nil hp
  simp at e hx
  obtain ⟨rfl, rfl⟩ := e
  have := sweep p (r := j) (us := []) (ys := x :: q) (by simpa using h)
    (fun z hz e => h.notin.1 (by rw [hx, ← e]; simp [hz]))
  simpa using this

theorem AtoV {m x : ℕ} {p q : List ℕ} (hp : p ≠ [])
    (hx : x = phi m (p.headD 0)) (h : W m (p ++ x :: q)) :
    Conn (m + 1) (st m (p ++ [x]) q) (st m (p ++ x :: q) []) := by
  obtain ⟨a, p, rfl⟩ := exists_cons_of_ne_nil hp
  simp at hx
  have := sweep q (r := a) (us := p ++ [x]) (ys := []) (by simpa using h)
    (fun z hz e => h.notin.2.1 (by rw [hx, ← e]; exact hz))
  simpa using this

/-- In a pair, a member is good unless it is one of the words of `K`. -/
theorem member {m x : ℕ} {p q : List ℕ} (hm : 4 ≤ m) (h3 : 3 ≤ x) (h : W m (x :: (p ++ q)))
    (hp : p ≠ []) (hx : x = phi m (p.headD 0))
    (hK : K m (p ++ x :: q) → par m (p ++ x :: q) = x :: (p ++ q) → False) : Good m x p q := by
  have hW : W m (p ++ x :: q) := W.move (xs := []) h h3 (by simp)
  exact good' hm hp hW hx (fun k => hK k (par_split hW.notin.1 hp hx))

theorem headD_app {p q : List ℕ} (hp : p ≠ []) : (p ++ q).headD 0 = p.headD 0 := by
  obtain ⟨a, p, rfl⟩ := exists_cons_of_ne_nil hp; simp

section chains
variable {m : ℕ} (hm : 4 ≤ m)
include hm

theorem Wuc {j} (h3 : 3 ≤ j) (h : j ≤ m) : W m (j :: uC m j) := by
  rw [← c_root h]; exact W_c hm (m + 1 - j) j (by omega) h3
theorem Wuc' {j} (h3 : 3 ≤ j) (h : j ≤ m) : W m (uC m j ++ [j]) := by
  rw [← c_next (by omega)]; exact W_c hm (m - j) (j + 1) (by omega) (by omega)
theorem Wud {j} (h3 : 4 ≤ j) (h : j ≤ m) : W m (j :: (pD m j ++ qD j)) := by
  rw [← d_root h]; exact W_d hm (m + 1 - j) j (by omega) h3
theorem Wud' {j} (h3 : 3 ≤ j) (h : j ≤ m) : W m (pD m j ++ j :: qD j) := by
  rw [← d_next (by omega)]; exact W_d hm (m - j) (j + 1) (by omega) (by omega)
theorem Wul {j} (h3 : 3 ≤ j) (h : j ≤ m) : W m (j :: (pL m j ++ [1, 2])) := by
  rw [← L_root h]; exact W_L hm h3 h
theorem Wul' {j} (h3 : 3 ≤ j) (h : j ≤ m) : W m (pL m j ++ j :: [1, 2]) :=
  W.move (xs := []) (Wul hm h3 h) h3 (by simp)

/-! #### the rotations `c j` -/

theorem C1 {j} (h4 : 4 ≤ j) (h : j ≤ m) :
    Conn (m + 1) (st m [] (c m j)) (st m (c m (j + 1)) []) := by
  have hW := Wuc hm (by omega) h
  have hW' := Wuc' hm (by omega) h
  have := seg (m := m) (x := j) (by omega) (uC m j) (us := []) (vs := []) (uC_ne (by omega))
    (by simpa using hW) (by simpa using phi_uC (by omega) h) (by
      intro p q e hp hq
      simp only [nil_append, append_nil]
      refine member hm (by omega) (by rw [← e]; exact hW) hp
        (by rw [← headD_app (q := q) hp, ← e]; exact phi_uC (by omega) h) (fun hK hpar => ?_)
      rw [← e, ← c_root h] at hpar
      have h1 := K_child_c hm hK h4 h hpar
      rw [c_next (by omega)] at h1
      have hn : j ∉ uC m j := hW'.notin.1
      have := split_eq (by intro hc; apply hn; rw [e]; simp [hc]) hn h1
      exact hq this.2)
  rw [c_root h, c_next (by omega)]; simpa using this

theorem C2 {i} (h3 : 3 ≤ i) (h : i + 1 ≤ m) :
    Conn (m + 1) (st m (uC m (i + 1)) [i + 1]) (st m (uC m i) [i]) := by
  have h1 := m3 (Wuc' hm (j := i + 1) (by omega) h) (by omega) (phi_uC (by omega) h)
  refine h1.trans (rootB ?_ (uC_ne h3) (phi_uC h3 (by omega)) (Wuc' hm h3 (by omega)))
  rw [← c_root h, c_next (by omega)]

theorem C2a : Conn (m + 1) (st m (uC m 3) [3]) (st m (pL m m) (m :: [1, 2])) := by
  have h1 := m3 (Wuc' hm (j := 3) (by omega) (by omega)) (by omega) (phi_uC (by omega) (by omega))
  refine h1.trans (rootB ?_ (pL_ne hm (by omega) le_rfl) (pL_app hm (by omega) le_rfl) (Wul' hm (by omega) le_rfl))
  rw [← c_root (by omega), c3, L_top (by omega)]

theorem C2b : Conn (m + 1) (st m [] (c m (m + 1))) (st m (uC m m) [m]) := by
  have e : c m (m + 1) = 1 :: range' 2 (m - 1) := by
    unfold c; simp; rw [show m = (m - 1) + 1 by omega, range'_succ]; simp
  have hW := W_c hm 0 (m + 1) rfl (by omega)
  have h1 := m1 (m := m) (xs := []) (z := 1) (ys := range' 2 (m - 1)) (by simpa [e] using hW) (by omega)
  rw [e]
  refine h1.trans (rootB ?_ (uC_ne (by omega)) (phi_uC (by omega) le_rfl) (Wuc' hm (by omega) le_rfl))
  rw [← e, c_next (by omega)]

/-! #### the loop `L j` -/

theorem C3 {i} (h3 : 3 ≤ i) (h : i + 1 ≤ m) :
    Conn (m + 1) (st m (pL m (i + 1)) ((i + 1) :: [1, 2])) (st m (pL m i) (i :: [1, 2])) := by
  have hW := Wul hm (j := i + 1) (by omega) h
  have hn := (Wul' hm (j := i + 1) (by omega) h).notin
  have h1 := segEnd (m := m) (x := i + 1) (by omega) (Wul' hm (by omega) h) (phi_pL hm (by omega) h _) (by
    intro p q e hp
    have e2 : pL m (i + 1) ++ [1, 2] = (pL m (i + 1) ++ p) ++ q := by rw [e]; simp
    have hne := pL_ne hm (j := i + 1) (by omega) h
    refine member hm (by omega) (by rw [← e2]; exact hW) (by simp [hp])
      (by rw [headD_app hne]; exact pL_app hm (by omega) h) (fun hK hpar => ?_)
    rw [← e2, ← L_root h] at hpar
    have key : (pL m (i + 1) ++ p) ++ (i + 1) :: q ≠ pL m (i + 1) ++ (i + 1) :: [1, 2] := by
      intro e3
      have := split_eq (by intro hc; apply hn.2.2; rw [e2]; exact mem_append_left _ hc) hn.1 e3
      exact hp (by simpa using this.1)
    rcases K_child_L hm hK (by omega) h hpar with ⟨_, e3⟩ | ⟨e4, e3⟩ | ⟨e4, _⟩
    · rw [L_next (by omega)] at e3; exact key e3
    · refine key (e3.trans ?_)
      rw [L_top (by omega), e4]
    · omega)
  refine h1.trans (rootB ?_ (pL_ne hm h3 (by omega)) (pL_app hm h3 (by omega)) (Wul' hm h3 (by omega)))
  rw [← L_root h, L_next h3]

theorem C6 {i} (h3 : 3 ≤ i) (h : i ≤ m) :
    Conn (m + 1) (st m [] (L m i)) (st m (pL m i ++ i :: [1, 2]) []) := by
  have hW := Wul hm h3 h
  have hW' := Wul' hm h3 h
  have hne := pL_ne hm h3 h
  have h1 := seg (m := m) (x := i) h3 (pL m i) (us := []) (vs := [1, 2]) hne
    (by simpa using hW) (by simpa using phi_pL hm h3 h [1, 2]) (by
      intro p q e hp hq
      simp only [nil_append]
      have e2 : pL m i ++ [1, 2] = p ++ (q ++ [1, 2]) := by rw [e]; simp
      refine member hm h3 (by rw [← e2]; exact hW) hp
        (by rw [← headD_app (q := q) hp, ← e]; exact pL_app hm h3 h) (fun hK hpar => ?_)
      rw [← e2, ← L_root h] at hpar
      have hip : i ∉ p := by intro hc; apply hW'.notin.1; rw [e]; exact mem_append_left _ hc
      have hlt : p.length < (pL m i).length := by
        rw [e, length_append]; have := length_pos_of_ne_nil hq; omega
      have key : ∀ s t, i ∉ s → p ++ i :: (q ++ [1, 2]) = (pL m i ++ s) ++ i :: t → False := by
        intro s t hs e3
        have := (split_eq hip (by rw [mem_append]; exact fun hc => hc.elim hW'.notin.1 hs) e3).1
        rw [this, length_append] at hlt; omega
      rcases K_child_L hm hK h3 h hpar with ⟨_, e3⟩ | ⟨e4, e3⟩ | ⟨e4, e3 | e3⟩
      · rw [L_next h3] at e3; exact key [] [1, 2] (by simp) (by simpa using e3)
      · refine key [] [1, 2] (by simp) (e3.trans ?_)
        rw [L_top (by omega), append_nil, e4]
      · subst e4
        rw [show (4 : ℕ) = 3 + 1 from rfl, c_next (by omega), uC3] at e3
        exact key [1, 2] [] (by simp) (by simpa using e3)
      · subst e4
        rw [d4] at e3; exact key [1] [2] (by simp) (by simpa using e3))
  have h2 := AtoV hne (pL_app hm h3 h) hW'
  rw [L_root h]; exact (by simpa using h1 : Conn _ _ _).trans h2

theorem L_flat {j} (h4 : 4 ≤ j) (h : j ≤ m) : Conn (m + 1) (st m (L m j) []) (st m [] (L m j)) := by
  refine m4 (W_L hm (by omega) h) (fun hs => ?_)
  rcases special_form hm (W_L hm (by omega) h) hs with ⟨i, a, b, e⟩ | e
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [c3] at e; have := L_inj h (by omega) e; omega
    · exact c_ne_L a' e.symm
  · exact d_ne_L (by omega) e.symm

theorem C6' {i} (h3 : 3 ≤ i) (h : i ≤ m) : Conn (m + 1) (st m [] (L m 3)) (st m [] (L m i)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h3 with e | h4
    · rw [← e]; exact Conn.rfl'
    · refine (ih (by omega) (by omega)).trans ((C6 hm (by omega) (by omega)).trans ?_)
      rw [← L_next (by omega)]; exact L_flat hm (by omega) h

theorem C6'' : Conn (m + 1) (st m [] (L m 3)) (st m (L m 3) []) := by
  refine (C6' hm (by omega) le_rfl).trans ?_
  have := C6 hm (i := m) (by omega) le_rfl
  rwa [← L_top (by omega)] at this

theorem C3' {i} (h3 : 3 ≤ i) (h : i ≤ m) :
    Conn (m + 1) (st m (pL m i) (i :: [1, 2])) (st m (pL m 3) (3 :: [1, 2])) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h3 with e | h4
    · rw [← e]; exact Conn.rfl'
    · exact (C3 hm (by omega) h).trans (ih (by omega) (by omega))

theorem C2' {i} (h3 : 3 ≤ i) (h : i ≤ m) :
    Conn (m + 1) (st m (uC m i) [i]) (st m (uC m 3) [3]) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h3 with e | h4
    · rw [← e]; exact Conn.rfl'
    · exact (C2 hm (by omega) h).trans (ih (by omega) (by omega))

/-! #### the words `d j` -/

theorem d_flat {j} (h4 : 4 ≤ j) (h : j ≤ m) : Conn (m + 1) (st m (d m j) []) (st m [] (d m j)) := by
  have hW := W_d hm (m + 1 - j) j (by omega) h4
  refine m4 hW (fun hs => ?_)
  rcases special_form hm hW hs with ⟨i, a, b, e⟩ | e
  · rcases Nat.eq_or_lt_of_le a with rfl | a'
    · rw [c3] at e; exact d_ne_L h4 e
    · exact c_ne_d a' h4 e.symm
  · rw [d_root h] at e; simp [d] at e; omega

theorem C4 {j} (h4 : 4 ≤ j) (h : j ≤ m) :
    Conn (m + 1) (st m [] (d m j)) (st m (d m (j + 1)) []) := by
  have hW := Wud hm h4 h
  have hW' := Wud' hm (j := j) (by omega) h
  have h1 := seg (m := m) (x := j) (by omega) (pD m j) (us := []) (vs := qD j) pD_ne
    (by simpa using hW) (by simpa using phi_pD (by omega) h (qD j)) (by
      intro p q e hp hq
      simp only [nil_append]
      have e2 : pD m j ++ qD j = p ++ (q ++ qD j) := by rw [e]; simp
      refine member hm (by omega) (by rw [← e2]; exact hW) hp
        (by rw [← headD_app (q := q) hp, ← e]; exact pD_app (by omega) h) (fun hK hpar => ?_)
      rw [← e2, ← d_root h] at hpar
      have e3 := K_child_d hm hK h4 h hpar
      rw [d_next (by omega)] at e3
      have := (split_eq (by intro hc; apply hW'.notin.1; rw [e]; exact mem_append_left _ hc) hW'.notin.1 e3).1
      rw [this] at e; exact hq (by simpa using e))
  have h2 := AtoV pD_ne (pD_app (by omega) h) hW'
  rw [d_root h, d_next (by omega)]; exact (by simpa using h1 : Conn _ _ _).trans h2

theorem C4' {j} (h4 : 4 ≤ j) (h : j ≤ m + 1) :
    Conn (m + 1) (st m (d m 4) []) (st m (d m j) []) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h4 with e | h5
    · rw [← e]; exact Conn.rfl'
    · exact (ih (by omega) (by omega)).trans ((d_flat hm (by omega) (by omega)).trans (C4 hm (by omega) (by omega)))

theorem C5 {i} (h3 : 3 ≤ i) (h : i + 1 ≤ m) :
    Conn (m + 1) (st m (pD m (i + 1)) ((i + 1) :: qD (i + 1))) (st m (pD m i) (i :: qD i)) := by
  have hW := Wud hm (j := i + 1) (by omega) h
  have hn := (Wud' hm (j := i + 1) (by omega) h).notin
  have h1 := segEnd (m := m) (x := i + 1) (by omega) (Wud' hm (by omega) h) (phi_pD (by omega) h _) (by
    intro p q e hp
    have e2 : pD m (i + 1) ++ qD (i + 1) = (pD m (i + 1) ++ p) ++ q := by rw [e]; simp
    refine member hm (by omega) (by rw [← e2]; exact hW) (by simp [hp])
      (by rw [headD_app pD_ne]; exact pD_app (by omega) h) (fun hK hpar => ?_)
    rw [← e2, ← d_root h] at hpar
    have e3 := K_child_d hm hK (by omega) h hpar
    rw [d_next (by omega)] at e3
    have := split_eq (by intro hc; apply hn.2.2; rw [e2]; exact mem_append_left _ hc) hn.1 e3
    exact hp (by simpa using this.1))
  refine h1.trans (rootB ?_ pD_ne (pD_app h3 (by omega)) (Wud' hm h3 (by omega)))
  rw [← d_root h, d_next (by omega)]

theorem C5' {i} (h3 : 3 ≤ i) (h : i ≤ m) :
    Conn (m + 1) (st m (pD m i) (i :: qD i)) (st m (pD m 3) (3 :: qD 3)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h3 with e | h4
    · rw [← e]; exact Conn.rfl'
    · exact (C5 hm (by omega) h).trans (ih (by omega) (by omega))

theorem C5a : Conn (m + 1) (st m [] (d m (m + 1))) (st m (pD m m) (m :: qD m)) := by
  have hW := Wud' hm (j := m) (by omega) le_rfl
  rw [d_next (by omega)]
  have e : pD m m = [1] := by simp [pD]
  rw [e] at hW ⊢
  have := m1 (m := m) (xs := []) (z := 1) (ys := m :: qD m) (by simpa using hW) (by omega)
  simpa using this

/-- After `4 … m`, the three positions of 3 next to 1 and 2. -/
theorem C4a : Conn (m + 1) (st m (pL m 3) (3 :: [1, 2])) (st m (d m 4) []) := by
  have hW := Wul' hm (j := 3) (by omega) (by omega)
  have h1 := m2 (xs := pL m 3) (z := 3) (y := 1) (ys := [2]) hW (by omega) (phi_pL hm (by omega) (by omega) _)
  have hW' := Wud' hm (j := 3) (by omega) (by omega)
  have h2 := AtoV pD_ne (pD_app (by omega) (by omega)) hW'
  rw [← d_next (by omega)] at h2
  refine Conn.trans ?_ h2
  rw [pD3]; simpa [qD] using h1
theorem C5b : Conn (m + 1) (st m (pD m 3) (3 :: qD 3)) (st m (c m 4) []) := by
  have hW' := Wud' hm (j := 3) (by omega) (by omega)
  have h1 := m2 (xs := pD m 3) (z := 3) (y := 2) (ys := []) (by simpa [qD] using hW') (by omega) (phi_pD (by omega) (by omega) _)
  rw [show (4 : ℕ) = 3 + 1 from rfl, c_next (by omega), uC3]
  rw [pD3] at h1 ⊢; simpa [qD] using h1

/-! #### the last gluing -/

omit hm in
theorem special_c {j} (h1 : 1 ≤ j) (h : j ≤ m + 1) : Special m (c m j) := by
  left
  have : c m j = (range' 1 m).rotate (j - 1) := by
    rw [rotate_eq_drop_append_take (by simp; omega), drop_range', take_range'_le (by omega)]
    unfold c; congr 2 <;> omega
  rw [this]; exact (IsRotated.forall _ _)

theorem G1 {j} (h3 : 3 ≤ j) (h : j ≤ m) :
    Conn (m + 1) (st m (c m j) []) (st m [] (c m (j + 1))) := by
  have hW := W_c hm (m + 1 - j) j (by omega) h3
  have hs := (show W m (c m j ++ []) by simpa using hW).stack
  have := m5 (m := m) (y := j) (r := uC m j) (by simpa [st, c_root h] using hs)
    (by rw [← c_root h]; exact special_c (by omega) (by omega))
  rw [c_root h, c_next (by omega)]; simpa [st] using this

theorem c_top : c m (m + 1) = 1 :: range' 2 (m - 1) := by
  unfold c; simp; rw [show m = (m - 1) + 1 by omega, range'_succ]; simp
omit hm in
theorem d_top : d m (m + 1) = 1 :: (range' 2 (m - 1)).reverse := by simp [d]
theorem c_two : c m 2 = 2 :: (range' 3 (m - 2) ++ [1]) := by
  unfold c; rw [show m + 1 - 2 = (m - 2) + 1 by omega, range'_succ]; simp

theorem G2 : Conn (m + 1) (st m (c m (m + 1)) []) (st m (d m (m + 1)) []) := by
  have hs := (show W m (c m (m + 1) ++ []) by simpa using W_c hm 0 (m + 1) rfl (by omega)).stack
  have h1 := m5 (m := m) (y := 1) (r := range' 2 (m - 1)) (by simpa [st, c_top hm] using hs)
    (by rw [← c_top hm]; exact special_c (by omega) le_rfl)
  have hd := (show W m (d m (m + 1) ++ []) by simpa using W_d hm 0 (m + 1) rfl (by omega)).stack
  have h2 := conn_rev hd
  have e : (st m (d m (m + 1)) []).reverse = range' 2 (m - 1) ++ [1, m + 1] := by
    rw [d_top]; simp [st]
  rw [e] at h2
  refine Conn.trans ?_ h2.symm
  rw [c_top hm]; simpa [st] using h1

theorem G3 : Conn (m + 1) (st m [] (d m (m + 1))) (st m [] (c m 3)) := by
  have hd := (show W m ([] ++ d m (m + 1)) by simpa using W_d hm 0 (m + 1) rfl (by omega)).stack
  have h2 := conn_rev hd
  have e : (st m [] (d m (m + 1))).reverse = (m + 1) :: 2 :: (range' 3 (m - 2) ++ [1]) := by
    rw [d_top]; rw [show m - 1 = (m - 2) + 1 by omega, range'_succ]; simp [st]
  have hs := hd.reverse
  rw [e] at h2 hs
  refine h2.trans ?_
  have h1 := m5 (m := m) hs (by rw [← c_two hm]; exact special_c (by omega) (by omega))
  have e3 : c m 3 = range' 3 (m - 2) ++ [1, 2] := by unfold c; simp [range'_succ]
  rw [e3]; simpa [st] using h1

/-! #### everything on the special words is connected -/

theorem Hc {j} (h3 : 3 ≤ j) (h : j ≤ m + 1) :
    Conn (m + 1) (st m [] (c m j)) (st m [] (c m 3)) ∧ Conn (m + 1) (st m (c m j) []) (st m [] (c m 3)) := by
  have h30 : Conn (m + 1) (st m (c m 3) []) (st m [] (c m 3)) := by rw [c3]; exact (C6'' hm).symm
  have h4 : Conn (m + 1) (st m [] (c m 4)) (st m [] (c m 3)) ∧ Conn (m + 1) (st m (c m 4) []) (st m [] (c m 3)) :=
    ⟨(G1 hm le_rfl (by omega)).symm.trans h30,
      (C5b hm).symm.trans ((C5' hm (by omega) le_rfl).symm.trans ((C5a hm).symm.trans (G3 hm)))⟩
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge j 4 with h5 | h5
    · obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
      · exact ⟨Conn.rfl', h30⟩
      · exact h4
    · obtain ⟨a, b⟩ := ih (by omega) (by omega)
      exact ⟨(G1 hm (by omega) (by omega)).symm.trans b, (C1 hm h5 (by omega)).symm.trans a⟩

end chains

/-- Every cut of the circle `w` is connected to the base stack. -/
def All (m : ℕ) (w : List ℕ) : Prop := ∀ p q, w = p ++ q → Conn (m + 1) (st m p q) (st m [] (c m 3))

theorem all_of {m x : ℕ} {p q : List ℕ} (hp : p ≠ []) (hx : x = phi m (p.headD 0)) (h : W m (p ++ x :: q))
    (hU : Conn (m + 1) (st m [] (p ++ x :: q)) (st m [] (c m 3)))
    (hV : Conn (m + 1) (st m (p ++ x :: q) []) (st m [] (c m 3)))
    (hB : Conn (m + 1) (st m p (x :: q)) (st m [] (c m 3))) : All m (p ++ x :: q) := by
  intro s t e
  have hn := h.notin
  obtain ⟨r, p, rfl⟩ := exists_cons_of_ne_nil hp
  simp at hx
  cases s with
  | nil => simp at e; rw [← e]; simpa using hU
  | cons a s =>
    obtain rfl : r = a := by simp at e; exact e.1
    rcases append_eq_append_iff.1 e with ⟨s', e1, e2⟩ | ⟨s', e1, e2⟩
    · cases s' with
      | nil => simp at e1 e2; rw [← e2, e1]; exact hB
      | cons b s' =>
        simp at e2; obtain ⟨rfl, e2⟩ := e2
        have := sweep t (r := r) (us := s) (ys := []) (by rw [append_nil, ← e]; exact h)
          (fun z hz e => hn.2.1 (by rw [hx, ← e, e2]; simp [hz]))
        simp only [append_nil] at this
        rw [← e] at this; exact this.trans hV
    · have := sweep s' (r := r) (us := s) (ys := x :: q) (by rw [← e2, ← e]; exact h)
          (fun z hz e => hn.1 (by rw [hx, ← e, e1]; simp [hz]))
      rw [← e2, ← e1] at this; exact this.trans hB

theorem K_all {m} (hm : 4 ≤ m) {w} (h : K m w) : All m w := by
  have hBc : ∀ j, 3 ≤ j → j ≤ m → Conn (m + 1) (st m (uC m j) [j]) (st m [] (c m 3)) := fun j a b =>
    (C2' hm a b).trans ((C2' hm (by omega) le_rfl).symm.trans ((C2b hm).symm.trans (Hc hm (by omega) le_rfl).1))
  have hBL : ∀ j, 3 ≤ j → j ≤ m → Conn (m + 1) (st m (pL m j) (j :: [1, 2])) (st m [] (c m 3)) := fun j a b =>
    (C3' hm a b).trans ((C3' hm (by omega) le_rfl).symm.trans ((C2a hm).symm.trans (hBc 3 le_rfl (by omega))))
  have hBd : ∀ j, 3 ≤ j → j ≤ m → Conn (m + 1) (st m (pD m j) (j :: qD j)) (st m [] (c m 3)) := fun j a b =>
    (C5' hm a b).trans ((C5' hm (by omega) le_rfl).symm.trans ((C5a hm).symm.trans (G3 hm)))
  have hVd : ∀ j, 4 ≤ j → j ≤ m + 1 → Conn (m + 1) (st m (d m j) []) (st m [] (c m 3)) := fun j a b =>
    (C4' hm a b).symm.trans ((C4' hm (by omega) le_rfl).trans ((G2 hm).symm.trans (Hc hm (by omega) le_rfl).2))
  have hUL : ∀ j, 3 ≤ j → j ≤ m → Conn (m + 1) (st m [] (L m j)) (st m [] (c m 3)) := fun j a b => by
    rw [c3]; exact (C6' hm a b).symm
  rcases h with ⟨j, a, b, rfl⟩ | ⟨j, a, b, rfl⟩ | ⟨j, a, b, rfl⟩
  · have := Hc hm (j := j + 1) (by omega) (by omega)
    rw [c_next (by omega)] at this ⊢
    exact all_of (uC_ne a) (phi_uC a b) (Wuc' hm a b) this.1 this.2 (hBc j a b)
  · have hV := hVd (j + 1) (by omega) (by omega)
    have hU : Conn (m + 1) (st m [] (d m (j + 1))) (st m [] (c m 3)) := by
      rcases Nat.eq_or_lt_of_le b with rfl | b'
      · exact G3 hm
      · exact (d_flat hm (by omega) b').symm.trans hV
    rw [d_next (by omega)] at hU hV ⊢
    exact all_of pD_ne (pD_app a b) (Wud' hm a b) hU hV (hBd j a b)
  · have hU := hUL j a b
    rcases Nat.eq_or_lt_of_le a with rfl | a'
    · have hV := (C6'' hm).symm.trans hU
      rw [L_top (by omega)] at hU hV ⊢
      exact all_of (pL_ne hm (by omega) le_rfl) (pL_app hm (by omega) le_rfl) (Wul' hm (by omega) le_rfl) hU hV
        (hBL m (by omega) le_rfl)
    · have hV := (L_flat hm a' b).trans hU
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      rw [L_next (by omega)] at hU hV ⊢
      exact all_of (pL_ne hm (by omega) (by omega)) (pL_app hm (by omega) (by omega)) (Wul' hm (by omega) (by omega))
        hU hV (hBL j (by omega) (by omega))

/-- If every cut of the parent is connected to the base, so is every cut of the word. -/
theorem down {m} (hm : 4 ≤ m) {w} (h : W m w) (ha : All m (par m w)) : All m w := by
  by_cases hK : K m w
  · exact K_all hm hK
  cases w with
  | nil => have := h.length; simp at this; omega
  | cons r w =>
    obtain ⟨h3, hb, hr⟩ := h.phi_head hm
    generalize hx : phi m r = x at *
    obtain ⟨p0, q0, e⟩ := append_of_mem (h.mem.2 ⟨by omega, hb⟩ : x ∈ r :: w)
    have hp0 : p0 ≠ [] := by rintro rfl; simp at e; exact hr e.1.symm
    have hh : p0.headD 0 = r := by
      obtain ⟨a, p, rfl⟩ := exists_cons_of_ne_nil hp0; simp at e; simp [e.1]
    rw [e] at h ha hK ⊢
    rw [par_split h.notin.1 hp0 (by rw [hh, hx])] at ha
    have hroot : W m (x :: (p0 ++ q0)) := h.move (xs' := []) h3 (by simp)
    have key : ∀ p q, p0 ++ q0 = p ++ q → p ≠ [] →
        Conn (m + 1) (st m (p ++ [x]) q) (st m [] (c m 3)) ∧ Conn (m + 1) (st m p (x :: q)) (st m [] (c m 3)) := by
      intro p
      induction p using List.reverseRecOn with
      | nil => intro q _ h; exact absurd rfl h
      | append_singleton p v ih =>
        intro q e2 _
        have hB : Conn (m + 1) (st m p (x :: v :: q)) (st m [] (c m 3)) := by
          by_cases hp : p = []
          · subst hp; exact ha [] _ (by simp [e2])
          · exact (ih (v :: q) (by simp [e2]) hp).2
        have hhd : (p ++ [v]).headD 0 = r := by
          rw [← headD_app (q := q) (by simp), ← e2, headD_app hp0, hh]
        have hWp : W m (p ++ x :: v :: q) := hroot.move (xs := []) h3 (by simp [e2])
        have hWq : W m ((p ++ [v]) ++ x :: q) := hroot.move (xs := []) h3 (by simp [e2])
        have h1 := m2 hWp h3 (by
          have : p ++ v :: q = (p ++ [v]) ++ q := by simp
          rw [this, headD_app (by simp), hhd, hx])
        have hA : Conn (m + 1) (st m (p ++ [v] ++ [x]) q) (st m [] (c m 3)) := by
          simpa using h1.symm.trans hB
        refine ⟨hA, ?_⟩
        by_cases hKv : K m ((p ++ [v]) ++ x :: q)
        · exact K_all hm hKv _ _ rfl
        · exact (good' hm (by simp) hWq (by rw [hhd, hx]) hKv).symm.trans hA
    obtain ⟨hA, hB⟩ := key p0 q0 rfl hp0
    have hxp : x = phi m (p0.headD 0) := by rw [hh, hx]
    have hV := (AtoV hp0 hxp h).symm.trans hA
    have hU := (m4 h (fun hs => hK (special_K hm h hs))).symm.trans hV
    exact all_of hp0 hxp h hU hV hB

theorem all_words {m} (hm : 4 ≤ m) {w} (h : W m w) : All m w := by
  have : ∀ t w, W m w → K m ((par m)^[t] w) → All m w := by
    intro t; induction t with
    | zero => intro w _ hK; exact K_all hm hK
    | succ t ih => intro w h hK; exact down hm h (ih _ (h.par hm) (by simpa using hK))
  exact this _ w h (reach_K hm h)

/-- All stacks are connected by the flips that the rule uses. -/
theorem connected {m} (hm : 4 ≤ m) {p} (h : IsStack (m + 1) p) : Conn (m + 1) p (st m [] (c m 3)) := by
  have hmem : m + 1 ∈ p := by rw [h.mem_iff]; simp
  obtain ⟨ys, xs, rfl⟩ := append_of_mem hmem
  have hr : range' 1 (m + 1) = range' 1 m ++ [m + 1] := by rw [range'_1_concat, Nat.add_comm]
  have hp : xs ++ ys ~ range' 1 m := by
    have h1 : (m + 1) :: (ys ++ xs) ~ (m + 1) :: range' 1 m :=
      perm_middle.symm.trans (h.trans (by rw [hr]; exact perm_append_singleton _ _))
    exact perm_append_comm.trans h1.cons_inv
  have hf : (xs ++ ys).filter (· ≤ 2) ~ [1, 2] := by
    refine (hp.filter _).trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m by omega)
    simp only [range'_succ, filter_cons]
    rw [filter_eq_nil_iff.2 (by intro x; simp; omega)]; simp
  have h2 : (xs ++ ys).filter (· ≤ 2) = [1, 2] ∨ (xs ++ ys).filter (· ≤ 2) = [2, 1] := by
    generalize (xs ++ ys).filter (· ≤ 2) = f at hf
    have hl := hf.length_eq
    match f, hl with
    | [a, b], _ =>
      have ha := hf.mem_iff (a := a); have hb := hf.mem_iff (a := b)
      have hn := hf.nodup_iff.2 (by simp)
      simp at ha hb hn; simp; omega
  rcases h2 with h2 | h2
  · exact all_words hm ⟨hp, h2⟩ xs ys rfl
  · refine (conn_rev h).trans ?_
    have hW : W m (ys.reverse ++ xs.reverse) := by
      rw [← reverse_append]
      exact ⟨(reverse_perm _).trans hp, by rw [filter_reverse, h2]; rfl⟩
    have := all_words hm hW ys.reverse xs.reverse rfl
    simpa [st] using this

/-! ## Two connected fixed-point-free involutions give one cycle -/

section Alt
variable {X : Type*} [Fintype X] [DecidableEq X] (a b : X → X)

/-- Apply `a`, `b`, `a`, `b`, … -/
def alt (x : X) : ℕ → X
  | 0 => x
  | i + 1 => if i % 2 = 0 then a (alt x i) else b (alt x i)

variable {a b} (ha : Function.Involutive a) (hb : Function.Involutive b)
  (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x)

omit [Fintype X] [DecidableEq X] in
theorem alt_even (x : X) (i : ℕ) : alt a b x (2 * i) = (b ∘ a)^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, Function.iterate_succ_apply', ← ih]
    simp [alt]

omit [Fintype X] [DecidableEq X] in
theorem alt_odd (x : X) (i : ℕ) : alt a b x (2 * i + 1) = a ((b ∘ a)^[i] x) := by
  rw [← alt_even]; simp [alt]

include ha hb fa fb in
omit [Fintype X] [DecidableEq X] in
theorem no_flip (k : ℕ) : ∀ z, (b ∘ a)^[k] z ≠ a z := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro z h
    match k with
    | 0 => exact fa z h.symm
    | 1 => exact fb (a z) h
    | k + 2 =>
      rw [Function.iterate_succ_apply'] at h
      apply ih k (by omega) (b (a z))
      have h1 : a (b ((b ∘ a) ((b ∘ a)^[k + 1] z))) = a (b (a z)) := by rw [h]
      simp only [Function.comp_apply, hb _, ha _] at h1
      rw [← h1, Function.iterate_succ_apply]; rfl

include ha hb fa fb in
omit [DecidableEq X] in
theorem alt_cycle (hc : ∀ x y : X, Relation.EqvGen (fun x y => y = a x ∨ y = b x) x y) (x : X) :
    alt a b x (Fintype.card X) = x ∧ (∀ y, ∃! i, i < Fintype.card X ∧ alt a b x i = y) := by
  classical
  set T := b ∘ a with hT
  have hTi : Function.Injective T := hb.injective.comp ha.injective
  have hper : ∀ z, 0 < Function.minimalPeriod T z := fun z =>
    Function.minimalPeriod_pos_of_mem_periodicPts (hTi.mem_periodicPts z)
  set o := Function.minimalPeriod T x with ho
  have hback : ∀ z, ∃ k, T^[k] (T z) = z := fun z =>
    ⟨Function.minimalPeriod T z - 1, by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (hper z)]
      exact Function.iterate_minimalPeriod⟩
  -- the states reached
  let S : X → Prop := fun y => (∃ i, T^[i] x = y) ∨ (∃ i, T^[i] x = a y)
  have hSa : ∀ y, S y → S (a y) := by
    rintro y (h | h)
    · exact .inr (by simpa [ha y] using h)
    · exact .inl h
  have hSb : ∀ y, S y → S (b y) := by
    rintro y (⟨i, h⟩ | ⟨i, h⟩)
    · right
      obtain ⟨k, hk⟩ := hback (a (b y))
      have e : T (a (b y)) = y := by simp [hT, ha _, hb _]
      rw [e] at hk
      exact ⟨k + i, by rw [Function.iterate_add_apply, h, hk]⟩
    · left
      exact ⟨i + 1, by rw [Function.iterate_succ_apply', h]; simp [hT, ha _]⟩
  have hiff : ∀ y z, Relation.EqvGen (fun x y => y = a x ∨ y = b x) y z → (S y ↔ S z) := by
    intro y z h
    induction h with
    | rel y z h =>
      rcases h with rfl | rfl
      · exact ⟨hSa y, fun h => by simpa [ha y] using hSa _ h⟩
      · exact ⟨hSb y, fun h => by simpa [hb y] using hSb _ h⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  have hall : ∀ y, S y := fun y => (hiff x y (hc x y)).1 (.inl ⟨0, rfl⟩)
  have hinj : ∀ i j, i < 2 * o → j < 2 * o → alt a b x i = alt a b x j → i = j := by
    have base : ∀ i j, i < o → j < o → T^[i] x = T^[j] x → i = j := fun i j hi hj h =>
      Function.iterate_injOn_Iio_minimalPeriod hi hj h
    have cross : ∀ i j, T^[i] x ≠ a (T^[j] x) := by
      intro i j h
      -- write `T^[i] x` as a forward iterate of `T^[j] x`
      have hp : T^[j * o] x = x := by
        have : Function.IsPeriodicPt T (j * o) x := (Function.isPeriodicPt_minimalPeriod T x).const_mul j
        exact this
      have hle : j ≤ j * o := Nat.le_mul_of_pos_right j (hper x)
      refine no_flip ha hb fa fb (i + (j * o - j)) (T^[j] x) ?_
      rw [← h, ← hT, ← Function.iterate_add_apply, show i + (j * o - j) + j = i + j * o by omega,
        Function.iterate_add_apply, hp]
    intro i j hi hj h
    rcases Nat.even_or_odd' i with ⟨i, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨j, rfl | rfl⟩
    · rw [alt_even, alt_even] at h; rw [base i j (by omega) (by omega) h]
    · rw [alt_even, alt_odd] at h; exact absurd h (cross i j)
    · rw [alt_even, alt_odd] at h; exact absurd h.symm (cross j i)
    · rw [alt_odd, alt_odd] at h; rw [base i j (by omega) (by omega) (ha.injective h)]
  have hsurj : ∀ y, ∃ i, i < 2 * o ∧ alt a b x i = y := by
    intro y
    rcases hall y with ⟨i, h⟩ | ⟨i, h⟩
    · refine ⟨2 * (i % o), by have : i % o < o := Nat.mod_lt i (hper x); omega, ?_⟩
      rw [alt_even, ← h]; exact Function.iterate_mod_minimalPeriod_eq
    · refine ⟨2 * (i % o) + 1, by have : i % o < o := Nat.mod_lt i (hper x); omega, ?_⟩
      have h1 : T^[i % o] x = T^[i] x := Function.iterate_mod_minimalPeriod_eq
      rw [alt_odd, ← hT, h1, h, ha y]
  have hcard : Fintype.card X = 2 * o := by
    have : Function.Bijective (fun i : Fin (2 * o) => alt a b x i) :=
      ⟨fun i j h => Fin.ext (hinj i j i.2 j.2 h), fun y => by
        obtain ⟨i, hi, h⟩ := hsurj y; exact ⟨⟨i, hi⟩, h⟩⟩
    simpa using (Fintype.card_of_bijective this).symm
  rw [hcard]
  refine ⟨by rw [alt_even]; exact Function.iterate_minimalPeriod, fun y => ?_⟩
  obtain ⟨i, hi, h⟩ := hsurj y
  exact ⟨i, ⟨hi, h⟩, fun j hj => hinj j i hj.1 hi (hj.2.trans h.symm)⟩
end Alt

/-! ## The rule's flip is an involution -/

theorem filter12 {m} (hm : 2 ≤ m) {l : List ℕ} (h : l ~ range' 1 m) :
    l.filter (· ≤ 2) = [1, 2] ∨ l.filter (· ≤ 2) = [2, 1] := by
  have hf : l.filter (· ≤ 2) ~ [1, 2] := by
    refine (h.filter _).trans ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [range'_succ, filter_cons]
    rw [filter_eq_nil_iff.2 (by intro x; simp; omega)]; simp
  generalize l.filter (· ≤ 2) = f at hf
  have hl := hf.length_eq
  match f, hl with
  | [a, b], _ =>
    have ha := hf.mem_iff (a := a); have hb := hf.mem_iff (a := b)
    have h1 := hf.nodup_iff.2 (by simp)
    simp at ha hb h1; simp; omega

/-- Shape of a stack whose bottom value is not `n`. -/
theorem shape {m x} (hm : 2 ≤ m) {q : List ℕ} (h : IsStack (m + 1) (q ++ [x])) (hx : x ≠ m + 1) (h3 : 3 ≤ x) :
    ∃ ys xs, q = ys ++ (m + 1) :: xs ∧ m + 1 ∉ ys ∧ m + 1 ∉ xs ∧
      ((xs ++ ys).filter (· ≤ 2) = [1, 2] ∨ (xs ++ ys).filter (· ≤ 2) = [2, 1]) := by
  have hmem : m + 1 ∈ q := by
    have : m + 1 ∈ q ++ [x] := by rw [h.mem_iff]; simp
    simp at this; rcases this with h | h
    · exact h
    · exact absurd h.symm hx
  obtain ⟨ys, xs, rfl⟩ := append_of_mem hmem
  have hn : m + 1 ∉ ys ++ xs := by
    have h1 : (ys ++ (m + 1) :: xs).Nodup := (nodup_append.1 h.nodup).1
    exact (nodup_cons.1 (nodup_middle.1 h1)).1
  simp at hn
  refine ⟨ys, xs, rfl, hn.1, hn.2, ?_⟩
  have hr : range' 1 (m + 1) = range' 1 m ++ [m + 1] := by rw [range'_1_concat, Nat.add_comm]
  have h1 : (m + 1) :: (x :: (xs ++ ys)) ~ (m + 1) :: range' 1 m := by
    refine Perm.trans ?_ (h.trans (by rw [hr]; exact perm_append_singleton _ _))
    refine Perm.trans ?_ (perm_append_singleton x _).symm
    refine (Perm.swap _ _ _).trans (Perm.cons x ?_)
    exact (Perm.cons _ perm_append_comm).trans perm_middle.symm
  have := filter12 hm h1.cons_inv
  rwa [filter_cons_of_neg (by simp; omega)] at this

theorem InS_reverse {m x} (hm : 2 ≤ m) {q : List ℕ} (h : IsStack (m + 1) (q ++ [x])) :
    InS (m + 1) x q.reverse ↔ InS (m + 1) x q := by
  unfold InS
  split
  · rw [reverse_reverse]; exact or_comm
  · rename_i hx
    refine and_congr_right fun h3 => ?_
    obtain ⟨ys, xs, rfl, h1, h2, ho⟩ := shape hm h hx h3
    have e : (ys ++ (m + 1) :: xs).reverse = xs.reverse ++ (m + 1) :: ys.reverse := by simp
    rw [e, word_eq (by simpa using h2), word_eq h1, ← reverse_append, filter_reverse]
    rcases ho with ho | ho <;> rw [ho] <;> simp

theorem InS_rotate {m x y} (hm : 2 ≤ m) {q : List ℕ} (h : IsStack (m + 1) (y :: q ++ [x])) :
    InS (m + 1) x (q ++ [y]) ↔ InS (m + 1) x (y :: q) := by
  have r1 : (q ++ [y]) ~r (y :: q) := by
    have : (y :: q).rotate 1 = q ++ [y] := by simp
    rw [← this]; exact IsRotated.forall _ _
  unfold InS
  split
  · exact or_congr ⟨fun h => r1.symm.trans h, fun h => r1.trans h⟩
      ⟨fun h => r1.reverse.symm.trans h, fun h => r1.reverse.trans h⟩
  · rename_i hx
    refine and_congr_right fun h3 => ?_
    obtain ⟨ys, xs, e, h1, h2, ho⟩ := shape hm h hx h3
    rw [e]
    cases ys with
    | nil =>
      simp at e; obtain ⟨rfl, rfl⟩ := e
      rw [word_eq h2, word_eq h1]; simp
    | cons z ys =>
      simp at e; obtain ⟨rfl, rfl⟩ := e
      have e2 : ys ++ (m + 1) :: xs ++ [y] = ys ++ (m + 1) :: (xs ++ [y]) := by simp
      rw [e2, word_eq (by simp at h1; exact h1.2), word_eq h1]; simp

theorem rev_ne {l : List ℕ} (h : l.Nodup) (h2 : 2 ≤ l.length) : l.reverse ≠ l := by
  intro e
  match l, h2 with
  | a :: b :: t, _ =>
    have h1 := congrArg (·.head?) e
    simp only [head?_reverse, head?_cons] at h1
    have : a ∈ b :: t := by
      rw [getLast?_cons_cons] at h1; exact mem_of_getLast? h1
    exact (nodup_cons.1 h).1 this

theorem two_last {n} (hn : 5 ≤ n) {p} (h : IsStack n p) : ∃ q y x, p = q ++ [y, x] := by
  have hl := h.length
  rcases eq_nil_or_concat p with rfl | ⟨p, x, rfl⟩
  · simp at hl; omega
  · rcases eq_nil_or_concat p with rfl | ⟨p, y, rfl⟩
    · simp at hl; omega
    · exact ⟨p, y, x, by simp⟩

theorem ruleFlip_cases {n} {q y x} (h : IsStack n (q ++ [y, x])) :
    (InS n x (q ++ [y]) ∧ ruleFlip n (q ++ [y, x]) = q.reverse ++ [y, x]) ∨
    (¬ InS n x (q ++ [y]) ∧ ruleFlip n (q ++ [y, x]) = (y :: q.reverse) ++ [x]) := by
  by_cases hS : InS n x (q ++ [y])
  · exact .inl ⟨hS, ruleFlip_on h.length hS⟩
  · refine .inr ⟨hS, ?_⟩
    have e : q ++ [y, x] = (q ++ [y]) ++ [x] := by simp
    rw [e, ruleFlip_off (by rw [← e]; exact h.length) hS]; simp

theorem ruleFlip_stack {n} (hn : 5 ≤ n) {p} (h : IsStack n p) : IsStack n (ruleFlip n p) := by
  obtain ⟨q, y, x, rfl⟩ := two_last hn h
  refine Perm.trans ?_ h
  rcases ruleFlip_cases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  · exact (reverse_perm q).append_right _
  · have : q ++ [y, x] = (q ++ [y]) ++ [x] := by simp
    rw [this]; refine Perm.append_right _ ?_
    have := reverse_perm (q ++ [y]); simpa using this

theorem ruleFlip_invol {n} (hn : 5 ≤ n) {p} (h : IsStack n p) : ruleFlip n (ruleFlip n p) = p := by
  have h' := ruleFlip_stack hn h
  obtain ⟨q, y, x, rfl⟩ := two_last hn h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have e0 : q ++ [y, x] = (q ++ [y]) ++ [x] := by simp
  have key : InS (m + 1) x (y :: q.reverse) ↔ InS (m + 1) x (q ++ [y]) := by
    have := InS_reverse (m := m) (by omega) (q := q ++ [y]) (x := x) (by rw [← e0]; exact h)
    simpa using this
  have hs2 : IsStack (m + 1) (y :: q.reverse ++ [x]) := by
    refine Perm.trans ?_ h
    rw [e0]; refine Perm.append_right _ ?_
    have := reverse_perm (q ++ [y]); simpa using this
  rcases ruleFlip_cases h with ⟨hS, e⟩ | ⟨hS, e⟩ <;> rw [e] at h' ⊢
  · rw [ruleFlip_on h'.length ((InS_rotate (by omega) hs2).2 (key.2 hS))]; simp
  · rw [ruleFlip_off h'.length (fun c => hS (key.1 c))]; simp

theorem ruleFlip_ne {n} (hn : 5 ≤ n) {p} (h : IsStack n p) : ruleFlip n p ≠ p := by
  obtain ⟨q, y, x, rfl⟩ := two_last hn h
  have hl := h.length
  simp at hl
  rcases ruleFlip_cases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> intro c
  · exact rev_ne (nodup_append.1 h.nodup).1 (by omega) (append_cancel_right c)
  · have e0 : q ++ [y, x] = (q ++ [y]) ++ [x] := by simp
    rw [e0] at c h
    refine rev_ne (l := q ++ [y]) (nodup_append.1 h.nodup).1 (by simp; omega) ?_
    simpa using append_cancel_right c

theorem flip_all {n} {p} (h : IsStack n p) : flip n p = p.reverse := by
  have := h.length
  simp [flip, ← this]

/-! ## The theorem -/

/-- The stacks of `n` pancakes. -/
abbrev Stack (n : ℕ) := {p : List ℕ // IsStack n p}

noncomputable instance (n : ℕ) : Fintype (Stack n) :=
  Fintype.ofFinset (range' 1 n).permutations.toFinset (fun p => by
    rw [mem_toFinset, mem_permutations]; rfl)

theorem card_stack (n : ℕ) : Fintype.card (Stack n) = n.factorial := by
  refine (Fintype.card_ofFinset _ _).trans ?_
  rw [toFinset_card_of_nodup (nodup_permutations _ nodup_range'), length_permutations]
  simp

theorem big3_core {n} (hn : 5 ≤ n) {p} (hp : IsStack n p) :
    (∀ i, IsStack n (walk n p i)) ∧ walk n p n.factorial = p ∧
      ∀ q, IsStack n q → ∃! i, i < n.factorial ∧ walk n p i = q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  let a : Stack (m + 1) → Stack (m + 1) := fun p => ⟨p.1.reverse, p.2.reverse⟩
  let b : Stack (m + 1) → Stack (m + 1) := fun p => ⟨ruleFlip (m + 1) p.1, ruleFlip_stack hn p.2⟩
  have hw : ∀ i, walk (m + 1) p i = (alt a b ⟨p, hp⟩ i).1 := by
    intro i; induction i with
    | zero => rfl
    | succ i ih =>
      unfold walk alt
      split
      · rw [ih, flip_all (alt a b ⟨p, hp⟩ i).2]
      · rw [ih]
  have hconn : ∀ x y : Stack (m + 1), Relation.EqvGen (fun x y => y = a x ∨ y = b x) x y := by
    have lift : ∀ x y, Conn (m + 1) x y → ∀ (hx : IsStack (m + 1) x) (hy : IsStack (m + 1) y),
        Relation.EqvGen (fun x y => y = a x ∨ y = b x) (⟨x, hx⟩ : Stack (m + 1)) ⟨y, hy⟩ := by
      have pres : ∀ x y, Conn (m + 1) x y → (IsStack (m + 1) x ↔ IsStack (m + 1) y) := by
        intro x y h
        induction h with
        | rel x y h =>
          cases h with
          | all h => exact ⟨fun _ => h.reverse, fun _ => h⟩
          | rule h => exact ⟨fun _ => ruleFlip_stack hn h, fun _ => h⟩
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
      intro x y h
      induction h with
      | rel x y h =>
        intro hx hy
        cases h with
        | all h => exact .rel _ _ (.inl rfl)
        | rule h => exact .rel _ _ (.inr rfl)
      | refl => intro _ _; exact .refl _
      | symm _ _ _ ih => intro hx hy; exact .symm _ _ (ih hy hx)
      | trans x y z h1 _ i1 i2 =>
        intro hx hz
        have hy := (pres _ _ h1).1 hx
        exact .trans _ _ _ (i1 hx hy) (i2 hy hz)
    intro x y
    exact lift _ _ ((connected (by omega) x.2).trans (connected (by omega) y.2).symm) x.2 y.2
  have main := alt_cycle (a := a) (b := b) (fun x => Subtype.ext (by simp [a]))
    (fun x => Subtype.ext (ruleFlip_invol hn x.2))
    (fun x h => rev_ne x.2.nodup (by rw [x.2.length]; omega) (congrArg Subtype.val h))
    (fun x h => ruleFlip_ne hn x.2 (congrArg Subtype.val h)) hconn ⟨p, hp⟩
  rw [card_stack] at main
  refine ⟨fun i => by rw [hw]; exact (alt a b ⟨p, hp⟩ i).2, by rw [hw, main.1], fun q hq => ?_⟩
  obtain ⟨i, ⟨hi, h⟩, hu⟩ := main.2 ⟨q, hq⟩
  exact ⟨i, ⟨hi, by rw [hw, h]⟩, fun j hj => hu j ⟨hj.1, Subtype.ext (by rw [← hw]; exact hj.2)⟩⟩

/-- **The rule works for every `n ≥ 5`.** Starting from any stack `p`, the walk returns to `p` after
`n!` flips, and it visits every stack exactly once on the way. -/
theorem rule_visits_every_stack {n : ℕ} (hn : 5 ≤ n) {p : List ℕ} (hp : IsStack n p) :
    walk n p n.factorial = p ∧
      ∀ q, IsStack n q → ∃! i, i < n.factorial ∧ walk n p i = q :=
  (big3_core hn hp).2

/-- Every step of the walk is a flip of length `n`, `n - 1` or `n - 2`. -/
theorem walk_uses_big3 (n : ℕ) (p : List ℕ) (i : ℕ) :
    walk n p (i + 1) = flip n (walk n p i) ∨ walk n p (i + 1) = flip (n - 1) (walk n p i) ∨
      walk n p (i + 1) = flip (n - 2) (walk n p i) := by
  have e : walk n p (i + 1) = if i % 2 = 0 then flip n (walk n p i) else ruleFlip n (walk n p i) := rfl
  rw [e]; split
  · exact .inl rfl
  · unfold ruleFlip; split
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)

/-! ## The same result as a Hamilton cycle, including `n = 4` -/

/-- The Big-3 pancake network: two stacks are joined when one flip of length `n`, `n - 1` or `n - 2`
turns one into the other. -/
def big3Graph (n : ℕ) : SimpleGraph (Stack n) :=
  SimpleGraph.fromRel fun p q => q.1 = flip n p.1 ∨ q.1 = flip (n - 1) p.1 ∨ q.1 = flip (n - 2) p.1

section Ham
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The walk through `f k, f (k+1), …, f (k+i)`. -/
def seqWalk (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k : ℕ) : ∀ i, G.Walk (f k) (f (k + i))
  | 0 => .nil
  | i + 1 => (seqWalk f hf k i).concat (hf (k + i))

omit [Fintype V] [DecidableEq V] in
theorem seqWalk_support (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k i : ℕ) :
    (seqWalk f hf k i).support = (range' k (i + 1)).map f := by
  induction i with
  | zero => simp [seqWalk]
  | succ i ih => rw [seqWalk, SimpleGraph.Walk.support_concat, ih, range'_1_concat (n := i + 1)]; simp

omit [Fintype V] [DecidableEq V] in
theorem seqWalk_edges (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k i : ℕ) :
    (seqWalk f hf k i).edges = (range' k i).map fun j => s(f j, f (j + 1)) := by
  induction i with
  | zero => simp [seqWalk]
  | succ i ih => rw [seqWalk, SimpleGraph.Walk.edges_concat, ih, range'_1_concat]; simp [show k + (i + 1) = k + i + 1 by omega]

theorem ham_of_seq (f : ℕ → V) (N : ℕ) (hN : 3 ≤ N) (hcard : Fintype.card V = N)
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) (hclose : f N = f 0)
    (hinj : ∀ i j, i < N → j < N → f i = f j → i = j) :
    ∃ w : G.Walk (f 0) (f 0), w.IsHamiltonianCycle := by
  have hinj' : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → f i = f j → i = j := by
    intro i j h1 h2 h3 h4 h
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2 <;> rcases Nat.eq_or_lt_of_le h4 with rfl | h4
    · rfl
    · rw [hclose] at h; have := hinj _ _ (by omega) h4 h; omega
    · rw [hclose] at h; have := hinj _ _ h2 (by omega) h; omega
    · exact hinj _ _ h2 h4 h
  have e : f (1 + (N - 1)) = f 0 := by rw [show 1 + (N - 1) = N by omega, hclose]
  let q : G.Walk (f 1) (f 0) := (seqWalk f hf 1 (N - 1)).copy rfl e
  have hqs : q.support = (range' 1 N).map f := by
    simp only [q, SimpleGraph.Walk.support_copy, seqWalk_support]
    rw [show N - 1 + 1 = N by omega]
  have hqe : q.edges = (range' 1 (N - 1)).map fun j => s(f j, f (j + 1)) := by
    simp only [q, SimpleGraph.Walk.edges_copy, seqWalk_edges]
  have hnd : q.support.Nodup := by
    rw [hqs]; refine Nodup.map_on ?_ nodup_range'
    intro i hi j hj h
    simp at hi hj
    exact hinj' i j (by omega) (by omega) (by omega) (by omega) h
  have hpath : q.IsPath := SimpleGraph.Walk.isPath_def _ |>.2 hnd
  refine ⟨.cons (hf 0) q, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hpath, ?_⟩
    rw [hqe]
    intro hc
    simp only [mem_map, mem_range'_1, Sym2.eq_iff] at hc
    obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hc
    · have := hinj _ _ (by omega) (by omega) h1; omega
    · have := hinj _ _ (by omega) (by omega) h1
      subst this
      have := hinj 2 0 (by omega) (by omega) h2; omega
  · rw [SimpleGraph.Walk.support_cons, tail_cons]
    refine count_eq_one_of_mem hnd ?_
    have : q.support.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [toFinset_card_of_nodup hnd, hqs, hcard]; simp
    have h := Finset.mem_univ v
    rw [← this] at h; simpa using h
end Ham

theorem adj_of_flip {n k : ℕ} (hk : k = n ∨ k = n - 1 ∨ k = n - 2) (p q : Stack n) (hne : p ≠ q)
    (h : q.1 = flip k p.1) : (big3Graph n).Adj p q := by
  rw [big3Graph, SimpleGraph.fromRel_adj]
  refine ⟨hne, .inl ?_⟩
  rcases hk with rfl | rfl | rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- For `n = 4` the walk that uses the shortest flip exactly when 4 is at the bottom. -/
def walk4 : ℕ → List ℕ
  | 0 => [1, 2, 3, 4]
  | i + 1 => if i % 2 = 0 then flip 4 (walk4 i)
      else if (walk4 i).getLastD 0 = 4 then flip 2 (walk4 i) else flip 3 (walk4 i)

theorem ham_four : ∃ p, ∃ w : (big3Graph 4).Walk p p, w.IsHamiltonianCycle := by
  have h24 : walk4 24 = walk4 0 := by decide
  have hper : ∀ i, walk4 (i + 24) = walk4 i := by
    intro i; induction i with
    | zero => exact h24
    | succ i ih =>
      have e : ∀ j, walk4 (j + 1) = if j % 2 = 0 then flip 4 (walk4 j)
        else if (walk4 j).getLastD 0 = 4 then flip 2 (walk4 j) else flip 3 (walk4 j) := fun _ => rfl
      rw [show i + 1 + 24 = (i + 24) + 1 by omega, e, e i, ih, show (i + 24) % 2 = i % 2 by omega]
  have hmod : ∀ i, walk4 i = walk4 (i % 24) := by
    intro i; induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases Nat.lt_or_ge i 24 with h | h
      · rw [Nat.mod_eq_of_lt h]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
        rw [hper, ih j (by omega)]; simp
  have hst : ∀ i, IsStack 4 (walk4 i) := by
    intro i; rw [hmod]
    have : ∀ j < 24, walk4 j ~ range' 1 4 := by decide
    exact this _ (Nat.mod_lt _ (by omega))
  have hin : ∀ i < 24, ∀ j < 24, walk4 i = walk4 j → i = j := by decide
  have hne : ∀ i, walk4 i ≠ walk4 (i + 1) := by
    intro i
    have h1 : ∀ j < 24, walk4 j ≠ walk4 (j + 1) := by decide
    have h2 : walk4 (i + 1) = walk4 (i % 24 + 1) := by rw [hmod, hmod (i % 24 + 1)]; congr 1; omega
    rw [hmod i, h2]; exact h1 _ (Nat.mod_lt _ (by omega))
  refine ⟨_, ham_of_seq (fun i => (⟨walk4 i, hst i⟩ : Stack 4)) 24 (by omega)
    (by rw [card_stack]; rfl) (fun i => ?_) (Subtype.ext h24)
    (fun i j hi hj h => hin i hi j hj (congrArg Subtype.val h))⟩
  have hn' : (⟨walk4 i, hst i⟩ : Stack 4) ≠ ⟨walk4 (i + 1), hst (i + 1)⟩ :=
    fun h => hne i (congrArg Subtype.val h)
  have e : walk4 (i + 1) = if i % 2 = 0 then flip 4 (walk4 i)
      else if (walk4 i).getLastD 0 = 4 then flip 2 (walk4 i) else flip 3 (walk4 i) := rfl
  by_cases h1 : i % 2 = 0
  · exact adj_of_flip (k := 4) (.inl rfl) _ _ hn' (by simp only [e, h1, ite_true])
  · by_cases h2 : (walk4 i).getLastD 0 = 4
    · exact adj_of_flip (k := 2) (.inr (.inr rfl)) _ _ hn' (by simp only [e, h1, h2, ite_true, ite_false])
    · exact adj_of_flip (k := 3) (.inr (.inl rfl)) _ _ hn' (by simp only [e, h1, h2, ite_false])

/-- **The Big-3 conjecture of Sawada and Williams.** For every `n ≥ 4` the Big-3 pancake network has a
Hamilton cycle. For `n ≥ 5` it is the walk of the rule started at `1, 2, …, n`. -/
theorem big3_hamiltonian {n : ℕ} (hn : 4 ≤ n) :
    ∃ p, ∃ w : (big3Graph n).Walk p p, w.IsHamiltonianCycle := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · exact ham_four
  obtain ⟨h1, h2, h3⟩ := big3_core (n := n) hn (p := range' 1 n) (Perm.refl _)
  have hN : 24 ≤ n.factorial := by
    have := Nat.factorial_le (show 4 ≤ n by omega); simpa [Nat.factorial] using this
  refine ⟨_, ham_of_seq (fun i => (⟨walk n (range' 1 n) i, h1 i⟩ : Stack n)) n.factorial (by omega)
    (card_stack n) (fun i => ?_) (Subtype.ext h2) (fun i j hi hj h => ?_)⟩
  · have hne : (⟨walk n (range' 1 n) i, h1 i⟩ : Stack n) ≠ ⟨walk n (range' 1 n) (i + 1), h1 (i + 1)⟩ := by
      intro h
      have h := congrArg Subtype.val h
      have e : walk n (range' 1 n) (i + 1) = if i % 2 = 0 then flip n (walk n (range' 1 n) i)
        else ruleFlip n (walk n (range' 1 n) i) := rfl
      simp only [e] at h
      split at h
      · rw [flip_all (h1 i)] at h
        exact rev_ne (h1 i).nodup (by rw [(h1 i).length]; omega) h.symm
      · exact ruleFlip_ne hn (h1 i) h.symm
    rcases walk_uses_big3 n (range' 1 n) i with h | h | h
    · exact adj_of_flip (k := n) (.inl rfl) _ _ hne h
    · exact adj_of_flip (k := n - 1) (.inr (.inl rfl)) _ _ hne h
    · exact adj_of_flip (k := n - 2) (.inr (.inr rfl)) _ _ hne h
  · obtain ⟨k, _, hu⟩ := h3 _ (h1 i)
    exact (hu i ⟨hi, rfl⟩).trans (hu j ⟨hj, (congrArg Subtype.val h).symm⟩).symm

end Big3

#print axioms Big3.rule_visits_every_stack
#print axioms Big3.big3_hamiltonian
