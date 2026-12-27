import OrderSix.Table

/-! Certificates for larger tables.

The method is the one of `OrderSix/Check.lean` and `OrderSix/Table.lean`. There are two changes. Every check
speaks about one number, or about one block of 32 facts, so that Lean can go through the numbers in
separate pieces, and the data are stored in trees with small leaves. And the rows of a table may stand for
elements of a set `X` on which the group acts, such as the cosets of a subgroup: `R` are words that are 1 in the group,
and `Q` are words that fix the first row. -/

noncomputable section

namespace OrderFive

open OrderSix PathTheorem
open TheoremD (Invs)

/-- a tree of numbers; the bits of the index, lowest first, say where to go -/
inductive Tr where
  | leaf (n : ℕ) : Tr
  | node (l r : Tr) : Tr

def Tr.get (t : Tr) : ℕ → ℕ :=
  Tr.rec (fun n _ => n) (fun _ _ hl hr i => force (Nat.div i 2) fun j =>
    bif Nat.beq (Nat.mod i 2) 0 then hl j else hr j) t

/-- field number `i`, of `q` bits, 32 fields in a leaf -/
def Tr.fld (q : ℕ) (t : Tr) (i : ℕ) : ℕ :=
  force (Nat.div i 32) fun j => Nat.mod (Nat.shiftRight (t.get j) (Nat.mul q (Nat.mod i 32))) (Nat.pow 2 q)

/-- the parts of a fact: `x * g = y` -/
def pg (F : ℕ) : ℕ := Nat.mod F 4
def py (r F : ℕ) : ℕ := Nat.mod (Nat.div F 4) (Nat.pow 2 r)
def px (r F : ℕ) : ℕ := Nat.div F (Nat.pow 2 (Nat.add r 2))

/-- The facts with their reasons. -/
structure Facts where
  /-- bits for a row, bits for a field of the streams, number of definitions, number of facts -/
  r : ℕ
  b : ℕ
  nd : ℕ
  nf : ℕ
  /-- the facts, and the reasons for the facts that are not definitions -/
  T : Tr
  S : Tr

/-- All data for one table. -/
structure Data extends Facts where
  /-- the reasons for the table -/
  P : Tr
  /-- the number of elements, bits for an element, their rows, the table -/
  N : ℕ
  q : ℕ
  rho : Tr
  tab : Tr

/-- All data for one group. -/
structure Cyc extends Data where
  /-- for each element a word, a word that conjugates it to a representative, and the representative -/
  wq : ℕ
  cw : Tr
  cu : Tr
  ck : Tr
  /-- the cycle: the element and the letter at each place, and the place of each element -/
  el : Tr
  lt : Tr
  pos : Tr

namespace Facts
variable (A : Facts)

def fact (i : ℕ) : ℕ := A.T.fld (Nat.add (Nat.add A.r A.r) 2) i

/-- follow `n` facts, all with number less than `m` -/
def walk (m : ℕ) (n : ℕ) : ℕ → List ℕ → ℕ → (ℕ → List ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun x w S k => k x w S) (fun _ ih x w S k =>
    force (Nat.mod S (Nat.pow 2 A.b)) fun c =>
    force (Nat.shiftRight S A.b) fun S' =>
    force (Nat.div c 2) fun i =>
    force (A.fact i) fun F =>
    bif Nat.blt i m then
      bif Nat.beq (Nat.mod c 2) 0 then
        bif Nat.beq x (px A.r F) then eat (pg F) w fun w' => force (py A.r F) fun y => ih y w' S' k else false
      else
        bif Nat.beq x (py A.r F) then eat (pg F) w fun w' => force (px A.r F) fun y => ih y w' S' k else false
    else false) n

/-- a definition: a new row -/
def defOk (i : ℕ) : Bool :=
  force (A.fact i) fun F => Nat.beq (py A.r F) (Nat.succ i) && (Nat.blt (px A.r F) (Nat.succ i) && Nat.blt (pg F) 3)

/-- the facts from `m` on, `n` of them -/
def steps (R Q : List (List ℕ)) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih m S =>
    pop A.b S fun j S => pop A.b S fun c S => pop A.b S fun n₁ S => pop A.b S fun n₂ S =>
    A.walk m n₁ c (R.getD j (bif Nat.beq c 0 then Q.getD (Nat.sub j R.length) [] else [])) S fun x w S =>
      force (A.fact m) fun F =>
      bif Nat.beq x (px A.r F) then eat (pg F) w fun w => force (py A.r F) fun y =>
        A.walk m n₂ y w S fun y w S =>
          bif Nat.beq y c then
            List.rec (force (Nat.succ m) fun m => ih m S) (fun _ _ _ => false) w
          else false
      else false) n

/-- the block number `i` of facts -/
def stepsOk (R Q : List (List ℕ)) (i : ℕ) : Bool :=
  force (Nat.add A.nd (Nat.mul 32 i)) fun m => force (Nat.min 32 (Nat.sub A.nf m)) fun n =>
    A.steps R Q n m (A.S.get i)

/-- The word `w` leads from the first row to the first row. -/
def wordOk (w : List ℕ) (n S : ℕ) : Bool :=
  A.walk A.nf n 0 w S fun y w _ => Nat.beq y 0 && List.rec true (fun _ _ _ => false) w

end Facts

namespace Data
variable (A : Data)

/-- the entry for the number `x` and the letter `g` -/
def go (x g : ℕ) : ℕ := A.tab.fld A.q (Nat.add (Nat.mul 3 x) g)

def rows (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih i S => pop A.b S fun k S =>
    force (A.rho.fld A.r (Nat.div i 3)) fun x =>
    A.walk A.nf k x [Nat.mod i 3] S fun y w S =>
      bif Nat.beq y (A.rho.fld A.r (A.tab.fld A.q i)) then
        List.rec (force (Nat.succ i) fun i => ih i S) (fun _ _ _ => false) w
      else false) n

/-- the block number `i` of the table -/
def rowsOk (i : ℕ) : Bool :=
  force (Nat.mul 32 i) fun m => force (Nat.min 32 (Nat.sub (Nat.mul 3 A.N) m)) fun n => A.rows n m (A.P.get i)

/-- the entries for `x` are involutions -/
def invOk (x : ℕ) : Bool :=
  (List.range 3).all fun g => force (A.go x g) fun y => Nat.blt y A.N && Nat.beq (A.go y g) x

def follow : List ℕ → ℕ → ℕ
  | [], x => x
  | g :: w, x => force (A.go x g) fun y => follow w y

end Data

namespace Cyc
variable (A : Cyc)

/-- the words for `x` -/
def conjOk (reps : List (List ℕ)) (x : ℕ) : Bool :=
  Nat.beq x 0 || (force (A.cw.fld A.wq x) fun w => force (A.cu.fld A.wq x) fun u => force (A.ck.fld A.wq x) fun k =>
    Nat.beq (A.follow (dec 40 w) 0) x &&
      (Nat.beq (A.follow (dec 40 u) (A.follow (dec 40 w) (A.follow (dec 40 u).reverse 0)))
        (A.follow ((reps.getD k []).map fun g => Nat.mod g 3) 0) && Nat.blt k reps.length))

/-- the place `i` of the cycle -/
def hamOk (i : ℕ) : Bool :=
  force (A.el.fld A.q i) fun x => force (A.lt.fld 2 i) fun g =>
    Nat.blt x A.N && (Nat.blt g 3 && Nat.beq (A.go x g) (A.el.fld A.q (bif Nat.beq (Nat.succ i) A.N then 0 else Nat.succ i)))

def posOk (x : ℕ) : Bool := force (A.pos.fld A.q x) fun i => Nat.blt i A.N && Nat.beq (A.el.fld A.q i) x

end Cyc

namespace Facts
variable (A : Facts)

/-- the numbers from `s` on, `n` of them, pass the test `p` -/
def all (p : ℕ → Bool) (n : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ ih s => p s && force (Nat.succ s) ih) n

lemma all_succ (p : ℕ → Bool) (n s : ℕ) : all p (n + 1) s = (p s && force (Nat.succ s) (all p n)) := rfl

lemma all_spec {p : ℕ → Bool} {n : ℕ} : ∀ {s : ℕ}, all p n s = true → ∀ i, s ≤ i → i < s + n → p i = true := by
  induction n with
  | zero => intro s _ i h1 h2; omega
  | succ n ih =>
    intro s h i h1 h2
    rw [all_succ, Bool.and_eq_true, force_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih h.2 i h1 (by change i < s + 1 + n; omega)

lemma walk_succ (m n x : ℕ) (w : List ℕ) (S : ℕ) (k) : A.walk m (n + 1) x w S k =
    force (Nat.mod S (Nat.pow 2 A.b)) fun c =>
    force (Nat.shiftRight S A.b) fun S' =>
    force (Nat.div c 2) fun i =>
    force (A.fact i) fun F =>
    bif Nat.blt i m then
      bif Nat.beq (Nat.mod c 2) 0 then
        bif Nat.beq x (px A.r F) then eat (pg F) w fun w' => force (py A.r F) fun y => A.walk m n y w' S' k else false
      else
        bif Nat.beq x (py A.r F) then eat (pg F) w fun w' => force (px A.r F) fun y => A.walk m n y w' S' k else false
    else false := rfl

lemma steps_succ (R Q : List (List ℕ)) (n m S : ℕ) : A.steps R Q (n + 1) m S =
    pop A.b S fun j S => pop A.b S fun c S => pop A.b S fun n₁ S => pop A.b S fun n₂ S =>
    A.walk m n₁ c (R.getD j (bif Nat.beq c 0 then Q.getD (Nat.sub j R.length) [] else [])) S fun x w S =>
      force (A.fact m) fun F =>
      bif Nat.beq x (px A.r F) then eat (pg F) w fun w => force (py A.r F) fun y =>
        A.walk m n₂ y w S fun y w S =>
          bif Nat.beq y c then
            List.rec (force (Nat.succ m) fun m => A.steps R Q n m S) (fun _ _ _ => false) w
          else false
      else false := rfl

end Facts

namespace Data
variable (A : Data)

lemma rows_succ (n i S : ℕ) : A.rows (n + 1) i S = pop A.b S fun k S =>
    force (A.rho.fld A.r (Nat.div i 3)) fun x =>
    A.walk A.nf k x [Nat.mod i 3] S fun y w S =>
      bif Nat.beq y (A.rho.fld A.r (A.tab.fld A.q i)) then
        List.rec (force (Nat.succ i) fun i => A.rows n i S) (fun _ _ _ => false) w
      else false := rfl

end Data

/-- the action from the right -/
def ac {G X : Type*} [Group G] [MulAction G X] (x : X) (g : G) : X := g⁻¹ • x

section ac
variable {G X : Type*} [Group G] [MulAction G X]
lemma ac_mul (x : X) (g h : G) : ac x (g * h) = ac (ac x g) h := by simp [ac, mul_smul]
@[simp] lemma ac_one (x : X) : ac x (1 : G) = x := by simp [ac]
lemma ac_cancel {x y : X} {g : G} (h : ac x g = ac y g) : x = y := smul_left_cancel _ h
end ac

namespace Facts
section sound
variable {A : Facts} {G X : Type*} [Group G] [MulAction G X] {a b c : G}

/-- what fact `i` says -/
def Holds (A : Facts) (a b c : G) (v : ℕ → X) (i : ℕ) : Prop :=
  ac (v (px A.r (A.fact i))) (let3 a b c (pg (A.fact i))) = v (py A.r (A.fact i))

lemma defs_spec (o : X) (n : ℕ) (h : ∀ i < n, A.defOk i = true) :
    ∃ v : ℕ → X, v 0 = o ∧ ∀ i < n, A.Holds a b c v i := by
  have h' : ∀ i < n, py A.r (A.fact i) = i + 1 ∧ px A.r (A.fact i) < i + 1 := by
    intro i hi
    have := h i hi
    rw [defOk, force_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    exact ⟨this.1, this.2.1⟩
  clear h
  induction n with
  | zero => exact ⟨fun _ => o, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨v, h0, hv⟩ := ih fun i hi => h' i (by omega)
    obtain ⟨h1, h2⟩ := h' n (by omega)
    refine ⟨Function.update v (n + 1) (ac (v (px A.r (A.fact n))) (let3 a b c (pg (A.fact n)))), ?_, fun i hi => ?_⟩
    · rw [Function.update_of_ne (by omega), h0]
    · unfold Holds
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have := h' i (by omega)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hv i hi
      · rw [h1, Function.update_of_ne (by omega)]
        simp

variable (h2 : ∀ n, let3 a b c n * let3 a b c n = 1)
include h2

lemma walk_spec {m : ℕ} {v : ℕ → X} (hv : ∀ i < m, A.Holds a b c v i) (n : ℕ) :
    ∀ {x w S k}, A.walk m n x w S k = true →
    ∃ y w' S', k y w' S' = true ∧ ac (v x) (ev a b c w) = ac (v y) (ev a b c w') := by
  induction n with
  | zero => intro x w S k h; exact ⟨x, w, S, h, rfl⟩
  | succ n ih =>
    intro x w S k h
    rw [walk_succ] at h
    simp only [force_eq] at h
    obtain ⟨h1, h⟩ := OrderSix.cond_true h
    have hi := hv _ (by rw [Nat.blt_eq] at h1; exact h1)
    set F := A.fact (Nat.div (Nat.mod S (Nat.pow 2 A.b)) 2) with hF
    unfold Holds at hi
    rw [← hF] at hi
    cases h0 : Nat.beq (Nat.mod (Nat.mod S (Nat.pow 2 A.b)) 2) 0 <;> rw [h0] at h
    · obtain ⟨h1, h⟩ := OrderSix.cond_true h
      rw [Nat.beq_eq] at h1
      obtain ⟨w', h, e⟩ := eat_spec (a := a) (b := b) (c := c) h
      obtain ⟨y, w₂, S₂, h3, h4⟩ := ih h
      refine ⟨y, w₂, S₂, h3, ?_⟩
      rw [← h4, e, h1, ← hi, ← ac_mul, ← mul_assoc, h2, one_mul]
    · obtain ⟨h1, h⟩ := OrderSix.cond_true h
      rw [Nat.beq_eq] at h1
      obtain ⟨w', h, e⟩ := eat_spec (a := a) (b := b) (c := c) h
      obtain ⟨y, w₂, S₂, h3, h4⟩ := ih h
      exact ⟨y, w₂, S₂, h3, by rw [← h4, e, h1, ← hi, ac_mul]⟩

variable {R Q : List (List ℕ)} {v : ℕ → X} (hR : ∀ w ∈ R, ev a b c w = 1)
  (hQ : ∀ w ∈ Q, ac (v 0) (ev a b c w) = v 0)
include hR hQ

lemma steps_spec (n : ℕ) :
    ∀ {m S}, (∀ i < m, A.Holds a b c v i) → A.steps R Q n m S = true → ∀ i < m + n, A.Holds a b c v i := by
  induction n with
  | zero => intro m S hv _; exact hv
  | succ n ih =>
    intro m S hv h
    rw [steps_succ] at h
    simp only [pop, force_eq] at h
    obtain ⟨x, w, S₁, h, e1⟩ := walk_spec h2 hv _ h
    obtain ⟨hx, h⟩ := OrderSix.cond_true h
    obtain ⟨w', h, e2⟩ := eat_spec (a := a) (b := b) (c := c) h
    obtain ⟨y, w₂, S₂, h, e3⟩ := walk_spec h2 hv _ h
    obtain ⟨hy, h⟩ := OrderSix.cond_true h
    rw [Nat.beq_eq] at hx hy
    cases w₂ with
    | cons _ _ => simp at h
    | nil =>
      have h := ih (m := m + 1) (fun i hi => ?_) h
      · intro i hi; exact h i (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hv i hi
      · have hrel : ∀ j c', ac (v c') (ev a b c (R.getD j (bif Nat.beq c' 0 then Q.getD (Nat.sub j R.length) [] else []))) = v c' := by
          intro j c'
          rw [List.getD_eq_getElem?_getD]
          cases h : R[j]? with
          | some w => rw [Option.getD_some, hR w (List.mem_of_getElem? h), ac_one]
          | none =>
            rw [Option.getD_none]
            cases h0 : Nat.beq c' 0 with
            | false => simp
            | true =>
              rw [Nat.beq_eq] at h0
              rw [_root_.cond_true, h0, List.getD_eq_getElem?_getD]
              cases h : Q[Nat.sub j R.length]? with
              | none => simp
              | some w => exact hQ w (List.mem_of_getElem? h)
        rw [hrel, e2, hx, ac_mul] at e1
        rw [hy, ev_nil, ac_one, e1] at e3
        exact (ac_cancel e3).symm

lemma facts_spec (hv : ∀ i < A.nd, A.Holds a b c v i) (k : ℕ) (h : ∀ i < k, A.stepsOk R Q i = true) :
    ∀ i < min A.nf (A.nd + 32 * k), A.Holds a b c v i := by
  induction k with
  | zero => intro i hi; exact hv i (by omega)
  | succ k ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h3 := h k (by omega)
    rw [stepsOk, force_eq, force_eq] at h3
    by_cases hlt : A.nd + 32 * k ≤ A.nf
    · have h4 := steps_spec h2 hR hQ _ (fun i hi => h1 i (by
        rw [Nat.min_eq_right hlt]; exact hi)) h3
      intro i hi
      refine h4 i ?_
      change i < A.nd + 32 * k + min 32 (A.nf - (A.nd + 32 * k))
      omega
    · intro i hi; exact h1 i (by omega)

omit h2 hR hQ

/-- All facts are checked. -/
structure Ok (A : Facts) (R Q : List (List ℕ)) : Prop where
  defs : ∀ i < A.nd, A.defOk i = true
  steps : ∀ i < (A.nf - A.nd + 31) / 32, A.stepsOk R Q i = true

lemma sq (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (n : ℕ) : let3 a b c n * let3 a b c n = 1 := by
  unfold let3; split_ifs <;> simp [*]

lemma Ok.spec (h : A.Ok R Q) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hR : ∀ w ∈ R, ev a b c w = 1) (o : X) (hQ : ∀ w ∈ Q, ac o (ev a b c w) = o) :
    ∃ v : ℕ → X, v 0 = o ∧ ∀ i < A.nf, A.Holds a b c v i := by
  obtain ⟨v, h0, hv⟩ := defs_spec (a := a) (b := b) (c := c) o _ h.defs
  have hv := facts_spec (sq ha hb hc) hR (by rw [h0]; exact hQ) hv _ h.steps
  exact ⟨v, h0, fun i hi => hv i (by omega)⟩

/-- **A word fixes the first row**, if its certificate is right. -/
theorem Ok.word (h : A.Ok R Q) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hR : ∀ w ∈ R, ev a b c w = 1) (o : X) (hQ : ∀ w ∈ Q, ac o (ev a b c w) = o) {w : List ℕ} {n S : ℕ}
    (hw : A.wordOk w n S = true) : ac o (ev a b c w) = o := by
  obtain ⟨v, h0, hv⟩ := h.spec ha hb hc hR o hQ
  obtain ⟨y, w', S', h, e⟩ := walk_spec (sq ha hb hc) hv _ hw
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  cases w' with
  | cons _ _ => simp at h
  | nil => rw [h0, h.1, ev_nil, ac_one, h0] at e; exact e

end sound
end Facts

namespace Data
section sound
variable {A : Data} {G X : Type*} [Group G] [MulAction G X] {a b c : G}
variable (h2 : ∀ n, let3 a b c n * let3 a b c n = 1)
include h2

lemma rows_spec {v : ℕ → X} (hv : ∀ i < A.nf, A.Holds a b c v i) (n : ℕ) : ∀ {i S}, A.rows n i S = true →
    ∀ j, i ≤ j → j < i + n → ac (v (A.rho.fld A.r (j / 3))) (let3 a b c (j % 3)) =
      v (A.rho.fld A.r (A.tab.fld A.q j)) := by
  induction n with
  | zero => intro i S _ j h1 h3; omega
  | succ n ih =>
    intro i S h j h1 h3
    rw [rows_succ] at h
    simp only [pop, force_eq] at h
    obtain ⟨y, w, S', h, e⟩ := Facts.walk_spec h2 hv _ h
    obtain ⟨hy, h⟩ := OrderSix.cond_true h
    rw [Nat.beq_eq] at hy
    cases w with
    | cons _ _ => simp at h
    | nil =>
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [ev_cons, ev_nil, mul_one, ac_one, hy] at e
        exact e
      · exact ih h j h1 (by change j < i + 1 + n; omega)

omit h2

/-- The numbers stand for elements of `X`. -/
structure Spec (A : Data) (a b c : G) (V : ℕ → X) : Prop where
  mul : ∀ x < A.N, ∀ g < 3, ac (V x) (let3 a b c g) = V (A.go x g)

/-- All checks of the table. -/
structure Ok (A : Data) (R Q : List (List ℕ)) : Prop extends A.toFacts.Ok R Q where
  rho0 : A.rho.fld A.r 0 = 0
  rows : ∀ i < (3 * A.N + 31) / 32, A.rowsOk i = true
  inv : ∀ x < A.N, A.invOk x = true

lemma Ok.spec {R Q : List (List ℕ)} (h : A.Ok R Q) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hR : ∀ w ∈ R, ev a b c w = 1) (o : X) (hQ : ∀ w ∈ Q, ac o (ev a b c w) = o) :
    ∃ V : ℕ → X, V 0 = o ∧ A.Spec a b c V := by
  obtain ⟨v, h0, hv⟩ := h.toOk.spec ha hb hc hR o hQ
  refine ⟨fun x => v (A.rho.fld A.r x), by simp only [h.rho0, h0], ⟨fun x hx g hg => ?_⟩⟩
  have h3 := h.rows ((3 * x + g) / 32) (by omega)
  rw [rowsOk, force_eq, force_eq] at h3
  have := rows_spec (Facts.sq ha hb hc) hv _ h3 (3 * x + g) (by change 32 * _ ≤ _; omega) (by
    change _ < 32 * ((3 * x + g) / 32) + min 32 (3 * A.N - 32 * ((3 * x + g) / 32)); omega)
  rwa [show (3 * x + g) / 3 = x by omega, show (3 * x + g) % 3 = g by omega] at this

variable {V : ℕ → X} {R Q : List (List ℕ)}

lemma Ok.inv' (h : A.Ok R Q) : ∀ x < A.N, ∀ g < 3, A.go x g < A.N ∧ A.go (A.go x g) g = x := by
  intro x hx g hg
  have := h.inv x hx
  simp only [invOk, List.all_eq_true, List.mem_range, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
  exact this g hg

lemma follow_cons (g : ℕ) (w : List ℕ) (x : ℕ) : A.follow (g :: w) x = A.follow w (A.go x g) := by
  rw [follow, force_eq]

lemma follow_append (v w : List ℕ) (x : ℕ) : A.follow (v ++ w) x = A.follow w (A.follow v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons g v ih => rw [List.cons_append, follow_cons, follow_cons, ih]


lemma Ok.follow_lt (h : A.Ok R Q) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) {x : ℕ} (hx : x < A.N) :
    A.follow w x < A.N := by
  induction w generalizing x with
  | nil => exact hx
  | cons g w ih =>
    rw [follow_cons]
    exact ih (fun g hg => hw g (by simp [hg])) (h.inv' x hx g (hw g (by simp))).1

lemma Ok.follow_reverse (h : A.Ok R Q) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) {x : ℕ} (hx : x < A.N) :
    A.follow w.reverse (A.follow w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih =>
    have h1 := h.inv' x hx g (hw g (by simp))
    rw [follow_cons, List.reverse_cons, follow_append, ih (fun g hg => hw g (by simp [hg])) h1.1,
      follow_cons, h1.2]
    rfl

lemma Spec.follow (H : A.Spec a b c V) (h : A.Ok R Q) {w : List ℕ} (hw : ∀ g ∈ w, g < 3)
    {x : ℕ} (hx : x < A.N) : V (A.follow w x) = ac (V x) (ev a b c w) := by
  induction w generalizing x with
  | nil => simp [Data.follow]
  | cons g w ih =>
    have hg := hw g (by simp)
    rw [follow_cons, ih (fun g hg => hw g (by simp [hg])) (h.inv' x hx g hg).1,
      ← H.mul x hx g hg, ev_cons, ac_mul]

end sound
end Data

namespace Cyc
section sound
variable {A : Cyc} {G : Type*} [Group G] {a b c : G} {R : List (List ℕ)}

/-- The word that is written down. -/
def word (A : Cyc) : List ℕ := (List.range A.N).map fun i => A.lt.fld 2 i

/-- **The written word is a Hamilton cycle**, if no representative of a class is 1. -/
theorem cycle [Fintype G] [DecidableEq G] (h : A.toData.Ok R []) (I : Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hR : ∀ w ∈ R, ev a b c w = 1) {reps : List (List ℕ)}
    (hc : ∀ x < A.N, A.conjOk reps x = true) (hr : ∀ R ∈ reps, ∀ g ∈ R, g < 3)
    (hreps : ∀ R ∈ reps, ev a b c R ≠ 1) (h3 : 3 ≤ A.N) (he : A.el.fld A.q 0 = 0)
    (hham : ∀ i < A.N, A.hamOk i = true) (hpos : ∀ x < A.N, A.posOk x = true) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨V', V0, H'⟩ := h.spec I.a2 I.b2 I.c2 hR (1 : G) (by simp)
  obtain ⟨V, hV⟩ : ∃ V : ℕ → G, ∀ x, V' x = (V x)⁻¹ := ⟨fun x => (V' x)⁻¹, fun x => (inv_inv _).symm⟩
  have H0 : V 0 = 1 := by rw [← inv_inv (V 0), ← hV, V0, inv_one]
  have Hm : ∀ x < A.N, ∀ g < 3, V x * let3 a b c g = V (A.go x g) := fun x hx g hg => by
    have := H'.mul x hx g hg
    rw [hV, hV, ac, smul_eq_mul, ← mul_inv_rev] at this
    exact inv_injective this
  have Hf : ∀ {w : List ℕ}, (∀ g ∈ w, g < 3) → ∀ {x : ℕ}, x < A.N → V (A.follow w x) = V x * ev a b c w := by
    intro w hw x hx
    have := H'.follow h hw hx
    rw [hV, hV, ac, smul_eq_mul, ← mul_inv_rev] at this
    exact inv_injective this
  have h0 : 0 < A.N := by omega
  have hc' : ∀ y, 0 < y → y < A.N → ∃ w u, (∀ g ∈ w, g < 3) ∧ (∀ g ∈ u, g < 3) ∧ ∃ R ∈ reps, A.follow w 0 = y ∧
      A.follow u (A.follow w (A.follow u.reverse 0)) = A.follow (R.map fun g => g % 3) 0 := by
    intro y h1 h2
    have := hc y h2
    simp only [conjOk, force_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at this
    rcases this with h4 | ⟨h4, h5, h6⟩
    · omega
    · refine ⟨_, _, dec_lt 40 _, dec_lt 40 _, reps.getD _ [], ?_, h4, h5⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6]
      exact List.getElem_mem h6
  -- no number but 0 stands for 1
  have hker : ∀ y < A.N, V y = 1 → y = 0 := by
    intro y hy h1
    by_contra hne
    obtain ⟨w, u, hw, hu, R, hR, h4, h5⟩ := hc' y (by omega) hy
    have hu' : ∀ g ∈ u.reverse, g < 3 := fun g hg => hu g (List.mem_reverse.1 hg)
    have e1 : ev a b c w = 1 := by
      have := Hf hw h0
      rwa [h4, h1, H0, one_mul, eq_comm] at this
    have hR' : (R.map fun g => g % 3) = R := by
      conv_rhs => rw [← List.map_id R]
      exact List.map_congr_left fun g hg => Nat.mod_eq_of_lt (hr R hR g hg)
    have e2 := Hf (hr R hR) h0
    have l1 := h.follow_lt hu' h0
    rw [hR'] at h5
    rw [← h5, Hf hu (h.follow_lt hw l1), Hf hw l1, Hf hu' h0, e1, H0,
      ev_reverse I, one_mul, one_mul, mul_one, inv_mul_cancel] at e2
    exact hreps R hR e2.symm
  have hinj : ∀ x < A.N, ∀ y < A.N, V x = V y → x = y := by
    intro x hx y hy hxy
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · exact (hker y hy (by rw [← hxy, H0])).symm
    obtain ⟨w, -, hw, -, -, -, h4, -⟩ := hc' x hx0 hx
    have hw' : ∀ g ∈ w.reverse, g < 3 := fun g hg => hw g (List.mem_reverse.1 hg)
    have e1 := Hf hw h0
    rw [h4, H0, one_mul] at e1
    have e2 := hker _ (h.follow_lt hw' hy) (by
      rw [Hf hw' hy, ev_reverse I, ← hxy, e1, mul_inv_cancel])
    have e3 := h.follow_reverse hw' hy
    rwa [e2, List.reverse_reverse, h4] at e3
  have hx3 : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ ∃ g < 3, s = let3 a b c g := by
    rintro s (rfl | rfl | rfl)
    · exact ⟨inv_eq_of_mul_eq_one_left I.a2, 0, by norm_num, rfl⟩
    · exact ⟨inv_eq_of_mul_eq_one_left I.b2, 1, by norm_num, rfl⟩
    · exact ⟨inv_eq_of_mul_eq_one_left I.c2, 2, by norm_num, rfl⟩
  have hsurj : ∀ g : G, ∃ x < A.N, V x = g := by
    intro g
    have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    have key : ∀ g, ∀ s ∈ ({a, b, c} : Set G), (∃ x < A.N, V x = g) → ∃ x < A.N, V x = g * s := by
      rintro g s hs ⟨x, hx, rfl⟩
      obtain ⟨-, i, hi, rfl⟩ := hx3 s hs
      exact ⟨A.go x i, (h.inv' x hx i hi).1, (Hm x hx i hi).symm⟩
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, h0, H0⟩
    | mul_right g hg s hs ih => exact key g s hs ih
    | mul_inv_cancel g hg s hs ih => rw [(hx3 s hs).1]; exact key g s hs ih
  have hcard : Fintype.card G = A.N := by
    rw [← Fintype.card_fin A.N]
    symm
    refine Fintype.card_of_bijective (f := fun x : Fin A.N => V x) ⟨fun x y e => Fin.ext
      (hinj x x.2 y y.2 e), fun g => ?_⟩
    obtain ⟨x, hx, e⟩ := hsurj g
    exact ⟨⟨x, hx⟩, e⟩
  -- the places of the cycle
  have hh : ∀ i < A.N, A.lt.fld 2 i < 3 ∧
      A.go (A.el.fld A.q i) (A.lt.fld 2 i) = A.el.fld A.q (if i + 1 = A.N then 0 else i + 1) := by
    intro i hi
    have := hham i hi
    simp only [hamOk, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
    refine ⟨this.2.1, this.2.2.trans ?_⟩
    by_cases h1 : i + 1 = A.N
    · rw [show Nat.beq (Nat.succ i) A.N = true from by rw [Nat.beq_eq]; exact h1, ite_eq_left h1]; rfl
    · rw [show Nat.beq (Nat.succ i) A.N = false from Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h),
        ite_eq_right h1]; rfl
  have hw : ∀ g ∈ A.word, g < 3 := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact (hh i (List.mem_range.1 hi)).1
  have htake : ∀ j ≤ A.N, A.follow (A.word.take j) 0 = A.el.fld A.q (if j = A.N then 0 else j) := by
    intro j
    induction j with
    | zero => intro _; rw [ite_eq_right (by omega), he]; rfl
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [ite_eq_right (by omega)] at h1
      rw [List.take_add_one, Data.follow_append, h1, word, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.toList_some]
      rw [Data.follow_cons, (hh j (by omega)).2]; rfl
  have hlen : A.word.length = A.N := by simp [word]
  refine HexWords.ham_of_word ({a, b, c} : Set G) ?_ (A.word.map (let3 a b c)) ?_ ?_ (by omega) ?_ ?_
  · rintro (h | h | h)
    · exact I.a1 h.symm
    · exact I.b1 h.symm
    · exact I.c1 h.symm
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    have := hw g hg
    interval_cases g <;> simp [let3]
  · rw [List.length_map, hlen, hcard]
  · have := Hf hw h0
    have h1 := htake A.N le_rfl
    rw [ite_eq_left rfl, he, List.take_of_length_le hlen.le] at h1
    rw [h1, H0, one_mul] at this
    exact this.symm
  · intro u
    obtain ⟨x, hx, rfl⟩ := hsurj u
    have := hpos x hx
    rw [posOk, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
    obtain ⟨h1, h4⟩ := this
    have h5 := htake _ h1.le
    rw [ite_eq_right h1.ne, h4] at h5
    refine HexWords.mem_visits.2 ⟨_, by simpa [hlen] using h1, ?_⟩
    have h6 := Hf (fun g hg => hw g (List.mem_of_mem_take hg)) h0 (w := A.word.take (A.pos.fld A.q x))
    rw [h5, H0, one_mul] at h6
    rw [h6, one_mul, ← List.map_take]
    rfl

end sound
end Cyc
end OrderFive
