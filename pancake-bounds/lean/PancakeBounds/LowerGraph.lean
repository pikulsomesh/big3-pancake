import Mathlib.Tactic

/-!
# The finite graph behind Shapko's lower bound

(Daniil Shapko, "A 13/12 Lower Bound for Pancake Sorting", hexagon 2612.01895.)

We look at one block of 12 pancakes inside a large stack. Pancakes carry an orientation, and
labels are written relative to the block: `1` to `13` are the pancakes of the block and the first
pancake after it, `14` to `26` are the same pancakes upside down (`13 + i` is `i` turned over), and
`0` stands for any run of pancakes from outside.
-/

namespace Pancake.Lower

/-- turn one label over -/
def ng (x : ℕ) : ℕ := bif Nat.beq x 0 then 0 else bif Nat.ble x 13 then x + 13 else x - 13
/-- forget the orientation -/
def ab (x : ℕ) : ℕ := bif Nat.ble x 13 then x else x - 13
/-- is this side of the pancake counted for the block? -/
def own (x : ℕ) : ℕ := bif (Nat.beq x 0 || Nat.beq x 1 || Nat.beq x 26) then 0 else 1
/-- may the two labels touch in the sorted stack? -/
def gd (x y : ℕ) : Bool :=
  bif Nat.beq x 0 then (Nat.beq (ab y) 1 || Nat.beq (ab y) 13)
  else bif Nat.beq y 0 then (Nat.beq (ab x) 1 || Nat.beq (ab x) 13)
  else (Nat.beq (ab x + 1) (ab y) || Nat.beq (ab y + 1) (ab x))
/-- the charge of a flip with top pancake `t`, cut between `x` and `y` -/
def price (t x y : ℕ) : ℕ :=
  (bif gd x y then own (ng x) + own y else 0) + (bif gd t y then 0 else own t + own y)

/-- put the turned part `rp` on `q`, joining two outside runs that meet; `t` was on top -/
def join (t : ℕ) (rp q : List ℕ) : List ℕ :=
  match q with
  | [] => rp
  | y :: q' => bif (Nat.beq t 0 && Nat.beq y 0) then rp ++ q' else rp ++ y :: q'

/-- A test for one flip: turned upper part, lower part, is a run cut in two?, new word, charge -/
abbrev Test := List ℕ → List ℕ → Bool → List ℕ → ℕ → Bool

/-- one flip, tested only while the total charge is at most one -/
def one (f : Test) (t d x y : ℕ) (rp q : List ℕ) (c : Bool) : Bool :=
  let e := d + price t x y
  bif Nat.ble e 1 then f rp q c (join t rp q) e else true

/-- all flips of the word `rn rp ++ q` that cut below `rp` -/
def scan (f : Test) (t d : ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | rp, y :: q =>
    (match rp with
      | [] => true
      | x :: _ => one f t d (ng x) y rp (y :: q) false) &&
    (bif Nat.beq y 0 then one f t d 0 0 (0 :: rp) (y :: q) true else true) &&
    scan f t d (ng y :: rp) q

/-- all flips of `w` -/
def scanAll (f : Test) (w : List ℕ) (d : ℕ) : Bool :=
  match w with
  | [] => true
  | t :: _ => scan f t d [] w

/-- the word of the sorted stack, orientations ignored -/
def goalAbs : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0]
def beqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && beqL s t
  | _, _ => false
def isGoal (w : List ℕ) : Bool := beqL (w.map ab) goalAbs

/-- search trees of numbers -/
inductive Tree
  | l : Tree
  | n : Tree → ℕ → Tree → Tree

def Tree.mem (k : ℕ) : Tree → Bool
  | l => false
  | n a x b => bif Nat.beq k x then true else bif Nat.ble k x then a.mem k else b.mem k
def Tree.all (f : ℕ → Bool) : Tree → Bool
  | l => true
  | n a x b => f x && a.all f && b.all f

theorem Tree.all_mem {f : ℕ → Bool} {k : ℕ} : ∀ {T : Tree}, T.all f = true → T.mem k = true →
    f k = true
  | l, _, h => by simp [mem] at h
  | n a x b, h, g => by
    simp only [Tree.all, Bool.and_eq_true] at h
    rw [mem] at g
    cases h1 : Nat.beq k x
    · cases h2 : Nat.ble k x
      · rw [h1, h2] at g; exact all_mem h.2 g
      · rw [h1, h2] at g; exact all_mem h.1.2 g
    · rw [Nat.eq_of_beq_eq_true h1]; exact h.1.1

/-- words as numbers -/
def enc (w : List ℕ) : ℕ := w.foldl (fun a x => a * 32 + x) 1
def dec : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | f + 1, m, acc => bif Nat.ble m 1 then acc else dec f (m / 32) (m % 32 :: acc)
def okw (w : List ℕ) : Bool := Nat.ble w.length 19 && w.all (fun x => Nat.ble x 31)

theorem enc_pos (w : List ℕ) : 1 ≤ enc w := by
  induction w using List.reverseRecOn with
  | nil => simp [enc]
  | append_singleton w x ih => simp only [enc, List.foldl_append, List.foldl] at ih ⊢; omega
theorem enc_concat (w : List ℕ) (x : ℕ) : enc (w ++ [x]) = enc w * 32 + x := by simp [enc]

theorem dec_enc (w : List ℕ) : ∀ (f : ℕ) (acc : List ℕ), w.length ≤ f → (∀ x ∈ w, x ≤ 31) →
    dec f (enc w) acc = w ++ acc := by
  induction w using List.reverseRecOn with
  | nil => intro f acc _ _; cases f <;> simp [dec, enc]
  | append_singleton w x ih =>
    intro f acc hf hx
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have h1 := enc_pos w
    have h2 : x ≤ 31 := hx x (by simp)
    rw [enc_concat, dec]
    have h3 : Nat.ble (enc w * 32 + x) 1 = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; omega
    rw [h3, Bool.cond_false, show (enc w * 32 + x) / 32 = enc w by omega,
      show (enc w * 32 + x) % 32 = x by omega,
      ih f _ (by simp at hf; omega) (fun y hy => hx y (by simp [hy]))]
    simp

def key (w : List ℕ) (d : ℕ) : ℕ := enc w * 2 + d
/-- is the state in the tree? -/
def Tree.has (T : Tree) (w : List ℕ) (d : ℕ) : Bool := okw w && Nat.ble d 1 && T.mem (key w d)

/-- a state that cannot be completed: not a goal, and all cheap flips stay in `T` -/
def deadOK (T : Tree) (k : ℕ) : Bool :=
  let w := dec 20 (k / 2) []
  !isGoal w && scanAll (fun _ _ _ w' e => T.has w' e) w (k % 2)

theorem deadOK_of {T : Tree} (h : T.all (deadOK T) = true) {w : List ℕ} {d : ℕ}
    (g : T.has w d = true) :
    isGoal w = false ∧ scanAll (fun _ _ _ w' e => T.has w' e) w d = true := by
  simp only [Tree.has, Bool.and_eq_true, okw, List.all_eq_true] at g
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
  have g1 := Nat.le_of_ble_eq_true g1
  have g3 := Nat.le_of_ble_eq_true g3
  have := Tree.all_mem h g4
  rw [deadOK, key, show (enc w * 2 + d) / 2 = enc w by omega,
    show (enc w * 2 + d) % 2 = d by omega,
    dec_enc w 20 [] (by omega) (fun x hx => Nat.le_of_ble_eq_true (g2 x hx))] at this
  simpa using this

/-- A state that can be completed. `level`: flips done inside the block. `turned`: is the part above
the block upside down compared to the time before? `low`: number of labels in the lowest part.
`outer`: is the block in one piece, with an outside pancake (or an end of the block) on top? -/
structure Entry where
  word : List ℕ
  charge : ℕ
  level : ℕ
  turned : Bool
  low : ℕ
  outer : Bool

def free (w : List ℕ) : Bool := w.all fun x => !(Nat.beq x 0 || Nat.beq x 1 || Nat.beq x 14)
def hd0 : List ℕ → Bool
  | [] => false
  | x :: _ => Nat.beq x 0
def Entry.A (e : Entry) : List ℕ := e.word.take (e.word.length - e.low)
def Entry.B (e : Entry) : List ℕ := e.word.drop (e.word.length - e.low)

/-- conditions for a flip from `e` to `e'` -/
def rel (e e' : Entry) (rp q : List ℕ) (c : Bool) : Bool :=
  (e.outer && e'.outer && Nat.beq e.level e'.level) ||
  (Nat.beq e'.level (e.level + 1) && !(e.outer && e'.outer) && !c && !(hd0 rp && hd0 q) &&
    !(Nat.beq (ng (rp.getLastD 0)) 0 && hd0 q) && beqL e'.B e.B &&
    beqL q (q.take (q.length - e.low) ++ e.B) &&
    ((free rp && (e'.turned == e.turned)) ||
      (free (q.take (q.length - e.low)) && (e'.turned == !e.turned))))

def find (w : List ℕ) (d : ℕ) : List Entry → Option Entry
  | [] => none
  | e :: es => bif Nat.beq d e.charge && beqL w e.word then some e else find w d es

def liveOK (T : Tree) (es : List Entry) (e : Entry) : Bool :=
  (!isGoal e.word || (Nat.beq e.level 13 && Nat.beq e.charge 1 && e.outer)) &&
  (!e.outer || (!e.turned && !(hd0 e.A.reverse && hd0 e.B))) &&
  scanAll (fun rp q c w' d' => T.has w' d' ||
    match find w' d' es with
    | none => false
    | some e' => rel e e' rp q c) e.word e.charge

end Pancake.Lower
