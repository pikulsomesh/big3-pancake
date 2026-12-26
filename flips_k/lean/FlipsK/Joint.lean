import FlipsK.Rewire

/-!
# The finite check of the joint

Four *units* `a < 4` (the members of a square), each with sixteen circles `u < 16`, whose binary digits are the states
of four blocks. A node `(a, u, g, e)` is a side `e` of one of three gaps `g` of the circle `u`: the gaps `0` and `1`
are the middles of the two regions of the unit, the gap `2` belongs to the square itself. Circle `0` is the root of
the unit: its part outside the regions belongs to the rest of the graph.
-/

namespace FlipsK
open List

abbrev Node := ℕ × ℕ × ℕ × Bool

/-- Is the square of region `g` switched at the circle `u`, in pattern `p`? -/
def sw (p u g : ℕ) : Bool :=
  if p < 4 then g == 0 || u % 4 == p else g == 1 || u / 4 == p - 4

/-- the other end of the switched or unswitched connection at a gap -/
def gapP (ps : List ℕ) (U : ℕ) : Node → Node
  | (a, u, 2, e) => if U.testBit u then (a ^^^ (if e then 2 else 1), u, 2, e) else (a, u, 2, !e)
  | (a, u, g, e) =>
    if sw (ps.getD a 0) u g then (a, u ^^^ ((if e then 2 else 1) * (if g = 0 then 1 else 4)), g, e) else (a, u, g, !e)

/-- the eight ends of the units: `2 a` and `2 a + 1` -/
def endN (i : ℕ) : Node := if i % 2 = 0 then (i / 2, 0, 0, true) else (i / 2, 0, 1, false)

/-- the other end of the arc of the circle, where the rest of the graph links the ends by `M` -/
def arcP (M : ℕ → ℕ) : Node → Node
  | (a, u, 0, false) => (a, u, 1, true)
  | (a, u, 1, true) => (a, u, 0, false)
  | (a, 0, 0, true) => endN (M (2 * a))
  | (a, 0, 1, false) => endN (M (2 * a + 1))
  | (a, u, 1, false) => (a, u, 2, true)
  | (a, u, 2, true) => (a, u, 1, false)
  | (a, u, 2, false) => (a, u, 0, true)
  | (a, u, 0, true) => (a, u, 2, false)
  | x => x

def code : Node → ℕ
  | (a, u, g, e) => ((a * 16 + u) * 3 + g) * 2 + (if e then 1 else 0)

def IsNode (x : Node) : Prop := x.1 < 4 ∧ x.2.1 < 16 ∧ x.2.2.1 < 3 ∧ (x.2.1 = 0 → x.2.2.1 < 2)

def nodes : List Node :=
  (range 4).flatMap fun a => (range 16).flatMap fun u => (range 3).flatMap fun g =>
    if u = 0 ∧ g = 2 then [] else [(a, u, g, false), (a, u, g, true)]

def full : ℕ := nodes.foldl (fun m x => m ||| 1 <<< code x) 0

def isN : Node → Bool
  | (a, u, g, _) => Nat.blt a 4 && Nat.blt u 16 && Nat.blt g 3 && (Nat.blt 0 u || Nat.blt g 2)

/-- follow the cycle, collecting the nodes met in the binary digits of `m` -/
def follow (M : ℕ → ℕ) (ps : List ℕ) (U : ℕ) : ℕ → Node → ℕ → Bool
  | 0, _, m => m == full
  | f + 1, x, m =>
    let y := gapP ps U x
    let z := arcP M y
    isN y && isN z && follow M ps U f z (m ||| 1 <<< code x ||| 1 <<< code y)

def tableJ : List (List (ℕ × ℕ) × List ℕ × ℕ) := [
  ([(6, 7), (4, 5), (2, 3), (0, 1)], [7, 5, 2, 1], 24832),
  ([(5, 7), (4, 6), (2, 3), (0, 1)], [5, 3, 1, 5], 8208),
  ([(5, 6), (4, 7), (2, 3), (0, 1)], [6, 5, 6, 7], 4096),
  ([(6, 7), (3, 5), (2, 4), (0, 1)], [7, 2, 3, 6], 128),
  ([(5, 7), (3, 6), (2, 4), (0, 1)], [7, 7, 3, 1], 36864),
  ([(5, 6), (3, 7), (2, 4), (0, 1)], [2, 6, 6, 2], 8210),
  ([(6, 7), (3, 4), (2, 5), (0, 1)], [7, 6, 3, 7], 130),
  ([(4, 7), (3, 6), (2, 5), (0, 1)], [1, 7, 3, 2], 2176),
  ([(4, 6), (3, 7), (2, 5), (0, 1)], [2, 5, 6, 3], 36896),
  ([(5, 7), (3, 4), (2, 6), (0, 1)], [5, 2, 3, 1], 2),
  ([(4, 7), (3, 5), (2, 6), (0, 1)], [5, 3, 6, 5], 2308),
  ([(4, 5), (3, 7), (2, 6), (0, 1)], [3, 7, 6, 5], 33280),
  ([(5, 6), (3, 4), (2, 7), (0, 1)], [3, 6, 6, 3], 8192),
  ([(4, 6), (3, 5), (2, 7), (0, 1)], [3, 1, 3, 2], 32832),
  ([(4, 5), (3, 6), (2, 7), (0, 1)], [2, 2, 3, 1], 128),
  ([(6, 7), (4, 5), (1, 3), (0, 2)], [3, 1, 6, 7], 8194),
  ([(5, 7), (4, 6), (1, 3), (0, 2)], [2, 5, 1, 3], 8210),
  ([(5, 6), (4, 7), (1, 3), (0, 2)], [3, 6, 7, 6], 8194),
  ([(6, 7), (3, 5), (1, 4), (0, 2)], [1, 7, 7, 2], 648),
  ([(5, 7), (3, 6), (1, 4), (0, 2)], [1, 1, 1, 1], 0),
  ([(5, 6), (3, 7), (1, 4), (0, 2)], [1, 1, 1, 1], 0),
  ([(6, 7), (3, 4), (1, 5), (0, 2)], [5, 6, 5, 1], 33312),
  ([(4, 7), (3, 6), (1, 5), (0, 2)], [1, 1, 1, 1], 0),
  ([(4, 6), (3, 7), (1, 5), (0, 2)], [1, 1, 1, 1], 0),
  ([(5, 7), (3, 4), (1, 6), (0, 2)], [1, 1, 1, 1], 0),
  ([(4, 7), (3, 5), (1, 6), (0, 2)], [1, 1, 1, 1], 0),
  ([(4, 5), (3, 7), (1, 6), (0, 2)], [3, 6, 2, 6], 4096),
  ([(5, 6), (3, 4), (1, 7), (0, 2)], [1, 1, 1, 1], 0),
  ([(4, 6), (3, 5), (1, 7), (0, 2)], [1, 1, 1, 1], 0),
  ([(4, 5), (3, 6), (1, 7), (0, 2)], [6, 3, 6, 7], 8),
  ([(6, 7), (4, 5), (1, 2), (0, 3)], [3, 6, 6, 7], 128),
  ([(5, 7), (4, 6), (1, 2), (0, 3)], [7, 6, 1, 2], 144),
  ([(5, 6), (4, 7), (1, 2), (0, 3)], [2, 3, 3, 6], 512),
  ([(6, 7), (2, 5), (1, 4), (0, 3)], [3, 1, 1, 1], 16),
  ([(5, 7), (2, 6), (1, 4), (0, 3)], [1, 1, 1, 1], 0),
  ([(5, 6), (2, 7), (1, 4), (0, 3)], [1, 1, 1, 1], 0),
  ([(6, 7), (2, 4), (1, 5), (0, 3)], [1, 6, 3, 7], 5120),
  ([(4, 7), (2, 6), (1, 5), (0, 3)], [1, 1, 1, 1], 0),
  ([(4, 6), (2, 7), (1, 5), (0, 3)], [1, 1, 1, 1], 0),
  ([(5, 7), (2, 4), (1, 6), (0, 3)], [1, 1, 1, 1], 0),
  ([(4, 7), (2, 5), (1, 6), (0, 3)], [1, 1, 1, 1], 0),
  ([(4, 5), (2, 7), (1, 6), (0, 3)], [6, 3, 1, 1], 64),
  ([(5, 6), (2, 4), (1, 7), (0, 3)], [1, 1, 1, 1], 0),
  ([(4, 6), (2, 5), (1, 7), (0, 3)], [1, 1, 1, 1], 0),
  ([(4, 5), (2, 6), (1, 7), (0, 3)], [7, 5, 5, 2], 4),
  ([(6, 7), (3, 5), (1, 2), (0, 4)], [6, 5, 7, 7], 16384),
  ([(5, 7), (3, 6), (1, 2), (0, 4)], [1, 1, 1, 1], 0),
  ([(5, 6), (3, 7), (1, 2), (0, 4)], [1, 1, 1, 1], 0),
  ([(6, 7), (2, 5), (1, 3), (0, 4)], [7, 7, 2, 7], 128),
  ([(5, 7), (2, 6), (1, 3), (0, 4)], [1, 1, 1, 1], 0),
  ([(5, 6), (2, 7), (1, 3), (0, 4)], [1, 1, 1, 1], 0),
  ([(6, 7), (2, 3), (1, 5), (0, 4)], [3, 2, 1, 6], 8320),
  ([(3, 7), (2, 6), (1, 5), (0, 4)], [2, 3, 5, 1], 4192),
  ([(3, 6), (2, 7), (1, 5), (0, 4)], [3, 3, 7, 3], 5120),
  ([(5, 7), (2, 3), (1, 6), (0, 4)], [3, 2, 2, 6], 8192),
  ([(3, 7), (2, 5), (1, 6), (0, 4)], [1, 1, 1, 1], 0),
  ([(3, 5), (2, 7), (1, 6), (0, 4)], [1, 1, 1, 1], 0),
  ([(5, 6), (2, 3), (1, 7), (0, 4)], [2, 5, 5, 7], 16640),
  ([(3, 6), (2, 5), (1, 7), (0, 4)], [1, 1, 1, 1], 0),
  ([(3, 5), (2, 6), (1, 7), (0, 4)], [1, 1, 1, 1], 0),
  ([(6, 7), (3, 4), (1, 2), (0, 5)], [2, 5, 7, 1], 576),
  ([(4, 7), (3, 6), (1, 2), (0, 5)], [1, 1, 1, 1], 0),
  ([(4, 6), (3, 7), (1, 2), (0, 5)], [1, 1, 1, 1], 0),
  ([(6, 7), (2, 4), (1, 3), (0, 5)], [6, 6, 6, 6], 128),
  ([(4, 7), (2, 6), (1, 3), (0, 5)], [1, 1, 1, 1], 0),
  ([(4, 6), (2, 7), (1, 3), (0, 5)], [1, 1, 1, 1], 0),
  ([(6, 7), (2, 3), (1, 4), (0, 5)], [3, 5, 1, 2], 130),
  ([(3, 7), (2, 6), (1, 4), (0, 5)], [7, 7, 1, 6], 4128),
  ([(3, 6), (2, 7), (1, 4), (0, 5)], [3, 6, 7, 3], 16388),
  ([(4, 7), (2, 3), (1, 6), (0, 5)], [3, 5, 5, 3], 2),
  ([(3, 7), (2, 4), (1, 6), (0, 5)], [1, 1, 1, 1], 0),
  ([(3, 4), (2, 7), (1, 6), (0, 5)], [1, 1, 1, 1], 0),
  ([(4, 6), (2, 3), (1, 7), (0, 5)], [1, 5, 3, 2], 8448),
  ([(3, 6), (2, 4), (1, 7), (0, 5)], [1, 1, 1, 1], 0),
  ([(3, 4), (2, 6), (1, 7), (0, 5)], [1, 1, 1, 1], 0),
  ([(5, 7), (3, 4), (1, 2), (0, 6)], [1, 1, 1, 1], 0),
  ([(4, 7), (3, 5), (1, 2), (0, 6)], [1, 1, 1, 1], 0),
  ([(4, 5), (3, 7), (1, 2), (0, 6)], [7, 5, 7, 3], 32),
  ([(5, 7), (2, 4), (1, 3), (0, 6)], [1, 1, 1, 1], 0),
  ([(4, 7), (2, 5), (1, 3), (0, 6)], [1, 1, 1, 1], 0),
  ([(4, 5), (2, 7), (1, 3), (0, 6)], [5, 1, 5, 7], 40),
  ([(5, 7), (2, 3), (1, 4), (0, 6)], [1, 1, 5, 6], 4104),
  ([(3, 7), (2, 5), (1, 4), (0, 6)], [1, 1, 1, 1], 0),
  ([(3, 5), (2, 7), (1, 4), (0, 6)], [1, 1, 1, 1], 0),
  ([(4, 7), (2, 3), (1, 5), (0, 6)], [1, 6, 5, 1], 384),
  ([(3, 7), (2, 4), (1, 5), (0, 6)], [1, 1, 1, 1], 0),
  ([(3, 4), (2, 7), (1, 5), (0, 6)], [1, 1, 1, 1], 0),
  ([(4, 5), (2, 3), (1, 7), (0, 6)], [6, 2, 6, 3], 2048),
  ([(3, 5), (2, 4), (1, 7), (0, 6)], [1, 6, 7, 5], 4192),
  ([(3, 4), (2, 5), (1, 7), (0, 6)], [5, 6, 7, 6], 16),
  ([(5, 6), (3, 4), (1, 2), (0, 7)], [1, 1, 1, 1], 0),
  ([(4, 6), (3, 5), (1, 2), (0, 7)], [1, 1, 1, 1], 0),
  ([(4, 5), (3, 6), (1, 2), (0, 7)], [2, 5, 3, 6], 256),
  ([(5, 6), (2, 4), (1, 3), (0, 7)], [1, 1, 1, 1], 0),
  ([(4, 6), (2, 5), (1, 3), (0, 7)], [1, 1, 1, 1], 0),
  ([(4, 5), (2, 6), (1, 3), (0, 7)], [5, 6, 2, 1], 37888),
  ([(5, 6), (2, 3), (1, 4), (0, 7)], [6, 7, 2, 7], 576),
  ([(3, 6), (2, 5), (1, 4), (0, 7)], [1, 1, 1, 1], 0),
  ([(3, 5), (2, 6), (1, 4), (0, 7)], [1, 1, 1, 1], 0),
  ([(4, 6), (2, 3), (1, 5), (0, 7)], [1, 1, 3, 6], 64),
  ([(3, 6), (2, 4), (1, 5), (0, 7)], [1, 1, 1, 1], 0),
  ([(3, 4), (2, 6), (1, 5), (0, 7)], [1, 1, 1, 1], 0),
  ([(4, 5), (2, 3), (1, 6), (0, 7)], [7, 6, 7, 6], 33280),
  ([(3, 5), (2, 4), (1, 6), (0, 7)], [3, 3, 3, 2], 16384),
  ([(3, 4), (2, 5), (1, 6), (0, 7)], [3, 7, 7, 7], 1064)]

/-- the pairing given by a list of pairs -/
def mL : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (i, j) :: l, x => bif x == i then j else bif x == j then i else mL l x

def okP (ps : List ℕ) (U : ℕ) : Bool :=
  ps.length == 4 && ps.all (fun p => Nat.blt 0 p && Nat.blt p 8 && !(p == 4)) && !U.testBit 0

/-- For every way to pair up the ends in `rest`, the table has a choice that works. -/
def cov : ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | _ + 1, [], acc => tableJ.any fun e =>
      e.1 == acc && (okP e.2.1 e.2.2 && follow (mL acc) e.2.1 e.2.2 188 (0, 0, 0, true) 0)
  | f + 1, i :: r, acc => r.all fun j => cov f (r.erase j) ((i, j) :: acc)

theorem cov_ok : cov 5 [0, 1, 2, 3, 4, 5, 6, 7] [] = true := by decide +kernel

/-- a step inside the four units -/
def Jn (M : ℕ → ℕ) (ps : List ℕ) (U : ℕ) (x y : Node) : Prop :=
  IsNode x ∧ IsNode y ∧ (y = gapP ps U x ∨ y = arcP M x)

theorem isN_iff {x : Node} : isN x = true ↔ IsNode x := by
  obtain ⟨a, u, g, e⟩ := x
  simp only [isN, IsNode, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq]
  omega

theorem code_inj {x y : Node} (hx : IsNode x) (hy : IsNode y) (h : code x = code y) : x = y := by
  obtain ⟨a, u, g, e⟩ := x
  obtain ⟨a', u', g', e'⟩ := y
  simp only [IsNode, code] at *
  have : a = a' ∧ u = u' ∧ g = g' ∧ e = e' := by
    cases e <;> cases e' <;> simp at h ⊢ <;> omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := this; rfl

theorem full_ok : ∀ a < 4, ∀ u < 16, ∀ g < 3, ∀ e : Bool, (u = 0 → g < 2) → full.testBit (code (a, u, g, e)) = true := by
  decide +kernel

theorem follow_sound {M : ℕ → ℕ} {ps : List ℕ} {U : ℕ} {s : Node} : ∀ (f : ℕ) (x : Node) (m : ℕ),
    IsNode x → Conn (Jn M ps U) s x → (∀ n, IsNode n → m.testBit (code n) = true → Conn (Jn M ps U) s n) →
    follow M ps U f x m = true → ∀ n, IsNode n → Conn (Jn M ps U) s n := by
  intro f
  induction f with
  | zero =>
    intro x m _ _ h hf n hn
    simp only [follow, beq_iff_eq] at hf
    obtain ⟨a, u, g, e⟩ := n
    exact h _ hn (by rw [hf]; exact full_ok a hn.1 u hn.2.1 g hn.2.2.1 e hn.2.2.2)
  | succ f ih =>
    intro x m hx hs h hf
    simp only [follow, Bool.and_eq_true, isN_iff] at hf
    obtain ⟨⟨hy, hz⟩, hf⟩ := hf
    have h1 := hs.trans (.of ⟨hx, hy, .inl rfl⟩)
    refine ih _ _ hz (h1.trans (.of ⟨hy, hz, .inr rfl⟩)) ?_ hf
    intro n hn hb
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hb
    rcases hb with (hb | hb) | hb
    · exact h n hn hb
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      rw [← code_inj hx hn hb]; exact hs
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      rw [← code_inj hy hn hb]; exact h1

theorem arcP_congr {M M' : ℕ → ℕ} (h : ∀ i < 8, M i = M' i) {x : Node} (hx : IsNode x) : arcP M x = arcP M' x := by
  obtain ⟨a, u, g, e⟩ := x
  obtain ⟨h1, _, h2, _⟩ := hx
  simp only at h1 h2
  have e1 := h (2 * a) (by omega)
  have e2 := h (2 * a + 1) (by omega)
  interval_cases g <;> cases e <;> rcases u with _ | u <;> simp [arcP, e1, e2]

theorem cov_sound {M : ℕ → ℕ} (hM : ∀ i < 8, M i < 8 ∧ M i ≠ i ∧ M (M i) = i) : ∀ (f : ℕ) (r : List ℕ)
    (acc : List (ℕ × ℕ)), r.Nodup → (∀ i ∈ r, i < 8 ∧ M i ∈ r) → (∀ i < 8, i ∉ r → mL acc i = M i) →
    cov f r acc = true → ∃ ps U, okP ps U = true ∧ ∀ x y, IsNode x → IsNode y → Conn (Jn M ps U) x y := by
  intro f
  induction f with
  | zero => intro r acc _ _ _ h; simp [cov] at h
  | succ f ih =>
    intro r acc hn hr ha h
    match r with
    | [] =>
      simp only [cov, any_eq_true, Bool.and_eq_true] at h
      obtain ⟨e, _, _, h1, h2⟩ := h
      have key := follow_sound (s := (0, 0, 0, true)) _ _ _ (by simp [IsNode]) .rfl' (by simp) h2
      have key' : ∀ n, IsNode n → Conn (Jn M e.2.1 e.2.2) (0, 0, 0, true) n := fun n hn =>
        (key n hn).mono fun x y h => ⟨h.1, h.2.1, h.2.2.imp id fun h' => by
          rw [h', arcP_congr (fun i hi => ha i hi (by simp)) h.1]⟩
      exact ⟨_, _, h1, fun x y hx hy => (key' x hx).symm.trans (key' y hy)⟩
    | i :: r =>
      simp only [cov, all_eq_true] at h
      have hi := hM i (hr i (by simp)).1
      have hj : M i ∈ r := by
        have := (hr i (by simp)).2
        exact (mem_cons.1 this).resolve_left hi.2.1
      rw [nodup_cons] at hn
      refine ih _ _ (hn.2.erase _) (fun x hx => ?_) (fun x hx hxr => ?_) (h _ hj)
      · rw [hn.2.mem_erase_iff] at hx ⊢
        have hx8 := (hr x (by simp [hx.2])).1
        refine ⟨hx8, fun h => hn.1 ?_, ?_⟩
        · have := congrArg M h
          rw [(hM x hx8).2.2, hi.2.2] at this
          rw [← this]; exact hx.2
        · refine (mem_cons.1 (hr x (by simp [hx.2])).2).resolve_left fun h => hx.1 ?_
          rw [← h, (hM x hx8).2.2]
      · rw [hn.2.mem_erase_iff] at hxr
        simp only [mL, Bool.cond_eq_ite, beq_iff_eq]
        split
        · next h => rw [h]
        · next h =>
          split
          · next h' => rw [h', hi.2.2]
          · next h' => exact ha x hx (by simp only [mem_cons, not_or]; exact ⟨h, fun h2 => hxr ⟨h', h2⟩⟩)

/-- However the rest of the graph links the eight ends, some choice connects everything inside. -/
theorem joint {M : ℕ → ℕ} (hM : ∀ i < 8, M i < 8 ∧ M i ≠ i ∧ M (M i) = i) :
    ∃ ps U, okP ps U = true ∧ ∀ x y, IsNode x → IsNode y → Conn (Jn M ps U) x y :=
  cov_sound hM 5 _ [] (by decide)
    (fun i hi => ⟨by simp at hi; omega, by have := (hM i (by simp at hi; omega)).1; simp; omega⟩)
    (fun i hi h => absurd (by simp; omega) h) cov_ok

end FlipsK
