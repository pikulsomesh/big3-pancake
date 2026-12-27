import OrderFive.Short

/-! Colours of the 91 paths with at most two steps: paths with the same end have the same colour. For each of the 1024
sets of exits a lower bound for the number of colours (section 8 of `lovasz/order5/ORDER5.md`). -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase

def colr (t i : ℕ) : ℕ := Nat.mod (Nat.shiftRight t (Nat.mul 7 i)) 128
/-- the number of the path through the neighbour `d` with second step `e + 2` -/
def pth (d e : ℕ) : ℕ := Nat.add (Nat.add 11 (Nat.mul 8 d)) e
def sw (x : ℕ) : ℕ := bif Nat.beq (Nat.mod x 2) 0 then x + 1 else x - 1
def nbit (m i : ℕ) : ℕ := Nat.mod (Nat.shiftRight m i) 2
def popc (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i r => Nat.add (f i) r) n

lemma popc_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) (h : ∀ i < n, f i = if P i then 1 else 0) :
    popc n f = ((Finset.range n).filter P).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih fun i hi => h i (by omega), ← h n (by omega)]
    exact Nat.add_comm (f n) (popc n f)

lemma nbit_eq (m i : ℕ) : nbit m i = if Nat.testBit m i then 1 else 0 := by
  have h : nbit m i = m / 2 ^ i % 2 := by unfold nbit; rw [← Nat.shiftRight_eq_div_pow]; rfl
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h | h <;> simp [h]

/-- equal ends give equal colours, for the set `m` of relations -/
def same3 (m t : ℕ) : Bool := allN 10 fun d => allN 10 fun d' => (fun x => allN 8 fun e =>
  Nat.beq (Nat.land (get3 e x) m) 0 || Nat.beq (colr t (pth d e)) (colr t d')) (mulD (invD d) d')
def same4 (m t : ℕ) : Bool := allN 10 fun d => allN 10 fun d' => (fun x => allN 8 fun e => allN 8 fun f =>
  Nat.beq (Nat.land (get4 e x f) m) 0 || Nat.beq (colr t (pth d e)) (colr t (pth d' f))) (mulD (invD d) d')

/-- the colours of the paths through the exits in `s` -/
def cMask (D : List ℕ) (s : ℕ) : ℕ :=
  Nat.rec (Nat.shiftLeft 1 10) (fun d r => Nat.lor r (bif bit s d then D.getD d 0 else 0)) 10
def dOk (t : ℕ) (D : List ℕ) : Bool := Nat.beq (colr t 10) 10 && allN 10 fun d =>
  Nat.beq (D.getD d 0) (bits (colr t d :: [0, 1, 2, 3, 4, 5, 6, 7].map fun e => colr t (pth d e)))

/-- the two inequalities for the set `s` of exits -/
def ineq (K s : ℕ) : Bool :=
  (fun d β z => Nat.ble (Nat.add 38 (Nat.add (Nat.mul 18 d) (Nat.mul 2 β))) (Nat.add (Nat.mul 2 (Nat.add K (Nat.mul d d))) (Nat.mul 9 z)) &&
    Nat.ble (Nat.add (Nat.mul 14 d) β) (Nat.add (Nat.add K (Nat.mul d d)) (Nat.add (Nat.mul 2 z) 6)))
  (popc 10 (nbit s)) (popc 10 fun x => Nat.mul (nbit s x) (nbit s (sw x)))
  (popc 10 fun x => Nat.mul (1 - nbit s x) (1 - nbit s (sw x)))
def ineqs (D : List ℕ) : Bool := allN 32 fun i => allN 32 fun j => (fun s => ineq (popc 91 (nbit (cMask D s))) s) (32 * i + j)

def setOk (k : ℕ) : Bool :=
  (fun m t D => same3 m t && same4 m t && dOk t D && ineqs D && Nat.ble 71 (popc 91 (nbit (cMask D 1023))))
    (cliques.getD k 0) (colourTab.getD k 0) (dMask.getD k [])

end OrderFive
