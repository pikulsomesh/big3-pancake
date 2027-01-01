import Mathlib.Tactic

/-! The finite checks: first return maps on the marked points, and which copies to switch. -/

namespace Parallel

/-- The orbit of `s` under a map of `Fin 4`. -/
def orb (τ : Fin 4 → Fin 4) (s : Fin 4) : List (Fin 4) := List.iterate τ s 4

/-- Four separate lines: inside a block the next copy, from the last copy to the block `τ s`. -/
def nx1 (τ : Fin 4 → Fin 4) (n : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  if n.2 = 3 then (τ n.1, 0) else (n.1, n.2 + 1)

/-- Switch the first `j` copies. -/
def stp1 (τ : Fin 4 → Fin 4) (j : Fin 4) (n : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  nx1 τ (if decide (n.2 < j) then (n.1 + 1, n.2) else n)

/-- The switched copies run through all marked points. -/
def good1 (τ : Fin 4 → Fin 4) (j : Fin 4) : Bool :=
  let l := List.iterate (stp1 τ j) (0, 0) 16
  (List.finRange 4).all fun s => (List.finRange 4).all fun c => l.contains (s, c)

set_option maxRecDepth 100000 in
lemma orb_closed : ∀ a b c d s t : Fin 4, t ∈ orb ![a, b, c, d] s →
    ![a, b, c, d] t ∈ orb ![a, b, c, d] s := by decide +kernel

set_option maxRecDepth 100000 in
/-- One, two or three neighbouring blocks on one cycle: one, two, or one or three copies. -/
lemma table1 : ∀ o : Fin 4, 0 < o → ∀ a b c d : Fin 4,
    (∀ s, o ≤ s → ![a, b, c, d] s = s) → (∀ s t, s < o → t < o → t ∈ orb ![a, b, c, d] s) →
    ∃ j, good1 ![a, b, c, d] j = true := by decide +kernel

/-- Two cosets of `⟨x⟩`, `(0, s)` and `(1, s)`; the blocks `(0, 1)` and `(1, 0)` lie on one line, in
turns. From the last copy of any other block the way leads to the block `σ b`. -/
def nx2 (σ : Fin 2 × Fin 4 → Fin 2 × Fin 4) (n : (Fin 2 × Fin 4) × Fin 4) :
    (Fin 2 × Fin 4) × Fin 4 :=
  if n.1 = (0, 1) then ((1, 0), n.2)
  else if n.1 = (1, 0) then (if n.2 = 3 then ((0, 1), 0) else ((0, 1), n.2 + 1))
  else if n.2 = 3 then (σ n.1, 0) else (n.1, n.2 + 1)

/-- Switch the copies given by `pt`. -/
def stp2 (σ : Fin 2 × Fin 4 → Fin 2 × Fin 4) (pt : Fin 2 → Fin 4 → Bool)
    (n : (Fin 2 × Fin 4) × Fin 4) : (Fin 2 × Fin 4) × Fin 4 :=
  nx2 σ (if pt n.1.1 n.2 then ((n.1.1, n.1.2 + 1), n.2) else n)

/-- The switched copies run through all marked points. -/
def good2 (σ : Fin 2 × Fin 4 → Fin 2 × Fin 4) (pt : Fin 2 → Fin 4 → Bool) : Bool :=
  let l := List.iterate (stp2 σ pt) ((0, 0), 0) 32
  (List.finRange 2).all fun κ => (List.finRange 4).all fun s => (List.finRange 4).all fun c =>
    l.contains ((κ, s), c)

/-- The four blocks on the old cycle. -/
def ob : Fin 4 → Fin 2 × Fin 4 := ![(0, 0), (0, 2), (1, 1), (1, 3)]

/-- Both cosets meet the old cycle; `τ` is the order of the four blocks on it. -/
def last1 (τ : Fin 4 → Fin 4) (b : Fin 2 × Fin 4) : Fin 2 × Fin 4 :=
  if b = (0, 0) then ob (τ 0) else if b = (0, 2) then ob (τ 1) else
  if b = (1, 1) then ob (τ 2) else if b = (1, 3) then ob (τ 3) else b

/-- Only the first coset meets the old cycle. -/
def last2 (b : Fin 2 × Fin 4) : Fin 2 × Fin 4 :=
  if b = (0, 0) then (0, 2) else if b = (0, 2) then (0, 0) else b

/-- The four choices of copies. -/
def pats (k : Fin 4) (κ : Fin 2) (c : Fin 4) : Bool :=
  if κ = 0 then (![[0, 1, 2], [0, 1, 2], [0], [0, 1]] k : List (Fin 4)).contains c
  else (![[0, 2], [0, 1, 2, 3], [0, 1], [0, 1, 2]] k : List (Fin 4)).contains c

set_option maxRecDepth 100000 in
lemma table2 : ∀ a b c d : Fin 4, (∀ s t, t ∈ orb ![a, b, c, d] s) →
    ∃ k, good2 (last1 ![a, b, c, d]) (pats k) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma table3 : good2 last2 (pats 0) = true := by decide +kernel

end Parallel
