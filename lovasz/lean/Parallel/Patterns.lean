import Mathlib.Tactic

/-! The finite checks for the steps in a free window: which copies to switch. -/

namespace Parallel

/-- `f` runs through everything, starting at `0`. -/
def through {n : ℕ} [NeZero n] (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun j => (List.iterate f 0 n).contains j

lemma through_spec {n : ℕ} [NeZero n] {f : Fin n → Fin n} (h : through f = true) (j : Fin n) :
    ∃ m, f^[m] 0 = j := by
  unfold through at h
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left, List.contains_iff_mem] at h
  have := h j
  rw [List.mem_iterate] at this
  obtain ⟨m, -, hm⟩ := this
  exact ⟨m, hm.symm⟩

/-- The strand `i` stays on its own line, or it lies on the old cycle together with `o`. -/
def okay {n : ℕ} (τ : Fin n → Fin n) (o i : Fin n) : Bool :=
  decide (τ i = i) || ((List.iterate τ o n).contains i && (List.iterate τ i n).contains o)

set_option maxRecDepth 100000 in
/-- One coset of `⟨x⟩`, four strands. The strand `o` is old, `o + 2` is new: one, two or three copies. -/
lemma table4 : ∀ a b c d o : Fin 4, (List.iterate ![a, b, c, d] (![a, b, c, d] o) 4).contains o = true →
    ![a, b, c, d] (o + 2) = o + 2 → (∀ i, okay ![a, b, c, d] o i = true) →
    ∃ j : Fin 4, through (fun i => ![a, b, c, d] (i + j)) = true := by decide +kernel

/-- The first coset of `⟨x⟩`: strands 0, 1, 2, 3. -/
def turn : Fin 7 → Fin 7 := ![1, 2, 3, 0, 4, 5, 6]

/-- The second coset of `⟨x⟩`: strands 1, 4, 5, 6. -/
def turn' : Fin 7 → Fin 7 := ![0, 4, 2, 3, 5, 6, 1]

/-- At the copy `c` first the first coset is switched if bit `c` of `m` is set, then the second one if bit `c` of
`n` is set. -/
def both (m n c : ℕ) (i : Fin 7) : Fin 7 :=
  let i := if m.testBit c then turn i else i
  if n.testBit c then turn' i else i

/-- Four copies. -/
def four (m n : ℕ) (i : Fin 7) : Fin 7 := both m n 3 (both m n 2 (both m n 1 (both m n 0 i)))

/-- The choices of copies that are needed. -/
def masks : List (ℕ × ℕ) :=
  [(3, 15), (14, 1), (1, 3), (6, 3), (14, 3), (13, 15), (11, 14), (2, 3), (14, 7), (7, 15), (7, 5)]

/-- One of the choices works. -/
def solved (τ : Fin 7 → Fin 7) : Bool := masks.any fun p => through fun i => τ (four p.1 p.2 i)

set_option maxRecDepth 100000 in
/-- The strands 0 and 2 are old, 1 and 3 are new, the others are arbitrary. -/
lemma table7 : ∀ a : Fin 7, [1, 3, 0].contains a = false → ∀ b, [1, 3, 2, a].contains b = false →
    ∀ c, [1, 3, a, b].contains c = false → ∀ d, [1, 3, a, b, c].contains d = false →
    ∀ e, [1, 3, a, b, c, d].contains e = false →
    (List.iterate ![a, 1, b, 3, c, d, e] 0 7).contains 2 = true →
    (List.iterate ![a, 1, b, 3, c, d, e] 2 7).contains 0 = true →
    okay ![a, 1, b, 3, c, d, e] 0 4 = true → okay ![a, 1, b, 3, c, d, e] 0 5 = true →
    okay ![a, 1, b, 3, c, d, e] 0 6 = true → solved ![a, 1, b, 3, c, d, e] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- The strands 1 and 3 are old, 0 and 2 are new, the others are arbitrary. -/
lemma table7' : ∀ a : Fin 7, [0, 2, 1].contains a = false → ∀ b, [0, 2, 3, a].contains b = false →
    ∀ c, [0, 2, a, b].contains c = false → ∀ d, [0, 2, a, b, c].contains d = false →
    ∀ e, [0, 2, a, b, c, d].contains e = false →
    (List.iterate ![0, a, 2, b, c, d, e] 1 7).contains 3 = true →
    (List.iterate ![0, a, 2, b, c, d, e] 3 7).contains 1 = true →
    okay ![0, a, 2, b, c, d, e] 1 4 = true → okay ![0, a, 2, b, c, d, e] 1 5 = true →
    okay ![0, a, 2, b, c, d, e] 1 6 = true → solved ![0, a, 2, b, c, d, e] = true := by decide +kernel

end Parallel
