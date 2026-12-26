import OddTree.Trees
namespace OddTree
open SimpleGraph Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V]

/-- The recursion along a leg has period 3. -/
lemma per {x : ℕ → ZMod 2} {lo m : ℕ}
    (h : ∀ s, lo < s → s < m → x s + x (s - 1) + x (s + 1) = 0) (n : ℕ) :
    ∀ s, lo ≤ s → s + 3 * n ≤ m → x (s + 3 * n) = x s := by
  induction n with
  | zero => intro s _ _; rfl
  | succ n ih =>
    intro s h1 h2
    have a := h (s + 3 * n + 1) (by omega) (by omega)
    have b := h (s + 3 * n + 2) (by omega) (by omega)
    rw [show s + 3 * n + 1 - 1 = s + 3 * n by omega] at a
    rw [show s + 3 * n + 2 - 1 = s + 3 * n + 1 by omega] at b
    rw [← ih s h1 (by omega), show s + 3 * (n + 1) = s + 3 * n + 2 + 1 by omega]
    rw [show s + 3 * n + 1 + 1 = s + 3 * n + 2 by omega] at a
    linear_combination b - a

lemma per_zero {x : ℕ → ZMod 2} {lo m : ℕ}
    (h : ∀ s, lo < s → s < m → x s + x (s - 1) + x (s + 1) = 0) (h0 : x lo = 0)
    (h1 : x (lo + 1) = 0) (s : ℕ) (hs : lo ≤ s) (hm : s ≤ m) : x s = 0 := by
  obtain ⟨n, rfl | rfl | rfl⟩ : ∃ n, s = lo + 3 * n ∨ s = lo + 1 + 3 * n ∨ s = lo + 2 + 3 * n :=
    ⟨(s - lo) / 3, by omega⟩
  · rw [per h n _ le_rfl hm, h0]
  · rw [per h n _ (by omega) hm, h1]
  · rw [per h n _ (by omega) hm]
    have := h (lo + 1) (by omega) (by omega)
    rw [show lo + 1 - 1 = lo by omega, h0, h1] at this; simpa using this

/-- Three paths from `w`, through `T`, to a common end, disjoint otherwise. -/
structure Theta (Γ T : SimpleGraph V) (R : Set V) (w : V) (q : Fin 3 → ℕ → V) (m : Fin 3 → ℕ) :
    Prop where
  zero : ∀ i, q i 0 = w
  pos : ∀ i, 1 ≤ m i
  last : ∀ i j, q i (m i) = q j (m j)
  adj : ∀ i, Γ.Adj w (q i 1)
  adjT : ∀ i s, 1 ≤ s → s < m i → T.Adj (q i s) (q i (s + 1))
  mem : ∀ i s, 1 ≤ s → s ≤ m i → q i s ∈ R
  inj : ∀ i j s t, 0 < s → s < m i → t ≤ m j → q i s = q j t → i = j ∧ s = t
  one : ∀ i j, i ≠ j → q i 1 ≠ q j 1

section
variable {Γ T : SimpleGraph V} {r w : V} {R : Set V} {q : Fin 3 → ℕ → V} {m : Fin 3 → ℕ}

/-- `T` plus the first edges of the legs `i` and `j`. -/
def UU (T : SimpleGraph V) (w : V) (q : Fin 3 → ℕ → V) (i j : Fin 3) : SimpleGraph V :=
  T ⊔ edge w (q i 1) ⊔ edge w (q j 1)

lemma UU_comm (i j : Fin 3) : UU T w q i j = UU T w q j i := sup_right_comm _ _ _

lemma chain {G : SimpleGraph V} {g : ℕ → V} {lo hi : ℕ}
    (h : ∀ s, lo ≤ s → s < hi → G.Adj (g s) (g (s + 1))) (t : ℕ) (h1 : lo ≤ t) (h2 : t ≤ hi) :
    G.Reachable (g lo) (g t) := by
  induction t, h1 using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (ih (by omega)).trans (h t ht (by omega)).reachable

variable (th : Theta Γ T R w q m) (hw : w ∉ R)
include th hw

lemma Theta.ne_w {i : Fin 3} {s : ℕ} (h0 : 0 < s) (h1 : s ≤ m i) : q i s ≠ w :=
  fun h => hw (h ▸ th.mem i s h0 h1)

lemma Theta.inj' (i : Fin 3) {s t : ℕ} (hs : s ≤ m i) (ht : t ≤ m i) (h : q i s = q i t) : s = t := by
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · rcases Nat.eq_zero_or_pos t with rfl | h0'
    · rfl
    · rw [th.zero] at h; exact absurd h.symm (th.ne_w hw h0' ht)
  · rcases Nat.lt_or_ge s (m i) with h1 | h1
    · exact (th.inj i i s t h0 h1 ht h).2
    · rcases Nat.eq_zero_or_pos t with rfl | h0'
      · rw [th.zero] at h; exact absurd h (th.ne_w hw h0 hs)
      · rcases Nat.lt_or_ge t (m i) with h2 | h2
        · exact (th.inj i i t s h0' h2 hs h.symm).2.symm
        · omega

lemma Theta.uadj (i j : Fin 3) (s : ℕ) (hs : s < m i) :
    (UU T w q i j).Adj (q i s) (q i (s + 1)) := by
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · rw [th.zero]; exact .inl (.inr (edge_self (th.adj i).ne))
  · exact .inl (.inl (th.adjT i s h0 hs))

lemma Theta.uadj' (i j : Fin 3) (s : ℕ) (hs : s < m j) :
    (UU T w q i j).Adj (q j s) (q j (s + 1)) := by
  rw [UU_comm]; exact th.uadj hw j i s hs

/-- Deleting any edge of the cycle through legs `i` and `j` leaves a tree. -/
lemma Theta.tr (hT : Tr Γ r R T) {i j : Fin 3} (hij : i ≠ j) (s : ℕ) (hs : s < m i) :
    Tr Γ r (insert w R) ((UU T w q i j).deleteEdges {s(q i s, q i (s + 1))}) := by
  have h1 := hT.leaf hw (th.mem j 1 le_rfl (th.pos j)) (th.adj j)
  have hi : w ≠ q i 1 := (th.adj i).ne
  have hj : w ≠ q j 1 := (th.adj j).ne
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · convert h1 using 1
    ext u v
    have hn : ¬ T.Adj w (q i 1) := hT.isolated hw _
    have hn' : ¬ T.Adj (q i 1) w := fun a => hn a.symm
    have := th.one i j hij
    simp only [UU, deleteEdges_adj, sup_adj, edge_adj, th.zero, Set.mem_singleton_iff, Sym2.eq_iff,
      zero_add]
    constructor
    · rintro ⟨(h | h) | h, h'⟩
      exacts [.inl h, absurd h.1 h', .inr h]
    · rintro (h | h)
      · refine ⟨.inl (.inl h), ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hn h, hn' h]
      · refine ⟨.inr h, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all
  · have hc : (T ⊔ edge w (q j 1)).deleteEdges {s(q i s, q i (s + 1))} ⊔ edge w (q i 1) =
        (UU T w q i j).deleteEdges {s(q i s, q i (s + 1))} := by
      have n1 := th.ne_w hw h0 hs.le
      have n2 := th.ne_w (i := i) (s := s + 1) hw (by omega) hs
      ext u v
      simp only [UU, deleteEdges_adj, sup_adj, edge_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro (h | h)
        · exact ⟨h.1.elim (fun a => .inl (.inl a)) .inr, h.2⟩
        · refine ⟨.inl (.inr h), ?_⟩
          rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rintro (⟨a, b⟩ | ⟨a, b⟩)
            exacts [n1 a.symm, n2 a.symm]
          · rintro (⟨a, b⟩ | ⟨a, b⟩)
            exacts [n2 b.symm, n1 b.symm]
      · rintro ⟨(h | h) | h, h'⟩
        exacts [.inl ⟨.inl h, h'⟩, .inr h, .inl ⟨.inr h, h'⟩]
    rw [← hc]
    have key : ∀ k t, 1 ≤ t → t < m k → ¬ (k = i ∧ t = s) →
        ((T ⊔ edge w (q j 1)).deleteEdges {s(q i s, q i (s + 1))}).Adj (q k t) (q k (t + 1)) := by
      intro k t h2 h3 h4
      simp only [deleteEdges_adj, sup_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨.inl (th.adjT k t h2 h3), ?_⟩
      rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact h4 (th.inj _ _ _ _ h2 h3 hs.le a)
      · obtain ⟨rfl, c⟩ := th.inj _ _ _ _ h0 hs h3 b.symm
        have := (th.inj _ _ _ _ h2 h3 hs a).2; omega
    refine h1.exch (.inl (th.adjT i s h0 hs)) (.inl rfl) (.inr (th.mem i 1 le_rfl (th.pos i)))
      (th.adj i) ?_ ?_
    · have a : ((T ⊔ edge w (q j 1)).deleteEdges {s(q i s, q i (s + 1))}).Adj w (q j 1) := by
        simp only [deleteEdges_adj, sup_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨.inr (edge_self hj), ?_⟩
        rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact th.ne_w hw h0 hs.le a.symm
        · exact th.ne_w (i := i) (s := s + 1) hw (by omega) hs a.symm
      have b := chain (fun t h2 h3 => key j t h2 h3 (fun h => hij h.1.symm)) (m j) (th.pos j) le_rfl
      have c := chain (lo := s + 1) (fun t h2 h3 => key i t (by omega) h3 (by omega)) (m i) hs le_rfl
      rw [th.last i j] at c
      exact (a.reachable.trans b).trans c.symm
    · exact chain (hi := s) (fun t h2 h3 => key i t h2 (by omega) (by omega)) s h0 le_rfl

end
end OddTree
