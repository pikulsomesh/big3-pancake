import OddTree.Legs
namespace OddTree
open SimpleGraph Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V]
variable {Γ T : SimpleGraph V} {r w : V} {R : Set V} {q : Fin 3 → ℕ → V} {m : Fin 3 → ℕ}
variable (th : Theta Γ T R w q m) (hw : w ∉ R)

include th hw

lemma Theta.sep {i j : Fin 3} (hij : i ≠ j) {s : ℕ} (h0 : 0 < s) (hs : s < m i) (k : Fin 3) (t : ℕ)
    (ht : t ≤ m k) (hn : q k t ≠ q i s) :
    (cut (UU T w q i j) (q i (s - 1)) (q i s) (q i (s + 1))).Reachable w (q k t) := by
  set H := cut (UU T w q i j) (q i (s - 1)) (q i s) (q i (s + 1)) with hH
  have ne : ∀ k t, t ≤ m k → ¬ (k = i ∧ t = s) → q k t ≠ q i s := fun k t h1 h2 h3 => by
    have := th.inj _ _ _ _ h0 hs h1 h3.symm; exact h2 ⟨this.1.symm, this.2.symm⟩
  have hT : ∀ k t, 1 ≤ t → t < m k → ¬ (k = i ∧ (t = s ∨ t + 1 = s)) →
      H.Adj (q k t) (q k (t + 1)) := fun k t h1 h2 h3 =>
    cut_adj (.inl (.inl (th.adjT k t h1 h2))) (ne _ _ h2.le (by tauto)) (ne _ _ h2 (by tauto))
  have hj : ∀ t, t ≤ m j → H.Reachable w (q j t) := fun t h => by
    have := chain (G := H) (g := q j) (lo := 0) (hi := m j) (fun t _ h2 =>
      cut_adj (th.uadj' hw i j t h2) (ne _ _ h2.le (fun h => hij h.1.symm))
        (ne _ _ h2 (fun h => hij h.1.symm))) t (Nat.zero_le _) h
    rwa [th.zero] at this
  have hc : ∀ k, H.Reachable w (q k (m k)) := fun k => by rw [th.last k j]; exact hj _ le_rfl
  by_cases hk : k = i
  · subst hk
    rcases Nat.lt_trichotomy t s with h | h | h
    · have := chain (G := H) (g := q k) (lo := 0) (hi := s - 1) (fun t _ h2 =>
        cut_adj (th.uadj hw k j t (by omega)) (ne _ _ (by omega) (by omega))
          (ne _ _ (by omega) (by omega))) t (Nat.zero_le _) (by omega)
      rwa [th.zero] at this
    · subst h; exact absurd rfl hn
    · have := chain (G := H) (g := q k) (lo := t) (hi := m k) (fun t h1 h2 =>
        hT k t (by omega) h2 (by omega)) (m k) ht le_rfl
      exact (hc k).trans this.symm
  · rcases Nat.eq_zero_or_pos t with rfl | h
    · rw [th.zero]
    · have := chain (G := H) (g := q k) (lo := t) (hi := m k) (fun t h1 h2 =>
        hT k t (by omega) h2 (by tauto)) (m k) ht le_rfl
      exact (hc k).trans this.symm

lemma Theta.sep_c {i j : Fin 3} (t : ℕ) (ht : t < m i) :
    (cut (UU T w q i j) (q i (m i - 1)) (q i (m i)) (q j (m j - 1))).Reachable w (q i t) := by
  have := chain (G := cut (UU T w q i j) (q i (m i - 1)) (q i (m i)) (q j (m j - 1)))
    (g := q i) (lo := 0) (hi := m i - 1) (fun t _ h2 =>
      cut_adj (th.uadj hw i j t (by omega))
        (fun h => by have := th.inj' hw i (by omega) le_rfl h; omega)
        (fun h => by have := th.inj' hw i (by omega) le_rfl h; omega)) t (Nat.zero_le _) (by omega)
  rwa [th.zero] at this

lemma Theta.sep_c' {i j : Fin 3} (t : ℕ) (ht : t < m j) :
    (cut (UU T w q i j) (q i (m i - 1)) (q i (m i)) (q j (m j - 1))).Reachable w (q j t) := by
  rw [cut_comm, UU_comm, th.last i j]; exact th.sep_c hw t ht

variable (hT : Tr Γ r R T) (hN : NS T)
  (hb : ∀ T', Tr Γ r (insert w R) T' → ¬ NS T')
include hT hN hb

lemma Theta.nsU {i j : Fin 3} (hij : i ≠ j) : NS (UU T w q i j) := by
  have l : ∀ i, ¬ NS (T ⊔ edge w (q i 1)) := fun i =>
    hb _ (hT.leaf hw (th.mem i 1 le_rfl (th.pos i)) (th.adj i))
  exact NS_two hN (hT.isolated hw) (th.adj i).ne (th.adj j).ne (th.one i j hij) (l i) (l j)

lemma Theta.bad {i j : Fin 3} (hij : i ≠ j) (s : ℕ) (hs : s < m i) :
    Bad (UU T w q i j) (q i s) (q i (s + 1)) :=
  ⟨th.uadj hw i j s hs, (th.tr hw hT hij s hs).ac, hb _ (th.tr hw hT hij s hs)⟩

lemma Theta.bad' {i j : Fin 3} (hij : i ≠ j) (s : ℕ) (hs : s < m j) :
    Bad (UU T w q i j) (q j s) (q j (s + 1)) := by
  rw [UU_comm]; exact th.bad hw hT hN hb hij.symm s hs

lemma Theta.ne_c {i j : Fin 3} (hij : i ≠ j) : q i (m i - 1) ≠ q j (m j - 1) := by
  intro h
  have p1 := th.pos i; have p2 := th.pos j
  rcases Nat.eq_zero_or_pos (m i - 1) with h1 | h1
  · rcases Nat.eq_zero_or_pos (m j - 1) with h2 | h2
    · have := th.last i j
      rw [show m i = 1 by omega, show m j = 1 by omega] at this
      exact th.one i j hij this
    · rw [h1, th.zero] at h; exact th.ne_w hw h2 (by omega) h.symm
  · exact hij (th.inj _ _ _ _ h1 (by omega) (by omega) h).1

lemma Theta.badc {i j : Fin 3} (hij : i ≠ j) :
    Bad (UU T w q i j) (q i (m i - 1)) (q i (m i)) ∧ Bad (UU T w q i j) (q i (m i)) (q j (m j - 1)) := by
  have p1 := th.pos i; have p2 := th.pos j
  have a := th.bad hw hT hN hb hij (m i - 1) (by omega)
  have b := (th.bad' hw hT hN hb hij (m j - 1) (by omega)).symm
  rw [Nat.sub_add_cancel p1] at a; rw [Nat.sub_add_cancel p2, ← th.last i j] at b
  exact ⟨a, b⟩

lemma Theta.diag {i j : Fin 3} (hij : i ≠ j) {C : V → V → ZMod 2} (hC : IsInv (UU T w q i j) C)
    (s : ℕ) (hs : s ≤ m i) : C (q i s) (q i s) = 1 := by
  have hU := th.nsU hw hT hN hb hij
  have p1 := th.pos i; have p2 := th.pos j
  rcases Nat.eq_zero_or_pos s with rfl | h0
  · have a := (th.bad hw hT hN hb hij 0 p1).symm
    have b := th.bad' hw hT hN hb hij 0 p2
    rw [th.zero] at b; rw [th.zero] at a ⊢
    exact diag_one hU hC (th.one i j hij) a b
  · rcases hs.lt_or_eq with h1 | rfl
    · have a := th.bad hw hT hN hb hij (s - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at a
      refine diag_one hU hC ?_ a (th.bad hw hT hN hb hij s h1)
      intro h; have := th.inj' hw i (by omega) (by omega) h; omega
    · have := th.badc hw hT hN hb hij
      exact diag_one hU hC (th.ne_c hw hT hN hb hij) this.1 this.2

lemma Theta.diag' {i j : Fin 3} (hij : i ≠ j) {C : V → V → ZMod 2} (hC : IsInv (UU T w q i j) C)
    (s : ℕ) (hs : s ≤ m j) : C (q j s) (q j s) = 1 := by
  rw [UU_comm] at hC; exact th.diag hw hT hN hb hij.symm hC s hs

/-- The relation at an inner vertex of a leg. -/
lemma Theta.rel {i j : Fin 3} (hij : i ≠ j) {s : ℕ} (h0 : 0 < s) (hs : s < m i) (f : V → ZMod 2)
    (hf : ∀ u, (∀ k t, t ≤ m k → u ≠ q k t) → L (UU T w q i j) f u = 0) :
    L (UU T w q i j) f (q i s) = f (q i s) + f (q i (s - 1)) + f (q i (s + 1)) := by
  have hU := th.nsU hw hT hN hb hij
  obtain ⟨C, hC⟩ := exists_inv hU
  have a := th.bad hw hT hN hb hij (s - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at a
  have b := th.bad hw hT hN hb hij s hs
  have ne : q i (s - 1) ≠ q i (s + 1) := by
    intro h; have := th.inj' hw i (by omega) (by omega) h; omega
  refine OddTree.rel hU hC ne a b (th.diag hw hT hN hb hij hC _ (by omega))
    (th.diag hw hT hN hb hij hC _ (by omega)) (th.diag hw hT hN hb hij hC _ (by omega)) f ?_
  intro u hu hu'
  refine hf u fun k t ht h => ?_
  subst h
  have h1 := th.sep hw hij h0 hs k t ht hu'
  have h2 := th.sep hw hij h0 hs i (s - 1) (by omega) a.1.ne
  exact cut_not_reach' ne a b ((hu.trans h1.symm).trans h2)

/-- The relation at the common end. -/
lemma Theta.rel_c {i j : Fin 3} (hij : i ≠ j) (f : V → ZMod 2)
    (hf : ∀ u, (∀ t, t ≤ m i → u ≠ q i t) → (∀ t, t ≤ m j → u ≠ q j t) → L (UU T w q i j) f u = 0) :
    L (UU T w q i j) f (q i (m i)) = f (q i (m i)) + f (q i (m i - 1)) + f (q j (m j - 1)) := by
  have hU := th.nsU hw hT hN hb hij
  obtain ⟨C, hC⟩ := exists_inv hU
  obtain ⟨a, b⟩ := th.badc hw hT hN hb hij
  have ne := th.ne_c hw hT hN hb hij
  have p1 := th.pos i
  refine OddTree.rel hU hC ne a b (th.diag hw hT hN hb hij hC _ (by omega))
    (th.diag hw hT hN hb hij hC _ (by omega)) (th.diag' hw hT hN hb hij hC _ (by omega)) f ?_
  intro u hu hu'
  have h2 := th.sep_c hw (i := i) (j := j) (m i - 1) (by omega)
  refine hf u (fun t ht h => ?_) (fun t ht h => ?_)
  · subst h
    have h1 := th.sep_c hw (i := i) (j := j) t (ht.lt_of_ne fun h => hu' (by rw [h]))
    exact cut_not_reach' ne a b ((hu.trans h1.symm).trans h2)
  · subst h
    have h1 := th.sep_c' hw (i := i) (j := j) t (ht.lt_of_ne fun h => hu' (by rw [h, th.last i j]))
    exact cut_not_reach' ne a b ((hu.trans h1.symm).trans h2)

/-- Lengths mod 3, for two legs. -/
lemma Theta.mod_pair {i j : Fin 3} (hij : i ≠ j) :
    (m i % 3 = 1 ∧ m j % 3 = 1) ∨ (m i % 3 = 0 ∧ m j % 3 = 2) ∨ (m i % 3 = 2 ∧ m j % 3 = 0) := by
  have hU := th.nsU hw hT hN hb hij
  obtain ⟨C, hC⟩ := exists_inv hU
  have p1 := th.pos i; have p2 := th.pos j
  have w1 : C w w = 1 := by
    have := th.diag hw hT hN hb hij hC 0 (by omega); rwa [th.zero] at this
  have zero : ∀ u, u ≠ w → L (UU T w q i j) (C w) u = 0 := fun u hu => by
    rw [hC, ite_eq_right hu]
  have z1 : ∀ k, C w (q k 0) = 1 := fun k => by rw [th.zero, w1]
  have e1 : C w (q i 1) = 0 := by
    have := (th.bad hw hT hN hb hij 0 p1).eq hU hC
    rw [th.diag hw hT hN hb hij hC _ (by omega), th.diag hw hT hN hb hij hC _ (by omega),
      th.zero] at this
    simpa using this
  have e2 : C w (q j 1) = 0 := by
    have := (th.bad' hw hT hN hb hij 0 p2).eq hU hC
    rw [th.diag' hw hT hN hb hij hC _ (by omega), th.diag' hw hT hN hb hij hC _ (by omega),
      th.zero] at this
    simpa using this
  have r1 : ∀ s, 0 < s → s < m i → C w (q i s) + C w (q i (s - 1)) + C w (q i (s + 1)) = 0 := by
    intro s h0 hs
    rw [← th.rel hw hT hN hb hij h0 hs, zero _ (th.ne_w hw h0 hs.le)]
    intro u hu; exact zero u (by have := hu i 0 (by omega); rwa [th.zero] at this)
  have r2 : ∀ s, 0 < s → s < m j → C w (q j s) + C w (q j (s - 1)) + C w (q j (s + 1)) = 0 := by
    intro s h0 hs
    have := th.rel hw hT hN hb hij.symm h0 hs (C w)
    rw [UU_comm] at this
    rw [← this, zero _ (th.ne_w hw h0 hs.le)]
    intro u hu; exact zero u (by have := hu i 0 (by omega); rwa [th.zero] at this)
  have r3 : C w (q i (m i)) + C w (q i (m i - 1)) + C w (q j (m j - 1)) = 0 := by
    rw [← th.rel_c hw hT hN hb hij, zero _ (th.ne_w hw p1 le_rfl)]
    intro u hu _; exact zero u (by have := hu 0 (by omega); rwa [th.zero] at this)
  have r4 : C w (q i (m i)) = C w (q j (m j)) := by rw [th.last i j]
  have pat : ∀ (x : ℕ → ZMod 2) (M : ℕ), 1 ≤ M → x 0 = 1 → x 1 = 0 →
      (∀ s, 0 < s → s < M → x s + x (s - 1) + x (s + 1) = 0) →
      (M % 3 = 0 ∧ x M = 1 ∧ x (M - 1) = 1) ∨ (M % 3 = 1 ∧ x M = 0 ∧ x (M - 1) = 1) ∨
      (M % 3 = 2 ∧ x M = 1 ∧ x (M - 1) = 0) := by
    intro x M hM h0 h1 h
    have p := per h
    obtain ⟨n, rfl | rfl | rfl⟩ : ∃ n, M = 0 + 3 * n + 3 ∨ M = 0 + 3 * n + 1 ∨ M = 0 + 3 * n + 2 :=
      ⟨(M - 1) / 3, by omega⟩
    · have a := p (n + 1) 0 le_rfl (by omega)
      have b := p n 1 (by omega) (by omega)
      have c := h (0 + 3 * n + 2) (by omega) (by omega)
      rw [show 0 + 3 * n + 2 + 1 = 0 + 3 * (n + 1) by omega,
        show 0 + 3 * n + 2 - 1 = 1 + 3 * n by omega, a, b, h0, h1] at c
      rw [show 0 + 3 * n + 3 = 0 + 3 * (n + 1) by omega, a,
        show 0 + 3 * (n + 1) - 1 = 0 + 3 * n + 2 by omega]
      refine .inl ⟨by omega, h0, ?_⟩
      generalize x (0 + 3 * n + 2) = y at c; revert y; decide
    · have a := p n 0 le_rfl (by omega)
      have b := p n 1 (by omega) (by omega)
      refine .inr (.inl ⟨by omega, ?_, ?_⟩)
      · rw [show 0 + 3 * n + 1 = 1 + 3 * n by omega, b, h1]
      · rw [show 0 + 3 * n + 1 - 1 = 0 + 3 * n by omega, a, h0]
    · have a := p n 0 le_rfl (by omega)
      have b := p n 1 (by omega) (by omega)
      have c := h (0 + 3 * n + 1) (by omega) (by omega)
      rw [show 0 + 3 * n + 1 + 1 = 0 + 3 * n + 2 by omega,
        show 0 + 3 * n + 1 - 1 = 0 + 3 * n by omega,
        show 0 + 3 * n + 1 = 1 + 3 * n by omega, a, b, h0, h1] at c
      refine .inr (.inr ⟨by omega, ?_, ?_⟩)
      · generalize x (0 + 3 * n + 2) = y at c ⊢; revert y; decide
      · rw [show 0 + 3 * n + 2 - 1 = 1 + 3 * n by omega, b, h1]
  rcases pat (fun s => C w (q i s)) (m i) p1 (z1 i) e1 r1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
  rcases pat (fun s => C w (q j s)) (m j) p2 (z1 j) e2 r2 with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
  rw [b, c, c'] at r3 <;> rw [b, b'] at r4 <;>
  first
  | omega
  | exact absurd r3 (by decide)
  | exact absurd r4 (by decide)

lemma Theta.mod_one (i : Fin 3) : m i % 3 = 1 := by
  have a := th.mod_pair hw hT hN hb (i := 0) (j := 1) (by decide)
  have b := th.mod_pair hw hT hN hb (i := 0) (j := 2) (by decide)
  have c := th.mod_pair hw hT hN hb (i := 1) (j := 2) (by decide)
  fin_cases i <;> simp <;> omega

end OddTree
