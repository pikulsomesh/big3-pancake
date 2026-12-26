import GirthOther.Switch

/-! Cubic graphs with exactly one 4-cycle at each vertex have a Hamilton cycle. -/

open SimpleGraph

namespace GirthOther

variable {V : Type*}

/-- The cycles of length `k` of a graph, as sets of edges. -/
def kCycles (X : SimpleGraph V) (k : ℕ) : Set (Set (Sym2 V)) :=
  {E | ∃ v, ∃ w : X.Walk v v, w.IsCycle ∧ w.length = k ∧ E = {e | e ∈ w.edges}}

/-- Every vertex lies on exactly one cycle of length `k`. -/
def OneCycle (X : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v, ∃! E, E ∈ kCycles X k ∧ ∃ u, s(v, u) ∈ E

/-- The edge `uv` is on no cycle of length `k`. -/
def Link (X : SimpleGraph V) (k : ℕ) (u v : V) : Prop :=
  X.Adj u v ∧ ∀ E ∈ kCycles X k, s(u, v) ∉ E

/-- `p` lists the vertices of the 4-cycle `E` in cyclic order. -/
structure Par (X : SimpleGraph V) (E : Set (Sym2 V)) (p : Fin 4 → V) : Prop where
  inj : Function.Injective p
  adj : ∀ i, X.Adj (p i) (p (i + 1))
  mem : ∀ e, e ∈ E ↔ ∃ i, e = s(p i, p (i + 1))

variable {X : SimpleGraph V}

lemma exists_par {E : Set (Sym2 V)} (hE : E ∈ kCycles X 4) : ∃ p, Par X E p := by
  obtain ⟨v, w, hw, hl, rfl⟩ := hE
  have hsucc : ∀ i : Fin 4, w.getVert (i + 1 : Fin 4).val = w.getVert (i.val + 1) := by
    intro i
    have e0 : w.getVert 4 = w.getVert 0 := by rw [← hl, Walk.getVert_length, Walk.getVert_zero]
    fin_cases i
    exacts [rfl, rfl, rfl, e0.symm]
  refine ⟨fun i => w.getVert i.val, ?_, ?_, ?_⟩
  · intro i i' hi
    apply Fin.ext
    exact hw.getVert_injOn' (by have := i.2; simp only [Set.mem_setOf_eq]; omega)
      (by have := i'.2; simp only [Set.mem_setOf_eq]; omega) hi
  · intro i
    show X.Adj (w.getVert i.val) (w.getVert (i + 1 : Fin 4).val)
    rw [hsucc]
    exact w.adj_getVert_succ (by rw [hl]; exact i.2)
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      change s(x, y) ∈ w.edges ↔ _
      rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff, hl]
      constructor
      · rintro ⟨i, h1, h2⟩
        exact ⟨⟨i, h2⟩, by rw [hsucc]; exact h1.symm⟩
      · rintro ⟨i, h1⟩
        exact ⟨i.val, by rw [hsucc] at h1; exact h1.symm, i.2⟩

namespace Par

variable {E : Set (Sym2 V)} {p : Fin 4 → V}

lemma mem_iff (P : Par X E p) (i : Fin 4) (y : V) :
    s(p i, y) ∈ E ↔ y = p (i + 1) ∨ y = p (i - 1) := by
  rw [P.mem]
  constructor
  · rintro ⟨j, hj⟩
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [P.inj h1]; exact Or.inl h2
    · right; rw [h2, P.inj h1]; congr 1
      have k : ∀ j : Fin 4, j = j + 1 - 1 := by decide
      exact k j
  · rintro (rfl | rfl)
    · exact ⟨i, rfl⟩
    · refine ⟨i - 1, ?_⟩
      have : i - 1 + 1 = i := by revert i; decide
      rw [this]; exact Sym2.eq_swap

lemma exists_index (P : Par X E p) {v y : V} (h : s(v, y) ∈ E) : ∃ i, p i = v := by
  obtain ⟨j, hj⟩ := (P.mem _).1 h
  rw [Sym2.eq_iff] at hj
  rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [⟨_, h1.symm⟩, ⟨_, h1.symm⟩]

lemma ne_pm (P : Par X E p) (i : Fin 4) : p (i + 1) ≠ p (i - 1) := fun h => by
  have k : ∀ i : Fin 4, i + 1 ≠ i - 1 := by decide
  exact k i (P.inj h)

lemma adj' (P : Par X E p) {v y : V} (h : s(v, y) ∈ E) : X.Adj v y := by
  obtain ⟨j, hj⟩ := (P.mem _).1 h
  have := P.adj j
  rw [← mem_edgeSet, ← hj] at this
  exact this

lemma shift (P : Par X E p) (d : Fin 4) : Par X E fun i => p (i + d) := by
  have k : ∀ i d : Fin 4, i + 1 + d = i + d + 1 := by decide
  refine ⟨fun i j h => ?_, fun i => ?_, fun e => ?_⟩
  · exact add_right_cancel (P.inj h)
  · show X.Adj (p (i + d)) (p (i + 1 + d))
    rw [k]; exact P.adj _
  · rw [P.mem]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i - d, ?_⟩
      have k1 : i - d + d = i := by simp
      have k2 : i - d + 1 + d = i + 1 := by rw [k, k1]
      show _ = s(p (i - d + d), p (i - d + 1 + d))
      rw [k1, k2]
    · rintro ⟨i, rfl⟩
      exact ⟨i + d, by show s(p (i + d), p (i + 1 + d)) = _; rw [k]⟩

end Par


section
variable [Finite V] (hcub : ∀ v, (X.neighborSet v).ncard = 3) (h1 : OneCycle X 4)
include hcub h1

/-- The three edges at a vertex of a 4-cycle: two on the 4-cycle, and a link. -/
lemma nbrs {E : Set (Sym2 V)} {p : Fin 4 → V} (hE : E ∈ kCycles X 4) (P : Par X E p) (i : Fin 4) :
    ∃ l, Link X 4 (p i) l ∧ l ≠ p (i + 1) ∧ l ≠ p (i - 1) ∧
      ∀ u, X.Adj (p i) u ↔ u = l ∨ u = p (i + 1) ∨ u = p (i - 1) := by
  have a1 : X.Adj (p i) (p (i + 1)) := P.adj i
  have a2 : X.Adj (p i) (p (i - 1)) := P.adj' ((P.mem_iff i _).2 (Or.inr rfl))
  have hsub : ({p (i + 1), p (i - 1)} : Set V) ⊆ X.neighborSet (p i) := by
    rintro _ (rfl | rfl); exacts [a1, a2]
  have h2 := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  rw [hcub, Set.ncard_pair (P.ne_pm i)] at h2
  obtain ⟨l, hl⟩ := Set.ncard_eq_one.1 (show (X.neighborSet (p i) \ {p (i + 1), p (i - 1)}).ncard = 1
    by omega)
  have hl' : l ∈ X.neighborSet (p i) \ {p (i + 1), p (i - 1)} := by rw [hl]; rfl
  obtain ⟨b1, b2⟩ := hl'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at b2
  refine ⟨l, ⟨b1, fun E' hE' hm => ?_⟩, b2.1, b2.2, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · obtain ⟨E₀, -, h0⟩ := h1 (p i)
    have e : E' = E := (h0 E' ⟨hE', _, hm⟩).trans
      (h0 E ⟨hE, _, (P.mem_iff i _).2 (Or.inl rfl)⟩).symm
    rw [e, P.mem_iff] at hm
    exact hm.elim b2.1 b2.2
  · by_cases hu' : u ∈ ({p (i + 1), p (i - 1)} : Set V)
    · exact Or.inr hu'
    · exact Or.inl (show u ∈ ({l} : Set V) by rw [← hl]; exact ⟨hu, hu'⟩)
  · rintro (rfl | rfl | rfl); exacts [b1, a1, a2]

lemma exists_square (v : V) : ∃ E ∈ kCycles X 4, ∃ p, Par X E p ∧ ∃ i, p i = v := by
  obtain ⟨E, ⟨hE, u, hu⟩, -⟩ := h1 v
  obtain ⟨p, P⟩ := exists_par hE
  exact ⟨E, hE, p, P, P.exists_index hu⟩

/-- A 2-factor that uses all links. -/
def Good (X : SimpleGraph V) (A : SimpleGraph V) : Prop :=
  A ≤ X ∧ TwoReg A ∧ ∀ u v, Link X 4 u v → A.Adj u v

omit hcub h1 [Finite V] in
lemma three {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : ({a, b, c} : Set V).ncard = 3 := by
  rw [Set.ncard_eq_three]; exact ⟨a, b, c, h1, h2, h3, rfl⟩

/-- A missing edge of a 4-cycle: the opposite neighbour is used. -/
lemma other {A : SimpleGraph V} (hA : Good X A) {E : Set (Sym2 V)} {p : Fin 4 → V}
    (hE : E ∈ kCycles X 4) (P : Par X E p) (i : Fin 4) :
    (¬ A.Adj (p i) (p (i + 1)) → A.Adj (p i) (p (i - 1))) ∧
    (¬ A.Adj (p i) (p (i - 1)) → A.Adj (p i) (p (i + 1))) := by
  obtain ⟨l, hl, n1, n2, hN⟩ := nbrs hcub h1 hE P i
  constructor
  · intro h; by_contra h'
    have : A.neighborSet (p i) ⊆ {l} := fun u hu => by
      rcases (hN u).1 (hA.1 hu) with r | r | r
      · exact r
      · exact absurd (r ▸ hu) h
      · exact absurd (r ▸ hu) h'
    have := Set.ncard_le_ncard this (Set.toFinite _)
    rw [hA.2.1, Set.ncard_singleton] at this; omega
  · intro h; by_contra h'
    have : A.neighborSet (p i) ⊆ {l} := fun u hu => by
      rcases (hN u).1 (hA.1 hu) with r | r | r
      · exact r
      · exact absurd (r ▸ hu) h'
      · exact absurd (r ▸ hu) h
    have := Set.ncard_le_ncard this (Set.toFinite _)
    rw [hA.2.1, Set.ncard_singleton] at this; omega

/-- Choose one of the two perfect matchings in each 4-cycle. -/
lemma exists_good : ∃ A, Good X A := by
  classical
  choose p P using fun E : kCycles X 4 => exists_par E.2
  let M : V → V → Prop := fun u v => ∃ E, s(u, v) = s(p E 0, p E 1) ∨ s(u, v) = s(p E 2, p E 3)
  have hM : ∀ u v, M u v ↔ M v u := fun u v => by simp only [M, Sym2.eq_swap (a := u)]
  let A : SimpleGraph V :=
    { Adj := fun u v => X.Adj u v ∧ ¬ M u v
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [hM]; exact h.2⟩⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have hin : ∀ {u v}, M u v → ∃ E : kCycles X 4, s(u, v) ∈ E.1 := by
    rintro u v ⟨E, h | h⟩ <;> refine ⟨E, ?_⟩ <;> rw [h, (P E).mem]
    exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
  refine ⟨A, fun u v h => h.1, fun v => ?_, fun u v h => ⟨h.1, fun h' => ?_⟩⟩
  · obtain ⟨E, ⟨hE, u, hu⟩, hun⟩ := h1 v
    obtain ⟨i, rfl⟩ := (P ⟨E, hE⟩).exists_index hu
    have Q := P ⟨E, hE⟩
    obtain ⟨l, hl, n1, n2, hN⟩ := nbrs hcub h1 hE Q i
    have hMi : ∀ u, M (p ⟨E, hE⟩ i) u ↔ (s(p ⟨E, hE⟩ i, u) = s(p ⟨E, hE⟩ 0, p ⟨E, hE⟩ 1) ∨
        s(p ⟨E, hE⟩ i, u) = s(p ⟨E, hE⟩ 2, p ⟨E, hE⟩ 3)) := by
      refine fun u => ⟨?_, fun h => ⟨_, h⟩⟩
      rintro ⟨E', h⟩
      have : E' = ⟨E, hE⟩ := by
        apply Subtype.ext
        refine hun E'.1 ⟨E'.2, u, ?_⟩
        rcases h with h | h <;> rw [h, (P E').mem]
        exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
      rw [← this]; rw [← this] at h; exact h
    have hlM : ¬ M (p ⟨E, hE⟩ i) l := fun h => by
      obtain ⟨E', h⟩ := hin h; exact hl.2 _ E'.2 h
    have inj : ∀ {j k}, j ≠ k → p ⟨E, hE⟩ j ≠ p ⟨E, hE⟩ k := fun h h' => h (Q.inj h')
    have n3 := Q.ne_pm i
    have dich : (M (p ⟨E, hE⟩ i) (p ⟨E, hE⟩ (i + 1)) ∧ ¬ M (p ⟨E, hE⟩ i) (p ⟨E, hE⟩ (i - 1))) ∨
        (¬ M (p ⟨E, hE⟩ i) (p ⟨E, hE⟩ (i + 1)) ∧ M (p ⟨E, hE⟩ i) (p ⟨E, hE⟩ (i - 1))) := by
      simp only [hMi, Sym2.eq_iff, Q.inj.eq_iff]
      have k : ∀ i : Fin 4,
          (((i = 0 ∧ i + 1 = 1 ∨ i = 1 ∧ i + 1 = 0) ∨ i = 2 ∧ i + 1 = 3 ∨ i = 3 ∧ i + 1 = 2) ∧
            ¬((i = 0 ∧ i - 1 = 1 ∨ i = 1 ∧ i - 1 = 0) ∨ i = 2 ∧ i - 1 = 3 ∨ i = 3 ∧ i - 1 = 2)) ∨
          (¬((i = 0 ∧ i + 1 = 1 ∨ i = 1 ∧ i + 1 = 0) ∨ i = 2 ∧ i + 1 = 3 ∨ i = 3 ∧ i + 1 = 2) ∧
            ((i = 0 ∧ i - 1 = 1 ∨ i = 1 ∧ i - 1 = 0) ∨ i = 2 ∧ i - 1 = 3 ∨ i = 3 ∧ i - 1 = 2)) := by
        decide
      exact k i
    rcases dich with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · have : A.neighborSet (p ⟨E, hE⟩ i) = {l, p ⟨E, hE⟩ (i - 1)} := by
        ext u; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        show X.Adj _ _ ∧ _ ↔ _
        rw [hN]
        constructor
        · rintro ⟨r | r | r, h⟩
          exacts [Or.inl r, absurd (r ▸ d1) h, Or.inr r]
        · rintro (rfl | rfl)
          exacts [⟨Or.inl rfl, hlM⟩, ⟨Or.inr (Or.inr rfl), d2⟩]
      rw [this, Set.ncard_pair n2]
    · have : A.neighborSet (p ⟨E, hE⟩ i) = {l, p ⟨E, hE⟩ (i + 1)} := by
        ext u; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
        show X.Adj _ _ ∧ _ ↔ _
        rw [hN]
        constructor
        · rintro ⟨r | r | r, h⟩
          exacts [Or.inl r, Or.inr r, absurd (r ▸ d2) h]
        · rintro (rfl | rfl)
          exacts [⟨Or.inl rfl, hlM⟩, ⟨Or.inr (Or.inl rfl), d1⟩]
      rw [this, Set.ncard_pair n1]
  · obtain ⟨E', h'⟩ := hin h'; exact h.2 _ E'.2 h'

/-- **Section 2 of `GIRTH_OTHER.md`.** In a connected cubic graph with exactly one 4-cycle at each
vertex there is a connected 2-factor that uses all edges outside the 4-cycles. -/
theorem exists_factor (hX : X.Connected) : ∃ A, Good X A ∧ A.Connected := by
  have := hX.nonempty
  refine exists_connected (Good X) (exists_good hcub h1) fun A hA hc => ?_
  obtain ⟨u, v, huv, hr⟩ := exists_edge hX hc
  have hnA : ¬ A.Adj u v := fun h => hr h.reachable
  have hnl : ¬ Link X 4 u v := fun h => hnA (hA.2.2 u v h)
  have : ∃ E ∈ kCycles X 4, s(u, v) ∈ E := by
    by_contra h; push Not at h; exact hnl ⟨huv, h⟩
  obtain ⟨E, hE, he⟩ := this
  obtain ⟨p, P⟩ := exists_par hE
  -- the edge is `p i`, `p (i + 1)`
  obtain ⟨i, hi⟩ := (P.mem _).1 he
  have hr' : ¬ A.Reachable (p i) (p (i + 1)) := by
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hr, fun h => hr h.symm]
  have hn : ¬ A.Adj (p i) (p (i + 1)) := fun h => hr' h.reachable
  have e1 : i + 1 - 1 = i := by simp
  have e2 : i - 1 = i + 1 + 1 + 1 := by
    have k : ∀ i : Fin 4, i - 1 = i + 1 + 1 + 1 := by decide
    exact k i
  have a1 : A.Adj (p i) (p (i - 1)) := (other hcub h1 hA hE P i).1 hn
  have a2 : A.Adj (p (i + 1)) (p (i + 1 + 1)) :=
    (other hcub h1 hA hE P (i + 1)).2 (by rw [e1]; exact fun h => hn h.symm)
  have hxz : p i ≠ p (i + 1) := (P.adj i).ne
  have hyw : X.Adj (p (i - 1)) (p (i + 1 + 1)) := by rw [e2]; exact (P.adj _).symm
  obtain ⟨b1, b2, b3⟩ := exch_spec hA.2.1 a1 a2 hr'
  refine ⟨_, ⟨?_, b1, ?_⟩, b2, _, _, b3, hr'⟩
  · intro s t h
    rw [exch_adj hxz hyw.ne] at h
    rcases h with h | h | h
    · exact hA.1 h.1
    · rw [← mem_edgeSet, h]; exact P.adj i
    · rw [← mem_edgeSet, h]; exact hyw
  · intro s t h
    rw [exch_adj hxz hyw.ne]
    refine Or.inl ⟨hA.2.2 s t h, fun h' => h.2 E hE ?_, fun h' => h.2 E hE ?_⟩
    · rw [h', P.mem_iff]; exact Or.inr rfl
    · rw [h', P.mem]; exact ⟨_, rfl⟩

omit [Finite V] in
/-- A connected cubic graph with exactly one 4-cycle at each vertex has a Hamilton cycle. -/
theorem hamiltonian_of_one_square [Fintype V] [DecidableEq V] (hX : X.Connected) :
    X.IsHamiltonian := by
  obtain ⟨A, hA, hc⟩ := exists_factor hcub h1 hX
  exact hA.2.1.hamiltonian hA.1 hc

end

end GirthOther
