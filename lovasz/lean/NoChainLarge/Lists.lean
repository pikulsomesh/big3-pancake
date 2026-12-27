import NoChainLarge.Nodes

/-! Cycles as lists of nodes and as lists of group elements (`NO_CHAIN_LARGE.md`). -/

namespace NoChainLarge

open HardCase PathTheorem OddOrders

set_option linter.unusedSectionVars false

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The nodes of a list of steps: for each step its point and its hexagon. -/
def nds (a b : G) (D : Subgroup G) : List G → List (Nd a b D)
  | [] => []
  | x :: l => Sum.inl (x : G ⧸ D) :: Sum.inr (hx a b x) :: nds a b D l

/-- The turn between two steps. -/
noncomputable def tt (a b c : G) (D : Subgroup G) (x y : G) : ℕ :=
  tu c (Sum.inr (hx a b x) : Nd a b D) (Sum.inl (y : G ⧸ D)) (Sum.inr (hx a b y))

/-- The sum of the turns on the way from `x` over `A` to `y`. -/
noncomputable def es (a b c : G) (D : Subgroup G) : G → List G → G → ℕ
  | x, [], y => tt a b c D x y
  | x, w :: A, y => tt a b c D x w + es a b c D w A y

lemma length_nds (l : List G) : (nds a b D l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [nds, ih]; omega

lemma inl_mem {l : List G} {p : G ⧸ D} : (Sum.inl p : Nd a b D) ∈ nds a b D l ↔ p ∈ l.map (pt D) := by
  induction l with
  | nil => simp [nds]
  | cons x l ih => simp [nds, ih, pt]

lemma inr_mem {l : List G} {h : G ⧸ Subgroup.closure {a, b}} :
    (Sum.inr h : Nd a b D) ∈ nds a b D l ↔ h ∈ l.map (hx a b) := by
  induction l with
  | nil => simp [nds]
  | cons x l ih => simp [nds, ih]

lemma nodup_nds {l : List G} : (nds a b D l).Nodup ↔ (l.map (pt D)).Nodup ∧ (l.map (hx a b)).Nodup := by
  induction l with
  | nil => simp [nds]
  | cons x l ih =>
    simp only [nds, List.nodup_cons, List.mem_cons, inl_mem, inr_mem, ih, List.map_cons, reduceCtorEq,
      false_or, pt]
    tauto

lemma ts_nds (x : G) (A : List G) (y : G) :
    ts c ((Sum.inr (hx a b x) : Nd a b D) :: (nds a b D A ++ [Sum.inl (y : G ⧸ D), Sum.inr (hx a b y)])) =
      es a b c D x A y := by
  induction A generalizing x with
  | nil => simp [nds, ts, es, tt]
  | cons w A ih =>
    have := ih w
    simp only [nds, es, List.cons_append, ts, tt, ← this]
    rcases h : nds a b D A ++ [Sum.inl (y : G ⧸ D), Sum.inr (hx a b y)] with _ | ⟨v, R⟩
    · simp at h
    · simp [ts, tu]

lemma cs_nds (x : G) (A : List G) : cs c (nds a b D (x :: A)) = es a b c D x A x := by
  rw [← ts_nds x A x]
  have h := ts_append (c := c) (Sum.inl (x : G ⧸ D) :: Sum.inr (hx a b x) :: nds a b D A)
    [Sum.inr (hx a b x)] (Sum.inl (x : G ⧸ D)) (by simp) (by simp)
  simp only [nds, cs, List.cons_append, List.head_cons] at h ⊢
  rw [show ts c [(Sum.inl (x : G ⧸ D) : Nd a b D), Sum.inr (hx a b x)] = 0 from rfl, add_zero] at h
  rw [← h]
  rcases h : nds a b D A ++ [Sum.inl (x : G ⧸ D), Sum.inr (hx a b x)] with _ | ⟨v, R⟩
  · simp at h
  · simp [ts, tu]

lemma es_lst (y : ℕ → G) (n : ℕ) (z : G) : ∀ k, es a b c D (y k) ((List.range' (k + 1) n).map y) z =
    ∑ i ∈ Finset.range n, tt a b c D (y (k + i)) (y (k + i + 1)) + tt a b c D (y (k + n)) z := by
  induction n with
  | zero => intro k; simp [es]
  | succ n ih =>
    intro k
    rw [List.range'_succ, List.map_cons, es, ih, Finset.sum_range_succ']
    have : ∀ i, k + 1 + i = k + (i + 1) := fun i => by omega
    simp only [this, add_assoc, Nat.add_zero]
    omega

lemma cs_lst (y : ℕ → G) {L : ℕ} (hL : 0 < L) : cs c (nds a b D (lst y L)) =
    ∑ i ∈ Finset.range (L - 1), tt a b c D (y i) (y (i + 1)) + tt a b c D (y (L - 1)) (y 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have h1 : lst y (n + 1) = y 0 :: (List.range' (0 + 1) n).map y := by
    rw [lst, List.range_eq_range', List.range'_succ, List.map_cons]
  rw [h1, cs_nds, es_lst]
  simp

section
variable [Finite G] (H : Pts a b c D)
include H

lemma es_le {T : ℕ} {x z : G} {A : List G} (h : Seg (Adj a D) x A z) (h' : Seg (Nar a b c T) x A z) :
    es a b c D x A z ≤ (A.length + 1) * T := by
  have key : ∀ x y, Adj a D x y → Nar a b c T x y → tt a b c D x y ≤ T := fun x y h1 h2 =>
    (tu_le H h1 T).2 (Nar.mono (by omega) _ _ h2)
  induction A generalizing x with
  | nil => rw [seg_nil] at *; simpa [es] using key _ _ h h'
  | cons w A ih =>
    rw [seg_cons] at *
    have h1 := ih h.2 h'.2
    have h2 := key _ _ h.1 h'.1
    simp only [es, List.length_cons]
    calc _ ≤ T + (A.length + 1) * T := Nat.add_le_add h2 h1
      _ = _ := by ring

/-- Small turns make a small sum. -/
lemma cs_le {T : ℕ} {l : List G} (h : Cyc a b D l) (h' : Cycle.Chain (Nar a b c T) (l : Cycle G)) :
    cs c (nds a b D l) ≤ l.length * T := by
  rcases l with _ | ⟨x, A⟩
  · exact absurd rfl h.ne
  · have h1 := h.chain
    rw [chain_one] at h1 h'
    rw [cs_nds]; exact es_le H h1 h'

omit [Finite G] in
lemma seg_nds {x y : G} {A : List G} (h : Seg (Adj a D) x A y) :
    Seg Ed (Sum.inl (x : G ⧸ D) : Nd a b D) (Sum.inr (hx a b x) :: nds a b D A) (Sum.inl (y : G ⧸ D)) := by
  have key : ∀ x y, Adj a D x y → Ed (Sum.inr (hx a b x) : Nd a b D) (Sum.inl (y : G ⧸ D)) :=
    fun x y h => ⟨x * a, h, hx_a H x⟩
  induction A generalizing x with
  | nil => rw [seg_nil] at h; simp only [nds, seg_cons, seg_nil]; exact ⟨⟨x, rfl, rfl⟩, key _ _ h⟩
  | cons w A ih =>
    rw [seg_cons] at h
    simp only [nds, seg_cons] at ih ⊢
    exact ⟨⟨x, rfl, rfl⟩, key _ _ h.1, ih h.2⟩

omit [Finite G] in
lemma Cyc.nc {l : List G} (h : Cyc a b D l) (h2 : 2 ≤ l.length) : NC (nds a b D l) := by
  refine ⟨nodup_nds.2 ⟨h.pts, h.hex⟩, ?_, by rw [length_nds]; omega⟩
  rcases l with _ | ⟨x, A⟩
  · exact absurd rfl h.ne
  · have h1 := h.chain
    rw [chain_one] at h1
    rw [nds, chain_one]; exact seg_nds H h1

omit [Finite G] in
lemma steps_of {R : List (Nd a b D)} : ∀ {p q : G ⧸ D}, Seg Ed (Sum.inl p) R (Sum.inl q) →
    ((Sum.inl p : Nd a b D) :: R).Nodup → (Sum.inl q : Nd a b D) ∉ R → (p ≠ q ∨ 2 ≤ R.length) →
    ∃ x A, (Sum.inl p : Nd a b D) :: R = nds a b D (x :: A) ∧ ∀ z : G, (z : G ⧸ D) = q →
      Seg (Adj a D) x A z := by
  induction h : R.length using Nat.strong_induction_on generalizing R with
  | _ n ih =>
  intro p q h1 h2 h3 h4
  have key : ∀ {p p' : G ⧸ D} {h}, Inc p h → Inc p' h → p ≠ p' →
      ∃ x : G, (x : G ⧸ D) = p ∧ hx a b x = h ∧ ((x * a : G) : G ⧸ D) = p' := by
    rintro p p' h ⟨x, rfl, rfl⟩ ⟨y, rfl, hy⟩ hne
    obtain ⟨q, e1, e2, e3⟩ := flag H hy.symm hne
    exact ⟨q, e2, e1, e3⟩
  rcases R with _ | ⟨_ | e, _ | ⟨p' | e', R⟩⟩
  · rw [seg_nil] at h1; exact h1.elim
  · rw [seg_cons] at h1; exact h1.1.elim
  · rw [seg_cons] at h1; exact h1.1.elim
  · rw [seg_cons] at h1; exact h1.1.elim
  · rw [seg_cons, seg_nil] at h1
    obtain ⟨x, rfl, rfl, h5⟩ := key h1.1 h1.2 (h4.resolve_right (by simp at h; omega))
    exact ⟨x, [], rfl, fun z hz => by rw [seg_nil]; exact h5.trans hz.symm⟩
  · rw [seg_cons, seg_cons] at h1
    have h5 : p ≠ p' := by
      rintro rfl; simp at h2
    obtain ⟨x, rfl, rfl, h6⟩ := key h1.1 h1.2.1 h5
    obtain ⟨y, A, h7, h8⟩ := ih R.length (by simp at h; omega) rfl h1.2.2
      ((List.nodup_cons.1 (List.nodup_cons.1 h2).2).2) (fun h => h3 (by simp [h]))
      (Or.inl fun h => h3 (by simp [h]))
    refine ⟨x, y :: A, by rw [nds, ← h7], fun z hz => ?_⟩
    rw [seg_cons]
    refine ⟨h6.trans ?_, h8 z hz⟩
    simp only [nds, List.cons.injEq, Sum.inl.injEq] at h7
    exact h7.1
  · rw [seg_cons, seg_cons] at h1; exact h1.2.1.elim

omit [Finite G] in
/-- Every cycle comes from a list of steps. -/
lemma NC.cyc {l : List (Nd a b D)} (h : NC l) : ∃ l', Cyc a b D l' ∧ l ~r nds a b D l' := by
  have key : ∀ (p : G ⧸ D) (R : List (Nd a b D)), NC (Sum.inl p :: R) →
      ∃ l', Cyc a b D l' ∧ Sum.inl p :: R = nds a b D l' := by
    intro p R h
    have h1 := h.ch
    have h2 := h.nd
    have h3 := h.len
    rw [chain_one] at h1
    obtain ⟨x, A, h4, h5⟩ := steps_of H h1 h2 (List.nodup_cons.1 h2).1 (Or.inr (by simpa using h3))
    refine ⟨x :: A, ?_, h4⟩
    rw [h4, nodup_nds] at h2
    refine ⟨by simp, h2.1, h2.2, ?_⟩
    rw [chain_one]
    simp only [nds, List.cons.injEq, Sum.inl.injEq] at h4
    exact h5 x h4.1.symm
  rcases l with _ | ⟨p | e, R⟩
  · have := h.len; simp at this
  · obtain ⟨l', h1, h2⟩ := key p R h
    exact ⟨l', h1, by rw [h2]⟩
  · rcases R with _ | ⟨p | e', R⟩
    · have := h.len; simp at this
    · have hr : (Sum.inr e :: Sum.inl p :: R : List (Nd a b D)) ~r Sum.inl p :: (R ++ [Sum.inr e]) :=
        ⟨1, by simp⟩
      obtain ⟨l', h1, h2⟩ := key p _ (h.rot hr)
      exact ⟨l', h1, by rw [← h2]; exact hr⟩
    · have h1 := h.ch
      rw [chain_one, seg_cons] at h1; exact h1.1.elim

end

end NoChainLarge
